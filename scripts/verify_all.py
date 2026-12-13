# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Check the released proofs with the Lean kernel.

Every file under proofs/<benchmark>/ is a complete Lean source: the official benchmark statement followed
by its proof. For each file this script

  1. rejects it if the text contains `sorry`, `admit` or `native_decide`;
  2. compiles it with `lake env lean` in the matching pinned environment
     (IMO-LeanProofBench -> env/lean-v4.27, CombiBench -> env/lean-v4.24);
  3. runs `#print axioms` on the main theorem and accepts only propext, Classical.choice and Quot.sound.

It prints one VERIFIED / FAILED line per problem and a summary, and exits non-zero if any file fails.

  python scripts/verify_all.py                                   # every released proof
  python scripts/verify_all.py --benchmark combibench            # one benchmark
  python scripts/verify_all.py proofs/combibench/hackmath_1.lean # selected files
"""
from __future__ import annotations

import argparse
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from proofevolve import lean  # noqa: E402
from proofevolve.config import STD_AXIOMS  # noqa: E402

FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b")
# The main theorem is the last top-level `theorem` / `lemma` in the file.
DECL = re.compile(r"^(?:theorem|lemma)\s+([^\s:(\[{]+)", re.M)
BENCH_ENV = {"imo_leanproofbench": "lean-v4.27", "combibench": "lean-v4.24"}


def check(path: Path, project: str, timeout: int):
    src = path.read_text()
    bad = sorted(set(FORBIDDEN.findall(src)))
    if bad:
        return False, "contains " + ", ".join(bad)
    decls = DECL.findall(src)
    if not decls:
        return False, "no theorem found"
    thm = decls[-1]
    clean, ax = lean.audit_axioms(project, src, thm, timeout)
    if clean:
        return True, f"{thm} axioms={sorted(ax)}"
    if ax and not all(a in STD_AXIOMS for a in ax):
        return False, f"non-standard axioms {ax}"
    ok, diag = lean.compile_source(project, src, timeout)
    return False, "compile error:\n" + diag[-1500:]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="*", help="proof files to check (default: all under proofs/)")
    ap.add_argument("--benchmark", choices=sorted(BENCH_ENV), help="check one benchmark only")
    ap.add_argument("--env-v427", default=str(ROOT / "env" / "lean-v4.27"),
                    help="Lean v4.27 project with Mathlib and ProofLib built")
    ap.add_argument("--env-v424", default=str(ROOT / "env" / "lean-v4.24"), help="Lean v4.24 project with Mathlib")
    ap.add_argument("--timeout", type=int, default=900, help="seconds per compile")
    ap.add_argument("--jobs", type=int, default=1, help="files compiled in parallel (each loads Mathlib)")
    args = ap.parse_args()
    envs = {"lean-v4.27": args.env_v427, "lean-v4.24": args.env_v424}

    if args.files:
        files = [Path(f).resolve() for f in args.files]
    else:
        benches = [args.benchmark] if args.benchmark else sorted(BENCH_ENV)
        files = [f for b in benches for f in sorted((ROOT / "proofs" / b).glob("*.lean"))]
    jobs = []
    for f in files:
        bench = f.parent.name
        if bench not in BENCH_ENV:
            raise SystemExit(f"{f}: expected a file under proofs/{{{','.join(sorted(BENCH_ENV))}}}/")
        jobs.append((bench, f, envs[BENCH_ENV[bench]]))

    if any(b == "imo_leanproofbench" for b, _, _ in jobs):
        if not (Path(args.env_v427) / ".lake" / "build" / "lib" / "lean" / "ProofLib.olean").exists():
            print("warning: ProofLib.olean not found in the v4.27 environment; "
                  "build it first (see README, Installation)", file=sys.stderr)

    def run(job):
        bench, f, project = job
        ok, info = check(f, project, args.timeout)
        print(f"{'VERIFIED' if ok else 'FAILED  '}  {bench}/{f.stem}  {info}", flush=True)
        return bench, ok

    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
        results = list(ex.map(run, jobs))

    print("\nSummary")
    for b in sorted({b for b, _ in results}):
        rs = [ok for bb, ok in results if bb == b]
        print(f"  {b:20s} {sum(rs)}/{len(rs)} verified")
    n_ok = sum(ok for _, ok in results)
    print(f"  {'total':20s} {n_ok}/{len(results)} verified")
    sys.exit(0 if n_ok == len(results) else 1)


if __name__ == "__main__":
    main()
