# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Run the ProofEvolve search over a benchmark, with the schema library carried across targets.

Examples:
  # full system on two IMO-LeanProofBench problems
  python -m proofevolve.run_evolve --benchmark imo --provider anthropic --model claude-opus-4-8 \
      --names PB-Basic-001,PB-Basic-002 --max-iters 60 --trace-dir traces_imo --out imo.json

  # an ablation (disable verified-closure fitness -> binary verdict + random scheduling)
  python -m proofevolve.run_evolve --benchmark imo --ablation no_closure \
      --names PB-Basic-001,PB-Basic-002 --out imo_no_closure.json

Requires the Lean project + benchmark-source environment variables from config.py.
"""
from __future__ import annotations

import argparse
import json
import platform
import subprocess
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path

from . import datasets
from .api_models import ProverModel

ROOT = Path(__file__).resolve().parent.parent
from .engine.evolve import EvolveConfig, solve_target
from .engine.proposer import EnginePolicy
from .engine.schema import SchemaLibrary

ABLATIONS = ["full", "no_closure", "no_archive", "no_schema",
             "no_decomposition", "no_recombination", "no_repair"]


def _config_for(ablation: str, args) -> EvolveConfig:
    c = EvolveConfig(max_iters=args.max_iters, timeout=args.timeout, seed=args.seed)
    off = {
        "no_closure": "use_closure", "no_archive": "use_archive", "no_schema": "use_schema",
        "no_decomposition": "use_decomposition", "no_recombination": "use_recombination",
        "no_repair": "use_repair",
    }.get(ablation)
    if off:
        setattr(c, off, False)
    if not c.use_schema:               # recombination needs the schema library
        c.use_recombination = False
    return c


def _repro(project: str) -> dict:
    def _run(cmd, cwd=None):
        try:
            return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=60).stdout.strip()
        except Exception:
            return ""
    lean_v = _run(["lean", "--version"], cwd=project or None) or "unavailable"
    mathlib = ""
    manifest = Path(project) / "lake-manifest.json" if project else None
    if manifest and manifest.exists():
        try:
            for pkg in json.loads(manifest.read_text()).get("packages", []):
                if pkg.get("name") == "mathlib":
                    mathlib = pkg.get("rev", "")
        except Exception:
            mathlib = ""
    return {"lean_version": lean_v, "mathlib_commit": mathlib or "unavailable",
            "python": platform.python_version(),
            "timestamp": datetime.now(timezone.utc).isoformat()}


def _resolve_names(args) -> list:
    if args.names:
        return [n.strip() for n in args.names.split(",") if n.strip()]
    if args.names_file:
        txt = Path(args.names_file).read_text()
        try:
            data = json.loads(txt)
            return list(data) if isinstance(data, list) else list(data.values())[0]
        except json.JSONDecodeError:
            return [ln.strip() for ln in txt.splitlines() if ln.strip()]
    if args.all:
        if args.benchmark == "combi":
            return datasets.combi_names()
        if args.benchmark == "putnam":  # the 326 PutnamBench problems that need a proof but no answer
            return (ROOT / "proofs" / "putnambench" / "targets.txt").read_text().split()
        return sorted({(r.get("Problem ID") or "").strip()
                       for r in datasets._imo_rows().values() if (r.get("Problem ID") or "").strip()})
    raise SystemExit("provide --names, --names-file, or --all")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--benchmark", choices=list(datasets.BENCHMARKS), required=True)
    ap.add_argument("--provider", default="anthropic")
    ap.add_argument("--model", default="")
    ap.add_argument("--names", default="")
    ap.add_argument("--names-file", default="")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--ablation", choices=ABLATIONS, default="full")
    ap.add_argument("--max-iters", type=int, default=60)
    ap.add_argument("--workers", type=int, default=1,
                    help="targets in parallel; 1 preserves the cross-target library-accumulation order")
    ap.add_argument("--cap-usd", type=float, default=50.0)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--reasoning-effort", default="", help="OpenAI-compatible reasoning models only")
    ap.add_argument("--max-tokens", type=int, default=8000)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--trace-dir", default="")
    ap.add_argument("--interactions-dir", default="",
                    help="if set, log the user prompt and the reply of every call (one JSONL per problem)")
    ap.add_argument("--out", default="proofevolve_evolve.json")
    args = ap.parse_args()

    loader, _ = datasets.BENCHMARKS[args.benchmark]
    names = _resolve_names(args)
    probs = loader(names)
    if args.limit:
        probs = probs[: args.limit]

    project = datasets.project_for(args.benchmark)
    cfg = _config_for(args.ablation, args)
    prover = ProverModel(provider=args.provider, model=args.model, cap_usd=args.cap_usd,
                         max_tokens=args.max_tokens, reasoning_effort=args.reasoning_effort)
    policy = EnginePolicy(prover, max_tokens=args.max_tokens)
    # the CombiBench project has no ProofLib
    header = "import Mathlib\n" if args.benchmark == "combi" else "import Mathlib\nimport ProofLib\n"
    schema_lib = SchemaLibrary(project=project, header=header) if cfg.use_schema else None

    print(f"proofevolve-evolve[{args.benchmark}]: {prover.model} ablation={args.ablation} "
          f"n={len(probs)} max_iters={cfg.max_iters} workers={args.workers} cap=${args.cap_usd}", flush=True)

    rows = []
    lock = threading.Lock()
    solved = [0]
    t0 = time.time()
    repro = _repro(project)

    def work(prob):
        r = solve_target(policy, project, prob, cfg, schema_lib=schema_lib,
                         trace_dir=(args.trace_dir or None),
                         interactions_dir=(args.interactions_dir or None))
        with lock:
            row = {"name": r.target, "thm": prob["thm"], "solved": r.solved, "phase": r.phase,
                   "final_rho": r.final_rho, "iters": r.iters, "tokens": r.tokens,
                   "cost_usd": r.cost_usd, "schemas_extracted": r.schemas_extracted}
            if r.solved:
                row.update(proof=r.proof, source=r.source, axioms=r.axioms)
            rows.append(row)
            solved[0] += int(r.solved)
            print(f"  {r.target:28s} {'OK' if r.solved else 'x '} rho={r.final_rho:.2f} "
                  f"[{solved[0]}/{len(rows)}] lib={schema_lib.size() if schema_lib else 0} "
                  f"run cost=${sum(x['cost_usd'] for x in rows):.2f}", flush=True)
            _write(args, cfg, repro, rows, solved[0], t0, prover)

    if args.workers > 1:
        with ThreadPoolExecutor(max_workers=args.workers) as ex:
            list(ex.map(work, probs))
    else:
        for p in probs:
            work(p)

    _write(args, cfg, repro, rows, solved[0], t0, prover)
    n = len(probs)
    print(f"\nSOLVE RATE: {solved[0]}/{n} = {100*solved[0]/n if n else 0:.1f}%  "
          f"run cost=${sum(x['cost_usd'] for x in rows):.2f}", flush=True)


def _write(args, cfg, repro, rows, solved, t0, prover):
    n = len(rows)
    payload = {
        "config": {"benchmark": args.benchmark, "model": prover.model, "seed": args.seed,
                   "ablation": args.ablation, "max_iters": cfg.max_iters,
                   **{k: getattr(cfg, k) for k in vars(cfg) if k.startswith("use_")}},
        "repro": repro,
        "summary": {"benchmark": args.benchmark, "n": n, "solved": solved,
                    "solve_rate": round(solved / n, 4) if n else 0.0,
                    "wall_s": round(time.time() - t0, 1),
                    "cost_usd": round(sum(r["cost_usd"] for r in rows), 4)},
        "rows": rows,
    }
    Path(args.out).write_text(json.dumps(payload, indent=2, default=str))


if __name__ == "__main__":
    main()
