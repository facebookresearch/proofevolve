# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Loaders for the three competition benchmarks.

Each loader returns ``{"name", "thm", "prefix"}`` records, where ``prefix`` is the source up to the `by`
of the main theorem; :func:`proofevolve.lean.assemble` appends a proof body. PutnamBench and
IMO-LeanProofBench files get ``import ProofLib`` after ``import Mathlib``; CombiBench files are used as
they are, in their own Lean project.
"""
from __future__ import annotations

import csv
import re
import sys
from pathlib import Path

from . import config


def _inject_prooflib(prefix: str) -> str:
    p = re.sub(r"(import Mathlib[^\n]*\n)", r"\1import ProofLib\n", prefix, count=1)
    if "import ProofLib" not in p:
        p = "import ProofLib\n" + p
    return p


def _split_prefix(src: str):
    """Everything up to the last `sorry`, with a trailing `by` stripped."""
    si = src.rfind("sorry")
    prefix = (src[:si] if si >= 0 else src).rstrip()
    if prefix.endswith("by"):
        prefix = prefix[:-2].rstrip()
    return prefix


def load_putnam(names):
    """PutnamBench: one `<name>.lean` per problem under PUTNAMBENCH_SRC."""
    src_dir = Path(config.require("PUTNAMBENCH_SRC", config.PUTNAMBENCH_SRC))
    probs = []
    for nm in names:
        src = (src_dir / f"{nm}.lean").read_text()
        m = re.search(r"\btheorem\s+([A-Za-z_][\w']*)", src)
        thm = m.group(1) if m else "thm"
        probs.append({"name": nm, "thm": thm, "prefix": _inject_prooflib(_split_prefix(src))})
    return probs


def _imo_rows():
    """Index the IMO-LeanProofBench CSV by both Problem ID (e.g. PB-Basic-002) and Lean theorem name."""
    csv.field_size_limit(sys.maxsize)
    rows = {}
    with open(config.require("IMO_BENCH_CSV", config.IMO_BENCH_CSV), newline="") as fh:
        for r in csv.DictReader(fh):
            pid = (r.get("Problem ID") or "").strip()
            if not pid:
                continue
            rows[pid] = r
            rows[pid.replace("-", "")] = r
    return rows


def load_imo(names):
    """IMO-LeanProofBench: statements come from the benchmark CSV. Many carry a preamble (def/open/
    variable/...) above the target theorem, which is preserved."""
    rows = _imo_rows()
    probs = []
    for nm in names:
        r = rows.get(nm) or rows.get(nm.replace("-", ""))
        if r is None:
            raise KeyError(f"IMO problem not found: {nm}")
        src = r["Lean Statement"]
        m = re.search(r"\btheorem\s+(PB[A-Za-z]+\d+)", src)
        thm = m.group(1) if m else "thm"
        probs.append({"name": nm, "thm": thm, "prefix": _inject_prooflib(_split_prefix(src))})
    return probs


def combi_names():
    sol = Path(config.require("COMBIBENCH_SOL", config.COMBIBENCH_SOL))
    return sorted(p.name[: -len("_sol.lean")] for p in sol.glob("*_sol.lean"))


def load_combi(names):
    """CombiBench: one `<name>_sol.lean` per problem (the statement with its answer filled in) under
    COMBIBENCH_SOL."""
    sol = Path(config.require("COMBIBENCH_SOL", config.COMBIBENCH_SOL))
    probs = []
    for nm in names:
        src = (sol / f"{nm}_sol.lean").read_text()
        pre = src[: src.rfind("sorry")] if "sorry" in src else src
        ms = list(re.finditer(r"\b(?:theorem|lemma)\s+([A-Za-z_][\w']*)", pre))
        thm = ms[-1].group(1) if ms else nm
        prefix = _split_prefix(src)
        probs.append({"name": nm, "thm": thm, "prefix": prefix})
    return probs


# Benchmark registry: name -> (loader, lean-project-config-attr)
BENCHMARKS = {
    "putnam": (load_putnam, "LEAN_PROJECT"),
    "imo": (load_imo, "LEAN_PROJECT"),
    "combi": (load_combi, "COMBI_PROJECT"),
}


def project_for(benchmark: str) -> str:
    _, attr = BENCHMARKS[benchmark]
    return config.require(f"PROOFEVOLVE_{attr}" if attr == "LEAN_PROJECT" else "PROOFEVOLVE_COMBI_PROJECT",
                          getattr(config, attr))
