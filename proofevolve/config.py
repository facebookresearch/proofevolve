# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Paths to the Lean projects and the benchmark sources, read from environment variables (see README)."""
from __future__ import annotations

import os

# Path to a Lean 4 project that (a) depends on Mathlib and (b) has the schema library built, so that
# `import Mathlib` and `import ProofLib` both resolve. Used for PutnamBench and IMO-LeanProofBench.
LEAN_PROJECT = os.environ.get("PROOFEVOLVE_LEAN_PROJECT", "")

# Separate Lean project for CombiBench (it pins a different toolchain / Mathlib commit).
COMBI_PROJECT = os.environ.get("PROOFEVOLVE_COMBI_PROJECT", "")

# Benchmark sources (clone the public repos, then point these at them).
PUTNAMBENCH_SRC = os.environ.get("PUTNAMBENCH_SRC", "")   # .../PutnamBench/lean4/src   (one .lean per problem)
IMO_BENCH_CSV = os.environ.get("IMO_BENCH_CSV", "")       # IMO-LeanProofBench statements CSV
COMBIBENCH_SOL = os.environ.get("COMBIBENCH_SOL", "")     # .../CombiBench/.../with_solution  (one *_sol.lean per problem)

# A proof is accepted only if it compiles with no `sorry` and its `#print axioms` depends on nothing
# outside this set (the standard Lean/Mathlib axioms).
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(var: str, value: str) -> str:
    if not value:
        raise RuntimeError(
            f"{var} is not set. Export it to point at your local checkout (see README.md)."
        )
    return value
