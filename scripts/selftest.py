# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Check the search machinery against Lean with a scripted policy, without any model calls.

  python scripts/selftest.py --project env/lean-v4.27

Target A is solved by a decomposition and a repaired subgoal, which adds a schema to the library. Target B
is solved by applying that schema, with one premise left as a new subgoal. A policy that runs out of
budget must end the search cleanly. Exits non-zero on the first failed check.
"""
from __future__ import annotations

import argparse
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from proofevolve import lean  # noqa: E402
from proofevolve.budget import BudgetExceeded  # noqa: E402
from proofevolve.engine.evolve import EvolveConfig, solve_target  # noqa: E402
from proofevolve.engine.proposer import Proposal, parse_edge  # noqa: E402
from proofevolve.engine.schema import SchemaLibrary  # noqa: E402

TOY_A = {"name": "toyA", "thm": "toyA",
         "prefix": "import Mathlib\n\ntheorem toyA (a b : ℕ) (h : a ≤ b) : a < b + 1 ∨ a = 7 :="}
TOY_B = {"name": "toyB", "thm": "toyB",
         "prefix": "import Mathlib\n\ntheorem toyB (x y : ℕ) (hxy : x ≤ y) (hy : 0 < y) : x < y + 1 ∧ 0 < y :="}

SCRIPT = {  # (text in the goal, operator) -> tactic block
    ("toyA", "decompose"): "have h1 : a < b + 1 := by sorry\nexact Or.inl h1",
    ("a < b + 1", "decompose"): "exact h",            # wrong on purpose: Lean rejects it
    ("a < b + 1", "repair"): "omega",
    ("toyB", "recombine"): "have hb : x ≤ y := by sorry\nexact ⟨schema_0 x y hb, hy⟩",
    ("x ≤ y", "recombine"): "exact hxy",
    ("x ≤ y", "decompose"): "exact hxy",
}


class ScriptedPolicy:
    def __init__(self):
        self.calls = []

    def propose(self, theorem, goal, operator, schemas_block="", error=None, prev=None):
        self.calls.append({"goal": goal, "operator": operator, "schemas": schemas_block,
                           "error": error, "prev": prev})
        block = next((b for (g, op), b in SCRIPT.items() if g in goal and op == operator), "exact trivial")
        return Proposal(spec=parse_edge(block), reply=block, cost=0.0, tokens=0, prompt="")


class BrokePolicy:
    def propose(self, *args, **kwargs):
        raise BudgetExceeded("cap reached")


def check(cond, msg):
    print(("ok    " if cond else "FAIL  ") + msg, flush=True)
    if not cond:
        sys.exit(1)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--project", default=str(ROOT / "env" / "lean-v4.27"), help="Lean project with Mathlib")
    args = ap.parse_args()
    project = str(Path(args.project).resolve())
    lib = SchemaLibrary(project=project, header="import Mathlib\n")
    cfg = EvolveConfig(max_iters=20, p_recombine=1.0)
    policy = ScriptedPolicy()

    with tempfile.TemporaryDirectory() as trace_dir:
        a = solve_target(policy, project, TOY_A, cfg, schema_lib=lib, trace_dir=trace_dir)
        check(a.solved, f"toyA solved ({a.phase})")
        repairs = [c for c in policy.calls if c["operator"] == "repair"]
        check(bool(repairs) and repairs[0]["prev"] == "exact h" and repairs[0]["error"],
              "the repair prompt carries the rejected block and its Lean error")
        check(lib.size() == 1, f"one schema extracted: {[s.statement for s in lib.schemas.values()]}")
        sch = next(iter(lib.schemas.values()))
        check("(a b : ℕ)" in sch.statement and "a ≤ b" in sch.statement and "a < b + 1" in sch.statement,
              "the schema abstracts the variables and the hypothesis it needs")

        policy.calls.clear()
        b = solve_target(policy, project, TOY_B, cfg, schema_lib=lib, trace_dir=trace_dir)
        check(b.solved, f"toyB solved ({b.phase})")
        check(any(c["operator"] == "recombine" and "schema_0" in c["schemas"] for c in policy.calls),
              "the recombine prompt offers schema_0")
        check("theorem schema_0" in b.source and "schema_0 x y hb" in b.source,
              "the final source contains the schema and its application")
        trace = (Path(trace_dir) / "toyB.jsonl").read_text()
        check('"schemas_used": ["schema_0"]' in trace, "the trace names the schema used")
        clean, ax = lean.audit_axioms(project, b.source, "toyB", 300)
        check(clean, f"toyB source compiles on its own with standard axioms {sorted(ax)}")

    c = solve_target(BrokePolicy(), project, TOY_A, cfg, schema_lib=lib)
    check(not c.solved and c.phase == "budget", "a budget stop ends the search without an exception")
    print("selftest passed")


if __name__ == "__main__":
    main()
