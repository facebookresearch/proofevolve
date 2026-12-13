# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""The evolutionary search loop (Algorithm 1 of the paper) for one target.

Each iteration samples a parent DAG from the archive, picks the open goal with the largest
counterfactual closure gain, asks the policy for one edge, and lets Lean accept or reject it. Accepted
DAGs enter the archive; a closed root is returned after the final check, and its closed subgoals are
added to the schema library. Every mechanism can be switched off for ablations (see EvolveConfig).
"""
from __future__ import annotations

import json
import random
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, Optional, Tuple

from ..budget import BudgetExceeded
from .archive import Archive
from .closure import binary_verdict, counterfactual_gain, rho
from .lean_backend import LeanBackend, make_edge
from .proofdag import ProofDAG
from .schema import SchemaLibrary
from .trace import Tracer

# holes are allowed only as the `have ... := by sorry` subgoal lines, which the parser removes
_HOLE = re.compile(r"\b(?:sorry\w*|admit|stop)\b")


@dataclass
class EvolveConfig:
    use_closure: bool = True          # closure fitness and gain scheduling; off: binary verdict, random goal
    use_archive: bool = True          # one elite per behavior cell; off: a single global elite
    use_schema: bool = True           # schema extraction and recombination
    use_decomposition: bool = True    # decompose operator; off: close only
    use_recombination: bool = True    # recombine operator (needs the schema library)
    use_repair: bool = True           # repair operator
    max_iters: int = 60
    tau0: float = 0.4
    p_recombine: float = 0.34
    k_schema: int = 5
    timeout: int = 120
    seed: int = 0


@dataclass
class EvolveResult:
    target: str
    solved: bool
    final_rho: float
    iters: int
    tokens: int
    cost_usd: float
    phase: str = ""
    proof: str = ""
    source: str = ""
    axioms: list = field(default_factory=list)
    schemas_extracted: list = field(default_factory=list)


def solve_target(policy, project: str, prob: dict, cfg: EvolveConfig,
                 schema_lib: Optional[SchemaLibrary] = None, trace_dir: Optional[str] = None,
                 interactions_dir: Optional[str] = None) -> EvolveResult:
    """Search for a proof of one target. ``schema_lib`` carries schemas across targets when supplied.

    ``trace_dir`` receives one JSONL record per iteration and ``interactions_dir`` the prompt and reply
    of every model call.
    """
    rng = random.Random(cfg.seed)
    theorem = prob["prefix"]
    if schema_lib is None and cfg.use_schema:
        header = "import Mathlib\nimport ProofLib\n" if "import ProofLib" in theorem else "import Mathlib\n"
        schema_lib = SchemaLibrary(project=project, header=header)
    library = schema_lib if cfg.use_schema else None
    backend = LeanBackend(project, theorem, prob["thm"], library=library, timeout=cfg.timeout)
    tracer = Tracer(trace_dir, prob["name"])
    inter_path = None
    if interactions_dir:
        Path(interactions_dir).mkdir(parents=True, exist_ok=True)
        inter_path = Path(interactions_dir) / f"{prob['name']}.jsonl"
        inter_path.write_text("")

    fitness = rho if cfg.use_closure else binary_verdict
    archive = Archive(single_elite=not cfg.use_archive)
    root = ProofDAG()
    root.set_root(theorem)
    archive.add(root, fitness(root))
    history: Dict[str, Tuple[str, str]] = {}  # goal -> (rejected tactic block, Lean error), for repair
    tokens, cost = 0, 0.0

    def result(solved: bool, it: int, phase: str, **kw) -> EvolveResult:
        best = archive.best()
        return EvolveResult(target=prob["name"], solved=solved,
                            final_rho=1.0 if solved else round(best.fitness if best else 0.0, 4),
                            iters=it, tokens=tokens, cost_usd=round(cost, 4), phase=phase, **kw)

    for it in range(cfg.max_iters):
        parent = archive.select(rng, tau=max(0.05, cfg.tau0 * (0.99 ** it)))
        dag = parent.dag
        closed = dag.closed_set()
        front = dag.frontier(closed)
        if not front:
            tracer.log(iter=it, event="empty_frontier", parent_cell=list(parent.cell))
            continue
        node = (max(front, key=lambda n: counterfactual_gain(dag, n)) if cfg.use_closure
                else rng.choice(front))
        goal = dag.goals[node]

        err = history.get(goal)
        schemas_block = (library.prompt_block(goal, cfg.k_schema)
                         if library is not None and cfg.use_recombination else "")
        if cfg.use_repair and err:
            operator = "repair"
        elif schemas_block and rng.random() < cfg.p_recombine:
            operator = "recombine"
        elif cfg.use_decomposition:
            operator = "decompose"
        else:
            operator = "close"

        try:
            prop = policy.propose(theorem, goal, operator, schemas_block,
                                  error=err[1] if err else None, prev=err[0] if err else None)
        except BudgetExceeded as e:
            tracer.log(iter=it, event="budget_exceeded", error=str(e))
            return result(False, it, "budget")
        tokens += prop.tokens
        cost += prop.cost
        if inter_path is not None:
            with open(inter_path, "a") as f:
                f.write(json.dumps({"iter": it, "goal": goal, "operator": operator,
                                    "prompt": prop.prompt, "reply": prop.reply}) + "\n")

        spec = prop.spec
        haves = spec["haves"] if (cfg.use_decomposition or operator == "recombine") else []
        closing = spec["closing"] if haves else spec["block"]
        child = dag.copy()
        used = library.used_in(spec["block"]) if library is not None else []
        family = "close" if operator in ("decompose", "close") and not haves else operator
        edge = make_edge(child, node, family, haves, closing, schemas=used)
        child.add_edge(edge)

        rho_before = rho(dag, closed)
        written = closing + "\n" + "\n".join(s for _n, s in haves)
        if _HOLE.search(written):
            ok, diag = False, "rejected before the Lean check: the proposal contains `sorry`, `admit` or `stop`"
        else:
            ok, diag = backend.check(child)
        solved, final = False, None
        if ok and child.is_complete():
            solved, final = backend.finalize(child)
            if not solved:
                ok, diag = False, final
        tracer.log(iter=it, goal=goal[:200], operator=operator, accepted=ok, parent_cell=list(parent.cell),
                   rho_before=round(rho_before, 4), rho_after=round(rho(child) if ok else rho_before, 4),
                   gain=round(counterfactual_gain(dag, node), 4), nodes=len(child.goals if ok else dag.goals),
                   tokens=prop.tokens, cost_usd=round(prop.cost, 5), schemas_used=used,
                   error=None if ok else diag[-400:])

        if not ok:
            history[goal] = (spec["block"], diag[-1500:])
            continue
        history.pop(goal, None)
        if solved:
            body, src, ax = final
            extracted = ([s.name for s in library.extract(child, backend, prob["name"])]
                         if library is not None else [])
            if extracted:
                tracer.log(iter=it, event="schemas_extracted", schemas=extracted)
            return result(True, it + 1, f"{operator}@iter{it}", proof=body, source=src, axioms=list(ax),
                          schemas_extracted=extracted)
        archive.add(child, fitness(child))

    return result(False, cfg.max_iters, "unsolved")
