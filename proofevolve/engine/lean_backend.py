# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Render a proof DAG as one Lean proof and check it with the kernel.

Each edge renders as one `have <name> : <statement> := by <subproof>` line per subgoal, followed by its
closing tactics, and an open subgoal renders as `sorry`. Library schemas that the proof applies are
inserted as theorems after the imports. A new edge is accepted when the whole proof compiles with only the
open subgoals left as `sorry`. A closed root is accepted after a sorry-free compile and a
`#print axioms` audit.
"""
from __future__ import annotations

import re
from typing import Dict, Optional, Tuple

from .. import lean
from .proofdag import Edge, ProofDAG

# `extract_goal` prints `theorem <thm>.extracted_1_1 <binders> : <type> := sorry`
_EXTRACTED = re.compile(r"theorem\s+(?:\S+\.)?extracted_[\d_]+\s(.*?)\s*:=\s*sorry", re.S)


def indent(text: str, n: int = 2) -> str:
    pad = " " * n
    return "\n".join((pad + ln) if ln.strip() else ln for ln in text.splitlines())


def insert_after_imports(prefix: str, decls: str) -> str:
    """Place ``decls`` right after the leading `import` lines of ``prefix``."""
    if not decls:
        return prefix
    lines = prefix.splitlines(keepends=True)
    k = 0
    while k < len(lines) and (lines[k].startswith("import ") or not lines[k].strip()):
        k += 1
    return "".join(lines[:k]) + decls.rstrip("\n") + "\n\n" + "".join(lines[k:])


class LeanBackend:
    """Renders and checks the proof DAG of one target in a Lean project."""

    def __init__(self, project: str, prefix: str, thm: str, library=None, timeout: int = 150):
        self.project = project
        self.prefix = prefix
        self.thm = thm
        self.library = library
        self.timeout = timeout

    def render(self, dag: ProofDAG, node: int, edges: Dict[int, Edge], mark: Optional[int] = None,
               stack: frozenset = frozenset()) -> str:
        """Tactic block for ``node`` from one edge per node; ``mark`` gets an `extract_goal` first."""
        e = edges.get(node)
        if e is None or node in stack:
            return "sorry"
        lines = ["set_option pp.coercions.types true in extract_goal"] if node == mark else []
        for (name, stmt), child in zip(e.haves, e.children):
            lines.append(f"have {name} : {stmt} := by")
            lines.append(indent(self.render(dag, child, edges, mark, stack | {node})))
        lines.append(e.closing)
        return "\n".join(lines)

    def source(self, body: str) -> str:
        """The full Lean file: the target prefix with the schemas ``body`` uses, then the proof."""
        decls = self.library.declarations(body) if self.library is not None else ""
        return lean.assemble(insert_after_imports(self.prefix, decls), body)

    def check(self, dag: ProofDAG) -> Tuple[bool, str]:
        """Compile the proof as realized so far (best edge per node, open subgoals as `sorry`)."""
        edges = {n: e for n in dag.goals if (e := dag.best_edge(n)) is not None}
        return lean.compile_source(self.project, self.source(self.render(dag, dag.root, edges)),
                                   self.timeout, allow_sorry=True)

    def finalize(self, dag: ProofDAG):
        """For a closed root: (True, (body, source, axioms)) after a clean compile and axiom audit,
        else (False, diagnostics)."""
        closed = dag.closed_set()
        if dag.root not in closed:
            return False, "root not closed"
        body = self.render(dag, dag.root, dag.chosen_edges(dag.root, closed))
        src = self.source(body)
        clean, ax = lean.audit_axioms(self.project, src, self.thm, self.timeout)
        if not clean:
            ok, diag = lean.compile_source(self.project, src, self.timeout)
            return False, (diag if not ok else "non-standard axioms: " + ", ".join(ax))
        return True, (body, src, ax)

    def extract_statement(self, dag: ProofDAG, edges: Dict[int, Edge], node: int) -> str:
        """The binders and type of ``node`` as a standalone theorem, from Mathlib's `extract_goal`, which
        abstracts the local constants and hypotheses the goal depends on (empty string on failure)."""
        body = self.render(dag, dag.root, edges, mark=node)
        ok, diag = lean.compile_source(self.project, self.source(body), self.timeout, allow_sorry=True)
        m = _EXTRACTED.search(diag) if ok else None
        return " ".join(m.group(1).split()) if m else ""


def make_edge(dag: ProofDAG, node: int, family: str, haves, closing: str, schemas=()) -> Edge:
    """An edge from ``node``; each (name, statement) in ``haves`` becomes a subgoal node."""
    haves = tuple((n, s) for n, s in haves)
    return Edge(parent=node, family=family, haves=haves, closing=closing,
                children=tuple(dag.add_goal(s) for _n, s in haves), schemas=tuple(schemas))
