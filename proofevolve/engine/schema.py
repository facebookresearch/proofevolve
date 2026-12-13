# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""The schema library: lemmas extracted from solved targets and applied in later ones.

After a target is solved, each closed subgoal of its proof becomes a candidate schema. Mathlib's
`extract_goal` abstracts the local constants and hypotheses the subgoal depends on, and the kernel checks
the resulting theorem on its own before it enters the library. Later targets retrieve schemas by
identifier overlap with the open goal; the policy applies a schema by name, and premises it cannot supply
become new subgoals.
"""
from __future__ import annotations

import re
import threading
from dataclasses import dataclass, field
from typing import Dict, List

from .. import lean
from .lean_backend import indent
from .proofdag import ProofDAG

_NAME = re.compile(r"\bschema_\d+\b")


_KEYWORDS = {"theorem", "lemma", "fun", "by", "have", "let", "in", "at", "with", "Type", "Prop"}


def _idents(s: str) -> set:
    """Names of two or more characters and non-ASCII symbols such as ℕ, ≤ or ∑ (not Greek letters, which
    are usually variables)."""
    words = {w for w in re.findall(r"[A-Za-z_][A-Za-z0-9_'.]+", s) if w not in _KEYWORDS}
    return words | set(re.findall(r"[^\x00-\x7f\u0370-\u03ff\s]", s))


@dataclass
class Schema:
    name: str          # schema_<k>, numbered in the order of admission
    statement: str     # `theorem schema_<k> <binders> : <type>`
    decl: str          # the statement with its proof
    provenance: str    # the target it was extracted from


@dataclass
class SchemaLibrary:
    project: str
    header: str = "import Mathlib\n"
    timeout: int = 150
    max_per_target: int = 4
    schemas: Dict[str, Schema] = field(default_factory=dict)
    _seen: set = field(default_factory=set)
    _count: int = 0
    _lock: threading.Lock = field(default_factory=threading.Lock)

    def size(self) -> int:
        return len(self.schemas)

    def used_in(self, text: str) -> List[str]:
        """Names of library schemas that ``text`` applies, with their dependencies, in admission order."""
        todo, names = set(_NAME.findall(text)) & set(self.schemas), set()
        while todo:
            n = todo.pop()
            names.add(n)
            todo |= (set(_NAME.findall(self.schemas[n].decl)) & set(self.schemas)) - names - {n}
        return sorted(names, key=lambda n: int(n.split("_")[1]))

    def declarations(self, text: str) -> str:
        return "\n\n".join(self.schemas[n].decl for n in self.used_in(text))

    def extract(self, dag: ProofDAG, backend, target: str) -> List[Schema]:
        """Lift the closed subgoals of a solved ``dag`` into kernel-checked standalone theorems."""
        closed = dag.closed_set()
        edges = dag.chosen_edges(dag.root, closed)
        admitted: List[Schema] = []
        for nid in edges:
            if nid == dag.root or len(admitted) >= self.max_per_target:
                continue
            key = backend.extract_statement(dag, edges, nid)
            if not key or key in self._seen:
                continue
            proof = backend.render(dag, nid, edges)
            with self._lock:
                name = f"schema_{self._count}"
                self._count += 1
            statement = f"theorem {name} {key}"
            decl = statement + " := by\n" + indent(proof)
            src = self.header + "\n" + self.declarations(proof) + "\n\n" + decl + "\n"
            clean, _ax = lean.audit_axioms(self.project, src, name, self.timeout)
            if not clean:
                continue
            sch = Schema(name=name, statement=statement, decl=decl, provenance=target)
            with self._lock:
                if key in self._seen:
                    continue
                self._seen.add(key)
                self.schemas[name] = sch
            admitted.append(sch)
        return admitted

    def retrieve(self, goal: str, k: int = 5) -> List[Schema]:
        """The ``k`` schemas sharing the most identifiers with ``goal``."""
        g = _idents(goal)
        overlap = {n: len(_idents(s.statement.split(None, 2)[-1]) & g) for n, s in self.schemas.items()}
        hits = sorted((n for n in overlap if overlap[n]), key=lambda n: overlap[n], reverse=True)
        return [self.schemas[n] for n in hits[:k]]

    def prompt_block(self, goal: str, k: int = 5) -> str:
        hits = self.retrieve(goal, k)
        if not hits:
            return ""
        return ("Library lemmas available in this file (proved on earlier targets and checked by Lean):\n"
                + "\n".join(f"  {s.statement}" for s in hits))
