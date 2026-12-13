# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""The proof DAG: an AND/OR hypergraph of Lean goals.

A node is a goal, identified by its statement text. An edge is one accepted proposal from a goal to the
subgoals it introduces. Edges out of one node are alternatives (OR), the subgoals of one edge must all be
proved (AND), and a node is closed when some edge out of it has all its subgoals closed.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, FrozenSet, List, Optional, Tuple


@dataclass(frozen=True)
class Edge:
    parent: int
    family: str                          # "decompose", "close", "recombine" or "repair"
    haves: Tuple[Tuple[str, str], ...]   # (name, statement) of each subgoal, rendered as `have` lines
    closing: str                         # tactics that prove the parent from the subgoals
    children: Tuple[int, ...]            # node ids of the subgoals, in the order of `haves`
    schemas: Tuple[str, ...] = ()        # library schemas the edge applies


@dataclass
class ProofDAG:
    root: int = 0
    goals: Dict[int, str] = field(default_factory=dict)
    edges_from: Dict[int, List[Edge]] = field(default_factory=dict)
    _by_goal: Dict[str, int] = field(default_factory=dict)

    def add_goal(self, goal: str) -> int:
        if goal not in self._by_goal:
            nid = len(self.goals)
            self.goals[nid] = goal
            self._by_goal[goal] = nid
        return self._by_goal[goal]

    def set_root(self, goal: str) -> int:
        self.root = self.add_goal(goal)
        return self.root

    def add_edge(self, edge: Edge) -> None:
        edges = self.edges_from.setdefault(edge.parent, [])
        if edge not in edges:
            edges.append(edge)

    def edges(self):
        return (e for es in self.edges_from.values() for e in es)

    def closed_set(self) -> FrozenSet[int]:
        """Least fixpoint of "some edge has all its subgoals closed"."""
        closed: set = set()
        changed = True
        while changed:
            changed = False
            for nid in self.goals:
                if nid not in closed and any(all(c in closed for c in e.children)
                                             for e in self.edges_from.get(nid, [])):
                    closed.add(nid)
                    changed = True
        return frozenset(closed)

    def is_complete(self, closed: Optional[FrozenSet[int]] = None) -> bool:
        return self.root in (self.closed_set() if closed is None else closed)

    def frontier(self, closed: Optional[FrozenSet[int]] = None) -> List[int]:
        """Open goals with no outgoing edge yet."""
        closed = self.closed_set() if closed is None else closed
        return [n for n in self.goals if n not in closed and not self.edges_from.get(n)]

    def chosen_edges(self, nid: int, closed: Optional[FrozenSet[int]] = None) -> Dict[int, Edge]:
        """One closing edge per node of a closed sub-proof of ``nid`` (empty if ``nid`` is open)."""
        closed = self.closed_set() if closed is None else closed
        chosen: Dict[int, Edge] = {}

        def rec(n: int) -> None:
            if n in chosen:
                return
            for e in self.edges_from.get(n, []):
                if all(c in closed for c in e.children):
                    chosen[n] = e
                    for c in e.children:
                        rec(c)
                    return

        if nid in closed:
            rec(nid)
        return chosen

    def best_edge(self, nid: int) -> Optional[Edge]:
        """The edge out of ``nid`` with the highest closure, used to render an incomplete proof."""
        from .closure import rho
        edges = self.edges_from.get(nid, [])
        if not edges:
            return None
        closed = self.closed_set()

        def value(e: Edge) -> float:
            if not e.children:
                return 1.0
            return sum(rho(self, closed=closed, node=c) for c in e.children) / len(e.children)

        return max(edges, key=value)

    def copy(self) -> "ProofDAG":
        return ProofDAG(root=self.root, goals=dict(self.goals),
                        edges_from={k: list(v) for k, v in self.edges_from.items()},
                        _by_goal=dict(self._by_goal))
