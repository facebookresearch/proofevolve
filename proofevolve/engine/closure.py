# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Verified closure rho, computed from the kernel-accepted edges of a proof DAG.

A closed node has value 1, an open node without edges has value 0, an OR node takes its best edge, and an
edge averages its subgoals with uniform weights. So rho lies in [0, 1] and equals 1 exactly when the root
is closed.
"""
from __future__ import annotations

from typing import Dict, FrozenSet, Optional

from .proofdag import ProofDAG


def depths(dag: ProofDAG) -> Dict[int, int]:
    """Breadth-first depth of every node reachable from the root."""
    depth = {dag.root: 0}
    layer = [dag.root]
    while layer:
        nxt = []
        for n in layer:
            for e in dag.edges_from.get(n, []):
                for c in e.children:
                    if c not in depth:
                        depth[c] = depth[n] + 1
                        nxt.append(c)
        layer = nxt
    return depth


def rho(dag: ProofDAG, closed: Optional[FrozenSet[int]] = None, node: Optional[int] = None,
        force_closed: FrozenSet[int] = frozenset()) -> float:
    """Closure of ``dag`` at the root, or at ``node``; ``force_closed`` counts extra nodes as closed."""
    closed = (dag.closed_set() if closed is None else closed) | force_closed
    memo: Dict[int, float] = {}

    def val(n: int, stack: frozenset) -> float:
        if n in closed:
            return 1.0
        if n in memo:
            return memo[n]
        if n in stack:  # goals shared by text can form a cycle
            return 0.0
        best = 0.0
        for e in dag.edges_from.get(n, []):
            if not e.children:
                best = 1.0
                break
            best = max(best, sum(val(c, stack | {n}) for c in e.children) / len(e.children))
        memo[n] = best
        return best

    return val(dag.root if node is None else node, frozenset())


def counterfactual_gain(dag: ProofDAG, node: int) -> float:
    """Increase of the root closure if ``node`` were closed now; the scheduler expands the largest."""
    closed = dag.closed_set()
    return rho(dag, closed, force_closed=frozenset({node})) - rho(dag, closed)


def binary_verdict(dag: ProofDAG) -> float:
    """1 if the root is closed, else 0 (the fitness of the no-closure ablation)."""
    return 1.0 if dag.is_complete() else 0.0
