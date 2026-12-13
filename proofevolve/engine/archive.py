# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""The behaviorally indexed archive (MAP-Elites): at most one proof DAG per behavior cell.

A cell keeps the DAG with the highest verified closure, and parents are drawn across cells by a
Boltzmann rule over closure with temperature ``tau``.
"""
from __future__ import annotations

import math
import random
from dataclasses import dataclass, field
from typing import Dict, Optional, Tuple

from .descriptor import behavior
from .proofdag import ProofDAG


@dataclass
class Individual:
    dag: ProofDAG
    fitness: float
    cell: Tuple[int, ...]


@dataclass
class Archive:
    single_elite: bool = False   # ablation: one global elite instead of one per cell
    cells: Dict[Tuple[int, ...], Individual] = field(default_factory=dict)

    def add(self, dag: ProofDAG, fitness: float) -> bool:
        """Insert on a strict improvement in the cell; the single elite may also move on ties."""
        cell = (0,) if self.single_elite else behavior(dag)
        cur = self.cells.get(cell)
        if cur is None or fitness > cur.fitness or (self.single_elite and fitness >= cur.fitness):
            self.cells[cell] = Individual(dag, fitness, cell)
            return True
        return False

    def select(self, rng: random.Random, tau: float) -> Optional[Individual]:
        if not self.cells:
            return None
        inds = list(self.cells.values())
        top = max(i.fitness for i in inds)
        weights = [math.exp((i.fitness - top) / tau) for i in inds]
        return rng.choices(inds, weights=weights, k=1)[0]

    def best(self) -> Optional[Individual]:
        return max(self.cells.values(), key=lambda i: i.fitness) if self.cells else None
