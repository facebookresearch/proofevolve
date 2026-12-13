# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""The behavior descriptor b(D): binned depth, dominant tactic family, and the schema-index region used."""
from __future__ import annotations

from collections import Counter
from typing import Tuple

from .closure import depths
from .proofdag import ProofDAG

FAMILIES = ("decompose", "close", "recombine", "repair")


def behavior(dag: ProofDAG, depth_cap: int = 6, region_size: int = 8, regions: int = 3) -> Tuple[int, int, int]:
    counts = Counter(e.family for e in dag.edges())
    family = FAMILIES.index(max(FAMILIES, key=lambda f: counts[f])) if counts else len(FAMILIES)
    depth = min(max(depths(dag).values(), default=0), depth_cap)
    used = sorted(int(s.rsplit("_", 1)[1]) for e in dag.edges() for s in e.schemas)
    region = 0 if not used else 1 + min(used[0] // region_size, regions - 1)
    return (depth, family, region)
