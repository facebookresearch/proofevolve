# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""ProofLib: 158 general lemmas in ten namespaces (``prooflib/ProofLib.lean``). Its catalog goes into the
system prompt, so the model can use a lemma by name, for example ``ProofLib.divis_mod.dvd_mul_dvd``."""
from __future__ import annotations

from functools import lru_cache
from pathlib import Path

_CATALOG_PATH = Path(__file__).resolve().parent.parent / "prooflib" / "library_catalog.txt"


@lru_cache(maxsize=1)
def catalog() -> str:
    """The human-readable lemma catalog (name + signature per line, grouped by namespace)."""
    return _CATALOG_PATH.read_text()
