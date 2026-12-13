# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Per-target JSONL trace with one record per search iteration."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Optional


class Tracer:
    def __init__(self, trace_dir: Optional[str], target: str):
        self.target = target
        self.path = None
        if trace_dir:
            Path(trace_dir).mkdir(parents=True, exist_ok=True)
            self.path = Path(trace_dir) / f"{target}.jsonl"
            self.path.write_text("")

    def log(self, **rec) -> None:
        if self.path is not None:
            rec.setdefault("target", self.target)
            with open(self.path, "a") as f:
                f.write(json.dumps(rec, default=str) + "\n")
