# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""A per-provider USD spend cap for API calls.

Spend is estimated from the token counts the API reports and the PRICES table, and it is kept in
``.api_spend.json`` so that it accumulates across runs. A call that would pass the cap raises
:class:`BudgetExceeded`.
"""
from __future__ import annotations

import json
import threading
from dataclasses import dataclass
from pathlib import Path
from typing import Dict

_SPEND_FILE = Path(__file__).resolve().parent.parent / ".api_spend.json"
_SPEND_LOCK = threading.Lock()  # serialize the read-modify-write of the spend file across worker threads

# USD per 1M tokens (input, output). Update to your provider's current prices.
PRICES: Dict[str, tuple] = {
    "gpt-4o-mini": (0.15, 0.60),
    "gpt-4o": (2.50, 10.0),
    "o4-mini": (1.10, 4.40),
    "claude-haiku-4-5-20251001": (1.0, 5.0),
    "claude-sonnet-4-6": (3.0, 15.0),
    "claude-opus-4-8": (5.0, 25.0),
    "gemini-2.5-pro": (1.25, 10.0),
    "gemini-2.5-flash": (0.30, 2.50),
}
DEFAULT_PRICE = (3.0, 15.0)


class BudgetExceeded(RuntimeError):
    pass


def _load() -> Dict[str, float]:
    if _SPEND_FILE.exists():
        try:
            return json.loads(_SPEND_FILE.read_text())
        except Exception:
            return {}
    return {}


def _save(d: Dict[str, float]) -> None:
    _SPEND_FILE.write_text(json.dumps(d, indent=2))


def estimate_usd(model: str, in_tokens: int, out_tokens: int) -> float:
    pin, pout = PRICES.get(model, DEFAULT_PRICE)
    return pin * in_tokens / 1e6 + pout * out_tokens / 1e6


@dataclass
class Budget:
    """Per-provider cumulative spend cap."""

    provider: str            # "openai" | "anthropic" | "gemini"
    cap_usd: float = 20.0

    def spent(self) -> float:
        return _load().get(self.provider, 0.0)

    def charge(self, usd: float) -> None:
        with _SPEND_LOCK:
            d = _load()
            new = d.get(self.provider, 0.0) + usd
            if new > self.cap_usd:
                raise BudgetExceeded(
                    f"{self.provider} spend ${new:.4f} would exceed cap ${self.cap_usd:.2f}; aborting call")
            d[self.provider] = new
            _save(d)

    def precheck(self, model: str, in_tokens: int, out_tokens: int) -> None:
        if self.spent() + estimate_usd(model, in_tokens, out_tokens) > self.cap_usd:
            raise BudgetExceeded(
                f"{self.provider} cap ${self.cap_usd:.2f} reached (spent ${self.spent():.4f})")
