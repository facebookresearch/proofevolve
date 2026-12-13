# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Chat clients for OpenAI, Anthropic and Gemini (OpenAI-compatible endpoint), with a spend cap.

API keys are read from the environment or a local ``.env`` file and are never logged.
"""
from __future__ import annotations

import os
import time
from typing import List, Optional, Tuple

from .budget import Budget, estimate_usd

GEMINI_BASE_URL = "https://generativelanguage.googleapis.com/v1beta/openai/"

_TRANSIENT = ("APIConnectionError", "APITimeoutError", "InternalServerError",
              "RateLimitError", "RemoteProtocolError", "APIStatusError")


def _load_dotenv() -> None:
    """Populate provider API keys from a local ``.env`` (repo root) if not already set."""
    if all(os.environ.get(k) for k in ("OPENAI_API_KEY", "ANTHROPIC_API_KEY", "GEMINI_API_KEY")):
        return
    env = os.path.join(os.path.dirname(__file__), "..", ".env")
    if os.path.exists(env):
        for line in open(env):
            line = line.strip()
            if "=" in line and not line.startswith("#"):
                k, _, v = line.partition("=")
                os.environ.setdefault(k.strip().removeprefix("export ").strip(), v.strip().strip("'\""))


class ProverModel:
    """A budget-gated chat model. Providers: ``openai``, ``anthropic``, ``gemini``."""

    _DEFAULT_MODEL = {
        "openai": "gpt-4o-mini",
        "anthropic": "claude-haiku-4-5-20251001",
        "gemini": "gemini-2.5-flash",
    }

    def __init__(self, provider: str, model: str = "", cap_usd: float = 20.0,
                 temperature: float = 0.7, max_tokens: int = 8000, reasoning_effort: str = ""):
        _load_dotenv()
        self.provider = provider
        self.model = model or self._DEFAULT_MODEL.get(provider, "gpt-4o-mini")
        self.budget = Budget(provider, cap_usd=cap_usd)
        self.temperature = temperature
        self.max_tokens = max_tokens
        self.reasoning_effort = reasoning_effort  # OpenAI-compatible reasoning models: low/medium/high
        self._cli = None

    def _cached_client(self):
        """One SDK client per instance, shared by worker threads."""
        if self._cli is None:
            if self.provider == "gemini":
                from openai import OpenAI
                self._cli = OpenAI(api_key=os.environ["GEMINI_API_KEY"], base_url=GEMINI_BASE_URL,
                                   timeout=600.0, max_retries=2)
            elif self.provider == "openai":
                from openai import OpenAI
                self._cli = OpenAI(api_key=os.environ["OPENAI_API_KEY"], timeout=600.0, max_retries=2)
            elif self.provider == "anthropic":
                import anthropic
                self._cli = anthropic.Anthropic(api_key=os.environ["ANTHROPIC_API_KEY"],
                                                timeout=600.0, max_retries=2)
            else:
                raise ValueError(f"unknown provider {self.provider}")
        return self._cli

    def _with_retry(self, call):
        for attempt in range(4):
            try:
                return call()
            except Exception as e:  # noqa: BLE001 - retry only transient errors, re-raise the rest
                if type(e).__name__ in _TRANSIENT and attempt < 3:
                    time.sleep(3 * (attempt + 1))
                    continue
                raise

    def _charge(self, n_in: int, n_out: int) -> dict:
        usd = estimate_usd(self.model, n_in, n_out)
        self.budget.charge(usd)
        return {"in": n_in, "out": n_out, "usd": usd}

    def chat(self, messages: List[dict], max_tokens: Optional[int] = None,
             temperature: Optional[float] = None) -> Tuple[str, dict]:
        """One completion over an OpenAI-style message list. Returns the reply text and its usage
        (``in`` and ``out`` tokens as reported by the API, and the estimated ``usd``)."""
        mt = max_tokens or self.max_tokens
        temp = self.temperature if temperature is None else temperature
        # reasoning models spend hidden tokens from the output budget, so give them headroom
        is_openai_reasoning = self.provider == "openai" and self.model.startswith("o")
        is_gemini_thinking = self.provider == "gemini" and "2.5-pro" in self.model
        out_budget = max(mt, 24000) if (is_openai_reasoning or is_gemini_thinking) else mt
        approx_in = sum(len(m.get("content", "")) for m in messages) // 3 + 200
        self.budget.precheck(self.model, in_tokens=approx_in, out_tokens=out_budget)

        if self.provider in ("openai", "gemini"):
            client = self._cached_client()
            if is_openai_reasoning:
                kw = dict(model=self.model, max_completion_tokens=out_budget, messages=messages)
            else:
                kw = dict(model=self.model, max_tokens=out_budget, temperature=temp, messages=messages)
            if self.reasoning_effort:
                kw["reasoning_effort"] = self.reasoning_effort
            r = self._with_retry(lambda: client.chat.completions.create(**kw))
            usage = self._charge(r.usage.prompt_tokens, r.usage.completion_tokens)
            return r.choices[0].message.content or "", usage

        if self.provider == "anthropic":
            client = self._cached_client()
            sys = "\n\n".join(m["content"] for m in messages if m["role"] == "system")
            conv = [{"role": m["role"], "content": m["content"]} for m in messages if m["role"] != "system"]
            akw = dict(model=self.model, max_tokens=out_budget, system=sys, messages=conv, temperature=temp)
            r = self._with_retry(lambda: client.messages.create(**akw))
            usage = self._charge(r.usage.input_tokens, r.usage.output_tokens)
            return "".join(b.text for b in r.content if getattr(b, "type", "") == "text"), usage

        raise ValueError(f"unknown provider {self.provider}")
