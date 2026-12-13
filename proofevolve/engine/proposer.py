# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""The LLM policy: for an open goal and an operator, it proposes one edge as a Lean tactic block.

The reply is parsed into subgoals (`have <name> : <statement> := by sorry` lines) and closing tactics.
Operators: decompose (introduce subgoals or close directly), recombine (apply a library schema),
repair (correct a rejected proposal from its Lean error), and close.
"""
from __future__ import annotations

import re
from collections import namedtuple
from typing import Optional

from ..library import catalog

# one proposal: the parsed edge, the raw reply, its USD cost and token count, and the user prompt sent
Proposal = namedtuple("Proposal", ["spec", "reply", "cost", "tokens", "prompt"])

_OUT = "Output ONLY a Lean tactic block (no theorem signature, no prose, no markdown fences)."
_HAVE_SORRY = re.compile(r"^\s*have\s+([A-Za-z_][\w']*)\s*:\s*(.+?)\s*:=\s*by\s+sorry\s*$")
_SUBGOALS = ("introduce each intermediate result as `have <name> : <statement> := by sorry` "
             "(one per line, statement on a single line), then write the closing tactics")


def _system(theorem: str) -> str:
    """The system prompt; the ProofLib catalog is included only when the problem imports ProofLib."""
    if "import ProofLib" not in theorem:
        return ("You are an expert Lean 4 (Mathlib) theorem prover. The file has `import Mathlib`. "
                "You may use any Mathlib lemma by its full name. " + _OUT)
    return ("You are an expert Lean 4 (Mathlib) theorem prover. The file has `import Mathlib` and "
            "`import ProofLib`. You may use any Mathlib or ProofLib lemma by its full name. " + _OUT
            + "\n\nProofLib catalog (general lemmas checked by Lean):\n" + catalog())


def extract_block(reply: str) -> str:
    m = re.search(r"```(?:lean\d?)?\s*(.*?)```", reply, re.S)
    code = (m.group(1) if m else reply).strip()
    j = code.find(":= by")
    if code.startswith(("theorem ", "lemma ", "example ")) and j >= 0:
        code = code[j + 5:]
    return code.strip("\n")


def parse_edge(block: str) -> dict:
    """Split a tactic block into subgoals (`have ... := by sorry` lines) and the closing tactics."""
    haves, rest = [], []
    for ln in block.splitlines():
        m = _HAVE_SORRY.match(ln)
        if m:
            haves.append((m.group(1), m.group(2).strip()))
        else:
            rest.append(ln)
    closing = "\n".join(rest).strip("\n")
    if haves and closing:
        return {"haves": haves, "closing": closing, "block": block}
    return {"haves": [], "closing": block, "block": block}


class EnginePolicy:
    def __init__(self, model, max_tokens: int = 8000):
        self.model = model
        self.max_tokens = max_tokens

    def propose(self, theorem: str, goal: str, operator: str, schemas_block: str = "",
                error: Optional[str] = None, prev: Optional[str] = None) -> Proposal:
        ctx = (f"Target theorem:\n```lean\n{theorem} by\n```\n\n"
               f"Current open subgoal:\n```lean\n{goal}\n```\n\n")
        lib = schemas_block + "\n\n" if schemas_block else ""
        if operator == "repair":
            user = (ctx + "Your previous attempt was rejected by Lean:\n```lean\n" + (prev or "")
                    + "\n```\nLean error:\n```\n" + (error or "")[-1500:] + "\n```\n"
                    "Return a corrected tactic block. Either close the subgoal directly, or " + _SUBGOALS + ".")
        elif operator == "recombine":
            user = (ctx + lib + "Prove this subgoal by applying one of the library lemmas above by name, "
                    "for example `exact schema_3 _ h` or `refine schema_3 ?_ h`. For each premise of the lemma "
                    "that is not already available, " + _SUBGOALS + ".")
        elif operator == "close":
            user = ctx + "Close this subgoal directly. Output the complete tactic block, with no `sorry`."
        else:
            user = (ctx + lib + "Make progress by decomposing: " + _SUBGOALS + ". If the subgoal is easy, "
                    "close it directly with a complete tactic block instead, with no `sorry`.")
        reply, usage = self.model.chat([{"role": "system", "content": _system(theorem)},
                                        {"role": "user", "content": user}], max_tokens=self.max_tokens)
        return Proposal(spec=parse_edge(extract_block(reply)), reply=reply, cost=usage["usd"],
                        tokens=usage["in"] + usage["out"], prompt=user)
