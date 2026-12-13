# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Compile Lean sources with `lake env lean` in a Lean project and audit their axioms."""
from __future__ import annotations

import os
import re
import subprocess
import tempfile

from .config import STD_AXIOMS

_ENV_CACHE: dict = {}


def lean_env(project: str) -> dict:
    """The environment of `lake env` in `project`, cached per project. The project root is added to
    LEAN_PATH as well, for a ProofLib.olean compiled there by hand."""
    if project not in _ENV_CACHE:
        r = subprocess.run(["lake", "env"], cwd=project, capture_output=True, text=True, timeout=300)
        e = dict(os.environ)
        for line in r.stdout.splitlines():
            if "=" in line and not line.startswith(" "):
                k, _, v = line.partition("=")
                e[k.strip()] = v.strip()
        e["LEAN_PATH"] = project + os.pathsep + e.get("LEAN_PATH", "")
        _ENV_CACHE[project] = e
    return _ENV_CACHE[project]


def compile_source(project: str, source: str, timeout: int = 150, allow_sorry: bool = False):
    """Compile `source` as a standalone Lean file in `project`.

    Returns ``(ok, diagnostics)``. With ``allow_sorry=False`` (default), success requires a clean exit
    with no error and no `sorry`. With ``allow_sorry=True`` (for type-checking a decomposition sketch),
    `sorry` placeholders are permitted; success only requires the absence of real errors.
    """
    env = lean_env(project)
    fd, path = tempfile.mkstemp(suffix=".lean", prefix="pe_", dir=project)
    try:
        with os.fdopen(fd, "w") as f:
            f.write(source)
        try:
            r = subprocess.run(
                ["lake", "env", "lean", "-Dlinter.all=false", path],
                cwd=project, env=env, capture_output=True, text=True, timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            return False, f"<timeout {timeout}s>"
        diag = (r.stdout + "\n" + r.stderr).strip()
        low = diag.lower()
        ok = (r.returncode == 0) and ("error" not in low)
        if not allow_sorry:
            ok = ok and ("sorry" not in low)
        return ok, diag
    finally:
        try:
            os.unlink(path)
        except OSError:
            pass


def audit_axioms(project: str, source: str, thm: str, timeout: int = 150):
    """Compile `source` with a trailing `#print axioms <thm>` and check the theorem depends only on the
    standard axioms. Returns ``(clean, axiom_list)``."""
    ok, diag = compile_source(project, source + f"\n\n#print axioms {thm}\n", timeout)
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", diag)
    ax = [a.strip() for a in m.group(1).split(",") if a.strip()] if m else []
    if "does not depend on any axioms" in diag:
        ax = []
    clean = ok and all(a in STD_AXIOMS for a in ax) and "sorryAx" not in diag
    return clean, ax


def assemble(prefix: str, body: str) -> str:
    """Glue a theorem prefix (ending just before `:= by`) to a proof body, re-indenting the body two
    spaces so it sits under the `by`."""
    body = re.sub(r"^\s*by\b", "", body.strip("\n")).lstrip("\n")
    ind = "\n".join(("  " + ln) if ln.strip() else ln for ln in body.splitlines())
    return prefix.rstrip() + " by\n" + ind + "\n"


def extract_body(reply: str, thm: str) -> str:
    """Pull the tactic block out of a model reply: prefer a fenced ```lean block, and if the model
    restated `theorem <thm> ... := by`, keep only what follows `:= by`."""
    m = re.search(r"```(?:lean\d?)?\s*(.*?)```", reply, re.S)
    code = (m.group(1) if m else reply).strip()
    a = code.find(f"theorem {thm}")
    if a < 0:
        for kw in ("theorem ", "lemma ", "example "):
            a = code.find(kw)
            if a >= 0:
                break
    if a >= 0:
        after = code[a:]
        j = after.find(":= by")
        if j >= 0:
            return after[j + 5:].strip("\n")
        j = after.find(":=")
        if j >= 0:
            return after[j + 2:].strip("\n")
    return code.strip("\n")
