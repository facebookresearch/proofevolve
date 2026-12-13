# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Check one proof body (the tactics after `:= by`) against a benchmark statement.

  python -m proofevolve.verify --benchmark putnam <problem_name> <proof_body_file>

Prints VERIFIED / COMPILE-ERROR (+diagnostics) / REJECTED (sorry/admit) / AXIOM-UNCLEAN.
"""
from __future__ import annotations

import argparse

from . import datasets, lean


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--benchmark", choices=list(datasets.BENCHMARKS), required=True)
    ap.add_argument("name")
    ap.add_argument("body_file")
    ap.add_argument("--timeout", type=int, default=180)
    args = ap.parse_args()

    loader, _ = datasets.BENCHMARKS[args.benchmark]
    prob = loader([args.name])[0]
    body = lean.extract_body(open(args.body_file).read(), prob["thm"])
    if "sorry" in body or "admit" in body:
        print("REJECTED: proof contains sorry/admit")
        return

    project = datasets.project_for(args.benchmark)
    src = lean.assemble(prob["prefix"], body)
    ok, diag = lean.compile_source(project, src, args.timeout)
    if not ok:
        print("COMPILE-ERROR")
        print(diag[-1800:])
        return
    clean, ax = lean.audit_axioms(project, src, prob["thm"], args.timeout)
    print("VERIFIED" if clean else "AXIOM-UNCLEAN: " + str(ax))


if __name__ == "__main__":
    main()
