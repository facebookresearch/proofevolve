# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""ProofEvolve: an evolutionary search in which a language model proposes proof steps and the Lean kernel
checks every step. The search lives in :mod:`proofevolve.engine`; :mod:`proofevolve.run_evolve` runs it on
a benchmark."""

__version__ = "0.1.0"
