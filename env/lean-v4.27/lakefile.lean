/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Lake
open Lake DSL

-- Lean v4.27.0 + Mathlib v4.27.0 (rev a3a10db0e9d66acbebf76c5e6a135066525ac900).
-- Used for PutnamBench and IMO-LeanProofBench. Copy prooflib/ProofLib.lean here and run
-- `lake build ProofLib` so that `import ProofLib` resolves.
package «proofevolve_v427» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.27.0"

lean_lib «ProofLib»
