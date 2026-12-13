/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Lake
open Lake DSL

-- Lean v4.24.0 + Mathlib v4.24.0 (rev f897ebcf72cd16f89ab4577d0c826cd14afaafc7).
-- Used for CombiBench, matching the toolchain pinned by the CombiBench repository.
package «proofevolve_v424» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`pp.proofs.withType, false⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.24.0"
