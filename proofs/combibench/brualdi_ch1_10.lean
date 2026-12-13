/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

structure IsMagicSquare {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Prop where
  mem : ∀ i j, M i j ∈ Finset.Icc 1 (n * n)
  pairwise : ∀ i j i' j', i ≠ i' ∨ j ≠ j' → M i j ≠ M i' j'
  same_sum : ∃ s, (∀ i, ∑ j, M i j = s) ∧ (∀ j, ∑ i, M i j = s) ∧ (∑ i, M i i.rev = s) ∧ ∑ i, M i i = s

/--
Verify that there is no magic square of order 2.
-/
theorem brualdi_ch1_10 : ¬∃ (M : Matrix (Fin 2) (Fin 2) ℕ), IsMagicSquare M := by
    rintro ⟨M, hmem, hpair, s, hrow, hcol, hdiag, hmain⟩
    have hr0 := hrow 0
    have hc0 := hcol 0
    simp [Fin.sum_univ_two] at hr0 hc0
    -- hr0 : M 0 0 + M 0 1 = s
    -- hc0 : M 0 0 + M 1 0 = s
    have hbc : M 0 1 = M 1 0 := by omega
    have := hpair 0 1 1 0 (by right; decide)
    exact this hbc
