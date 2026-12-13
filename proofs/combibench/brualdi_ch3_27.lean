/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

/--
A collection of subsets of ${1,2, \ldots, n}$ has the property that each pair of subsets has at least one element in common. Prove that there are at most $2^{n-1}$ subsets in the collection.
-/
theorem brualdi_ch3_27 (n : ℕ) (hn : n ≥ 1)
    (subsets : Set (Set (Set.Icc 1 n)))
    (cond : ∀ S ∈ subsets, ∀ T ∈ subsets, (S ∩ T).Nonempty) :
    ∃ (m : ℕ), m ≤ 2 ^ (n - 1) ∧ Nonempty (Fin m ≃ subsets) := by
    classical
    refine ⟨Fintype.card subsets, ?_, ⟨(Fintype.equivFin subsets).symm⟩⟩
    -- The intersecting family bound
    have hInt : (subsets : Set (Set (Set.Icc 1 n))).Intersecting := by
      intro a ha b hb
      rw [Set.not_disjoint_iff_nonempty_inter]
      exact cond a ha b hb
    have hInt' : ((subsets.toFinset : Finset (Set (Set.Icc 1 n))) : Set (Set (Set.Icc 1 n))).Intersecting := by
      rw [Set.coe_toFinset]
      exact hInt
    have hcard : 2 * subsets.toFinset.card ≤ Fintype.card (Set (Set.Icc 1 n)) :=
      Set.Intersecting.card_le hInt'
    rw [Set.toFinset_card] at hcard
    have hcardIcc : Fintype.card (Set.Icc 1 n) = n := by
      rw [Fintype.card_Icc]
      simp [Nat.card_Icc]
    rw [Fintype.card_set, hcardIcc] at hcard
    have h2 : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 from (Nat.succ_pred_eq_of_pos hn).symm]
      rw [pow_succ]
      ring
    rw [h2] at hcard
    exact Nat.le_of_mul_le_mul_left hcard Nat.two_pos
