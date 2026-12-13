/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

def invNum {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ x ∈ Equiv.Perm.finPairsLT n, if σ x.fst ≤ σ x.snd then 1 else 0

/--
Show that the largest number of inversions of a permutation of ${1, 2, ... , n}$ equals $\frac{n(n -1)}{2}$.
-/
theorem brualdi_ch4_9 (n : ℕ) :
    IsGreatest {k | ∃ σ : Equiv.Perm (Fin n), k = invNum σ} (n * (n - 1) / 2) := by
  have hcard : (Equiv.Perm.finPairsLT n).card = n * (n - 1) / 2 := by
    rw [Equiv.Perm.finPairsLT, Finset.card_sigma]
    simp only [Finset.card_attachFin, Finset.card_range]
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
  constructor
  · refine ⟨Fin.revPerm, ?_⟩
    unfold invNum
    rw [← hcard, Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Equiv.Perm.mem_finPairsLT] at hx
    simp only [Fin.revPerm_apply]
    rw [if_pos]
    rw [Fin.rev_le_rev]
    exact le_of_lt hx
  · rintro k ⟨σ, rfl⟩
    unfold invNum
    have hle : ∀ x ∈ Equiv.Perm.finPairsLT n,
        (if σ x.fst ≤ σ x.snd then 1 else 0) ≤ 1 := by
      intro x _
      split <;> simp
    calc ∑ x ∈ Equiv.Perm.finPairsLT n, (if σ x.fst ≤ σ x.snd then 1 else 0)
        ≤ ∑ _x ∈ Equiv.Perm.finPairsLT n, 1 := Finset.sum_le_sum hle
      _ = (Equiv.Perm.finPairsLT n).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = n * (n - 1) / 2 := hcard
