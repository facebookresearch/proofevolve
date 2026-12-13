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
The father has six sons and ten identical, indistinguishable balls. How many ways can he give the balls to his sons if everyone gets at least one?
-/
theorem hackmath_9 (sols : Finset (Fin 6 → ℕ))
    (h_sols : ∀ f, f ∈ sols ↔ ((∀ i, f i > 0) ∧ (∑ i, f i = 10))) :
    sols.card = ((126) : ℕ ) := by
    have hcard : (Finset.Nat.antidiagonalTuple 6 4).card = 126 := by
      set_option maxRecDepth 4000 in decide
    rw [← hcard]
    apply Finset.card_bij' (fun (f : Fin 6 → ℕ) _ => fun j => f j - 1)
      (fun (g : Fin 6 → ℕ) _ => fun j => g j + 1)
    · -- forward maps into antidiagonalTuple
      intro f hf
      rw [h_sols] at hf
      obtain ⟨hpos, hsum⟩ := hf
      rw [Finset.Nat.mem_antidiagonalTuple]
      have hstep : ∀ i, f i = (f i - 1) + 1 := by
        intro i
        have := hpos i
        omega
      have : ∑ i, f i = ∑ i, ((f i - 1) + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hstep i
      rw [Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega
    · -- backward maps into sols
      intro g hg
      rw [Finset.Nat.mem_antidiagonalTuple] at hg
      rw [h_sols]
      constructor
      · intro i
        omega
      · rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
    · -- left inverse
      intro f hf
      rw [h_sols] at hf
      obtain ⟨hpos, _⟩ := hf
      funext j
      simp only []
      have := hpos j
      omega
    · -- right inverse
      intro g hg
      funext j
      simp only []
      omega
