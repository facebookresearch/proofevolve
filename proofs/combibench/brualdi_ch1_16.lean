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

abbrev replace {n : ℕ}: Matrix (Fin n) (Fin n) ℕ → Matrix (Fin n) (Fin n) ℕ :=
  fun A i j ↦ n^2 + 1 - A i j

/--
Show that the result of replacing every integer a in a magic square of order n with $n^2 + 1 − a$ is a magic square of order n.
-/
theorem brualdi_ch1_16 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (hM : IsMagicSquare M) :
    IsMagicSquare (replace M) := by
    obtain ⟨hmem, hpair, s, hrow, hcol, hdiag1, hdiag2⟩ := hM
    -- key summation lemma
    have key : ∀ (g : Fin n → ℕ), (∀ k, g k ≤ n ^ 2) →
        ∑ k, (n ^ 2 + 1 - g k) = n * (n ^ 2 + 1) - ∑ k, g k := by
      intro g hg
      have hbnd : ∀ x ∈ (Finset.univ : Finset (Fin n)), g x ≤ (fun _ => n ^ 2 + 1) x := by
        intro x _
        show g x ≤ n ^ 2 + 1
        have := hg x
        omega
      rw [Finset.sum_tsub_distrib Finset.univ (f := fun _ => n ^ 2 + 1) (g := g) hbnd]
      have hconst : ∑ _x : Fin n, (n ^ 2 + 1) = n * (n ^ 2 + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hconst]
    refine ⟨?_, ?_, ?_⟩
    · -- mem
      intro i j
      have h := hmem i j
      simp only [Finset.mem_Icc] at h ⊢
      obtain ⟨h1, h2⟩ := h
      show 1 ≤ n ^ 2 + 1 - M i j ∧ n ^ 2 + 1 - M i j ≤ n * n
      rw [pow_two] at *
      constructor
      · omega
      · omega
    · -- pairwise
      intro i j i' j' hne
      have hne' := hpair i j i' j' hne
      have ha := hmem i j
      have hb := hmem i' j'
      simp only [Finset.mem_Icc] at ha hb
      show n ^ 2 + 1 - M i j ≠ n ^ 2 + 1 - M i' j'
      rw [pow_two] at *
      omega
    · -- same_sum
      have hbound : ∀ i j, M i j ≤ n ^ 2 := by
        intro i j
        have := hmem i j
        simp only [Finset.mem_Icc] at this
        rw [pow_two]
        exact this.2
      refine ⟨n * (n ^ 2 + 1) - s, ?_, ?_, ?_, ?_⟩
      · intro i
        show ∑ j, (n ^ 2 + 1 - M i j) = n * (n ^ 2 + 1) - s
        rw [key (fun j => M i j) (fun j => hbound i j), hrow i]
      · intro j
        show ∑ i, (n ^ 2 + 1 - M i j) = n * (n ^ 2 + 1) - s
        rw [key (fun i => M i j) (fun i => hbound i j), hcol j]
      · show ∑ i, (n ^ 2 + 1 - M i i.rev) = n * (n ^ 2 + 1) - s
        rw [key (fun i => M i i.rev) (fun i => hbound i i.rev), hdiag1]
      · show ∑ i, (n ^ 2 + 1 - M i i) = n * (n ^ 2 + 1) - s
        rw [key (fun i => M i i) (fun i => hbound i i), hdiag2]
