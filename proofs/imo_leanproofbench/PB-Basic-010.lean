/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The theorem statement and the comment above it are from IMO-LeanProofBench
and keep their CC BY 4.0 license; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib
import ProofLib

/-
The numbers $\{ 1, 2, 3, \ldots , 2022 \}$ are partitioned into two sets $A$ and $B$ of size $1011$ each. Let $S_{AB}$ denote the set of all pairs $(a, b) \in A \times B$ where $a < b$, and let $S_{BA}$ denote the set of all pairs $(a, b) \in A \times B$ where $b < a$.

Prove that $\sum_{(a, b) \in S_{AB}} (b - a) \neq \sum_{(a, b) \in S_{BA}} (a - b)$."
-/

theorem PBBasic010 (A B : Finset ℕ) (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc 1 2022)
    (ha : A.card = 1011) (hb : B.card = 1011) :
    -- we don't need to do the restriction to S_AB / S_BA, it corresponds to
    -- natural number subtraction in Lean, because if a > b, then b - a = 0
    ∑ a ∈ A, ∑ b ∈ B, (b - a : ℕ) ≠
    ∑ a ∈ A, ∑ b ∈ B, (a - b : ℕ) := by
  intro hEq
  have hZ : (∑ a ∈ A, ∑ b ∈ B, ((b - a : ℕ) : ℤ)) = ∑ a ∈ A, ∑ b ∈ B, ((a - b : ℕ) : ℤ) := by
    have h2 : ((∑ a ∈ A, ∑ b ∈ B, (b - a : ℕ) : ℕ) : ℤ)
        = ((∑ a ∈ A, ∑ b ∈ B, (a - b : ℕ) : ℕ) : ℤ) := by
      exact_mod_cast congrArg (fun n : ℕ => (n : ℤ)) hEq
    push_cast at h2
    exact h2
  have hDiff : (∑ a ∈ A, ∑ b ∈ B, ((b : ℤ) - (a : ℤ))) = 0 := by
    have hkey : ∀ a ∈ A, ∀ b ∈ B, ((b : ℤ) - (a : ℤ))
        = ((b - a : ℕ) : ℤ) - ((a - b : ℕ) : ℤ) := by
      intro a _ b _
      omega
    calc (∑ a ∈ A, ∑ b ∈ B, ((b : ℤ) - (a : ℤ)))
        = ∑ a ∈ A, ∑ b ∈ B, (((b - a : ℕ) : ℤ) - ((a - b : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          exact hkey a ha b hb
      _ = (∑ a ∈ A, ∑ b ∈ B, ((b - a : ℕ) : ℤ)) - ∑ a ∈ A, ∑ b ∈ B, ((a - b : ℕ) : ℤ) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a ha
          rw [← Finset.sum_sub_distrib]
      _ = 0 := by rw [hZ]; ring
  have hEval : (∑ a ∈ A, ∑ b ∈ B, ((b : ℤ) - (a : ℤ)))
      = (A.card : ℤ) * (∑ b ∈ B, (b : ℤ)) - (B.card : ℤ) * (∑ a ∈ A, (a : ℤ)) := by
    have hrow : (∑ a ∈ A, ∑ b ∈ B, ((b : ℤ) - (a : ℤ)))
        = ∑ a ∈ A, ((∑ b ∈ B, (b : ℤ)) - (B.card : ℤ) * (a : ℤ)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hEval, ha, hb] at hDiff
  -- Value of the total sum, as naturals, computed via range.
  have hIccNat : (∑ x ∈ Finset.Icc 1 2022, x) = 1011 * 2023 := by
    have hset : Finset.range 2023 = insert 0 (Finset.Icc 1 2022) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 2022 := by
      simp
    have hrng : (∑ i ∈ Finset.range 2023, i) = ∑ x ∈ Finset.Icc 1 2022, x := by
      rw [hset, Finset.sum_insert hnotmem, zero_add]
    have h2 : (∑ i ∈ Finset.range 2023, i) * 2 = 2023 * 2022 := by
      rw [Finset.sum_range_id_mul_two]
    omega
  -- The total over A ∪ B equals the total over Icc, as naturals.
  have hTotalNat : (∑ a ∈ A, a) + (∑ b ∈ B, b) = 1011 * 2023 := by
    have hu : (∑ x ∈ (A ∪ B), x) = ∑ x ∈ Finset.Icc 1 2022, x := by
      rw [hunion]
    rw [Finset.sum_union hdisj] at hu
    rw [hu, hIccNat]
  -- Cast the total to ℤ so we can combine with hDiff.
  have hTotalZ : (∑ a ∈ A, (a : ℤ)) + (∑ b ∈ B, (b : ℤ)) = 1011 * 2023 := by
    have h : ((∑ a ∈ A, a : ℕ) : ℤ) + ((∑ b ∈ B, b : ℕ) : ℤ) = ((1011 * 2023 : ℕ) : ℤ) := by
      exact_mod_cast hTotalNat
    push_cast at h
    linarith [h]
  omega
