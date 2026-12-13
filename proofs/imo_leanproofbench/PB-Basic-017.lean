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
Find all non-negative integer $n$ such that $A_n = 1 + 3^{20(n^2+n+1)} + 9^{14(n^2+n+1)}$ is a prime number.

Solution: There is no such $n$.
-/
theorem PBBasic017
    (A : ℕ → ℕ)
    (hA : ∀ n, A n = 1 + 3 ^ (20 * (n ^ 2 + n + 1))
      + 9 ^ (14 * (n ^ 2 + n + 1))) :
    {n | (A n).Prime} = {} := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro n
  simp only [Set.mem_setOf_eq]
  intro hp
  set m := n ^ 2 + n + 1 with hm
  set k := 4 * m with hk
  set x : ℕ := 3 ^ k with hx
  have hAn : A n = 1 + x ^ 5 + x ^ 7 := by
    rw [hA n, show n ^ 2 + n + 1 = m from rfl]
    have hx5 : x ^ 5 = 3 ^ (20 * m) := by
      rw [hx, hk, ← pow_mul]; congr 1; ring
    have hx7 : x ^ 7 = 3 ^ (28 * m) := by
      rw [hx, hk, ← pow_mul]; congr 1; ring
    have h9 : (9 : ℕ) ^ (14 * m) = 3 ^ (28 * m) := by
      rw [show (9 : ℕ) = 3 ^ 2 from by norm_num, ← pow_mul]; congr 1; ring
    rw [hx5, hx7, h9]
  set d1 : ℕ := x ^ 2 + x + 1 with hd1
  have hdvd : d1 ∣ A n := by
    have hz : (d1 : ℤ) ∣ (A n : ℤ) := by
      rw [hAn]
      push_cast
      refine ⟨(x : ℤ) ^ 5 - x ^ 4 + x ^ 3 - x + 1, ?_⟩
      push_cast [hd1]
      ring
    exact_mod_cast hz
  have hx2 : 2 ≤ x := by
    rw [hx]
    calc 2 ≤ 3 ^ 1 := by norm_num
    _ ≤ 3 ^ k := by
      apply Nat.pow_le_pow_right (by norm_num)
      rw [hk]
      omega
  have hd1ne1 : d1 ≠ 1 := by
    rw [hd1]
    nlinarith [hx2]
  obtain ⟨q, hq⟩ := hdvd
  have hqne1 : q ≠ 1 := by
    intro h
    rw [h, mul_one] at hq
    rw [hAn, hd1] at hq
    have h1 : x ^ 2 < x ^ 7 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : x ≤ x ^ 5 := by
      calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hnp : ¬ Nat.Prime (A n) := by
    rw [hq]
    exact Nat.not_prime_mul hd1ne1 hqne1
  exact hnp hp
