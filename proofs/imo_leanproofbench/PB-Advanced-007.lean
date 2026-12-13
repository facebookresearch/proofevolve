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

open Polynomial

/--
Prove that there exist two real-coefficient polynomials $P(x)$ and $Q(x)$ satisfying the following condition:

(Condition) The degree of the polynomial $P(x)$ is at least 2024, the degree of $Q(x)$ is at least 2, and for any real number $x$, the following holds:

\[
P(Q(x)-x-1)=Q(P(x))
\]
-/
theorem PBAdvanced007 : ∃ P Q : ℝ[X],
    2024 ≤ P.natDegree ∧ 2 ≤ Q.natDegree ∧ P.comp (Q - X - 1) = Q.comp P := by
  have expand2 : ∀ (c : ℝ), (X + C c)^2 = X^2 + C (2*c) * X + C (c^2) := by
    intro c
    have h : (X + C c)^2 = X^2 + (C 2) * (C c) * X + (C c)^2 := by
      rw [show (C 2 : ℝ[X]) = 2 from map_ofNat C 2]; ring
    rw [h, C_mul, ← C_pow]
  refine ⟨(X + C (5/4 : ℝ))^2024 - C (7/4 : ℝ), (X + C (7/4 : ℝ))^2 - C (7/4 : ℝ), ?_, ?_, ?_⟩
  · have hP : ((X + C (5/4 : ℝ))^2024 - C (7/4 : ℝ)).natDegree = 2024 := by
      rw [natDegree_sub_C, (monic_X_add_C (5/4 : ℝ)).natDegree_pow, natDegree_X_add_C, mul_one]
    rw [hP]
  · have hQ : ((X + C (7/4 : ℝ))^2 - C (7/4 : ℝ)).natDegree = 2 := by
      rw [natDegree_sub_C, (monic_X_add_C (7/4 : ℝ)).natDegree_pow, natDegree_X_add_C, mul_one]
    rw [hQ]
  · have hL : (X + C (7/4:ℝ))^2 - C (7/4:ℝ) - X - 1 + C (5/4:ℝ) = (X + C (5/4:ℝ))^2 := by
      rw [expand2 (7/4:ℝ), expand2 (5/4:ℝ)]
      ext n
      simp only [coeff_add, coeff_sub, coeff_C, coeff_X_pow, coeff_X, coeff_one, coeff_C_mul]
      rcases n with _ | _ | n <;> norm_num
    simp only [sub_comp, add_comp, pow_comp, X_comp, C_comp]
    rw [hL, sub_add_cancel, ← pow_mul, ← pow_mul]
