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
Two coins are tossed simultaneously. What is the probability of getting (i) At least one head? (ii) At most one tail? (iii) A head and a tail?
-/
theorem hackmath_6 : PMF.binomial (1/2 : NNReal) (by norm_num) 2 1 +
    PMF.binomial (1/2 : NNReal) (by norm_num) 2 2 = ((3 / 4) : ENNReal ) ∧
    PMF.binomial (1/2 : NNReal) (by norm_num) 2 0 +
    PMF.binomial (1/2 : NNReal) (by norm_num) 2 1 = ((3 / 4) : ENNReal ) ∧
    PMF.binomial (1/2 : NNReal) (by norm_num) 2 1 = ((1 / 2) : ENNReal ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [PMF.binomial_apply] <;>
    norm_num [Fin.last]
  · -- 2⁻¹ * 2⁻¹ * 2 + 2⁻¹ ^ 2 = 3 / 4
    rw [show (3 : ENNReal) / 4 = 3 * 4⁻¹ by rw [ENNReal.div_eq_inv_mul]; ring]
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num)]
    rw [sq]
    ring_nf
  · -- 2⁻¹ ^ 2 + 2⁻¹ * 2⁻¹ * 2 = 3 / 4
    rw [show (3 : ENNReal) / 4 = 3 * 4⁻¹ by rw [ENNReal.div_eq_inv_mul]; ring]
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num)]
    rw [sq]
    ring_nf
  · -- 2⁻¹ * 2⁻¹ * 2 = 2⁻¹
    rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
