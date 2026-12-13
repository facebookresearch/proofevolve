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
Evaluate the sum $\sum_{k=0}^{n}(-1)^{k}\binom{n}{k} 10^{k}$.
-/
theorem brualdi_ch5_9 (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k) * 10 ^ k =
    ((fun n => (-9 : ℤ)^n) : ℕ → ℤ ) n := by
  show ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k) * 10 ^ k = (-9 : ℤ) ^ n
  have h := add_pow (-10 : ℤ) 1 n
  simp only [one_pow, mul_one] at h
  rw [show (-9 : ℤ) = -10 + 1 by ring, h]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (-10 : ℤ) = (-1) * 10 by ring, mul_pow]
  ring
