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
How many four-digit numbers can be formed from the numbers 3 5 8 9 if they are not allowed to be repeated?
-/
theorem hackmath_3 (sol : Finset ℕ)
    (h_sol : ∀ s, s ∈ sol ↔ 1000 ≤ s ∧ s ≤ 9999 ∧ (Nat.digits 10 s).toFinset = {3, 5, 8, 9}) :
    sol.card = ((24) : ℕ ) := by
  have hset : sol = ({3589, 3598, 3859, 3895, 3958, 3985, 5389, 5398, 5839, 5893, 5938, 5983, 8359, 8395, 8539, 8593, 8935, 8953, 9358, 9385, 9538, 9583, 9835, 9853} : Finset ℕ) := by
    ext s
    rw [h_sol s]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, H⟩
      have hb : (1:ℕ) < 10 := by norm_num
      have e1 : Nat.digits 10 s = s % 10 :: Nat.digits 10 (s / 10) := by rw [Nat.digits_def' hb (by omega)]
      have e2 : Nat.digits 10 (s/10) = (s/10) % 10 :: Nat.digits 10 (s / 10 / 10) := by rw [Nat.digits_def' hb (by omega)]
      have e3 : Nat.digits 10 (s/10/10) = (s/10/10) % 10 :: Nat.digits 10 (s / 10 / 10 / 10) := by rw [Nat.digits_def' hb (by omega)]
      have e4 : Nat.digits 10 (s/10/10/10) = (s/10/10/10) % 10 :: Nat.digits 10 (s / 10 / 10 / 10 / 10) := by rw [Nat.digits_def' hb (by omega)]
      have e5 : s / 10 / 10 / 10 / 10 = 0 := by omega
      have hd : Nat.digits 10 s = [s % 10, (s/10) % 10, (s/100) % 10, s/1000] := by
        rw [e1, e2, e3, e4, e5]; simp only [Nat.digits_zero]
        have q1 : s / 10 / 10 % 10 = s / 100 % 10 := by omega
        have q2 : s / 10 / 10 / 10 % 10 = s / 1000 := by omega
        rw [q1, q2]
      rw [hd] at H
      simp only [List.toFinset_cons, List.toFinset_nil, insert_emptyc_eq, Finset.ext_iff,
        Finset.mem_insert, Finset.mem_singleton] at H
      have fa := (H (s%10)).1 (Or.inl rfl)
      have fb := (H ((s/10)%10)).1 (Or.inr (Or.inl rfl))
      have fc := (H ((s/100)%10)).1 (Or.inr (Or.inr (Or.inl rfl)))
      have fd := (H (s/1000)).1 (Or.inr (Or.inr (Or.inr rfl)))
      have g3 := (H 3).2 (Or.inl rfl)
      have g5 := (H 5).2 (Or.inr (Or.inl rfl))
      have g8 := (H 8).2 (Or.inr (Or.inr (Or.inl rfl)))
      have g9 := (H 9).2 (Or.inr (Or.inr (Or.inr rfl)))
      omega
    · intro hx
      refine ⟨by rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num,
              by rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num,
              by rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide⟩
  rw [hset]
  decide
