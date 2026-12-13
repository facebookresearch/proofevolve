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
Find all non-negative integers $a, b, c$ such that $20^a + b^4=2024^c$

Solution: $(x,y,z) = (0,0,0)$
-/
theorem PBBasic024 :
    {(a, b, c) : ℕ × ℕ × ℕ | 20 ^ a + b ^ 4 = 2024 ^ c}
      = {(0, 0, 0)} := by
  apply Set.ext
  intro x
  obtain ⟨a, b, c⟩ := x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    -- Step 1: rule out c ≥ 1 using mod 11
    have hc : c = 0 := by
      by_contra hc0
      have hdvd : (11 : ℕ) ∣ 2024 ^ c := by
        have h11 : (11 : ℕ) ∣ 2024 := by norm_num
        exact Dvd.dvd.pow h11 hc0
      rw [← h] at hdvd
      have hz : (20 ^ a + b ^ 4 : ZMod 11) = 0 := by
        have hcast := (ZMod.natCast_eq_zero_iff (20 ^ a + b ^ 4) 11).mpr hdvd
        push_cast at hcast
        exact hcast
      have h20 : (20 : ZMod 11) ^ 10 = 1 := by decide
      have hpow : (20 : ZMod 11) ^ a = (20 : ZMod 11) ^ (a % 10) := by
        conv_lhs => rw [← Nat.div_add_mod a 10]
        rw [pow_add, pow_mul, h20, one_pow, one_mul]
      rw [hpow] at hz
      have hb : (b : ZMod 11) ^ 4 = ((b % 11 : ℕ) : ZMod 11) ^ 4 := by
        rw [ZMod.natCast_mod]
      rw [hb] at hz
      have ha10 : a % 10 < 10 := Nat.mod_lt _ (by norm_num)
      have hb11 : b % 11 < 11 := Nat.mod_lt _ (by norm_num)
      interval_cases h1 : (a % 10) <;> interval_cases h2 : (b % 11) <;> revert hz <;> decide
    subst hc
    simp only [pow_zero] at h
    have ha : a = 0 := by
      by_contra ha0
      have hge : 20 ^ a ≥ 20 ^ 1 := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr ha0)
      omega
    subst ha
    simp only [pow_zero] at h
    have hb0 : b ^ 4 = 0 := by omega
    have hbeq : b = 0 := by
      rcases Nat.eq_zero_or_pos b with h0 | hp
      · exact h0
      · exfalso
        have hpos : b ^ 4 ≥ 1 := Nat.one_le_pow _ _ hp
        omega
    exact ⟨rfl, hbeq, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
