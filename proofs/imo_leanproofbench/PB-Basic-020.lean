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
Find all pairs of primes $(a, b)$ such that $a^2 - ab - b^3 = 1$.

Solution: $(p,q) = (7,3)$
-/
theorem PBBasic020 :
    {(a, b) : ℕ × ℕ | a.Prime ∧ b.Prime ∧ (a ^ 2 - a * b - b ^ 3 : ℕ) = 1}
      = {(7, 3)} := by
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · rintro ⟨a, b⟩ ⟨ha, hb, heq⟩
    simp only [Set.mem_setOf_eq, Prod.mk.injEq] at heq ⊢
    have hb2 : 2 ≤ b := hb.two_le
    have ha2 : 2 ≤ a := ha.two_le
    have heqN : a ^ 2 = a * b + b ^ 3 + 1 := by omega
    -- work over ℤ with A = ↑a, B = ↑b
    have hAB2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha2
    have hBB2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb2
    have heqZ : (a : ℤ) ^ 2 = (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 3 + 1 := by exact_mod_cast heqN
    have hAgtB : (b : ℤ) < (a : ℤ) := by
      by_contra h
      push_neg at h
      have hp : (a : ℤ) * (a : ℤ) ≤ (b : ℤ) * (a : ℤ) := mul_le_mul_of_nonneg_right h (by linarith)
      have hsq : (a : ℤ) ^ 2 = (a : ℤ) * (a : ℤ) := by ring
      have hb3 : (0 : ℤ) < (b : ℤ) ^ 3 := by positivity
      nlinarith [heqZ, hp, hBB2, hsq, hb3]
    have hApos : (0 : ℤ) < (a : ℤ) := by linarith
    have hdvd : (a : ℤ) ∣ (b : ℤ) ^ 3 + 1 := by
      refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
      linear_combination -heqZ
    have hApZ : Prime (a : ℤ) := Nat.prime_iff_prime_int.mp ha
    have hfac : (b : ℤ) ^ 3 + 1 = ((b : ℤ) + 1) * ((b : ℤ) ^ 2 - (b : ℤ) + 1) := by ring
    have hcase : (a : ℤ) ∣ ((b : ℤ) + 1) ∨ (a : ℤ) ∣ ((b : ℤ) ^ 2 - (b : ℤ) + 1) := by
      rw [hfac] at hdvd
      exact hApZ.dvd_mul.mp hdvd
    rcases hcase with hc1 | hc2
    · exfalso
      have hpos : (0 : ℤ) < (b : ℤ) + 1 := by linarith
      have hle : (a : ℤ) ≤ (b : ℤ) + 1 := Int.le_of_dvd hpos hc1
      have hAeq : (a : ℤ) = (b : ℤ) + 1 := by omega
      nlinarith [heqZ, hAeq, hBB2]
    · obtain ⟨m, hm⟩ := hc2
      have hcancel : (a : ℤ) * ((a : ℤ) - (b : ℤ)) = (a : ℤ) * (((b : ℤ) + 1) * m) := by
        have hh : (a : ℤ) * ((a : ℤ) - (b : ℤ)) = ((b : ℤ) + 1) * ((b : ℤ) ^ 2 - (b : ℤ) + 1) := by
          linear_combination heqZ
        rw [hh, hm]; ring
      have hAval : (a : ℤ) - (b : ℤ) = ((b : ℤ) + 1) * m := by
        have hAne : (a : ℤ) ≠ 0 := by linarith
        exact mul_left_cancel₀ hAne hcancel
      have hkey : (b : ℤ) ^ 2 - (b : ℤ) + 1 = (b : ℤ) * m + ((b : ℤ) + 1) * m ^ 2 := by
        have hAv : (a : ℤ) = (b : ℤ) + ((b : ℤ) + 1) * m := by linarith
        rw [hAv] at hm
        linear_combination hm
      have hmpos : 1 ≤ m := by nlinarith [hm, hBB2, hApos]
      rcases (by omega : m = 1 ∨ 2 ≤ m) with hm1 | hm2
      · subst hm1
        have hBeq : (b : ℤ) = 3 := by nlinarith [hkey, hBB2]
        have hAeq : (a : ℤ) = 7 := by
          have hAv : (a : ℤ) = (b : ℤ) + ((b : ℤ) + 1) * 1 := by linarith
          rw [hBeq] at hAv; linarith
        refine ⟨?_, ?_⟩
        · exact_mod_cast hAeq
        · exact_mod_cast hBeq
      · exfalso
        have hBdvd : (b : ℤ) ∣ m ^ 2 - 1 := by
          refine ⟨(b : ℤ) - 1 - m - m ^ 2, ?_⟩
          linear_combination -hkey
        have hm2pos : (0 : ℤ) < m ^ 2 - 1 := by nlinarith [hm2]
        have hle2 : (b : ℤ) ≤ m ^ 2 - 1 := Int.le_of_dvd hm2pos hBdvd
        have hge : (b : ℤ) + 1 ≤ m ^ 2 := by linarith
        have hBm : (0 : ℤ) ≤ (b : ℤ) * m := by nlinarith [hBB2, hm2]
        have hineq : ((b : ℤ) + 1) * m ^ 2 ≤ (b : ℤ) ^ 2 - (b : ℤ) + 1 := by
          nlinarith [hkey, hBm]
        have hprod : ((b : ℤ) + 1) * ((b : ℤ) + 1) ≤ ((b : ℤ) + 1) * m ^ 2 :=
          mul_le_mul_of_nonneg_left hge (by linarith)
        have hchain : ((b : ℤ) + 1) * ((b : ℤ) + 1) ≤ (b : ℤ) ^ 2 - (b : ℤ) + 1 :=
          le_trans hprod hineq
        have hexp : ((b : ℤ) + 1) * ((b : ℤ) + 1) = (b : ℤ) ^ 2 + 2 * (b : ℤ) + 1 := by ring
        rw [hexp] at hchain
        linarith [hchain, hBB2]
