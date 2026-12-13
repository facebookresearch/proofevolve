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
Let $x$ and $y$ be positive integers satisfying $2x^2 + x = 3y^2 + y$. Prove that $2x+2y+1$ is a perfect square.
-/
theorem PBBasic018
    (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (H : 2 * x ^ 2 + x = 3 * y ^ 2 + y) :
    IsSquare (2 * x + 2 * y + 1) := by
    -- Show y ≤ x
    have hyx : y ≤ x := by nlinarith [sq_nonneg (x - y), Nat.zero_le x, Nat.zero_le y]
    -- Write x = y + d
    obtain ⟨d, hd⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
    subst hd
    -- Key identity: d * (4y + 2d + 1) = y^2
    have key : d * (4 * y + 2 * d + 1) = y ^ 2 := by nlinarith [H]
    -- Note 2*(y+d)+2*y+1 = 4y+2d+1
    have hfact : 2 * (y + d) + 2 * y + 1 = 4 * y + 2 * d + 1 := by ring
    -- Coprimality: gcd(d, 4y+2d+1) = 1
    have hcop : Nat.Coprime d (4 * y + 2 * d + 1) := by
      -- Let g be the gcd; show g = 1
      have hg1 : Nat.gcd d (4 * y + 2 * d + 1) ∣ d := Nat.gcd_dvd_left _ _
      have hg2 : Nat.gcd d (4 * y + 2 * d + 1) ∣ (4 * y + 2 * d + 1) := Nat.gcd_dvd_right _ _
      -- g ∣ y^2
      have hgy2 : Nat.gcd d (4 * y + 2 * d + 1) ∣ y ^ 2 := by
        rw [← key]; exact Dvd.dvd.mul_right hg1 _
      -- g ∣ 4y+1 : subtract 2*d
      have hg2d : Nat.gcd d (4 * y + 2 * d + 1) ∣ 2 * d := Dvd.dvd.mul_left hg1 2
      have hg41 : Nat.gcd d (4 * y + 2 * d + 1) ∣ (4 * y + 1) := by
        have : (4 * y + 2 * d + 1) - 2 * d = 4 * y + 1 := by omega
        rw [← this]
        exact Nat.dvd_sub hg2 hg2d
      -- coprime (4y+1) (y^2)
      have hcp : Nat.Coprime (4 * y + 1) (y ^ 2) := by
        have h0 : Nat.Coprime (4 * y + 1) y := by
          have : Nat.Coprime (1 + y * 4) y := by
            rw [Nat.coprime_add_mul_left_left 1 y 4]
            exact Nat.coprime_one_left y
          have heq : 1 + y * 4 = 4 * y + 1 := by ring
          rwa [heq] at this
        exact h0.pow_right 2
      -- g divides both 4y+1 and y^2 which are coprime, so g = 1
      have := Nat.eq_one_of_dvd_coprimes hcp hg41 hgy2
      unfold Nat.Coprime
      exact this
    -- Product = y^2, coprime, so 4y+2d+1 is a k=2 power
    have hprod : (4 * y + 2 * d + 1) * d = y ^ 2 := by rw [mul_comm]; exact key
    have hcop' : Nat.Coprime (4 * y + 2 * d + 1) d := hcop.symm
    have hunit : IsUnit (Nat.gcd (4 * y + 2 * d + 1) d) := by
      rw [Nat.Coprime] at hcop'
      rw [hcop']
      exact isUnit_one
    obtain ⟨c, hc⟩ := exists_eq_pow_of_mul_eq_pow hunit hprod
    rw [hfact]
    rw [hc]
    exact ⟨c, by ring⟩
