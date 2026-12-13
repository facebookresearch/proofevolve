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
Define the sequence $x_1 = 6$ and $x_n = 2^{x_{n-1}} + 2$ for all integers $n \ge 2$. Prove that $x_{n-1}$ divides $x_n$ for all integers $n \ge 2$.
-/
theorem PBBasic021
    (x : ℕ → ℕ) (hx₁ : x 1 = 6)
    (hx_rec : ∀ n ≥ 1, x (n + 1) = 2 ^ (x n) + 2)
    (n : ℕ) (hn : 1 ≤ n) :
    x n ∣ x (n + 1) := by
    -- General helper: for E ≥ 1 and t odd, (2^E)^t + 1 = (2^E + 1) * s with s odd.
    have key : ∀ E t : ℕ, 1 ≤ E → Odd t →
        ∃ s, Odd s ∧ (2 ^ E) ^ t + 1 = (2 ^ E + 1) * s := by
      intro E t hE ht
      have hdvd : (2 ^ E + 1) ∣ (2 ^ E) ^ t + 1 := by
        have h := Odd.nat_add_dvd_pow_add_pow (2 ^ E) 1 ht
        simpa using h
      obtain ⟨s, hs⟩ := hdvd
      refine ⟨s, ?_, hs⟩
      -- s is odd because LHS is odd and 2^E+1 is odd
      have ht0 : t ≠ 0 := by rintro rfl; exact absurd ht (by decide)
      have he2E : Even (2 ^ E) := by
        have : (2 : ℕ) ^ E = 2 * 2 ^ (E - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        exact ⟨2 ^ (E - 1), by rw [this]; ring⟩
      have hevbase : Even ((2 ^ E) ^ t) := by
        exact Nat.even_pow.mpr ⟨he2E, ht0⟩
      have hoddL : Odd ((2 ^ E) ^ t + 1) := hevbase.add_one
      rw [hs] at hoddL
      exact (Nat.odd_mul.mp hoddL).2
    -- Master invariant P m, for m ≥ 1.
    suffices H : ∀ m, 1 ≤ m →
        (2 ≤ x m) ∧
        (∃ q, Odd q ∧ x (m + 1) = x m * q) ∧
        (∃ r, Odd r ∧ x (m + 1) - 1 = (x m - 1) * r) by
      obtain ⟨_, ⟨q, _, hq⟩, _⟩ := H n hn
      exact ⟨q, hq⟩
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hx2 : x 2 = 66 := by
        have := hx_rec 1 (le_refl 1)
        rw [hx₁] at this
        norm_num at this
        exact this
      refine ⟨by omega, ⟨11, ⟨5, rfl⟩, ?_⟩, ⟨13, ⟨6, rfl⟩, ?_⟩⟩
      · rw [hx2, hx₁]
      · rw [hx2, hx₁]
    | succ m hm ih =>
      obtain ⟨hxm2, ⟨q, hqodd, hq⟩, ⟨r, hrodd, hr⟩⟩ := ih
      have hxm1 : 1 ≤ x m := by omega
      have hrecm : x (m + 1) = 2 ^ (x m) + 2 := hx_rec m hm
      have hrecm1 : x (m + 2) = 2 ^ (x (m + 1)) + 2 := hx_rec (m + 1) (by omega)
      have h2m : 1 ≤ 2 ^ (x m) := Nat.one_le_two_pow
      have h2m1 : 1 ≤ 2 ^ (x (m + 1)) := Nat.one_le_two_pow
      have hxm11 : 1 ≤ x (m + 1) := by rw [hrecm]; omega
      have hxm112 : 2 ≤ x (m + 1) := by rw [hrecm]; omega
      -- Abbreviations A = x m - 1, B = x (m+1) - 1 (concrete equalities, no `set`).
      have hxmA : x m = (x m - 1) + 1 := by omega
      have hA1 : 1 ≤ x m - 1 := by omega
      have hxm1B : x (m + 1) = (x (m + 1) - 1) + 1 := by omega
      -- x(m+1) = 2 * (2^(x m - 1) + 1)
      have hxstep : x (m + 1) = 2 * (2 ^ (x m - 1) + 1) := by
        rw [hrecm]; nth_rewrite 1 [hxmA]; rw [pow_succ]; ring
      -- x(m+2) = 2 * (2^(x(m+1) - 1) + 1)
      have hxstep2 : x (m + 2) = 2 * (2 ^ (x (m + 1) - 1) + 1) := by
        rw [hrecm1]; nth_rewrite 1 [hxm1B]; rw [pow_succ]; ring
      -- minus-one equalities
      have hminus1 : x (m + 2) - 1 = 2 ^ (x (m + 1)) + 1 := by rw [hrecm1]; omega
      have hminus0 : x (m + 1) - 1 = 2 ^ (x m) + 1 := by rw [hrecm]; omega
      -- Main (m+1): use Minus(m): x(m+1)-1 = (x m - 1) * r
      have hBAr : x (m + 1) - 1 = (x m - 1) * r := hr
      obtain ⟨s, hsodd, hseq⟩ := key (x m - 1) r hA1 hrodd
      have h2B : (2 : ℕ) ^ (x (m + 1) - 1) = (2 ^ (x m - 1)) ^ r := by rw [hBAr, pow_mul]
      have hmain : x (m + 2) = x (m + 1) * s := by
        rw [hxstep2, h2B, hseq, hxstep]; ring
      -- Minus (m+1): use Main(m): x(m+1) = x m * q
      have hDCq : x (m + 1) = x m * q := hq
      obtain ⟨s2, hs2odd, hs2eq⟩ := key (x m) q hxm1 hqodd
      have h2D : (2 : ℕ) ^ (x (m + 1)) = (2 ^ (x m)) ^ q := by rw [hDCq, pow_mul]
      have hminus : x (m + 2) - 1 = (x (m + 1) - 1) * s2 := by
        rw [hminus1, hminus0, h2D, hs2eq]
      exact ⟨hxm112, ⟨s, hsodd, hmain⟩, ⟨s2, hs2odd, hminus⟩⟩
