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
Let $k$ and $d$ be positive integers. Prove that there exists a positive integer $N$ such that for every odd integer $n > N$, the digits in the base-$2n$ representation of $n^k$ are all greater than $d$.
-/
theorem PBAdvanced025
    (k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    ∃ N > 0, ∀ n > N, Odd n → ∀ u ∈ Nat.digits (2*n) (n^k), d < u := by
    -- Choose N = 2^(k-1) * (d+1)
    refine ⟨2^(k-1) * (d+1), ?_, ?_⟩
    · positivity
    intro n hnN hn
    have hnpos : 0 < n := by
      have : 0 < 2^(k-1) * (d+1) := by positivity
      omega
    -- base bound: ∀ s, s+1 ≤ k → d < n/2^s
    have hbnd : ∀ s : ℕ, s + 1 ≤ k → d < n / 2^s := by
      intro s hsk
      have hpow : (2:ℕ)^s ≤ 2^(k-1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmono : n / 2^(k-1) ≤ n / 2^s := Nat.div_le_div_left hpow (by positivity)
      have hkey : d + 1 ≤ n / 2^(k-1) := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        have : 2^(k-1) * (d+1) < n := hnN
        nlinarith [this]
      omega
    -- Fact 1
    have fact1 : ∀ (j s : ℕ), (n^(j+1) / 2^s) / (2*n) = n^j / 2^(s+1) := by
      intro j s
      rw [Nat.div_div_eq_div_mul]
      have e2 : 2^s * (2*n) = 2^(s+1) * n := by ring
      have e3 : n^(j+1) = n^j * n := by ring
      rw [e2, e3, Nat.mul_div_mul_right _ _ hnpos]
    -- Fact 2
    have fact2 : ∀ (t s : ℕ), 1 ≤ t → n / 2^s ≤ (n^t / 2^s) % (2*n) := by
      intro t s ht
      have e1 : (n^t / 2^s) % (2*n) = n^t % (2^s * (2*n)) / 2^s := by
        rw [Nat.mod_mul_right_div_self]
      rw [e1]
      have e2 : 2^s * (2*n) = n * 2^(s+1) := by ring
      rw [e2]
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t-1, by omega⟩
      have e3 : n^(t'+1) = n * n^t' := by ring
      rw [e3, Nat.mul_mod_mul_left]
      have hodd : Odd (n^t') := hn.pow
      have hc : 1 ≤ n^t' % 2^(s+1) := by
        rcases Nat.eq_zero_or_pos (n^t' % 2^(s+1)) with h | h
        · exfalso
          have hdd : 2^(s+1) ∣ n^t' := Nat.dvd_of_mod_eq_zero h
          have h2 : (2:ℕ) ∣ n^t' := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero s)) hdd
          have hev : Even (n^t') := even_iff_two_dvd.mpr h2
          exact (Nat.not_even_iff_odd.mpr hodd) hev
        · exact h
      calc n / 2^s = n * 1 / 2^s := by rw [mul_one]
        _ ≤ n * (n^t' % 2^(s+1)) / 2^s := by
            apply Nat.div_le_div_right
            exact Nat.mul_le_mul_left n hc
    have hb : 1 < 2*n := by omega
    -- main induction
    have main : ∀ j : ℕ, 1 ≤ j → ∀ s : ℕ, j + s ≤ k → ∀ u ∈ Nat.digits (2*n) (n^j / 2^s), d < u := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro _ s hs u hu
        rcases Nat.eq_zero_or_pos (n^(j+1) / 2^s) with hm0 | hmpos
        · rw [hm0] at hu; simp at hu
        · rw [Nat.digits_def' hb hmpos] at hu
          rcases List.mem_cons.mp hu with hhead | htail
          · subst hhead
            have hle : n / 2^s ≤ (n^(j+1) / 2^s) % (2*n) := fact2 (j+1) s (by omega)
            have hds : d < n / 2^s := hbnd s (by omega)
            omega
          · rw [fact1 j s] at htail
            rcases Nat.eq_zero_or_pos j with hj0 | hjpos
            · subst hj0
              simp only [pow_zero] at htail
              have h10 : (1:ℕ) / 2^(s+1) = 0 := by
                apply Nat.div_eq_of_lt
                have : 2 ≤ 2^(s+1) := by
                  calc 2 = 2^1 := by ring
                    _ ≤ 2^(s+1) := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              rw [h10] at htail
              simp at htail
            · exact ih (by omega) (s+1) (by omega) u htail
    -- apply to j=k, s=0
    intro u hu
    have := main k hk 0 (by omega) u
    simp only [pow_zero, Nat.div_one] at this
    exact this hu
