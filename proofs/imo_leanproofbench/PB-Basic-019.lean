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
For any positive integer $n$, let $\delta(n)$ be the largest odd divisor of $n$. Prove for any $N>0$ that we have
\[
\left| \sum_{n=1}^N \frac{\delta(n)}{n}- \frac{2}{3}N \right| <1.
\]
-/
theorem PBBasic019
    (δ : ℕ → ℕ) (hδ : ∀ n, δ n = (n.divisors.filter Odd).sup id)
    (N : ℕ) (hN : 0 < N) :
    |∑ n ∈ Finset.Icc 1 N, (δ n : ℚ) / n - 2 / 3 * N| < 1 := by
    -- abbreviation for the summand
    set g : ℕ → ℚ := fun n => (δ n : ℚ) / n with hg_def
    -- δ n = ordCompl[2] n for n > 0
    have hδ_ord : ∀ n, 0 < n → δ n = ordCompl[2] n := by
      intro n hn
      rw [hδ]
      apply le_antisymm
      · apply Finset.sup_le
        intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdvd, hne⟩, hodd⟩ := hd
        simp only [id]
        apply Nat.le_of_dvd (Nat.ordCompl_pos 2 (by omega))
        have hcop : Nat.Coprime d (2 ^ (n.factorization 2)) :=
          (Nat.coprime_two_right.mpr hodd).pow_right _
        have hdd : d ∣ 2 ^ (n.factorization 2) * ordCompl[2] n := by
          rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hdvd
        exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdd
      · apply Finset.le_sup (f := id)
        simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨Nat.ordCompl_dvd n 2, by omega⟩, ?_⟩
        rw [Nat.odd_iff]
        have : ¬ (2 ∣ ordCompl[2] n) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
        omega
    -- g n = 1 for odd n > 0
    have hg1 : ∀ n, 0 < n → Odd n → g n = 1 := by
      intro n hn hodd
      have hord : ordCompl[2] n = n := by
        have hv : n.factorization 2 = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          right; left
          intro h; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
        rw [hv]; simp
      have hne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only [hg_def, hδ_ord n hn, hord]
      rw [div_self hne]
    -- ordCompl[2] (2m) = ordCompl[2] m for m > 0
    have hord2 : ∀ m, 0 < m → ordCompl[2] (2*m) = ordCompl[2] m := by
      intro m hm
      have hval : (2*m).factorization 2 = m.factorization 2 + 1 := by
        rw [Nat.factorization_mul (by norm_num) (by omega)]
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two]
        omega
      rw [hval, pow_succ]
      rw [show (2:ℕ)^(m.factorization 2) * 2 = 2 * 2^(m.factorization 2) by ring]
      rw [Nat.mul_div_mul_left m (2^(m.factorization 2)) (by norm_num)]
    -- g (2m) = g m / 2 for m > 0
    have hg2 : ∀ m, 0 < m → g (2*m) = g m / 2 := by
      intro m hm
      have hδ2 : δ (2*m) = δ m := by
        rw [hδ_ord (2*m) (by omega), hδ_ord m hm, hord2 m hm]
      simp only [hg_def, hδ2]
      push_cast
      field_simp
    -- card of odds = (M+1)/2
    have hcard : ∀ M : ℕ, ((Finset.Icc 1 M).filter (fun n => Odd n)).card = (M+1)/2 := by
      intro M
      induction M with
      | zero => decide
      | succ k ih =>
        rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ k+1)]
        rw [Finset.filter_insert]
        by_cases h : Odd (k+1)
        · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
          rw [ih]
          obtain ⟨j, hj⟩ := h
          omega
        · rw [if_neg h, ih]
          rw [Nat.not_odd_iff_even] at h
          obtain ⟨j, hj⟩ := h
          omega
    -- the recursion: S(M) = ((M+1)/2) + (1/2) S(M/2)
    have hrec : ∀ M : ℕ, (∑ n ∈ Finset.Icc 1 M, g n)
        = ((M+1)/2 : ℕ) + (1/2) * (∑ m ∈ Finset.Icc 1 (M/2), g m) := by
      intro M
      -- split by parity
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun n => Odd n) g]
      congr 1
      · -- odd part = card = (M+1)/2
        rw [Finset.sum_congr rfl (fun n hn => ?_)]
        · rw [Finset.sum_const, Nat.smul_one_eq_cast, hcard M]
        · simp only [Finset.mem_filter, Finset.mem_Icc] at hn
          exact hg1 n (by omega) hn.2
      · -- even part = (1/2) S(M/2)
        have hset : (Finset.Icc 1 M).filter (fun n => ¬ Odd n)
            = (Finset.Icc 1 (M/2)).image (fun m => 2*m) := by
          ext n
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hn, hodd⟩
            rw [Nat.not_odd_iff_even] at hodd
            obtain ⟨k, hk⟩ := hodd
            refine ⟨k, ⟨?_, ?_⟩, ?_⟩ <;> omega
          · rintro ⟨m, ⟨hm1, hm2⟩, hmn⟩
            subst hmn
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · omega
            · omega
            · rw [Nat.not_odd_iff_even]; exact ⟨m, by ring⟩
        rw [hset, Finset.sum_image (by intro a _ b _ hab; simp only at hab; omega)]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [hg2 m (by omega)]
        ring
    -- main bound: |S(M) - 2/3 M| ≤ 2/3 by strong induction
    have key : ∀ M : ℕ, |(∑ n ∈ Finset.Icc 1 M, g n) - 2/3 * M| ≤ 2/3 := by
      intro M
      induction M using Nat.strong_induction_on with
      | _ M ih =>
        match M with
        | 0 => simp; norm_num
        | (k+1) =>
          rw [hrec (k+1)]
          have hlt : (k+1)/2 < k+1 := by omega
          have hih := ih ((k+1)/2) hlt
          -- S(M/2) = E + 2/3*(M/2)
          set E := (∑ m ∈ Finset.Icc 1 ((k+1)/2), g m) - 2/3 * ((k+1)/2 : ℕ) with hE
          have hSval : (∑ m ∈ Finset.Icc 1 ((k+1)/2), g m) = E + 2/3 * ((k+1)/2 : ℕ) := by
            rw [hE]; ring
          rw [hSval]
          -- now case on parity of k+1
          rcases Nat.even_or_odd (k+1) with hev | hod
          · -- k+1 = 2j, (k+2)/2 = j, (k+1)/2 = j
            obtain ⟨j, hj⟩ := hev
            have hd1 : ((k+1+1)/2 : ℕ) = (j : ℚ) := by
              have : (k+1+1)/2 = j := by omega
              rw [this]
            have hd2 : ((k+1)/2 : ℕ) = (j : ℚ) := by
              have : (k+1)/2 = j := by omega
              rw [this]
            have hkq : ((k:ℚ)+1) = (j:ℚ)+(j:ℚ) := by exact_mod_cast hj
            rw [hd1, hd2]
            -- goal: |j + 1/2*(E + 2/3*j) - 2/3*(k+1)| ≤ 2/3
            have heq : ((j:ℚ) + 1/2 * (E + 2/3 * j) - 2/3 * ((k:ℚ)+1)) = 1/2 * E := by
              rw [hkq]; ring
            have hcast : ((k+1:ℕ):ℚ) = (k:ℚ)+1 := by push_cast; ring
            rw [hcast, heq]
            calc |(1:ℚ)/2 * E| = 1/2 * |E| := by rw [abs_mul]; norm_num
              _ ≤ 1/2 * (2/3) := by apply mul_le_mul_of_nonneg_left hih; norm_num
              _ ≤ 2/3 := by norm_num
          · -- k+1 = 2j+1, (k+2)/2 = j+1, (k+1)/2 = j
            obtain ⟨j, hj⟩ := hod
            have hd1 : ((k+1+1)/2 : ℕ) = ((j:ℚ)+1) := by
              have : (k+1+1)/2 = j+1 := by omega
              rw [this]; push_cast; ring
            have hd2 : ((k+1)/2 : ℕ) = (j : ℚ) := by
              have : (k+1)/2 = j := by omega
              rw [this]
            have hkq : ((k:ℚ)+1) = 2*(j:ℚ)+1 := by exact_mod_cast hj
            rw [hd1, hd2]
            -- goal: |(j+1) + 1/2*(E + 2/3*j) - 2/3*(k+1)| ≤ 2/3
            have heq : (((j:ℚ)+1) + 1/2 * (E + 2/3 * j) - 2/3 * ((k:ℚ)+1)) = 1/3 + 1/2 * E := by
              rw [hkq]; ring
            have hcast : ((k+1:ℕ):ℚ) = (k:ℚ)+1 := by push_cast; ring
            rw [hcast, heq]
            -- |1/3 + 1/2 E| ≤ 2/3 given |E| ≤ 2/3
            rw [abs_le] at hih ⊢
            constructor
            · linarith [hih.1]
            · linarith [hih.2]
    -- conclude strict < 1 from ≤ 2/3
    exact lt_of_le_of_lt (key N) (by norm_num)
