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
Determine all positive integers $n$ and integer sequences $a_0, a_1,\ldots, a_n$ such that $a_n = 3$ and
\[f(a_{i-1}) = a_i\]
for all $i = 1,2,\ldots,n$, where $f(x) = a_n x^n + a_{n-1} x^{n-1} + \cdots + a_1 x + a_0$.

Solution: $n=2$ with $\left(a_{0}, a_{1}, a_{2}\right)=(-1,1,3)$
-/
open Polynomial

theorem PBBasic007 :
    { f : ℤ[X] | f.leadingCoeff = 3 ∧ 1 ≤ f.degree ∧
      ∀ (i : ℕ), i < f.degree → f.coeff (i + 1) = f.eval (f.coeff i) } =
    {3 * X ^ 2 + 1 * X - 1} := by
  apply Set.eq_of_subset_of_subset
  · intro f hf
    simp only [Set.mem_setOf_eq] at hf
    obtain ⟨hlc, hdeg, hcond⟩ := hf
    show f = 3 * X ^ 2 + 1 * X - 1
    set n := f.natDegree with hn_def
    have hne : f ≠ 0 := by intro h; rw [h] at hlc; simp at hlc
    have hn1 : 1 ≤ n := le_natDegree_of_coe_le_degree hdeg
    have han : f.coeff n = 3 := by rw [hn_def, coeff_natDegree]; exact hlc
    have hdegn : f.degree = (n : WithBot ℕ) := degree_eq_natDegree hne
    have hrec : ∀ k : ℕ, k < n → f.coeff (k+1) = f.eval (f.coeff k) := by
      intro k hk; apply hcond k; rw [hdegn]; exact_mod_cast hk
    have heval : ∀ x : ℤ, f.eval x = ∑ i ∈ Finset.range (n+1), f.coeff i * x ^ i := by
      intro x; rw [eval_eq_sum_range, hn_def]
    have hn2 : 2 ≤ n := by
      by_contra h
      have hn1' : n = 1 := by omega
      have h0 := hrec 0 (by omega)
      rw [heval] at h0
      rw [hn1'] at h0 han
      simp [Finset.sum_range_succ] at h0
      rw [han] at h0
      omega
    have growth : ∀ x : ℤ,
        |f.coeff n| * |x| ^ n - ∑ i ∈ Finset.range n, |f.coeff i| * |x| ^ i ≤ |f.eval x| := by
      intro x
      have hsplit : f.eval x = f.coeff n * x ^ n + ∑ i ∈ Finset.range n, f.coeff i * x ^ i := by
        rw [eval_eq_sum_range, ← hn_def, Finset.sum_range_succ]; ring
      rw [hsplit]
      have key := abs_sub_abs_le_abs_add (f.coeff n * x ^ n) (∑ i ∈ Finset.range n, f.coeff i * x ^ i)
      have h1 : |f.coeff n * x ^ n| = |f.coeff n| * |x| ^ n := by rw [abs_mul, abs_pow]
      have h2 : |∑ i ∈ Finset.range n, f.coeff i * x ^ i| ≤ ∑ i ∈ Finset.range n, |f.coeff i| * |x| ^ i := by
        calc |∑ i ∈ Finset.range n, f.coeff i * x ^ i|
            ≤ ∑ i ∈ Finset.range n, |f.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.range n, |f.coeff i| * |x| ^ i := by
              apply Finset.sum_congr rfl; intro i _; rw [abs_mul, abs_pow]
      rw [h1] at key; linarith
    have key_ineq : ∀ (M : ℤ), 3 ≤ M → ∀ m : ℕ, 2 ≤ m →
        M * (∑ i ∈ Finset.range m, M ^ i) + M < 3 * M ^ m := by
      intro M hM m hm
      induction m with
      | zero => omega
      | succ k ih =>
        rcases Nat.lt_or_ge 2 (k+1) with h | h
        · have hk : 2 ≤ k := by omega
          have ihk := ih hk
          rw [Finset.sum_range_succ, pow_succ, mul_add]
          have hMk : (0:ℤ) < M ^ k := by positivity
          nlinarith [ihk, hMk]
        · have hk1 : k = 1 := by omega
          subst hk1; simp [Finset.sum_range_succ]; nlinarith [hM]
    have key_ineq3 : ∀ (M : ℤ), 2 ≤ M → ∀ m : ℕ, 2 ≤ m →
        M * (∑ i ∈ Finset.range m, M ^ i) + 3 < 3 * M ^ m := by
      intro M hM m hm
      induction m with
      | zero => omega
      | succ k ih =>
        rcases Nat.lt_or_ge 2 (k+1) with h | h
        · have hk : 2 ≤ k := by omega
          have ihk := ih hk
          rw [Finset.sum_range_succ, pow_succ, mul_add]
          have hMk : (0:ℤ) < M ^ k := by positivity
          nlinarith [ihk, hMk]
        · have hk1 : k = 1 := by omega
          subst hk1; simp [Finset.sum_range_succ]; nlinarith [hM]
    have hb3 : ∀ j, j ≤ n → |f.coeff j| ≤ 3 := by
      have hnenr : (Finset.range (n+1)).Nonempty := ⟨0, by simp⟩
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range (n+1)) (fun i => |f.coeff i|) hnenr
      have hmn : m ≤ n := by have := Finset.mem_range.mp hm; omega
      have hMge : 3 ≤ |f.coeff m| := by
        have : |f.coeff n| ≤ |f.coeff m| := hmax n (Finset.mem_range.mpr (by omega))
        rw [han] at this; simpa using this
      have hMeq3 : |f.coeff m| = 3 := by
        have hmeqn : m = n := by
          by_contra hmne
          have hmlt : m < n := lt_of_le_of_ne hmn hmne
          have hmem1 : m + 1 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
          have htail : ∑ i ∈ Finset.range n, |f.coeff i| * |f.coeff m| ^ i
              ≤ |f.coeff m| * ∑ i ∈ Finset.range n, |f.coeff m| ^ i := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro i hi
            have hin : i < n := Finset.mem_range.mp hi
            have hmemi : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hin)
            exact mul_le_mul_of_nonneg_right (hmax i hmemi) (by positivity)
          have hg := growth (f.coeff m)
          rw [han] at hg
          have h3 : |(3:ℤ)| = 3 := by norm_num
          rw [h3] at hg
          have hbnd : |f.eval (f.coeff m)| ≤ |f.coeff m| := by
            rw [← hrec m hmlt]; exact hmax (m+1) hmem1
          have hki := key_ineq |f.coeff m| hMge n hn2
          linarith [hg, hbnd, hki, htail]
        rw [hmeqn, han]; norm_num
      intro j hj
      have hjle : |f.coeff j| ≤ |f.coeff m| := hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      rw [hMeq3] at hjle; exact hjle
    have refine_step : ∀ t : ℤ, 2 ≤ t → (∀ i, i < n → |f.coeff i| ≤ t) →
        ∀ i, i < n → |f.coeff i| ≤ t - 1 := by
      intro t ht hbt i hi
      by_contra hcon
      push_neg at hcon
      have hie : |f.coeff i| = t := by have := hbt i hi; omega
      have hg := growth (f.coeff i)
      rw [han] at hg
      have h3 : |(3:ℤ)| = 3 := by norm_num
      rw [h3, hie] at hg
      have htail : ∑ j ∈ Finset.range n, |f.coeff j| * t ^ j ≤ t * ∑ j ∈ Finset.range n, t ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (hbt j (Finset.mem_range.mp hj)) (by positivity)
      have hbnd : |f.eval (f.coeff i)| ≤ 3 := by
        rw [← hrec i hi]; exact hb3 (i+1) (by omega)
      have hki := key_ineq3 t ht n hn2
      linarith [hg, hbnd, hki, htail]
    have hb3' : ∀ i, i < n → |f.coeff i| ≤ 3 := fun i hi => hb3 i (by omega)
    have hb2 : ∀ i, i < n → |f.coeff i| ≤ 2 := by
      have := refine_step 3 (by norm_num) hb3'; simpa using this
    have hb1' : ∀ i, i < n → |f.coeff i| ≤ 1 := by
      have := refine_step 2 (by norm_num) hb2; simpa using this
    have hn3 : n ≤ 3 := by
      by_contra hcon
      have hn4 : 4 ≤ n := by omega
      have hmaps : ∀ i ∈ Finset.range n, f.coeff i ∈ ({-1, 0, 1} : Finset ℤ) := by
        intro i hi
        have hi1 := abs_le.mp (hb1' i (Finset.mem_range.mp hi))
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hcard : (({-1, 0, 1} : Finset ℤ)).card < (Finset.range n).card := by
        rw [Finset.card_range]
        have : (({-1, 0, 1} : Finset ℤ)).card = 3 := by decide
        omega
      obtain ⟨p, hp, q, hq, hpq, heqpq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      obtain ⟨p, q, hpq', hqn, heq⟩ : ∃ p q, p < q ∧ q < n ∧ f.coeff p = f.coeff q := by
        rcases Nat.lt_or_ge p q with h | h
        · exact ⟨p, q, h, Finset.mem_range.mp hq, heqpq⟩
        · exact ⟨q, p, by omega, Finset.mem_range.mp hp, heqpq.symm⟩
      have hper : ∀ s : ℕ, q + s ≤ n → f.coeff (p + s) = f.coeff (q + s) := by
        intro s
        induction s with
        | zero => intro _; simpa using heq
        | succ w ih =>
          intro hst
          have hw : q + w ≤ n := by omega
          have e1 := hrec (p+w) (by omega)
          have e2 := hrec (q+w) (by omega)
          have hpw : p + (w + 1) = p + w + 1 := by ring
          have hqw : q + (w + 1) = q + w + 1 := by ring
          rw [hpw, hqw, e1, e2, ih hw]
      have hdesc : ∀ s : ℕ, s ≤ n → p ≤ s → ∃ r, r < q ∧ f.coeff s = f.coeff r := by
        intro s
        induction s using Nat.strong_induction_on with
        | _ s ih =>
          intro hsn hps
          rcases Nat.lt_or_ge s q with hlt | hge
          · exact ⟨s, hlt, rfl⟩
          · have hkey : f.coeff (p + (s - q)) = f.coeff (q + (s - q)) := hper (s - q) (by omega)
            have hqsq : q + (s - q) = s := by omega
            rw [hqsq] at hkey
            have hs'lt : p + (s - q) < s := by omega
            obtain ⟨r, hr, hrv⟩ := ih (p + (s - q)) hs'lt (by omega) (by omega)
            exact ⟨r, hr, by rw [← hkey]; exact hrv⟩
      obtain ⟨r, hr, hrv⟩ := hdesc n (le_refl n) (by omega)
      have : |f.coeff n| ≤ 1 := by rw [hrv]; exact hb1' r (by omega)
      rw [han] at this; norm_num at this
    interval_cases n
    · have han2 : f.coeff 2 = 3 := han
      have hev2 : ∀ x : ℤ, f.eval x = f.coeff 0 + f.coeff 1 * x + 3 * x^2 := by
        intro x
        rw [eval_eq_sum_range, ← hn_def]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        rw [han2]; ring
      have h0 := hrec 0 (by omega)
      have h1 := hrec 1 (by omega)
      rw [hev2] at h0 h1
      have e1 : (0:ℕ) + 1 = 1 := rfl
      have e2 : (1:ℕ) + 1 = 2 := rfl
      rw [e1] at h0
      rw [e2, han2] at h1
      have b0 := abs_le.mp (hb1' 0 (by omega))
      have b1 := abs_le.mp (hb1' 1 (by omega))
      have hc0 : f.coeff 0 = -1 := by
        obtain ⟨l0, u0⟩ := b0; obtain ⟨l1, u1⟩ := b1
        set c0 := f.coeff 0; set c1 := f.coeff 1
        interval_cases c0 <;> interval_cases c1 <;> omega
      have hc1 : f.coeff 1 = 1 := by
        obtain ⟨l0, u0⟩ := b0; obtain ⟨l1, u1⟩ := b1
        set c0 := f.coeff 0; set c1 := f.coeff 1
        interval_cases c0 <;> interval_cases c1 <;> omega
      ext k
      rcases k with _ | _ | _ | k
      · simpa [coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X] using hc0
      · simpa [coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X] using hc1
      · simp [han2, coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X]
      · have hkk : k + 3 > f.natDegree := by rw [← hn_def]; omega
        rw [coeff_eq_zero_of_natDegree_lt hkk]
        simp [coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X]
    · exfalso
      have han3 : f.coeff 3 = 3 := han
      have hev3 : ∀ x : ℤ, f.eval x = f.coeff 0 + f.coeff 1 * x + f.coeff 2 * x^2 + 3 * x^3 := by
        intro x
        rw [eval_eq_sum_range, ← hn_def]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        rw [han3]; ring
      have h0 := hrec 0 (by omega)
      have h1 := hrec 1 (by omega)
      have h2 := hrec 2 (by omega)
      rw [hev3] at h0 h1 h2
      have e1 : (0:ℕ) + 1 = 1 := rfl
      have e2 : (1:ℕ) + 1 = 2 := rfl
      have e3 : (2:ℕ) + 1 = 3 := rfl
      rw [e1] at h0
      rw [e2] at h1
      rw [e3, han3] at h2
      have b0 := abs_le.mp (hb1' 0 (by omega))
      have b1 := abs_le.mp (hb1' 1 (by omega))
      have b2 := abs_le.mp (hb1' 2 (by omega))
      obtain ⟨l0, u0⟩ := b0; obtain ⟨l1, u1⟩ := b1; obtain ⟨l2, u2⟩ := b2
      set c0 := f.coeff 0; set c1 := f.coeff 1; set c2 := f.coeff 2
      interval_cases c0 <;> interval_cases c1 <;> interval_cases c2 <;> omega
  · intro f hf
    simp only [Set.mem_singleton_iff] at hf
    subst hf
    refine ⟨?_, ?_, ?_⟩
    · unfold leadingCoeff
      rw [show (3 * X ^ 2 + 1 * X - 1 : ℤ[X]).natDegree = 2 by compute_degree!]
      simp [coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X]
    · rw [show (3 * X ^ 2 + 1 * X - 1 : ℤ[X]).degree = 2 by compute_degree!]
      decide
    · intro i hi
      rw [show (3 * X ^ 2 + 1 * X - 1 : ℤ[X]).degree = 2 by compute_degree!] at hi
      have hi2 : i < 2 := by
        have : (i:WithBot ℕ) < ((2:ℕ):WithBot ℕ) := by exact_mod_cast hi
        exact_mod_cast this
      interval_cases i
      · simp [coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X]
      · simp [coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X]
