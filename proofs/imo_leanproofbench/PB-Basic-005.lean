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
Let $P$ be a polynomial with real coefficients whose leading coefficient is $1$. Suppose that for all nonzero real numbers $x$, we have $P(x) + P(1/x) = \frac{P(x + 1/x) + P(x - 1/x)}{2}$. Determine all possibilities for $P$.

Solution: $P(x)= x^4 +ax^2 +6$, $P(x)=x^2$
-/
open Polynomial

theorem PBBasic005 :
    {P : ℝ[X] | P.Monic ∧ ∀ x ≠ 0, P.eval x + P.eval (1 / x)
      = 1 / 2 * (P.eval (x + 1 / x) + P.eval (x - 1 / x))}
    = {X ^ 4 + a • X ^ 2 + 6 | (a : ℝ) } ∪ {X ^ 2} := by
  apply Set.eq_of_subset_of_subset
  · rintro P ⟨hMon, hFE⟩
    set n := P.natDegree with hn
    set Lp : ℝ[X] := ∑ k ∈ Finset.range (n+1), C (P.coeff k) * ((X^2+1)^k + (X^2-1)^k) * X^(n-k) with hLp
    set Rp : ℝ[X] := ∑ k ∈ Finset.range (n+1), C (P.coeff k) * (2 * X^(n+k) + 2 * X^(n-k)) with hRp
    have hrepr : ∀ x : ℝ, x ≠ 0 → Lp.eval x = Rp.eval x := by
      intro x hx
      have hLval : Lp.eval x = x^n * (P.eval (x + 1/x) + P.eval (x - 1/x)) := by
        rw [hLp, eval_finset_sum]
        rw [P.eval_eq_sum_range' (n := n+1) (by rw [hn]; exact Nat.lt_succ_self _)]
        rw [P.eval_eq_sum_range' (x := x - 1/x) (n := n+1) (by rw [hn]; exact Nat.lt_succ_self _)]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
        have hxk : x^n = x^k * x^(n-k) := by rw [← pow_add]; congr 1; omega
        have hv1 : (x + 1/x) = (x^2+1) / x := by field_simp
        have hv2 : (x - 1/x) = (x^2-1) / x := by field_simp
        rw [hxk, hv1, hv2, div_pow, div_pow]
        field_simp
      have hRval : Rp.eval x = x^n * (2 * P.eval x + 2 * P.eval (1/x)) := by
        rw [hRp, eval_finset_sum]
        rw [P.eval_eq_sum_range' (n := n+1) (by rw [hn]; exact Nat.lt_succ_self _)]
        rw [P.eval_eq_sum_range' (x := 1/x) (n := n+1) (by rw [hn]; exact Nat.lt_succ_self _)]
        rw [show (2 : ℝ) * (∑ i ∈ Finset.range (n+1), P.coeff i * x^i) = ∑ i ∈ Finset.range (n+1), 2 * (P.coeff i * x^i) from by rw [Finset.mul_sum]]
        rw [show (2 : ℝ) * (∑ i ∈ Finset.range (n+1), P.coeff i * (1/x)^i) = ∑ i ∈ Finset.range (n+1), 2 * (P.coeff i * (1/x)^i) from by rw [Finset.mul_sum]]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_ofNat]
        have hxk : x^n = x^k * x^(n-k) := by rw [← pow_add]; congr 1; omega
        have hxnpk : x^(n+k) = x^k * x^(n-k) * x^k := by rw [pow_add, hxk]
        have hxnk : x^n * (1/x)^k = x^(n-k) := by rw [hxk, one_div, inv_pow]; field_simp
        rw [hxnpk]
        rw [show x^n * (2*(P.coeff k*(1/x)^k)) = 2*P.coeff k*(x^n*(1/x)^k) from by ring, hxnk, hxk]
        ring
      rw [hLval, hRval]
      congr 1
      have hFEx := hFE x hx
      linarith [hFEx]
    have hPoly : Lp = Rp := by
      apply eq_of_infinite_eval_eq
      apply Set.Infinite.mono (s := {x : ℝ | x ≠ 0})
      · intro x hx; exact hrepr x hx
      · have : {x : ℝ | x ≠ 0} = Set.univ \ {0} := by ext y; simp
        rw [this]; exact Set.Infinite.diff (Set.infinite_univ) (Set.finite_singleton 0)
    have hcn : P.coeff n = 1 := by rw [hn]; exact hMon
    have coeff_X2p1_pow : ∀ (k m : ℕ), ((X^2+1 : ℝ[X])^k).coeff m = if 2 ∣ m then (k.choose (m/2) : ℝ) else 0 := by
      intro k m
      have hrw : (X^2+1 : ℝ[X])^k = (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ[X]) * X^(2*j)) := by
        rw [add_pow]; apply Finset.sum_congr rfl; intro j hj
        rw [one_pow, mul_one, ← pow_mul]; push_cast; ring
      rw [hrw, finset_sum_coeff]; simp only [coeff_natCast_mul, coeff_X_pow]
      by_cases h2 : 2 ∣ m
      · rw [if_pos h2]; obtain ⟨q, rfl⟩ := h2; rw [Nat.mul_div_cancel_left q (by norm_num)]
        rw [Finset.sum_eq_single q]
        · rw [if_pos (by ring)]; ring
        · intro j hj hjq; rw [if_neg (by omega)]; ring
        · intro hq; rw [Finset.mem_range] at hq; simp [Nat.choose_eq_zero_of_lt (by omega : k < q)]
      · rw [if_neg h2]; apply Finset.sum_eq_zero; intro j hj; rw [if_neg (by omega)]; ring
    have coeff_X2m1_pow : ∀ (k m : ℕ), ((X^2-1 : ℝ[X])^k).coeff m = if 2 ∣ m then ((-1)^(k-m/2) * k.choose (m/2) : ℝ) else 0 := by
      intro k m
      have hrw : (X^2-1 : ℝ[X])^k = (∑ j ∈ Finset.range (k+1), C ((-1)^(k-j) * (k.choose j) : ℝ) * X^(2*j)) := by
        rw [sub_eq_add_neg, add_pow]; apply Finset.sum_congr rfl; intro j hj
        rw [← pow_mul]; push_cast; ring_nf; simp [map_mul, map_pow]; ring
      rw [hrw, finset_sum_coeff]; simp only [coeff_C_mul, coeff_X_pow]
      by_cases h2 : 2 ∣ m
      · rw [if_pos h2]; obtain ⟨q, rfl⟩ := h2; rw [Nat.mul_div_cancel_left q (by norm_num)]
        rw [Finset.sum_eq_single q]
        · rw [if_pos (by ring)]; ring
        · intro j hj hjq; rw [if_neg (by omega)]; ring
        · intro hq; rw [Finset.mem_range] at hq; simp [Nat.choose_eq_zero_of_lt (by omega : k < q)]
      · rw [if_neg h2]; apply Finset.sum_eq_zero; intro j hj; rw [if_neg (by omega)]; ring
    have coeff_g : ∀ (k m : ℕ), (((X^2+1 : ℝ[X])^k + (X^2-1)^k)).coeff m
        = if 2 ∣ m then ((1 + (-1)^(k-m/2)) * k.choose (m/2) : ℝ) else 0 := by
      intro k m
      rw [coeff_add, coeff_X2p1_pow, coeff_X2m1_pow]
      by_cases h2 : 2 ∣ m
      · rw [if_pos h2, if_pos h2, if_pos h2]; ring
      · rw [if_neg h2, if_neg h2, if_neg h2]; ring
    have hdeg : n ≤ 4 := by
      by_contra hgt
      push_neg at hgt
      have hn5 : 5 ≤ n := by omega
      have hLc : Lp.coeff (2*n-4) = 2 * P.coeff n * (n.choose 2) + 2 * P.coeff (n-4) := by
        rw [hLp, finset_sum_coeff]
        have hterm : ∀ k ∈ Finset.range (n+1),
            (C (P.coeff k) * ((X^2+1)^k + (X^2-1)^k) * X^(n-k) : ℝ[X]).coeff (2*n-4)
            = P.coeff k * (if 2 ∣ (n-4+k) then (1 + (-1:ℝ)^(k-(n-4+k)/2)) * (k.choose ((n-4+k)/2)) else 0) := by
          intro k hk
          rw [Finset.mem_range] at hk
          rw [mul_assoc, coeff_C_mul, coeff_mul_X_pow']
          rw [if_pos (by omega : n - k ≤ 2*n-4)]
          congr 1
          rw [show 2*n-4-(n-k) = n-4+k from by omega, coeff_g]
        rw [Finset.sum_congr rfl hterm]
        rw [← Finset.sum_subset (s₁ := ({n-4, n} : Finset ℕ)) (s₂ := Finset.range (n+1)) (by intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega)]
        · rw [Finset.sum_pair (by omega : n - 4 ≠ n)]
          rw [if_pos (by omega : 2 ∣ (n-4+(n-4))), if_pos (by omega : 2 ∣ (n-4+n))]
          rw [show (n-4+(n-4))/2 = n-4 from by omega, show (n-4+n)/2 = n-2 from by omega]
          rw [show (n-4) - (n-4) = 0 from by omega, show n - (n-2) = 2 from by omega]
          simp only [pow_zero, Nat.choose_self]
          rw [show ((-1:ℝ)^2) = 1 from by norm_num]
          rw [show n.choose (n-2) = n.choose 2 from Nat.choose_symm (by omega)]
          push_cast; ring
        · intro k hkr hknotin
          rw [Finset.mem_range] at hkr
          rw [Finset.mem_insert, Finset.mem_singleton] at hknotin
          push_neg at hknotin
          by_cases hdvd : 2 ∣ (n-4+k)
          · rw [if_pos hdvd]
            by_cases hklt : k < n - 4
            · rw [show k.choose ((n-4+k)/2) = 0 from Nat.choose_eq_zero_of_lt (by omega)]
              push_cast; ring
            · have hodd : Odd (k - (n-4+k)/2) := by
                rw [Nat.odd_iff]; omega
              rw [Odd.neg_one_pow hodd]
              push_cast; ring
          · rw [if_neg hdvd]; ring
      have hRc : Rp.coeff (2*n-4) = 2 * P.coeff (n-4) := by
        rw [hRp, finset_sum_coeff]
        rw [Finset.sum_eq_single (n-4)]
        · simp only [coeff_C_mul, coeff_add, coeff_ofNat_mul, coeff_X_pow]
          rw [if_pos (by omega), if_neg (by omega)]; ring
        · intro k hk hkn
          rw [Finset.mem_range] at hk
          simp only [coeff_C_mul, coeff_add, coeff_ofNat_mul, coeff_X_pow]
          rw [if_neg (by omega), if_neg (by omega)]; ring
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have := hPoly
      rw [Polynomial.ext_iff] at this
      have hkey := this (2*n-4)
      rw [hLc, hRc, hcn] at hkey
      have hchoose : (n.choose 2 : ℝ) ≠ 0 := by
        have : 0 < n.choose 2 := Nat.choose_pos (by omega)
        positivity
      have : (n.choose 2 : ℝ) = 0 := by linarith
      exact hchoose this
    clear_value n
    interval_cases n
    · exfalso
      have hP1 : P = 1 := by
        have h0 := eq_C_of_natDegree_eq_zero hn.symm
        rw [h0, hcn, C_1]
      have e := hFE 1 (by norm_num)
      rw [hP1] at e; norm_num at e
    · exfalso
      have hPform : P = C (P.coeff 0) + X := by
        have h := P.as_sum_range' 2 (by omega)
        conv_lhs => rw [h]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, hcn, C_1, one_mul]; ring
      have e1 := hFE 1 (by norm_num)
      have e2 := hFE 2 (by norm_num)
      rw [hPform] at e1 e2
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at e1 e2
      norm_num at e1 e2; linarith
    · right
      have hPform : P = C (P.coeff 0) + C (P.coeff 1) * X + X^2 := by
        have h := P.as_sum_range' 3 (by omega)
        conv_lhs => rw [h]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, hcn, C_1, one_mul]; ring
      have e1 := hFE 1 (by norm_num)
      have e2 := hFE 2 (by norm_num)
      rw [hPform] at e1 e2
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at e1 e2
      norm_num at e1 e2
      have hc0 : P.coeff 0 = 0 := by linarith
      have hc1 : P.coeff 1 = 0 := by linarith
      show P = X^2
      conv_lhs => rw [hPform]
      rw [hc0, hc1]; simp
    · exfalso
      have hPform : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X^2 + X^3 := by
        have h := P.as_sum_range' 4 (by omega)
        conv_lhs => rw [h]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, hcn, C_1, one_mul]; ring
      have e1 := hFE 1 (by norm_num)
      have e2 := hFE 2 (by norm_num)
      have e3 := hFE 3 (by norm_num)
      have e4 := hFE 4 (by norm_num)
      rw [hPform] at e1 e2 e3 e4
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at e1 e2 e3 e4
      norm_num at e1 e2 e3 e4; linarith
    · left
      have hPform : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X^2 + C (P.coeff 3) * X^3 + X^4 := by
        have h := P.as_sum_range' 5 (by omega)
        conv_lhs => rw [h]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, hcn, C_1, one_mul]; ring
      have e1 := hFE 1 (by norm_num)
      have e2 := hFE 2 (by norm_num)
      have e3 := hFE 3 (by norm_num)
      have e4 := hFE 4 (by norm_num)
      rw [hPform] at e1 e2 e3 e4
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at e1 e2 e3 e4
      norm_num at e1 e2 e3 e4
      have hc3 : P.coeff 3 = 0 := by linarith
      have hc1 : P.coeff 1 = 0 := by linarith
      have hc0 : P.coeff 0 = 6 := by linarith
      refine ⟨P.coeff 2, ?_⟩
      conv_rhs => rw [hPform]
      rw [hc3, hc1, hc0]
      rw [smul_eq_C_mul, show (6:ℝ[X]) = C 6 from (map_ofNat C 6).symm, C_0]; ring
  · rintro P (⟨a, rfl⟩ | rfl)
    · refine ⟨?_, ?_⟩
      · monicity!
      · intro x hx
        simp only [eval_add, eval_pow, eval_X, eval_smul, eval_ofNat, smul_eq_mul]
        field_simp
        ring
    · refine ⟨monic_X_pow 2, ?_⟩
      intro x hx
      simp only [eval_pow, eval_X]
      field_simp
      ring
