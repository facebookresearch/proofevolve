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
For an integer $n \geq 2$, let $a_{1} \leq a_{2} \leq \cdots \leq a_{n}$ be positive real numbers satisfying $a_{1} a_{2} \cdots a_{n}=1$. For each $k=1,2, \cdots, n$, define $b_{k}=2^{k}\left(1+a_{k}^{2^{k}}\right)$. Prove that the following inequality holds:

\[
\frac{1}{2}-\frac{1}{2^{n+1}} \leq \frac{1}{b_{1}}+\frac{1}{b_{2}}+\cdots+\frac{1}{b_{n}}
\]
-/
theorem PBAdvanced013
    (n : ℕ) (hn : 2 ≤ n) (a b : ℕ → ℝ)
    (ha : ∀ i ∈ Finset.Icc 1 n, 0 < a i)
    (ha' : ∏ i ∈ Finset.Icc 1 n, a i = 1)
    (ha'' : MonotoneOn a (Finset.Icc 1 n))
    (hb : ∀ i, b i = 2 ^ i * (1 + a i ^ (2 ^ i))) :
    1 / 2 - 1 / 2 ^ (n + 1) ≤ ∑ i ∈ Finset.Icc 1 n, 1 / b i := by
    -- Prefix products P j = ∏_{i∈Icc 1 j} a i, and Q j = (P j)^(2^j).
    set P : ℕ → ℝ := fun m => ∏ i ∈ Finset.Icc 1 m, a i with hPdef
    set Q : ℕ → ℝ := fun m => (P m) ^ (2 ^ m) with hQdef
    set D : ℕ → ℝ := fun m => Q m / (2 ^ m * (1 + Q m)) with hDdef
    -- positivity of prefix products for m ≤ n
    have hPpos : ∀ m, m ≤ n → 0 < P m := by
      intro m hm
      apply Finset.prod_pos
      intro i hi
      exact ha i (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1, le_trans (Finset.mem_Icc.1 hi).2 hm⟩)
    have hQpos : ∀ m, m ≤ n → 0 < Q m := by
      intro m hm
      apply pow_pos (hPpos m hm)
    -- P n = 1
    have hPn : P n = 1 := ha'
    have hQn : Q n = 1 := by simp only [hQdef]; rw [hPn]; simp
    have hQ0 : Q 0 = 1 := by simp only [hQdef, hPdef]; simp
    -- prefix product ≤ 1 for j < n
    have hPle : ∀ j, j < n → P j ≤ 1 := by
      intro j hj
      set c := a (j+1) with hc
      have hjn : j + 1 ≤ n := hj
      have hcpos : 0 < c := ha (j+1) (Finset.mem_Icc.2 ⟨by omega, hjn⟩)
      -- split product
      have hsplit : (P j) * (∏ i ∈ Finset.Icc (j+1) n, a i) = 1 := by
        simp only [hPdef]
        rw [← ha', ← Finset.prod_union]
        · congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_Icc]
          omega
        · rw [Finset.disjoint_left]
          intro x hx hx2
          rw [Finset.mem_Icc] at hx hx2
          omega
      have hTpos : 0 < ∏ i ∈ Finset.Icc (j+1) n, a i := by
        apply Finset.prod_pos
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact ha i (Finset.mem_Icc.2 ⟨by omega, hi.2⟩)
      -- head ≤ c^j
      have hhead : P j ≤ c ^ j := by
        simp only [hPdef]
        calc ∏ i ∈ Finset.Icc 1 j, a i ≤ ∏ _i ∈ Finset.Icc 1 j, c := by
              apply Finset.prod_le_prod
              · intro i hi
                rw [Finset.mem_Icc] at hi
                exact le_of_lt (ha i (Finset.mem_Icc.2 ⟨hi.1, by omega⟩))
              · intro i hi
                rw [Finset.mem_Icc] at hi
                apply ha''
                · rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨hi.1, by omega⟩
                · rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨by omega, hjn⟩
                · omega
          _ = c ^ j := by rw [Finset.prod_const]; congr 1; rw [Nat.card_Icc]; omega
      -- tail ≥ c^(n-j)
      have htail : c ^ (n - j) ≤ ∏ i ∈ Finset.Icc (j+1) n, a i := by
        calc c ^ (n - j) = ∏ _i ∈ Finset.Icc (j+1) n, c := by rw [Finset.prod_const]; congr 1; rw [Nat.card_Icc]; omega
          _ ≤ ∏ i ∈ Finset.Icc (j+1) n, a i := by
              apply Finset.prod_le_prod
              · intro i hi
                exact le_of_lt hcpos
              · intro i hi
                rw [Finset.mem_Icc] at hi
                apply ha''
                · rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨by omega, hjn⟩
                · rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨by omega, hi.2⟩
                · omega
      -- combine to P j ^ n ≤ 1
      have hPjpos : 0 < P j := hPpos j (le_of_lt hj)
      have hstep : (P j) ^ (n - j) ≤ (∏ i ∈ Finset.Icc (j+1) n, a i) ^ j := by
        have h1 : (P j) ^ (n - j) ≤ (c ^ j) ^ (n - j) := pow_le_pow_left₀ (le_of_lt hPjpos) hhead _
        have h2 : (c ^ (n - j)) ^ j ≤ (∏ i ∈ Finset.Icc (j+1) n, a i) ^ j := pow_le_pow_left₀ (by positivity) htail _
        calc (P j) ^ (n - j) ≤ (c ^ j) ^ (n - j) := h1
          _ = (c ^ (n - j)) ^ j := by rw [← pow_mul, ← pow_mul]; ring_nf
          _ ≤ (∏ i ∈ Finset.Icc (j+1) n, a i) ^ j := h2
      have hPjn : (P j) ^ n ≤ 1 := by
        have hmul : (P j) ^ (n - j) * (P j) ^ j ≤ (∏ i ∈ Finset.Icc (j+1) n, a i) ^ j * (P j) ^ j :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
        have he1 : (P j) ^ (n - j) * (P j) ^ j = (P j) ^ n := by rw [← pow_add]; congr 1; omega
        have he2 : (∏ i ∈ Finset.Icc (j+1) n, a i) ^ j * (P j) ^ j = 1 := by
          rw [← mul_pow, mul_comm, hsplit, one_pow]
        rw [he1, he2] at hmul
        exact hmul
      -- conclude
      by_contra hcon
      push_neg at hcon
      have : (1:ℝ) < (P j) ^ n := by
        calc (1:ℝ) = 1 ^ n := (one_pow n).symm
          _ < (P j) ^ n := by apply pow_lt_pow_left₀ hcon (by norm_num); omega
      linarith
    have hQle : ∀ j, j < n → Q j ≤ 1 := by
      intro j hj
      simp only [hQdef]
      calc (P j) ^ (2 ^ j) ≤ (1:ℝ) ^ (2 ^ j) := pow_le_pow_left₀ (le_of_lt (hPpos j (le_of_lt hj))) (hPle j hj) _
        _ = 1 := one_pow _
    -- Key identity: a (m+1) ^ (2^(m+1)) = Q (m+1) / (Q m)^2  ⟺  Q (m+1) = a(m+1)^(2^(m+1)) * (Q m)^2
    have hident : ∀ m, m + 1 ≤ n → Q (m+1) = a (m+1) ^ (2 ^ (m+1)) * (Q m) ^ 2 := by
      intro m hm
      simp only [hQdef, hPdef]
      have hPrec : (∏ i ∈ Finset.Icc 1 (m+1), a i) = (∏ i ∈ Finset.Icc 1 m, a i) * a (m+1) := by
        rw [Finset.prod_Icc_succ_top (by omega)]
      rw [hPrec]
      rw [mul_pow, mul_comm]
      congr 1
      · rw [← pow_mul, ← pow_succ]
    -- make Q, P, D opaque so ring/nlinarith don't unfold Finset products
    clear_value D Q P
    -- Per-term bound: 1 / b (m+1) ≥ D m - D (m+1) for m + 1 ≤ n
    have hterm : ∀ m, m + 1 ≤ n → D m - D (m+1) ≤ 1 / b (m+1) := by
      intro m hm
      have hmn : m < n := by omega
      have hs : (0:ℝ) < Q m := hQpos m (by omega)
      have ht : (0:ℝ) < Q (m+1) := hQpos (m+1) (by omega)
      have hsle : Q m ≤ 1 := hQle m hmn
      have hapos : 0 < a (m+1) := ha (m+1) (Finset.mem_Icc.2 ⟨by omega, hm⟩)
      have haE : (0:ℝ) < a (m+1) ^ (2 ^ (m+1)) := by positivity
      -- rewrite b
      have hbE : b (m+1) = 2 ^ (m+1) * (1 + a (m+1) ^ (2 ^ (m+1))) := hb (m+1)
      -- powers of two positive
      have hpow : (0:ℝ) < (2:ℝ) ^ m := by positivity
      have hpow1 : (0:ℝ) < (2:ℝ) ^ (m+1) := by positivity
      -- abbreviations
      have hs' : (0:ℝ) < Q m := hs
      have ht' : (0:ℝ) < Q (m+1) := ht
      have hsle' : Q m ≤ 1 := hsle
      have hden1 : (0:ℝ) < 1 + Q m := by linarith
      have hden2 : (0:ℝ) < 1 + Q (m+1) := by linarith
      have hs2 : (0:ℝ) < (Q m) ^ 2 := pow_pos hs 2
      -- positive denominators
      have hDden1 : (0:ℝ) < 2 ^ m * (1 + Q m) := mul_pos hpow hden1
      have hDden2 : (0:ℝ) < 2 ^ (m+1) * (1 + Q (m+1)) := mul_pos hpow1 hden2
      have hbden : (0:ℝ) < 2 ^ (m+1) * ((Q m)^2 + Q (m+1)) := mul_pos hpow1 (by linarith)
      -- b(m+1) is positive
      have hbpos : (0:ℝ) < b (m+1) := by
        rw [hbE]; apply mul_pos hpow1; linarith [haE]
      -- product identity: b(m+1) * (Q m)^2 = 2^(m+1) * ((Q m)^2 + Q(m+1))
      have hbmul : b (m+1) * (Q m)^2 = 2 ^ (m+1) * ((Q m)^2 + Q (m+1)) := by
        rw [hbE]
        have hid := hident m hm
        linear_combination (-(2 ^ (m+1) : ℝ)) * hid
      -- 1 / b(m+1) rewritten cleanly
      have hbinv : 1 / b (m+1) = (Q m)^2 / (2 ^ (m+1) * ((Q m)^2 + Q (m+1))) := by
        rw [div_eq_div_iff (ne_of_gt hbpos) (ne_of_gt hbden)]
        rw [one_mul, ← hbmul, mul_comm]
      -- D m and D (m+1)
      have hD1 : D m = Q m / (2 ^ m * (1 + Q m)) := by simp only [hDdef]
      have hD2 : D (m+1) = Q (m+1) / (2 ^ (m+1) * (1 + Q (m+1))) := by simp only [hDdef]
      rw [hD1, hD2, hbinv]
      -- combine LHS into single fraction, then div_le_div_iff
      rw [div_sub_div _ _ (ne_of_gt hDden1) (ne_of_gt hDden2)]
      rw [div_le_div_iff₀ (mul_pos hDden1 hDden2) hbden]
      have key : (1 - Q m) * (Q m - Q (m+1)) ^ 2 ≥ 0 :=
        mul_nonneg (by linarith) (by positivity)
      have keyp : (2 ^ m) ^ 2 * ((1 - Q m) * (Q m - Q (m+1)) ^ 2) ≥ 0 :=
        mul_nonneg (by positivity) key
      have hpow1' : (2:ℝ) ^ (m+1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      rw [hpow1']
      nlinarith [keyp, key, hpow, hs', ht', hden1, hden2, hs2, mul_pos hpow hden1, mul_pos hpow hden2, mul_pos hs' ht', sq_nonneg (Q m - Q (m+1)), mul_pos hpow (mul_pos hden1 hden2)]
    -- Telescoping sum
    have hsum : ∀ N, ∑ k ∈ Finset.Icc 1 N, (D (k-1) - D k) = D 0 - D N := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        rw [ih]
        simp only [Nat.add_sub_cancel]
        ring
    -- D 0 = 1/2, D n = 1/2^(n+1)
    have hD0v : D 0 = 1 / 2 := by simp only [hDdef, hQ0]; norm_num
    have hDnv : D n = 1 / 2 ^ (n+1) := by
      simp only [hDdef, hQn]
      rw [pow_succ]
      norm_num
    -- Assemble
    calc 1 / 2 - 1 / 2 ^ (n + 1) = D 0 - D n := by rw [hD0v, hDnv]
      _ = ∑ k ∈ Finset.Icc 1 n, (D (k-1) - D k) := (hsum n).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 n, 1 / b k := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          obtain ⟨hk1, hk2⟩ := hk
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          exact hterm m hk2
