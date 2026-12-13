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
Let $n$ be a positive integer that has a remainder of 6 when divided by 7. Let $d$ be any divisor of $n$.
Define $c$ such that when the expression $\left(d+\frac{n}{d}\right)^{2}$ is divided by $n$, the remainder is $n-c$.
What is the smallest possible value of $c$ among all $d$ and $n$ satisfying the conditions above?
(Note that the remainder when a positive integer $a$ is divided by a positive integer $b$ is the value of $r$ in the expression $a=b q+r, 0 \leq r \leq b-1$.)
Solution: 3
-/
theorem PBAdvanced017
    (r : ℕ → ℕ → ℕ) (hr : ∀ n d, r n d = (d + (n / d : ℕ)) ^ 2 % n) :
    IsLeast {(n - r n d : ℕ) | (n : ℕ) (d : ℕ) (_ : n % 7 = 6) (_ : d ∣ n)} 3 := by
    -- Vieta descent lemma: if a,b>0 and a^2+b^2+c = k*a*b with c ∈ {1,2}, then k = c+2.
    have vieta_c : ∀ c : ℕ, (c = 1 ∨ c = 2) →
        ∀ N, ∀ a b k : ℕ, 0 < a → 0 < b → a + b ≤ N → a^2 + b^2 + c = k * a * b → k = c + 2 := by
      intro c hc
      have step : ∀ N, (∀ a b k : ℕ, 0 < a → 0 < b → a + b ≤ N → a^2 + b^2 + c = k * a * b → k = c + 2) →
          ∀ a b k : ℕ, 0 < a → 0 < b → a < b → a + b ≤ N + 1 → a^2 + b^2 + c = k * a * b → k = c + 2 := by
        intro N ih a b k ha hb hab hsum h
        have hb2 : 2 ≤ b := by omega
        have hka_gt : b < k * a := by nlinarith [h, sq_nonneg a, sq_nonneg b]
        set b' := k * a - b with hb'def
        have hb'sum : b + b' = k * a := by omega
        have hb'prod : b * b' = a ^ 2 + c := by
          have : b * (k * a) = k * a * b := by ring
          have h2 : b * (b + b') = b * (k * a) := by rw [hb'sum]
          nlinarith [h, h2]
        have hb'pos : 0 < b' := by
          rcases Nat.eq_zero_or_pos b' with h0 | h0
          · rw [h0, Nat.mul_zero] at hb'prod
            have : c ≠ 0 := by rcases hc with h | h <;> omega
            omega
          · exact h0
        have hb'lt : b' < b := by
          by_contra hcon
          push_neg at hcon
          have ha_le : a ≤ b - 1 := by omega
          have : b * b' ≥ b * b := Nat.mul_le_mul_left b hcon
          have hsq : a ^ 2 + c ≥ b * b := by rw [← hb'prod]; exact this
          have : a ^ 2 ≤ (b - 1) ^ 2 := by
            apply Nat.pow_le_pow_left ha_le
          rcases hc with hc1 | hc2
          · subst hc1; nlinarith [this, hsq]
          · subst hc2; nlinarith [this, hsq]
        have hnew : a ^ 2 + b' ^ 2 + c = k * a * b' := by
          have e1 : a ^ 2 + b' ^ 2 + c = b * b' + b' ^ 2 := by linarith [hb'prod]
          have e2 : b * b' + b' ^ 2 = b' * (b + b') := by ring
          rw [e1, e2, hb'sum]; ring
        exact ih a b' k ha hb'pos (by omega) hnew
      intro N
      induction N with
      | zero => intro a b k ha hb hab h; omega
      | succ N ih =>
        intro a b k ha hb hab h
        rcases lt_trichotomy a b with hlt | heq | hgt
        · exact step N ih a b k ha hb hlt hab h
        · subst heq
          have hka : k * (a ^ 2) = 2 * a ^ 2 + c := by rw [show k * a ^ 2 = k * a * a by ring, ← h]; ring
          have hcle : c ≤ 2 := by rcases hc with h|h <;> omega
          have hcge : 1 ≤ c := by rcases hc with h|h <;> omega
          have hk3 : 3 ≤ k := by nlinarith [hka, sq_nonneg a, ha, hcge]
          have ha1 : a = 1 := by nlinarith [hka, hk3, sq_nonneg a, ha, hcle]
          subst ha1
          simp only [one_pow, mul_one] at hka
          omega
        · have h' : b ^ 2 + a ^ 2 + c = k * b * a := by
            rw [show k * b * a = k * a * b by ring]; linarith [h]
          exact step N ih b a k hb ha hgt (by omega) h'
    have zmod7_no1 : ∀ D B : ZMod 7, D * B = 6 → D ^ 2 + B ^ 2 + 1 ≠ 3 * D * B := by decide
    have zmod7_no2 : ∀ D B : ZMod 7, D * B = 6 → D ^ 2 + B ^ 2 + 2 ≠ 4 * D * B := by decide
    constructor
    · refine ⟨76, 4, ?_, ?_, ?_⟩
      · rfl
      · norm_num
      · rw [hr]; norm_num
    · rintro x ⟨n, d, hn7, hd, rfl⟩
      rw [hr]
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · omega
        · exact h
      have hn6 : 6 ≤ n := by omega
      set b := n / d with hb
      have hdb : d * b = n := Nat.mul_div_cancel' hd
      have hd0 : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h; simp at hdb; omega
        · exact h
      have hb0 : 0 < b := by
        rcases Nat.eq_zero_or_pos b with h | h
        · rw [h] at hdb; simp at hdb; omega
        · exact h
      have hmod : (d + b) ^ 2 % n = (d ^ 2 + b ^ 2) % n := by
        have heq : (d + b) ^ 2 = (d ^ 2 + b ^ 2) + n * 2 := by
          have hh : d * b = n := hdb
          rw [← hh]; ring
        rw [heq, Nat.add_mul_mod_self_left]
      rw [hmod]
      have hdb7 : (d : ZMod 7) * (b : ZMod 7) = 6 := by
        have : ((d * b : ℕ) : ZMod 7) = ((6 : ℕ) : ZMod 7) := by
          have : (d * b) % 7 = 6 := by rw [hdb]; exact hn7
          calc ((d * b : ℕ) : ZMod 7) = (((d * b) % 7 : ℕ) : ZMod 7) := by
                  rw [ZMod.natCast_mod]
            _ = ((6 : ℕ) : ZMod 7) := by rw [this]
        push_cast at this
        exact this
      have key1 : ¬ n ∣ (d ^ 2 + b ^ 2 + 1) := by
        intro hdvd
        obtain ⟨k, hk⟩ := hdvd
        have hk' : d ^ 2 + b ^ 2 + 1 = k * d * b := by rw [hk, ← hdb]; ring
        have hk3 : k = 3 := vieta_c 1 (Or.inl rfl) (d + b) d b k hd0 hb0 (le_refl _) hk'
        subst hk3
        have hz : (d : ZMod 7) ^ 2 + (b : ZMod 7) ^ 2 + 1 = 3 * (d : ZMod 7) * (b : ZMod 7) := by
          have : ((d ^ 2 + b ^ 2 + 1 : ℕ) : ZMod 7) = ((3 * d * b : ℕ) : ZMod 7) := by
            rw [hk']
          push_cast at this
          linear_combination this
        exact zmod7_no1 (d : ZMod 7) (b : ZMod 7) hdb7 hz
      have key2 : ¬ n ∣ (d ^ 2 + b ^ 2 + 2) := by
        intro hdvd
        obtain ⟨k, hk⟩ := hdvd
        have hk' : d ^ 2 + b ^ 2 + 2 = k * d * b := by rw [hk, ← hdb]; ring
        have hk4 : k = 4 := vieta_c 2 (Or.inr rfl) (d + b) d b k hd0 hb0 (le_refl _) hk'
        subst hk4
        have hz : (d : ZMod 7) ^ 2 + (b : ZMod 7) ^ 2 + 2 = 4 * (d : ZMod 7) * (b : ZMod 7) := by
          have : ((d ^ 2 + b ^ 2 + 2 : ℕ) : ZMod 7) = ((4 * d * b : ℕ) : ZMod 7) := by
            rw [hk']
          push_cast at this
          linear_combination this
        exact zmod7_no2 (d : ZMod 7) (b : ZMod 7) hdb7 hz
      set m := d ^ 2 + b ^ 2 with hm
      have hlt : m % n < n := Nat.mod_lt _ hn0
      have hdivmod : n * (m / n) + m % n = m := Nat.div_add_mod m n
      have hne1 : m % n ≠ n - 1 := by
        intro h
        apply key1
        refine ⟨m / n + 1, ?_⟩
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hne2 : m % n ≠ n - 2 := by
        intro h
        apply key2
        refine ⟨m / n + 1, ?_⟩
        rw [Nat.mul_add, Nat.mul_one]
        omega
      omega
