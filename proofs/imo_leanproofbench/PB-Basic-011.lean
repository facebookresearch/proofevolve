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

-- Let $A\subset \{1,2,\ldots,2000\}$, $|A|=1000$, such that $a$ does not divide $b$ for all distinct elements $a,b\in A$. For a set $X$ as above let us denote with $m_{X}$ the smallest element in $X$. Find $\min m_{A}$ (for all $A$ with the above properties).
-- Answer: 64

variable (A : Finset ℕ)

def Acond := A ⊆ Finset.Icc 1 2000 ∧ A.card = 1000 ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

theorem PBBasic011 : sInf { Finset.min A | (A : Finset ℕ) (_ : Acond A) } = 64 := by
    set S := { Finset.min A | (A : Finset ℕ) (_ : Acond A) } with hS
    -- ===== helper: odd count =====
    have odds_card : ((Finset.Icc 1 2000).filter (fun n => Odd n)).card = 1000 := by
      rw [show (1000:ℕ) = (Finset.range 1000).card from by simp]
      apply Finset.card_bij (fun n _ => (n - 1) / 2)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha
        simp only [Finset.mem_range]; omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
        obtain ⟨_, oa⟩ := ha; obtain ⟨_, ob⟩ := hb
        rw [Nat.odd_iff] at oa ob; omega
      · intro b hb
        simp only [Finset.mem_range] at hb
        refine ⟨2*b+1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨by omega, ?_⟩; rw [Nat.odd_iff]; omega
        · omega
    -- ===== helper: surjectivity onto odds =====
    have surj_odd : ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 2000 → A.card = 1000 →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b) →
        ∀ q ∈ (Finset.Icc 1 2000).filter (fun n => Odd n), ∃ a ∈ A, ordCompl[2] a = q := by
      intro A hsub hcard hanti q hq
      set f : ℕ → ℕ := fun n => ordCompl[2] n with hf
      have hmaps : ∀ a ∈ A, f a ∈ (Finset.Icc 1 2000).filter (fun n => Odd n) := by
        intro a ha
        have hpos : 0 < a := by have := hsub ha; simp only [Finset.mem_Icc] at this; omega
        have haub : a ≤ 2000 := by have := hsub ha; simp only [Finset.mem_Icc] at this; omega
        simp only [Finset.mem_filter, Finset.mem_Icc, hf]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact Nat.ordCompl_pos 2 hpos.ne'
        · exact le_trans (Nat.ordCompl_le a 2) haub
        · rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
          exact Nat.not_dvd_ordCompl (by norm_num) hpos.ne'
      have hinj : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b := by
        intro a ha b hb hfab
        by_contra hne
        have hpa : 0 < a := by have := hsub ha; simp only [Finset.mem_Icc] at this; omega
        have hpb : 0 < b := by have := hsub hb; simp only [Finset.mem_Icc] at this; omega
        have hfa : ordProj[2] a * ordCompl[2] a = a := Nat.ordProj_mul_ordCompl_eq_self a 2
        have hfb : ordProj[2] b * ordCompl[2] b = b := Nat.ordProj_mul_ordCompl_eq_self b 2
        have hfab' : ordCompl[2] a = ordCompl[2] b := hfab
        rcases le_total (a.factorization 2) (b.factorization 2) with hle | hle
        · have : a ∣ b := by
            conv_rhs => rw [← hfb]
            rw [← hfa, ← hfab']
            exact mul_dvd_mul (pow_dvd_pow 2 hle) dvd_rfl
          exact hanti a ha b hb hne this
        · have : b ∣ a := by
            conv_rhs => rw [← hfa]
            rw [← hfb, hfab']
            exact mul_dvd_mul (pow_dvd_pow 2 hle) dvd_rfl
          exact hanti b hb a ha (Ne.symm hne) this
      have himg : (A.image f).card = A.card := Finset.card_image_of_injOn (fun a ha b hb => hinj a ha b hb)
      have hsubimg : A.image f ⊆ (Finset.Icc 1 2000).filter (fun n => Odd n) := by
        intro x hx; simp only [Finset.mem_image] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hmaps a ha
      have heq : A.image f = (Finset.Icc 1 2000).filter (fun n => Odd n) := by
        apply Finset.eq_of_subset_of_card_le hsubimg
        rw [odds_card, himg, hcard]
      rw [← heq] at hq
      simp only [Finset.mem_image] at hq
      obtain ⟨a, ha, hax⟩ := hq
      exact ⟨a, ha, hax⟩
    -- ===== helper: lower bound (every element >= 64) =====
    have lower_bound : ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 2000 → A.card = 1000 →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b) → ∀ y ∈ A, 64 ≤ y := by
      intro A hsub hcard hanti y hyA
      have hsurj := surj_odd A hsub hcard hanti
      have hypos : 0 < y := by have := hsub hyA; simp only [Finset.mem_Icc] at this; omega
      have hyub : y ≤ 2000 := by have := hsub hyA; simp only [Finset.mem_Icc] at this; omega
      set q := ordCompl[2] y with hqdef
      set e := y.factorization 2 with hedef
      have hqodd : Odd q := by
        rw [hqdef, Nat.odd_iff, ← Nat.two_dvd_ne_zero]
        exact Nat.not_dvd_ordCompl (by norm_num) hypos.ne'
      have hqpos : 0 < q := Nat.ordCompl_pos 2 hypos.ne'
      have hqle : q ≤ 2000 := le_trans (Nat.ordCompl_le y 2) hyub
      have hyeq : 2 ^ e * q = y := by rw [hqdef, hedef]; exact Nat.ordProj_mul_ordCompl_eq_self y 2
      have climb : ∀ j : ℕ, 3 ^ j * q ≤ 2000 → e ≥ j := by
        have climb0 : ∀ j : ℕ, 3 ^ j * q ≤ 2000 → ∃ a ∈ A, ordCompl[2] a = 3 ^ j * q ∧ a.factorization 2 + j ≤ e := by
          intro j
          induction j with
          | zero =>
            intro _
            refine ⟨y, hyA, ?_, ?_⟩
            · rw [pow_zero, one_mul]
            · simp [hedef]
          | succ k ih =>
            intro hk1
            have hk : 3 ^ k * q ≤ 2000 := by
              calc 3 ^ k * q ≤ 3 ^ (k+1) * q := by
                    apply Nat.mul_le_mul_right
                    exact Nat.pow_le_pow_right (by norm_num) (by omega)
                _ ≤ 2000 := hk1
            obtain ⟨a, haA, haodd, hae⟩ := ih hk
            have hodd1 : Odd (3 ^ (k+1) * q) := Odd.mul (Odd.pow (by norm_num)) hqodd
            have hmem : 3 ^ (k+1) * q ∈ (Finset.Icc 1 2000).filter (fun n => Odd n) := by
              simp only [Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨?_, hk1⟩, hodd1⟩
              have : 0 < 3 ^ (k+1) * q := by positivity
              omega
            obtain ⟨b, hbA, hbodd⟩ := hsurj _ hmem
            have hbpos : 0 < b := by have := hsub hbA; simp only [Finset.mem_Icc] at this; omega
            have hapos : 0 < a := by have := hsub haA; simp only [Finset.mem_Icc] at this; omega
            have hane : a ≠ b := by
              intro h; rw [h, hbodd] at haodd
              have h3 : 3 ^ k * q < 3 ^ (k+1) * q := by
                apply Nat.mul_lt_mul_right hqpos |>.mpr
                exact Nat.pow_lt_pow_right (by norm_num) (by omega)
              omega
            have hafac : 2 ^ (a.factorization 2) * (3 ^ k * q) = a := by
              rw [← haodd]; exact Nat.ordProj_mul_ordCompl_eq_self a 2
            have hbfac : 2 ^ (b.factorization 2) * (3 ^ (k+1) * q) = b := by
              rw [← hbodd]; exact Nat.ordProj_mul_ordCompl_eq_self b 2
            have hnotab : ¬ a ∣ b := hanti a haA b hbA hane
            have hvlt : b.factorization 2 < a.factorization 2 := by
              by_contra hle
              push_neg at hle
              apply hnotab
              rw [← hafac, ← hbfac]
              apply mul_dvd_mul (pow_dvd_pow 2 hle)
              exact ⟨3, by ring⟩
            refine ⟨b, hbA, hbodd, ?_⟩
            omega
        intro j hj
        obtain ⟨a, _, _, hle⟩ := climb0 j hj
        omega
      have key : ∃ J, 3 ^ J * q ≤ 2000 ∧ 64 ≤ 2 ^ J * q := by
        rcases le_or_gt q 2 with h | h
        · exact ⟨6, by nlinarith [h, hqpos], by nlinarith [hqpos]⟩
        rcases le_or_gt q 8 with h2 | h2
        · exact ⟨5, by nlinarith, by nlinarith⟩
        rcases le_or_gt q 24 with h3 | h3
        · exact ⟨4, by nlinarith, by nlinarith⟩
        rcases le_or_gt q 74 with h4 | h4
        · exact ⟨3, by nlinarith, by nlinarith⟩
        rcases le_or_gt q 222 with h5 | h5
        · exact ⟨2, by nlinarith, by nlinarith⟩
        rcases le_or_gt q 666 with h6 | h6
        · exact ⟨1, by nlinarith, by nlinarith⟩
        · exact ⟨0, by simpa using hqle, by simp; omega⟩
      obtain ⟨J, hJ1, hJ2⟩ := key
      have heJ : e ≥ J := climb J hJ1
      calc 64 ≤ 2 ^ J * q := hJ2
        _ ≤ 2 ^ e * q := by apply Nat.mul_le_mul_right; exact Nat.pow_le_pow_right (by norm_num) heJ
        _ = y := hyeq
    -- ===== construction lemmas about g q = 2^(log 3 (2000/q)) * q =====
    have gJ_le : ∀ q : ℕ, 1 ≤ q → q ≤ 2000 → 3 ^ (Nat.log 3 (2000/q)) * q ≤ 2000 := by
      intro q hq hq2
      set J := Nat.log 3 (2000/q)
      have hdvpos : 2000 / q ≠ 0 := by rw [Nat.div_ne_zero_iff] <;> omega
      have h1 : 3 ^ J ≤ 2000 / q := Nat.pow_log_le_self 3 hdvpos
      calc 3 ^ J * q ≤ (2000/q) * q := Nat.mul_le_mul_right q h1
        _ ≤ 2000 := Nat.div_mul_le_self 2000 q
    have gJ_gt : ∀ q : ℕ, 1 ≤ q → q ≤ 2000 → 2000 < 3 ^ (Nat.log 3 (2000/q) + 1) * q := by
      intro q hq hq2
      set J := Nat.log 3 (2000/q)
      have h2 : 2000/q < 3 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h3 : 2000 < (2000/q + 1) * q := by
        have hmod := Nat.div_add_mod 2000 q
        have hlt : 2000 % q < q := Nat.mod_lt 2000 (by omega)
        nlinarith [hmod, hlt]
      calc 2000 < (2000/q + 1) * q := h3
        _ ≤ 3 ^ (J+1) * q := by apply Nat.mul_le_mul_right; omega
    have g_ge_64 : ∀ q : ℕ, 1 ≤ q → q ≤ 2000 → 64 ≤ 2 ^ (Nat.log 3 (2000/q)) * q := by
      intro q hq hq2
      have hle := gJ_le q hq hq2
      have hgt := gJ_gt q hq hq2
      have hJle6 : Nat.log 3 (2000/q) ≤ 6 := by
        by_contra h
        push_neg at h
        have hpow : (2187:ℕ) ≤ 3 ^ (Nat.log 3 (2000/q)) := by
          calc (2187:ℕ) = 3 ^ 7 := by norm_num
            _ ≤ 3 ^ (Nat.log 3 (2000/q)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith [hpow, hq, hle]
      generalize hJeq : Nat.log 3 (2000/q) = J at *
      interval_cases J <;> (norm_num at hgt ⊢; omega)
    have g_le_2000 : ∀ q : ℕ, 1 ≤ q → q ≤ 2000 → 2 ^ (Nat.log 3 (2000/q)) * q ≤ 2000 := by
      intro q hq hq2
      have hle := gJ_le q hq hq2
      calc 2 ^ (Nat.log 3 (2000/q)) * q ≤ 3 ^ (Nat.log 3 (2000/q)) * q := by
            apply Nat.mul_le_mul_right
            exact Nat.pow_le_pow_left (by norm_num) _
        _ ≤ 2000 := hle
    have oddpart_g : ∀ J q : ℕ, Odd q → ordCompl[2] (2 ^ J * q) = q := by
      intro J q hq
      have hqpos : 0 < q := hq.pos
      have h2 : ¬ (2 ∣ q) := by rw [Nat.two_dvd_ne_zero]; exact Nat.odd_iff.mp hq
      have hfac : (2 ^ J * q).factorization 2 = J := by
        rw [Nat.factorization_mul (by positivity) (by omega)]
        simp only [Finsupp.add_apply]
        rw [Nat.Prime.factorization_pow (by norm_num)]
        have hqf : q.factorization 2 = 0 := by
          rw [Nat.factorization_eq_zero_iff]; right; left; exact h2
        simp [hqf]
      show 2 ^ J * q / 2 ^ (2 ^ J * q).factorization 2 = q
      rw [hfac, Nat.mul_div_cancel_left _ (by positivity)]
    have g_antichain : ∀ q q' : ℕ, 1 ≤ q → q ≤ 2000 → Odd q → 1 ≤ q' → q' ≤ 2000 → Odd q' →
        q ≠ q' → ¬ (2 ^ (Nat.log 3 (2000/q)) * q) ∣ (2 ^ (Nat.log 3 (2000/q')) * q') := by
      intro q q' hq hq2 hqo hq' hq'2 hq'o hne hdvd
      set J := Nat.log 3 (2000/q) with hJ
      set J' := Nat.log 3 (2000/q') with hJ'
      have hqodd2 : Nat.Coprime q (2 ^ J') := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hqo)
      have hqdvdq' : q ∣ q' := by
        have hh : q ∣ 2 ^ J' * q' := by
          have hqdvd : q ∣ 2 ^ J * q := ⟨2 ^ J, by ring⟩
          exact hqdvd.trans hdvd
        rw [mul_comm] at hh
        exact (Nat.Coprime.dvd_of_dvd_mul_right hqodd2 hh)
      have hqlt : q < q' := by
        rcases lt_trichotomy q q' with h | h | h
        · exact h
        · exact absurd h hne
        · exfalso; have := Nat.le_of_dvd (by omega) hqdvdq'; omega
      have hq'ge : 3 * q ≤ q' := by
        obtain ⟨c, hc⟩ := hqdvdq'
        have hcodd : Odd c := by
          rcases Nat.even_or_odd c with he | ho
          · exfalso
            obtain ⟨d, hd⟩ := he
            have hev : Even q' := ⟨q*d, by rw [hc, hd]; ring⟩
            rw [Nat.even_iff] at hev; rw [Nat.odd_iff] at hq'o; omega
          · exact ho
        have hcge : 3 ≤ c := by
          rcases Nat.lt_or_ge c 3 with hlt | hge
          · interval_cases c
            · simp at hc; omega
            · omega
            · exfalso; rw [Nat.odd_iff] at hcodd; omega
          · exact hge
        calc 3 * q ≤ c * q := by apply Nat.mul_le_mul_right; omega
          _ = q' := by rw [hc]; ring
      have hJmono : J' ≤ J := by
        apply Nat.log_mono_right
        apply Nat.div_le_div_left (by omega) (by omega)
      have hJadic : J ≤ J' := by
        have h1 : 2 ^ J ∣ 2 ^ J * q := ⟨q, by ring⟩
        have h2 : 2 ^ J ∣ 2 ^ J' * q' := h1.trans hdvd
        have hcop : Nat.Coprime (2 ^ J) q' := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hq'o)
        have hhh : 2 ^ J ∣ 2 ^ J' := Nat.Coprime.dvd_of_dvd_mul_right hcop h2
        exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hhh
      have hJeq : J = J' := le_antisymm hJadic hJmono
      have hcon1 : 3 ^ J' * q' ≤ 2000 := gJ_le q' hq' hq'2
      have hcon2 : 2000 < 3 ^ (J + 1) * q := gJ_gt q hq hq2
      have hmid : 3 ^ (J+1) * q ≤ 3 ^ J' * q' := by
        rw [hJeq]
        calc 3 ^ (J'+1) * q = 3 ^ J' * (3 * q) := by ring
          _ ≤ 3 ^ J' * q' := by apply Nat.mul_le_mul_left; exact hq'ge
      omega
    have g_one : (2 : ℕ) ^ (Nat.log 3 (2000/1)) * 1 = 64 := by
      have hlog : Nat.log 3 (2000/1) = 6 := by
        have : (2000/1 : ℕ) = 2000 := by norm_num
        rw [this, Nat.log_eq_iff (by norm_num)]
        norm_num
      rw [hlog]; norm_num
    -- ===== assemble the construction A0 =====
    set g : ℕ → ℕ := fun q => 2 ^ (Nat.log 3 (2000/q)) * q with hgdef
    set A0 : Finset ℕ := ((Finset.Icc 1 2000).filter (fun n => Odd n)).image g with hA0
    have hA0mem : ∀ x ∈ A0, ∃ q, 1 ≤ q ∧ q ≤ 2000 ∧ Odd q ∧ g q = x := by
      intro x hx
      rw [hA0, Finset.mem_image] at hx
      obtain ⟨q, hq, hqx⟩ := hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      exact ⟨q, hq.1.1, hq.1.2, hq.2, hqx⟩
    have hginj : Set.InjOn g ((Finset.Icc 1 2000).filter (fun n => Odd n)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      have := oddpart_g (Nat.log 3 (2000/a)) a ha.2
      have hb' := oddpart_g (Nat.log 3 (2000/b)) b hb.2
      have : ordCompl[2] (g a) = a := this
      have : ordCompl[2] (g b) = b := hb'
      rw [← oddpart_g (Nat.log 3 (2000/a)) a ha.2, ← oddpart_g (Nat.log 3 (2000/b)) b hb.2]
      rw [hgdef] at hab
      simp only at hab
      rw [hab]
    have hAcond : Acond A0 := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨q, hq1, hq2, hqo, hgx⟩ := hA0mem x hx
        rw [Finset.mem_Icc]
        rw [← hgx, hgdef]
        simp only
        constructor
        · have := g_ge_64 q hq1 hq2; omega
        · exact g_le_2000 q hq1 hq2
      · rw [hA0, Finset.card_image_of_injOn hginj, odds_card]
      · intro a ha b hb hab
        obtain ⟨qa, ha1, ha2, hao, hga⟩ := hA0mem a ha
        obtain ⟨qb, hb1, hb2, hbo, hgb⟩ := hA0mem b hb
        have hqne : qa ≠ qb := by
          intro h; apply hab; rw [← hga, ← hgb, h]
        rw [← hga, ← hgb, hgdef]
        simp only
        exact g_antichain qa qb ha1 ha2 hao hb1 hb2 hbo hqne
    have hmin : Finset.min A0 = 64 := by
      have h64mem : (64 : ℕ) ∈ A0 := by
        rw [hA0, Finset.mem_image]
        refine ⟨1, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
        · rw [hgdef]; simp only; exact g_one
      have hge : ∀ x ∈ A0, (64:ℕ) ≤ x := by
        intro x hx
        obtain ⟨q, hq1, hq2, hqo, hgx⟩ := hA0mem x hx
        rw [← hgx, hgdef]; simp only; exact g_ge_64 q hq1 hq2
      apply le_antisymm
      · exact Finset.min_le h64mem
      · rw [Finset.le_min_iff]
        intro y hy
        have hy64 : (64:ℕ) ≤ y := hge y hy
        have : ((64:ℕ) : WithTop ℕ) ≤ (↑y : WithTop ℕ) := WithTop.coe_le_coe.mpr hy64
        simpa using this
    -- ===== conclude =====
    apply le_antisymm
    · apply sInf_le
      exact ⟨A0, hAcond, hmin⟩
    · apply le_sInf
      rintro x ⟨A, hA, rfl⟩
      rw [Finset.le_min_iff]
      intro y hy
      have hy64 : (64 : ℕ) ≤ y := lower_bound A hA.1 hA.2.1 hA.2.2 y hy
      have : ((64:ℕ) : WithTop ℕ) ≤ (↑y : WithTop ℕ) := WithTop.coe_le_coe.mpr hy64
      simpa using this
