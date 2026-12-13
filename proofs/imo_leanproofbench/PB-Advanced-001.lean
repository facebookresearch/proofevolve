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
For a positive integer $n$, let $A_{n}$ be the number of perfect powers less than or equal to $n$. Here, a perfect power is a number that can be expressed in the form $a^{b}$, where $a$ is a positive integer and $b$ is an integer greater than or equal to 2. Prove that there are infinitely many $n$ such that $A_{n}$ divides $n+2024$.
-/
open scoped Classical

theorem PBAdvanced001 (A : ℕ → ℕ)
    (hA : ∀ n, A n = (Finset.Icc 1 n |>.filter fun m => ∃ b a, 0 < a ∧ 2 ≤ b ∧ m = a ^ b).card) :
    {n : ℕ | 0 < n ∧ A n ∣ n + 2024}.Infinite := by
    classical
    set P : ℕ → Prop := fun m => ∃ b a, 0 < a ∧ 2 ≤ b ∧ m = a ^ b with hP
    have hAdef : ∀ n, A n = ((Finset.Icc 1 n).filter P).card := hA
    have hstep : ∀ n, A (n + 1) = A n + (if P (n + 1) then 1 else 0) := by
      intro n
      rw [hAdef, hAdef]
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from ?_]
      · by_cases hpp : P (n + 1)
        · simp only [hpp, if_true]
          rw [Finset.filter_insert, if_pos hpp,
            Finset.card_insert_of_notMem (by simp)]
        · simp only [hpp, if_false, add_zero]
          rw [Finset.filter_insert, if_neg hpp]
      · ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
    have hmono1 : ∀ n, A n ≤ A (n + 1) := by
      intro n; rw [hstep n]; split <;> omega
    have hmonoM : Monotone A := monotone_nat_of_le_succ hmono1
    have hmono : ∀ m n, m ≤ n → A m ≤ A n := fun m n h => hmonoM h
    have hconst : ∀ n j, (∀ i, n < i → i ≤ n + j → ¬ P i) → A (n + j) = A n := by
      intro n j
      induction j with
      | zero => intro _; simp
      | succ k ih =>
        intro hfree
        have hk : A (n + k) = A n := ih (fun i hi1 hi2 => hfree i hi1 (by omega))
        have : ¬ P (n + k + 1) := hfree (n + k + 1) (by omega) (by omega)
        rw [show n + (k + 1) = (n + k) + 1 from by ring, hstep, if_neg this, add_zero, hk]
    have hApos : ∀ n, 1 ≤ n → 1 ≤ A n := by
      intro n hn
      rw [hAdef]
      have h1 : (1 : ℕ) ∈ (Finset.Icc 1 n).filter P := by
        rw [Finset.mem_filter]
        refine ⟨by simp [Finset.mem_Icc]; omega, ?_⟩
        exact ⟨2, 1, by norm_num⟩
      exact Finset.card_pos.mpr ⟨1, h1⟩
    set H : ℕ → ℕ := fun N => ((Finset.Icc 1 N).filter (fun m => P m ∧ ¬ IsSquare m)).card with hHdef
    have hAdecomp : ∀ N, A N = Nat.sqrt N + H N := by
      intro N
      rw [hAdef]
      have hsplit : ((Finset.Icc 1 N).filter P).card
          = ((Finset.Icc 1 N).filter (fun m => P m ∧ IsSquare m)).card
            + ((Finset.Icc 1 N).filter (fun m => P m ∧ ¬ IsSquare m)).card := by
        rw [← Finset.card_filter_add_card_filter_not (s := (Finset.Icc 1 N).filter P) (p := IsSquare)]
        rw [Finset.filter_filter, Finset.filter_filter]
      rw [hsplit]
      congr 1
      · have heq : (Finset.Icc 1 N).filter (fun m => P m ∧ IsSquare m)
            = (Finset.Icc 1 N).filter (fun m => IsSquare m) := by
          apply Finset.filter_congr
          intro m hm
          simp only [Finset.mem_Icc] at hm
          constructor
          · rintro ⟨_, h⟩; exact h
          · intro h
            refine ⟨?_, h⟩
            obtain ⟨aa, rfl⟩ := h
            refine ⟨2, aa, ?_, by norm_num, by ring⟩
            rcases Nat.eq_zero_or_pos aa with h0 | h0
            · subst h0; simp at hm
            · exact h0
        rw [heq]
        have himg : (Finset.Icc 1 N).filter (fun m => IsSquare m)
            = (Finset.Icc 1 (Nat.sqrt N)).image (fun aa => aa ^ 2) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨hm1, hmN⟩, aa, rfl⟩
            refine ⟨aa, ⟨?_, ?_⟩, by ring⟩
            · nlinarith
            · rw [Nat.le_sqrt']; nlinarith [sq_nonneg aa]
          · rintro ⟨aa, ⟨ha1, haN⟩, rfl⟩
            refine ⟨⟨by nlinarith, ?_⟩, aa, by ring⟩
            rw [Nat.le_sqrt'] at haN; nlinarith
        rw [himg, Finset.card_image_of_injOn, Nat.card_Icc]
        · omega
        · intro x hx y hy hxy
          simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
          nlinarith [hx.1, hy.1]
    have growlem : ∀ L, 45 ≤ L → (16 * L^2 + 2)^3 ≤ 2^L := by
      intro L hL
      induction L with
      | zero => omega
      | succ n ih =>
        rcases Nat.lt_or_ge n 45 with h | h
        · have hn45 : n + 1 = 45 := by omega
          rw [hn45]; norm_num
        · have ihn := ih h
          have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          rw [h2]
          have hlin : 5 * (16 * (n+1)^2 + 2) ≤ 6 * (16 * n^2 + 2) := by nlinarith [h]
          have hcube : 125 * (16 * (n+1)^2 + 2)^3 ≤ 216 * (16 * n^2 + 2)^3 := by
            have := Nat.pow_le_pow_left hlin 3; nlinarith [this]
          have hX3 : (16 * (n+1)^2 + 2)^3 ≤ 2 * (16 * n^2 + 2)^3 := by
            set u := (16 * (n+1)^2 + 2)^3; set v := (16 * n^2 + 2)^3; omega
          calc (16 * (n+1)^2 + 2)^3 ≤ 2 * (16 * n^2 + 2)^3 := hX3
            _ ≤ 2 * 2^n := by omega
    have hKey : ∀ N, 2^45 ≤ N → 2 * H N + 1 < Nat.sqrt N := by
      intro N hN
      set L := Nat.log 2 N with hLdef
      set c3set := (Finset.Icc 2 (Nat.sqrt N)).filter (fun aa => aa ^ 3 ≤ N) with hc3set
      set c := c3set.card with hc
      set T := ((Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 3 L)).filter
          (fun p => p.1 ^ p.2 ≤ N) with hT
      have hHT : H N ≤ T.card := by
        show ((Finset.Icc 1 N).filter (fun m => P m ∧ ¬ IsSquare m)).card ≤ T.card
        have hsub : (Finset.Icc 1 N).filter (fun m => P m ∧ ¬ IsSquare m)
            ⊆ T.image (fun p => p.1 ^ p.2) := by
          intro m hm
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          obtain ⟨⟨hm1, hmN⟩, hmP, hmnsq⟩ := hm
          obtain ⟨b, aa, ha, hb, hmab⟩ := hmP
          have ha2 : 2 ≤ aa := by
            by_contra hh; push_neg at hh
            interval_cases aa
            · exact hmnsq ⟨1, by rw [hmab]; simp⟩
          have hb3 : 3 ≤ b := by
            by_contra hh; push_neg at hh
            interval_cases b
            · exact hmnsq ⟨aa, by rw [hmab]; ring⟩
          have habN : aa ^ b ≤ N := by rw [← hmab]; exact hmN
          rw [Finset.mem_image]
          refine ⟨(aa, b), ?_, by rw [← hmab]⟩
          rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          refine ⟨⟨⟨ha2, ?_⟩, ⟨hb3, ?_⟩⟩, habN⟩
          · rw [Nat.le_sqrt']
            calc aa ^ 2 ≤ aa ^ b := Nat.pow_le_pow_right (by omega) (by omega)
              _ ≤ N := habN
          · rw [hLdef, Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega : N ≠ 0)]
            calc (2:ℕ) ^ b ≤ aa ^ b := Nat.pow_le_pow_left (by omega) b
              _ ≤ N := habN
        calc ((Finset.Icc 1 N).filter (fun m => P m ∧ ¬ IsSquare m)).card
            ≤ (T.image (fun p => p.1 ^ p.2)).card := Finset.card_le_card hsub
          _ ≤ T.card := Finset.card_image_le
      have hTle : T.card ≤ c * L := by
        have hsub2 : T ⊆ c3set ×ˢ (Finset.Icc 3 L) := by
          intro p hp
          rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          obtain ⟨⟨⟨ha2, haS⟩, hb3, hbL⟩, hab⟩ := hp
          rw [Finset.mem_product]
          refine ⟨?_, by rw [Finset.mem_Icc]; exact ⟨hb3, hbL⟩⟩
          rw [hc3set, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨ha2, haS⟩, ?_⟩
          calc p.1 ^ 3 ≤ p.1 ^ p.2 := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ N := hab
        calc T.card ≤ (c3set ×ˢ (Finset.Icc 3 L)).card := Finset.card_le_card hsub2
          _ = c * (Finset.Icc 3 L).card := by rw [Finset.card_product]
          _ ≤ c * L := by
              have : (Finset.Icc 3 L).card ≤ L := by rw [Nat.card_Icc]; omega
              exact Nat.mul_le_mul_left c this
      have hdc : ∀ x, x ∈ c3set ↔ (2 ≤ x ∧ x ^ 3 ≤ N) := by
        intro x
        simp only [hc3set, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, by rw [Nat.le_sqrt']; nlinarith [h2, h1]⟩, h2⟩
      have hcube1 : (c + 1) ^ 3 ≤ N := by
        have h2mem : 2 ∈ c3set := by rw [hdc]; exact ⟨le_refl _, by nlinarith [hN]⟩
        have hne : c3set.Nonempty := ⟨2, h2mem⟩
        set M := c3set.max' hne with hM
        have hMmem : M ∈ c3set := c3set.max'_mem hne
        have hMcube : M ^ 3 ≤ N := (hdc M).mp hMmem |>.2
        have hMge : 2 ≤ M := (hdc M).mp hMmem |>.1
        have hsetEq : c3set = Finset.Icc 2 M := by
          apply Finset.Subset.antisymm
          · intro x hx; rw [Finset.mem_Icc]; exact ⟨(hdc x).mp hx |>.1, c3set.le_max' x hx⟩
          · intro x hx; rw [Finset.mem_Icc] at hx; rw [hdc]
            exact ⟨hx.1, le_trans (Nat.pow_le_pow_left hx.2 3) hMcube⟩
        have hcard : c = M - 1 := by rw [hc, hsetEq, Nat.card_Icc]; omega
        have : c + 1 = M := by omega
        rw [this]; exact hMcube
      have hL45 : 45 ≤ L := by
        rw [hLdef]
        calc 45 = Nat.log 2 (2^45) := by rw [Nat.log_pow (by norm_num)]
          _ ≤ Nat.log 2 N := Nat.log_mono_right hN
      have hlow : 16 * L^2 ≤ c := by
        have hg := growlem L hL45
        have h2LN : (2:ℕ)^L ≤ N := by rw [hLdef]; exact Nat.pow_log_le_self 2 (by omega)
        have hcubele : (16 * L^2 + 2)^3 ≤ N := le_trans hg h2LN
        have hsub3 : Finset.Icc 2 (16 * L^2 + 2) ⊆ c3set := by
          intro x hx
          rw [Finset.mem_Icc] at hx
          rw [hdc]
          refine ⟨hx.1, ?_⟩
          calc x ^ 3 ≤ (16 * L^2 + 2) ^ 3 := Nat.pow_le_pow_left hx.2 3
            _ ≤ N := hcubele
        have hcc : (Finset.Icc 2 (16 * L^2 + 2)).card ≤ c := by rw [hc]; exact Finset.card_le_card hsub3
        rw [Nat.card_Icc] at hcc
        omega
      have hHNle : H N ≤ c * L := le_trans hHT hTle
      have hkey2 : (4 * c * L)^2 ≤ N := by
        have he : (4 * c * L)^2 = 16 * (c^2 * L^2) := by ring
        rw [he]
        calc 16 * (c^2 * L^2) = c^2 * (16 * L^2) := by ring
          _ ≤ c^2 * c := Nat.mul_le_mul_left _ hlow
          _ = c^3 := by ring
          _ ≤ (c+1)^3 := Nat.pow_le_pow_left (by omega) 3
          _ ≤ N := hcube1
      have h4cL : 4 * (c * L) ≤ Nat.sqrt N := by
        rw [Nat.le_sqrt']
        have he : (4 * (c * L))^2 = (4 * c * L)^2 := by ring
        rw [he]; exact hkey2
      have hcLpos : 1 ≤ c * L := by
        have hc1 : 1 ≤ c := by nlinarith [hlow, hL45]
        have hL1 : 1 ≤ L := by omega
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      set w := c * L with hw
      omega
    have hcleangap : ∀ K, ∃ k, K < k ∧ (∀ i, k^2 < i → i < (k+1)^2 → ¬ P i) := by
      intro K
      set K' := max K (2^23) with hK'
      have hK'16 : 2^23 ≤ K' := le_max_right _ _
      have hK'K : K ≤ K' := le_max_left _ _
      set C := Finset.Ioc K' (2 * K') with hC
      have hCcard : C.card = K' := by rw [hC, Nat.card_Ioc]; omega
      set Dirty := C.filter (fun k => ∃ i, k^2 < i ∧ i < (k+1)^2 ∧ P i) with hDirty
      set N := (2 * K' + 1)^2 with hN
      have hsub : Dirty ⊆ ((Finset.Icc 1 N).filter (fun m => P m ∧ ¬ IsSquare m)).image Nat.sqrt := by
        intro k hk
        rw [hDirty, Finset.mem_filter] at hk
        obtain ⟨hkC, i, hi1, hi2, hiP⟩ := hk
        rw [hC, Finset.mem_Ioc] at hkC
        rw [Finset.mem_image]
        refine ⟨i, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, ?_⟩, hiP, ?_⟩
          · have : (k+1)^2 ≤ (2 * K' + 1)^2 := by nlinarith [hkC.2]
            rw [hN]; omega
          · rintro ⟨j, hj⟩
            have hji : i = j * j := hj
            have hk2 : k^2 < j * j := by rw [← hji]; exact hi1
            have hjk1 : j * j < (k+1)^2 := by rw [← hji]; exact hi2
            have hkj : k < j := by nlinarith
            have hjk : j < k + 1 := by nlinarith
            omega
        · symm
          rw [Nat.eq_sqrt']
          refine ⟨by nlinarith [hi1], by nlinarith [hi2]⟩
      have hDle : Dirty.card ≤ H N := by
        show Dirty.card ≤ ((Finset.Icc 1 N).filter (fun m => P m ∧ ¬ IsSquare m)).card
        calc Dirty.card ≤ (((Finset.Icc 1 N).filter (fun m => P m ∧ ¬ IsSquare m)).image Nat.sqrt).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.Icc 1 N).filter (fun m => P m ∧ ¬ IsSquare m)).card := Finset.card_image_le
      have hHN : H N < K' := by
        have h256 : 2^45 ≤ N := by
          rw [hN]
          have h1 : (2:ℕ)^45 ≤ (2^23)^2 := by norm_num
          have h2 : ((2:ℕ)^23)^2 ≤ (2 * K' + 1)^2 := Nat.pow_le_pow_left (by omega) 2
          omega
        have hk2 := hKey N h256
        have hsqN : Nat.sqrt N = 2 * K' + 1 := by rw [hN, Nat.sqrt_eq']
        rw [hsqN] at hk2
        omega
      have hne : Dirty ≠ C := by
        intro heq
        rw [heq, hCcard] at hDle
        omega
      have hex : ∃ k ∈ C, k ∉ Dirty := by
        by_contra hcon
        push_neg at hcon
        exact hne (Finset.Subset.antisymm (Finset.filter_subset _ _) (fun k hk => hcon k hk))
      obtain ⟨k, hkC, hknd⟩ := hex
      rw [hC, Finset.mem_Ioc] at hkC
      refine ⟨k, by omega, ?_⟩
      intro i hi1 hi2 hiP
      apply hknd
      rw [hDirty, Finset.mem_filter]
      refine ⟨?_, i, hi1, hi2, hiP⟩
      rw [hC, Finset.mem_Ioc]; omega
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨k, hk1, hclean⟩ := hcleangap (max a (2^23))
    have hkbig : 2^23 < k := lt_of_le_of_lt (le_max_right a (2^23)) hk1
    have hkgt_a : a < k := lt_of_le_of_lt (le_max_left a (2^23)) hk1
    set c := A (k^2) with hc
    have hk1le : 1 ≤ k := by omega
    have hk2pos : 1 ≤ k^2 := by nlinarith [hk1le]
    have hcpos : 1 ≤ c := hApos _ hk2pos
    have hclt : c ≤ 2 * k := by
      have hd := hAdecomp (k^2)
      have hsq : Nat.sqrt (k^2) = k := by rw [Nat.sqrt_eq']
      have hh : H (k^2) ≤ k := by
        have hthr : 2^45 ≤ k^2 := by
          have h1 : (2:ℕ)^45 ≤ (2^23)^2 := by norm_num
          have h2 : ((2:ℕ)^23)^2 ≤ k^2 := Nat.pow_le_pow_left (by omega) 2
          omega
        have := hKey (k^2) hthr
        rw [hsq] at this
        omega
      rw [hc, hd, hsq]; omega
    have hmulti : ∃ t, k^2 ≤ t ∧ t < k^2 + c ∧ c ∣ (t + 2024) := by
      set r := (k^2 + 2024) % c with hr
      have hrlt : r < c := Nat.mod_lt _ (by omega)
      by_cases hr0 : r = 0
      · exact ⟨k^2, le_refl _, by omega, Nat.dvd_of_mod_eq_zero (by rw [← hr]; exact hr0)⟩
      · refine ⟨k^2 + (c - r), by omega, by omega, ?_⟩
        have hdm : c * ((k^2 + 2024) / c) + r = k^2 + 2024 := by
          rw [hr]; exact Nat.div_add_mod (k^2 + 2024) c
        refine ⟨(k^2 + 2024) / c + 1, ?_⟩
        have : k^2 + (c - r) + 2024 = c * ((k^2 + 2024) / c) + c := by omega
        rw [this]; ring
    obtain ⟨t, ht1, ht2, htdvd⟩ := hmulti
    have hAt : A t = c := by
      rcases Nat.eq_or_lt_of_le ht1 with heq | hlt
      · rw [hc, ← heq]
      · obtain ⟨j, hj⟩ : ∃ j, t = k^2 + j := ⟨t - k^2, by omega⟩
        have hfree : ∀ i, k^2 < i → i ≤ k^2 + j → ¬ P i := by
          intro i hi1 hi2
          apply hclean i hi1
          have hexp : (k+1)^2 = k^2 + 2*k + 1 := by ring
          have hjb : k^2 + j < (k+1)^2 := by rw [hexp]; omega
          omega
        rw [hj]
        rw [hconst (k^2) j hfree]
    have hk2ge : k ≤ k^2 := by nlinarith [hk1le]
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · omega
    · rw [hAt]; exact htdvd
    · omega
