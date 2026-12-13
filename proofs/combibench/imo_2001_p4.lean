/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

open Nat

def f {m : ℕ} (n : Finset.Icc 1 m → ℤ) (x : Equiv.Perm (Finset.Icc 1 m)) : ℤ := ∑ i, x i * n i

/--
Let $n_1, n_2, \dots , n_m$ be integers where $m>1$ is odd. Let $x = (x_1, \dots , x_m)$ denote a permutation of the integers $1, 2, \cdots , m$. Let $f(x) = x_1n_1 + x_2n_2 + ... + x_mn_m$. Show that for some distinct permutations $a$, $b$ the difference $f(a) - f(b)$ is a multiple of $m!$.
-/
theorem imo_2001_p4 (m : ℕ) (h_m_pos: m > 1) (h_m_odd: Odd m) (n : Finset.Icc 1 m → ℤ):
    ∃ a b : Equiv.Perm (Finset.Icc 1 m), a ≠ b ∧ ↑(m !) ∣ (f n a - f n b) := by
    -- ===== Helper 1: sum of ZMod values equals range sum =====
    have sum_zmod_val : ∀ (N : ℕ) [NeZero N], (∑ z : ZMod N, z.val) = ∑ i ∈ Finset.range N, i := by
      intro N _
      apply Finset.sum_nbij' (fun z : ZMod N => z.val) (fun i : ℕ => (i : ZMod N))
      · intro z _; rw [Finset.mem_range]; exact ZMod.val_lt z
      · intro i _; exact Finset.mem_univ _
      · intro z _; exact ZMod.natCast_rightInverse z
      · intro i hi; rw [Finset.mem_range] at hi; exact ZMod.val_natCast_of_lt hi
      · intro z _; rfl
    -- ===== Helper 2: sum of all ZMod elements =====
    have sum_zmod : ∀ (N : ℕ) [NeZero N], (∑ z : ZMod N, z) = ((N * (N - 1) / 2 : ℕ) : ZMod N) := by
      intro N _
      have h1 : (∑ z : ZMod N, z) = ((∑ z : ZMod N, z.val : ℕ) : ZMod N) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro z _
        exact (ZMod.natCast_rightInverse z).symm
      rw [h1, sum_zmod_val, Finset.sum_range_id]
    -- ===== Helper 3: sum of all ZMod elements is nonzero for even N ≥ 2 =====
    have sum_zmod_ne_zero : ∀ (N : ℕ) [NeZero N], Even N → 2 ≤ N → (∑ z : ZMod N, z) ≠ 0 := by
      intro N _ hev h2
      obtain ⟨k, hk⟩ := hev
      have hkval : N = 2 * k := by omega
      have hk1 : k ≥ 1 := by omega
      rw [sum_zmod N]
      rw [Ne, ZMod.natCast_eq_zero_iff]
      have hval : N * (N - 1) / 2 = k * (N - 1) := by
        have he : N * (N - 1) = 2 * (k * (N - 1)) := by rw [hkval]; ring
        rw [he, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      rw [hval]
      intro hdvd
      have hk2 : 2 ∣ (N - 1) := by
        rw [hkval] at hdvd ⊢
        rcases hdvd with ⟨c, hc⟩
        have hcc : k * (2 * k - 1) = k * (2 * c) := by rw [hc]; ring
        have h2' : 2 * k - 1 = 2 * c := Nat.eq_of_mul_eq_mul_left (by omega) hcc
        exact ⟨c, h2'⟩
      omega
    -- ===== Helper 4 (Fact A): m! divides the total sum ∑ x, f n x =====
    have factA : ((m ! : ℤ)) ∣ (∑ x : Equiv.Perm (Finset.Icc 1 m), f n x) := by
      set C : Finset.Icc 1 m → ℤ := fun i => ∑ x : Equiv.Perm (Finset.Icc 1 m), ((x i : ℤ)) with hC
      set T : ℤ := ∑ i : Finset.Icc 1 m, ((i : ℤ)) with hT
      have hCconst : ∀ i j : Finset.Icc 1 m, C i = C j := by
        intro i j
        simp only [hC]
        apply Fintype.sum_bijective (fun x => x * Equiv.swap i j)
        · exact (Equiv.mulRight (Equiv.swap i j)).bijective
        · intro x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hne : (Finset.Icc 1 m).Nonempty := by rw [Finset.nonempty_Icc]; omega
      obtain ⟨i0, hi0⟩ := hne
      have hexpand : (∑ x : Equiv.Perm (Finset.Icc 1 m), f n x) = ∑ i, C i * n i := by
        simp only [f, hC]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul]
      have hexpand2 : (∑ i, C i * n i) = C ⟨i0, hi0⟩ * ∑ i, n i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hCconst i ⟨i0, hi0⟩]
      have hsumC : (∑ i, C i) = (m ! : ℤ) * T := by
        simp only [hC, hT]
        rw [Finset.sum_comm]
        have hswap : (∑ x : Equiv.Perm (Finset.Icc 1 m), ∑ i : Finset.Icc 1 m, ((x i : ℤ)))
             = ∑ x : Equiv.Perm (Finset.Icc 1 m), ∑ i : Finset.Icc 1 m, ((i : ℤ)) := by
          apply Finset.sum_congr rfl
          intro x _
          exact Equiv.sum_comp x (fun i => ((i : ℤ)))
        rw [hswap, Finset.sum_const]
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe, Nat.card_Icc]
        simp only [nsmul_eq_mul]
        norm_num
      have hsumC2 : (∑ i, C i) = (m : ℤ) * C ⟨i0, hi0⟩ := by
        have hconst2 : (∑ i, C i) = ∑ i : Finset.Icc 1 m, C ⟨i0, hi0⟩ := by
          apply Finset.sum_congr rfl
          intro i _
          exact hCconst i ⟨i0, hi0⟩
        rw [hconst2, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc]
        simp only [nsmul_eq_mul]
        norm_num
      have hkey : (m : ℤ) * C ⟨i0, hi0⟩ = (m ! : ℤ) * T := by rw [← hsumC2, hsumC]
      have hmT : m ∣ (∑ k ∈ Finset.Icc 1 m, k) := by
        have h : Finset.range (m+1) = insert 0 (Finset.Icc 1 m) := by
          ext x; simp [Finset.mem_range, Finset.mem_Icc, Finset.mem_insert]; omega
        have h2 : (∑ k ∈ Finset.Icc 1 m, k) = ∑ k ∈ Finset.range (m+1), k := by
          rw [h, Finset.sum_insert (by simp), Nat.zero_add]
        have h3 : (∑ k ∈ Finset.Icc 1 m, k) * 2 = (m+1) * m := by
          rw [h2, Finset.sum_range_id_mul_two (m+1)]; simp
        have hd2 : m ∣ (∑ k ∈ Finset.Icc 1 m, k) * 2 := by rw [h3]; exact Dvd.intro_left _ rfl
        have hcop : Nat.Coprime m 2 := by rw [Nat.coprime_two_right]; exact h_m_odd
        exact Nat.Coprime.dvd_of_dvd_mul_right hcop hd2
      have hTval : T = ((∑ k ∈ Finset.Icc 1 m, k : ℕ) : ℤ) := by
        rw [hT]
        rw [← Finset.sum_attach (Finset.Icc 1 m) (fun k => k)]
        push_cast
        rfl
      have hmTz : (m : ℤ) ∣ T := by rw [hTval]; exact_mod_cast hmT
      obtain ⟨s, hs⟩ := hmTz
      have hCval : C ⟨i0, hi0⟩ = (m ! : ℤ) * s := by
        have hcancel : (m : ℤ) * C ⟨i0, hi0⟩ = (m : ℤ) * ((m ! : ℤ) * s) := by rw [hkey, hs]; ring
        have hm0 : (m : ℤ) ≠ 0 := by positivity
        exact mul_left_cancel₀ hm0 hcancel
      rw [hexpand, hexpand2, hCval]
      exact ⟨s * ∑ i, n i, by ring⟩
    -- ===== Main pigeonhole argument =====
    haveI hNZ : NeZero (m !) := ⟨Nat.factorial_ne_zero m⟩
    have hfac_ge : 2 ≤ m ! := by
      calc 2 = 2 ! := rfl
      _ ≤ m ! := Nat.factorial_le (by omega)
    have hfac_even : Even (m !) := by
      rcases Nat.even_or_odd (m !) with he | ho
      · exact he
      · exfalso
        have hdvd2 : 2 ∣ m ! := Nat.dvd_factorial (by norm_num) (by omega)
        rw [Nat.odd_iff] at ho
        omega
    set g : Equiv.Perm (Finset.Icc 1 m) → ZMod (m !) := fun x => ((f n x : ℤ) : ZMod (m !)) with hg
    by_contra hcon
    push_neg at hcon
    have hginj : Function.Injective g := by
      intro a b hab
      by_contra hne
      have hdvd : ((m ! : ℤ)) ∣ (f n a - f n b) := by
        have hab' : ((f n a : ZMod (m !))) = ((f n b : ZMod (m !))) := hab
        have hz : ((f n a : ZMod (m !)) - (f n b : ZMod (m !))) = 0 := by rw [hab']; ring
        rw [← Int.cast_sub] at hz
        rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      exact (hcon a b hne) hdvd
    have hcard : Fintype.card (Equiv.Perm (Finset.Icc 1 m)) = Fintype.card (ZMod (m !)) := by
      rw [Fintype.card_perm, Fintype.card_coe, Nat.card_Icc, ZMod.card]
      norm_num
    have hgbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard⟩
    have hsumeq : (∑ x, g x) = ∑ z : ZMod (m !), z := by
      apply Fintype.sum_bijective g hgbij (fun x => g x) (fun z => z)
      intro x; rfl
    have hsum0 : (∑ x, g x) = 0 := by
      have hcast : (∑ x, g x) = (((∑ x : Equiv.Perm (Finset.Icc 1 m), f n x : ℤ)) : ZMod (m !)) := by
        rw [hg]
        rw [Int.cast_sum]
      rw [hcast]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact factA
    rw [hsumeq] at hsum0
    exact sum_zmod_ne_zero (m !) hfac_even hfac_ge hsum0
