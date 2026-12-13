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
For a real number $r$, let $A(r)$ denote the fractional part of $2r$ in its decimal representation. For a real number $r$ and a positive integer $n$, define $B(n,r)$ as
$$
B(n,r)=\sum_{k=1}^n A(kr).
$$
Find all positive real numbers $r$ such that $n(n+1)r - B(n,r)$ is a multiple of $n$ for all positive integers $n$.

Solution: $r$ is a positive integer.
-/
theorem PBAdvanced019
    (A : ℝ → ℝ) (hA : ∀ r, A r = Int.fract (2 * r))
    (B : ℕ → ℝ → ℝ) (hB : ∀ n r, B n r = ∑ k ∈ Finset.Icc 1 n, A (k * r)) :
    {r : ℝ | 0 < r ∧ ∀ n > 0, ∃ (m : ℤ), n * (n + 1) * r - B n r = n * m}
      = {(n : ℝ) | (n : ℕ) (_ : 0 < n)} := by
  -- rewrite B n r as sum of fract(2 k r)
  have hBr : ∀ n r, B n r = ∑ k ∈ Finset.Icc 1 n, Int.fract (2 * (k:ℝ) * r) := by
    intro n r
    rw [hB n r]
    apply Finset.sum_congr rfl
    intro k _
    rw [hA]; ring_nf
  apply Set.ext
  intro r
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq]
  constructor
  · -- HARD direction
    rintro ⟨hr_pos, hcond⟩
    -- reduction lemma
    have hgauss : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (k:ℝ) = (N:ℝ) * (N+1) / 2 := by
      intro N
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
    have hred : ∀ n : ℕ, (n : ℝ) * (n + 1) * r - (∑ k ∈ Finset.Icc 1 n, Int.fract (2 * (k : ℝ) * r))
        = ((∑ k ∈ Finset.Icc 1 n, ⌊2 * (k : ℝ) * r⌋ : ℤ) : ℝ) := by
      intro n
      have h1 : ∀ k : ℕ, Int.fract (2 * (k : ℝ) * r) = 2 * (k:ℝ) * r - (⌊2 * (k : ℝ) * r⌋ : ℝ) := by
        intro k; rw [Int.fract]
      rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib]
      push_cast
      have hsum : ∑ k ∈ Finset.Icc 1 n, 2 * (k:ℝ) * r = 2 * r * (∑ k ∈ Finset.Icc 1 n, (k:ℝ)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hsum, hgauss n]; ring
    -- F1: from divisibility, β_n = n * fract((n+1)r)
    have hF1 : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n, Int.fract (2 * (k : ℝ) * r)) = (n:ℝ) * Int.fract ((n+1) * r) := by
      intro n hn
      have hcn := hcond n (by omega)
      obtain ⟨m, hm⟩ := hcn
      rw [hBr n r] at hm
      set β := ∑ k ∈ Finset.Icc 1 n, Int.fract (2 * (k : ℝ) * r) with hβ
      have hβeq : β = (n:ℝ) * ((n+1)*r - m) := by
        have : (n : ℝ) * (n + 1) * r - β = n * m := by exact_mod_cast hm
        rw [mul_sub]; linarith [this]
      have hlo : 0 ≤ β := by apply Finset.sum_nonneg; intro k _; exact Int.fract_nonneg _
      have hhi : β < n := by
        calc β < ∑ k ∈ Finset.Icc 1 n, (1:ℝ) := by
                apply Finset.sum_lt_sum_of_nonempty
                · rw [Finset.nonempty_Icc]; omega
                · intro k _; exact Int.fract_lt_one _
          _ = n := by simp [Nat.card_Icc]
      have hnpos : (0:ℝ) < n := by exact_mod_cast hn
      have hh1 : 0 ≤ (n+1)*r - m := by nlinarith [hβeq, hlo, hnpos]
      have hh2 : (n+1)*r - m < 1 := by nlinarith [hβeq, hhi, hnpos]
      have hfloor : ⌊((n:ℝ)+1)*r⌋ = m := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hfract : Int.fract (((n:ℝ)+1)*r) = ((n:ℝ)+1)*r - m := by rw [Int.fract, hfloor]
      rw [hβeq, hfract]
    -- MONO: j*fract((j+1)r) ≤ (j+1)*fract(jr)
    have hMONO : ∀ j : ℕ, 1 ≤ j → (j:ℝ) * Int.fract (((j:ℝ)+1) * r) ≤ ((j:ℝ)+1) * Int.fract ((j:ℝ) * r) := by
      intro j hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      clear hj
      have hF3 : Int.fract (2 * (((i:ℝ)+1) * r)) ≤ 2 * Int.fract (((i:ℝ)+1) * r) := by
        have := Int.fract_add_le (((i:ℝ)+1)*r) (((i:ℝ)+1)*r)
        rw [show ((i:ℝ)+1)*r + ((i:ℝ)+1)*r = 2 * (((i:ℝ)+1)*r) by ring] at this
        linarith
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0
        simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul] at hF3 ⊢
        have hg : ((1:ℝ)+1) = 2 := by norm_num
        rw [hg]; linarith [hF3]
      · have hFj := hF1 (i+1) (by omega)
        have hFi := hF1 i hipos
        have hrec : (∑ k ∈ Finset.Icc 1 (i+1), Int.fract (2 * (k : ℝ) * r))
            = (∑ k ∈ Finset.Icc 1 i, Int.fract (2 * (k : ℝ) * r)) + Int.fract (2 * ((i:ℝ)+1) * r) := by
          rw [Finset.sum_Icc_succ_top (by omega)]; congr 2; push_cast; ring
        rw [hFj, hFi] at hrec
        push_cast at hFj hFi hrec ⊢
        rw [show (2 * ((i:ℝ)+1) * r) = 2 * (((i:ℝ)+1)*r) by ring] at hrec
        nlinarith [hrec, hF3]
    -- SmallFract: ∃ q≥1, fract(qr) < η  (Dirichlet + sweep to near-0)
    have hSmall : ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∃ q : ℕ, 1 ≤ q ∧ Int.fract ((q:ℝ) * r) < η := by
      intro η hη hηle
      obtain ⟨d, hd, hv⟩ : ∃ d : ℕ, 1 ≤ d ∧ |(d:ℝ) * r - round ((d:ℝ)*r)| ≤ η/2 := by
        obtain ⟨n, hn⟩ := exists_nat_gt (2/η)
        have h2η : (0:ℝ) < 2/η := by positivity
        have hnpos : 0 < n := by
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h; simp at hn; linarith
          · exact h
        obtain ⟨k, hk0, hkn, hbound⟩ := Real.exists_nat_abs_mul_sub_round_le r hnpos
        refine ⟨k, hk0, ?_⟩
        have hnR : (0:ℝ) < (n:ℝ) + 1 := by positivity
        have hle : (1:ℝ)/(n+1) ≤ η/2 := by
          rw [div_le_iff₀ hnR]
          have hlt : (2:ℝ)/η < n := hn
          rw [div_lt_iff₀ hη] at hlt
          nlinarith [hlt]
        linarith [hbound]
      set J : ℤ := round ((d:ℝ)*r) with hJ
      set v : ℝ := (d:ℝ)*r - J with hvdef
      have hvabs : |v| ≤ η/2 := hv
      have hfract_eq : ∀ m : ℕ, Int.fract ((m:ℝ) * ((d:ℝ) * r)) = Int.fract ((m:ℝ) * v) := by
        intro m
        have : (m:ℝ) * ((d:ℝ)*r) = (m:ℝ) * v + ((m * J : ℤ) : ℝ) := by rw [hvdef]; push_cast; ring
        rw [this, Int.fract_add_intCast]
      rcases le_or_gt 0 v with hvpos | hvneg
      · rcases eq_or_lt_of_le hvpos with hv0 | hvpos'
        · refine ⟨d, hd, ?_⟩
          have h1 := hfract_eq 1
          simp only [Nat.cast_one, one_mul] at h1
          rw [h1, ← hv0]; simpa using hη
        · refine ⟨d, hd, ?_⟩
          have h1 := hfract_eq 1
          simp only [Nat.cast_one, one_mul] at h1
          rw [h1]
          have hvlt1 : v < 1 := by
            have : η/2 < 1 := by linarith
            calc v ≤ η/2 := by rw [abs_of_pos hvpos'] at hvabs; exact hvabs
              _ < 1 := this
          rw [Int.fract_eq_self.mpr ⟨hvpos, hvlt1⟩]
          rw [abs_of_pos hvpos'] at hvabs; linarith
      · have hvpos2 : 0 < -v := by linarith
        have hnvle : -v ≤ η/2 := by rw [abs_of_neg hvneg] at hvabs; exact hvabs
        set kZ : ℤ := ⌊1/(-v)⌋ with hkZ
        have hinv_ge : (1:ℝ)/(-v) ≥ 2 := by rw [ge_iff_le, le_div_iff₀ hvpos2]; linarith [hnvle]
        have hkZpos : 1 ≤ kZ := by
          rw [hkZ]
          have h1 : (1:ℝ) ≤ 1/(-v) := by linarith [hinv_ge]
          exact Int.le_floor.mpr (show ((1:ℤ):ℝ) ≤ 1/(-v) by exact_mod_cast h1)
        set kk : ℕ := kZ.toNat with hknat
        have hkZeq : (kZ : ℝ) = (kk : ℝ) := by
          rw [hknat]; have := Int.toNat_of_nonneg (show (0:ℤ) ≤ kZ by omega); exact_mod_cast this.symm
        have hk1 : 1 ≤ kk := by omega
        have hkle : (kk:ℝ) ≤ 1/(-v) := by rw [← hkZeq, hkZ]; exact Int.floor_le _
        have hkgt : (1:ℝ)/(-v) < (kk:ℝ)+1 := by rw [← hkZeq, hkZ]; exact Int.lt_floor_add_one _
        have hkv_ge : -1 ≤ (kk:ℝ) * v := by
          have h : (kk:ℝ) * (-v) ≤ 1 := by rw [le_div_iff₀ hvpos2] at hkle; linarith [hkle]
          nlinarith [h]
        have hkv_lt : (kk:ℝ) * v < 0 := by
          have hkp : (0:ℝ) < (kk:ℝ) := by exact_mod_cast hk1
          nlinarith [hkp, hvneg]
        have hfrac : Int.fract ((kk:ℝ)*v) = (kk:ℝ)*v + 1 := by
          rw [Int.fract]
          have hfloor : ⌊(kk:ℝ)*v⌋ = -1 := by
            rw [Int.floor_eq_iff]
            exact ⟨by push_cast; linarith [hkv_ge], by push_cast; linarith [hkv_lt]⟩
          rw [hfloor]; push_cast; ring
        have hbound : (kk:ℝ)*v + 1 < η := by
          have h1 : (kk:ℝ)*(-v) > 1 - (-v) := by rw [div_lt_iff₀ hvpos2] at hkgt; nlinarith [hkgt]
          have h2 : (kk:ℝ)*v < -1 + (-v) := by nlinarith [h1]
          linarith [hnvle, h2]
        refine ⟨kk * d, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
        have hcast : ((kk*d : ℕ):ℝ) * r = (kk:ℝ) * ((d:ℝ)*r) := by push_cast; ring
        rw [hcast, hfract_eq kk, hfrac]
        exact hbound
    -- Conclude r is a positive integer via contradiction
    by_contra hcon
    push_neg at hcon
    have hαpos : 0 < Int.fract r := by
      rcases eq_or_lt_of_le (Int.fract_nonneg r) with h | h
      · exfalso
        have hrint : r = (⌊r⌋ : ℝ) := by
          have := Int.fract_add_floor r
          rw [← h] at this; simpa using this.symm
        have hrpos : 0 < ⌊r⌋ := by
          rw [hrint] at hr_pos; exact_mod_cast hr_pos
        have h2 : ((⌊r⌋.toNat : ℤ) : ℝ) = (⌊r⌋ : ℝ) := by
          rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ ⌊r⌋)]
        have hcast : ((⌊r⌋.toNat : ℕ) : ℝ) = r := by
          push_cast at h2; rw [h2]; exact hrint.symm
        exact hcon ⌊r⌋.toNat (by omega) hcast
      · exact h
    set α := Int.fract r with hαdef
    have hαlt : α < 1 := Int.fract_lt_one r
    set η := min α (1 - α) with hηdef
    have hηpos : 0 < η := by rw [hηdef]; exact lt_min hαpos (by linarith)
    have hηle : η ≤ 1/2 := by
      rw [hηdef]
      rcases le_or_gt α (1/2) with h | h
      · exact le_trans (min_le_left _ _) h
      · exact le_trans (min_le_right _ _) (by linarith)
    obtain ⟨q, hq1, hqfract⟩ := hSmall η hηpos hηle
    have hqα : Int.fract ((q:ℝ)*r) < α := lt_of_lt_of_le hqfract (min_le_left _ _)
    have hq1α : Int.fract ((q:ℝ)*r) < 1 - α := lt_of_lt_of_le hqfract (min_le_right _ _)
    have hnowrap : Int.fract (((q:ℝ)+1) * r) = Int.fract ((q:ℝ)*r) + α := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [Int.fract_nonneg ((q:ℝ)*r), le_of_lt hαpos], by linarith [hq1α, Int.fract_nonneg ((q:ℝ)*r)], ?_⟩
      refine ⟨⌊(q:ℝ)*r⌋ + ⌊r⌋, ?_⟩
      have e1 : (q:ℝ)*r - Int.fract ((q:ℝ)*r) = (⌊(q:ℝ)*r⌋ : ℝ) := by rw [Int.fract]; ring
      have e2 : r - α = (⌊r⌋ : ℝ) := by rw [hαdef, Int.fract]; ring
      push_cast
      linarith [e1, e2]
    have hM := hMONO q hq1
    rw [hnowrap] at hM
    have hqR : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq1
    nlinarith [hM, hqα, hαpos, hqR]
  · -- EASY direction
    rintro ⟨n, hn, rfl⟩
    refine ⟨by exact_mod_cast hn, ?_⟩
    intro n1 hn1
    refine ⟨(n1 + 1) * n, ?_⟩
    have hB0 : B n1 (n : ℝ) = 0 := by
      rw [hB]
      apply Finset.sum_eq_zero
      intro k hk
      rw [hA]
      have : (2 : ℝ) * ((k : ℝ) * (n : ℝ)) = ((2 * k * n : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.fract_intCast]
    rw [hB0]
    push_cast
    ring
