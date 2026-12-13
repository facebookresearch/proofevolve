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

/-- A non-empty finset of cupcakes is consecutive if it consists of indices `start, start+1, ..., start+len-1`
in the cyclic group structure of `Fin m`. -/
def IsConsecutive {m : ℕ} (A : Finset (Fin m)) : Prop :=
  A.Nonempty ∧ ∃ (start : Fin m) (len : ℕ),
    A.card = len ∧ len > 0 ∧
    -- k = start + i (mod m). Fin m addition is cyclic.
    ∀ k : Fin m, k ∈ A ↔ ∃ i < len, k = start + i

/-- The partitioning hypothesis: For each person `p`, the circle can be partitioned into `n`
consecutive groups, each giving `p` a total score of at least 1. -/
def satisfies_partition_condition {m n : ℕ} (scores : Fin n → Fin m → ℝ) : Prop :=
  ∀ (p : Fin n),
    ∃ (groups : Fin n → Finset (Fin m)),
      -- 1. Groups are consecutive
      (∀ i : Fin n, IsConsecutive (groups i)) ∧
      -- 2. Groups form a partition (unique containment)
      (∀ c : Fin m, ∃! i : Fin n, c ∈ groups i) ∧
      -- 3. Score condition
      (∀ i : Fin n, Finset.sum (groups i) (fun c => scores p c) ≥ 1)

/-- The conclusion: It is possible to distribute the cupcakes such that each person `p` receives a total score of at least 1. -/
def exists_good_distribution {m n : ℕ} (scores : Fin n → Fin m → ℝ) : Prop :=
  ∃ (D : Fin m → Fin n),
    ∀ (p : Fin n),
      let received_cupcakes : Finset (Fin m) := Finset.univ.filter (fun c => D c = p)
      Finset.sum received_cupcakes (fun c => scores p c) ≥ 1

/-- The main theorem, stating that the existence of a good score-partition for every person
implies the existence of a distribution of total score >= 1 for every person. -/
theorem PBAdvanced030 {m n : ℕ} (scores : Fin n → Fin m → ℝ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : n ≤ m) (h_nonneg : ∀ (p : Fin n) (c : Fin m), 0 ≤ scores p c) :
  satisfies_partition_condition scores →
  exists_good_distribution scores := by
  classical
  -- ===== helper 1: consec_interval =====
  have consec_interval : ∀ (A : Finset (Fin m)), IsConsecutive A →
      ∃ (s len : ℕ), 1 ≤ len ∧ s + len ≤ m ∧
        (∀ k : Fin m, k ∈ A ↔ (s ≤ k.val ∧ k.val < s + len)) := by
    intro A h
    obtain ⟨hne, start, len, hcard, hlen, hmem⟩ := h
    have hiff : ∀ k : Fin m, k ∈ A ↔ (start.val ≤ k.val ∧ k.val < start.val + len) := by
      intro k; rw [hmem k]
      constructor
      · rintro ⟨i, hi, hki⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨k.val - start.val, by omega, by omega⟩
    have hbound : start.val + len ≤ m := by
      have hstartm : start.val < m := start.isLt
      have himg : A.image Fin.val ⊆ Finset.Ico start.val m := by
        intro j hj; rw [Finset.mem_image] at hj
        obtain ⟨k, hk, hkj⟩ := hj; rw [Finset.mem_Ico]; subst hkj
        exact ⟨((hiff k).mp hk).1, k.isLt⟩
      have hcardimg : (A.image Fin.val).card = len := by
        rw [Finset.card_image_of_injective _ Fin.val_injective, hcard]
      have := Finset.card_le_card himg
      rw [hcardimg, Nat.card_Ico] at this; omega
    exact ⟨start.val, len, hlen, hbound, hiff⟩
  -- ===== helper 2: KEY =====
  have KEY : ∀ (M : ℕ) (Wt : (Fin n) → ℕ → ℝ), (∀ q j, 0 ≤ Wt q j) →
      ∀ (k : ℕ) (act : Finset (Fin n)) (ℓ : ℕ),
        act.card = k → 1 ≤ k →
        (∀ q ∈ act, ∃ c : ℕ → ℕ, c 0 = ℓ ∧ c k = M ∧ (∀ i, i < k → c i < c (i+1)) ∧
           (∀ i, i < k → (1:ℝ) ≤ ∑ j ∈ Finset.Ico (c i) (c (i+1)), Wt q j)) →
        ∃ D : ℕ → (Fin n), ∀ q ∈ act, (1:ℝ) ≤ ∑ j ∈ (Finset.Ico ℓ M).filter (fun j => D j = q), Wt q j := by
    intro M Wt nn
    intro k
    induction k with
    | zero => intro act ℓ hcard hk; omega
    | succ k ih =>
      intro act ℓ hcard _ H
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by simpa using hcard)
        refine ⟨fun _ => p, ?_⟩
        intro q hq
        rw [hp] at hq; simp only [Finset.mem_singleton] at hq; subst hq
        have hfilter : ((Finset.Ico ℓ M).filter (fun j => (fun _ => q) j = q)) = Finset.Ico ℓ M := by
          apply Finset.filter_true_of_mem; intro x _; rfl
        rw [hfilter]
        obtain ⟨c, hc0, hc1, _, hval⟩ := H q (by rw [hp]; exact Finset.mem_singleton_self q)
        have := hval 0 (by norm_num)
        rw [hc0, hc1] at this; exact this
      · have hk1 : 1 ≤ k := hkpos
        have hne : act.Nonempty := by rw [← Finset.card_pos, hcard]; omega
        choose! C hC0 hCk hCmono hCval using H
        have hCmono_le : ∀ q ∈ act, ∀ a b, a ≤ b → b ≤ k+1 → C q a ≤ C q b := by
          intro q hq a b hab hb
          induction b, hab using Nat.le_induction with
          | base => exact le_refl _
          | succ b hb2 ihb =>
            have hstep := hCmono q hq b (by omega)
            have := ihb (by omega); omega
        obtain ⟨ps, hps_mem, hps_min⟩ := Finset.exists_min_image act (fun q => C q 1) hne
        set L := C ps 1 with hL
        have hℓL : ℓ < L := by
          have := hCmono ps hps_mem 0 (by omega)
          rw [hC0 ps hps_mem] at this; simpa [hL] using this
        have hLM : L ≤ M := by
          have := hCmono_le ps hps_mem 1 (k+1) (by omega) (le_refl _)
          rw [hCk ps hps_mem] at this; simpa [hL] using this
        set P' := act.erase ps with hP'
        have hP'card : P'.card = k := by rw [hP', Finset.card_erase_of_mem hps_mem, hcard]; omega
        have Hnew : ∀ q ∈ P', ∃ c : ℕ → ℕ, c 0 = L ∧ c k = M ∧ (∀ i, i < k → c i < c (i+1)) ∧
             (∀ i, i < k → (1:ℝ) ≤ ∑ j ∈ Finset.Ico (c i) (c (i+1)), Wt q j) := by
          intro q hqP'
          have hq : q ∈ act := (Finset.mem_erase.mp hqP').2
          refine ⟨fun i => if i = 0 then L else C q (i+1), ?_, ?_, ?_, ?_⟩
          · simp
          · have hkne : k ≠ 0 := by omega
            show (if k = 0 then L else C q (k+1)) = M
            rw [if_neg hkne, hCk q hq]
          · intro i hi
            rcases Nat.eq_zero_or_pos i with hi0 | hipos
            · subst hi0
              show (if (0:ℕ) = 0 then L else C q (0+1)) < (if (0:ℕ)+1 = 0 then L else C q ((0+1)+1))
              rw [if_pos rfl, if_neg (by omega : (0:ℕ)+1 ≠ 0)]
              have h1 : L ≤ C q 1 := hps_min q hq
              have h2 : C q 1 < C q 2 := hCmono q hq 1 (by omega)
              show L < C q 2; omega
            · show (if i = 0 then L else C q (i+1)) < (if i+1 = 0 then L else C q ((i+1)+1))
              rw [if_neg (by omega : i ≠ 0), if_neg (by omega : i+1 ≠ 0)]
              exact hCmono q hq (i+1) (by omega)
          · intro i hi
            rcases Nat.eq_zero_or_pos i with hi0 | hipos
            · subst hi0
              show (1:ℝ) ≤ ∑ j ∈ Finset.Ico (if (0:ℕ) = 0 then L else C q (0+1)) (if (0:ℕ)+1 = 0 then L else C q ((0+1)+1)), Wt q j
              rw [if_pos rfl, if_neg (by omega : (0:ℕ)+1 ≠ 0)]
              show (1:ℝ) ≤ ∑ j ∈ Finset.Ico L (C q 2), Wt q j
              have hval := hCval q hq 1 (by omega)
              have hsub : Finset.Ico (C q 1) (C q 2) ⊆ Finset.Ico L (C q 2) :=
                Finset.Ico_subset_Ico (hps_min q hq) (le_refl _)
              calc (1:ℝ) ≤ ∑ j ∈ Finset.Ico (C q 1) (C q 2), Wt q j := hval
                _ ≤ ∑ j ∈ Finset.Ico L (C q 2), Wt q j := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg hsub; intro j _ _; exact nn q j
            · show (1:ℝ) ≤ ∑ j ∈ Finset.Ico (if i = 0 then L else C q (i+1)) (if i+1 = 0 then L else C q ((i+1)+1)), Wt q j
              rw [if_neg (by omega : i ≠ 0), if_neg (by omega : i+1 ≠ 0)]
              exact hCval q hq (i+1) (by omega)
        obtain ⟨D', hD'⟩ := ih P' L hP'card hk1 Hnew
        refine ⟨fun j => if j < L then ps else D' j, ?_⟩
        intro q hq
        by_cases hqps : q = ps
        · subst hqps
          have hsub : Finset.Ico ℓ L ⊆ (Finset.Ico ℓ M).filter (fun j => (if j < L then q else D' j) = q) := by
            intro x hx
            rw [Finset.mem_Ico] at hx
            rw [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨hx.1, by omega⟩, by rw [if_pos hx.2]⟩
          have hval : (1:ℝ) ≤ ∑ j ∈ Finset.Ico ℓ L, Wt q j := by
            have := hCval q hps_mem 0 (by omega)
            rw [hC0 q hps_mem] at this; simpa [hL] using this
          calc (1:ℝ) ≤ ∑ j ∈ Finset.Ico ℓ L, Wt q j := hval
            _ ≤ ∑ j ∈ (Finset.Ico ℓ M).filter (fun j => (if j < L then q else D' j) = q), Wt q j := by
                apply Finset.sum_le_sum_of_subset_of_nonneg hsub; intro j _ _; exact nn q j
        · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqps, hq⟩
          have hset : (Finset.Ico ℓ M).filter (fun j => (if j < L then ps else D' j) = q)
                    = (Finset.Ico L M).filter (fun j => D' j = q) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_Ico]
            constructor
            · rintro ⟨⟨hx1, hx2⟩, hx3⟩
              by_cases hxL : x < L
              · rw [if_pos hxL] at hx3; exact absurd hx3.symm hqps
              · rw [if_neg hxL] at hx3; exact ⟨⟨by omega, hx2⟩, hx3⟩
            · rintro ⟨⟨hx1, hx2⟩, hx3⟩
              exact ⟨⟨by omega, hx2⟩, by rw [if_neg (by omega)]; exact hx3⟩
          rw [hset]; exact hD' q hqP'
  -- ===== helper 3: extract_cuts =====
  have extract_cuts : ∀ (groups : Fin n → Finset (Fin m)),
      (∀ i, IsConsecutive (groups i)) →
      (∀ c : Fin m, ∃! i : Fin n, c ∈ groups i) →
      ∀ (f : Fin m → ℝ), (∀ i, (1:ℝ) ≤ ∑ c ∈ groups i, f c) →
      ∃ c : ℕ → ℕ, c 0 = 0 ∧ c n = m ∧ (∀ i, i < n → c i < c (i+1)) ∧
        (∀ i, i < n → (1:ℝ) ≤ ∑ j ∈ Finset.Ico (c i) (c (i+1)),
          (if h : j < m then f ⟨j, h⟩ else 0)) := by
    intro groups hcons hpart f hval
    classical
    choose s len hlen hbnd hiff using fun i => consec_interval (groups i) (hcons i)
    have hsm : ∀ i, s i < m := fun i => by have := hlen i; have := hbnd i; omega
    have hsinj : Function.Injective s := by
      intro i j hij
      have hki : (⟨s i, hsm i⟩ : Fin m) ∈ groups i := by
        rw [hiff i]; refine ⟨le_refl _, ?_⟩; simp only []; have := hlen i; omega
      have hkj : (⟨s i, hsm i⟩ : Fin m) ∈ groups j := by
        rw [hiff j, ← hij]; refine ⟨le_refl _, ?_⟩; simp only []; have := hlen j; omega
      exact (hpart ⟨s i, hsm i⟩).unique hki hkj
    set S := (Finset.univ : Finset (Fin n)).image s with hS
    have hScard : S.card = n := by
      rw [hS, Finset.card_image_of_injective _ hsinj, Finset.card_univ, Fintype.card_fin]
    set e := S.orderEmbOfFin hScard with he
    have hemem : ∀ t : Fin n, e t ∈ S := fun t => S.orderEmbOfFin_mem hScard t
    choose idx hidx0 hidx using fun t : Fin n => (by
      have := hemem t; rw [hS, Finset.mem_image] at this
      obtain ⟨i, _, hi⟩ := this; exact ⟨i, trivial, hi⟩ : ∃ i, True ∧ s i = e t)
    have hidxinj : Function.Injective idx := by
      intro a b hab
      have : s (idx a) = s (idx b) := by rw [hab]
      rw [hidx a, hidx b] at this
      exact e.injective (by exact_mod_cast this)
    have hidxbij : Function.Bijective idx := ⟨hidxinj, Finite.surjective_of_injective hidxinj⟩
    have hposmem : ∀ (j : ℕ) (hj : j < m) (i : Fin n),
        (⟨j, hj⟩ : Fin m) ∈ groups i ↔ (s i ≤ j ∧ j < s i + len i) := by
      intro j hj i; rw [hiff i]
    have hemblk : ∀ (t : Fin n) (j : ℕ) (hj : j < m),
        (⟨j, hj⟩ : Fin m) ∈ groups (idx t) ↔ ((e t : ℕ) ≤ j ∧ j < (e t : ℕ) + len (idx t)) := by
      intro t j hj; rw [hposmem j hj (idx t), hidx t]
    set c : ℕ → ℕ := fun t => if h : t < n then e ⟨t, h⟩ else m with hc
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · have hn0 : (0:ℕ) < n := hn
      show (if h : (0:ℕ) < n then (e ⟨0, h⟩ : ℕ) else m) = 0
      rw [dif_pos hn0]
      obtain ⟨j, hj0, _⟩ := hpart ⟨0, by omega⟩
      have hstart0 : s j = 0 := by
        have := (hposmem 0 (by omega) j).mp hj0; omega
      have h0S : (0:ℕ) ∈ S := by
        rw [hS, Finset.mem_image]; exact ⟨j, Finset.mem_univ j, hstart0⟩
      have hmin : e ⟨0, hn0⟩ = S.min' ⟨0, h0S⟩ := by
        rw [he]; exact Finset.orderEmbOfFin_zero hScard hn0
      rw [hmin]
      have := S.min'_le 0 h0S; omega
    · simp only [hc, dif_neg (lt_irrefl n)]
    · intro i hi
      rcases Nat.lt_or_ge (i+1) n with hi1 | hi1
      · show (if h : i < n then (e ⟨i, h⟩ : ℕ) else m) < (if h : i+1 < n then (e ⟨i+1, h⟩ : ℕ) else m)
        rw [dif_pos (by omega), dif_pos hi1]
        have : (⟨i, by omega⟩ : Fin n) < ⟨i+1, hi1⟩ := by simp [Fin.lt_def]
        exact_mod_cast e.strictMono this
      · have hi1n : i+1 = n := by omega
        show (if h : i < n then (e ⟨i, h⟩ : ℕ) else m) < (if h : i+1 < n then (e ⟨i+1, h⟩ : ℕ) else m)
        rw [dif_pos hi, dif_neg (by omega)]
        have : (e ⟨i, hi⟩ : ℕ) = s (idx ⟨i, hi⟩) := (hidx ⟨i, hi⟩).symm
        rw [this]; have := hsm (idx ⟨i, hi⟩); omega
    · have hcval : ∀ t : Fin n, (c t.val : ℕ) = s (idx t) := by
        intro t
        show (if h : t.val < n then (e ⟨t.val, h⟩ : ℕ) else m) = s (idx t)
        rw [dif_pos t.isLt]
        have : (⟨t.val, t.isLt⟩ : Fin n) = t := by ext; rfl
        rw [this, ← hidx t]
      have hgap_ge : ∀ t : Fin n, (c t.val : ℕ) + len (idx t) ≤ c (t.val + 1) := by
        intro t
        rw [hcval t]
        rcases Nat.lt_or_ge (t.val + 1) n with ht1 | ht1
        · show s (idx t) + len (idx t) ≤ (if h : t.val+1 < n then (e ⟨t.val+1, h⟩ : ℕ) else m)
          rw [dif_pos ht1]
          set u : Fin n := ⟨t.val+1, ht1⟩ with hu
          have heu : (e u : ℕ) = s (idx u) := (hidx u).symm
          rw [heu]
          by_contra hcon
          push_neg at hcon
          have hsult : s (idx u) < m := hsm (idx u)
          have hmemt : (⟨s (idx u), hsult⟩ : Fin m) ∈ groups (idx t) := by
            rw [hposmem _ hsult (idx t)]
            have hmono : s (idx t) < s (idx u) := by
              have : (t : Fin n) < u := by simp [hu, Fin.lt_def]
              have hlt := e.strictMono this
              rw [← hidx t, ← hidx u] at hlt; exact hlt
            exact ⟨le_of_lt hmono, hcon⟩
          have hmemu : (⟨s (idx u), hsult⟩ : Fin m) ∈ groups (idx u) := by
            rw [hposmem _ hsult (idx u)]; refine ⟨le_refl _, ?_⟩; have := hlen (idx u); omega
          have : idx t = idx u := (hpart ⟨s (idx u), hsult⟩).unique hmemt hmemu
          have : t = u := hidxinj this
          rw [hu] at this; have := congrArg Fin.val this; simp at this
        · show s (idx t) + len (idx t) ≤ (if h : t.val+1 < n then (e ⟨t.val+1, h⟩ : ℕ) else m)
          rw [dif_neg (by omega)]
          exact hbnd (idx t)
      have hstep : ∀ t, t < n → c t < c (t+1) := by
        intro t ht
        rcases Nat.lt_or_ge (t+1) n with ht1 | ht1
        · show (if h : t < n then (e ⟨t, h⟩ : ℕ) else m) < (if h : t+1 < n then (e ⟨t+1, h⟩ : ℕ) else m)
          rw [dif_pos ht, dif_pos ht1]
          have : (⟨t, ht⟩ : Fin n) < ⟨t+1, ht1⟩ := by simp [Fin.lt_def]
          exact_mod_cast e.strictMono this
        · show (if h : t < n then (e ⟨t, h⟩ : ℕ) else m) < (if h : t+1 < n then (e ⟨t+1, h⟩ : ℕ) else m)
          rw [dif_pos ht, dif_neg (by omega)]
          have heq : (e ⟨t, ht⟩ : ℕ) = s (idx ⟨t, ht⟩) := (hidx ⟨t, ht⟩).symm
          rw [heq]; have := hsm (idx ⟨t, ht⟩); omega
      have hle : ∀ t, t < n → c t ≤ c (t+1) := fun t ht => le_of_lt (hstep t ht)
      have hc0 : c 0 = 0 := by
        show (if h : (0:ℕ) < n then (e ⟨0, h⟩ : ℕ) else m) = 0
        rw [dif_pos (show (0:ℕ) < n by omega)]
        obtain ⟨j, hj0, _⟩ := hpart ⟨0, by omega⟩
        have hstart0 : s j = 0 := by have := (hposmem 0 (by omega) j).mp hj0; omega
        have h0S : (0:ℕ) ∈ S := by rw [hS, Finset.mem_image]; exact ⟨j, Finset.mem_univ j, hstart0⟩
        have hmin : (e ⟨0, (show (0:ℕ) < n by omega)⟩ : ℕ) = S.min' ⟨0, h0S⟩ := by
          rw [he]; exact_mod_cast Finset.orderEmbOfFin_zero hScard (show (0:ℕ)<n by omega)
        rw [hmin]; have := S.min'_le 0 h0S; omega
      have hcn : c n = m := by simp only [hc, dif_neg (lt_irrefl n)]
      have hmono_le : ∀ a b, a ≤ b → b ≤ n → c a ≤ c b := by
        intro a b hab hb
        induction b, hab using Nat.le_induction with
        | base => exact le_refl _
        | succ b hb2 ihb => exact le_trans (ihb (by omega)) (hle b (by omega))
      have htel : ∀ N, N ≤ n → ∑ t ∈ Finset.range N, (c (t+1) - c t) = c N - c 0 := by
        intro N hN
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [Finset.sum_range_succ, ihN (by omega)]
          have h1 : c N ≤ c (N+1) := hle N (by omega)
          have h2 : c 0 ≤ c N := hmono_le 0 N (by omega) (by omega)
          omega
      have hsum_gap : ∑ t ∈ Finset.range n, (c (t+1) - c t) = m := by
        rw [htel n (le_refl _), hcn, hc0]; omega
      have hlen_total : ∑ i : Fin n, len i = m := by
        have hcard_eq : ∀ i, (groups i).card = len i := by
          intro i
          obtain ⟨_, _, _, hcard, _, _⟩ := hcons i
          have himg : (groups i).image Fin.val = Finset.Ico (s i) (s i + len i) := by
            ext x; simp only [Finset.mem_image, Finset.mem_Ico]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact (hiff i k).mp hk
            · intro hx; exact ⟨⟨x, by have := hbnd i; omega⟩, (hiff i ⟨x, by have := hbnd i; omega⟩).mpr hx, rfl⟩
          have : (groups i).card = (Finset.Ico (s i) (s i + len i)).card := by
            rw [← himg, Finset.card_image_of_injective _ Fin.val_injective]
          rw [this, Nat.card_Ico]; omega
        have hpartcard : ∑ i : Fin n, (groups i).card = m := by
          have key : ∀ c : Fin m, ∑ i : Fin n, (if c ∈ groups i then (1:ℕ) else 0) = 1 := by
            intro c
            obtain ⟨i, hi, huniq⟩ := hpart c
            rw [Finset.sum_eq_single i]
            · rw [if_pos hi]
            · intro j _ hj; rw [if_neg]; intro hcj; exact hj (huniq j hcj)
            · intro h; exact absurd (Finset.mem_univ i) h
          calc ∑ i : Fin n, (groups i).card
              = ∑ i : Fin n, ∑ c : Fin m, (if c ∈ groups i then (1:ℕ) else 0) := by
                apply Finset.sum_congr rfl; intro i _
                rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
            _ = ∑ c : Fin m, ∑ i : Fin n, (if c ∈ groups i then (1:ℕ) else 0) := Finset.sum_comm
            _ = ∑ _c : Fin m, 1 := by apply Finset.sum_congr rfl; intro c _; exact key c
            _ = m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        rw [← hpartcard]; exact (Finset.sum_congr rfl (fun i _ => (hcard_eq i).symm))
      have hlen_idx : ∑ t : Fin n, len (idx t) = m := by
        rw [← hlen_total]
        exact Fintype.sum_bijective idx hidxbij _ _ (fun t => rfl)
      have hgapge' : ∀ t : Fin n, len (idx t) ≤ c (t.val + 1) - c t.val := by
        intro t
        have := hgap_ge t
        have hle' : c t.val ≤ c (t.val + 1) := hle t.val t.isLt
        have hc_eq : c t.val = s (idx t) := by have := hcval t; simpa using this
        omega
      have hgapsum' : ∑ t : Fin n, (c (t.val + 1) - c t.val) = m := by
        rw [Fin.sum_univ_eq_sum_range (fun t => c (t+1) - c t) n]; exact hsum_gap
      have hb2b_eq : ∀ t : Fin n, len (idx t) = c (t.val + 1) - c t.val := by
        have hsumle : ∑ t : Fin n, len (idx t) ≤ ∑ t : Fin n, (c (t.val + 1) - c t.val) :=
          Finset.sum_le_sum (fun t _ => hgapge' t)
        have hsumeq : ∑ t : Fin n, len (idx t) = ∑ t : Fin n, (c (t.val + 1) - c t.val) := by
          rw [hlen_idx, hgapsum']
        intro t
        by_contra hne
        have hlt : len (idx t) < c (t.val+1) - c t.val := lt_of_le_of_ne (hgapge' t) hne
        have : ∑ t : Fin n, len (idx t) < ∑ t : Fin n, (c (t.val + 1) - c t.val) :=
          Finset.sum_lt_sum (fun t _ => hgapge' t) ⟨t, Finset.mem_univ t, hlt⟩
        omega
      have hb2b : ∀ t (ht : t < n), c (t+1) = c t + len (idx ⟨t, ht⟩) := by
        intro t ht
        have := hb2b_eq ⟨t, ht⟩
        have hle' : c t ≤ c (t+1) := hle t ht
        simp only [] at this
        omega
      intro i hi
      have hbb := hb2b i hi
      have hIco : Finset.Ico (c i) (c (i+1)) = Finset.Ico (s (idx ⟨i, hi⟩)) (s (idx ⟨i, hi⟩) + len (idx ⟨i, hi⟩)) := by
        have hci : c i = s (idx ⟨i, hi⟩) := by
          have := hcval ⟨i, hi⟩; simpa using this
        rw [hbb, hci]
      rw [hIco]
      have hsum_eq : ∑ j ∈ Finset.Ico (s (idx ⟨i, hi⟩)) (s (idx ⟨i, hi⟩) + len (idx ⟨i, hi⟩)),
          (if h : j < m then f ⟨j, h⟩ else 0) = ∑ c ∈ groups (idx ⟨i, hi⟩), f c := by
        set I := idx ⟨i, hi⟩ with hI
        have hbI : s I + len I ≤ m := hbnd I
        apply Finset.sum_bij (fun (j : ℕ) (hj : j ∈ Finset.Ico (s I) (s I + len I)) =>
            (⟨j, by rw [Finset.mem_Ico] at hj; omega⟩ : Fin m))
        · intro j hj; rw [hiff I]; rw [Finset.mem_Ico] at hj; exact ⟨hj.1, hj.2⟩
        · intro a ha b hb2 hab; simpa using hab
        · intro c hc; refine ⟨c.val, ?_, rfl⟩
          rw [Finset.mem_Ico]; exact (hiff I c).mp hc
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [dif_pos (by omega)]
      rw [hsum_eq]; exact hval (idx ⟨i, hi⟩)
  -- ===== main assembly =====
  intro hspc
  set W : (Fin n) → ℕ → ℝ := fun p j => if h : j < m then scores p ⟨j, h⟩ else 0 with hW
  have hWnn : ∀ q j, 0 ≤ W q j := by
    intro q j; simp only [hW]; split
    · exact h_nonneg q _
    · exact le_refl 0
  have hcut : ∀ p : Fin n, ∃ c : ℕ → ℕ, c 0 = 0 ∧ c n = m ∧ (∀ i, i < n → c i < c (i+1)) ∧
        (∀ i, i < n → (1:ℝ) ≤ ∑ j ∈ Finset.Ico (c i) (c (i+1)), W p j) := by
    intro p
    obtain ⟨groups, hcons, hpart, hval⟩ := hspc p
    obtain ⟨c, h1, h2, h3, h4⟩ := extract_cuts groups hcons hpart (scores p) hval
    exact ⟨c, h1, h2, h3, h4⟩
  obtain ⟨D', hD'⟩ := KEY m W hWnn n Finset.univ 0
    (by rw [Finset.card_univ, Fintype.card_fin]) hn
    (fun q _ => hcut q)
  refine ⟨fun c => D' c.val, ?_⟩
  intro p
  show (1:ℝ) ≤ ∑ c ∈ Finset.univ.filter (fun c => D' c.val = p), scores p c
  have hDp := hD' p (Finset.mem_univ p)
  have hconv : ∑ j ∈ (Finset.Ico 0 m).filter (fun j => D' j = p), W p j
      = ∑ c ∈ Finset.univ.filter (fun c => D' c.val = p), scores p c := by
    apply Finset.sum_bij (fun (j : ℕ) (hj : j ∈ (Finset.Ico 0 m).filter (fun j => D' j = p)) =>
        (⟨j, by rw [Finset.mem_filter, Finset.mem_Ico] at hj; omega⟩ : Fin m))
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj.2
    · intro a ha b hb hab; simpa using hab
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨c.val, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, c.isLt⟩, hc.2⟩
      · exact Fin.ext rfl
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      simp only [hW, dif_pos hj.1.2]
  rw [← hconv]; exact hDp
