/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

/--
Let $A$ be a matrix with $n$ columns, with integer entries taken from the set $S=\{1,2, \ldots, k\}$. Assume that each integer $i$ in $S$ occurs exactly $n r_{i}$ times in $A$, where $r_{i}$ is an integer. Prove that it is possible to permute the entries in each row of $A$ to obtain a matrix $B$ in which each integer $i$ in $S$ appears $r_{i}$ times in each column.
-/
theorem brualdi_ch9_13 (n m k : ℕ) (r : ℕ → ℕ) (A : Matrix (Fin m) (Fin n) ℕ)
    (hn : n > 0) (hm : m > 0)(hk : k ≥ 1)
    (hA : ∀ i j, A i j ∈ Finset.Icc 1 k)
    (hr : ∀ i ∈ Finset.Icc 1 k, (∑ x : Fin m, ∑ y : Fin n, if A x y = i then 1 else 0) = n * r i) :
    ∃ (rσ : Fin m → Equiv.Perm (Fin n)),
      ∀ j : Fin n, ∀ i ∈ Finset.Icc 1 k,
      (∑ x : Fin m, if A x ((rσ x) j) = i then 1 else 0) = r i := by
  classical
  -- ============ transversal (Hall core), as a local have ============
  have transversal : ∀ (rows : Fin m → Multiset ℕ) (N : ℕ), N ≥ 1 →
      (∀ x, (rows x).card = N) →
      (∀ x, ∀ v ∈ rows x, v ∈ Finset.Icc 1 k) →
      (∀ i ∈ Finset.Icc 1 k, (∑ x : Fin m, (rows x).count i) = N * r i) →
      ∃ pick : Fin m → ℕ,
        (∀ x, pick x ∈ rows x) ∧
        (∀ i ∈ Finset.Icc 1 k, (∑ x : Fin m, if pick x = i then 1 else 0) = r i) := by
    intro rows N hN hcard hsub hcount
    have htot : (∑ i ∈ Finset.Icc 1 k, r i) = m := by
      have step1 : (∑ i ∈ Finset.Icc 1 k, N * r i) = N * (∑ i ∈ Finset.Icc 1 k, r i) := by
        rw [Finset.mul_sum]
      have step2 : (∑ i ∈ Finset.Icc 1 k, (∑ x : Fin m, (rows x).count i))
                 = (∑ i ∈ Finset.Icc 1 k, N * r i) :=
        Finset.sum_congr rfl (fun i hi => hcount i hi)
      have step3 : (∑ i ∈ Finset.Icc 1 k, (∑ x : Fin m, (rows x).count i))
                 = (∑ x : Fin m, (∑ i ∈ Finset.Icc 1 k, (rows x).count i)) := Finset.sum_comm
      have step4 : ∀ x : Fin m, (∑ i ∈ Finset.Icc 1 k, (rows x).count i) = N := by
        intro x
        rw [Multiset.sum_count_eq_card (fun a ha => hsub x a ha), hcard x]
      have hmN : (∑ x : Fin m, (∑ i ∈ Finset.Icc 1 k, (rows x).count i)) = m * N := by
        rw [Finset.sum_congr rfl (fun x _ => step4 x)]
        simp [Finset.sum_const, Finset.card_univ]
      have keyeq : m * N = N * (∑ i ∈ Finset.Icc 1 k, r i) := by
        rw [← hmN, ← step3, step2, step1]
      have : m = (∑ i ∈ Finset.Icc 1 k, r i) := by
        rw [mul_comm m N] at keyeq
        exact Nat.eq_of_mul_eq_mul_left (by omega) keyeq
      omega
    set t : (Σ i : Fin k, Fin (r (i.1 + 1))) → Finset (Fin m) :=
      fun s => Finset.univ.filter (fun x : Fin m => (s.1.1 + 1) ∈ rows x) with ht
    have hHall : ∀ S : Finset (Σ i : Fin k, Fin (r (i.1 + 1))),
        S.card ≤ (S.biUnion t).card := by
      intro S
      set B := S.biUnion t with hB
      set I : Finset (Fin k) := S.image (fun s => s.1) with hI
      have hStepA : S.card ≤ ∑ i ∈ I, r (i.1 + 1) := by
        rw [hI, Finset.card_eq_sum_card_image (fun s => s.1) S]
        apply Finset.sum_le_sum
        intro b _
        have hfib : {a ∈ S | (fun s => s.1) a = b}
            ⊆ (Finset.univ : Finset (Fin (r (b.1 + 1)))).map
                ⟨fun tt => (⟨b, tt⟩ : Σ i : Fin k, Fin (r (i.1 + 1))), by
                  intro a1 a2 h; simpa using h⟩ := by
          intro a ha
          simp only [Finset.mem_filter] at ha
          obtain ⟨_, hab⟩ := ha
          subst hab
          simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
          exact ⟨a.2, rfl⟩
        calc Finset.card {a ∈ S | (fun s => s.1) a = b}
            ≤ Finset.card ((Finset.univ : Finset (Fin (r (b.1 + 1)))).map _) :=
              Finset.card_le_card hfib
          _ = r (b.1 + 1) := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hStepB : (∑ i ∈ I, r (i.1 + 1)) ≤ B.card := by
        have hmemIcc : ∀ i ∈ I, (i.1 + 1) ∈ Finset.Icc 1 k := by
          intro i _; simp only [Finset.mem_Icc]; omega
        have e1 : (∑ i ∈ I, N * r (i.1 + 1)) = ∑ i ∈ I, ∑ x : Fin m, (rows x).count (i.1 + 1) :=
          Finset.sum_congr rfl (fun i hi => (hcount (i.1 + 1) (hmemIcc i hi)).symm)
        have e2 : (∑ i ∈ I, ∑ x : Fin m, (rows x).count (i.1 + 1))
                = ∑ x : Fin m, ∑ i ∈ I, (rows x).count (i.1 + 1) := Finset.sum_comm
        have e3 : (∑ x : Fin m, ∑ i ∈ I, (rows x).count (i.1 + 1))
                = ∑ x ∈ B, ∑ i ∈ I, (rows x).count (i.1 + 1) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ B)
          intro x _ hxB
          apply Finset.sum_eq_zero
          intro i hi
          rw [Multiset.count_eq_zero]
          intro hmem
          rw [hI, Finset.mem_image] at hi
          obtain ⟨s, hsS, hs1⟩ := hi
          apply hxB
          rw [hB, Finset.mem_biUnion]
          refine ⟨s, hsS, ?_⟩
          rw [ht]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hs1]; exact hmem
        have hrow : ∀ x : Fin m, (∑ i ∈ I, (rows x).count (i.1 + 1)) ≤ N := by
          intro x
          have hginj : Set.InjOn (fun i : Fin k => i.1 + 1) I := by
            intro a _ b _ hab
            simp only at hab
            exact Fin.ext (by omega)
          have himg : (∑ v ∈ I.image (fun i : Fin k => i.1 + 1), (rows x).count v)
              = ∑ i ∈ I, (rows x).count (i.1 + 1) :=
            Finset.sum_image (fun a ha b hb hab => hginj ha hb hab)
          rw [← himg]
          have hsubImg : (I.image (fun i : Fin k => i.1 + 1)) ⊆ Finset.Icc 1 k := by
            intro v hv
            rw [Finset.mem_image] at hv
            obtain ⟨i, _, hi⟩ := hv
            rw [Finset.mem_Icc]; omega
          calc (∑ v ∈ I.image (fun i : Fin k => i.1 + 1), (rows x).count v)
              ≤ ∑ v ∈ Finset.Icc 1 k, (rows x).count v :=
                Finset.sum_le_sum_of_subset hsubImg
            _ = (rows x).card := Multiset.sum_count_eq_card (fun a ha => hsub x a ha)
            _ = N := hcard x
        have e4 : (∑ x ∈ B, ∑ i ∈ I, (rows x).count (i.1 + 1)) ≤ ∑ x ∈ B, N :=
          Finset.sum_le_sum (fun x _ => hrow x)
        have e5 : (∑ x ∈ B, (N : ℕ)) = B.card * N := by rw [Finset.sum_const, smul_eq_mul]
        have hle : N * (∑ i ∈ I, r (i.1 + 1)) ≤ N * B.card := by
          rw [Finset.mul_sum]
          calc (∑ i ∈ I, N * r (i.1 + 1)) = ∑ x ∈ B, ∑ i ∈ I, (rows x).count (i.1 + 1) := by
                  rw [e1, e2, e3]
            _ ≤ ∑ x ∈ B, N := e4
            _ = B.card * N := e5
            _ = N * B.card := by ring
        exact Nat.le_of_mul_le_mul_left hle (by omega)
      exact le_trans hStepA hStepB
    obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hHall
    have hcardSlot : Fintype.card (Σ i : Fin k, Fin (r (i.1 + 1))) = m := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      have h1 : (∑ i : Fin k, r (i.1 + 1)) = ∑ i ∈ Finset.range k, r (i + 1) :=
        Fin.sum_univ_eq_sum_range (fun i => r (i + 1)) k
      have h2 : (∑ j ∈ Finset.Icc 1 k, r j) = ∑ i ∈ Finset.range k, r (1 + i) := by
        have hIcc : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by rw [Nat.Ico_succ_right]
        rw [hIcc, Finset.sum_Ico_eq_sum_range]; simp
      rw [h1, ← htot, h2]
      apply Finset.sum_congr rfl
      intro i _; rw [Nat.add_comm]
    have hfbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hfinj, by rw [hcardSlot, Fintype.card_fin]⟩
    let g := (Equiv.ofBijective f hfbij).symm
    refine ⟨fun x => (g x).1.1 + 1, ?_, ?_⟩
    · intro x
      have hfg : f (g x) = x := (Equiv.ofBijective f hfbij).apply_symm_apply x
      have hmem := hfmem (g x)
      rw [ht] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [hfg] at hmem
      exact hmem
    · intro i hi
      have hgbij : Function.Bijective g := (Equiv.ofBijective f hfbij).symm.bijective
      have hreindex : (∑ x : Fin m, if (g x).1.1 + 1 = i then (1:ℕ) else 0)
          = ∑ s : (Σ j : Fin k, Fin (r (j.1 + 1))), if s.1.1 + 1 = i then (1:ℕ) else 0 := by
        apply Function.Bijective.sum_comp hgbij (fun s => if s.1.1 + 1 = i then (1:ℕ) else 0)
      rw [hreindex, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      have hinner : ∀ j : Fin k, (∑ _t : Fin (r (j.1 + 1)), if j.1 + 1 = i then (1:ℕ) else 0)
          = if j.1 + 1 = i then r (j.1 + 1) else 0 := by
        intro j
        by_cases h : j.1 + 1 = i
        · simp [h]
        · simp [h]
      rw [Finset.sum_congr rfl (fun j _ => hinner j)]
      simp only [Finset.mem_Icc] at hi
      have hj0 : (⟨i - 1, by omega⟩ : Fin k).1 + 1 = i := by simp; omega
      rw [Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin k)]
      · rw [if_pos hj0, hj0]
      · intro j _ hjne
        rw [if_neg]
        intro hji
        apply hjne
        apply Fin.ext
        simp only
        omega
      · intro hcon
        exact absurd (Finset.mem_univ _) hcon
  -- ============ key induction: peel columns to build layered selection ============
  have key : ∀ (N : ℕ), N ≤ n → ∀ (T : Fin m → Finset (Fin n)),
      (∀ x, (T x).card = N) →
      (∀ i ∈ Finset.Icc 1 k, (∑ x : Fin m, ∑ c ∈ T x, if A x c = i then 1 else 0) = N * r i) →
      ∃ (L : Fin m → Fin N → Fin n),
        (∀ x, Function.Injective (L x)) ∧
        (∀ x, ∀ p : Fin N, L x p ∈ T x) ∧
        (∀ p : Fin N, ∀ i ∈ Finset.Icc 1 k,
          (∑ x : Fin m, if A x (L x p) = i then 1 else 0) = r i) := by
    intro N
    induction N with
    | zero =>
      intro _ T _ _
      exact ⟨fun _ => Fin.elim0, fun _ => Function.injective_of_subsingleton _,
        fun _ p => Fin.elim0 p, fun p => Fin.elim0 p⟩
    | succ N ih =>
      intro hNn T hTcard hTcount
      set rows : Fin m → Multiset ℕ := fun x => (T x).val.map (A x) with hrows
      have hrcard : ∀ x, (rows x).card = N + 1 := by
        intro x; rw [hrows]; simp [Multiset.card_map, hTcard x]
      have hrsub : ∀ x, ∀ v ∈ rows x, v ∈ Finset.Icc 1 k := by
        intro x v hv
        rw [hrows, Multiset.mem_map] at hv
        obtain ⟨c, _, hc⟩ := hv
        rw [← hc]; exact hA x c
      have hcountrel : ∀ x, ∀ i, (rows x).count i = ∑ c ∈ T x, if A x c = i then 1 else 0 := by
        intro x i
        rw [hrows, Multiset.count_map]
        have hval : Multiset.card (Multiset.filter (fun c => i = A x c) (T x).val)
            = ((T x).filter (fun c => i = A x c)).card := by
          rw [Finset.card, Finset.filter_val]
        rw [hval, Finset.card_filter]
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : A x c = i
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun hh => h hh.symm)]
      have hrcount : ∀ i ∈ Finset.Icc 1 k, (∑ x : Fin m, (rows x).count i) = (N + 1) * r i := by
        intro i hi
        have : (∑ x : Fin m, (rows x).count i)
             = ∑ x : Fin m, ∑ c ∈ T x, if A x c = i then 1 else 0 :=
          Finset.sum_congr rfl (fun x _ => hcountrel x i)
        rw [this]; exact hTcount i hi
      obtain ⟨pick, hpmem, hpcount⟩ := transversal rows (N + 1) (by omega) hrcard hrsub hrcount
      have hchoose : ∀ x, ∃ c ∈ T x, A x c = pick x := by
        intro x
        have := hpmem x
        rw [hrows, Multiset.mem_map] at this
        obtain ⟨c, hcT, hc⟩ := this
        exact ⟨c, (by simpa using hcT), hc⟩
      choose cc hccT hccval using hchoose
      set T' : Fin m → Finset (Fin n) := fun x => (T x).erase (cc x) with hT'
      have hT'card : ∀ x, (T' x).card = N := by
        intro x; rw [hT', Finset.card_erase_of_mem (hccT x), hTcard x]; omega
      have hlayer0 : ∀ i ∈ Finset.Icc 1 k, (∑ x : Fin m, if A x (cc x) = i then 1 else 0) = r i := by
        intro i hi
        have : (∑ x : Fin m, if A x (cc x) = i then 1 else 0)
             = ∑ x : Fin m, if pick x = i then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro x _; rw [hccval x]
        rw [this]; exact hpcount i hi
      have hT'count : ∀ i ∈ Finset.Icc 1 k,
          (∑ x : Fin m, ∑ c ∈ T' x, if A x c = i then 1 else 0) = N * r i := by
        intro i hi
        have hsplit : ∀ x, (∑ c ∈ T x, if A x c = i then 1 else 0)
            = (if A x (cc x) = i then 1 else 0) + (∑ c ∈ T' x, if A x c = i then 1 else 0) := by
          intro x
          rw [hT']
          rw [← Finset.sum_erase_add (T x) _ (hccT x)]
          ring
        have h1 : (∑ x : Fin m, ∑ c ∈ T x, if A x c = i then 1 else 0)
            = (∑ x : Fin m, if A x (cc x) = i then 1 else 0)
              + (∑ x : Fin m, ∑ c ∈ T' x, if A x c = i then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun x _ => hsplit x)
        have h2 := hTcount i hi
        rw [h1, hlayer0 i hi] at h2
        have : (N + 1) * r i = r i + N * r i := by ring
        omega
      obtain ⟨L', hL'inj, hL'mem, hL'count⟩ := ih (by omega) T' hT'card hT'count
      refine ⟨fun x => Fin.cons (cc x) (L' x), ?_, ?_, ?_⟩
      · intro x
        rw [Fin.cons_injective_iff]
        refine ⟨?_, hL'inj x⟩
        simp only [Set.mem_range, not_exists]
        intro q hcontra
        have hmem := hL'mem x q
        rw [hcontra, hT'] at hmem
        exact (Finset.not_mem_erase (cc x) (T x)) hmem
      · intro x p
        refine Fin.cases ?_ ?_ p
        · simp only [Fin.cons_zero]; exact hccT x
        · intro q
          simp only [Fin.cons_succ]
          have := hL'mem x q
          rw [hT'] at this
          exact Finset.mem_of_mem_erase this
      · intro p i hi
        refine Fin.cases ?_ ?_ p
        · simp only [Fin.cons_zero]; exact hlayer0 i hi
        · intro q
          simp only [Fin.cons_succ]; exact hL'count q i hi
  -- ============ apply key with T = univ, N = n ============
  have hinv : ∀ i ∈ Finset.Icc 1 k,
      (∑ x : Fin m, ∑ c ∈ (Finset.univ : Finset (Fin n)), if A x c = i then 1 else 0) = n * r i := by
    intro i hi
    have := hr i hi
    simpa using this
  obtain ⟨L, hLinj, hLmem, hLcount⟩ := key n (le_refl n) (fun _ => Finset.univ)
    (fun _ => by simp [Finset.card_univ]) hinv
  have hLbij : ∀ x, Function.Bijective (L x) := by
    intro x
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hLinj x, by simp [Fintype.card_fin]⟩
  refine ⟨fun x => Equiv.ofBijective (L x) (hLbij x), ?_⟩
  intro j i hi
  have := hLcount j i hi
  simpa using this
