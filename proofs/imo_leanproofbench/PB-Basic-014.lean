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

-- In Shoreline Amphitheatre, 2024 Googlers each hold up to five flags of various colors. Any group of three Googlers will always have at least two people holding flags of the same color. Prove that one specific flag color is held by at least 200 Googlers.

variable (Googler Color : Type) (flags : Googler → Finset Color)

-- the main condition: Any group of three Googlers will always have at least two people holding flags of the same color
def tripleCond : Prop :=
  ∀ triple : Finset Googler, triple.card = 3 →
    ∃ g1 ∈ triple, ∃ g2 ∈ triple, g1 ≠ g2 ∧ ¬ Disjoint (flags g1) (flags g2)

theorem PBBasic014
    -- there are 2024 Googlers
    (num_googlers : Googler ≃ Fin 2024)
    -- each holding flags of up to 5 colors
    (num_flags : ∀ googler, (flags googler).card ≤ 5)
    (cond : tripleCond Googler Color flags) :
    -- one specific flag color is held by at least 200 Googlers.
    ∃ color : Color, Nat.card {g : Googler | color ∈ flags g } ≥ 200 := by
    classical
    -- Fintype on Googler with card 2024
    haveI : Fintype Googler := Fintype.ofEquiv (Fin 2024) num_googlers.symm
    have hcardG : Fintype.card Googler = 2024 := by
      rw [Fintype.card_congr num_googlers, Fintype.card_fin]
    -- helper: nonempty flags means not self-disjoint
    have self_nd : ∀ g : Googler, flags g ≠ ∅ → ¬ Disjoint (flags g) (flags g) := by
      intro g hg hdis
      rw [Finset.disjoint_self_iff_empty] at hdis
      exact hg hdis
    -- there is a googler with nonempty flags
    set g0 : Googler := num_googlers.symm 0 with hg0def
    set gA : Googler := num_googlers.symm 1 with hgAdef
    set gB : Googler := num_googlers.symm 2 with hgBdef
    have d0A : g0 ≠ gA := num_googlers.symm.injective.ne (show (0:Fin 2024) ≠ 1 by decide)
    have d0B : g0 ≠ gB := num_googlers.symm.injective.ne (show (0:Fin 2024) ≠ 2 by decide)
    have dAB : gA ≠ gB := num_googlers.symm.injective.ne (show (1:Fin 2024) ≠ 2 by decide)
    have exists_nonempty : ∃ g : Googler, flags g ≠ ∅ := by
      by_contra h
      push_neg at h
      have htriple : ({g0, gA, gB} : Finset Googler).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [d0A, d0B]),
            Finset.card_insert_of_notMem (by simp [dAB]), Finset.card_singleton]
      obtain ⟨a, _, b, _, _, hnd⟩ := cond {g0, gA, gB} htriple
      apply hnd
      rw [h a, h b]
      exact Finset.disjoint_empty_left _
    obtain ⟨g1, hg1⟩ := exists_nonempty
    -- at most one googler with empty flags
    have hfew : (Finset.univ.filter (fun g => flags g = ∅)).card ≤ 1 := by
      by_contra hc
      push_neg at hc
      obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.1 hc
      rw [Finset.mem_filter] at he1 he2
      -- get a third distinct googler
      have hlt : ({e1, e2} : Finset Googler).card < (Finset.univ : Finset Googler).card := by
        rw [Finset.card_univ, hcardG]
        have : ({e1, e2} : Finset Googler).card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
        omega
      obtain ⟨e3, _, he3nm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton] at he3nm
      push_neg at he3nm
      have he31 : e1 ≠ e3 := (he3nm.1).symm
      have he32 : e2 ≠ e3 := (he3nm.2).symm
      have htriple : ({e1, e2, e3} : Finset Googler).card = 3 := by
        rw [Finset.card_insert_of_notMem
              (by simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg; exact ⟨he12, he31⟩),
            Finset.card_insert_of_notMem
              (by simp only [Finset.mem_singleton]; exact he32),
            Finset.card_singleton]
      obtain ⟨a, ha, b, hb, hab, hnd⟩ := cond {e1, e2, e3} htriple
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      apply hnd
      have e1e : flags e1 = ∅ := he1.2
      have e2e : flags e2 = ∅ := he2.2
      have emp_disL : ∀ (u v : Finset Color), u = ∅ → Disjoint u v := by
        intro u v hu; rw [hu]; exact Finset.disjoint_empty_left v
      have emp_disR : ∀ (u v : Finset Color), v = ∅ → Disjoint u v := by
        intro u v hv; rw [hv]; exact Finset.disjoint_empty_right u
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hab
          | exact emp_disL _ _ e1e
          | exact emp_disL _ _ e2e
          | exact emp_disR _ _ e1e
          | exact emp_disR _ _ e2e
    -- key: a set T of ≤ 10 colors met by every nonempty googler
    have keyT : ∃ T : Finset Color, T.card ≤ 10 ∧
        ∀ g : Googler, flags g ≠ ∅ → ∃ c ∈ T, c ∈ flags g := by
      by_cases hcase : ∀ g : Googler, flags g ≠ ∅ → ¬ Disjoint (flags g) (flags g1)
      · refine ⟨flags g1, le_trans (num_flags g1) (by norm_num), ?_⟩
        intro g hg
        have := hcase g hg
        rw [Finset.not_disjoint_iff] at this
        obtain ⟨c, hc1, hc2⟩ := this
        exact ⟨c, hc2, hc1⟩
      · push_neg at hcase
        obtain ⟨g2, hg2ne0, hg2dis⟩ := hcase
        have hg2ne : flags g2 ≠ ∅ := hg2ne0.ne_empty
        refine ⟨flags g1 ∪ flags g2, ?_, ?_⟩
        · calc (flags g1 ∪ flags g2).card ≤ (flags g1).card + (flags g2).card :=
                Finset.card_union_le _ _
              _ ≤ 5 + 5 := Nat.add_le_add (num_flags g1) (num_flags g2)
              _ = 10 := by norm_num
        · intro g hg
          have hshare : ¬ Disjoint (flags g) (flags g1) ∨ ¬ Disjoint (flags g) (flags g2) := by
            by_contra hcon
            push_neg at hcon
            obtain ⟨hd1, hd2⟩ := hcon
            have hg1g2 : g1 ≠ g2 := by
              intro h; rw [← h] at hg2dis; exact self_nd g1 hg1 hg2dis
            have hgg1 : g ≠ g1 := by
              intro h; rw [h] at hd1; exact self_nd g1 hg1 hd1
            have hgg2 : g ≠ g2 := by
              intro h; rw [h] at hd2; exact self_nd g2 hg2ne hd2
            have htriple : ({g, g1, g2} : Finset Googler).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hgg1, hgg2]),
                  Finset.card_insert_of_notMem (by simp [hg1g2]), Finset.card_singleton]
            obtain ⟨a, ha, b, hb, hab, hnd⟩ := cond {g, g1, g2} htriple
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            have hg1g2dis : Disjoint (flags g1) (flags g2) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              exact (Finset.disjoint_left.1 hg2dis) hx2 hx1
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              first
                | exact absurd rfl hab
                | exact hnd hd1
                | exact hnd hd2
                | exact hnd (Disjoint.symm hd1)
                | exact hnd (Disjoint.symm hd2)
                | exact hnd hg1g2dis
                | exact hnd (Disjoint.symm hg1g2dis)
          rcases hshare with h | h
          · rw [Finset.not_disjoint_iff] at h
            obtain ⟨c, hc1, hc2⟩ := h
            exact ⟨c, Finset.mem_union_left _ hc2, hc1⟩
          · rw [Finset.not_disjoint_iff] at h
            obtain ⟨c, hc1, hc2⟩ := h
            exact ⟨c, Finset.mem_union_right _ hc2, hc1⟩
    -- finish via pigeonhole
    obtain ⟨T, hTcard, hTmeet⟩ := keyT
    -- the nonempty googlers
    set s : Finset Googler := Finset.univ.filter (fun g => flags g ≠ ∅) with hsdef
    have hscard : 2021 ≤ s.card := by
      have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
        (s := (Finset.univ : Finset Googler)) (p := fun g => flags g = ∅)
      have huniv : (Finset.univ : Finset Googler).card = 2024 := by
        rw [Finset.card_univ, hcardG]
      have hseq : (Finset.univ.filter (fun g => ¬ flags g = ∅)).card = s.card := by
        rw [hsdef]
      rw [huniv, hseq] at hsplit
      omega
    -- choice function into T
    haveI : Nonempty Color := ⟨(Finset.nonempty_iff_ne_empty.mpr hg1).choose⟩
    have hmeet2 : ∀ g ∈ s, ∃ c ∈ T, c ∈ flags g := by
      intro g hg
      rw [hsdef, Finset.mem_filter] at hg
      exact hTmeet g hg.2
    choose! φ hφT hφmem using hmeet2
    have hmaps : ∀ g ∈ s, φ g ∈ T := hφT
    have hpig : T.card * 202 < s.card := by
      calc T.card * 202 ≤ 10 * 202 := Nat.mul_le_mul_right _ hTcard
        _ = 2020 := by norm_num
        _ < 2021 := by norm_num
        _ ≤ s.card := hscard
    obtain ⟨color, _, hbig⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hpig
    refine ⟨color, ?_⟩
    -- fiber ⊆ {g | color ∈ flags g}
    have hsub : (s.filter (fun g => φ g = color)) ⊆ Finset.univ.filter (fun g => color ∈ flags g) := by
      intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨hgs, hgc⟩ := hg
      have := hφmem g hgs
      rw [hgc] at this
      exact this
    have hcard2 : 202 < (Finset.univ.filter (fun g => color ∈ flags g)).card :=
      lt_of_lt_of_le hbig (Finset.card_le_card hsub)
    have hnatcard : Nat.card {g : Googler | color ∈ flags g}
        = (Finset.univ.filter (fun g => color ∈ flags g)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      try rfl
    rw [hnatcard]
    omega
