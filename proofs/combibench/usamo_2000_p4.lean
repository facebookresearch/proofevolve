/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

def valid_n : Set ℕ := { n : ℕ |
  ∀ s : Finset (Fin 1000 × Fin 1000),
    s.card = n →
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        a.1 = b.1 ∧ a.2 = c.2}


/--
Find the smallest positive integer $n$ such that if $n$ squares of a $1000 \times 1000$ chessboard are colored, then there will exist three colored squares whose centers form a right triangle with sides parallel to the edges of the board.
-/
theorem usamo_2000_p4 : IsLeast valid_n ((1999) : ℕ+ ).1 := by
    open Finset in
    -- key counting lemma: any triangle-free set has card ≤ 1998
    have card_le_1998 : ∀ t : Finset (Fin 1000 × Fin 1000),
        (¬ (∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t,
          a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.1 = b.1 ∧ a.2 = c.2)) → t.card ≤ 1998 := by
      intro s h
      set rc : Fin 1000 → ℕ := fun i => (s.filter (fun p => p.1 = i)).card with hrc
      set cc : Fin 1000 → ℕ := fun j => (s.filter (fun p => p.2 = j)).card with hcc
      have rc_pos : ∀ p ∈ s, 1 ≤ rc p.1 := by
        intro p hp
        rw [hrc]; simp only
        rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
        exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
      have cc_pos : ∀ p ∈ s, 1 ≤ cc p.2 := by
        intro p hp
        rw [hcc]; simp only
        rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
        exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
      have exists_rowmate : ∀ p ∈ s, 2 ≤ rc p.1 → ∃ b ∈ s, b ≠ p ∧ b.1 = p.1 := by
        intro p hp h2
        by_contra hcon
        push_neg at hcon
        have hsub : s.filter (fun q => q.1 = p.1) ⊆ {p} := by
          intro q hq
          rw [mem_filter] at hq
          rw [mem_singleton]
          by_contra hqp
          exact absurd hq.2 (hcon q hq.1 hqp)
        have := card_le_card hsub
        rw [card_singleton] at this
        rw [hrc] at h2; simp only at h2
        omega
      have exists_colmate : ∀ p ∈ s, 2 ≤ cc p.2 → ∃ c ∈ s, c ≠ p ∧ c.2 = p.2 := by
        intro p hp h2
        by_contra hcon
        push_neg at hcon
        have hsub : s.filter (fun q => q.2 = p.2) ⊆ {p} := by
          intro q hq
          rw [mem_filter] at hq
          rw [mem_singleton]
          by_contra hqp
          exact absurd hq.2 (hcon q hq.1 hqp)
        have := card_le_card hsub
        rw [card_singleton] at this
        rw [hcc] at h2; simp only at h2
        omega
      have dichotomy : ∀ p ∈ s, rc p.1 = 1 ∨ cc p.2 = 1 := by
        intro p hp
        by_contra hcon
        push_neg at hcon
        obtain ⟨hr, hc⟩ := hcon
        have hr2 : 2 ≤ rc p.1 := by have := rc_pos p hp; omega
        have hc2 : 2 ≤ cc p.2 := by have := cc_pos p hp; omega
        obtain ⟨b, hb, hbp, hb1⟩ := exists_rowmate p hp hr2
        obtain ⟨c, hc', hcp, hc2'⟩ := exists_colmate p hp hc2
        apply h
        refine ⟨p, hp, b, hb, c, hc', ?_, ?_, ?_, hb1.symm, hc2'.symm⟩
        · exact fun heq => hbp heq.symm
        · intro heq; subst heq; exact hbp (Prod.ext hb1 hc2')
        · exact fun heq => hcp heq.symm
      set S1 : Finset (Fin 1000 × Fin 1000) := s.filter (fun p => rc p.1 = 1) with hS1
      set S2 : Finset (Fin 1000 × Fin 1000) := s.filter (fun p => 2 ≤ rc p.1) with hS2
      set R2 : Finset (Fin 1000) := univ.filter (fun i => 2 ≤ rc i) with hR2def
      have s_eq : s = S1 ∪ S2 := by
        ext p
        simp only [hS1, hS2, mem_union, mem_filter]
        constructor
        · intro hp
          have := rc_pos p hp
          rcases eq_or_lt_of_le this with hh | hh
          · left; exact ⟨hp, hh.symm⟩
          · right; exact ⟨hp, hh⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have S1S2disj : Disjoint S1 S2 := by
        rw [disjoint_left]
        intro p h1 h2
        simp only [hS1, hS2, mem_filter] at h1 h2
        omega
      have S2card : S2.card ≤ 1000 := by
        have hinj : Set.InjOn (fun p : Fin 1000 × Fin 1000 => p.2) S2 := by
          intro p hp q hq hpq
          simp only [hS2, mem_coe, mem_filter] at hp hq
          have hcp : cc p.2 = 1 := by
            rcases dichotomy p hp.1 with hr | hcc'
            · omega
            · exact hcc'
          have hqmem : q ∈ s.filter (fun r => r.2 = p.2) := mem_filter.mpr ⟨hq.1, by simp [hpq]⟩
          have hpmem : p ∈ s.filter (fun r => r.2 = p.2) := mem_filter.mpr ⟨hp.1, rfl⟩
          rw [hcc] at hcp; simp only at hcp
          rw [card_eq_one] at hcp
          obtain ⟨x, hx⟩ := hcp
          rw [hx, mem_singleton] at hqmem hpmem
          rw [hpmem, hqmem]
        calc S2.card = (S2.image (fun p => p.2)).card := (card_image_of_injOn hinj).symm
          _ ≤ (univ : Finset (Fin 1000)).card := card_le_card (subset_univ _)
          _ = 1000 := by simp
      have S1img : S1.card = (S1.image (fun p => p.1)).card := by
        refine (card_image_of_injOn ?_).symm
        intro p hp q hq hpq
        simp only [] at hpq
        simp only [hS1, mem_coe, mem_filter] at hp hq
        have hc1 : (s.filter (fun r => r.1 = p.1)).card = 1 := by rw [hrc] at hp; exact hp.2
        have hqmem : q ∈ s.filter (fun r => r.1 = p.1) := mem_filter.mpr ⟨hq.1, by simp [hpq]⟩
        have hpmem : p ∈ s.filter (fun r => r.1 = p.1) := mem_filter.mpr ⟨hp.1, rfl⟩
        rw [card_eq_one] at hc1
        obtain ⟨x, hx⟩ := hc1
        rw [hx, mem_singleton] at hqmem hpmem
        rw [hpmem, hqmem]
      have disjR2 : Disjoint (S1.image (fun p => p.1)) R2 := by
        rw [disjoint_left]
        intro i hi hi2
        rw [mem_image] at hi
        obtain ⟨p, hp, rfl⟩ := hi
        simp only [hS1, mem_filter] at hp
        simp only [hR2def, mem_filter, mem_univ, true_and] at hi2
        omega
      have S1R2 : S1.card + R2.card ≤ 1000 := by
        rw [S1img]
        have hu := card_union_of_disjoint disjR2
        calc (S1.image (fun p => p.1)).card + R2.card
            = (S1.image (fun p => p.1) ∪ R2).card := hu.symm
          _ ≤ (univ : Finset (Fin 1000)).card := card_le_card (subset_univ _)
          _ = 1000 := by simp
      have rc_le : ∀ i : Fin 1000, rc i ≤ 1000 := by
        intro i0
        rw [hrc]; simp only
        have hsub : s.filter (fun p => p.1 = i0) ⊆ univ.image (fun j : Fin 1000 => (i0, j)) := by
          intro p hp
          rw [mem_filter] at hp
          rw [mem_image]
          exact ⟨p.2, mem_univ _, by rw [← hp.2]⟩
        calc (s.filter (fun p => p.1 = i0)).card
            ≤ (univ.image (fun j : Fin 1000 => (i0, j))).card := card_le_card hsub
          _ ≤ (univ : Finset (Fin 1000)).card := card_image_le
          _ = 1000 := by simp
      have full_row : ∀ i0 : Fin 1000, rc i0 = 1000 → ∀ j : Fin 1000, (i0, j) ∈ s := by
        intro i0 hfull j
        rw [hrc] at hfull; simp only at hfull
        have hsub : s.filter (fun p => p.1 = i0) ⊆ univ.image (fun j : Fin 1000 => (i0, j)) := by
          intro p hp
          rw [mem_filter] at hp
          rw [mem_image]
          exact ⟨p.2, mem_univ _, by rw [← hp.2]⟩
        have hcard : (univ.image (fun j : Fin 1000 => (i0, j))).card = 1000 := by
          rw [card_image_of_injective _ (by intro a b hab; simpa using hab)]
          simp
        have heq : s.filter (fun p => p.1 = i0) = univ.image (fun j : Fin 1000 => (i0, j)) :=
          eq_of_subset_of_card_le hsub (by rw [hcard, hfull])
        have : (i0, j) ∈ s.filter (fun p => p.1 = i0) := by
          rw [heq, mem_image]; exact ⟨j, mem_univ _, rfl⟩
        exact (mem_filter.mp this).1
      have full_no_out : ∀ i0 : Fin 1000, rc i0 = 1000 → ∀ q ∈ s, q.1 = i0 := by
        intro i0 hfull q hq
        by_contra hne
        obtain ⟨j', hj'⟩ : ∃ j' : Fin 1000, j' ≠ q.2 := exists_ne q.2
        apply h
        refine ⟨(i0, q.2), full_row i0 hfull q.2, (i0, j'), full_row i0 hfull j',
          q, hq, ?_, ?_, ?_, rfl, rfl⟩
        · intro heq
          have : q.2 = j' := congrArg Prod.snd heq
          exact hj' this.symm
        · intro heq; apply hne; exact (congrArg Prod.fst heq).symm
        · intro heq; apply hne; exact (congrArg Prod.fst heq).symm
      have S2R2 : S2.image (fun p => p.1) ⊆ R2 := by
        intro i hi
        rw [mem_image] at hi
        obtain ⟨p, hp, rfl⟩ := hi
        simp only [hS2, mem_filter] at hp
        simp only [hR2def, mem_filter, mem_univ, true_and]
        exact hp.2
      have hcard : s.card = S1.card + S2.card := by
        conv_lhs => rw [s_eq]
        rw [card_union_of_disjoint S1S2disj]
      have hkey : s.card + R2.card ≤ 2000 := by rw [hcard]; omega
      rcases Nat.lt_or_ge R2.card 2 with hlt | hge
      · interval_cases hRR : R2.card
        · have hS2e : S2 = ∅ := by
            rw [← card_eq_zero]
            by_contra hne
            have hpos : 0 < S2.card := Nat.pos_of_ne_zero hne
            rw [card_pos] at hpos
            obtain ⟨p, hp⟩ := hpos
            have hmem : p.1 ∈ R2 := S2R2 (mem_image.mpr ⟨p, hp, rfl⟩)
            have : 0 < R2.card := card_pos.mpr ⟨p.1, hmem⟩
            omega
          rw [hcard, hS2e, card_empty]; omega
        · rw [card_eq_one] at hRR
          obtain ⟨i0, hi0⟩ := hRR
          have hS2eq : S2 = s.filter (fun p => p.1 = i0) := by
            ext p
            simp only [hS2, mem_filter]
            constructor
            · rintro ⟨hp, h2⟩
              refine ⟨hp, ?_⟩
              have hin : p.1 ∈ R2 := by simp only [hR2def, mem_filter, mem_univ, true_and]; exact h2
              rw [hi0, mem_singleton] at hin; exact hin
            · rintro ⟨hp, h1⟩
              refine ⟨hp, ?_⟩
              have hin : i0 ∈ R2 := by rw [hi0]; exact mem_singleton_self i0
              simp only [hR2def, mem_filter, mem_univ, true_and] at hin
              rw [h1]; exact hin
          have hS2c : S2.card = rc i0 := by rw [hS2eq, hrc]
          have hS1le : S1.card ≤ 999 := by
            have := S1R2; omega
          rcases Nat.lt_or_ge (rc i0) 1000 with hm | hm
          · rw [hcard, hS2c]; omega
          · have hfull : rc i0 = 1000 := le_antisymm (rc_le i0) hm
            have hS1e : S1 = ∅ := by
              rw [← card_eq_zero]
              by_contra hne
              have hpos : 0 < S1.card := Nat.pos_of_ne_zero hne
              rw [card_pos] at hpos
              obtain ⟨q, hq⟩ := hpos
              simp only [hS1, mem_filter] at hq
              have hqi0 := full_no_out i0 hfull q hq.1
              rw [hqi0] at hq
              rw [hfull] at hq
              omega
            rw [hcard, hS1e, card_empty, hS2c, hfull]; omega
      · omega
    constructor
    · intro t ht
      by_contra hcon
      have hnt : t.card ≤ 1998 := card_le_1998 t hcon
      have h1999 : ((1999 : ℕ+).1) = 1999 := rfl
      rw [h1999] at ht
      omega
    · intro n hn
      by_contra hlt
      push_neg at hlt
      open Finset in
      have T_exists : ∃ T : Finset (Fin 1000 × Fin 1000), T.card = 1998 ∧
          ¬ (∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T,
            a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.1 = b.1 ∧ a.2 = c.2) := by
        set Anz : Finset (Fin 1000) := univ.filter (fun j => j ≠ 0) with hAnz
        set A : Finset (Fin 1000 × Fin 1000) := Anz.image (fun j => ((0 : Fin 1000), j)) with hA
        set B : Finset (Fin 1000 × Fin 1000) := Anz.image (fun i => (i, (0 : Fin 1000))) with hB
        refine ⟨A ∪ B, ?_, ?_⟩
        · have hAnzc : Anz.card = 999 := by rw [hAnz]; simp [filter_ne']
          have hAc : A.card = 999 := by
            rw [hA, card_image_of_injective _ (by intro x y hxy; simpa using hxy), hAnzc]
          have hBc : B.card = 999 := by
            rw [hB, card_image_of_injective _ (by intro x y hxy; simpa using hxy), hAnzc]
          have hdisj : Disjoint A B := by
            rw [disjoint_left]
            intro p hpA hpB
            simp only [hA, hB, hAnz, mem_image, mem_filter, mem_univ, true_and] at hpA hpB
            obtain ⟨j, hj, rfl⟩ := hpA
            obtain ⟨i, hi, hgi⟩ := hpB
            simp at hgi
            exact hj hgi.2.symm
          rw [card_union_of_disjoint hdisj, hAc, hBc]
        · have memT : ∀ p : Fin 1000 × Fin 1000, p ∈ A ∪ B ↔
              (p.1 = 0 ∧ p.2 ≠ 0) ∨ (p.2 = 0 ∧ p.1 ≠ 0) := by
            intro p
            simp only [mem_union, hA, hB, hAnz, mem_image, mem_filter, mem_univ, true_and]
            constructor
            · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
              · left; exact ⟨rfl, hj⟩
              · right; exact ⟨rfl, hi⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · left; exact ⟨p.2, h2, by rw [← h1]⟩
              · right; exact ⟨p.1, h2, by rw [← h1]⟩
          rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hac, h1, h2⟩
          rw [memT] at ha hb hc
          have hab2 : a.2 ≠ b.2 := fun hh => hab (Prod.ext h1 hh)
          have hac1 : a.1 ≠ c.1 := fun hh => hac (Prod.ext hh h2)
          rcases ha with ⟨ha1, ha2⟩ | ⟨ha2, ha1⟩
          · rcases hb with ⟨hb1, hb2⟩ | ⟨hb2, hb1⟩
            · rcases hc with ⟨hc1, hc2⟩ | ⟨hc2, hc1⟩
              · exact hac1 (by rw [ha1, hc1])
              · exact ha2 (by rw [h2, hc2])
            · exact hb1 (by rw [← h1, ha1])
          · rcases hc with ⟨hc1, hc2⟩ | ⟨hc2, hc1⟩
            · exact hc2 (by rw [← h2, ha2])
            · rcases hb with ⟨hb1, hb2⟩ | ⟨hb2, hb1⟩
              · exact ha1 (by rw [h1, hb1])
              · exact hab2 (by rw [ha2, hb2])
      obtain ⟨T, hTcard, hTfree⟩ := T_exists
      have h1999 : ((1999 : ℕ+).1) = 1999 := rfl
      rw [h1999] at hlt
      have hle : n ≤ T.card := by
        rw [hTcard]; omega
      obtain ⟨u, husub, hucard⟩ := Finset.exists_subset_card_eq hle
      obtain ⟨a, ha, b, hb, c, hc, rest⟩ := hn u hucard
      exact hTfree ⟨a, husub ha, b, husub hb, c, husub hc, rest⟩
