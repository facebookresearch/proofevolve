/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

open SimpleGraph Finset

abbrev Ladies := Fin 100

/--
There are 100 members in a ladies' club. Each lady has had tea (in private) with exactly 56 of the other members of the club. The Board, consisting of the 50 most distinguished ladies, have all had tea with one another. Prove that the entire club may be split into two groups in such a way that, within each group, any lady has had tea with any other.
-/
theorem balticway_2015_p7 (had_tea: SimpleGraph (Ladies)) [DecidableRel had_tea.Adj]
    (h_had_tea_with_56: ∀ l : Ladies, had_tea.degree l = 56)
    (h_board: ∃ board : Finset Ladies, board.card = 50 ∧ had_tea.IsClique board) :
    ∃ group1 group2: Finset Ladies,
      group1 ∪ group2 = Finset.univ
      ∧ Disjoint group1 group2
      ∧ had_tea.IsClique group1
      ∧ had_tea.IsClique group2  := by
  obtain ⟨board, hcard, hclique⟩ := h_board
  refine ⟨board, boardᶜ, ?_, ?_, hclique, ?_⟩
  · rw [Finset.union_compl]
  · exact disjoint_compl_right
  · -- boardᶜ is a clique
    -- degree split: for any v, 56 = #(board.filter Adj v) + #(boardᶜ.filter Adj v)
    have hdegsplit : ∀ v : Ladies, 56 = (board.filter (fun w => had_tea.Adj v w)).card
        + (boardᶜ.filter (fun w => had_tea.Adj v w)).card := by
      intro v
      have hd := h_had_tea_with_56 v
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] at hd
      rw [← hd]
      rw [← Finset.card_union_of_disjoint]
      · rw [← Finset.filter_union, Finset.union_compl]
      · exact Finset.disjoint_filter_filter disjoint_compl_right
    -- for b in board, board-neighbors of b = board.erase b, so count = 49
    have hboardnb : ∀ b ∈ board, (board.filter (fun w => had_tea.Adj b w)).card = 49 := by
      intro b hb
      have hfe : board.filter (fun w => had_tea.Adj b w) = board.erase b := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hw, hadj⟩
          exact ⟨fun h => (had_tea.irrefl (h ▸ hadj)), hw⟩
        · rintro ⟨hne, hw⟩
          exact ⟨hw, hclique hb hw (fun h => hne h.symm)⟩
      rw [hfe, Finset.card_erase_of_mem hb, hcard]
    -- for b in board, boardᶜ-neighbors of b = 7
    have hboardcnb : ∀ b ∈ board, (boardᶜ.filter (fun w => had_tea.Adj b w)).card = 7 := by
      intro b hb
      have h1 := hdegsplit b
      rw [hboardnb b hb] at h1
      omega
    -- double counting: sum over R of board-neighbors = sum over B of boardᶜ-neighbors = 350
    have hdc : (∑ v ∈ boardᶜ, (board.filter (fun w => had_tea.Adj v w)).card) = 350 := by
      have step1 : (∑ v ∈ boardᶜ, (board.filter (fun w => had_tea.Adj v w)).card)
          = ∑ v ∈ boardᶜ, ∑ b ∈ board, (if had_tea.Adj v b then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.card_filter]
      rw [step1, Finset.sum_comm]
      have step2 : (∑ b ∈ board, ∑ v ∈ boardᶜ, (if had_tea.Adj v b then 1 else 0))
          = ∑ b ∈ board, (boardᶜ.filter (fun w => had_tea.Adj b w)).card := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro v _
        simp only [SimpleGraph.adj_comm]
      rw [step2]
      rw [Finset.sum_congr rfl hboardcnb]
      rw [Finset.sum_const, hcard]
      rfl
    -- card of boardᶜ is 50
    have hRcard : boardᶜ.card = 50 := by
      rw [Finset.card_compl, hcard]
      simp
    -- sum over R of boardᶜ-neighbors = 2450
    have hsumR : (∑ v ∈ boardᶜ, (boardᶜ.filter (fun w => had_tea.Adj v w)).card) = 2450 := by
      have key : (∑ v ∈ boardᶜ, (56 : ℕ))
          = (∑ v ∈ boardᶜ, (board.filter (fun w => had_tea.Adj v w)).card)
          + (∑ v ∈ boardᶜ, (boardᶜ.filter (fun w => had_tea.Adj v w)).card) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        exact hdegsplit v
      rw [Finset.sum_const, hRcard] at key
      rw [hdc] at key
      simp only [smul_eq_mul] at key
      omega
    -- upper bound: each boardᶜ-neighbor count ≤ 49
    have hub : ∀ v ∈ boardᶜ, (boardᶜ.filter (fun w => had_tea.Adj v w)).card ≤ 49 := by
      intro v hv
      have hsub : boardᶜ.filter (fun w => had_tea.Adj v w) ⊆ boardᶜ.erase v := by
        intro w hw
        simp only [Finset.mem_filter] at hw
        rw [Finset.mem_erase]
        refine ⟨?_, hw.1⟩
        intro h
        exact had_tea.irrefl (h ▸ hw.2)
      calc (boardᶜ.filter (fun w => had_tea.Adj v w)).card
          ≤ (boardᶜ.erase v).card := Finset.card_le_card hsub
        _ = 49 := by rw [Finset.card_erase_of_mem hv, hRcard]
    -- equality: each boardᶜ-neighbor count = 49
    have heq : ∀ v ∈ boardᶜ, (boardᶜ.filter (fun w => had_tea.Adj v w)).card = 49 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨v0, hv0, hne0⟩ := hcon
      have hlt : (boardᶜ.filter (fun w => had_tea.Adj v0 w)).card < 49 :=
        lt_of_le_of_ne (hub v0 hv0) hne0
      have hsumlt : (∑ v ∈ boardᶜ, (boardᶜ.filter (fun w => had_tea.Adj v w)).card)
          < ∑ v ∈ boardᶜ, (49 : ℕ) := by
        apply Finset.sum_lt_sum
        · intro i hi; exact hub i hi
        · exact ⟨v0, hv0, hlt⟩
      rw [hsumR, Finset.sum_const, hRcard] at hsumlt
      simp only [smul_eq_mul] at hsumlt
      omega
    -- conclude boardᶜ is a clique
    rw [SimpleGraph.isClique_iff]
    intro v hv w hw hvw
    simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe] at hv hw
    have hvc : v ∈ boardᶜ := Finset.mem_compl.mpr hv
    have hwc : w ∈ boardᶜ := Finset.mem_compl.mpr hw
    have heqv := heq v hvc
    -- filter equals erase for this v
    have hsub : boardᶜ.filter (fun x => had_tea.Adj v x) ⊆ boardᶜ.erase v := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      rw [Finset.mem_erase]
      refine ⟨?_, hx.1⟩
      intro h
      exact had_tea.irrefl (h ▸ hx.2)
    have hcardge : (boardᶜ.erase v).card ≤ (boardᶜ.filter (fun x => had_tea.Adj v x)).card := by
      rw [Finset.card_erase_of_mem hvc, hRcard, heqv]
    have hsetseq : boardᶜ.filter (fun x => had_tea.Adj v x) = boardᶜ.erase v :=
      Finset.eq_of_subset_of_card_le hsub hcardge
    have hwin : w ∈ boardᶜ.filter (fun x => had_tea.Adj v x) := by
      rw [hsetseq, Finset.mem_erase]
      exact ⟨fun h => hvw h.symm, hwc⟩
    simp only [Finset.mem_filter] at hwin
    exact hwin.2
