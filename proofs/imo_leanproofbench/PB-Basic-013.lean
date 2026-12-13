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

-- Each of 8 boxes contains 6 balls. Each ball has been colored with one of 22 colors. If no two balls in the same box are the same color, prove that there are two colors that occur together in more than one box.

theorem PBBasic013 (Box Color : Type)
    -- there are 8 boxes and 22 colors
    (num_boxes : Box ≃ Fin 8) (num_colors : Color ≃ Fin 22)
    -- each box contains 6 distinct balls
    (balls : Box → (Finset Color)) (num_balls : ∀ box : Box, (balls box).card = 6) :
    -- then there exist two colors and two boxes, both containing both of the two colors
    ∃ (color1 color2 : Color) (box1 box2 : Box), color1 ≠ color2 ∧ box1 ≠ box2 ∧
    color1 ∈ balls box1 ∧ color2 ∈ balls box1 ∧ color1 ∈ balls box2 ∧ color2 ∈ balls box2 := by
    classical
    -- Fintype instances from the equivalences
    haveI : Fintype Box := Fintype.ofEquiv (Fin 8) num_boxes.symm
    haveI : Fintype Color := Fintype.ofEquiv (Fin 22) num_colors.symm
    -- cardinalities
    have hcardBox : Fintype.card Box = 8 := by
      rw [Fintype.card_congr num_boxes]; simp
    have hcardColor : Fintype.card Color = 22 := by
      rw [Fintype.card_congr num_colors]; simp
    -- degree of a color = number of boxes containing it
    set deg : Color → ℕ := fun c => (Finset.univ.filter (fun b : Box => c ∈ balls b)).card with hdeg
    -- boxes containing a given color
    set A : Color → Finset Box := fun c => Finset.univ.filter (fun b : Box => c ∈ balls b) with hA
    -- The main incidence set: (color, (box1, box2)) with box1 ≠ box2 both containing color.
    set S : Finset (Color × Box × Box) :=
      Finset.univ.biUnion (fun c : Color => {c} ×ˢ (A c).offDiag) with hS
    -- target: ordered pairs of distinct boxes
    set T : Finset (Box × Box) := Finset.univ.offDiag with hT
    -- Double-counting: sum of degrees = 48
    have hsum_deg : ∑ c : Color, deg c = 48 := by
      have h1 : ∑ c : Color, deg c
          = ∑ c : Color, ∑ b : Box, (if c ∈ balls b then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [hdeg]
        simp only [Finset.card_filter]
      rw [h1, Finset.sum_comm]
      have h2 : ∀ b : Box, ∑ c : Color, (if c ∈ balls b then 1 else 0) = 6 := by
        intro b
        rw [← Finset.card_filter]
        have : Finset.univ.filter (fun c : Color => c ∈ balls b) = balls b := by
          ext c; simp
        rw [this, num_balls b]
      rw [Finset.sum_congr rfl (fun b _ => h2 b)]
      rw [Finset.sum_const, Finset.card_univ, hcardBox, smul_eq_mul]
    -- sum of squares of degrees ≥ 105
    have hsum_sq : 105 ≤ ∑ c : Color, deg c ^ 2 := by
      have key : (∑ c : Color, deg c) ^ 2 ≤ (Finset.univ : Finset Color).card * ∑ c : Color, deg c ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [hsum_deg, Finset.card_univ, hcardColor] at key
      -- 48^2 = 2304 ≤ 22 * ∑ deg^2, so ∑ deg^2 ≥ 105 (since 22*104=2288 < 2304)
      nlinarith [key]
    -- card of S = ∑_c (deg c * deg c - deg c)
    have hcardS : S.card = ∑ c : Color, (deg c * deg c - deg c) := by
      rw [hS]
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro c _
        rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.offDiag_card]
      · intro x _ y _ hxy
        -- disjointness: different colors give disjoint singleton-products
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp hq
        simp only [Finset.mem_product, Finset.mem_singleton] at hp hq
        exact hxy (hp.1.symm.trans hq.1)
    -- card of T = 56
    have hcardT : T.card = 56 := by
      rw [hT, Finset.offDiag_card, Finset.card_univ, hcardBox]
    -- lower bound on card S: card S + 48 = ∑ deg^2 ≥ 105, so card S ≥ 57
    have hSge : 57 ≤ S.card := by
      rw [hcardS]
      have hle : ∀ c ∈ (Finset.univ : Finset Color), deg c ≤ deg c * deg c := by
        intro c _
        nlinarith [Nat.zero_le (deg c)]
      have hstep : ∑ c : Color, (deg c * deg c - deg c)
          = (∑ c : Color, deg c * deg c) - (∑ c : Color, deg c) :=
        Finset.sum_tsub_distrib Finset.univ hle
      have hsq' : (∑ c : Color, deg c * deg c) = ∑ c : Color, deg c ^ 2 := by
        apply Finset.sum_congr rfl; intro c _; rw [pow_two]
      rw [hstep, hsq', hsum_deg]
      omega
    -- Pigeonhole: map S → T by taking second coordinate
    have hmaps : ∀ p ∈ S, p.2 ∈ T := by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        true_and] at hp
      obtain ⟨c, hc1, hc2⟩ := hp
      rw [hT]
      rw [Finset.mem_offDiag] at hc2 ⊢
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      exact hc2.2.2
    have hlt : T.card * 1 < S.card := by
      rw [hcardT]; omega
    obtain ⟨y, hyT, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
    -- fiber over y has ≥ 2 elements
    rw [Finset.one_lt_card] at hfib
    obtain ⟨p, hp, q, hq, hpq⟩ := hfib
    simp only [Finset.mem_filter] at hp hq
    obtain ⟨hpS, hpy⟩ := hp
    obtain ⟨hqS, hqy⟩ := hq
    -- extract info from p and q membership in S
    rw [hS] at hpS hqS
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
      true_and] at hpS hqS
    obtain ⟨cp, hcp1, hcp2⟩ := hpS
    obtain ⟨cq, hcq1, hcq2⟩ := hqS
    rw [Finset.mem_offDiag] at hcp2 hcq2
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hcp2 hcq2
    -- p = (cp, p.2), q = (cq, q.2); p.2 = y = q.2
    -- colors cp ≠ cq
    have hpeq : p.1 = cp := hcp1
    have hqeq : q.1 = cq := hcq1
    have hcolor_ne : cp ≠ cq := by
      intro h
      apply hpq
      have : p = q := by
        apply Prod.ext
        · rw [hpeq, hqeq, h]
        · rw [hpy, hqy]
      exact this
    -- The box pair is p.2 = (b1, b2)
    have hq2p2 : q.2 = p.2 := by rw [hqy, hpy]
    have hq21 : q.2.1 = p.2.1 := congrArg Prod.fst hq2p2
    have hq22 : q.2.2 = p.2.2 := congrArg Prod.snd hq2p2
    refine ⟨cp, cq, p.2.1, p.2.2, hcolor_ne, hcp2.2.2, hcp2.1, ?_, hcp2.2.1, ?_⟩
    · -- cq ∈ balls p.2.1
      rw [← hq21]; exact hcq2.1
    · -- cq ∈ balls p.2.2
      rw [← hq22]; exact hcq2.2.1
