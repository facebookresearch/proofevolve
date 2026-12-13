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
Prove that of any five points chosen within a square of side length 2 , there are two whose distance apart is at most $\sqrt{2}$.
-/
theorem brualdi_ch3_18
    (points : Fin 5 → (EuclideanSpace ℝ (Fin 2)))
    (h_points : ∀ i, 0 ≤ ((points i) 0) ∧ ((points i) 0) ≤ 2 ∧ 0 ≤ ((points i) 1) ∧ ((points i) 1) ≤ 2) :
    ∃ i j, i ≠ j ∧ dist (points i) (points j) ≤ √2 := by
    -- Define the box each point falls into: (x-half, y-half) ∈ Fin 2 × Fin 2
    set box : Fin 5 → Fin 2 × Fin 2 :=
      fun i => (if (points i) 0 ≤ 1 then 0 else 1, if (points i) 1 ≤ 1 then 0 else 1) with hbox
    -- Pigeonhole: 5 points, 4 boxes
    have hcard : Fintype.card (Fin 2 × Fin 2) < Fintype.card (Fin 5) := by decide
    obtain ⟨i, j, hij, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
    refine ⟨i, j, hij, ?_⟩
    -- Extract coordinate bounds
    obtain ⟨hi0, hi1, hi2, hi3⟩ := h_points i
    obtain ⟨hj0, hj1, hj2, hj3⟩ := h_points j
    -- The two components of box are equal
    have hbx : (if (points i) 0 ≤ 1 then (0 : Fin 2) else 1) = (if (points j) 0 ≤ 1 then 0 else 1) := by
      have := congrArg Prod.fst hbox_eq
      simpa [hbox] using this
    have hby : (if (points i) 1 ≤ 1 then (0 : Fin 2) else 1) = (if (points j) 1 ≤ 1 then 0 else 1) := by
      have := congrArg Prod.snd hbox_eq
      simpa [hbox] using this
    -- Distance in each coordinate is at most 1
    have coord_bound : ∀ (a b : ℝ), 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 →
        (if a ≤ 1 then (0 : Fin 2) else 1) = (if b ≤ 1 then 0 else 1) → |a - b| ≤ 1 := by
      intro a b ha ha2 hb hb2 heq
      by_cases hca : a ≤ 1 <;> by_cases hcb : b ≤ 1
      · rw [abs_le]; constructor <;> nlinarith
      · rw [if_pos hca, if_neg hcb] at heq; exact absurd heq (by decide)
      · rw [if_neg hca, if_pos hcb] at heq; exact absurd heq (by decide)
      · rw [abs_le]; constructor <;> nlinarith
    have hx : |(points i) 0 - (points j) 0| ≤ 1 := coord_bound _ _ hi0 hi1 hj0 hj1 hbx
    have hy : |(points i) 1 - (points j) 1| ≤ 1 := coord_bound _ _ hi2 hi3 hj2 hj3 hby
    -- Now bound the distance
    rw [EuclideanSpace.dist_eq]
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [Real.dist_eq, Real.dist_eq]
    have hxsq : ((points i) 0 - (points j) 0) ^ 2 ≤ 1 := by nlinarith [abs_nonneg ((points i) 0 - (points j) 0), sq_abs ((points i) 0 - (points j) 0)]
    have hysq : ((points i) 1 - (points j) 1) ^ 2 ≤ 1 := by nlinarith [abs_nonneg ((points i) 1 - (points j) 1), sq_abs ((points i) 1 - (points j) 1)]
    have : |(points i) 0 - (points j) 0| ^ 2 + |(points i) 1 - (points j) 1| ^ 2 ≤ 2 := by
      rw [sq_abs, sq_abs]; linarith
    calc √(|(points i) 0 - (points j) 0| ^ 2 + |(points i) 1 - (points j) 1| ^ 2)
        ≤ √2 := by
          apply Real.sqrt_le_sqrt
          exact this
