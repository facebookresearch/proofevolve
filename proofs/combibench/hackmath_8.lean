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
A ferry with a capacity of 10 people takes a group of 13 men and 7 women across a river. Find the number of ways in which the group may be taken across the if all women go on the first group.
-/
theorem hackmath_8 (sols : Finset ((Fin 13 → Fin 2) × (Fin 7 → Fin 2)))
    (h_sols : ∀ f, f ∈ sols ↔ (∀ i, f.2 i = 0) ∧ ∀ k, ((List.ofFn f.1).count k  + (List.ofFn f.2).count k = 10)) :
    sols.card = ((286) : ℕ ) := by
    -- Helper: for a Fin 2-valued list, count 0 + count 1 = length.
    have hcount01 : ∀ (l : List (Fin 2)), l.count 0 + l.count 1 = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        fin_cases a <;> simp [List.count_cons] <;> omega
    -- Bridge: count of 1 in ofFn g equals card of positions mapped to 1.
    have bridge : ∀ (g : Fin 13 → Fin 2),
        (List.ofFn g).count 1 = (Finset.univ.filter (fun i => g i = 1)).card := by
      intro g
      have hgen : ∀ (l : List (Fin 2)),
          l.count 1 = (l.map (fun x => if x = 1 then (1 : ℕ) else 0)).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.count_cons, List.map_cons, List.sum_cons, ih]
          fin_cases a <;> simp <;> ring
      rw [hgen, List.map_ofFn]
      rw [Finset.card_filter]
      rw [← List.sum_ofFn]
      congr 1
    -- Women part.
    have hw1 : (List.ofFn (fun _ => (0 : Fin 2) : Fin 7 → Fin 2)).count 1 = 0 := by decide
    have hw0 : (List.ofFn (fun _ => (0 : Fin 2) : Fin 7 → Fin 2)).count 0 = 7 := by decide
    -- Reduce sols to counting men functions with exactly 10 ones.
    have key : sols = (Finset.univ.filter (fun g : Fin 13 → Fin 2 => (List.ofFn g).count 1 = 10)).image
        (fun g => (g, (fun _ => 0 : Fin 7 → Fin 2))) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h_sols f]
      constructor
      · rintro ⟨hw, hk⟩
        refine ⟨f.1, ?_, ?_⟩
        · have h1 := hk 1
          have h1w : (List.ofFn f.2).count 1 = 0 := by
            rw [List.count_eq_zero]
            intro hx
            rw [List.mem_ofFn] at hx
            obtain ⟨i, hi⟩ := hx
            rw [hw i] at hi
            exact absurd hi (by decide)
          omega
        · have hf2 : f.2 = (fun _ => 0) := funext hw
          rw [Prod.ext_iff]
          exact ⟨rfl, hf2.symm⟩
      · rintro ⟨g, hg, rfl⟩
        refine ⟨fun i => rfl, ?_⟩
        have hgsum : (List.ofFn g).count 0 + (List.ofFn g).count 1 = 13 := by
          have := hcount01 (List.ofFn g)
          simpa using this
        rw [Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · show (List.ofFn g).count 0 + (List.ofFn (fun _ => (0:Fin 2) : Fin 7 → Fin 2)).count 0 = 10
          rw [hw0]; omega
        · show (List.ofFn g).count 1 + (List.ofFn (fun _ => (0:Fin 2) : Fin 7 → Fin 2)).count 1 = 10
          rw [hw1]; omega
    rw [key]
    rw [Finset.card_image_of_injective]
    · -- Count men functions with exactly 10 ones = 286.
      have hrw : (Finset.univ.filter (fun g : Fin 13 → Fin 2 => (List.ofFn g).count 1 = 10))
          = (Finset.univ.filter (fun g : Fin 13 → Fin 2 =>
              (Finset.univ.filter (fun i => g i = 1)).card = 10)) := by
        apply Finset.filter_congr
        intro g _
        rw [bridge g]
      rw [hrw]
      have hbij : (Finset.univ.filter (fun g : Fin 13 → Fin 2 =>
              (Finset.univ.filter (fun i => g i = 1)).card = 10)).card
            = (Finset.powersetCard 10 (Finset.univ : Finset (Fin 13))).card := by
        apply Finset.card_nbij'
          (i := fun g : Fin 13 → Fin 2 => Finset.univ.filter (fun i => g i = 1))
          (j := fun S : Finset (Fin 13) => fun i => if i ∈ S then (1 : Fin 2) else 0)
        · intro g hg
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          simp only [Finset.mem_coe, Finset.mem_powersetCard]
          exact ⟨Finset.filter_subset _ _, hg⟩
        · intro S hS
          simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have : (Finset.univ.filter (fun i => (if i ∈ S then (1 : Fin 2) else 0) = 1)) = S := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S
            · simp [hi]
            · simp [hi]
          rw [this]; exact hS.2
        · intro g hg
          funext i
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : g i = 1
          · simp [hi]
          · have : g i = 0 := by omega
            simp [hi, this]
        · intro S hS
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S
          · simp [hi]
          · simp [hi]
      rw [hbij, Finset.card_powersetCard]
      decide
    · -- Injectivity of g ↦ (g, const 0).
      intro a b hab
      simpa using hab
