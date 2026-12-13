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
How many ways can a teacher select a group of 6 students to sit in the front row if the class has 13 students?
-/
theorem hackmath_1 (sols : Finset (Fin 13 → Fin 2))
    (h_sols : ∀ f, f ∈ sols ↔ ((List.ofFn f).count 0 = 6)) :
    sols.card = ((1716) : ℕ ) := by
    -- helper: count of zeros equals card of the zero-fiber
    have hcount : ∀ f : Fin 13 → Fin 2,
        List.count 0 (List.ofFn f) = (Finset.univ.filter (fun x => f x = 0)).card := by
      intro f
      rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
      rw [Finset.filter]
      simp only [Finset.card_mk, Function.comp]
      rw [Finset.val_univ_fin]
      congr 1
    -- rewrite sols
    have hset : sols = Finset.univ.filter (fun f => (List.ofFn f).count 0 = 6) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h_sols f
    rw [hset]
    -- bijection to powersetCard 6
    have hbij : (Finset.univ.filter (fun f : Fin 13 → Fin 2 => (List.ofFn f).count 0 = 6)).card
        = (Finset.univ.powersetCard 6 : Finset (Finset (Fin 13))).card := by
      refine Finset.card_bij'
        (fun f _ => Finset.univ.filter (fun x => f x = 0))
        (fun s _ => (fun x => if x ∈ s then 0 else 1))
        ?hi ?hj ?linv ?rinv
      case hi =>
        intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        rw [← hcount f]; exact hf
      case hj =>
        intro s hs
        rw [Finset.mem_powersetCard] at hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcount]
        have : (Finset.univ.filter (fun x => (if x ∈ s then (0 : Fin 2) else 1) = 0)) = s := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx : x ∈ s <;> simp [hx]
        rw [this]; exact hs.2
      case linv =>
        intro f hf
        funext x
        by_cases hx : f x = 0
        · simp [Finset.mem_filter, hx]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, if_false]
          omega
      case rinv =>
        intro s hs
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ s <;> simp [hx]
    rw [hbij, Finset.card_powersetCard]
    have hchoose : Nat.choose 13 6 = 1716 := by decide
    simp only [Finset.card_univ, Fintype.card_fin]
    exact hchoose
