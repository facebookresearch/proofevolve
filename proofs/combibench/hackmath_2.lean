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
There are 8 athletes participating in a sprint competition. The referee needs to select 3 athletes and assign them specific rankings (first place, second place, and third place). How many different arrangements are possible?
-/
theorem hackmath_2 (sols : Finset (Fin 8 → Fin 4))
    (h_sols : ∀ f, f ∈ sols ↔
      ((List.ofFn f).count 0 = 1) ∧ ((List.ofFn f).count 1 = 1) ∧ ((List.ofFn f).count 2 = 1)) :
    sols.card = ((336) : ℕ ) := by
  have genCount : ∀ (v : Fin 4) (l : List (Fin 4)),
      (l.filter (· == v)).length = (l.map (fun x => if x = v then (1:ℕ) else 0)).sum := by
    intro v l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h : a = v
      · subst h; simp [ih]; omega
      · simp only [beq_iff_eq, h, if_false]
        simp [ih]
  have bridge : ∀ (f : Fin 8 → Fin 4) (v : Fin 4),
      (List.ofFn f).count v = (Finset.univ.filter (fun i => f i = v)).card := by
    intro f v
    rw [List.count_eq_countP, Finset.card_filter]
    rw [← Fin.sum_ofFn (f := fun i => if f i = v then (1:ℕ) else 0)]
    rw [List.countP_eq_length_filter]
    rw [show (List.ofFn fun i => if f i = v then (1:ℕ) else 0)
          = (List.ofFn f).map (fun x => if x = v then (1:ℕ) else 0) by
          rw [List.map_ofFn]; rfl]
    exact genCount v (List.ofFn f)
  set rmap : (Fin 8 × Fin 8 × Fin 8) → (Fin 8 → Fin 4) :=
    fun p x => if x = p.1 then 0 else if x = p.2.1 then 1 else if x = p.2.2 then 2 else 3
      with hrmap
  have rmap_zero : ∀ (q : Fin 8 × Fin 8 × Fin 8),
      q.1 ≠ q.2.1 → q.1 ≠ q.2.2 → q.2.1 ≠ q.2.2 → ∀ x, rmap q x = 0 ↔ x = q.1 := by
    intro q h12 h13 h23 x
    rw [hrmap]; dsimp only
    constructor
    · intro h; split_ifs at h with c1 c2 c3
      · exact c1
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · intro h; rw [if_pos h]
  have rmap_one : ∀ (q : Fin 8 × Fin 8 × Fin 8),
      q.1 ≠ q.2.1 → q.1 ≠ q.2.2 → q.2.1 ≠ q.2.2 → ∀ x, rmap q x = 1 ↔ x = q.2.1 := by
    intro q h12 h13 h23 x
    rw [hrmap]; dsimp only
    constructor
    · intro h; split_ifs at h with c1 c2 c3
      · exact absurd h (by decide)
      · exact c2
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · intro h; rw [if_neg (h ▸ Ne.symm h12), if_pos h]
  have rmap_two : ∀ (q : Fin 8 × Fin 8 × Fin 8),
      q.1 ≠ q.2.1 → q.1 ≠ q.2.2 → q.2.1 ≠ q.2.2 → ∀ x, rmap q x = 2 ↔ x = q.2.2 := by
    intro q h12 h13 h23 x
    rw [hrmap]; dsimp only
    constructor
    · intro h; split_ifs at h with c1 c2 c3
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact c3
      · exact absurd h (by decide)
    · intro h; rw [if_neg (h ▸ Ne.symm h13), if_neg (h ▸ Ne.symm h23), if_pos h]
  have hset : sols = Finset.univ.filter (fun f : Fin 8 → Fin 4 =>
      ((Finset.univ.filter (fun i => f i = 0)).card = 1)
    ∧ ((Finset.univ.filter (fun i => f i = 1)).card = 1)
    ∧ ((Finset.univ.filter (fun i => f i = 2)).card = 1)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h_sols f, bridge f 0, bridge f 1, bridge f 2]
  rw [hset]
  set T : Finset (Fin 8 × Fin 8 × Fin 8) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) with hT
  have hcard : (Finset.univ.filter (fun f : Fin 8 → Fin 4 =>
      ((Finset.univ.filter (fun i => f i = 0)).card = 1)
    ∧ ((Finset.univ.filter (fun i => f i = 1)).card = 1)
    ∧ ((Finset.univ.filter (fun i => f i = 2)).card = 1))).card = T.card := by
    symm
    apply Finset.card_bij (fun p _ => rmap p)
    · intro p hp
      rw [hT, Finset.mem_filter] at hp
      obtain ⟨-, h12, h13, h23⟩ := hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [Finset.card_eq_one]; refine ⟨p.1, ?_⟩
        ext x; rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => (rmap_zero p h12 h13 h23 x).mp h.2,
               fun h => ⟨Finset.mem_univ _, (rmap_zero p h12 h13 h23 x).mpr h⟩⟩
      · rw [Finset.card_eq_one]; refine ⟨p.2.1, ?_⟩
        ext x; rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => (rmap_one p h12 h13 h23 x).mp h.2,
               fun h => ⟨Finset.mem_univ _, (rmap_one p h12 h13 h23 x).mpr h⟩⟩
      · rw [Finset.card_eq_one]; refine ⟨p.2.2, ?_⟩
        ext x; rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => (rmap_two p h12 h13 h23 x).mp h.2,
               fun h => ⟨Finset.mem_univ _, (rmap_two p h12 h13 h23 x).mpr h⟩⟩
    · intro p hp q hq heq
      rw [hT, Finset.mem_filter] at hp hq
      obtain ⟨-, p12, p13, p23⟩ := hp
      obtain ⟨-, q12, q13, q23⟩ := hq
      have e1 : p.1 = q.1 := by
        have : rmap q p.1 = 0 := by rw [← heq]; rw [rmap_zero p p12 p13 p23]
        exact (rmap_zero q q12 q13 q23 p.1).mp this
      have e2 : p.2.1 = q.2.1 := by
        have : rmap q p.2.1 = 1 := by rw [← heq]; rw [rmap_one p p12 p13 p23]
        exact (rmap_one q q12 q13 q23 p.2.1).mp this
      have e3 : p.2.2 = q.2.2 := by
        have : rmap q p.2.2 = 2 := by rw [← heq]; rw [rmap_two p p12 p13 p23]
        exact (rmap_two q q12 q13 q23 p.2.2).mp this
      exact Prod.ext e1 (Prod.ext e2 e3)
    · intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨-, h0, h1, h2⟩ := hf
      rw [Finset.card_eq_one] at h0 h1 h2
      obtain ⟨a, ha⟩ := h0
      obtain ⟨b, hb⟩ := h1
      obtain ⟨c, hc⟩ := h2
      have hA : ∀ x, f x = 0 ↔ x = a := by
        intro x
        have hx := Finset.ext_iff.mp ha x
        rw [Finset.mem_filter, Finset.mem_singleton] at hx
        exact ⟨fun h => hx.mp ⟨Finset.mem_univ _, h⟩, fun h => (hx.mpr h).2⟩
      have hB : ∀ x, f x = 1 ↔ x = b := by
        intro x
        have hx := Finset.ext_iff.mp hb x
        rw [Finset.mem_filter, Finset.mem_singleton] at hx
        exact ⟨fun h => hx.mp ⟨Finset.mem_univ _, h⟩, fun h => (hx.mpr h).2⟩
      have hC : ∀ x, f x = 2 ↔ x = c := by
        intro x
        have hx := Finset.ext_iff.mp hc x
        rw [Finset.mem_filter, Finset.mem_singleton] at hx
        exact ⟨fun h => hx.mp ⟨Finset.mem_univ _, h⟩, fun h => (hx.mpr h).2⟩
      have fa : f a = 0 := (hA a).mpr rfl
      have fb : f b = 1 := (hB b).mpr rfl
      have fc : f c = 2 := (hC c).mpr rfl
      have hab : a ≠ b := by intro h; rw [h] at fa; rw [fa] at fb; exact absurd fb (by decide)
      have hac : a ≠ c := by intro h; rw [h] at fa; rw [fa] at fc; exact absurd fc (by decide)
      have hbc : b ≠ c := by intro h; rw [h] at fb; rw [fb] at fc; exact absurd fc (by decide)
      refine ⟨(a, b, c), ?_, ?_⟩
      · rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hab, hac, hbc⟩
      · funext x
        rw [hrmap]; dsimp only
        by_cases hxa : x = a
        · rw [if_pos hxa, hxa, fa]
        · rw [if_neg hxa]
          by_cases hxb : x = b
          · rw [if_pos hxb, hxb, fb]
          · rw [if_neg hxb]
            by_cases hxc : x = c
            · rw [if_pos hxc, hxc, fc]
            · rw [if_neg hxc]
              have n0 : f x ≠ 0 := fun h => hxa ((hA x).mp h)
              have n1 : f x ≠ 1 := fun h => hxb ((hB x).mp h)
              have n2 : f x ≠ 2 := fun h => hxc ((hC x).mp h)
              symm; omega
  rw [hcard, hT]
  set_option maxRecDepth 10000 in decide
