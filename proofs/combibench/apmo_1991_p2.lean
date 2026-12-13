/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

noncomputable def red_points {k} (points : Fin k → ℝ × ℝ) : Finset (ℝ × ℝ) :=
  (((Finset.univ (α := Fin k × Fin k)) \ (Finset.univ).image (fun i => (i, i))).image
    (fun x => midpoint ℝ (points x.1) (points x.2)))

/--
Suppose there are 997 points given in a plane. If every two points are joined by a line segment with its midpoint coloured in red, show that there are at least 1991 red points in the plane.
-/
theorem apmo_1991_p2 (points : Fin 997 → ℝ × ℝ) (hpoints : Function.Injective points) :
    (red_points points).card ≥ 1991 := by
    set_option maxHeartbeats 2000000 in
    set_option maxRecDepth 40000 in
    classical
    -- distance-squared functional on pairs
    set D : (Fin 997 × Fin 997) → ℝ :=
      fun p => ((points p.1).1 - (points p.2).1)^2 + ((points p.1).2 - (points p.2).2)^2 with hD
    -- the off-diagonal set of pairs
    set off : Finset (Fin 997 × Fin 997) :=
      (Finset.univ (α := Fin 997 × Fin 997)) \ (Finset.univ).image (fun i => (i, i)) with hoff
    -- membership in off ↔ distinct
    have hoff_mem : ∀ i j : Fin 997, (i, j) ∈ off ↔ i ≠ j := by
      intro i j
      rw [hoff, Finset.mem_sdiff]
      constructor
      · rintro ⟨_, h2⟩ rfl
        exact h2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · intro hij
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hcon
        rw [Finset.mem_image] at hcon
        obtain ⟨k, _, hk⟩ := hcon
        rw [Prod.mk.injEq] at hk
        exact hij (hk.1 ▸ hk.2.symm ▸ rfl)
    -- off is nonempty
    have hne : off.Nonempty := by
      refine ⟨(0, 1), ?_⟩
      rw [hoff_mem]
      exact Fin.ne_of_val_ne (by set_option maxRecDepth 10000 in norm_num)
    -- pick a maximizer
    obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ := Finset.exists_max_image off D hne
    have hab : a ≠ b := by
      rw [hoff_mem] at hab_mem; exact hab_mem
    -- membership helper for red_points
    have hred : ∀ i j : Fin 997, i ≠ j →
        midpoint ℝ (points i) (points j) ∈ red_points points := by
      intro i j hij
      set_option maxRecDepth 10000 in simp only [red_points, Finset.mem_image]
      exact ⟨(i, j), (hoff_mem i j).mpr hij, rfl⟩
    -- key max inequality: for any distinct i j, D (i,j) ≤ D (a,b)
    have hmax : ∀ i j : Fin 997, i ≠ j → D (i, j) ≤ D (a, b) := by
      intro i j hij
      exact hab_max (i, j) ((hoff_mem i j).mpr hij)
    -- source finsets
    set S1 : Finset (Bool × Fin 997) := (Finset.univ.erase a).image (Prod.mk false) with hS1
    set S2 : Finset (Bool × Fin 997) := ((Finset.univ.erase a).erase b).image (Prod.mk true) with hS2
    set S : Finset (Bool × Fin 997) := S1 ∪ S2 with hSdef
    -- the injection target function
    set ψ : Bool × Fin 997 → ℝ × ℝ :=
      fun p => bif p.1 then midpoint ℝ (points b) (points p.2)
                       else midpoint ℝ (points a) (points p.2) with hψ
    clear_value D off S1 S2 S ψ
    -- from equal midpoints, equal sums
    have hmidsum : ∀ x y z w : ℝ × ℝ, midpoint ℝ x y = midpoint ℝ z w → x + y = z + w := by
      intro x y z w hxy
      have h1 := midpoint_add_self ℝ x y
      rw [hxy, midpoint_add_self] at h1
      exact h1.symm
    -- geometric core (on clean reals): parallelogram with a max diagonal forces a degenerate vertex
    have geo : ∀ Ax Ay Bx By Qx Qy : ℝ,
        (Ax - (Bx + Qx - Ax))^2 + (Ay - (By + Qy - Ay))^2 ≤ (Ax - Bx)^2 + (Ay - By)^2 →
        (Bx - Qx)^2 + (By - Qy)^2 ≤ (Ax - Bx)^2 + (Ay - By)^2 →
        Qx = Ax ∧ Qy = Ay := by
      intro Ax Ay Bx By Qx Qy hi1 hi2
      refine ⟨?_, ?_⟩
      · have hz : (Qx - Ax)^2 = 0 := by
          nlinarith [hi1, hi2, sq_nonneg (Qx - Ax), sq_nonneg (Qy - Ay)]
        have := sq_eq_zero_iff.mp hz
        linarith [this]
      · have hz : (Qy - Ay)^2 = 0 := by
          nlinarith [hi1, hi2, sq_nonneg (Qx - Ax), sq_nonneg (Qy - Ay)]
        have := sq_eq_zero_iff.mp hz
        linarith [this]
    have hinjf : Function.Injective (Prod.mk false : Fin 997 → Bool × Fin 997) := by
      intro x y h; simpa using h
    have hinjt : Function.Injective (Prod.mk true : Fin 997 → Bool × Fin 997) := by
      intro x y h; simpa using h
    -- membership description of S
    have hSmem : ∀ p : Bool × Fin 997, p ∈ S →
        (p.1 = false ∧ p.2 ≠ a) ∨ (p.1 = true ∧ p.2 ≠ a ∧ p.2 ≠ b) := by
      intro p hp
      rw [hSdef, Finset.mem_union, hS1, hS2, Finset.mem_image, Finset.mem_image] at hp
      rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · left
        rw [Finset.mem_erase] at hx
        exact ⟨rfl, hx.1⟩
      · right
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        exact ⟨rfl, hx.2.1, hx.1⟩
    -- card of S
    have hcardS : S.card = 1991 := by
      have hdisj : Disjoint S1 S2 := by
        rw [hS1, hS2, Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_image] at hp1 hp2
        obtain ⟨x, _, rfl⟩ := hp1
        obtain ⟨y, _, hy⟩ := hp2
        simp only [Prod.mk.injEq] at hy
        exact Bool.noConfusion hy.1
      have hc1 : S1.card = 996 := by
        rw [hS1, Finset.card_image_of_injective _ hinjf,
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      have hc2 : S2.card = 995 := by
        have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [hS2, Finset.card_image_of_injective _ hinjt,
            Finset.card_erase_of_mem hbmem,
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      rw [hSdef, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    -- MapsTo: ψ maps S into red_points
    have hmaps : Set.MapsTo ψ (S : Set (Bool × Fin 997)) (red_points points : Set (ℝ × ℝ)) := by
      intro p hp
      rw [Finset.mem_coe] at hp
      rcases hSmem p hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have hpsi : ψ p = midpoint ℝ (points a) (points p.2) := by
          simp only [hψ, h1, cond_true, cond_false]
        rw [Finset.mem_coe, hpsi]
        exact hred a p.2 (fun h => h2 h.symm)
      · have hpsi : ψ p = midpoint ℝ (points b) (points p.2) := by
          simp only [hψ, h1, cond_true, cond_false]
        rw [Finset.mem_coe, hpsi]
        exact hred b p.2 (fun h => h3 h.symm)
    -- InjOn
    have hinjon : Set.InjOn ψ (S : Set (Bool × Fin 997)) := by
      intro p hp q hq hpq
      rw [Finset.mem_coe] at hp hq
      -- extract coordinate/midpoint data
      rcases hSmem p hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2, hp3⟩ <;>
        rcases hSmem q hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2, hq3⟩
      · -- both false
        have e : midpoint ℝ (points a) (points p.2) = midpoint ℝ (points a) (points q.2) := by
          simp only [hψ, hp1, hq1, cond_true, cond_false] at hpq; exact hpq
        have hsum : points a + points p.2 = points a + points q.2 := hmidsum _ _ _ _ e
        have : points p.2 = points q.2 := by
          have := add_left_cancel hsum; exact this
        have : p.2 = q.2 := hpoints this
        exact Prod.ext (hp1.trans hq1.symm) this
      · -- p false, q true : the geometric case
        exfalso
        have e : midpoint ℝ (points a) (points p.2) = midpoint ℝ (points b) (points q.2) := by
          simp only [hψ, hp1, hq1, cond_true, cond_false] at hpq; exact hpq
        have hsum : points a + points p.2 = points b + points q.2 := hmidsum _ _ _ _ e
        -- coordinates
        have h1 : (points a).1 + (points p.2).1 = (points b).1 + (points q.2).1 :=
          congrArg Prod.fst hsum
        have h2 : (points a).2 + (points p.2).2 = (points b).2 + (points q.2).2 :=
          congrArg Prod.snd hsum
        -- inequalities from maximality
        have hi1 : D (a, p.2) ≤ D (a, b) := hmax a p.2 (fun h => hp2 h.symm)
        have hi2 : D (b, q.2) ≤ D (a, b) := hmax b q.2 (fun h => hq3 h.symm)
        -- also q.2 ≠ a needed for the final contradiction; but we derive q = a contradiction
        have hqa : q.2 ≠ a := hq2
        simp only [hD] at hi1 hi2
        -- substitute p.2 coords using h1, h2 so the inequalities are in a,b,q only
        have hPx : (points p.2).1 = (points b).1 + (points q.2).1 - (points a).1 := by linarith
        have hPy : (points p.2).2 = (points b).2 + (points q.2).2 - (points a).2 := by linarith
        rw [hPx, hPy] at hi1
        -- from these, deduce points q.2 = points a, contradiction
        obtain ⟨e1, e2⟩ := geo (points a).1 (points a).2 (points b).1 (points b).2
          (points q.2).1 (points q.2).2 hi1 hi2
        exact hqa (hpoints (Prod.ext e1 e2))
      · -- p true, q false : symmetric geometric case
        exfalso
        have e : midpoint ℝ (points b) (points p.2) = midpoint ℝ (points a) (points q.2) := by
          simp only [hψ, hp1, hq1, cond_true, cond_false] at hpq; exact hpq
        have hsum : points a + points q.2 = points b + points p.2 := hmidsum _ _ _ _ e.symm
        have h1 : (points a).1 + (points q.2).1 = (points b).1 + (points p.2).1 :=
          congrArg Prod.fst hsum
        have h2 : (points a).2 + (points q.2).2 = (points b).2 + (points p.2).2 :=
          congrArg Prod.snd hsum
        have hi1 : D (a, q.2) ≤ D (a, b) := hmax a q.2 (fun h => hq2 h.symm)
        have hi2 : D (b, p.2) ≤ D (a, b) := hmax b p.2 (fun h => hp3 h.symm)
        have hpa : p.2 ≠ a := hp2
        simp only [hD] at hi1 hi2
        have hQx : (points q.2).1 = (points b).1 + (points p.2).1 - (points a).1 := by linarith
        have hQy : (points q.2).2 = (points b).2 + (points p.2).2 - (points a).2 := by linarith
        rw [hQx, hQy] at hi1
        obtain ⟨e1, e2⟩ := geo (points a).1 (points a).2 (points b).1 (points b).2
          (points p.2).1 (points p.2).2 hi1 hi2
        exact hpa (hpoints (Prod.ext e1 e2))
      · -- both true
        have e : midpoint ℝ (points b) (points p.2) = midpoint ℝ (points b) (points q.2) := by
          simp only [hψ, hp1, hq1, cond_true, cond_false] at hpq; exact hpq
        have hsum : points b + points p.2 = points b + points q.2 := hmidsum _ _ _ _ e
        have : points p.2 = points q.2 := add_left_cancel hsum
        have : p.2 = q.2 := hpoints this
        exact Prod.ext (hp1.trans hq1.symm) this
    -- conclude
    have hle : S.card ≤ (red_points points).card :=
      Finset.card_le_card_of_injOn ψ hmaps hinjon
    rw [hcardS] at hle
    exact hle
