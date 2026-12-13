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
How many different ways can three people divide seven pears and five apples?
-/
theorem hackmath_10 (sols : Finset (Fin 3 → (ℕ × ℕ)))
    (h_sols : ∀ f, f ∈ sols ↔ (∑ i, (f i).1 = 7 ∧ ∑ i, (f i).2 = 5)) :
    sols.card = ((756) : ℕ ) := by
    classical
    -- Pear distributions among 3 people summing to 7
    set P : Finset (Fin 3 → ℕ) :=
      (Fintype.piFinset (fun _ : Fin 3 => Finset.range 8)).filter (fun g => ∑ i, g i = 7) with hP
    -- Apple distributions among 3 people summing to 5
    set A : Finset (Fin 3 → ℕ) :=
      (Fintype.piFinset (fun _ : Fin 3 => Finset.range 6)).filter (fun g => ∑ i, g i = 5) with hA
    have hPcard : P.card = 36 := by rw [hP]; decide
    have hAcard : A.card = 21 := by rw [hA]; decide
    -- bijection sols ≃ P ×ˢ A
    have hbij : sols.card = (P ×ˢ A).card := by
      apply Finset.card_bij (fun f _ => ((fun i => (f i).1), (fun i => (f i).2)))
      · intro f hf
        rw [h_sols] at hf
        obtain ⟨hp, ha⟩ := hf
        rw [Finset.mem_product]
        constructor
        · rw [hP, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨?_, hp⟩
          intro i
          rw [Finset.mem_range]
          calc (f i).1 ≤ ∑ j, (f j).1 := Finset.single_le_sum (f := fun j => (f j).1) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
            _ = 7 := hp
            _ < 8 := by norm_num
        · rw [hA, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨?_, ha⟩
          intro i
          rw [Finset.mem_range]
          calc (f i).2 ≤ ∑ j, (f j).2 := Finset.single_le_sum (f := fun j => (f j).2) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
            _ = 5 := ha
            _ < 6 := by norm_num
      · intro f1 hf1 f2 hf2 heq
        funext i
        have h1 := congrArg (fun p => p.1 i) heq
        have h2 := congrArg (fun p => p.2 i) heq
        simp only at h1 h2
        exact Prod.ext h1 h2
      · intro pr hpr
        rw [Finset.mem_product] at hpr
        obtain ⟨hp1, hp2⟩ := hpr
        rw [hP, Finset.mem_filter, Fintype.mem_piFinset] at hp1
        rw [hA, Finset.mem_filter, Fintype.mem_piFinset] at hp2
        refine ⟨fun i => (pr.1 i, pr.2 i), ?_, ?_⟩
        · rw [h_sols]
          exact ⟨hp1.2, hp2.2⟩
        · ext i <;> simp
    rw [hbij, Finset.card_product, hPcard, hAcard]
