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

/-
101 stones are arranged in a circle, numbered 1 through 101 in order (so that stone 1 is next to stone 101). Each stone is painted either red, white, or blue. Initially, stone 101 is the only blue stone. Among the remaining stones, even-numbered stones are red, and odd-numbered stones are white.

We perform a sequence of modifications to the coloring, where in each step, we may choose a stone and repaint it a different color, as long as we ensure that no two adjacent stones are ever the same color. Prove that it is not possible to eventually reach a state where again stone 101 is the only blue stone, but among the remaining stones, all even-numbered stones are white and all odd-numbered stones are red."
-/
open Relation

inductive Color
| red
| white
| blue
deriving DecidableEq

def Coloring := Fin 101 → Color

-- a coloring is valid if no adjacent stones have the same color
def Coloring.Valid (coloring : Coloring) :=
  ∀ i : Fin 101, coloring i ≠ coloring (i+1)

-- the initial coloring, we swap even / odd from the problem statement because we use 0-based indexing
def Coloring.initial : Coloring := fun i ↦
  if i = 100 then .blue else if i % 2 = 1 then .red else .white
-- the final coloring is the same but with white & red swapped
def Coloring.final : Coloring := fun i ↦
  if i = 100 then .blue else if i % 2 = 1 then .white else .red

-- `c2` can be obtained with a single step from `c1`
def Coloring.Step (c1 c2 : Coloring) : Prop :=
  ∃ i : Fin 101, c2.Valid ∧ ∀ j, j ≠ i ↔ c1 j = c2 j

-- The main problem: the final coloring is not reachable, that is, the edge (initial, final)
-- is not in the transitive closure.
theorem PBBasic016 : ¬ ReflTransGen Coloring.Step .initial .final := by
    let edgeVal : Color → Color → ℤ := fun a b =>
      match a, b with
      | .red, .white => 1
      | .white, .blue => 1
      | .blue, .red => 1
      | .white, .red => -1
      | .blue, .white => -1
      | .red, .blue => -1
      | _, _ => 0
    let S : Coloring → ℤ := fun c => ∑ i : Fin 101, edgeVal (c i) (c (i+1))
    -- Fin 101 index facts
    have hone : (1 : Fin 101) ≠ 0 := by decide
    have hsucc_ne : ∀ i : Fin 101, i + 1 ≠ i := by
      intro i h
      apply hone
      have h2 : i + 1 = i + 0 := by rw [add_zero]; exact h
      exact add_left_cancel h2
    have hsub_add : ∀ i : Fin 101, (i - 1) + 1 = i := by
      intro i; rw [sub_add_cancel]
    have hsub_ne : ∀ i : Fin 101, i - 1 ≠ i := by
      intro i h
      apply hsucc_ne (i - 1)
      rw [hsub_add]; exact h.symm
    -- pointwise edge-value invariance under one recolor (uses validity of both colorings)
    have hlocal : ∀ a x y b : Color, a ≠ x → x ≠ b → a ≠ y → y ≠ b → x ≠ y →
        edgeVal a y + edgeVal y b = edgeVal a x + edgeVal x b := by
      intro a x y b
      cases a <;> cases x <;> cases y <;> cases b <;> decide
    -- single-step invariance
    have hstep : ∀ c1 c2 : Coloring, Coloring.Valid c1 → Coloring.Step c1 c2 → S c2 = S c1 := by
      intro c1 c2 hv1 hst
      obtain ⟨i, hv2, hj⟩ := hst
      -- agreement off i
      have hagree : ∀ j : Fin 101, j ≠ i → c1 j = c2 j := fun j hji => (hj j).mp hji
      -- c1 i ≠ c2 i
      have hne_i : c1 i ≠ c2 i := by
        intro heq
        exact absurd ((hj i).mpr heq) (by simp)
      -- neighbors agree
      have hbne : i + 1 ≠ i := hsucc_ne i
      have hb_eq : c1 (i+1) = c2 (i+1) := hagree (i+1) hbne
      have hane : i - 1 ≠ i := hsub_ne i
      have ha_eq : c1 (i-1) = c2 (i-1) := hagree (i-1) hane
      -- validity facts
      have ha_x : c1 (i-1) ≠ c1 i := by
        have := hv1 (i-1); rw [hsub_add] at this; exact this
      have hx_b : c1 i ≠ c1 (i+1) := hv1 i
      have ha_y : c2 (i-1) ≠ c2 i := by
        have := hv2 (i-1); rw [hsub_add] at this; exact this
      have hy_b : c2 i ≠ c2 (i+1) := hv2 i
      -- the difference sum
      let f : Fin 101 → ℤ := fun j => edgeVal (c2 j) (c2 (j+1)) - edgeVal (c1 j) (c1 (j+1))
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin 101)), j ∉ ({i, i - 1} : Finset (Fin 101)) → f j = 0 := by
        intro j _ hnotin
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotin
        obtain ⟨hji, hji1⟩ := hnotin
        have e1 : c1 j = c2 j := hagree j hji
        have e2 : c1 (j+1) = c2 (j+1) := by
          apply hagree
          intro h
          apply hji1
          -- j + 1 = i → j = i - 1
          have : j = i - 1 := by
            have := congrArg (· - 1) h
            simpa using this
          exact this
        simp only [f, e1, e2, sub_self]
      have hsplit : ∑ j : Fin 101, f j = ∑ j ∈ ({i, i-1} : Finset (Fin 101)), f j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j hj1 hj2
        exact hzero j hj1 hj2
      have hpair : ∑ j ∈ ({i, i-1} : Finset (Fin 101)), f j = f i + f (i-1) := by
        rw [Finset.sum_pair (by exact fun h => hane h.symm)]
      -- compute f i and f (i-1) explicitly
      have hfi : f i = edgeVal (c2 i) (c1 (i+1)) - edgeVal (c1 i) (c1 (i+1)) := by
        simp only [f]
        rw [← hb_eq]
      have hfi1 : f (i-1) = edgeVal (c1 (i-1)) (c2 i) - edgeVal (c1 (i-1)) (c1 i) := by
        simp only [f]
        rw [hsub_add, ← ha_eq]
      -- constraints for hlocal
      have ha_y' : c1 (i-1) ≠ c2 i := by rw [ha_eq]; exact ha_y
      have hy_b' : c2 i ≠ c1 (i+1) := by rw [hb_eq]; exact hy_b
      have hkey : f i + f (i-1) = 0 := by
        rw [hfi, hfi1]
        have hL := hlocal (c1 (i-1)) (c1 i) (c2 i) (c1 (i+1)) ha_x hx_b ha_y' hy_b' hne_i
        linarith
      -- final assembly
      have hSdiff : S c2 - S c1 = ∑ j : Fin 101, f j := by
        simp only [S, f, Finset.sum_sub_distrib]
      have : S c2 - S c1 = 0 := by
        rw [hSdiff, hsplit, hpair, hkey]
      linarith
    -- initial is a valid coloring
    have hvInit : Coloring.Valid Coloring.initial := by
      unfold Coloring.Valid
      set_option maxRecDepth 4000 in decide
    -- S is invariant along any reachable chain from initial
    have hchain : ∀ c : Coloring, ReflTransGen Coloring.Step Coloring.initial c →
        Coloring.Valid c ∧ S c = S Coloring.initial := by
      intro c hc
      induction hc with
      | refl => exact ⟨hvInit, rfl⟩
      | tail hab hbc ih =>
          obtain ⟨i, hv2, _⟩ := id hbc
          refine ⟨hv2, ?_⟩
          have := hstep _ _ ih.1 hbc
          rw [this, ih.2]
    -- endpoint values of the invariant
    have hInit : S Coloring.initial = -3 := by
      set_option maxRecDepth 4000 in decide
    have hFinal : S Coloring.final = 3 := by
      set_option maxRecDepth 4000 in decide
    -- conclude
    intro h
    have hEq : S Coloring.final = S Coloring.initial := (hchain _ h).2
    rw [hInit, hFinal] at hEq
    exact absurd hEq (by decide)
