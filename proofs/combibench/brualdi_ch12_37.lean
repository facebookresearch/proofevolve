/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

open SimpleGraph BigOperators Classical

variable (n : ℕ) {V : Type*} (G : SimpleGraph V)

def SimpleGraph.IsDominatingSet (D : Set V) : Prop :=
  ∀ v : V, ¬ (v ∈ D) →  ∃ u ∈ D, G.Adj u v

lemma IsDominatingSet.univ : G.IsDominatingSet Set.univ := by simp [IsDominatingSet]

noncomputable def SimpleGraph.eDominationNum : ℕ∞ := iInf (fun s ↦ if
  (G.IsDominatingSet s) then s.card else ⊤ : (Finset V) → ℕ∞)

noncomputable def SimpleGraph.dominationNum : ℕ := G.eDominationNum.toNat

abbrev Q_3 := (pathGraph 2) □ (pathGraph 2) □ (pathGraph 2)


/--
Determine the domination number of the graph $Q_{3}$ of vertices and edges of a three-dimensional cube.
-/
theorem brualdi_ch12_37 : Q_3.dominationNum = ((2) : ℕ ):= by
    have key : ∀ (s : Finset ((Fin 2 × Fin 2) × Fin 2)),
        Q_3.IsDominatingSet (↑s : Set ((Fin 2 × Fin 2) × Fin 2)) → 2 ≤ s.card := by
      intro s hdom
      by_contra h
      push_neg at h
      interval_cases hc : s.card
      · rw [Finset.card_eq_zero] at hc
        subst hc
        obtain ⟨u, hu, _⟩ := hdom ((0,0),0) (by simp)
        simp at hu
      · rw [Finset.card_eq_one] at hc
        obtain ⟨x, hx⟩ := hc
        subst hx
        obtain ⟨⟨a, b⟩, c⟩ := x
        refine absurd (hdom ((a + 1, b + 1), c + 1) ?_) ?_
        · simp only [Finset.coe_singleton, Set.mem_singleton_iff, Prod.mk.injEq, not_and]
          intro h1 h2
          exfalso
          fin_cases a <;> simp_all
        · rintro ⟨u, hu, hadj⟩
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu
          subst hu
          rw [SimpleGraph.boxProd_adj, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
              SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> omega
    have hval : Q_3.eDominationNum = (2 : ℕ∞) := by
      apply le_antisymm
      · -- upper bound: exhibit a dominating set of card 2
        unfold SimpleGraph.eDominationNum
        have hdom : Q_3.IsDominatingSet (↑({((0,0),0), ((1,1),1)} : Finset ((Fin 2 × Fin 2) × Fin 2)) : Set ((Fin 2 × Fin 2) × Fin 2)) := by
          intro v hv
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          push_neg at hv
          obtain ⟨h1, h2⟩ := hv
          fin_cases v <;>
            first
            | (exfalso; apply h1; rfl)
            | (exfalso; apply h2; rfl)
            | (refine ⟨((0,0),0), ?_, ?_⟩
               · simp
               · simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]; decide)
            | (refine ⟨((1,1),1), ?_, ?_⟩
               · simp
               · simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]; decide)
        have hcard : ({((0,0),0), ((1,1),1)} : Finset ((Fin 2 × Fin 2) × Fin 2)).card = 2 := by decide
        calc iInf (fun s ↦ if (Q_3.IsDominatingSet s) then (s.card : ℕ∞) else ⊤ : (Finset ((Fin 2 × Fin 2) × Fin 2)) → ℕ∞)
            ≤ (if (Q_3.IsDominatingSet (↑({((0,0),0), ((1,1),1)} : Finset ((Fin 2 × Fin 2) × Fin 2)) : Set ((Fin 2 × Fin 2) × Fin 2))) then ((({((0,0),0), ((1,1),1)} : Finset ((Fin 2 × Fin 2) × Fin 2)).card : ℕ∞)) else ⊤) := iInf_le _ _
          _ = 2 := by rw [if_pos hdom, hcard]; rfl
      · -- lower bound
        unfold SimpleGraph.eDominationNum
        apply le_iInf
        intro s
        by_cases hs : Q_3.IsDominatingSet (↑s : Set ((Fin 2 × Fin 2) × Fin 2))
        · rw [if_pos hs]
          have := key s hs
          exact_mod_cast this
        · rw [if_neg hs]
          exact le_top
    unfold SimpleGraph.dominationNum
    rw [hval]
    rfl
