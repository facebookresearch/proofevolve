/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

variable {α : Type*}

structure SDR {n : ℕ} (A : Fin n → Finset α) where
  toFun : Fin n → α
  mem_Ai : ∀ i, toFun i ∈ A i
  pairwise : ∀ i j, i ≠ j → toFun i ≠ toFun j

instance {n : ℕ} (A : Fin n → Finset α) : CoeFun (SDR A) (fun _ => Fin n → α) where
  coe s := s.toFun

noncomputable instance {n : ℕ} (A : Fin n → Finset α) : Fintype (SDR A) := by
  classical
  let Y := Finset.biUnion (@Finset.univ (Fin n) _) A
  if h : Nonempty (SDR A) then
    exact Fintype.ofSurjective (α := (Fin n → Y))
      (fun f ↦ if h1 : (∃(g : SDR A), ∀ i, f i = g i) then ⟨fun i => f i,
          fun i ↦ by have ⟨g, hg⟩ := h1; simp [hg, g.mem_Ai],
          fun i j hij ↦ by have ⟨g, hg⟩ := h1; simp [hg, g.pairwise i j hij]⟩
        else Classical.choice (α := (SDR A)) h) <| fun g ↦
          ⟨fun i => ⟨g i, by simp [Y]; use i; simp [g.mem_Ai]⟩, by
            simp; suffices ∃ (g' : SDR A), ∀ (i : Fin n), g.toFun i = g'.toFun i by simp [this]
            use g; simp⟩
  else exact fintypeOfNotInfinite (fun h1 ↦ by aesop)

abbrev A : Fin 6 → Finset ℕ := fun i ↦ match i with
  | 1 => {1, 2}
  | 2 => {2, 3}
  | 3 => {3, 4}
  | 4 => {4, 5}
  | 5 => {5, 6}
  | 6 => {6, 1}


/--
Let $\mathcal{A}=\left(A_{1}, A_{2}, A_{3}, A_{4}, A_{5}, A_{6}\right)$, where \[ \begin{aligned} & A_{1}=\{1,2\}, A_{2}=\{2,3\}, A_{3}=\{3,4\} \\ & A_{4}=\{4,5\}, A_{5}=\{5,6\}, A_{6}=\{6,1\} \end{aligned} \] Determine the number of different SDRs that $\mathcal{A}$ has.
-/
theorem brualdi_ch9_8 : Fintype.card (SDR A) = ((2) : ℕ ) := by
  have sdr_ext : ∀ (g h : SDR A), g.toFun = h.toFun → g = h := by
    intro g h H; cases g; cases h; simp_all
  let s1 : SDR A := ⟨![6, 1, 2, 3, 4, 5], by decide, by decide⟩
  let s2 : SDR A := ⟨![1, 2, 3, 4, 5, 6], by decide, by decide⟩
  have classify : ∀ (g : SDR A), g = s1 ∨ g = s2 := by
    intro g
    have m0 : g.toFun 0 = 6 ∨ g.toFun 0 = 1 := by
      have := g.mem_Ai 0; have h : A 0 = {6, 1} := rfl; rw [h] at this; simpa using this
    have m1 : g.toFun 1 = 1 ∨ g.toFun 1 = 2 := by
      have := g.mem_Ai 1; have h : A 1 = {1, 2} := rfl; rw [h] at this; simpa using this
    have m2 : g.toFun 2 = 2 ∨ g.toFun 2 = 3 := by
      have := g.mem_Ai 2; have h : A 2 = {2, 3} := rfl; rw [h] at this; simpa using this
    have m3 : g.toFun 3 = 3 ∨ g.toFun 3 = 4 := by
      have := g.mem_Ai 3; have h : A 3 = {3, 4} := rfl; rw [h] at this; simpa using this
    have m4 : g.toFun 4 = 4 ∨ g.toFun 4 = 5 := by
      have := g.mem_Ai 4; have h : A 4 = {4, 5} := rfl; rw [h] at this; simpa using this
    have m5 : g.toFun 5 = 5 ∨ g.toFun 5 = 6 := by
      have := g.mem_Ai 5; have h : A 5 = {5, 6} := rfl; rw [h] at this; simpa using this
    have d01 : g.toFun 0 ≠ g.toFun 1 := g.pairwise 0 1 (by decide)
    have d12 : g.toFun 1 ≠ g.toFun 2 := g.pairwise 1 2 (by decide)
    have d23 : g.toFun 2 ≠ g.toFun 3 := g.pairwise 2 3 (by decide)
    have d34 : g.toFun 3 ≠ g.toFun 4 := g.pairwise 3 4 (by decide)
    have d45 : g.toFun 4 ≠ g.toFun 5 := g.pairwise 4 5 (by decide)
    have d50 : g.toFun 5 ≠ g.toFun 0 := g.pairwise 5 0 (by decide)
    rcases m1 with h1 | h1
    · left
      apply sdr_ext
      have e0 : g.toFun 0 = 6 := by omega
      have e5 : g.toFun 5 = 5 := by omega
      have e4 : g.toFun 4 = 4 := by omega
      have e3 : g.toFun 3 = 3 := by omega
      have e2 : g.toFun 2 = 2 := by omega
      funext i
      fin_cases i <;> simp_all [s1]
    · right
      apply sdr_ext
      have e2 : g.toFun 2 = 3 := by omega
      have e3 : g.toFun 3 = 4 := by omega
      have e4 : g.toFun 4 = 5 := by omega
      have e5 : g.toFun 5 = 6 := by omega
      have e0 : g.toFun 0 = 1 := by omega
      funext i
      fin_cases i <;> simp_all [s2]
  have s1_ne_s2 : s1 ≠ s2 := by
    intro h
    have : s1.toFun 0 = s2.toFun 0 := by rw [h]
    simp [s1, s2] at this
  rw [← Nat.card_eq_fintype_card]
  rw [Nat.card_eq_two_iff]
  refine ⟨s1, s2, s1_ne_s2, ?_⟩
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact classify z
