/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

open Finset


/--
Determine the number of integral solutions of the equation $x_{1}+x_{2}+x_{3}+x_{4}=20$ that satisfy $1 \leq x_{1} \leq 6,0 \leq x_{2} \leq 7,4 \leq x_{3} \leq 8,2 \leq x_{4} \leq 6$.
-/
theorem brualdi_ch6_9 : {x : Fin 4 → ℕ | ∑ i, x i = 20 ∧ x 0 ∈ Icc 1 6 ∧ x 1 ∈ Icc 0 7 ∧
    x 2 ∈ Icc 4 8 ∧ x 3 ∈ Icc 2 6}.ncard = ((96) : ℕ ) := by
  have hset : {x : Fin 4 → ℕ | ∑ i, x i = 20 ∧ x 0 ∈ Icc 1 6 ∧ x 1 ∈ Icc 0 7 ∧
      x 2 ∈ Icc 4 8 ∧ x 3 ∈ Icc 2 6}
      = ↑((Finset.Icc (![1,0,4,2]) (![6,7,8,6]) : Finset (Fin 4 → ℕ)).filter
          (fun x => ∑ i, x i = 20)) := by
    ext x
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, mem_Icc]
    constructor
    · rintro ⟨hsum, h0, h1, h2, h3⟩
      refine ⟨⟨?_, ?_⟩, hsum⟩
      · intro i; fin_cases i <;> simp_all
      · intro i; fin_cases i <;> simp_all
    · rintro ⟨⟨hlo, hhi⟩, hsum⟩
      exact ⟨hsum, ⟨hlo 0, hhi 0⟩, ⟨hlo 1, hhi 1⟩, ⟨hlo 2, hhi 2⟩, ⟨hlo 3, hhi 3⟩⟩
  rw [hset, Set.ncard_coe_Finset]
  rfl
