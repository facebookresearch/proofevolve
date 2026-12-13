/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

open MeasureTheory ProbabilityTheory ENNReal


/--
There are 10 red marbles, 6 green marbles, and 4 blue marbles in a box. What is the probability of picking the next red marble?
-/
theorem hackmath_5 : uniformOn (Ω := (Fin 20)) ⊤ {i | i.1 < 10} = ((1 / 2) : ENNReal ) := by
  rw [Set.top_eq_univ, uniformOn_univ]
  simp only [Fintype.card_fin]
  have hset : {i : Fin 20 | i.1 < 10} = ↑(Finset.filter (fun i : Fin 20 => i.1 < 10) Finset.univ) := by
    ext i
    simp
  rw [hset, Measure.count_apply_finset]
  have hcard : (Finset.filter (fun i : Fin 20 => i.1 < 10) Finset.univ).card = 10 := by decide
  rw [hcard]
  rw [show ((10 : ℕ) : ENNReal) = 10 by norm_num, show ((20 : ℕ) : ENNReal) = 20 by norm_num]
  rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
