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
Prove that $D_{n}$ is an even number if and only if $n$ is an odd number.
-/
theorem brualdi_ch6_21 (n : ℕ) : Even (numDerangements n) ↔ Odd n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih0 ih1 =>
      rw [numDerangements_add_two, Nat.even_mul, Nat.even_add,
        Nat.even_iff, Nat.even_iff, Nat.even_iff, Nat.odd_iff]
      rw [Nat.even_iff, Nat.odd_iff] at ih0 ih1
      omega
