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
How many sets of three integers between 1 and 20 are possible if no two consecutive integers are to be in a set?
-/
theorem brualdi_ch2_11 :
    ((Icc (1 : ℕ) 20).powersetCard 3 |>.filter (fun S => ∀ a ∈ S, a - 1 ∉ S ∧ a + 1 ∉ S)).card =
    ((816) : ℕ ) := by
    set_option maxRecDepth 100000 in
    decide
