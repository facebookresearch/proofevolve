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
Show that if $n+1$ integers are chosen from the set ${1,2, \ldots, 2 n}$, then there are always two which differ by 1.
-/
theorem brualdi_ch3_4 (n : ℕ) (S : Finset ℕ) (elem_range : ∀ s ∈ S, (1 ≤ s ∧ s ≤ 2 * n))
    (card : S.card = n + 1) : ∃ s ∈ S, ∃ s' ∈ S, s = s' + 1 := by
  have hmaps : ∀ s ∈ S, (s + 1) / 2 ∈ Finset.Icc 1 n := by
    intro s hs
    obtain ⟨h1, h2⟩ := elem_range s hs
    rw [Finset.mem_Icc]
    omega
  have hcard : (Finset.Icc 1 n).card < S.card := by
    rw [Nat.card_Icc, card]
    omega
  obtain ⟨s, hs, s', hs', hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨s', hs', s, hs, by omega⟩
  · exact ⟨s, hs, s', hs', by omega⟩
