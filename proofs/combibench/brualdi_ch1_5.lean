/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

structure Domino (n k : ℕ) where
  carrier : Finset (Fin n × Fin (2 * k))
  card : carrier.card = 2
  -- the two positions of the domino
  position : ∀ i ∈ carrier, ∀ j ∈ carrier, i ≠ j →
    -- i and j are on the same row and (i is left to j or j is left to i)
    (i.1.val = j.1.val ∧ (i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val)) ∨ -- or
    -- i and j are on the same column and (i is above j or j is above i)
    (i.2.val = j.2.val ∧ (i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val))

noncomputable instance {n k} : Fintype (Domino n k) :=
  Fintype.ofInjective Domino.carrier <| by
    rintro ⟨carrier, _⟩ ⟨carrier', _⟩ (rfl : carrier = carrier')
    rfl

structure PerfectCover (n k : ℕ) where
  -- the collections of tiles, each tile is a domino
  d_set : Finset (Domino n k)
  d_card : d_set.card = n * k
  -- every position on the board is covered by some dominos
  covers : ∀ i : Fin n × Fin (2 * k), ∃ d ∈ d_set, i ∈ d.carrier

noncomputable instance {n k} : Fintype (PerfectCover n k) :=
  Fintype.ofInjective PerfectCover.d_set <| by
    rintro ⟨d, _⟩ ⟨d', _⟩ (rfl : d = d')
    rfl


/--
Find the number of different perfect covers of a 3-by-4 chessboard by dominoes.
-/
theorem brualdi_ch1_5 : Fintype.card (PerfectCover 3 2) = ((11) : ℕ ) := by
    set_option maxHeartbeats 40000000 in
    set_option maxRecDepth 1000000 in
    refine (Fintype.card_congr (?e : PerfectCover 3 2 ≃ {ds : Finset (Domino 3 2) // ds.card = 6 ∧
        ∀ i : Fin 3 × Fin (2 * 2), ∃ d ∈ ds, i ∈ d.carrier})).trans ?_
    · exact ⟨fun p => ⟨p.d_set, p.d_card, p.covers⟩, fun s => ⟨s.1, s.2.1, s.2.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    · letI edom : Domino 3 2 ≃ {c : Finset (Fin 3 × Fin (2 * 2)) // c.card = 2 ∧ ∀ i ∈ c, ∀ j ∈ c, i ≠ j →
          (i.1.val = j.1.val ∧ (i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val)) ∨
          (i.2.val = j.2.val ∧ (i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val))} :=
        ⟨fun d => ⟨d.carrier, d.card, d.position⟩, fun c => ⟨c.1, c.2.1, c.2.2⟩, fun _ => rfl, fun _ => rfl⟩
      letI : DecidableEq (Domino 3 2) := edom.injective.decidableEq
      letI : Fintype (Domino 3 2) := Fintype.ofEquiv _ edom.symm
      rw [Fintype.card_subtype]
      have hfe : (Finset.univ.filter (fun ds : Finset (Domino 3 2) => ds.card = 6 ∧
            ∀ i : Fin 3 × Fin (2 * 2), ∃ d ∈ ds, i ∈ d.carrier))
          = (Finset.univ.powersetCard 6).filter
            (fun ds => ∀ i : Fin 3 × Fin (2 * 2), ∃ d ∈ ds, i ∈ d.carrier) := by
        ext ds
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and,
          Finset.subset_univ]
      rw [hfe]
      decide +kernel
