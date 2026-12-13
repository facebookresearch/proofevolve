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
Use the pigeonhole principle to prove that a graph of order n ≥ 2 always has two vertices of the same degree.
-/
theorem brualdi_ch11_5 (n : ℕ) (h_n: n ≥ 2) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ v1 v2, v1 ≠ v2 ∧ G.degree v1 = G.degree v2 := by
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hdeglt : ∀ v : Fin n, G.degree v < n := by
      intro v
      have h := G.degree_lt_card_verts v
      rw [hcard] at h
      exact h
    by_contra hcon
    push_neg at hcon
    set f : Fin n → Fin n := fun v => ⟨G.degree v, hdeglt v⟩ with hf
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hd : G.degree a = G.degree b := by
        have := congrArg (Fin.val) hab
        simpa [hf] using this
      exact hcon a b hne hd
    have hsurj : Function.Surjective f := by
      have : Finite (Fin n) := inferInstance
      exact Finite.surjective_of_injective hinj
    obtain ⟨a, ha⟩ := hsurj ⟨0, by omega⟩
    obtain ⟨b, hb⟩ := hsurj ⟨n-1, by omega⟩
    have hda : G.degree a = 0 := by
      have := congrArg Fin.val ha
      simpa [hf] using this
    have hdb : G.degree b = n - 1 := by
      have := congrArg Fin.val hb
      simpa [hf] using this
    have hab_ne : a ≠ b := by
      intro h
      rw [h] at hda
      rw [hda] at hdb
      omega
    have hc1 : (G.neighborFinset b).card = n - 1 := by
      rw [G.card_neighborFinset_eq_degree, hdb]
    have hc2 : (Finset.univ.erase b).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, hcard]
    have hsub : G.neighborFinset b ⊆ Finset.univ.erase b := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ x⟩
      intro hxb
      rw [hxb] at hx
      exact G.notMem_neighborFinset_self b hx
    have heq : G.neighborFinset b = Finset.univ.erase b := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hc1, hc2]
    have hmem : a ∈ G.neighborFinset b := by
      rw [heq, Finset.mem_erase]
      exact ⟨hab_ne, Finset.mem_univ a⟩
    have hadj : G.Adj b a := (G.mem_neighborFinset b a).mp hmem
    have hpos : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨b, hadj.symm⟩
    omega
