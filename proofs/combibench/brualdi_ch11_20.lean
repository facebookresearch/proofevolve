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
Prove that a graph of order n with at least `(n-1)(n-2)/2 + 1` edges must be connected.
-/
theorem brualdi_ch11_20 {V : Type*} [Fintype V] (n : ℕ) (hn : n ≥ 1) (hV : Fintype.card V = n)
    (G : SimpleGraph V) (h : (n - 1) * (n - 2) / 2 + 1 ≤ (SimpleGraph.edgeSet G).ncard) :
    G.Connected := by
    classical
    -- V is nonempty since n ≥ 1
    have hVne : Nonempty V := by
      rw [← Fintype.card_pos_iff]; omega
    -- contrapositive
    by_contra hnc
    -- pick a vertex
    obtain ⟨v⟩ := hVne
    -- component of v as a Finset
    set S : Finset V := Finset.univ.filter (fun w => G.Reachable v w) with hS
    have hvS : v ∈ S := by simp [hS]
    -- S is not all of V (else connected)
    have hSne_univ : S ≠ Finset.univ := by
      intro hSU
      apply hnc
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨v, fun w => ?_⟩
      have : w ∈ S := by rw [hSU]; exact Finset.mem_univ w
      rw [hS, Finset.mem_filter] at this
      exact this.2
    -- membership in S iff reachable from v
    have hmemS : ∀ w, w ∈ S ↔ G.Reachable v w := by
      intro w; simp [hS]
    have hsub : G.edgeFinset ⊆ S.sym2 ∪ Sᶜ.sym2 := by
      intro e he
      induction e with
      | h x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hxy : G.Reachable x y := he.reachable
        by_cases hx : x ∈ S
        · have hy : y ∈ S := by
            rw [hmemS] at hx ⊢
            exact hx.trans hxy
          exact Finset.mem_union_left _ (Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩)
        · have hy : y ∉ S := by
            intro hy'
            apply hx
            rw [hmemS] at hy' ⊢
            exact hy'.trans hxy.symm
          refine Finset.mem_union_right _ (Finset.mk_mem_sym2_iff.mpr ⟨?_, ?_⟩)
          · exact Finset.mem_compl.mpr hx
          · exact Finset.mem_compl.mpr hy
    -- helper: filtered-nondiag sym2 count
    have hcard_sym2 : ∀ (T : Finset V), (T.sym2.filter (fun z => ¬ z.IsDiag)).card = T.card.choose 2 := by
      intro T
      rw [Finset.sym2_eq_image, Sym2.filter_image_mk_not_isDiag, Sym2.card_image_offDiag]
    -- edges are non-diagonal
    have hnondiag : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag := by
      intro e he
      exact G.not_isDiag_of_mem_edgeFinset he
    -- so edgeFinset ⊆ (filtered nondiag) unions
    have hsub2 : G.edgeFinset ⊆ (S.sym2.filter (fun z => ¬ z.IsDiag)) ∪ (Sᶜ.sym2.filter (fun z => ¬ z.IsDiag)) := by
      intro e he
      have hnd : ¬ e.IsDiag := hnondiag e he
      have hu := hsub he
      rw [Finset.mem_union] at hu ⊢
      cases hu with
      | inl h => exact Or.inl (Finset.mem_filter.mpr ⟨h, hnd⟩)
      | inr h => exact Or.inr (Finset.mem_filter.mpr ⟨h, hnd⟩)
    -- cardinality bound
    have hcard_le : G.edgeFinset.card ≤ S.card.choose 2 + Sᶜ.card.choose 2 := by
      calc G.edgeFinset.card
          ≤ ((S.sym2.filter (fun z => ¬ z.IsDiag)) ∪ (Sᶜ.sym2.filter (fun z => ¬ z.IsDiag))).card :=
            Finset.card_le_card hsub2
        _ ≤ (S.sym2.filter (fun z => ¬ z.IsDiag)).card + (Sᶜ.sym2.filter (fun z => ¬ z.IsDiag)).card :=
            Finset.card_union_le _ _
        _ = S.card.choose 2 + Sᶜ.card.choose 2 := by rw [hcard_sym2, hcard_sym2]
    -- now cardinalities of S, Sᶜ
    have hab : S.card + Sᶜ.card = n := by
      have := Finset.card_add_card_compl S
      rw [hV] at this
      omega
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hvS⟩
    have hScpos : 1 ≤ Sᶜ.card := by
      rw [Finset.card_compl]
      have : S.card < Fintype.card V := by
        rw [Finset.card_lt_iff_ne_univ]; exact hSne_univ
      omega
    -- pure nat combinatorial inequality
    have hchoose_helper : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a.choose 2 + b.choose 2 ≤ (a + b - 1).choose 2 := by
      intro a b haa hbb
      have key : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := by
        intro m
        rw [Nat.choose_two_right]
        obtain ⟨k, hk⟩ := Nat.even_mul_pred_self m
        rw [hk]; omega
      have e1 := key a
      have e2 := key b
      have e3 := key (a + b - 1)
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hab' : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
      have hle2 : 2 * ((a'+1).choose 2 + (b'+1).choose 2) ≤ 2 * (a' + 1 + (b' + 1) - 1).choose 2 := by
        rw [Nat.mul_add, e1, e2, e3, hab']
        simp only [Nat.add_sub_cancel]
        nlinarith [a', b']
      omega
    have hchoose : S.card.choose 2 + Sᶜ.card.choose 2 ≤ (n-1).choose 2 := by
      have := hchoose_helper S.card Sᶜ.card hSpos hScpos
      rw [hab] at this
      exact this
    -- ncard = card
    have hncard : (SimpleGraph.edgeSet G).ncard = G.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card']
    -- final contradiction
    have hid : (n-1).choose 2 = (n-1)*(n-2)/2 := by
      rw [Nat.choose_two_right]
      congr 2
    rw [hncard] at h
    omega
