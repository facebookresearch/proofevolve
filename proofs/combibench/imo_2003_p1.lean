/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

def S := Finset.Icc 1 1000000

/--
$S$ is the set $\{1, 2, 3, \dots ,1000000\}$. Show that for any subset $A$ of $S$ with $101$ elements we can find $100$ distinct elements $x_i$ of $S$, such that the sets $\{a + x_i \mid a \in A\}$ are all pairwise disjoint.
-/
theorem imo_2003_p1 (A : Finset S) (hA: A.card = 101):
    ∃ x : Function.Embedding (Fin 100) S,
    ∀ i j, i ≠ j → Disjoint { a.1 + (x i).1 | a ∈ A } { a.1 + (x j).1 | a ∈ A } := by
    classical
    set Aℤ : Finset ℤ := A.image (fun a => (a.1 : ℤ)) with hAℤ
    set Sℤ : Finset ℤ := Finset.Icc (1 : ℤ) 1000000 with hSℤ
    set D : Finset ℤ := (Aℤ ×ˢ Aℤ).image (fun p => p.2 - p.1) with hD
    have hAcard : Aℤ.card = 101 := by
      rw [hAℤ, Finset.card_image_of_injective]
      · exact hA
      · intro a b h; simp only at h; exact Subtype.ext (by exact_mod_cast h)
    have hDcard : D.card ≤ 10101 := by
      have hsub : D ⊆ insert 0 (Aℤ.offDiag.image (fun p => p.2 - p.1)) := by
        intro x hx
        rw [hD, Finset.mem_image] at hx
        obtain ⟨p, hp, hpx⟩ := hx
        rw [Finset.mem_product] at hp
        by_cases hpp : p.1 = p.2
        · rw [Finset.mem_insert]; left; rw [← hpx, hpp]; ring
        · rw [Finset.mem_insert]; right
          rw [Finset.mem_image]
          exact ⟨p, Finset.mem_offDiag.mpr ⟨hp.1, hp.2, fun h => hpp h⟩, hpx⟩
      calc D.card ≤ (insert 0 (Aℤ.offDiag.image (fun p => p.2 - p.1))).card :=
              Finset.card_le_card hsub
        _ ≤ (Aℤ.offDiag.image (fun p => p.2 - p.1)).card + 1 := Finset.card_insert_le _ _
        _ ≤ Aℤ.offDiag.card + 1 := by
              have := Finset.card_image_le (s := Aℤ.offDiag) (f := fun p => p.2 - p.1)
              omega
        _ = 101 * 101 - 101 + 1 := by rw [Finset.offDiag_card, hAcard]
        _ = 10101 := by norm_num
    -- Aℤ nonempty and 0 ∈ D
    have hAne : Aℤ.Nonempty := by rw [← Finset.card_pos, hAcard]; norm_num
    have h0D : (0 : ℤ) ∈ D := by
      obtain ⟨a, ha⟩ := hAne
      rw [hD, Finset.mem_image]
      exact ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩, by ring⟩
    have hScard : Sℤ.card = 1000000 := by
      rw [hSℤ]; simp [Int.card_Icc]
    have key : ∀ k : ℕ, k ≤ 100 → ∃ T : Finset ℤ, T ⊆ Sℤ ∧ T.card = k ∧
        (∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∀ a ∈ Aℤ, ∀ b ∈ Aℤ, s + a ≠ t + b) := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨∅, Finset.empty_subset _, rfl, by intro s hs; simp at hs⟩
      | succ n ih =>
          intro hn1
          have hn : n ≤ 100 := Nat.le_of_succ_le hn1
          obtain ⟨T, hTS, hTcard, hTinv⟩ := ih hn
          -- forbidden set
          set F : Finset ℤ := (T ×ˢ D).image (fun p => p.1 + p.2) with hF
          have hFcard : F.card ≤ 999999 := by
            calc F.card ≤ (T ×ˢ D).card := Finset.card_image_le
              _ = T.card * D.card := Finset.card_product _ _
              _ ≤ 99 * 10101 := by
                    apply Nat.mul_le_mul
                    · omega
                    · exact hDcard
              _ = 999999 := by norm_num
          -- T ⊆ F  (since 0 ∈ D)
          have hTF : T ⊆ F := by
            intro t ht
            rw [hF, Finset.mem_image]
            exact ⟨(t, 0), Finset.mem_product.mpr ⟨ht, h0D⟩, by ring⟩
          -- Sℤ \ F nonempty
          have hne : (Sℤ \ F).Nonempty := by
            rw [← Finset.card_pos]
            have hlt : F.card < Sℤ.card := by rw [hScard]; omega
            have hle : Sℤ.card - F.card ≤ (Sℤ \ F).card := Finset.le_card_sdiff F Sℤ
            omega
          obtain ⟨u, hu⟩ := hne
          rw [Finset.mem_sdiff] at hu
          obtain ⟨huS, huF⟩ := hu
          have huT : u ∉ T := fun h => huF (hTF h)
          refine ⟨insert u T, ?_, ?_, ?_⟩
          · exact Finset.insert_subset huS hTS
          · rw [Finset.card_insert_of_not_mem huT, hTcard]
          · intro s hs t ht hst a ha b hb hcontra
            rw [Finset.mem_insert] at hs ht
            rcases hs with rfl | hsT
            · rcases ht with rfl | htT
              · exact hst rfl
              · -- s = u, t ∈ T : u + a = t + b → u = t + (b - a) ∈ F
                apply huF
                rw [hF, Finset.mem_image]
                refine ⟨(t, b - a), Finset.mem_product.mpr ⟨htT, ?_⟩, by push_cast; linarith⟩
                rw [hD, Finset.mem_image]
                exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, by ring⟩
            · rcases ht with rfl | htT
              · -- s ∈ T, t = u : s + a = u + b → u = s + (a - b) ∈ F
                apply huF
                rw [hF, Finset.mem_image]
                refine ⟨(s, a - b), Finset.mem_product.mpr ⟨hsT, ?_⟩, by push_cast; linarith⟩
                rw [hD, Finset.mem_image]
                exact ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, by ring⟩
              · exact hTinv s hsT t htT hst a ha b hb hcontra
    obtain ⟨T, hTS, hTcard, hTinv⟩ := key 100 (le_refl _)
    -- membership helper: every element of T is in Sℤ, hence in 1..10^6
    have hmemS : ∀ t ∈ T, 1 ≤ t ∧ t ≤ 1000000 := by
      intro t ht
      have := hTS ht
      rw [hSℤ, Finset.mem_Icc] at this
      exact this
    -- order embedding Fin 100 ↪ ℤ into T
    set e : Fin 100 ↪o ℤ := T.orderEmbOfFin hTcard with he
    have hemem : ∀ i, e i ∈ T := by
      intro i; rw [he]; exact T.orderEmbOfFin_mem hTcard i
    -- build the embedding into ↥S
    refine ⟨⟨fun i => ⟨(e i).toNat, ?_⟩, ?_⟩, ?_⟩
    · -- (e i).toNat ∈ S
      obtain ⟨h1, h2⟩ := hmemS (e i) (hemem i)
      show (e i).toNat ∈ Finset.Icc 1 1000000
      rw [Finset.mem_Icc]
      constructor
      · omega
      · omega
    · -- injective
      intro i j hij
      simp only [Subtype.mk.injEq] at hij
      obtain ⟨hi1, _⟩ := hmemS (e i) (hemem i)
      obtain ⟨hj1, _⟩ := hmemS (e j) (hemem j)
      have : e i = e j := by omega
      exact e.injective this
    · -- disjointness
      intro i j hij
      rw [Set.disjoint_left]
      rintro n hn hn'
      simp only [Set.mem_setOf_eq, Function.Embedding.coeFn_mk] at hn hn'
      obtain ⟨a, ha, hae⟩ := hn
      obtain ⟨b, hb, hbe⟩ := hn'
      -- hae : a.1 + (e i).toNat = n, hbe : b.1 + (e j).toNat = n
      have heq : (a.1 : ℤ) + e i = (b.1 : ℤ) + e j := by
        obtain ⟨hi1, _⟩ := hmemS (e i) (hemem i)
        obtain ⟨hj1, _⟩ := hmemS (e j) (hemem j)
        have ci : ((e i).toNat : ℤ) = e i := Int.toNat_of_nonneg (by omega)
        have cj : ((e j).toNat : ℤ) = e j := Int.toNat_of_nonneg (by omega)
        have : (a.1 : ℤ) + (e i).toNat = (b.1 : ℤ) + (e j).toNat := by
          have := hae
          have := hbe
          push_cast
          omega
        rw [← ci, ← cj]; push_cast at this ⊢; omega
      -- e i ≠ e j
      have hne : e i ≠ e j := fun h => hij (e.injective h)
      -- membership of a.1, b.1 in Aℤ
      have haA : (a.1 : ℤ) ∈ Aℤ := by
        rw [hAℤ]; exact Finset.mem_image_of_mem _ ha
      have hbA : (b.1 : ℤ) ∈ Aℤ := by
        rw [hAℤ]; exact Finset.mem_image_of_mem _ hb
      -- apply invariant
      exact hTinv (e i) (hemem i) (e j) (hemem j) hne (a.1) haA (b.1) hbA (by linarith [heq])
