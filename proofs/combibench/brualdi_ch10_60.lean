/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

structure LatinSquare (n : ℕ) where
  carrier : Matrix (Fin n) (Fin n) (ZMod n)
  pairwise_1 : ∀ i j1 j2, j1 ≠ j2 → carrier i j1 ≠ carrier i j2
  pairwise_2 : ∀ j i1 i2, i1 ≠ i2 → carrier i1 j ≠ carrier i2 j

def IsIdempotent {n : ℕ} (L : LatinSquare n) : Prop :=
  ∀ i, L.carrier i i = i

/--
Prove that a symmetric, idempotent Latin square has odd order.
-/
theorem brualdi_ch10_60 {n : ℕ} (hn : n > 0) (L : LatinSquare n) :
    IsIdempotent L ∧ L.1.IsSymm → Odd n := by
    rintro ⟨hidem, hsymm⟩
    haveI : NeZero n := ⟨by omega⟩
    have hsy : ∀ i j, L.carrier i j = L.carrier j i := by
      intro i j
      exact (Matrix.IsSymm.apply hsymm i j).symm
    have hswap : ∀ p : {p : Fin n × Fin n // L.carrier p.1 p.2 = 0},
        L.carrier p.1.2 p.1.1 = 0 := by
      intro p
      rw [← hsy p.1.1 p.1.2]
      exact p.2
    have hdiag0 : L.carrier 0 0 = 0 := by
      have := hidem 0
      rw [this]
      simp
    let f : Function.End {p : Fin n × Fin n // L.carrier p.1 p.2 = 0} :=
      fun p => ⟨(p.1.2, p.1.1), hswap p⟩
    have hff : f ^ (2 ^ 1) = 1 := by
      funext p
      rfl
    have key : Fintype.card {p : Fin n × Fin n // L.carrier p.1 p.2 = 0}
        ≡ Fintype.card f.fixedPoints [MOD 2] :=
      Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hff
    have hfix : Fintype.card f.fixedPoints = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨⟨(0, 0), hdiag0⟩, ?_⟩, ?_⟩
      · show f ⟨(0,0), hdiag0⟩ = ⟨(0,0), hdiag0⟩
        rfl
      · rintro ⟨⟨p, hp⟩, hfp⟩
        have hfp' : f ⟨p, hp⟩ = ⟨p, hp⟩ := hfp
        have hpeq : p.2 = p.1 := by
          have := congrArg (fun x => x.1) hfp'
          simp only [f] at this
          exact congrArg Prod.fst this
        -- now p.1 = p.2 =: i, and L.carrier p.1 p.1 = 0, idempotency gives i = 0
        have hii : L.carrier p.1 p.1 = 0 := by
          rw [hpeq] at hp
          convert hp using 2
        have hcast : ((p.1 : ZMod n)) = 0 := by
          rw [← hidem p.1]; exact hii
        have hp1 : p.1 = 0 := by
          have hdvd : n ∣ (p.1 : ℕ) := by
            rw [← ZMod.natCast_eq_zero_iff]
            exact hcast
          have hlt : (p.1 : ℕ) < n := p.1.isLt
          have : (p.1 : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          exact Fin.ext this
        have hp2 : p.2 = 0 := by rw [hpeq, hp1]
        apply Subtype.ext
        apply Subtype.ext
        show p = (0, 0)
        exact Prod.ext hp1 hp2
    -- each row's value map is bijective
    have hrowbij : ∀ i, Function.Bijective (fun j => L.carrier i j) := by
      intro i
      rw [Fintype.bijective_iff_injective_and_card]
      constructor
      · intro j1 j2 h
        by_contra hne
        exact L.pairwise_1 i j1 j2 hne h
      · rw [ZMod.card]
        exact (Fintype.card_fin n)
    -- unique column with 0 in each row
    have hcol : ∀ i, ∃! j, L.carrier i j = 0 := by
      intro i
      obtain ⟨j, hj⟩ := (hrowbij i).surjective 0
      refine ⟨j, hj, ?_⟩
      intro j' hj'
      exact (hrowbij i).injective (hj'.trans hj.symm)
    -- projection to first coordinate is bijective
    have hcardS : Fintype.card {p : Fin n × Fin n // L.carrier p.1 p.2 = 0} = n := by
      have hbij : Function.Bijective
          (fun p : {p : Fin n × Fin n // L.carrier p.1 p.2 = 0} => p.1.1) := by
        constructor
        · rintro ⟨⟨i1, j1⟩, h1⟩ ⟨⟨i2, j2⟩, h2⟩ heq
          simp only at heq
          subst heq
          -- same row i1, both have 0, so j1 = j2 by uniqueness
          obtain ⟨j, hj, hju⟩ := hcol i1
          have e1 := hju j1 h1
          have e2 := hju j2 h2
          have hj12 : j1 = j2 := by rw [e1, e2]
          subst hj12
          rfl
        · intro i
          obtain ⟨j, hj, _⟩ := hcol i
          exact ⟨⟨(i, j), hj⟩, rfl⟩
      rw [Fintype.card_of_bijective hbij, Fintype.card_fin]
    rw [hcardS, hfix] at key
    rw [Nat.odd_iff]
    have hk := key
    unfold Nat.ModEq at hk
    omega
