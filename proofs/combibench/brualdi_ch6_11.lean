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
Determine the number of permutations of $\{1,2, \ldots, 8\}$ in which no even integer is in its natural position.
-/
theorem brualdi_ch6_11
    (sols : Finset (Equiv.Perm (Finset.Icc 1 8)))
    (h_sols : ∀ σ, σ ∈ sols ↔ (∀ i, Even i.1 → σ i ≠ i)) :
    sols.card = ((24024) : ℕ ) := by
    classical
    have hcardB : Fintype.card {x // x ∈ Finset.Icc 1 8} = 8 := by rw [Fintype.card_coe]; decide
    -- helper: number of perms of the base type fixing every element of T is (8 - card T)!
    have card_fix : ∀ T : Finset {x // x ∈ Finset.Icc 1 8},
        Fintype.card {σ : Equiv.Perm {x // x ∈ Finset.Icc 1 8} // ∀ a ∈ T, σ a = a}
          = Nat.factorial (Fintype.card {x // x ∈ Finset.Icc 1 8} - T.card) := by
      intro T
      let f : {x // x ∈ Finset.Icc 1 8} → Option {x // x ∈ Finset.Icc 1 8} :=
        fun a => if a ∈ T then some a else none
      have hf : f = fun a => if a ∈ T then some a else none := rfl
      have key := DomMulAct.stabilizer_card f
      have hiff : ∀ σ : Equiv.Perm {x // x ∈ Finset.Icc 1 8},
          (∀ a ∈ T, σ a = a) ↔ f ∘ σ = f := by
        intro σ
        constructor
        · intro h
          funext a
          simp only [Function.comp_apply, f]
          by_cases ha : a ∈ T
          · rw [h a ha]
          · have hσa : σ a ∉ T := by
              intro hc
              have h2 : σ (σ a) = σ a := h (σ a) hc
              have h3 := σ.injective h2
              rw [h3] at hc; exact ha hc
            simp only [if_neg ha, if_neg hσa]
        · intro h a ha
          have := congrFun h a
          simp only [Function.comp_apply, f, if_pos ha] at this
          by_cases hσ : σ a ∈ T
          · simp only [if_pos hσ] at this; exact Option.some_injective _ this
          · simp only [if_neg hσ] at this; exact absurd this (by simp)
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), key]
      rw [Fintype.prod_option]
      have hnone : Fintype.card {a // f a = none} = Fintype.card {x // x ∈ Finset.Icc 1 8} - T.card := by
        have e : {a // f a = none} ≃ {a // a ∉ T} :=
          Equiv.subtypeEquivRight (fun a => by rw [hf]; by_cases ha : a ∈ T <;> simp [ha])
        rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
      have hsome : (∏ i, Nat.factorial (Fintype.card {a // f a = some i})) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        have haux : ∀ a, f a = some i → a = i := by
          intro a ha
          rw [hf] at ha
          by_cases h : a ∈ T
          · simp only [h, if_true] at ha; exact Option.some_injective _ ha
          · simp only [h, if_false] at ha; exact absurd ha (by simp)
        have hcard : Fintype.card {a // f a = some i} ≤ 1 := by
          rw [Fintype.card_le_one_iff]
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          exact Subtype.ext ((haux a ha).trans (haux b hb).symm)
        interval_cases h : (Fintype.card {a // f a = some i}) <;> rfl
      rw [hnone, hsome, mul_one]
    -- set up the family of "fixes e" finsets
    let S : {x // x ∈ Finset.Icc 1 8} → Finset (Equiv.Perm {x // x ∈ Finset.Icc 1 8}) :=
      fun e => Finset.univ.filter (fun σ => σ e = e)
    have hSdef : ∀ e, S e = Finset.univ.filter (fun σ => σ e = e) := fun e => rfl
    let sEven : Finset {x // x ∈ Finset.Icc 1 8} := Finset.univ.filter (fun b => Even b.1)
    have hsEvenmem : ∀ b, b ∈ sEven ↔ Even b.1 := by
      intro b; simp only [sEven, Finset.mem_filter, Finset.mem_univ, true_and]
    have hScard : sEven.card = 4 := by
      show (Finset.univ.filter (fun b : {x // x ∈ Finset.Icc 1 8} => Even b.1)).card = 4
      decide
    have hsols : sols = sEven.inf (fun e => (S e)ᶜ) := by
      ext σ
      rw [Finset.mem_inf, h_sols σ]
      constructor
      · intro h e he
        rw [hsEvenmem] at he
        rw [hSdef]; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h e he
      · intro h i hi
        have := h i ((hsEvenmem i).2 hi)
        rw [hSdef] at this
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
    have card_inf : ∀ t : Finset {x // x ∈ Finset.Icc 1 8},
        ((t.inf S).card : ℤ) = (Nat.factorial (8 - t.card) : ℕ) := by
      intro t
      have hfilter : t.inf S = Finset.univ.filter (fun σ : Equiv.Perm {x // x ∈ Finset.Icc 1 8} => ∀ e ∈ t, σ e = e) := by
        ext σ
        rw [Finset.mem_inf]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h e he; have := h e he; rw [hSdef] at this; simpa using this
        · intro h e he; rw [hSdef]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h e he
      rw [hfilter]
      have hc : (Finset.univ.filter (fun σ : Equiv.Perm {x // x ∈ Finset.Icc 1 8} => ∀ e ∈ t, σ e = e)).card
           = Fintype.card {σ : Equiv.Perm {x // x ∈ Finset.Icc 1 8} // ∀ e ∈ t, σ e = e} := by
        rw [Fintype.card_subtype]
      rw [hc, card_fix, hcardB]
    have hZ : (sols.card : ℤ) = 24024 := by
      rw [hsols]
      rw [Finset.inclusion_exclusion_card_inf_compl sEven S]
      have hrw : ∀ t ∈ sEven.powerset, ((-1:ℤ)^t.card * (t.inf S).card) = (-1:ℤ)^t.card * (Nat.factorial (8 - t.card) : ℕ) := by
        intro t _; rw [card_inf t]
      rw [Finset.sum_congr rfl hrw]
      rw [Finset.sum_powerset_apply_card (fun m => (-1:ℤ)^m * (Nat.factorial (8 - m) : ℕ))]
      rw [hScard]
      decide
    exact_mod_cast hZ
