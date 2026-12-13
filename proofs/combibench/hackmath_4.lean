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
How many people must be in a group for at least two of them to be born in the same month?
-/
theorem hackmath_4 : IsLeast {n | ∀ f : Fin n → Fin 12, ∃ a b, a ≠ b ∧ f a = f b} ((13) : ℕ ) := by
  constructor
  · intro f
    have h : ¬ Function.Injective f := by
      intro hinj
      have := Fintype.card_le_of_injective f hinj
      simp at this
    rw [Function.not_injective_iff] at h
    obtain ⟨a, b, hab, hne⟩ := h
    exact ⟨a, b, hne, hab⟩
  · intro n hn
    by_contra hlt
    push_neg at hlt
    have hle : n ≤ 12 := by omega
    have hex : ∃ f : Fin n → Fin 12, Function.Injective f := by
      refine ⟨fun i => ⟨i.val, by omega⟩, ?_⟩
      intro x y hxy
      simp only [Fin.mk.injEq] at hxy
      exact Fin.ext hxy
    obtain ⟨f, hf⟩ := hex
    obtain ⟨a, b, hab, hfab⟩ := hn f
    exact hab (hf hfab)
