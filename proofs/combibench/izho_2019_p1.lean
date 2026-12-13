/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

open Nat

/--
Prove that there are at least 100! ways to partition the number 100! into summands from the set $\{1!, 2!, 3!, \ldots, 99!\}$. (Partitions differing in the order of summands are considered the same; any summand can be taken multiple times. We remind that $n!=1 \cdot 2 \cdot \ldots \cdot n$.)
-/
theorem izho_2019_p1 : ((@Finset.univ 100!.Partition).filter
    (fun p => ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 99, i = Nat.factorial k)).card ≥ 100! := by
    classical
    -- Lower bound on 100!.
    have hfact : (34 : ℕ) ≤ 100! := le_trans (by norm_num) (Nat.self_le_factorial 100)
    -- The cost bound.
    have hbound : ∀ m : ℕ, m < 100! → 2 * (m / 3) + 6 * (m % 3) ≤ 100! := by
      intro m hm
      have h1 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have h2 : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
      omega
    -- The parts multiset for index m.
    set N : ℕ := 100! with hN
    let g : ℕ → Multiset ℕ := fun m =>
      Multiset.replicate (m / 3) 2 + Multiset.replicate (m % 3) 6
        + Multiset.replicate (N - (2 * (m / 3) + 6 * (m % 3))) 1
    -- sum of g m is N (given the bound).
    have hgsum : ∀ m : ℕ, m < N → (g m).sum = N := by
      intro m hm
      simp only [g, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
      have := hbound m hm
      omega
    -- positivity of parts
    have hgpos : ∀ m : ℕ, ∀ {i}, i ∈ g m → 0 < i := by
      intro m i hi
      simp only [g, Multiset.mem_add, Multiset.mem_replicate] at hi
      rcases hi with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> norm_num
    -- Build the partition.
    let f : ℕ → Nat.Partition N := fun m =>
      if h : m < N then ⟨g m, hgpos m, hgsum m h⟩ else default
    refine le_trans (le_of_eq (Finset.card_range N).symm) ?_
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · -- MapsTo
      intro m hm
      simp only [Finset.coe_range, Set.mem_Iio] at hm
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and]
      intro i hi
      simp only [f, hm, dif_pos] at hi
      simp only [g, Multiset.mem_add, Multiset.mem_replicate] at hi
      rcases hi with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact ⟨2, by simp [Finset.mem_Icc], by norm_num⟩
      · exact ⟨3, by simp [Finset.mem_Icc], by norm_num⟩
      · exact ⟨1, by simp [Finset.mem_Icc], by norm_num⟩
    · -- InjOn
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      simp only [f, ha, hb, dif_pos] at hab
      -- extract equality of the parts multisets
      have hab' : g a = g b := congrArg Nat.Partition.parts hab
      -- count of 6 recovers m % 3, count of 2 recovers m / 3
      have hc6 : (g a).count 6 = a % 3 := by
        simp only [g, Multiset.count_add, Multiset.count_replicate]
        norm_num
      have hc6' : (g b).count 6 = b % 3 := by
        simp only [g, Multiset.count_add, Multiset.count_replicate]
        norm_num
      have hc2 : (g a).count 2 = a / 3 := by
        simp only [g, Multiset.count_add, Multiset.count_replicate]
        norm_num
      have hc2' : (g b).count 2 = b / 3 := by
        simp only [g, Multiset.count_add, Multiset.count_replicate]
        norm_num
      have e6 : a % 3 = b % 3 := by rw [← hc6, ← hc6', hab']
      have e2 : a / 3 = b / 3 := by rw [← hc2, ← hc2', hab']
      have ha2 : 3 * (a / 3) + a % 3 = a := Nat.div_add_mod a 3
      have hb2 : 3 * (b / 3) + b % 3 = b := Nat.div_add_mod b 3
      omega
