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
Prove that the partition function satisfies $p_{n} > p_{n-1}$ when $2 ≤ n$.
-/
theorem brualdi_ch8_30 (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Nat.Partition (n - 1)) < Fintype.card (Nat.Partition n) := by
  have hn1 : n - 1 + 1 = n := by omega
  have hn0 : n ≠ 0 := by omega
  let f : Nat.Partition (n - 1) → Nat.Partition n := fun p =>
    { parts := 1 ::ₘ p.parts
      parts_pos := by
        intro i hi
        rcases Multiset.mem_cons.1 hi with h | h
        · subst h; norm_num
        · exact p.parts_pos h
      parts_sum := by
        rw [Multiset.sum_cons, p.parts_sum, add_comm, hn1] }
  have hfp : ∀ p : Nat.Partition (n - 1), (f p).parts = 1 ::ₘ p.parts := fun p => rfl
  apply Fintype.card_lt_of_injective_of_notMem f
  · intro a b hab
    apply Nat.Partition.ext
    have h : (f a).parts = (f b).parts := by rw [hab]
    rw [hfp a, hfp b] at h
    exact (Multiset.cons_inj_right 1).1 h
  · intro hmem
    rw [Set.mem_range] at hmem
    obtain ⟨p, hp⟩ := hmem
    have h : (Nat.Partition.indiscrete n).parts = (f p).parts := by rw [hp]
    rw [Nat.Partition.indiscrete_parts hn0, hfp p] at h
    have h1 : (1 : ℕ) ∈ ({n} : Multiset ℕ) := by
      rw [h]; exact Multiset.mem_cons_self 1 p.parts
    rw [Multiset.mem_singleton] at h1
    omega
