/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

def invNum {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ x ∈ Equiv.Perm.finPairsLT n, if σ x.fst ≤ σ x.snd then 1 else 0

/--
Let $n \geq 2$ be an integer. Prove that the total number of inversions of all $n$ ! permutations of $1,2, \ldots, n$ equals $\frac{1}{2} n!\binom{n}{2}=n!\frac{n(n-1)}{4}$ (Hint: Pair up the permutations so that the number of inversions in each pair is $\frac{n(n-1)}{2}$.)
-/
theorem brualdi_ch4_59 (n : ℕ) (hn : n ≥ 2) : ∑ σ : Equiv.Perm (Fin n), invNum σ =
    n.factorial * n * (n - 1) / 4 := by
    -- Core: 4 * (∑ σ, invNum σ) = n! * n * (n-1)
    have key : 4 * (∑ σ : Equiv.Perm (Fin n), invNum σ) = n.factorial * n * (n - 1) := by
      -- Swap order of summation
      have hswap : (∑ σ : Equiv.Perm (Fin n), invNum σ)
          = ∑ x ∈ Equiv.Perm.finPairsLT n, ∑ σ : Equiv.Perm (Fin n),
              (if σ x.fst ≤ σ x.snd then 1 else 0) := by
        unfold invNum
        rw [Finset.sum_comm]
      rw [hswap]
      -- For each pair, 2 * (inner sum) = n!
      have hinner : ∀ x ∈ Equiv.Perm.finPairsLT n,
          2 * (∑ σ : Equiv.Perm (Fin n), (if σ x.fst ≤ σ x.snd then 1 else 0)) = n.factorial := by
        intro x hx
        rw [Equiv.Perm.mem_finPairsLT] at hx
        have hne : x.snd ≠ x.fst := ne_of_lt hx
        have hab : x.fst ≠ x.snd := fun h => hne h.symm
        -- S = T via bijection σ ↦ σ * swap
        set S := ∑ σ : Equiv.Perm (Fin n), (if σ x.fst ≤ σ x.snd then 1 else 0) with hS
        have hST : S = ∑ σ : Equiv.Perm (Fin n), (if σ x.snd ≤ σ x.fst then 1 else 0) := by
          rw [hS]
          rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap x.fst x.snd))
                (fun σ => (if σ x.fst ≤ σ x.snd then (1:ℕ) else 0))]
          apply Finset.sum_congr rfl
          intro σ _
          simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right]
        -- S + T = n!
        have hsum : S + (∑ σ : Equiv.Perm (Fin n), (if σ x.snd ≤ σ x.fst then 1 else 0))
            = n.factorial := by
          rw [hS, ← Finset.sum_add_distrib]
          rw [Finset.sum_congr rfl (g := fun _ => (1:ℕ))]
          · simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          · intro σ _
            have : σ x.fst ≠ σ x.snd := fun h => hab (σ.injective h)
            rcases lt_or_gt_of_ne this with h | h
            · rw [if_pos h.le, if_neg (not_le.mpr h)]
            · rw [if_neg (not_le.mpr h), if_pos h.le]
        calc 2 * S = S + S := by ring
          _ = S + (∑ σ : Equiv.Perm (Fin n), (if σ x.snd ≤ σ x.fst then 1 else 0)) := by rw [← hST]
          _ = n.factorial := hsum
      -- Now: 4 * ∑_x inner = ∑_x (2 * (2 * inner)) = ∑_x (2 * n!) = 2 * n! * card
      calc 4 * ∑ x ∈ Equiv.Perm.finPairsLT n, ∑ σ : Equiv.Perm (Fin n),
                (if σ x.fst ≤ σ x.snd then 1 else 0)
          = ∑ x ∈ Equiv.Perm.finPairsLT n, 2 * (2 * ∑ σ : Equiv.Perm (Fin n),
                (if σ x.fst ≤ σ x.snd then 1 else 0)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
        _ = ∑ x ∈ Equiv.Perm.finPairsLT n, 2 * n.factorial := by
            apply Finset.sum_congr rfl; intro x hx; rw [hinner x hx]
        _ = (Equiv.Perm.finPairsLT n).card * (2 * n.factorial) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = n.factorial * n * (n - 1) := by
            -- card = n(n-1)/2, so card * 2 = n(n-1)
            have hcard : (Equiv.Perm.finPairsLT n).card * 2 = n * (n - 1) := by
              unfold Equiv.Perm.finPairsLT
              rw [Finset.card_sigma]
              simp only [Finset.card_attachFin, Finset.card_range]
              rw [Finset.sum_congr rfl (g := fun a : Fin n => a.val)]
              · rw [show (∑ a : Fin n, (a:ℕ)) = ∑ i ∈ Finset.range n, i from
                      Fin.sum_univ_eq_sum_range (fun i => i) n]
                exact Finset.sum_range_id_mul_two n
              · intro a _; rfl
            -- rearrange: card * (2 * n!) = (card * 2) * n! = n(n-1) * n!
            have : (Equiv.Perm.finPairsLT n).card * (2 * n.factorial)
                = ((Equiv.Perm.finPairsLT n).card * 2) * n.factorial := by ring
            rw [this, hcard]; ring
    -- Conclude via division
    rw [← key, Nat.mul_div_cancel_left _ (by norm_num : (4:ℕ) > 0)]
