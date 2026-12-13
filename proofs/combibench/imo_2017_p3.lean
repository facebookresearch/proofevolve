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
A hunter and an invisible rabbit play a game in the Euclidean plane. The rabbit's starting point, $A_0$, and the hunter's starting point, $B_0$, are the same. After $n-1$ rounds of the game, the rabbit is at point $A_{n-1}$ and the hunter is at point $B_{n-1}$. In the nth round of the game, three things occur in order. (i) The rabbit moves invisibly to a point $A_n$ such that the distance between $A_{n-1}$ and $A_n$ is exactly 1. (ii) A tracking device reports a point $P_n$ to the hunter. The only guarantee provided by the tracking device is that the distance between $P_n$ and $A_n$ is at most 1. (iii) The hunter moves visibly to a point $B_n$ such that the distance between $B_{n-1}$ and $B_n$ is exactly 1. Is it always possible, no matter how the rabbit moves, and no matter what points are reported by the tracking device, for the hunter to choose her moves so that after $10^9$ rounds she can ensure that the distance between her and the rabbit is at most 100?
-/
theorem imo_2017_p3 (start : EuclideanSpace ℝ (Fin 2)) : ((false) : Bool ) =
    ∀ (A : ℕ → EuclideanSpace ℝ (Fin 2)),
      A 0 = (fun x => if x = 0 then start 1 else start 2) →
      ∀ n, dist (A n) (A (n + 1)) = 1 →
      (∃ (P : ℕ → EuclideanSpace ℝ (Fin 2)), ∀ n > 0, dist (P n) (A n) ≤ 1) →
      (∃ (B : ℕ → EuclideanSpace ℝ (Fin 2)),
        B 0 = (fun x => if x = 0 then start 1 else start 2) ∧ ∀ n, dist (B n) (B (n + 1)) = 1 ∧
        dist (A (10 ^ 9)) (B (10 ^9)) ≤ 100) := by
    -- The answer is `false`: the hunter CANNOT always guarantee dist ≤ 100.
    -- Goal after coercion: (false = true) = BigProp.  We show both sides are False.
    apply propext
    constructor
    · intro h
      exact absurd h (by decide)
    · intro hQ
      exfalso
      -- Set up the specific rabbit path that refutes the claim.
      set s : EuclideanSpace ℝ (Fin 2) := (fun x => if x = 0 then start 1 else start 2) with hs
      set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hv
      set F : EuclideanSpace ℝ (Fin 2) := s + ((10 ^ 9 + 200 : ℝ)) • v with hF
      set G : EuclideanSpace ℝ (Fin 2) := F + v with hG
      set A : ℕ → EuclideanSpace ℝ (Fin 2) :=
        fun k => if k = 10 ^ 9 then F else if k = 10 ^ 9 + 1 then G else s with hA
      -- Basic facts about A.
      have hA0 : A 0 = s := by simp [hA]
      have hAn : A (10 ^ 9) = F := by simp [hA]
      have hAn1 : A (10 ^ 9 + 1) = G := by simp [hA]
      -- distance facts
      have hvnorm : ‖v‖ = 1 := by simp [hv, EuclideanSpace.norm_single]
      have hFG : dist F G = 1 := by
        rw [hG, dist_eq_norm]
        have : F - (F + v) = -v := by abel
        rw [this, norm_neg, hvnorm]
      have hsF : dist s F = 10 ^ 9 + 200 := by
        rw [hF, dist_eq_norm]
        have : s - (s + ((10 ^ 9 + 200 : ℝ)) • v) = -((10 ^ 9 + 200 : ℝ) • v) := by abel
        rw [this, norm_neg, norm_smul, hvnorm]
        simp
        norm_num
      -- Instantiate the big proposition with A, n = 10^9.
      have hstep : dist (A (10 ^ 9)) (A (10 ^ 9 + 1)) = 1 := by rw [hAn, hAn1]; exact hFG
      have hP : ∃ (P : ℕ → EuclideanSpace ℝ (Fin 2)), ∀ n > 0, dist (P n) (A n) ≤ 1 :=
        ⟨A, fun n _ => by simp⟩
      have hC := hQ A hA0 (10 ^ 9) hstep hP
      obtain ⟨B, hB0, hBrest⟩ := hC
      -- Hunter travels at most 10^9 from start in 10^9 unit steps.
      have hBunit : ∀ m, dist (B m) (B (m + 1)) = 1 := fun m => (hBrest m).1
      have hclose : dist (A (10 ^ 9)) (B (10 ^ 9)) ≤ 100 := (hBrest 0).2
      have hsum : dist (B 0) (B (10 ^ 9)) ≤ ∑ i ∈ Finset.range (10 ^ 9), dist (B i) (B (i + 1)) :=
        dist_le_range_sum_dist B (10 ^ 9)
      have hsumeq : (∑ i ∈ Finset.range (10 ^ 9), dist (B i) (B (i + 1))) = (10 ^ 9 : ℝ) := by
        rw [Finset.sum_congr rfl (fun i _ => hBunit i)]
        simp
        norm_num
      have hBdist : dist s (B (10 ^ 9)) ≤ 10 ^ 9 := by
        rw [← hB0]
        rw [hsumeq] at hsum
        exact hsum
      -- Derive a contradiction via triangle inequality.
      rw [hAn] at hclose
      have htri : dist s F ≤ dist s (B (10 ^ 9)) + dist (B (10 ^ 9)) F := dist_triangle _ _ _
      rw [dist_comm (B (10 ^ 9)) F] at htri
      have hbad : (10 ^ 9 + 200 : ℝ) ≤ 10 ^ 9 + 100 := by
        calc (10 ^ 9 + 200 : ℝ) = dist s F := hsF.symm
          _ ≤ dist s (B (10 ^ 9)) + dist F (B (10 ^ 9)) := htri
          _ ≤ 10 ^ 9 + 100 := add_le_add hBdist hclose
      norm_num at hbad
