/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The theorem statement and the comment above it are from IMO-LeanProofBench
and keep their CC BY 4.0 license; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib
import ProofLib

/-
Determine all functions $f: \mathbb{Z} \rightarrow \mathbb{Z}$ such that, for all $x, y \in \mathbb{Z}$, we have \[ f(2x)+2f(y)=f(f(x+y)).\]

Solution: $f(x) = 0$ and $f(x) = 2x + c$ for all integer $x$ and some constant $c$.
-/
theorem PBBasic001 :
    {f : ℤ → ℤ | ∀ x y, f (2 * x) + 2 * f y = f (f (x + y))}
      = {0} ∪ {(fun x ↦ 2 * x + c)| (c : ℤ)} := by
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · intro hf
    have key : ∀ y : ℤ, f 0 + 2 * f y = f 2 + 2 * f (y - 1) := by
      intro y
      have h1 := hf 0 y
      have h2 := hf 1 (y - 1)
      simp only [mul_zero, mul_one] at h1 h2
      have e : (0 : ℤ) + y = 1 + (y - 1) := by ring
      rw [e] at h1
      rw [h1, h2]
    set d : ℤ := f 1 - f 0 with hd
    have hf2 : f 2 - f 0 = 2 * d := by
      have : f 0 + 2 * f 1 = f 2 + 2 * f 0 := by simpa using key 1
      rw [hd]; linarith
    have hdiff : ∀ y : ℤ, f y - f (y - 1) = d := by
      intro y
      have := key y
      linarith [hf2]
    have hlin : ∀ n : ℤ, f n = f 0 + n * d := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        have := hdiff (k + 1)
        simp only [add_sub_cancel_right] at this
        rw [show f (k + 1) = f k + d by linarith, ih]
        push_cast; ring
      | pred k ih =>
        have := hdiff (-k)
        rw [show f (-k - 1) = f (-k) - d by linarith, ih]
        push_cast; ring
    have hA : 2 * f 0 = f 0 * d := by
      have h00 := hf 0 0
      simp only [mul_zero, add_zero] at h00
      rw [hlin (f 0), hlin 0] at h00
      simp only [zero_mul, add_zero] at h00
      nlinarith [h00]
    have hB : d * d = 2 * d := by
      have h10 := hf 1 0
      simp only [mul_one, add_zero] at h10
      rw [hlin 2, hlin (f 1), hlin 1] at h10
      nlinarith [h10, hA]
    by_cases hd2 : d = 2
    · right
      refine ⟨f 0, ?_⟩
      funext x
      rw [hlin x, hd2]
      ring
    · left
      have hd0 : d = 0 := by
        have : d * (d - 2) = 0 := by ring_nf; linarith [hB]
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exfalso; apply hd2; linarith
      have hf00 : f 0 = 0 := by
        rw [hd0] at hA
        simpa using hA
      funext x
      rw [hlin x, hd0, hf00]
      simp
  · rintro (rfl | ⟨c, rfl⟩)
    · intro x y; simp
    · intro x y; ring
