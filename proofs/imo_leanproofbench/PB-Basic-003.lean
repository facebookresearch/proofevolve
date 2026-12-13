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
Find all functions $f\colon \mathbb{R} \rightarrow \mathbb{R}$ such that for all $a,b \in \mathbb{R}$,
\[ (b - a)f(f(a)) = a f(a + f(b)). \]

Solution: $f(x)=0, f(x)=-x+k$ where $k$ is a constant
-/
theorem PBBasic003 :
    {f : ℝ → ℝ | ∀ a b, (b - a) * f (f a) = a * f (a + f b)}
      = {0} ∪ {(fun x ↦ - x + k) | (k : ℝ)} := by
  apply Set.ext
  intro f
  constructor
  · intro hf
    -- hf : ∀ a b, (b - a) * f (f a) = a * f (a + f b)
    set c := f 0 with hc
    -- (†) f c = 0
    have hfc : f c = 0 := by
      have h := hf 1 (0 : ℝ)
      have h0 := hf (0 : ℝ) (1 : ℝ)
      simp at h0
      simpa [hc] using h0
    -- (‡) f (a + f a) = 0 for all a
    have hstep : ∀ a : ℝ, f (a + f a) = 0 := by
      intro a
      by_cases ha : a = 0
      · subst ha
        simpa [hc] using hfc
      · have h := hf a a
        simp at h
        rcases h with h | h
        · exact absurd h ha
        · exact h
    -- (§') f (f a) = - f (a + c) for all a
    have hff : ∀ a : ℝ, f (f a) = - f (a + c) := by
      intro a
      by_cases ha : a = 0
      · subst ha
        have : f (f 0) = 0 := by simpa [hc] using hfc
        rw [this]
        simp [← hc, hfc]
      · have h := hf a 0
        rw [← hc] at h
        have key : a * (f (f a) + f (a + c)) = 0 := by nlinarith [h]
        rcases mul_eq_zero.mp key with h3 | h3
        · exact absurd h3 ha
        · linarith [h3]
    -- (♦) (a - b) * f (a + c) = a * f (a + f b)
    have hdia : ∀ a b : ℝ, (a - b) * f (a + c) = a * f (a + f b) := by
      intro a b
      have h := hf a b
      rw [hff a] at h
      linarith [h]
    by_cases hcase : ∃ a : ℝ, a ≠ 0 ∧ f (a + c) ≠ 0
    · -- Case B: f injective, then f x = -x + c
      obtain ⟨a0, ha0, hfa0⟩ := hcase
      have hinj : Function.Injective f := by
        intro b b' hbb'
        have hb := hdia a0 b
        have hb' := hdia a0 b'
        rw [hbb'] at hb
        have : (a0 - b) * f (a0 + c) = (a0 - b') * f (a0 + c) := by rw [hb, hb']
        have := mul_right_cancel₀ hfa0 this
        linarith [this]
      right
      refine ⟨c, ?_⟩
      funext x
      have h1 : f (x + f x) = 0 := hstep x
      have h2 : f c = 0 := hfc
      have hxc := hinj (h1.trans h2.symm)
      show -x + c = f x
      linarith [hxc]
    · -- Case A: f = 0
      push_neg at hcase
      left
      show f = 0
      funext x
      by_cases hx : x = c
      · subst hx; exact hfc
      · have : x - c ≠ 0 := by
          intro h; apply hx; linarith
        have := hcase (x - c) this
        have hxc : x - c + c = x := by ring
        rw [hxc] at this
        exact this
  · intro hf
    rcases hf with h0 | hk
    · rw [Set.mem_singleton_iff] at h0
      subst h0
      intro a b
      simp
    · obtain ⟨k, hk⟩ := hk
      rw [← hk]
      intro a b
      ring
