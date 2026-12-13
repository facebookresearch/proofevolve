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
Let $a,b,c$ be positive reals such that $a+b+c = 1$, prove that $\sqrt{a}+\sqrt{b}+\sqrt{c} \geq 3\sqrt{3}(ab+bc+ca)$.
-/
theorem PBBasic008
    (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (H : a + b + c = 1) :
    3 * √3 * (a * b + b * c + c * a) ≤ √a + √b + √c := by
    -- Let r = √3
    set r := Real.sqrt 3 with hr_def
    have hr0 : (0:ℝ) ≤ r := Real.sqrt_nonneg 3
    have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    -- sqrt values
    set sa := Real.sqrt a with hsa_def
    set sb := Real.sqrt b with hsb_def
    set sc := Real.sqrt c with hsc_def
    have hsa0 : (0:ℝ) ≤ sa := Real.sqrt_nonneg a
    have hsb0 : (0:ℝ) ≤ sb := Real.sqrt_nonneg b
    have hsc0 : (0:ℝ) ≤ sc := Real.sqrt_nonneg c
    have hsa2 : sa ^ 2 = a := Real.sq_sqrt ha.le
    have hsb2 : sb ^ 2 = b := Real.sq_sqrt hb.le
    have hsc2 : sc ^ 2 = c := Real.sq_sqrt hc.le
    -- Per-variable inequality: √x ≥ (3r/2)(x - x²)
    have key : ∀ (x s : ℝ), 0 ≤ s → s ^ 2 = x → (3 * r / 2) * (x - x ^ 2) ≤ s := by
      intro x s hs hsx
      subst hsx
      have hfac : s - (3 * r / 2) * (s ^ 2 - (s ^ 2) ^ 2)
          = (3 * r / 2) * (s * ((s - r / 3) ^ 2 * (s + 2 * r / 3))) := by
        have : r ^ 4 = 9 := by nlinarith [hr2]
        have h3 : r ^ 3 = 3 * r := by nlinarith [hr2]
        ring_nf
        nlinarith [hr2, h3, this]
      have hnn : (0:ℝ) ≤ (3 * r / 2) * (s * ((s - r / 3) ^ 2 * (s + 2 * r / 3))) := by
        apply mul_nonneg
        · positivity
        · apply mul_nonneg hs
          apply mul_nonneg (sq_nonneg _)
          positivity
      linarith [hfac, hnn]
    have ha' : (3 * r / 2) * (a - a ^ 2) ≤ sa := key a sa hsa0 hsa2
    have hb' : (3 * r / 2) * (b - b ^ 2) ≤ sb := key b sb hsb0 hsb2
    have hc' : (3 * r / 2) * (c - c ^ 2) ≤ sc := key c sc hsc0 hsc2
    -- Combine
    have halg : 3 * r * (a * b + b * c + c * a)
        = (3 * r / 2) * (a - a ^ 2) + (3 * r / 2) * (b - b ^ 2) + (3 * r / 2) * (c - c ^ 2) := by
      have h1 : a = 1 - b - c := by linarith
      rw [h1]; ring
    rw [halg]
    linarith [ha', hb', hc']
