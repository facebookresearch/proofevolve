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
Show that $x^2 + y^2 + z^2 + t^2 \ge xyzt$ for any positive real numbers $x, y, z, t$ that satisfy $2(x + y + z + t) \ge xyzt$.
-/
theorem PBBasic002
    (x y z t : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (H : x * y * z * t ≤ 2 * (x + y + z + t)) :
    x * y * z * t ≤ x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2 := by
    -- S := x^2+y^2+z^2+t^2, P := x*y*z*t, q := x+y+z+t
    -- QM-AM: (x+y+z+t)^2 ≤ 4*S
    have hqm : (x + y + z + t) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2) := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - t), sq_nonneg (y - z), sq_nonneg (y - t), sq_nonneg (z - t)]
    -- AM-GM for 4 squares: 16*P ≤ S^2
    have hSge : 2 * (x * y + z * t) ≤ x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (z - t)]
    have hSpos2 : 0 < 2 * (x * y + z * t) := by positivity
    have hsq : 16 * (x * y * z * t) ≤ (x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2) ^ 2 := by
      have h1 : (2 * (x * y + z * t)) ^ 2 ≤ (x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2) ^ 2 := by
        apply sq_le_sq' <;> nlinarith [hSge, hSpos2]
      nlinarith [h1, sq_nonneg (x * y - z * t)]
    have hP : 0 < x * y * z * t := mul_pos (mul_pos (mul_pos hx hy) hz) ht
    have hS : 0 < x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2 := by positivity
    rcases le_or_gt (x * y * z * t) 16 with hcase | hcase
    · -- Case P ≤ 16: S^2 ≥ 16P ≥ P^2, so S ≥ P
      nlinarith [hsq, mul_pos hP hP, sq_nonneg (x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2 - x * y * z * t)]
    · -- Case P > 16: from H, P ≤ 2q; S ≥ q^2/4 ≥ (P/2)^2/4 = P^2/16 ≥ P
      nlinarith [hqm, H, hcase, mul_pos hP hP]
