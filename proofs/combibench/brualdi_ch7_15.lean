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
Determine the generating function for the sequence of cubes \[ 0, 1, 8, \ldots, n^{3}, \ldots \]
-/
theorem brualdi_ch7_15 : PowerSeries.mk (fun (n : ℕ) => (n : ℝ) ^ 3) = ((PowerSeries.X * (PowerSeries.X ^ 2 + 4 * PowerSeries.X + 1) * PowerSeries.inv (1 - PowerSeries.X) ^ 4) : PowerSeries ℝ ) := by
  have hmul : (1 - PowerSeries.X : PowerSeries ℝ) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one (S := ℝ)
  have hinv : PowerSeries.inv (1 - PowerSeries.X : PowerSeries ℝ) = PowerSeries.mk 1 := by
    show (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = PowerSeries.mk 1
    rw [PowerSeries.inv_eq_iff_mul_eq_one]
    · rw [mul_comm]; exact hmul
    · simp
  have key : (PowerSeries.mk (fun (n : ℕ) => (n : ℝ) ^ 3)) * (1 - PowerSeries.X) ^ 4
      = PowerSeries.X * (PowerSeries.X ^ 2 + 4 * PowerSeries.X + 1) := by
    set f : ℕ → ℝ := fun (n : ℕ) => (n : ℝ) ^ 3 with hf
    have hc4 : ∀ g : PowerSeries ℝ, ∀ m : ℕ,
        (PowerSeries.coeff m) ((4 : PowerSeries ℝ) * g) = 4 * (PowerSeries.coeff m) g := by
      intro g m
      rw [show ((4 : PowerSeries ℝ)) = (PowerSeries.C : ℝ →+* PowerSeries ℝ) 4 from
        (map_ofNat (PowerSeries.C) 4).symm, PowerSeries.coeff_C_mul]
    have hc6 : ∀ g : PowerSeries ℝ, ∀ m : ℕ,
        (PowerSeries.coeff m) ((6 : PowerSeries ℝ) * g) = 6 * (PowerSeries.coeff m) g := by
      intro g m
      rw [show ((6 : PowerSeries ℝ)) = (PowerSeries.C : ℝ →+* PowerSeries ℝ) 6 from
        (map_ofNat (PowerSeries.C) 6).symm, PowerSeries.coeff_C_mul]
    have hexp : (PowerSeries.mk f) * (1 - PowerSeries.X) ^ 4
        = PowerSeries.mk f - 4*(PowerSeries.mk f * PowerSeries.X^1)
          + 6*(PowerSeries.mk f * PowerSeries.X^2) - 4*(PowerSeries.mk f * PowerSeries.X^3)
          + PowerSeries.mk f * PowerSeries.X^4 := by ring
    have hrhs : (PowerSeries.X : PowerSeries ℝ) * (PowerSeries.X ^ 2 + 4 * PowerSeries.X + 1)
        = PowerSeries.X^3 + 4*PowerSeries.X^2 + PowerSeries.X^1 := by ring
    rw [hexp, hrhs]
    ext m
    simp only [map_add, map_sub, hc4, hc6, PowerSeries.coeff_mk,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow]
    rcases m with _|_|_|_|k
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · simp only [hf]
      push_cast
      ring
  rw [hinv]
  have h4 : ((1 - PowerSeries.X : PowerSeries ℝ) * PowerSeries.mk 1) ^ 4 = 1 := by
    rw [hmul]; simp
  calc PowerSeries.mk (fun (n : ℕ) => (n : ℝ) ^ 3)
      = PowerSeries.mk (fun (n : ℕ) => (n : ℝ) ^ 3) * ((1 - PowerSeries.X) * PowerSeries.mk 1) ^ 4 := by
        rw [h4, mul_one]
    _ = PowerSeries.mk (fun (n : ℕ) => (n : ℝ) ^ 3) * (1 - PowerSeries.X) ^ 4 * PowerSeries.mk 1 ^ 4 := by
        rw [mul_pow]; ring
    _ = PowerSeries.X * (PowerSeries.X ^ 2 + 4 * PowerSeries.X + 1) * PowerSeries.mk 1 ^ 4 := by
        rw [key]
