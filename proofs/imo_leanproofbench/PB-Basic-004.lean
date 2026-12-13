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
Find all strictly increasing functions $g:\mathbb{R} \to \mathbb{R}$ such that:
(a) $g$ is surjective
(b) $g(g(x))=g(x)+20x.$

Solution: $g(x) = 5x$ for all x
-/
theorem PBBasic004 :
    {g : ℝ → ℝ | StrictMono g ∧ g.Surjective ∧ ∀ x, g (g x) = g x + 20 * x}
      = {(fun x ↦ 5 * x)} := by
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨?_, ?_⟩
  · show StrictMono (fun x : ℝ => 5 * x) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · exact fun a b hab => by simp; linarith
    · intro y; exact ⟨y / 5, by simp; ring⟩
    · intro x; simp; ring
  · intro g hg
    obtain ⟨hmono, hsurj, hfe⟩ := hg
    -- inverse function
    set f := Function.invFun g with hfdef
    have hgf : ∀ y, g (f y) = y := fun y => Function.invFun_eq (hsurj y)
    have hfg : ∀ x, f (g x) = x := Function.leftInverse_invFun hmono.injective
    have hfmono : StrictMono f := by
      intro a b hab
      by_contra hcon
      push_neg at hcon
      have := hmono.monotone hcon
      rw [hgf, hgf] at this
      linarith
    -- g 0 = 0
    have hg0 : g 0 = 0 := by
      have h1 : g (g 0) = g 0 := by have := hfe 0; linarith
      exact hmono.injective h1
    -- eigen relations
    have hrel : ∀ y, g (g y) - 5 * g y = -4 * (g y - 5 * y) := by
      intro y; have := hfe y; ring_nf; linarith
    have krel : ∀ y, g (g y) + 4 * g y = 5 * (g y + 4 * y) := by
      intro y; have := hfe y; ring_nf; linarith
    funext x
    show g x = 5 * x
    by_contra hne
    -- h y := g y - 5 y ; k y := g y + 4 y
    -- backward one-step relations: h (f y) = -(1/4) h y ; k (f y) = (1/5) k y
    have hstep : ∀ y, (g (f y) - 5 * f y) = -(1/4) * (g y - 5 * y) := by
      intro y
      have := hrel (f y)
      rw [hgf] at this ⊢
      linarith
    have kstep : ∀ y, (g (f y) + 4 * f y) = (1/5) * (g y + 4 * y) := by
      intro y
      have := krel (f y)
      rw [hgf] at this ⊢
      linarith
    -- the backward orbit b n = f^[n] x
    set b : ℕ → ℝ := fun n => f^[n] x with hbdef
    have hb0 : b 0 = x := rfl
    have hbsucc : ∀ n, b (n + 1) = f (b n) := by
      intro n
      simp only [hbdef, Function.iterate_succ_apply']
    -- h (b n) = (-(1/4))^n * (g x - 5 x)
    have hval : ∀ n, g (b n) - 5 * b n = (-(1/4))^n * (g x - 5 * x) := by
      intro n
      induction n with
      | zero => simp [hb0]
      | succ m ih =>
        rw [hbsucc m, hstep (b m), ih]
        ring
    -- k (b n) = (1/5)^n * (g x + 4 x)
    have kval : ∀ n, g (b n) + 4 * b n = (1/5)^n * (g x + 4 * x) := by
      intro n
      induction n with
      | zero => simp [hb0]
      | succ m ih =>
        rw [hbsucc m, kstep (b m), ih]
        ring
    -- b n = (k(b n) - h(b n)) / 9
    have bval : ∀ n, b n = ((1/5)^n * (g x + 4 * x) - (-(1/4))^n * (g x - 5 * x)) / 9 := by
      intro n
      have hh := hval n
      have hk := kval n
      -- (g(b n)+4 b n) - (g(b n) - 5 b n) = 9 b n
      linarith
    -- b n → 0
    have htend : Filter.Tendsto b Filter.atTop (nhds 0) := by
      have e1 : Filter.Tendsto (fun n : ℕ => (1/5 : ℝ)^n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have e2 : Filter.Tendsto (fun n : ℕ => (-(1/4) : ℝ)^n) Filter.atTop (nhds 0) := by
        apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        rw [abs_of_neg (by norm_num)]; norm_num
      have := (((e1.const_mul (g x + 4 * x)).sub (e2.const_mul (g x - 5 * x))).div_const 9)
      simp only [mul_zero, sub_zero, zero_div] at this
      apply this.congr
      intro n; rw [bval n]; ring
    -- x ≠ 0
    have hx0 : x ≠ 0 := by
      intro h; apply hne; rw [h, hg0]; ring
    -- b 1 ≠ b 0
    have hb10 : b 1 ≠ b 0 := by
      rw [hb0, hbsucc, hb0]
      intro h  -- f x = x
      -- then g x = g (f x) = x, so x fixed, forcing x = 0
      have hgx : g x = x := by have := hgf x; rw [h] at this; exact this
      apply hne
      have hfx := hfe x
      rw [hgx, hgx] at hfx
      -- hfx : x = x + 20 * x
      have hx : x = 0 := by linarith
      rw [hx, hg0]; ring
    -- dichotomy: b strictly monotone one way
    have hsign : (∀ n, 0 < b n) ∨ (∀ n, b n < 0) := by
      rcases lt_or_gt_of_ne hb10 with hlt | hgt
      · -- b 1 < b 0 : strictly decreasing, so b n > 0
        left
        have hdec : ∀ n, b (n + 1) < b n := by
          intro n
          induction n with
          | zero => exact hlt
          | succ m ih =>
            calc b (m + 1 + 1) = f (b (m + 1)) := hbsucc (m + 1)
              _ < f (b m) := hfmono ih
              _ = b (m + 1) := (hbsucc m).symm
        have hanti : Antitone b := by
          apply antitone_nat_of_succ_le
          intro n; exact le_of_lt (hdec n)
        intro n
        have hge : (0 : ℝ) ≤ b (n + 1) := by
          apply le_of_tendsto htend
          rw [Filter.eventually_atTop]
          exact ⟨n + 1, fun m hm => hanti hm⟩
        linarith [hdec n, hge]
      · -- b 0 < b 1 : strictly increasing, so b n < 0
        right
        have hinc : ∀ n, b n < b (n + 1) := by
          intro n
          induction n with
          | zero => exact hgt
          | succ m ih =>
            calc b (m + 1) = f (b m) := hbsucc m
              _ < f (b (m + 1)) := hfmono ih
              _ = b (m + 1 + 1) := (hbsucc (m + 1)).symm
        have hmono' : Monotone b := by
          apply monotone_nat_of_le_succ
          intro n; exact le_of_lt (hinc n)
        intro n
        have hle : b (n + 1) ≤ (0 : ℝ) := by
          apply ge_of_tendsto htend
          rw [Filter.eventually_atTop]
          exact ⟨n + 1, fun m hm => hmono' hm⟩
        linarith [hinc n, hle]
    -- D = g x - 5 x ≠ 0
    have hD : g x - 5 * x ≠ 0 := fun h => hne (by linarith)
    set S := g x + 4 * x with hSdef
    set D := g x - 5 * x with hDdef
    -- even subsequence: 4^(2m) * b(2m) → -D/9
    have hu : Filter.Tendsto (fun m : ℕ => (4:ℝ)^(2*m) * b (2*m)) Filter.atTop (nhds (-D/9)) := by
      have base : Filter.Tendsto (fun m : ℕ => ((4/5:ℝ)^(2*m) * S - D)/9) Filter.atTop (nhds (-D/9)) := by
        have p1 : Filter.Tendsto (fun m : ℕ => ((4/5:ℝ))^(2*m)) Filter.atTop (nhds 0) := by
          have h16 : Filter.Tendsto (fun m : ℕ => ((16/25:ℝ))^m) Filter.atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          apply h16.congr
          intro m; rw [pow_mul]; norm_num
        have := (((p1.mul_const S).sub_const D).div_const 9)
        simpa using this
      apply base.congr
      intro m
      rw [bval (2*m)]
      have e1 : (-(1/4:ℝ))^(2*m) = (1/4:ℝ)^(2*m) := by
        have : Even (2*m) := ⟨m, by ring⟩
        rw [this.neg_pow]
      have e2 : (4:ℝ)^(2*m) * (1/5:ℝ)^(2*m) = (4/5:ℝ)^(2*m) := by
        rw [← mul_pow]; norm_num
      have e3 : (4:ℝ)^(2*m) * (1/4:ℝ)^(2*m) = 1 := by
        rw [← mul_pow]; norm_num
      rw [e1]
      rw [mul_div_assoc']
      rw [show (4:ℝ)^(2*m) * ((1/5:ℝ)^(2*m) * S - (1/4:ℝ)^(2*m) * D)
          = ((4:ℝ)^(2*m) * (1/5:ℝ)^(2*m)) * S - ((4:ℝ)^(2*m) * (1/4:ℝ)^(2*m)) * D by ring]
      rw [e2, e3]; ring
    -- odd subsequence: 4^(2m+1) * b(2m+1) → D/9
    have hv : Filter.Tendsto (fun m : ℕ => (4:ℝ)^(2*m+1) * b (2*m+1)) Filter.atTop (nhds (D/9)) := by
      have base : Filter.Tendsto (fun m : ℕ => ((4/5:ℝ)^(2*m+1) * S + D)/9) Filter.atTop (nhds (D/9)) := by
        have p1 : Filter.Tendsto (fun m : ℕ => ((4/5:ℝ))^(2*m+1)) Filter.atTop (nhds 0) := by
          have h16 : Filter.Tendsto (fun m : ℕ => ((16/25:ℝ))^m) Filter.atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          have h16' : Filter.Tendsto (fun m : ℕ => (4/5:ℝ) * ((16/25:ℝ))^m) Filter.atTop (nhds 0) := by
            have := h16.const_mul (4/5:ℝ); simpa using this
          apply h16'.congr
          intro m
          rw [pow_succ, pow_mul, show ((4:ℝ)/5)^2 = 16/25 by norm_num]
          ring
        have := (((p1.mul_const S).add_const D).div_const 9)
        simpa using this
      apply base.congr
      intro m
      rw [bval (2*m+1)]
      have e1 : (-(1/4:ℝ))^(2*m+1) = -(1/4:ℝ)^(2*m+1) := by
        have : Odd (2*m+1) := ⟨m, by ring⟩
        rw [this.neg_pow]
      have e2 : (4:ℝ)^(2*m+1) * (1/5:ℝ)^(2*m+1) = (4/5:ℝ)^(2*m+1) := by
        rw [← mul_pow]; norm_num
      have e3 : (4:ℝ)^(2*m+1) * (1/4:ℝ)^(2*m+1) = 1 := by
        rw [← mul_pow]; norm_num
      rw [e1]
      rw [mul_div_assoc']
      rw [show (4:ℝ)^(2*m+1) * ((1/5:ℝ)^(2*m+1) * S - (-(1/4:ℝ)^(2*m+1)) * D)
          = ((4:ℝ)^(2*m+1) * (1/5:ℝ)^(2*m+1)) * S + ((4:ℝ)^(2*m+1) * (1/4:ℝ)^(2*m+1)) * D by ring]
      rw [e2, e3]; ring
    -- Now derive D = 0 from the sign of the subsequences
    rcases hsign with hpos | hneg
    · -- all b n > 0
      have hu_nonneg : (0:ℝ) ≤ -D/9 := by
        apply ge_of_tendsto hu
        filter_upwards with m
        have : (0:ℝ) < (4:ℝ)^(2*m) := by positivity
        have := hpos (2*m)
        positivity
      have hv_nonneg : (0:ℝ) ≤ D/9 := by
        apply ge_of_tendsto hv
        filter_upwards with m
        have h1 : (0:ℝ) < (4:ℝ)^(2*m+1) := by positivity
        have h2 := hpos (2*m+1)
        positivity
      apply hD; linarith
    · -- all b n < 0
      have hu_nonpos : (-D/9) ≤ (0:ℝ) := by
        apply le_of_tendsto hu
        filter_upwards with m
        have h1 : (0:ℝ) < (4:ℝ)^(2*m) := by positivity
        have h2 := hneg (2*m)
        nlinarith [h1, h2]
      have hv_nonpos : (D/9) ≤ (0:ℝ) := by
        apply le_of_tendsto hv
        filter_upwards with m
        have h1 : (0:ℝ) < (4:ℝ)^(2*m+1) := by positivity
        have h2 := hneg (2*m+1)
        nlinarith [h1, h2]
      apply hD; linarith
