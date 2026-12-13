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
Find all functions $f: \mathbb{R}^+ \to \mathbb{R}^+$ such that $$yf(yf(x)+1) = f(\frac{1}{x} + f(y))$$ for all $x, y \in \mathbb{R}^+$
Solution: ${fun x => 1/x}$
-/
open Classical

theorem PBAdvanced011 :
    {f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} | ∀ x y, y * f (y * f x + 1) = f (1 / x + f y)}
      = {fun x ↦ 1 / x} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨?_, ?_⟩
  · -- (fun x ↦ 1/x) is a member
    intro x y
    apply Subtype.ext
    beta_reduce
    simp only [Positive.val_mul]
    show (y:ℝ) * (1 / ((y:ℝ) * (1 / (x:ℝ)) + 1)) = 1 / (1 / (x:ℝ) + 1 / (y:ℝ))
    have hx : (0:ℝ) < (x:ℝ) := x.2
    have hy : (0:ℝ) < (y:ℝ) := y.2
    have hx' : (x:ℝ) ≠ 0 := ne_of_gt hx
    have hy' : (y:ℝ) ≠ 0 := ne_of_gt hy
    have h1 : (y:ℝ) * (1/(x:ℝ)) + 1 ≠ 0 := by positivity
    have h2 : (1/(x:ℝ)) + 1/(y:ℝ) ≠ 0 := by positivity
    field_simp
  · -- uniqueness
    intro f hf
    have surj : ∀ v : {x : ℝ // 0 < x}, ∃ u : {x : ℝ // 0 < x}, f u = v := by
      intro v
      set x0 : {x : ℝ // 0 < x} := v + 1 with hx0
      set y0 : {x : ℝ // 0 < x} := v / f x0 with hy0
      have key := hf x0 y0
      have h1 : y0 * f x0 = v := by
        rw [hy0]
        apply Subtype.ext
        show ((v:ℝ)/(f x0 : ℝ)) * (f x0 : ℝ) = (v:ℝ)
        have : (f x0 : ℝ) ≠ 0 := ne_of_gt (f x0).2
        field_simp
      have h2 : y0 * f x0 + 1 = x0 := by rw [h1, hx0]
      rw [h2] at key
      rw [h1] at key
      exact ⟨1 / x0 + f y0, key.symm⟩
    obtain ⟨a, ha⟩ := surj 1
    have hA : ∀ y : {x : ℝ // 0 < x}, y * f (y + 1) = f (1 / a + f y) := by
      intro y
      have hy := hf a y
      rw [ha] at hy
      have e : y * (1:{x : ℝ // 0 < x}) + 1 = y + 1 := by rw [mul_one]
      rw [e] at hy
      exact hy
    have per : ∀ p q : {x : ℝ // 0 < x}, f p = f q →
        ∀ s : {x : ℝ // 0 < x}, f (1 / p + s) = f (1 / q + s) := by
      intro p q hpq s
      obtain ⟨y, hy⟩ := surj s
      have hp := hf p y
      have hq := hf q y
      rw [hpq] at hp
      rw [hy] at hp hq
      exact hp.symm.trans hq
    have contra : ∀ A B : {x : ℝ // 0 < x}, (B:ℝ) < (A:ℝ) →
        (∀ s : {x : ℝ // 0 < x}, f (A + s) = f (B + s)) → False := by
      intro A B hlt hper
      set δ : ℝ := (A:ℝ) - (B:ℝ) with hδ
      have hδpos : 0 < δ := by rw [hδ]; linarith
      set y : {x : ℝ // 0 < x} := ⟨(B:ℝ) + 1, by have := B.2; linarith⟩ with hy
      have hyval : (y:ℝ) = (B:ℝ) + 1 := rfl
      set s : {x : ℝ // 0 < x} := ⟨(y:ℝ) - (B:ℝ), by rw [hyval]; linarith⟩ with hs
      set s' : {x : ℝ // 0 < x} := ⟨(y:ℝ) + 1 - (B:ℝ), by rw [hyval]; linarith⟩ with hs'
      set y' : {x : ℝ // 0 < x} := ⟨(y:ℝ) + δ, by have := y.2; linarith⟩ with hy'
      have hy'val : (y':ℝ) = (y:ℝ) + δ := rfl
      have e1 : B + s = y := by
        apply Subtype.ext; show (B:ℝ) + ((y:ℝ) - (B:ℝ)) = (y:ℝ); ring
      have e2 : A + s = y' := by
        apply Subtype.ext
        show (A:ℝ) + ((y:ℝ) - (B:ℝ)) = (y:ℝ) + δ
        rw [hδ]; ring
      have hfyy' : f y = f y' := by
        have := hper s; rw [e1, e2] at this; exact this.symm
      have e3 : B + s' = y + 1 := by
        apply Subtype.ext
        show (B:ℝ) + ((y:ℝ) + 1 - (B:ℝ)) = ((y:ℝ) + 1)
        ring
      have e4 : A + s' = y' + 1 := by
        apply Subtype.ext
        show (A:ℝ) + ((y:ℝ) + 1 - (B:ℝ)) = ((y':ℝ) + 1)
        rw [hy'val, hδ]; ring
      have hfy1 : f (y + 1) = f (y' + 1) := by
        have := hper s'; rw [e3, e4] at this; exact this.symm
      have hAy := hA y
      have hAy' := hA y'
      rw [hfyy'] at hAy
      rw [hfy1] at hAy
      have heq : y * f (y' + 1) = y' * f (y' + 1) := hAy.trans hAy'.symm
      have hcoe : (y:ℝ) * (f (y'+1) : ℝ) = (y':ℝ) * (f (y'+1):ℝ) := by
        have h := congrArg (Subtype.val) heq
        rw [Positive.val_mul, Positive.val_mul] at h
        exact h
      have hfpos : (0:ℝ) < (f (y'+1):ℝ) := (f (y'+1)).2
      have hyeq : (y:ℝ) = (y':ℝ) := mul_right_cancel₀ (ne_of_gt hfpos) hcoe
      rw [hy'val] at hyeq
      linarith
    have inj : Function.Injective f := by
      intro p q hpq
      by_contra hne
      have hpqr : (p:ℝ) ≠ (q:ℝ) := fun h => hne (Subtype.ext h)
      have hip : (0:ℝ) < (p:ℝ) := p.2
      have hiq : (0:ℝ) < (q:ℝ) := q.2
      have hinvr : ((1/p:{x : ℝ // 0 < x}):ℝ) ≠ ((1/q:{x : ℝ // 0 < x}):ℝ) := by
        intro h
        apply hpqr
        have e1 : ((1/p : {x : ℝ // 0 < x}):ℝ) = 1/(p:ℝ) := rfl
        have e2 : ((1/q : {x : ℝ // 0 < x}):ℝ) = 1/(q:ℝ) := rfl
        rw [e1, e2] at h
        field_simp at h
        linarith
      rcases lt_or_gt_of_ne hinvr with hlt | hgt
      · apply contra (1/q) (1/p) hlt
        intro s
        exact (per p q hpq s).symm
      · apply contra (1/p) (1/q) hgt
        intro s
        exact per p q hpq s
    set c : {x : ℝ // 0 < x} := f 1 with hc
    have hForm : ∀ x : {x : ℝ // 0 < x}, f x + 1 = 1 / x + c := by
      intro x
      have key := hf x 1
      rw [one_mul, one_mul] at key
      have hkey : f (f x + 1) = f (1 / x + c) := by rw [hc]; exact key
      exact inj hkey
    set d : ℝ := (c:ℝ) - 1 with hd
    have R : ∀ x : {x : ℝ // 0 < x}, (f x : ℝ) = 1 / (x:ℝ) + d := by
      intro x
      have h := congrArg Subtype.val (hForm x)
      rw [Positive.coe_add, Positive.coe_add] at h
      have o : ((1:{x : ℝ // 0 < x}):ℝ) = 1 := rfl
      have e1 : ((1/x : {x : ℝ // 0 < x}):ℝ) = 1/(x:ℝ) := rfl
      rw [o, e1] at h
      rw [hd]; linarith
    have hd0 : d = 0 := by
      set two : {x : ℝ // 0 < x} := ⟨2, by norm_num⟩ with htwo
      have htwoval : (two:ℝ) = 2 := rfl
      have key := hf 1 two
      have keyc := congrArg Subtype.val key
      rw [Positive.val_mul] at keyc
      rw [R (two * f 1 + 1), R (1/1 + f two)] at keyc
      have argL : ((two * f 1 + 1 : {x : ℝ // 0 < x}):ℝ) = (two:ℝ) * ((f 1 : ℝ)) + 1 := by
        rw [Positive.coe_add, Positive.val_mul]; rfl
      have argR : ((1/1 + f two : {x : ℝ // 0 < x}):ℝ) = 1/(1:ℝ) + ((f two : ℝ)) := by
        rw [Positive.coe_add]; rfl
      rw [argL, argR] at keyc
      rw [R 1, R two] at keyc
      rw [htwoval] at keyc
      have h1 : ((1:{x : ℝ // 0 < x}):ℝ) = 1 := rfl
      rw [h1] at keyc
      have hfpos : (0:ℝ) < (f 1 : ℝ) := (f 1).2
      rw [R 1, h1] at hfpos
      have hd1 : d > -1 := by simp at hfpos; linarith
      have hD : (3:ℝ) + 2*d ≠ 0 := by nlinarith
      have hLd : 2 * ((1:ℝ) / 1 + d) + 1 = 3 + 2*d := by norm_num; ring
      have hRd : (1:ℝ) / 1 + (1 / 2 + d) = (3 + 2*d)/2 := by norm_num; ring
      rw [hLd, hRd] at keyc
      rw [one_div_div] at keyc
      have expand : 2 * (1 / ((3:ℝ) + 2*d) + d) = 2 / ((3:ℝ)+2*d) + 2*d := by ring
      rw [expand] at keyc
      linarith
    funext x
    apply Subtype.ext
    show (f x : ℝ) = ((1 / x : {x : ℝ // 0 < x}) : ℝ)
    have e1 : ((1/x : {x : ℝ // 0 < x}):ℝ) = 1/(x:ℝ) := rfl
    rw [e1, R x, hd0, add_zero]
