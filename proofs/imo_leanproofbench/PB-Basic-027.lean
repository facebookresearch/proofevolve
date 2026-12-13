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
Given an acute triangle $ABC$, let $D$ and $E$ be the feet of
the altitudes from $B$ to $AC$ and $C$ to $AB$, respectively.
Let $E_{1}$ and $E_{2}$ be the reflections of $E$ with respect
to $AC$ and $BC$, respectively. If $X$ (not equal to $C$) is an
intersection point of the circumcircle of $\triangle CE_{1}E_{2}$
and $AC$, and $O$ is the circumcenter of $\triangle CE_{1}E_{2}$,
prove that $XO$ is perpendicular to $DE$.
-/
open Real Affine Simplex EuclideanGeometry
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem PBBasic027
    (A B C : ℝ²) (tri : AffineIndependent ℝ ![A, B, C])
    (acute : AcuteAngled ⟨![A, B, C], tri⟩) :
    let D := altitudeFoot ⟨![A, B, C], tri⟩ 1
    let E := altitudeFoot ⟨![A, B, C], tri⟩ 2
    let E₁ := reflection (affineSpan ℝ {A, C}) E
    let E₂ := reflection (affineSpan ℝ {B, C}) E
    ∀ X : ℝ², X ≠ C → Cospherical {X, C, E₁, E₂} → Collinear ℝ {X, A, C} →
    ∀ (tri2 : AffineIndependent ℝ ![C, E₁, E₂]),
    let O := circumcenter ⟨![C, E₁, E₂], tri2⟩
    (affineSpan ℝ {X, O}).direction ⟂ (affineSpan ℝ {D, E}).direction := by
  intro D E E₁ E₂ X hXC hcosph hcol tri2 O
  -- reduce to inner product ⟨X - O, D - E⟩ = 0
  suffices hmain : @inner ℝ ℝ² _ (X -ᵥ O) (D -ᵥ E) = 0 by
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      Submodule.isOrtho_span]
    intro u hu v hv
    rw [Set.mem_singleton_iff] at hu hv
    subst hu; subst hv
    exact hmain
  -- ============ setup ============
  set S : Triangle ℝ ℝ² := ⟨![A, B, C], tri⟩ with hS
  have hpA : S.points 0 = A := rfl
  have hpB : S.points 1 = B := rfl
  have hpC : S.points 2 = C := rfl
  have hDdef : D = S.altitudeFoot 1 := rfl
  have hEdef : E = S.altitudeFoot 2 := rfl
  set T : Triangle ℝ ℝ² := ⟨![C, E₁, E₂], tri2⟩ with hT
  have hOdef : O = T.circumcenter := rfl
  -- basic distinctness
  have hinj : Function.Injective (![A, B, C] : Fin 3 → ℝ²) := tri.injective
  have hAC : A ≠ C := fun h => by
    have := hinj (show (![A,B,C]) 0 = (![A,B,C]) 2 from h); simp at this
  have hBC : B ≠ C := fun h => by
    have := hinj (show (![A,B,C]) 1 = (![A,B,C]) 2 from h); simp at this
  have hAB : A ≠ B := fun h => by
    have := hinj (show (![A,B,C]) 0 = (![A,B,C]) 1 from h); simp at this
  have hiaa : (0:ℝ) < @inner ℝ ℝ² _ (A -ᵥ C) (A -ᵥ C) := by
    rw [real_inner_self_eq_norm_sq]
    have : A -ᵥ C ≠ 0 := by rw [vsub_ne_zero]; exact hAC
    positivity
  -- ============ F2': X on line AC and cospherical ⇒ ⟨X-C,A-C⟩ = 2⟨O-C,A-C⟩ ============
  obtain ⟨s, hs⟩ : ∃ s : ℝ, X -ᵥ C = s • (A -ᵥ C) := by
    rw [collinear_iff_of_mem (show C ∈ ({X, A, C} : Set ℝ²) by right; right; rfl)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rX, hrX⟩ := hv X (by left; rfl)
    obtain ⟨rA, hrA⟩ := hv A (by right; left; rfl)
    have hrA0 : rA ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_vadd] at hrA; exact hAC hrA
    refine ⟨rX / rA, ?_⟩
    rw [eq_vadd_iff_vsub_eq] at hrX hrA
    rw [hrX, hrA, smul_smul]
    field_simp
  have hdistXO : dist X O = dist C O := by
    have hspan : affineSpan ℝ (Set.range T.points) = ⊤ := by
      apply T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      simp [finrank_euclideanSpace]
    rw [Cospherical] at hcosph
    obtain ⟨ctr, r, hr⟩ := hcosph
    have hrX : dist X ctr = r := hr X (by simp)
    have hrC : dist C ctr = r := hr C (by simp)
    have hrE1 : dist E₁ ctr = r := hr E₁ (by simp)
    have hrE2 : dist E₂ ctr = r := hr E₂ (by simp)
    have hctrO : ctr = T.circumcenter := by
      apply T.eq_circumcenter_of_dist_eq
      · rw [hspan]; exact AffineSubspace.mem_top ℝ ℝ² ctr
      · intro i
        fin_cases i
        · show dist C ctr = r; exact hrC
        · show dist E₁ ctr = r; exact hrE1
        · show dist E₂ ctr = r; exact hrE2
    rw [hOdef, ← hctrO, hrX, hrC]
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hs
    exact hXC (by rwa [vsub_eq_zero_iff_eq] at hs)
  have hF2 : @inner ℝ ℝ² _ (X -ᵥ C) (A -ᵥ C) = 2 * @inner ℝ ℝ² _ (O -ᵥ C) (A -ᵥ C) := by
    have hd2 : dist X O ^ 2 = dist C O ^ 2 := by rw [hdistXO]
    rw [dist_eq_norm_vsub ℝ² X O, dist_eq_norm_vsub ℝ² C O] at hd2
    have hXO : X -ᵥ O = (X -ᵥ C) - (O -ᵥ C) := by rw [vsub_sub_vsub_cancel_right]
    have hCO : C -ᵥ O = -(O -ᵥ C) := by rw [neg_vsub_eq_vsub_rev]
    rw [hXO, hCO] at hd2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hd2
    simp only [inner_sub_left, inner_sub_right, inner_neg_neg] at hd2
    rw [real_inner_comm (X -ᵥ C) (O -ᵥ C)] at hd2
    have hkey : @inner ℝ ℝ² _ (X -ᵥ C) (X -ᵥ C) = 2 * @inner ℝ ℝ² _ (X -ᵥ C) (O -ᵥ C) := by
      linarith [hd2]
    rw [hs] at hkey ⊢
    simp only [inner_smul_left, inner_smul_right, conj_trivial] at hkey ⊢
    have hcomm : @inner ℝ ℝ² _ (O -ᵥ C) (A -ᵥ C) = @inner ℝ ℝ² _ (A -ᵥ C) (O -ᵥ C) :=
      real_inner_comm _ _
    rw [hcomm]
    have hc : s * (s * @inner ℝ ℝ² _ (A -ᵥ C) (A -ᵥ C))
        = s * (2 * @inner ℝ ℝ² _ (A -ᵥ C) (O -ᵥ C)) := by rw [hkey]; ring
    have := mul_left_cancel₀ hs0 hc
    linarith [this]
  -- ============ circumcenter equidistances, reflection facts ============
  have hcircE1 : dist C O = dist E₁ O := by
    rw [hOdef]
    rw [show C = T.points 0 from rfl, show E₁ = T.points 1 from rfl]
    rw [T.dist_circumcenter_eq_circumradius 0, T.dist_circumcenter_eq_circumradius 1]
  have hcircE2 : dist C O = dist E₂ O := by
    rw [hOdef]
    rw [show C = T.points 0 from rfl, show E₂ = T.points 2 from rfl]
    rw [T.dist_circumcenter_eq_circumradius 0, T.dist_circumcenter_eq_circumradius 2]
  have hE1dist : dist E₁ C = dist E C := by
    have hmem : C ∈ affineSpan ℝ ({A, C} : Set ℝ²) := mem_affineSpan ℝ (by right; rfl)
    have h : dist C E₁ = dist C E := dist_reflection_eq_of_mem (affineSpan ℝ ({A, C} : Set ℝ²)) hmem E
    rw [dist_comm E₁ C, dist_comm E C]; exact h
  have hE2dist : dist E₂ C = dist E C := by
    have hmem : C ∈ affineSpan ℝ ({B, C} : Set ℝ²) := mem_affineSpan ℝ (by right; rfl)
    have h : dist C E₂ = dist C E := dist_reflection_eq_of_mem (affineSpan ℝ ({B, C} : Set ℝ²)) hmem E
    rw [dist_comm E₂ C, dist_comm E C]; exact h
  obtain ⟨μ, hE1eq, hμ⟩ :
      ∃ μ : ℝ, E₁ -ᵥ C = (2 * μ) • (A -ᵥ C) - (E -ᵥ C)
        ∧ μ * @inner ℝ ℝ² _ (A -ᵥ C) (A -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (A -ᵥ C) := by
    set L := affineSpan ℝ ({A, C} : Set ℝ²)
    have hCmem : C ∈ L := mem_affineSpan ℝ (by right; rfl)
    haveI : Nonempty L := ⟨⟨C, hCmem⟩⟩
    set p := (orthogonalProjection L E : ℝ²) with hp
    have hpmem : p ∈ L := orthogonalProjection_mem E
    have hdir : p -ᵥ C ∈ (ℝ ∙ (A -ᵥ C)) := by
      have : p -ᵥ C ∈ L.direction := AffineSubspace.vsub_mem_direction hpmem hCmem
      rwa [direction_affineSpan, vectorSpan_pair] at this
    rw [Submodule.mem_span_singleton] at hdir
    obtain ⟨μ, hμv0⟩ := hdir
    have hμv : p -ᵥ C = μ • (A -ᵥ C) := hμv0.symm
    refine ⟨μ, ?_, ?_⟩
    · show (reflection L E) -ᵥ C = (2 * μ) • (A -ᵥ C) - (E -ᵥ C)
      have hr : (reflection L E : ℝ²) = (p -ᵥ E) +ᵥ p := by rw [reflection_apply']
      rw [hr, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right p E C, hμv]; module
    · have hAmem : A ∈ L := mem_affineSpan ℝ (by left; rfl)
      have hACdir : A -ᵥ C ∈ L.direction := AffineSubspace.vsub_mem_direction hAmem hCmem
      have hperp0 : @inner ℝ ℝ² _ (A -ᵥ C) (E -ᵥ p) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hACdir
          (vsub_orthogonalProjection_mem_direction_orthogonal L E)
      have hEp : E -ᵥ p = (E -ᵥ C) - μ • (A -ᵥ C) := by rw [← hμv, vsub_sub_vsub_cancel_right]
      rw [hEp, inner_sub_right, inner_smul_right] at hperp0
      linarith [hperp0, real_inner_comm (E -ᵥ C) (A -ᵥ C)]
  obtain ⟨ν, hE2eq, hν⟩ :
      ∃ ν : ℝ, E₂ -ᵥ C = (2 * ν) • (B -ᵥ C) - (E -ᵥ C)
        ∧ ν * @inner ℝ ℝ² _ (B -ᵥ C) (B -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (B -ᵥ C) := by
    set L := affineSpan ℝ ({B, C} : Set ℝ²)
    have hCmem : C ∈ L := mem_affineSpan ℝ (by right; rfl)
    haveI : Nonempty L := ⟨⟨C, hCmem⟩⟩
    set p := (orthogonalProjection L E : ℝ²) with hp
    have hpmem : p ∈ L := orthogonalProjection_mem E
    have hdir : p -ᵥ C ∈ (ℝ ∙ (B -ᵥ C)) := by
      have : p -ᵥ C ∈ L.direction := AffineSubspace.vsub_mem_direction hpmem hCmem
      rwa [direction_affineSpan, vectorSpan_pair] at this
    rw [Submodule.mem_span_singleton] at hdir
    obtain ⟨ν, hνv0⟩ := hdir
    have hνv : p -ᵥ C = ν • (B -ᵥ C) := hνv0.symm
    refine ⟨ν, ?_, ?_⟩
    · show (reflection L E) -ᵥ C = (2 * ν) • (B -ᵥ C) - (E -ᵥ C)
      have hr : (reflection L E : ℝ²) = (p -ᵥ E) +ᵥ p := by rw [reflection_apply']
      rw [hr, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right p E C, hνv]; module
    · have hBmem : B ∈ L := mem_affineSpan ℝ (by left; rfl)
      have hBCdir : B -ᵥ C ∈ L.direction := AffineSubspace.vsub_mem_direction hBmem hCmem
      have hperp0 : @inner ℝ ℝ² _ (B -ᵥ C) (E -ᵥ p) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hBCdir
          (vsub_orthogonalProjection_mem_direction_orthogonal L E)
      have hEp : E -ᵥ p = (E -ᵥ C) - ν • (B -ᵥ C) := by rw [← hνv, vsub_sub_vsub_cancel_right]
      rw [hEp, inner_sub_right, inner_smul_right] at hperp0
      linarith [hperp0, real_inner_comm (E -ᵥ C) (B -ᵥ C)]
  have hE1circ : 4 * μ * @inner ℝ ℝ² _ (O -ᵥ C) (A -ᵥ C)
      - 2 * @inner ℝ ℝ² _ (O -ᵥ C) (E -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) := by
    have hd2 : dist C O ^ 2 = dist E₁ O ^ 2 := by rw [hcircE1]
    rw [dist_eq_norm_vsub ℝ² C O, dist_eq_norm_vsub ℝ² E₁ O] at hd2
    have hCO : C -ᵥ O = -(O -ᵥ C) := by rw [neg_vsub_eq_vsub_rev]
    have hE1O : E₁ -ᵥ O = (E₁ -ᵥ C) - (O -ᵥ C) := by rw [vsub_sub_vsub_cancel_right]
    rw [hCO, hE1O] at hd2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hd2
    simp only [inner_neg_neg, inner_sub_left, inner_sub_right] at hd2
    have hE1sq : @inner ℝ ℝ² _ (E₁ -ᵥ C) (E₁ -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        ← dist_eq_norm_vsub ℝ² E₁ C, ← dist_eq_norm_vsub ℝ² E C, hE1dist]
    have hkey : 2 * @inner ℝ ℝ² _ (O -ᵥ C) (E₁ -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) := by
      rw [← hE1sq]; linarith [hd2, real_inner_comm (O -ᵥ C) (E₁ -ᵥ C)]
    rw [hE1eq, inner_sub_right, inner_smul_right] at hkey
    linarith [hkey]
  have hE2circ : 4 * ν * @inner ℝ ℝ² _ (O -ᵥ C) (B -ᵥ C)
      - 2 * @inner ℝ ℝ² _ (O -ᵥ C) (E -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) := by
    have hd2 : dist C O ^ 2 = dist E₂ O ^ 2 := by rw [hcircE2]
    rw [dist_eq_norm_vsub ℝ² C O, dist_eq_norm_vsub ℝ² E₂ O] at hd2
    have hCO : C -ᵥ O = -(O -ᵥ C) := by rw [neg_vsub_eq_vsub_rev]
    have hE2O : E₂ -ᵥ O = (E₂ -ᵥ C) - (O -ᵥ C) := by rw [vsub_sub_vsub_cancel_right]
    rw [hCO, hE2O] at hd2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hd2
    simp only [inner_neg_neg, inner_sub_left, inner_sub_right] at hd2
    have hE2sq : @inner ℝ ℝ² _ (E₂ -ᵥ C) (E₂ -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        ← dist_eq_norm_vsub ℝ² E₂ C, ← dist_eq_norm_vsub ℝ² E C, hE2dist]
    have hkey : 2 * @inner ℝ ℝ² _ (O -ᵥ C) (E₂ -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) := by
      rw [← hE2sq]; linarith [hd2, real_inner_comm (O -ᵥ C) (E₂ -ᵥ C)]
    rw [hE2eq, inner_sub_right, inner_smul_right] at hkey
    linarith [hkey]
  have hEperp : @inner ℝ ℝ² _ (E -ᵥ C) (B -ᵥ A) = 0 := by
    have h1 : @inner ℝ ℝ² _ (S.points 2 -ᵥ S.points 0) (S.points 2 -ᵥ S.altitudeFoot 2)
        = S.height 2 ^ 2 := S.inner_vsub_vsub_altitudeFoot_eq_height_sq (i := 2) (j := 0) (by decide)
    have h2 : @inner ℝ ℝ² _ (S.points 2 -ᵥ S.points 1) (S.points 2 -ᵥ S.altitudeFoot 2)
        = S.height 2 ^ 2 := S.inner_vsub_vsub_altitudeFoot_eq_height_sq (i := 2) (j := 1) (by decide)
    rw [hpC, hpA, ← hEdef] at h1
    rw [hpC, hpB, ← hEdef] at h2
    have h3 : @inner ℝ ℝ² _ ((C -ᵥ A) - (C -ᵥ B)) (C -ᵥ E) = 0 := by
      rw [inner_sub_left]; linarith [h1, h2]
    rw [vsub_sub_vsub_cancel_left] at h3
    have h4 : @inner ℝ ℝ² _ (B -ᵥ A) (E -ᵥ C) = 0 := by
      have : (E -ᵥ C) = -(C -ᵥ E) := by rw [neg_vsub_eq_vsub_rev]
      rw [this, inner_neg_right, h3, neg_zero]
    rw [real_inner_comm] at h4; exact h4
  have hEAB : @inner ℝ ℝ² _ (E -ᵥ C) (A -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (B -ᵥ C) := by
    have : (B -ᵥ A) = (B -ᵥ C) - (A -ᵥ C) := by rw [vsub_sub_vsub_cancel_right]
    rw [this, inner_sub_right] at hEperp
    linarith [hEperp]
  have hF1 : 2 * @inner ℝ ℝ² _ (X -ᵥ O) (E -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) := by
    have hXOe : @inner ℝ ℝ² _ (X -ᵥ O) (E -ᵥ C)
        = @inner ℝ ℝ² _ (X -ᵥ C) (E -ᵥ C) - @inner ℝ ℝ² _ (O -ᵥ C) (E -ᵥ C) := by
      have hsub : X -ᵥ O = (X -ᵥ C) - (O -ᵥ C) := by rw [vsub_sub_vsub_cancel_right]
      rw [hsub, inner_sub_left]
    rw [hXOe]
    rw [hs, inner_smul_left]
    simp only [conj_trivial]
    have hAEcomm : @inner ℝ ℝ² _ (A -ᵥ C) (E -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (A -ᵥ C) :=
      real_inner_comm _ _
    rw [hAEcomm]
    have hF2s : s * @inner ℝ ℝ² _ (A -ᵥ C) (A -ᵥ C) = 2 * @inner ℝ ℝ² _ (O -ᵥ C) (A -ᵥ C) := by
      have := hF2
      rw [hs, inner_smul_left] at this
      simp only [conj_trivial] at this
      linarith [this]
    linear_combination hE1circ + (-2 * s) * hμ + (2 * μ) * hF2s
  obtain ⟨tD, htD⟩ : ∃ t : ℝ, D -ᵥ C = t • (A -ᵥ C) := by
    have himg : S.points '' {(1:Fin 3)}ᶜ = {A, C} := by
      ext w; simp only [hS, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i <;>
          first | (exact absurd rfl hi) | (exact Or.inl rfl) | (exact Or.inr rfl)
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    have hFmem : S.altitudeFoot 1 ∈ affineSpan ℝ ({A, C} : Set ℝ²) := by
      rw [← himg]; exact S.altitudeFoot_mem_affineSpan_image_compl 1
    have hdir : D -ᵥ C ∈ vectorSpan ℝ ({A, C} : Set ℝ²) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hFmem (mem_affineSpan ℝ (by right; rfl))
    rw [vectorSpan_pair] at hdir
    rw [Submodule.mem_span_singleton] at hdir
    obtain ⟨r, hr⟩ := hdir
    exact ⟨r, hr.symm⟩
  have hDperp : @inner ℝ ℝ² _ (B -ᵥ D) (A -ᵥ C) = 0 := by
    have h1 : @inner ℝ ℝ² _ (S.points 1 -ᵥ S.points 0) (S.points 1 -ᵥ S.altitudeFoot 1)
        = S.height 1 ^ 2 := S.inner_vsub_vsub_altitudeFoot_eq_height_sq (i := 1) (j := 0) (by decide)
    have h2 : @inner ℝ ℝ² _ (S.points 1 -ᵥ S.points 2) (S.points 1 -ᵥ S.altitudeFoot 1)
        = S.height 1 ^ 2 := S.inner_vsub_vsub_altitudeFoot_eq_height_sq (i := 1) (j := 2) (by decide)
    rw [hpB, hpA, ← hDdef] at h1
    rw [hpB, hpC, ← hDdef] at h2
    have h3 : @inner ℝ ℝ² _ ((B -ᵥ A) - (B -ᵥ C)) (B -ᵥ D) = 0 := by
      rw [inner_sub_left]; linarith [h1, h2]
    rw [vsub_sub_vsub_cancel_left] at h3
    have h4 : @inner ℝ ℝ² _ (A -ᵥ C) (B -ᵥ D) = 0 := by
      have : (A -ᵥ C) = -(C -ᵥ A) := by rw [neg_vsub_eq_vsub_rev]
      rw [this, inner_neg_left, h3, neg_zero]
    rw [real_inner_comm] at h4; exact h4
  have hR2 : tD * @inner ℝ ℝ² _ (A -ᵥ C) (A -ᵥ C) = @inner ℝ ℝ² _ (A -ᵥ C) (B -ᵥ C) := by
    have hBD : B -ᵥ D = (B -ᵥ C) - (D -ᵥ C) := by rw [vsub_sub_vsub_cancel_right]
    rw [hBD, htD, inner_sub_left, inner_smul_left] at hDperp
    simp only [conj_trivial] at hDperp
    linarith [hDperp, real_inner_comm (A -ᵥ C) (B -ᵥ C), real_inner_comm (B -ᵥ C) (A -ᵥ C)]
  obtain ⟨lam, hEdec⟩ : ∃ l : ℝ, E -ᵥ C = (1 - l) • (A -ᵥ C) + l • (B -ᵥ C) := by
    have himg : S.points '' {(2:Fin 3)}ᶜ = {A, B} := by
      ext w; simp only [hS, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i <;>
          first | (exact absurd rfl hi) | (exact Or.inl rfl) | (exact Or.inr rfl)
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
    have hFmem : S.altitudeFoot 2 ∈ affineSpan ℝ ({A, B} : Set ℝ²) := by
      rw [← himg]; exact S.altitudeFoot_mem_affineSpan_image_compl 2
    have hdir : E -ᵥ A ∈ vectorSpan ℝ ({A, B} : Set ℝ²) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hFmem (mem_affineSpan ℝ (by left; rfl))
    rw [vectorSpan_pair, Submodule.mem_span_singleton] at hdir
    obtain ⟨l, hl⟩ := hdir
    refine ⟨-l, ?_⟩
    have hEA : E -ᵥ A = l • (A -ᵥ B) := hl.symm
    have : E -ᵥ C = (E -ᵥ A) + (A -ᵥ C) := by rw [vsub_add_vsub_cancel]
    rw [this, hEA]
    have hAB : A -ᵥ B = (A -ᵥ C) - (B -ᵥ C) := by rw [vsub_sub_vsub_cancel_right]
    rw [hAB]; module
  have hEC : E ≠ C := by
    have := S.ne_altitudeFoot 2
    rw [hpC] at this; rw [hEdef]; exact fun h => this h.symm
  have hiee_pos : (0:ℝ) < @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) := by
    rw [real_inner_self_eq_norm_sq]
    have : E -ᵥ C ≠ 0 := by rw [vsub_ne_zero]; exact hEC
    positivity
  have hGG : 2 * tD * @inner ℝ ℝ² _ (O -ᵥ C) (A -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) := by
    set iaa := @inner ℝ ℝ² _ (A -ᵥ C) (A -ᵥ C) with hiaadef
    set ibb := @inner ℝ ℝ² _ (B -ᵥ C) (B -ᵥ C) with hibbdef
    set iab := @inner ℝ ℝ² _ (A -ᵥ C) (B -ᵥ C) with hiabdef
    set iee := @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) with hieedef
    set iOA := @inner ℝ ℝ² _ (O -ᵥ C) (A -ᵥ C) with hiOAdef
    set iOB := @inner ℝ ℝ² _ (O -ᵥ C) (B -ᵥ C) with hiOBdef
    set iOE := @inner ℝ ℝ² _ (O -ᵥ C) (E -ᵥ C) with hiOEdef
    set iEA := @inner ℝ ℝ² _ (E -ᵥ C) (A -ᵥ C) with hiEAdef
    set iEB := @inner ℝ ℝ² _ (E -ᵥ C) (B -ᵥ C) with hiEBdef
    have hdiOE : iOE = (1 - lam) * iOA + lam * iOB := by
      rw [hiOEdef, hEdec, inner_add_right, inner_smul_right, inner_smul_right]
    have hdiEA : iEA = (1 - lam) * iaa + lam * iab := by
      rw [hiEAdef, hiaadef, hiabdef, hEdec, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      rw [real_inner_comm (A -ᵥ C) (B -ᵥ C)]
    have hdiEB : iEB = (1 - lam) * iab + lam * ibb := by
      rw [hiEBdef, hiabdef, hibbdef, hEdec, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
    have hdiee : iee = (1 - lam) * iEA + lam * iEB := by
      rw [hieedef, hiEAdef, hiEBdef]
      nth_rewrite 2 [hEdec]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hEABs : iEA = iEB := by
      rw [hiEAdef, hiEBdef]; exact hEAB
    have hm1 : iEA = iee := by rw [hdiee, ← hEABs]; ring
    have hm2 : iEB = iee := by rw [← hEABs, hm1]
    have hdet : iaa * lam - iaa - ibb * lam + 2 * iee = iab := by
      have e1 : iee = (1 - lam) * iaa + lam * iab := by rw [← hm1, hdiEA]
      have e2 : iee = (1 - lam) * iab + lam * ibb := by rw [← hm2, hdiEB]
      linarith [e1, e2]
    have hμs : μ * iaa = iEA := by rw [hiaadef, hiEAdef]; exact hμ
    have hνs : ν * ibb = iEB := by rw [hibbdef, hiEBdef]; exact hν
    have hE1s : 4 * μ * iOA - 2 * iOE = iee := by
      rw [hiOAdef, hiOEdef, hieedef]; exact hE1circ
    have hE2s : 4 * ν * iOB - 2 * iOE = iee := by
      rw [hiOBdef, hiOEdef, hieedef]; exact hE2circ
    have hP1 : 4 * iee * iOA - 2 * iaa * ((1 - lam) * iOA + lam * iOB) = iaa * iee := by
      rw [← hdiOE]
      have : iaa * (4 * μ * iOA - 2 * iOE) = iaa * iee := by rw [hE1s]
      have hμe : μ * iaa = iee := by rw [hμs, hm1]
      linear_combination this + (-4) * iOA * hμe
    have hP2 : 4 * iee * iOB - 2 * ibb * ((1 - lam) * iOA + lam * iOB) = ibb * iee := by
      rw [← hdiOE]
      have : ibb * (4 * ν * iOB - 2 * iOE) = ibb * iee := by rw [hE2s]
      have hνe : ν * ibb = iee := by rw [hνs, hm2]
      linear_combination this + (-4) * iOB * hνe
    have hiee_ne : iee ≠ 0 := ne_of_gt (by rw [hieedef] at hiee_pos ⊢; exact hiee_pos)
    have hbig : 2 * iee * (2 * iab * iOA - iaa * iee) = 0 := by
      linear_combination (2 * iee - ibb * lam) * hP1 + iaa * lam * hP2 + (-4 * iee * iOA) * hdet
    have hclub : 2 * iab * iOA = iaa * iee := by
      have h2 : (2 : ℝ) * iee ≠ 0 := by
        intro h; apply hiee_ne; linarith [h]
      have := (mul_eq_zero.mp hbig).resolve_left h2
      linarith [this]
    have hR2s : tD * iaa = iab := by rw [hiaadef, hiabdef]; exact hR2
    have hiaa_ne : iaa ≠ 0 := ne_of_gt (by rw [hiaadef] at hiaa ⊢; exact hiaa)
    have : iaa * (2 * tD * iOA) = iaa * iee := by
      have : iaa * (2 * tD * iOA) = 2 * (tD * iaa) * iOA := by ring
      rw [this, hR2s, hclub]
    have hfin : 2 * tD * iOA = iee := mul_left_cancel₀ hiaa_ne this
    rw [hiOAdef, hieedef] at hfin
    exact hfin
  have hexp : @inner ℝ ℝ² _ (X -ᵥ O) (D -ᵥ E)
      = @inner ℝ ℝ² _ (X -ᵥ O) (D -ᵥ C) - @inner ℝ ℝ² _ (X -ᵥ O) (E -ᵥ C) := by
    rw [← inner_sub_right]; congr 1; rw [vsub_sub_vsub_cancel_right]
  have hXOa : @inner ℝ ℝ² _ (X -ᵥ O) (A -ᵥ C) = @inner ℝ ℝ² _ (O -ᵥ C) (A -ᵥ C) := by
    have hsub : X -ᵥ O = (X -ᵥ C) - (O -ᵥ C) := by rw [vsub_sub_vsub_cancel_right]
    rw [hsub, inner_sub_left, hF2]; ring
  have hXOD : @inner ℝ ℝ² _ (X -ᵥ O) (D -ᵥ C) = tD * @inner ℝ ℝ² _ (O -ᵥ C) (A -ᵥ C) := by
    rw [htD, inner_smul_right, hXOa]
  rw [hexp, hXOD]
  have h1 : @inner ℝ ℝ² _ (X -ᵥ O) (E -ᵥ C) = @inner ℝ ℝ² _ (E -ᵥ C) (E -ᵥ C) / 2 := by
    linarith [hF1]
  rw [h1]
  linarith [hGG]
