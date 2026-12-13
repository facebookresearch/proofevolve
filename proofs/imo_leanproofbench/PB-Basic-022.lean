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
Let $S = \{ 0, 1, 2^{2024}, 3^{2024}, \ldots \}$ be the set of all perfect 2024-th powers. Find all polynomials $P$ with integer coefficients such that $P(x) = s$ has an integer solution $x$ for every $s \in S$.

Solution: $P(x) = (x - a)^d or P(x) = (-x - a)^d$, where $d | 2024$.
-/
open Polynomial

theorem PBBasic022 :
    {P : ℤ[X] | ∀ n ≥ 0, ∃ x, P.eval x = n ^ 2024} =
      {(X - C a) ^ d | (a : ℤ) (d : ℕ) (_ : d ∣ 2024)}
        ∪ {(- X - C a) ^ d | (a : ℤ) (d : ℕ) (_ : d ∣ 2024)} := by
    -- ===== Backward direction helper lemmas (inlined as `have`) =====
    have lem_bwd1 : ∀ (a : ℤ) (d : ℕ) (_ : d ∣ 2024),
        ∀ n ≥ 0, ∃ x, ((X - C a) ^ d).eval x = n ^ 2024 := by
      intro a d hd n hn
      obtain ⟨k, hk⟩ := hd
      refine ⟨n ^ k + a, ?_⟩
      simp only [eval_pow, eval_sub, eval_X, eval_C]
      rw [add_sub_cancel_right, ← pow_mul, hk, mul_comm]
    have lem_bwd2 : ∀ (a : ℤ) (d : ℕ) (_ : d ∣ 2024),
        ∀ n ≥ 0, ∃ x, ((- X - C a) ^ d).eval x = n ^ 2024 := by
      intro a d hd n _
      obtain ⟨k, hk⟩ := hd
      refine ⟨-a - n ^ k, ?_⟩
      simp only [eval_pow, eval_sub, eval_neg, eval_X, eval_C]
      have h : -(-a - n ^ k) - a = n ^ k := by ring
      rw [h, ← pow_mul, mul_comm k d, ← hk]
    -- ===== Forward direction helper lemmas (inlined as `have`) =====
    have prime_fiber : ∀ (P : ℤ[X]) (c : ℤ), P.eval c = 0 →
        (∀ (n : ℤ), n ≥ 0 → ∃ (x : ℤ), P.eval x = n ^ 2024) →
        ∀ p : ℕ, Nat.Prime p →
          ∃ (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧ r ≤ 2024 ∧
            P.eval (c + ε * (p : ℤ) ^ r) = (p : ℤ) ^ 2024 := by
      intro P c hc hP p hp
      have hp_pos : (p : ℤ) ≥ 0 := by positivity
      obtain ⟨x, hx⟩ := hP (p : ℤ) hp_pos
      have h_dvd : x - c ∣ P.eval x - P.eval c := Polynomial.sub_dvd_eval_sub x c P
      rw [hc, sub_zero, hx] at h_dvd
      have h_dvd2 : (x - c).natAbs ∣ p ^ 2024 := by
        have hh : (x - c).natAbs ∣ ((p : ℤ) ^ 2024).natAbs := Int.natAbs_dvd_natAbs.mpr h_dvd
        have he : ((p : ℤ) ^ 2024).natAbs = p ^ 2024 := by rw [Int.natAbs_pow]; simp
        rwa [he] at hh
      have hp3 : p ^ 2024 ≠ 0 := pow_ne_zero _ hp.pos.ne'
      obtain ⟨r, hr_le, hr_eq⟩ :=
        (Nat.mem_divisors_prime_pow hp 2024).mp (Nat.mem_divisors.mpr ⟨h_dvd2, hp3⟩)
      have h_cases : x - c = (p : ℤ) ^ r ∨ x - c = -((p : ℤ) ^ r) := by
        have hpr : (x - c).natAbs = p ^ r := hr_eq
        have hpos : ((p : ℤ) ^ r) = ((p ^ r : ℕ) : ℤ) := by push_cast; ring
        rcases Int.natAbs_eq (x - c) with heq | heq
        · left; rw [heq, hpr, hpos]
        · right; rw [heq, hpr, hpos]
      rcases h_cases with hpos | hneg
      · exact ⟨1, r, Or.inl rfl, hr_le,
          by rw [show c + (1 : ℤ) * (p : ℤ) ^ r = x by rw [one_mul]; omega, hx]⟩
      · exact ⟨-1, r, Or.inr rfl, hr_le,
          by rw [show c + (-1 : ℤ) * (p : ℤ) ^ r = x by omega, hx]⟩
    have infinite_fiber : ∀ (P : ℤ[X]) (c : ℤ),
        (∀ p : ℕ, Nat.Prime p →
          ∃ (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧ r ≤ 2024 ∧
            P.eval (c + ε * (p : ℤ) ^ r) = (p : ℤ) ^ 2024) →
        ∃ (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧ r ≤ 2024 ∧
          Set.Infinite {s : ℤ | P.eval (c + ε * s ^ r) = s ^ 2024} := by
      classical
      intro P c h
      haveI : Infinite {p : ℕ // Nat.Prime p} :=
        Set.infinite_coe_iff.mpr Nat.infinite_setOf_prime
      choose ε r hε hr hfib using h
      let f : {p : ℕ // Nat.Prime p} → Bool × Fin 2025 :=
        fun p => (decide (ε p.1 p.2 = 1), ⟨r p.1 p.2, by have := hr p.1 p.2; omega⟩)
      obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
      haveI hyI : Infinite ↑(f ⁻¹' {y}) := hy
      rw [Set.infinite_coe_iff] at hy
      obtain ⟨p0, hp0mem⟩ := hy.nonempty
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp0mem
      refine ⟨ε p0.1 p0.2, r p0.1 p0.2, hε p0.1 p0.2, hr p0.1 p0.2, ?_⟩
      refine Set.infinite_of_injective_forall_mem
        (f := fun (p : (f ⁻¹' {y})) => ((p.1.1 : ℤ))) ?_ ?_
      · intro a b hab
        simp only at hab
        have : a.1.1 = b.1.1 := by exact_mod_cast hab
        exact Subtype.ext (Subtype.ext this)
      · intro p
        have hpmem := p.2
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hpmem
        have hsame : f p.1 = f p0 := by rw [hpmem, hp0mem]
        simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hsame
        obtain ⟨hεeq, hreq⟩ := hsame
        have hεmatch : ε p.1.1 p.1.2 = ε p0.1 p0.2 := by
          rcases hε p.1.1 p.1.2 with h1 | h1 <;> rcases hε p0.1 p0.2 with h2 | h2 <;>
            rw [h1, h2] <;> rw [h1, h2] at hεeq <;> simp_all
        show P.eval (c + ε p0.1 p0.2 * (p.1.1 : ℤ) ^ r p0.1 p0.2) = (p.1.1 : ℤ) ^ 2024
        rw [← hεmatch, ← hreq]
        exact hfib p.1.1 p.1.2
    have comp_pow : ∀ (P : ℤ[X]) (c ε : ℤ) (r : ℕ),
        Set.Infinite {s : ℤ | P.eval (c + ε * s ^ r) = s ^ 2024} →
        P.comp (C c + C ε * X ^ r) = X ^ 2024 := by
      intro P c ε r h_inf
      have h_eq : {s : ℤ | P.eval (c + ε * s ^ r) = s ^ 2024}
          = {x : ℤ | (P.comp (C c + C ε * X ^ r) - X ^ 2024).IsRoot x} := by
        ext x
        simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      rw [h_eq] at h_inf
      by_contra h_neq
      have h_sub_neq : P.comp (C c + C ε * X ^ r) - X ^ 2024 ≠ 0 :=
        fun h_zero => h_neq (sub_eq_zero.mp h_zero)
      exact h_inf (Polynomial.finite_setOf_isRoot h_sub_neq)
    have shift_comp : ∀ (P : ℤ[X]) (c ε : ℤ) (r : ℕ),
        P.comp (C c + C ε * X ^ r) = X ^ 2024 →
        (P.comp (X + C c)).comp (C ε * X ^ r) = X ^ 2024 := by
      intro P c ε r h
      rw [Polynomial.comp_assoc]
      have h1 : (X + C c).comp (C ε * X ^ r) = C c + C ε * X ^ r := by
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
      rw [h1, h]
    have comp_eq_pow : ∀ (Q : ℤ[X]) (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) →
        Q.comp (C ε * X ^ r) = X ^ 2024 →
        ∃ (d : ℕ), d ∣ 2024 ∧ Q = (C ε * X) ^ d := by
      intro Q ε r hε h
      have he0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
      have he2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
      have hin_deg : (C ε * X ^ r : ℤ[X]).natDegree = r := by
        rw [natDegree_C_mul he0, natDegree_X_pow]
      have hdeg : Q.natDegree * (C ε * X ^ r : ℤ[X]).natDegree = 2024 := by
        have hcd := (Polynomial.natDegree_comp (p := Q) (q := C ε * X ^ r))
        rw [h, natDegree_X_pow] at hcd
        exact hcd.symm
      rw [hin_deg] at hdeg
      set d := Q.natDegree with hd_def
      refine ⟨d, ⟨r, hdeg.symm⟩, ?_⟩
      have hrd : r * d = 2024 := by rw [mul_comm]; exact hdeg
      have hS_comp : (((C ε * X) ^ d).comp (C ε * X ^ r) : ℤ[X]) = X ^ 2024 := by
        rw [mul_pow, mul_comp]
        rw [← C_pow, C_comp, pow_comp, X_comp]
        rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← pow_mul]
        have hee : ε ^ d * ε ^ d = 1 := by rw [← mul_pow, he2, one_pow]
        rw [hee, C_1, one_mul, hrd]
      have hR_comp : (Q - (C ε * X) ^ d).comp (C ε * X ^ r) = 0 := by
        rw [sub_comp, h, hS_comp, sub_self]
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with hr0 | hr0
        · rw [hr0, zero_mul] at hrd; omega
        · exact hr0
      have hnc : (C ε * X ^ r : ℤ[X]) ≠ C ((C ε * X ^ r : ℤ[X]).coeff 0) := by
        intro hcst
        have : (C ε * X ^ r : ℤ[X]).natDegree = 0 := by rw [hcst, natDegree_C]
        rw [hin_deg] at this; omega
      rcases (Polynomial.comp_eq_zero_iff).mp hR_comp with hz | ⟨_, hcst⟩
      · exact sub_eq_zero.mp hz
      · exact absurd hcst hnc
    have eq_of_shift : ∀ (P : ℤ[X]) (c ε : ℤ) (d : ℕ),
        P.comp (X + C c) = (C ε * X) ^ d →
        P = (C ε * X - C ε * C c) ^ d := by
      intro P c ε d h
      have hXX : (X + C c : ℤ[X]).comp (X - C c) = X := by
        rw [add_comp, X_comp, C_comp]; ring
      calc
        P = P.comp X := by rw [comp_X]
        _ = P.comp ((X + C c).comp (X - C c)) := by rw [hXX]
        _ = (P.comp (X + C c)).comp (X - C c) := by rw [comp_assoc]
        _ = ((C ε * X) ^ d).comp (X - C c) := by rw [h]
        _ = (C ε * (X - C c)) ^ d := by
            rw [mul_pow, mul_comp, ← C_pow, C_comp, pow_comp, X_comp, mul_pow, C_pow]
        _ = (C ε * X - C ε * C c) ^ d := by congr 1; ring
    have lem_fwd : ∀ (P : ℤ[X]), (∀ n ≥ 0, ∃ x, P.eval x = n ^ 2024) →
        (∃ a d, d ∣ 2024 ∧ (X - C a) ^ d = P) ∨ (∃ a d, d ∣ 2024 ∧ (- X - C a) ^ d = P) := by
      intro P h
      obtain ⟨c, hc⟩ : ∃ c : ℤ, P.eval c = 0 := by
        obtain ⟨c, hc⟩ := h 0 (le_refl 0)
        exact ⟨c, by rw [hc]; norm_num⟩
      have hpf := prime_fiber P c hc (fun n hn => h n hn)
      obtain ⟨ε, r, hε, hr, h_inf⟩ := infinite_fiber P c hpf
      have h_comp1 := comp_pow P c ε r h_inf
      have h_comp2 := shift_comp P c ε r h_comp1
      obtain ⟨d, hd, hd_eq⟩ := comp_eq_pow (P.comp (X + C c)) ε r hε h_comp2
      have hP_eq := eq_of_shift P c ε d hd_eq
      rcases hε with hε1 | hεm1
      · left
        refine ⟨c, d, hd, ?_⟩
        rw [hP_eq, hε1]
        simp
      · right
        refine ⟨-c, d, hd, ?_⟩
        rw [hP_eq, hεm1]
        congr 1
        simp only [map_neg, map_one, neg_one_mul]
    -- ===== main =====
    ext P
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro h
      rcases lem_fwd P h with ⟨a, d, hd, hP⟩ | ⟨a, d, hd, hP⟩
      · exact Or.inl ⟨a, d, hd, hP⟩
      · exact Or.inr ⟨a, d, hd, hP⟩
    · rintro (⟨a, d, hd, rfl⟩ | ⟨a, d, hd, rfl⟩)
      · exact lem_bwd1 a d hd
      · exact lem_bwd2 a d hd
