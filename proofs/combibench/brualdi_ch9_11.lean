/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

variable {α : Type*}

structure SDR {n : ℕ} (A : Fin n → Finset α) where
  toFun : Fin n → α
  mem_Ai : ∀ i, toFun i ∈ A i
  pairwise : ∀ i j, i ≠ j → toFun i ≠ toFun j

instance {n : ℕ} (A : Fin n → Finset α) : CoeFun (SDR A) (fun _ => Fin n → α) where
  coe s := s.toFun

noncomputable instance {n : ℕ} (A : Fin n → Finset α) : Fintype (SDR A) := by
  classical
  let Y := Finset.biUnion (@Finset.univ (Fin n) _) A
  if h : Nonempty (SDR A) then
    exact Fintype.ofSurjective (α := (Fin n → Y))
      (fun f ↦ if h1 : (∃(g : SDR A), ∀ i, f i = g i) then ⟨fun i => f i,
          fun i ↦ by have ⟨g, hg⟩ := h1; simp [hg, g.mem_Ai],
          fun i j hij ↦ by have ⟨g, hg⟩ := h1; simp [hg, g.pairwise i j hij]⟩
        else Classical.choice (α := (SDR A)) h) <| fun g ↦
          ⟨fun i => ⟨g i, by simp [Y]; use i; simp [g.mem_Ai]⟩, by
            simp; suffices ∃ (g' : SDR A), ∀ (i : Fin n), g.toFun i = g'.toFun i by simp [this]
            use g; simp⟩
  else exact fintypeOfNotInfinite (fun h1 ↦ by aesop)

/--
Let $n>1$, and let $\mathcal{A}=\left(A_{1}, A_{2}, \ldots, A_{n}\right)$ be the family of subsets of $\{1,2, \ldots, n\}$, where \[ A_{i}=\{1,2, \ldots, n\}-\{i\}, \quad(i=1,2, \ldots, n) \] Prove that $\mathcal{A}$ has an SDR and that the number of SDRs is the $n$th derangement number $D_{n}$.
-/
theorem brualdi_ch9_11 (n : ℕ) (hn : n > 1) (A : Fin n → Finset ℕ)
    (hA : ∀ i, A i = Finset.Icc 1 n \ {i.1 + 1}) :
    Nonempty (SDR A) ∧ Fintype.card (SDR A) = numDerangements n := by
    classical
    -- extensionality for SDR (toFun determines the SDR)
    have sdr_ext : ∀ (s t : SDR A), s.toFun = t.toFun → s = t := by
      rintro ⟨sf, sm, sp⟩ ⟨tf, tm, tp⟩ h
      simp only at h
      subst h
      rfl
    -- Facts about membership
    have hmem : ∀ (s : SDR A) (i : Fin n), 1 ≤ s i ∧ s i ≤ n ∧ s i ≠ i.1 + 1 := by
      intro s i
      have := s.mem_Ai i
      rw [hA i] at this
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    -- forward map: SDR → Fin n → Fin n
    have hlt : ∀ (s : SDR A) (i : Fin n), s i - 1 < n := by
      intro s i
      have := hmem s i
      omega
    let g : SDR A → Fin n → Fin n := fun s i => ⟨s i - 1, hlt s i⟩
    have hg_inj : ∀ (s : SDR A), Function.Injective (g s) := by
      intro s i j hij
      simp only [g, Fin.mk.injEq] at hij
      have hi := hmem s i
      have hj := hmem s j
      have hsij : s i = s j := by omega
      by_contra hne
      exact s.pairwise i j hne hsij
    have hg_bij : ∀ (s : SDR A), Function.Bijective (g s) :=
      fun s => (Finite.injective_iff_bijective).mp (hg_inj s)
    -- the permutation attached to an SDR
    let σ : SDR A → Equiv.Perm (Fin n) := fun s => Equiv.ofBijective (g s) (hg_bij s)
    -- it is a derangement
    have hderange : ∀ (s : SDR A), σ s ∈ derangements (Fin n) := by
      intro s i
      show σ s i ≠ i
      simp only [σ, Equiv.ofBijective_apply, g]
      intro h
      have := hmem s i
      have hval : (⟨s i - 1, hlt s i⟩ : Fin n).1 = i.1 := by rw [h]
      simp only at hval
      omega
    -- forward map into derangements
    let F : SDR A → derangements (Fin n) := fun s => ⟨σ s, hderange s⟩
    -- backward map: derangement → SDR
    let invSDR : derangements (Fin n) → SDR A := fun d =>
      { toFun := fun i => (d.1 i).1 + 1
        mem_Ai := by
          intro i
          rw [hA i, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
          refine ⟨⟨by omega, by have := (d.1 i).2; omega⟩, ?_⟩
          intro h
          have : (d.1 i).1 = i.1 := by omega
          have hfp : d.1 i = i := Fin.ext this
          exact d.2 i hfp
        pairwise := by
          intro i j hij h
          have : (d.1 i).1 = (d.1 j).1 := by omega
          have hde : d.1 i = d.1 j := Fin.ext this
          have := d.1.injective hde
          exact hij this }
    -- the equivalence
    let e : SDR A ≃ derangements (Fin n) :=
      { toFun := F
        invFun := invSDR
        left_inv := by
          intro s
          have hval : ∀ i, (invSDR (F s)) i = s i := by
            intro i
            show (σ s i).1 + 1 = s i
            simp only [σ, Equiv.ofBijective_apply, g]
            have := hmem s i
            omega
          exact sdr_ext _ _ (funext hval)
        right_inv := by
          intro d
          apply Subtype.ext
          apply Equiv.ext
          intro i
          show σ (invSDR d) i = d.1 i
          simp only [σ, Equiv.ofBijective_apply, g]
          apply Fin.ext
          show (invSDR d) i - 1 = (d.1 i).1
          show ((d.1 i).1 + 1) - 1 = (d.1 i).1
          omega }
    -- card equality
    have hcard : Fintype.card (SDR A) = numDerangements n := by
      rw [Fintype.card_congr e]
      exact card_derangements_fin_eq_numDerangements
    -- positivity of numDerangements: at least one of two consecutive is positive
    have hpos : ∀ m, 0 < numDerangements m + numDerangements (m+1) := by
      intro m
      induction m with
      | zero => decide
      | succ k ih =>
        rw [numDerangements_add_two]
        have h2 : 0 < (k+1) * (numDerangements k + numDerangements (k+1)) :=
          Nat.mul_pos (by omega) ih
        omega
    constructor
    · rw [← Fintype.card_pos_iff, hcard]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [numDerangements_add_two]
      exact Nat.mul_pos (by omega) (hpos m)
    · exact hcard
