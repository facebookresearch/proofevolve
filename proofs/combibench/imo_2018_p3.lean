/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

structure PascalIndex (n : ℕ) where
  (i : ℕ) (j : ℕ)
  (i_le_n : i ≤ n)
  (j_le_i : j < i)

def IsAntiPascal (n : ℕ) (values : PascalIndex n → ℤ) : Prop :=
  ∀ index : PascalIndex n,
    if h : index.i < n then
      values index =
        abs (
          values { i := index.i + 1, j := index.j, i_le_n := by omega, j_le_i := by linarith [index.j_le_i] } -
          - values { i := index.i + 1, j := index.j + 1, i_le_n := by omega, j_le_i := by linarith [index.j_le_i] }
        )
    else
      true


/--
An anti-Pascal triangle is an equilateral triangular array of numbers such that, except for the numbers in the bottom row, each number is the absolute value of the difference of the two numbers immediately below it. For example, the following is an anti-Pascal triangle with four rows which contains every integer from $1$ to $10$ \[4\]\[2\quad 6\]\[5\quad 7 \quad 1\] \[8\quad 3 \quad 10 \quad 9\] Does there exist an anti-Pascal triangle with $2018$ rows which contains every integer from $1$ to $1 + 2 + 3 + \dots + 2018$?
-/
theorem imo_2018_p3 : ((false) : Bool ) = ∃ values, IsAntiPascal 2018 values ∧
    Finset.Icc (1 : ℤ) (∑ i ∈ Finset.Icc 1 2018, i) = {x | ∃ i, x = values i} := by
  apply propext
  constructor
  · intro h
    exact absurd h (by simp)
  · intro h
    exfalso
    obtain ⟨values, hAP, hset⟩ := h
    -- Every value lies in [1, T]
    have hmem : ∀ idx : PascalIndex 2018, 1 ≤ values idx ∧ values idx ≤ (∑ i ∈ Finset.Icc 1 2018, i) := by
      intro idx
      have hh : values idx ∈ {x | ∃ i, x = values i} := ⟨idx, rfl⟩
      rw [← hset] at hh
      simp only [Finset.coe_Icc, Set.mem_Icc] at hh
      exact hh
    -- Sum rule: each non-bottom cell is the sum of its two children
    have hsum : ∀ (ii ij : ℕ) (hin : ii ≤ 2018) (hji : ij < ii) (hlt : ii < 2018),
        values ⟨ii, ij, hin, hji⟩ =
          values ⟨ii + 1, ij, by omega, by omega⟩ +
          values ⟨ii + 1, ij + 1, by omega, by omega⟩ := by
      intro ii ij hin hji hlt
      have he := hAP ⟨ii, ij, hin, hji⟩
      rw [dif_pos hlt] at he
      rw [he]
      set a := values (⟨ii + 1, ij, by omega, by omega⟩ : PascalIndex 2018) with ha
      set b := values (⟨ii + 1, ij + 1, by omega, by omega⟩ : PascalIndex 2018) with hb
      have hab : (0:ℤ) ≤ a + b := by
        have h1 := (hmem ⟨ii + 1, ij, by omega, by omega⟩).1
        have h2 := (hmem ⟨ii + 1, ij + 1, by omega, by omega⟩).1
        omega
      have hrw : a - -b = a + b := by ring
      rw [hrw, abs_of_nonneg hab]
    -- Exponential lower bound: every cell in row i has value ≥ 2^(2018-i)
    have hkey : ∀ (k : ℕ) (ii ij : ℕ) (hin : ii ≤ 2018) (hji : ij < ii),
        2018 - ii = k → 1 ≤ ii → (2:ℤ)^(2018 - ii) ≤ values ⟨ii, ij, hin, hji⟩ := by
      intro k
      induction k with
      | zero =>
        intro ii ij hin hji hk hi
        have hie : ii = 2018 := by omega
        subst hie
        simp only [Nat.sub_self, pow_zero]
        exact (hmem ⟨2018, ij, hin, hji⟩).1
      | succ k' ih =>
        intro ii ij hin hji hk hi
        have hlt : ii < 2018 := by omega
        have hs := hsum ii ij hin hji hlt
        have hL := ih (ii + 1) ij (by omega) (by omega) (by omega) (by omega)
        have hR := ih (ii + 1) (ij + 1) (by omega) (by omega) (by omega) (by omega)
        have hexp : 2018 - (ii + 1) = k' := by omega
        rw [hexp] at hL hR
        have hpow : (2:ℤ)^(2018 - ii) = 2 * 2^k' := by
          have h2 : 2018 - ii = k' + 1 := by omega
          rw [h2]; ring
        rw [hpow, hs]
        linarith
    -- Apply to the top cell (1,0)
    set top : PascalIndex 2018 := ⟨1, 0, by omega, by omega⟩ with htopdef
    have htop : (2:ℤ)^(2017) ≤ values top := by
      have hk := hkey 2017 1 0 (by omega) (by omega) (by norm_num) (by norm_num)
      simpa [htopdef] using hk
    have hle := (hmem top).2
    -- Bound the sum T ≤ 2018*2018 and 2018*2018 < 2^23 ≤ 2^2017
    have hSbound : (∑ i ∈ Finset.Icc (1:ℤ) 2018, i) ≤ 2018 * 2018 := by
      calc (∑ i ∈ Finset.Icc (1:ℤ) 2018, i)
          ≤ ∑ _i ∈ Finset.Icc (1:ℤ) 2018, (2018:ℤ) := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [Finset.mem_Icc] at hi
            exact hi.2
        _ = (Finset.Icc (1:ℤ) 2018).card • (2018:ℤ) := by rw [Finset.sum_const]
        _ = 2018 * 2018 := by
            rw [Int.card_Icc]
            norm_num
    have hchain : (2:ℤ)^(23) ≤ (2:ℤ)^(2017) := by
      apply pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hsmall : (2018:ℤ) * 2018 < 2^23 := by norm_num
    have hbad : (2:ℤ)^2017 < (2:ℤ)^2017 :=
      calc (2:ℤ)^2017 ≤ values top := htop
        _ ≤ (∑ i ∈ Finset.Icc (1:ℤ) 2018, i) := hle
        _ ≤ 2018 * 2018 := hSbound
        _ < 2^23 := hsmall
        _ ≤ 2^2017 := hchain
    exact lt_irrefl _ hbad
