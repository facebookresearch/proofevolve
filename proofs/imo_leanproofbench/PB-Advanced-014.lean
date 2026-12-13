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

open Relation

/--
The single-step operation in the problem: either adding 2 or multiplying by 3.
-/
def operation (x x' : ℕ) : Prop :=
  x' = x + 2 ∨ x' = 3 * x

/--
A single step in the blackboard game, applied simultaneously to both numbers.
We define the relation on pairs of natural numbers.
-/
def single_step (p q : ℕ × ℕ) : Prop :=
  operation p.fst q.fst ∧ operation p.snd q.snd

/--
The pair `q` is reachable from `p` if it can be obtained by a finite sequence of steps.
This is the reflexive and transitive closure of the `single_step` relation.
-/
def reachable (p q : ℕ × ℕ) : Prop :=
  ReflTransGen single_step p q

/--
A pair of numbers `(a, b)` can eventually be made equal if there exists some number `x`
such that the state `(x, x)` is reachable from the initial state `(a, b)`.
-/
def eventually_equal (a b : ℕ) : Prop :=
  ∃ x : ℕ, reachable (a, b) (x, x)

/--
The property characterizing the pairs (a, b) that can eventually be made equal,
as given in the answer: Either both are even, or both are odd and congruent modulo 4.
-/
def good_pair (a b : ℕ) : Prop :=
  (a % 2 = 0 ∧ b % 2 = 0) ∨ (a % 2 = 1 ∧ b % 2 = 1 ∧ a % 4 = b % 4)

/--
The main theorem: Two distinct positive integers a and b can be made equal
if and only if they satisfy the `good_pair` property.
The hypothesis requires a and b to be positive and distinct, as stated in the problem.
Note: If a and b were allowed to be equal initially, `eventually_equal a a` would be trivally true
via zero steps, and the `good_pair` condition would still hold for any positive `a`.
-/
theorem PBAdvanced014 (a b : ℕ) (h_pos : a > 0 ∧ b > 0) (h_ne : a ≠ b) :
    eventually_equal a b ↔ good_pair a b := by
    have step_aa : ∀ (x y : ℕ), single_step (x, y) (x + 2, y + 2) := by
      intro x y; exact ⟨Or.inl rfl, Or.inl rfl⟩
    have step_am : ∀ (x y : ℕ), single_step (x, y) (x + 2, 3 * y) := by
      intro x y; exact ⟨Or.inl rfl, Or.inr rfl⟩
    have step_ma : ∀ (x y : ℕ), single_step (x, y) (3 * x, y + 2) := by
      intro x y; exact ⟨Or.inr rfl, Or.inl rfl⟩
    have reach_add_both : ∀ (x y n : ℕ), reachable (x, y) (x + 2 * n, y + 2 * n) := by
      intro x y n
      induction n with
      | zero => simpa using ReflTransGen.refl
      | succ k ih =>
        have h1 : reachable (x + 2 * k, y + 2 * k) (x + 2 * k + 2, y + 2 * k + 2) :=
          ReflTransGen.single (step_aa _ _)
        have h2 := ReflTransGen.trans ih h1
        have e1 : x + 2 * k + 2 = x + 2 * (k + 1) := by ring
        have e2 : y + 2 * k + 2 = y + 2 * (k + 1) := by ring
        rw [e1, e2] at h2; exact h2
    have core_lt : ∀ (x j : ℕ), eventually_equal x (x + 4 * (j + 1)) := by
      intro x j
      refine ⟨3 * x + 18 * (j + 1), ?_⟩
      show reachable (x, x + 4 * (j + 1)) (3 * x + 18 * (j + 1), 3 * x + 18 * (j + 1))
      have s1 : reachable (x, x + 4 * (j + 1)) (x + 2, 3 * (x + 4 * (j + 1))) :=
        ReflTransGen.single (step_am _ _)
      have s2 := reach_add_both (x + 2) (3 * (x + 4 * (j + 1))) (3 * j + 2)
      have s3 : reachable (x + 2 + 2 * (3 * j + 2), 3 * (x + 4 * (j + 1)) + 2 * (3 * j + 2))
          (3 * (x + 2 + 2 * (3 * j + 2)), 3 * (x + 4 * (j + 1)) + 2 * (3 * j + 2) + 2) :=
        ReflTransGen.single (step_ma _ _)
      have chain := ReflTransGen.trans (ReflTransGen.trans s1 s2) s3
      have eq1 : 3 * (x + 2 + 2 * (3 * j + 2)) = 3 * x + 18 * (j + 1) := by ring
      have eq2 : 3 * (x + 4 * (j + 1)) + 2 * (3 * j + 2) + 2 = 3 * x + 18 * (j + 1) := by ring
      rw [eq1, eq2] at chain
      exact chain
    have core_gt : ∀ (x j : ℕ), eventually_equal (x + 4 * (j + 1)) x := by
      intro x j
      refine ⟨3 * x + 18 * (j + 1), ?_⟩
      show reachable (x + 4 * (j + 1), x) (3 * x + 18 * (j + 1), 3 * x + 18 * (j + 1))
      have s1 : reachable (x + 4 * (j + 1), x) (3 * (x + 4 * (j + 1)), x + 2) :=
        ReflTransGen.single (step_ma _ _)
      have s2 := reach_add_both (3 * (x + 4 * (j + 1))) (x + 2) (3 * j + 2)
      have s3 : reachable (3 * (x + 4 * (j + 1)) + 2 * (3 * j + 2), x + 2 + 2 * (3 * j + 2))
          (3 * (x + 4 * (j + 1)) + 2 * (3 * j + 2) + 2, 3 * (x + 2 + 2 * (3 * j + 2))) :=
        ReflTransGen.single (step_am _ _)
      have chain := ReflTransGen.trans (ReflTransGen.trans s1 s2) s3
      have eq1 : 3 * (x + 4 * (j + 1)) + 2 * (3 * j + 2) + 2 = 3 * x + 18 * (j + 1) := by ring
      have eq2 : 3 * (x + 2 + 2 * (3 * j + 2)) = 3 * x + 18 * (j + 1) := by ring
      rw [eq1, eq2] at chain
      exact chain
    have close_mod4 : ∀ (a b : ℕ), a % 4 = b % 4 → a ≠ b → eventually_equal a b := by
      intro a b hmod hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd : 4 ∣ (b - a) := by omega
        obtain ⟨g, hg⟩ := hdvd
        have hgpos : g ≠ 0 := by omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hgpos
        have hb : b = a + 4 * (j + 1) := by omega
        rw [hb]; exact core_lt a j
      · have hdvd : 4 ∣ (a - b) := by omega
        obtain ⟨g, hg⟩ := hdvd
        have hgpos : g ≠ 0 := by omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hgpos
        have ha : a = b + 4 * (j + 1) := by omega
        rw [ha]; exact core_gt b j
    have compose : ∀ (a b c d : ℕ), reachable (a, b) (c, d) → eventually_equal c d →
        eventually_equal a b := by
      intro a b c d h1 h2
      obtain ⟨z, hz⟩ := h2
      exact ⟨z, ReflTransGen.trans h1 hz⟩
    have backward : good_pair a b → eventually_equal a b := by
      intro hgp
      unfold good_pair at hgp
      rcases hgp with ⟨hae, hbe⟩ | ⟨hao, hbo, hmod⟩
      · by_cases hmod4 : a % 4 = b % 4
        · exact close_mod4 a b hmod4 h_ne
        · have hpre : reachable (a, b) (3 * a, b + 2) := ReflTransGen.single (step_ma a b)
          have hne2 : 3 * a ≠ b + 2 ∨ 3 * a = b + 2 := by omega
          rcases hne2 with hne2 | heq2
          · have hmod4' : (3 * a) % 4 = (b + 2) % 4 := by omega
            exact compose a b (3 * a) (b + 2) hpre (close_mod4 (3 * a) (b + 2) hmod4' hne2)
          · exact ⟨3 * a, by rw [heq2] at hpre ⊢; exact hpre⟩
      · exact close_mod4 a b hmod h_ne
    constructor
    · rintro ⟨z, hz⟩
      have key : ∀ (p q : ℕ × ℕ), reachable p q →
          q.1 % 2 = p.1 % 2 ∧ q.2 % 2 = p.2 % 2 ∧
          ((p.1 % 2 = 1 ∧ p.2 % 2 = 1) → (q.1 % 4 = q.2 % 4 ↔ p.1 % 4 = p.2 % 4)) := by
        intro p q h
        induction h with
        | refl => exact ⟨rfl, rfl, fun _ => Iff.rfl⟩
        | @tail b c hbc hstep ih =>
          obtain ⟨o1, o2⟩ := hstep
          obtain ⟨ih1, ih2, ih3⟩ := ih
          refine ⟨?_, ?_, ?_⟩
          · rcases o1 with h1 | h1 <;> omega
          · rcases o2 with h2 | h2 <;> omega
          · intro hodd
            have hbodd : b.1 % 2 = 1 ∧ b.2 % 2 = 1 := by omega
            have := ih3 hodd
            rw [← this]
            constructor <;> intro hh <;>
              (rcases o1 with h1 | h1 <;> rcases o2 with h2 | h2 <;> omega)
      obtain ⟨hz1, hz2, hz3⟩ := key (a, b) (z, z) hz
      simp only at hz1 hz2 hz3
      unfold good_pair
      have hamod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hamod with ha | ha
      · left; exact ⟨ha, by omega⟩
      · right
        have hbodd : b % 2 = 1 := by omega
        refine ⟨ha, hbodd, ?_⟩
        have := hz3 ⟨ha, hbodd⟩
        exact this.mp trivial
    · exact backward
