/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

structure Boxes where
  (B1 B2 B3 B4 B5 B6 : ℕ)

def op11 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1 - 1, b2 + 2, b3, b4, b5, b6⟩

def op12 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2 - 1, b3 + 2, b4, b5, b6⟩

def op13 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2, b3 - 1, b4 + 2, b5, b6⟩

def op14 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2, b3, b4 - 1, b5 + 2, b6⟩

def op15 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2, b3, b4, b5 - 1, b6 + 2⟩

def op21 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1 - 1, b3, b2, b4, b5, b6⟩

def op22 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2 - 1, b4, b3, b5, b6⟩

def op23 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2, b3 - 1, b5, b4, b6⟩

def op24 : Boxes → Boxes
  | ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨b1, b2, b3, b4 - 1, b6, b5⟩

inductive OP
  | op11 | op12 | op13 | op14 | op15 | op21 | op22 | op23 | op24

def apply_op : OP → (Boxes → Boxes)
  | OP.op11 => op11
  | OP.op12 => op12
  | OP.op13 => op13
  | OP.op14 => op14
  | OP.op15 => op15
  | OP.op21 => op21
  | OP.op22 => op22
  | OP.op23 => op23
  | OP.op24 => op24

def init : Boxes := ⟨1, 1, 1, 1, 1, 1⟩


/--
Each of the six boxes $B_1$, $B_2$, $B_3$, $B_4$, $B_5$, $B_6$ initially contains one coin. The following operations are allowed: Type 1) Choose a non-empty box $B_j$, $1\leq j \leq 5$, remove one coin from $B_j$ and add two coins to $B_{j+1}$; Type 2) Choose a non-empty box $B_k$, $1\leq k \leq 4$, remove one coin from $B_k$ and swap the contents (maybe empty) of the boxes $B_{k+1}$ and $B_{k+2}$. Determine if there exists a finite sequence of operations of the allowed types, such that the five boxes $B_1$, $B_2$, $B_3$, $B_4$, $B_5$ become empty, while box $B_6$ contains exactly $2010^{2010^{2010}}$ coins.
-/
theorem imo_2010_p5 : ((true) : Bool ) = (∃ seq : List OP,
    (seq.map apply_op).foldl (· ∘ ·) id init = ⟨0, 0, 0, 0, 0, 2010 ^ (2010 ^ 2010)⟩) := by
  have foldl_comp : ∀ (l : List (Boxes → Boxes)) (acc : Boxes → Boxes) (x : Boxes),
      l.foldl (· ∘ ·) acc x = acc (l.foldl (· ∘ ·) id x) := by
    intro l
    induction l with
    | nil => intro acc x; rfl
    | cons f fs ih =>
      intro acc x
      simp only [List.foldl_cons]
      rw [ih (acc ∘ f), ih (id ∘ f)]
      rfl
  have foldcons : ∀ (o : OP) (l : List OP) (x : Boxes),
      (List.map apply_op (o :: l)).foldl (· ∘ ·) id x
        = apply_op o ((List.map apply_op l).foldl (· ∘ ·) id x) := by
    intro o l x
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_comp (List.map apply_op l) (id ∘ apply_op o) x]
    rfl
  have foldapp : ∀ (l1 l2 : List OP) (x : Boxes),
      (List.map apply_op (l1 ++ l2)).foldl (· ∘ ·) id x
        = (List.map apply_op l1).foldl (· ∘ ·) id ((List.map apply_op l2).foldl (· ∘ ·) id x) := by
    intro l1
    induction l1 with
    | nil => intro l2 x; simp
    | cons o os ih =>
      intro l2 x
      rw [List.cons_append, foldcons, ih, foldcons]
  have rep15 : ∀ (n a b c d e f : ℕ),
      (List.map apply_op (List.replicate n OP.op15)).foldl (· ∘ ·) id ⟨a, b, c, d, e, f⟩
        = ⟨a, b, c, d, e - n, f + 2 * n⟩ := by
    intro n
    induction n with
    | zero => intro a b c d e f; simp
    | succ k ih =>
      intro a b c d e f
      rw [List.replicate_succ, foldcons, ih]
      simp only [apply_op, op15]
      have h1 : e - k - 1 = e - (k + 1) := by omega
      rw [h1]
      have h2 : f + 2 * k + 2 = f + 2 * (k + 1) := by ring
      rw [h2]
  have suffix : (List.map apply_op [OP.op24, OP.op15, OP.op23, OP.op21, OP.op13]).foldl (· ∘ ·) id init
      = (⟨0, 0, 0, 0, 3, 2⟩ : Boxes) := by
    simp only [foldcons]
    rfl
  -- Arithmetic setup
  set e := 2010 ^ 2010 with he
  have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set K := 1005 * 2010 ^ (e - 1) with hK
  have h2K : 2 * K = 2010 ^ e := by
    rw [hK, ← mul_assoc]
    have h10 : (2 : ℕ) * 1005 = 2010 := by norm_num
    rw [h10, ← pow_succ']
    have hexp : e - 1 + 1 = e := by omega
    rw [hexp]
  have hKbig : 4 ≤ K := by
    rw [hK]
    have : 1 ≤ 2010 ^ (e - 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hExists : ∃ seq : List OP,
      (seq.map apply_op).foldl (· ∘ ·) id init = (⟨0, 0, 0, 0, 0, 2010 ^ (2010 ^ 2010)⟩ : Boxes) := by
    refine ⟨List.replicate (K - 1) OP.op15 ++ [OP.op24, OP.op15, OP.op23, OP.op21, OP.op13], ?_⟩
    rw [foldapp, suffix, rep15]
    have hb5 : (3 : ℕ) - (K - 1) = 0 := by omega
    have hb6 : (2 : ℕ) + 2 * (K - 1) = 2010 ^ e := by
      have : 2 + 2 * (K - 1) = 2 * K := by omega
      rw [this, h2K]
    rw [hb5, hb6, he]
  exact propext ⟨fun _ => hExists, fun _ => rfl⟩
