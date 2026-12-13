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

-- Adrian is lining up $n \geq 2$ toy cars in a row. Each car has a width and length, and no two cars have the same width or length. Initially, the cars are arranged in increasing order of length from left to right. Adrian repeatedly does the following: he chooses some two adjacent cars where the left car is shorter in length and greater in width than the right car, and he swaps them. He keeps doing this until no further moves are possible. Prove that no matter how Adrian chooses his swaps, the procedure will eventually terminate, and in the end, the cars will be sorted in increasing order of width from left to right.

structure Car where (width length : Nat)

def Cars (n : ℕ) := Fin n → Car

variable {n : ℕ}

-- 1. Setup: Initial Conditions
structure Cars.IniCond (cars : Cars n) : Prop where
  distinct_width : (Car.width ∘ cars).Injective
  distinct_length : (Car.length ∘ cars).Injective
  increasing_length : Monotone (Car.length ∘ cars)

-- 2. Setup: The Swap Move
structure Cars.Swap (cars : Cars n) where
  (i1 i2 : Fin n)
  adjacent : i1.val + 1 = i2.val
  shorter_length : (cars i1).length < (cars i2).length
  greater_width : (cars i1).width > (cars i2).width

def Cars.Swap.apply {cars : Cars n} (step : Swap cars) : Cars n :=
  cars ∘ Equiv.swap step.i1 step.i2

-- The relation: `next` is reachable from `prev` via one swap
def Cars.swapRel (prev next : Cars n) : Prop :=
  ∃ step : prev.Swap, step.apply = next

-- 3. The Combined Theorem
theorem PBBasic015
  (start : Cars n)
  (ini : start.IniCond) :
  -- Part 1: Termination (No infinite chain of swaps starts from `start`)
  (Acc (fun next prev => Cars.swapRel prev next) start) ∧
  -- Part 2: Correctness (Any reachable state with no moves left is sorted)
  (∀ final, Relation.ReflTransGen Cars.swapRel start final →
    IsEmpty final.Swap → Monotone (Car.width ∘ final)) := by
  set μ : Cars n → ℤ := fun c => ∑ k : Fin n, ((n : ℤ) - (k : ℕ)) * ((c k).width : ℤ) with hμ
  have hstep : ∀ (prev nxt : Cars n), Cars.swapRel prev nxt → μ nxt < μ prev := by
    rintro prev nxt ⟨step, rfl⟩
    obtain ⟨i, j, hadj, hlen, hwid⟩ := step
    have hij : i ≠ j := by
      intro h; rw [h] at hadj; omega
    simp only [Cars.Swap.apply, hμ]
    have key : (∑ k : Fin n, ((n : ℤ) - (k : ℕ)) * ((prev (Equiv.swap i j k)).width : ℤ))
             = (∑ k : Fin n, ((n : ℤ) - (Equiv.swap i j k : Fin n).val) * ((prev k).width : ℤ)) := by
      rw [← Equiv.sum_comp (Equiv.swap i j)
            (fun k => ((n : ℤ) - (Equiv.swap i j k : Fin n).val) * ((prev k).width : ℤ))]
      apply Finset.sum_congr rfl
      intro k _
      rw [Equiv.swap_apply_self]
    simp only [Function.comp_apply]
    rw [key]
    rw [← sub_pos]
    have expand :
        (∑ k : Fin n, ((n : ℤ) - (k : ℕ)) * ((prev k).width : ℤ))
        - (∑ k : Fin n, ((n : ℤ) - (Equiv.swap i j k : Fin n).val) * ((prev k).width : ℤ))
        = ∑ k : Fin n, (((n : ℤ) - (k : ℕ)) - ((n : ℤ) - (Equiv.swap i j k : Fin n).val)) * ((prev k).width : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [expand]
    have hsub : (∑ k : Fin n, (((n : ℤ) - (k : ℕ)) - ((n : ℤ) - (Equiv.swap i j k : Fin n).val)) * ((prev k).width : ℤ))
              = ∑ k ∈ ({i, j} : Finset (Fin n)), (((n : ℤ) - (k : ℕ)) - ((n : ℤ) - (Equiv.swap i j k : Fin n).val)) * ((prev k).width : ℤ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      push_neg at hk
      rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
      ring
    rw [hsub, Finset.sum_pair hij]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hi : (i : ℕ) < n := i.isLt
    have hj : (j : ℕ) < n := j.isLt
    have hwlt : ((prev j).width : ℤ) < ((prev i).width : ℤ) := by exact_mod_cast hwid
    have : (((n : ℤ) - (i : ℕ)) - ((n : ℤ) - (j : ℕ))) * ((prev i).width : ℤ)
         + (((n : ℤ) - (j : ℕ)) - ((n : ℤ) - (i : ℕ))) * ((prev j).width : ℤ)
         = ((prev i).width : ℤ) - ((prev j).width : ℤ) := by
      have : ((j : ℕ) : ℤ) = ((i : ℕ) : ℤ) + 1 := by exact_mod_cast hadj.symm
      rw [this]; ring
    rw [this]
    linarith
  have hμnn : ∀ c : Cars n, 0 ≤ μ c := by
    intro c
    rw [hμ]
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg
    · have : (k : ℕ) < n := k.isLt
      have : ((k : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast le_of_lt this
      linarith
    · exact_mod_cast Nat.zero_le _
  constructor
  · have hsubrel : Subrelation (fun next prev : Cars n => Cars.swapRel prev next)
        (InvImage Nat.lt (fun c => (μ c).toNat)) := by
      intro a b hab
      show (μ a).toNat < (μ b).toNat
      have := hstep b a hab
      exact Int.toNat_lt_toNat (by linarith [hμnn a]) |>.mpr this
    have hwf : WellFounded (fun next prev : Cars n => Cars.swapRel prev next) :=
      hsubrel.wf (InvImage.wf _ Nat.lt_wfRel.wf)
    exact hwf.apply start
  · intro final hreach hempty
    set Q : Cars n → Prop := fun c => ∀ a b : Fin n, a < b →
      (c a).length < (c b).length ∨ (c a).width < (c b).width with hQ
    have hQstart : Q start := by
      rw [hQ]
      intro a b hab
      left
      have hmono := ini.increasing_length
      have hinj := ini.distinct_length
      have hle : (Car.length ∘ start) a ≤ (Car.length ∘ start) b := hmono (le_of_lt hab)
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd (hinj h) (ne_of_lt hab)
    have hQstep : ∀ prev nxt : Cars n, Cars.swapRel prev nxt → Q prev → Q nxt := by
      rintro prev nxt ⟨step, rfl⟩ hQprev
      obtain ⟨i, j, hadj, hlen, hwid⟩ := step
      rw [hQ] at hQprev ⊢
      intro a b hab
      simp only [Cars.Swap.apply, Function.comp_apply]
      set a' := (Equiv.swap i j) a with ha'
      set b' := (Equiv.swap i j) b with hb'
      have hne : a' ≠ b' := by
        rw [ha', hb']
        intro h
        exact (ne_of_lt hab) ((Equiv.swap i j).injective h)
      have valeq : ∀ x : Fin n, ((Equiv.swap i j) x : Fin n).val = (j:ℕ) ∧ x = i
                              ∨ ((Equiv.swap i j) x : Fin n).val = (i:ℕ) ∧ x = j
                              ∨ ((Equiv.swap i j) x : Fin n).val = (x:ℕ) ∧ x ≠ i ∧ x ≠ j := by
        intro x
        rcases eq_or_ne x i with rfl | hxi
        · left; exact ⟨by rw [Equiv.swap_apply_left], rfl⟩
        · rcases eq_or_ne x j with rfl | hxj
          · right; left; exact ⟨by rw [Equiv.swap_apply_right], rfl⟩
          · right; right; exact ⟨by rw [Equiv.swap_apply_of_ne_of_ne hxi hxj], hxi, hxj⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hQprev a' b' hlt
      · have hgtval : (b' : Fin n).val < (a' : Fin n).val := hgt
        have habval : (a : ℕ) < (b : ℕ) := hab
        have hijadj : (i : ℕ) + 1 = (j : ℕ) := hadj
        have hja : (a : ℕ) < n := a.isLt
        have hjb : (b : ℕ) < n := b.isLt
        have hjj : (j : ℕ) < n := j.isLt
        have hii : (i : ℕ) < n := i.isLt
        have hid : a = i ∧ b = j := by
          rcases valeq a with ⟨eva, rfl⟩ | ⟨eva, rfl⟩ | ⟨eva, hai, haj⟩ <;>
          rcases valeq b with ⟨evb, hbeq⟩ | ⟨evb, hbeq⟩ | ⟨evb, hbi, hbj⟩ <;>
          rw [ha'] at hgtval <;> rw [hb'] at hgtval <;>
          rw [eva, evb] at hgtval <;>
          first
            | exact ⟨rfl, hbeq⟩
            | (exfalso; omega)
            | (exfalso
               have : (a:ℕ) ≠ (i:ℕ) := fun h => hai (Fin.ext h)
               have : (a:ℕ) ≠ (j:ℕ) := fun h => haj (Fin.ext h)
               omega)
        obtain ⟨rfl, rfl⟩ := hid
        have e1 : a' = b := by rw [ha', Equiv.swap_apply_left]
        have e2 : b' = a := by rw [hb', Equiv.swap_apply_right]
        rw [e1, e2]
        right
        exact hwid
    have hQreach : ∀ c : Cars n, Relation.ReflTransGen Cars.swapRel start c → Q c := by
      intro c hc
      induction hc with
      | refl => exact hQstart
      | tail hrel1 hrel ih => exact hQstep _ _ hrel ih
    have hQfinal : Q final := hQreach final hreach
    rw [hQ] at hQfinal
    have hadjw : ∀ (a b : Fin n), (b : ℕ) = (a : ℕ) + 1 → (final a).width ≤ (final b).width := by
      intro a b hab
      have hlt : a < b := by rw [Fin.lt_def]; omega
      rcases hQfinal a b hlt with hL | hW
      · by_contra hcon
        push_neg at hcon
        have hwgt : (final a).width > (final b).width := hcon
        exact hempty.false
          { i1 := a, i2 := b, adjacent := by omega, shorter_length := hL, greater_width := hwgt }
      · exact le_of_lt hW
    have hgap : ∀ (d : ℕ) (a b : Fin n), (b : ℕ) = (a : ℕ) + d → (final a).width ≤ (final b).width := by
      intro d
      induction d with
      | zero =>
        intro a b hab
        have : a = b := Fin.ext (by omega)
        rw [this]
      | succ k ih =>
        intro a b hab
        have hbn : (b : ℕ) < n := b.isLt
        have hmidlt : (a : ℕ) + k < n := by omega
        set m : Fin n := ⟨(a : ℕ) + k, hmidlt⟩ with hm
        have h1 : (final a).width ≤ (final m).width := ih a m (by simp [hm])
        have h2 : (final m).width ≤ (final b).width := hadjw m b (by simp [hm]; omega)
        exact le_trans h1 h2
    intro a b hab
    show (final a).width ≤ (final b).width
    have hle : (a : ℕ) ≤ (b : ℕ) := hab
    exact hgap ((b : ℕ) - (a : ℕ)) a b (by omega)
