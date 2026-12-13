/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The code between this comment and the proof of the main theorem is from
CombiBench and keeps its MIT License; see THIRD_PARTY_NOTICES.md.
-/
import Mathlib

def switch_lamp (n : ℕ+) (switch_label : Fin (2 * n)) (lamps_state : List Bool) : List Bool :=
  List.mapIdx (fun j (x : Bool) => if j = switch_label then ¬x else x) lamps_state

def lamps_final_state (n : ℕ+) (switch_list : List (Fin (2 * n))) : List Bool :=
  match switch_list with
  | [] => (List.ofFn (fun _ : Fin (2 * n) => false))
  | h :: t => switch_lamp n h (lamps_final_state n t)

def final_goal (n : ℕ+) := List.ofFn (fun (i : Fin (2 * n)) => if i.val < n then true else false)

def N (n k : ℕ+) := @Finset.univ (Fin k → Fin (2 * n)) _ |>.filter
  (fun f => lamps_final_state n (List.ofFn f) = final_goal n) |>.card

def M (n k : ℕ+) := @Finset.univ (Fin k → Fin (2 * n)) _ |>.filter
  (fun f => ∀ (i : Fin k), f i < ⟨n.1, lt_two_mul_self n.2⟩) |>.filter
  (fun f => lamps_final_state n (List.ofFn f) = final_goal n) |>.card


/--
Let $n$ and $k$ be positive integers with $k \geq n$ and $k - n$ an even number. Let $2n$ lamps labelled $1$, $2$, ..., $2n$ be given, each of which can be either on or off. Initially all the lamps are off. We consider sequences of steps: at each step one of the lamps is switched (from on to off or from off to on). Let $N$ be the number of such sequences consisting of $k$ steps and resulting in the state where lamps $1$ through $n$ are all on, and lamps $n + 1$ through $2n$ are all off. Let $M$ be number of such sequences consisting of $k$ steps, resulting in the state where lamps $1$ through $n$ are all on, and lamps $n + 1$ through $2n$ are all off, but where none of the lamps $n + 1$ through $2n$ is ever switched on. Determine $\frac{N}{M}$.
-/
theorem imo_2008_p5 (n k : ℕ+) (hnk : k ≥ n) (hnk' : Even (k - n)) :
    N n k / M n k = ((fun n k => 2 ^ (k.1 - n.1)) : ℕ+ → ℕ+ → ℝ ) n k := by
  have lfs_len : ∀ (n : ℕ+) (L : List (Fin (2*n))), (lamps_final_state n L).length = 2 * n := by
    intro n L
    induction L with
    | nil => simp [lamps_final_state]
    | cons h t ih => simp [lamps_final_state, switch_lamp, ih]
  have lfs_getElem : ∀ (n : ℕ+) (L : List (Fin (2*n))) (i : Fin (2*n)), (lamps_final_state n L)[i.val]'(by rw [lfs_len]; exact i.2) = decide (Odd (L.count i)) := by
    intro n L i
    induction L with
    | nil =>
      simp [lamps_final_state]
    | cons h t ih =>
      simp only [lamps_final_state, switch_lamp]
      rw [List.getElem_mapIdx]
      rw [List.count_cons]
      by_cases hh : i.val = h.val
      · have hih : i = h := Fin.ext hh
        subst hih
        simp only [if_pos hh, ih, if_pos rfl]
        rcases Nat.even_or_odd (List.count i t) with he | ho <;>
          simp [Nat.odd_iff, Nat.even_iff] at * <;> omega
      · have hne : i ≠ h := fun e => hh (by rw [e])
        have hne' : (h == i) = false := by simpa [beq_eq_false_iff_ne] using fun e => hne e.symm
        simp only [if_neg hh, ih, hne']
        norm_num
  have final_goal_len : ∀ (n : ℕ+), (final_goal n).length = 2 * n := by
    intro n
    simp [final_goal]
  have final_goal_getElem : ∀ (n : ℕ+) (i : Fin (2*n)), (final_goal n)[i.val]'(by rw [final_goal_len]; exact i.2) = decide (i.val < n) := by
    intro n i
    simp [final_goal]
  have target_iff : ∀ (n : ℕ+) (L : List (Fin (2*n))), lamps_final_state n L = final_goal n ↔ ∀ i : Fin (2*n), Odd (L.count i) ↔ i.val < n := by
    intro n L
    constructor
    · intro h i
      have := congrArg (fun l => l[i.val]?) h
      simp only at this
      rw [List.getElem?_eq_getElem (by rw [lfs_len]; exact i.2),
          List.getElem?_eq_getElem (by rw [final_goal_len]; exact i.2)] at this
      rw [lfs_getElem, final_goal_getElem] at this
      have := Option.some.inj this
      simp only [decide_eq_decide] at this
      exact this
    · intro h
      apply List.ext_getElem
      · rw [lfs_len, final_goal_len]
      · intro j hj1 hj2
        have hjb : j < 2 * n := by rw [lfs_len] at hj1; exact hj1
        have := lfs_getElem n L ⟨j, hjb⟩
        have h2 := final_goal_getElem n ⟨j, hjb⟩
        simp only at this h2
        rw [this, h2, decide_eq_decide]
        exact h ⟨j, hjb⟩
  have count_ofFn : ∀ (n k : ℕ+) (f : Fin k → Fin (2*n)) (i : Fin (2*n)), (List.ofFn f).count i = (Finset.univ.filter (fun j => f j = i)).card := by
    intro n k f i
    have h1 : (List.ofFn f).count i = Multiset.count i (Multiset.map f Finset.univ.val) := by
      rw [← Multiset.coe_count]
      congr 1
      rw [Fin.univ_val_map]
    rw [h1, Multiset.count_map]
    show _ = (Finset.filter (fun j => f j = i) Finset.univ).card
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro x _
    simp [eq_comm]
  let lo : ∀ (n : ℕ+), ∀ (v : Fin (2*n)), Fin (2*n) := fun n v => if h : v.val < n then v else ⟨v.val - n, by have := v.2; omega⟩
  have lo_lt : ∀ (n : ℕ+) (v : Fin (2*n)), (lo n v).val < n := by
    intro n v
    simp only [lo]
    split
    · assumption
    · have h2 : v.val < 2 * n := v.2
      simp only []
      omega
  have lo_val_lt : ∀ (n : ℕ+) (v : Fin (2*n)) (h : v.val < n), lo n v = v := by
    intro n v h
    simp only [lo]; rw [dif_pos h]
  have lo_val_ge : ∀ (n : ℕ+) (v : Fin (2*n)) (h : ¬ v.val < n), (lo n v).val = v.val - n := by
    intro n v h
    simp only [lo]; rw [dif_neg h]
  let hi : ∀ (n : ℕ+), ∀ (w : Fin (2*n)), Fin (2*n) := fun n w => ⟨(lo n w).val + n, by have := lo_lt n w; omega⟩
  have hi_val : ∀ (n : ℕ+) (w : Fin (2*n)), (hi n w).val = (lo n w).val + n := fun n w => rfl
  have hi_val_lt : ∀ (n : ℕ+) (w : Fin (2*n)) (hw : w.val < n), (hi n w).val = w.val + n := by
    intro n w hw
    rw [hi_val, lo_val_lt n w hw]
  have hi_not_lt : ∀ (n : ℕ+) (w : Fin (2*n)), ¬ (hi n w).val < n := by
    intro n w
    rw [hi_val]; have := lo_lt n w; omega
  have lo_hi : ∀ (n : ℕ+) (w : Fin (2*n)) (hw : w.val < n), lo n (hi n w) = w := by
    intro n w hw
    have hnlt : ¬ (hi n w).val < n := hi_not_lt n w
    simp only [lo]; rw [dif_neg hnlt]
    apply Fin.ext
    simp only [hi_val, lo_val_lt n w hw]
    omega
  have lo_self : ∀ (n : ℕ+) (w : Fin (2*n)) (hw : w.val < n), lo n w = w := fun n w hw => lo_val_lt n w hw
  have eq_lo_or_hi : ∀ (n : ℕ+) (v : Fin (2*n)), v = lo n v ∨ v = hi n v := by
    intro n v
    by_cases h : v.val < n
    · left; rw [lo_val_lt n v h]
    · right
      apply Fin.ext
      rw [hi_val, lo_val_ge n v h]
      have := v.2; omega
  have mem_target_iff : ∀ (n k : ℕ+) (f : Fin k → Fin (2*n)), lamps_final_state n (List.ofFn f) = final_goal n
        ↔ ∀ i : Fin (2*n), Odd ((Finset.univ.filter (fun j => f j = i)).card) ↔ i.val < n := by
    intro n k f
    rw [target_iff]
    constructor <;> intro h i <;> have := h i <;> rwa [count_ofFn] at * <;> try rw [count_ofFn]
  let Nset : ∀ (n k : ℕ+), Finset (Fin k → Fin (2*n)) := fun n k => Finset.univ.filter (fun f => lamps_final_state n (List.ofFn f) = final_goal n)
  let Mset : ∀ (n k : ℕ+), Finset (Fin k → Fin (2*n)) := fun n k => Finset.univ.filter (fun f => (∀ i : Fin k, (f i).val < n) ∧ lamps_final_state n (List.ofFn f) = final_goal n)
  have Ncard : ∀ (n k : ℕ+), N n k = (Nset n k).card := fun n k => rfl
  have Mcard : ∀ (n k : ℕ+), M n k = (Mset n k).card := by
    intro n k
    simp only [M, Mset]
    rw [Finset.filter_filter]
    rfl
  let rho : ∀ (n k : ℕ+), ∀ (f : Fin k → Fin (2*n)), Fin k → Fin (2*n) := fun n k f => fun j => lo n (f j)
  have lo_eq_iff : ∀ (n : ℕ+) (v i : Fin (2*n)) (hi_lt : i.val < n), lo n v = i ↔ (v = i ∨ v = hi n i) := by
    intro n v i hi_lt
    constructor
    · intro h
      rcases eq_lo_or_hi n v with hv | hv
      · left; rw [hv, h]
      · right; rw [hv]
        simp only [hi]
        apply Fin.ext
        simp only []
        rw [h, lo_val_lt n i hi_lt]
    · intro h
      rcases h with h | h
      · rw [h, lo_val_lt n i hi_lt]
      · rw [h, lo_hi n i hi_lt]
  have rho_fiber_split : ∀ (n k : ℕ+) (f : Fin k → Fin (2*n)) (i : Fin (2*n)) (hi_lt : i.val < n), (Finset.univ.filter (fun j => rho n k f j = i)).card
        = (Finset.univ.filter (fun j => f j = i)).card
          + (Finset.univ.filter (fun j => f j = hi n i)).card := by
    intro n k f i hi_lt
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, rho]
      exact lo_eq_iff n (f j) i hi_lt
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rw [hj1] at hj2
      have : i.val = (hi n i).val := congrArg Fin.val hj2
      rw [hi_val_lt n i hi_lt] at this
      omega
  have rho_mem : ∀ (n k : ℕ+) (f : Fin k → Fin (2*n)) (hf : f ∈ Nset n k), rho n k f ∈ Mset n k := by
    intro n k f hf
    simp only [Nset] at hf; rw [Finset.mem_filter, mem_target_iff] at hf
    obtain ⟨_, hf⟩ := hf
    simp only [Mset]; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro j; exact lo_lt n (f j)
    · rw [mem_target_iff]
      intro i
      by_cases hi_lt : i.val < n
      · rw [rho_fiber_split n k f i hi_lt]
        have h1 : Odd ((Finset.univ.filter (fun j => f j = i)).card) := (hf i).mpr hi_lt
        have h2 : ¬ Odd ((Finset.univ.filter (fun j => f j = hi n i)).card) := by
          intro hodd
          have := (hf (hi n i)).mp hodd
          rw [hi_val_lt n i hi_lt] at this
          omega
        rw [Nat.not_odd_iff_even] at h2
        constructor
        · intro _; exact hi_lt
        · intro _
          rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
          exact ⟨a + b, by omega⟩
      · have hempty : (Finset.univ.filter (fun j => rho n k f j = i)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _
          intro hcontra
          have : (rho n k f j).val < n := lo_lt n (f j)
          rw [hcontra] at this
          omega
        rw [hempty, Finset.card_empty]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd h hi_lt
  have phi_madd : ∀ (n k : ℕ+) (g : Fin k → Fin (2*n)) (a b : Fin k → ZMod 2),
      (fun (w : Fin (n:ℕ)) => ∑ j, if (g j).val = w.val then (a + b) j else 0)
        = (fun (w : Fin (n:ℕ)) => ∑ j, if (g j).val = w.val then a j else 0)
          + (fun (w : Fin (n:ℕ)) => ∑ j, if (g j).val = w.val then b j else 0) := by
    intro n k g a b
    ext w
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  let phi : ∀ (n k : ℕ+), (Fin k → Fin (2*n)) → ((Fin k → ZMod 2) →+ (Fin (n:ℕ) → ZMod 2)) := fun n k g =>
    AddMonoidHom.mk' (fun (s : Fin k → ZMod 2) => (fun (w : Fin (n:ℕ)) => ∑ j, if (g j).val = w.val then s j else 0)) (phi_madd n k g)
  have phi_apply : ∀ (n k : ℕ+) (g : Fin k → Fin (2*n)) (s : Fin k → ZMod 2) (w : Fin n), phi n k g s w = ∑ j, if (g j).val = w.val then s j else 0 := fun n k g s w => rfl
  have phi_surj : ∀ (n k : ℕ+) (g : Fin k → Fin (2*n)) (hblock : ∀ w : Fin n, ∃ j, (g j).val = w.val), Function.Surjective (phi n k g) := by
    intro n k g hblock
    intro t
    classical
    choose jrep hjrep using hblock
    refine ⟨fun j => ∑ w : Fin n, if jrep w = j then t w else 0, ?_⟩
    ext w
    rw [phi_apply]
    have step1 : (∑ j, if (g j).val = w.val then (∑ w' : Fin n, if jrep w' = j then t w' else 0) else 0)
        = ∑ w' : Fin n, ∑ j, if (g j).val = w.val then (if jrep w' = j then t w' else 0) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      by_cases hp : (g j).val = w.val
      · simp only [if_pos hp]
      · simp only [if_neg hp, Finset.sum_const_zero]
    rw [step1]
    have step2 : ∀ w' : Fin n, (∑ j, if (g j).val = w.val then (if jrep w' = j then t w' else 0) else 0)
        = if w' = w then t w' else 0 := by
      intro w'
      rw [Finset.sum_eq_single (jrep w')]
      · rw [hjrep w']
        by_cases hww : w'.val = w.val
        · have : w' = w := Fin.ext hww
          subst this
          simp
        · rw [if_neg hww, if_neg (fun e => hww (by rw [e]))]
      · intro j _ hj
        have hjne : jrep w' ≠ j := fun e => hj e.symm
        simp only [if_neg hjne]
        split_ifs <;> rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl (fun w' _ => step2 w')]
    rw [Finset.sum_ite_eq']
    simp
  have card_kernel_2pow : ∀ (n k : ℕ+) (g : Fin k → Fin (2*n)) (hnk : (n:ℕ) ≤ k) (hblock : ∀ w : Fin n, ∃ j, (g j).val = w.val), Nat.card (phi n k g).ker = 2^((k:ℕ) - n) := by
    intro n k g hnk hblock
    have hsurj := phi_surj n k g hblock
    have hcard : Nat.card (phi n k g).ker * (phi n k g).ker.index = Nat.card (Fin k → ZMod 2) :=
      AddSubgroup.card_mul_index _
    rw [AddSubgroup.index_ker] at hcard
    have hrange : Nat.card (phi n k g).range = Nat.card (Fin (n:ℕ) → ZMod 2) := by
      rw [AddMonoidHom.range_eq_top.mpr hsurj]; simp
    rw [hrange] at hcard
    have hG : Nat.card (Fin k → ZMod 2) = 2^(k:ℕ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]; simp [ZMod.card]
    have hH : Nat.card (Fin (n:ℕ) → ZMod 2) = 2^(n:ℕ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]; simp [ZMod.card]
    rw [hG, hH] at hcard
    have h2 : (2:ℕ)^(k:ℕ) = 2^((k:ℕ)-n) * 2^(n:ℕ) := by rw [← pow_add]; congr 1; omega
    rw [h2] at hcard
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hcard
  have card_ker_eq_filter : ∀ (n k : ℕ+) (g : Fin k → Fin (2*n)), Nat.card (phi n k g).ker = (Finset.univ.filter (fun s => phi n k g s = 0)).card := by
    intro n k g
    rw [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype]
    congr 1
    apply Finset.filter_congr
    intro s _
    rw [AddMonoidHom.mem_ker]
  have block_nonempty : ∀ (n k : ℕ+) (g : Fin k → Fin (2*n)) (hg : g ∈ Mset n k), ∀ w : Fin n, ∃ j, (g j).val = w.val := by
    intro n k g hg
    simp only [Mset] at hg; rw [Finset.mem_filter] at hg
    obtain ⟨_, hlt, htgt⟩ := hg
    rw [mem_target_iff] at htgt
    intro w
    have hwlt : w.val < 2 * n := by have := w.2; omega
    have hodd := (htgt ⟨w.val, hwlt⟩).mpr (by simpa using w.2)
    rw [Nat.odd_iff] at hodd
    have hpos : 0 < (Finset.univ.filter (fun j => g j = ⟨w.val, hwlt⟩)).card := by omega
    rw [Finset.card_pos] at hpos
    obtain ⟨j, hj⟩ := hpos
    rw [Finset.mem_filter] at hj
    exact ⟨j, by rw [hj.2]⟩
  have zmod2_sum_ite : ∀ (k : ℕ+) (P : Fin k → Prop) [DecidablePred P], (∑ j, if P j then (1:ZMod 2) else 0) = ((Finset.univ.filter (fun j => P j)).card : ZMod 2) := by
    intro k P _inst
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    simp [nsmul_eq_mul]
  have zmod2_eq_zero_iff_even : ∀ (m : ℕ), ((m : ZMod 2) = 0) ↔ Even m := by
    intro m
    rw [ZMod.natCast_zmod_eq_zero_iff_dvd]
    rw [Nat.even_iff]
    omega
  have zmod2_self_ite : ∀ (x : ZMod 2), (if x = 1 then (1:ZMod 2) else 0) = x := by
    intro x
    fin_cases x <;> decide
  have phi_eq_card : ∀ (n k : ℕ+) (g : Fin k → Fin (2*n)) (s : Fin k → ZMod 2) (w : Fin n), phi n k g s w
        = ((Finset.univ.filter (fun j => (g j).val = w.val ∧ s j = 1)).card : ZMod 2) := by
    intro n k g s w
    rw [phi_apply]
    rw [← zmod2_sum_ite k (fun j => (g j).val = w.val ∧ s j = 1)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hgw : (g j).val = w.val
    · rw [if_pos hgw]
      by_cases hsj : s j = 1
      · rw [if_pos ⟨hgw, hsj⟩, hsj]
      · rw [if_neg (fun h => hsj h.2), ← zmod2_self_ite (s j), if_neg hsj]
    · rw [if_neg hgw, if_neg (fun h => hgw h.1)]
  have g_lt : ∀ (n k : ℕ+) (g : Fin k → Fin (2*n)) (hg : g ∈ Mset n k) (j : Fin k), (g j).val < n := by
    intro n k g hg j
    simp only [Mset] at hg; rw [Finset.mem_filter] at hg; exact hg.2.1 j
  have f_cases : ∀ (n k : ℕ+) (g f : Fin k → Fin (2*n)) (hg : g ∈ Mset n k) (hrho : rho n k f = g) (j : Fin k), f j = g j ∨ f j = hi n (g j) := by
    intro n k g f hg hrho j
    have hloj : lo n (f j) = g j := congrFun hrho j
    have := lo_eq_iff n (f j) (g j) (g_lt n k g hg j)
    exact this.mp hloj
  have fiber_card : ∀ (n k : ℕ+) (hnk : (n:ℕ) ≤ k) (g : Fin k → Fin (2*n)) (hg : g ∈ Mset n k), ((Nset n k).filter (fun f => rho n k f = g)).card = 2^((k:ℕ) - n) := by
    intro n k hnk g hg
    rw [← card_kernel_2pow n k g hnk (block_nonempty n k g hg)]
    rw [card_ker_eq_filter]
    classical
    apply Finset.card_bij'
      (fun f _ => (fun j => if f j = hi n (g j) then (1:ZMod 2) else 0))
      (fun s _ => (fun j => if s j = 1 then hi n (g j) else g j))
    · intro f hf
      simp only [Finset.mem_filter, Nset, Finset.mem_univ, true_and] at hf
      obtain ⟨hfN, hfrho⟩ := hf
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext w
      rw [phi_apply]
      simp only [Pi.zero_apply]
      have key : (∑ j, if (g j).val = w.val then (if f j = hi n (g j) then (1:ZMod 2) else 0) else 0)
          = ((Finset.univ.filter (fun j => f j = hi n ⟨w.val, by have := w.2; omega⟩)).card : ZMod 2) := by
        rw [← zmod2_sum_ite k (fun j => f j = hi n ⟨w.val, by have := w.2; omega⟩)]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hgw : (g j).val = w.val
        · rw [if_pos hgw]
          have hgeq : g j = ⟨w.val, by have := w.2; omega⟩ := Fin.ext hgw
          rw [hgeq]
        · rw [if_neg hgw]
          rw [if_neg]
          intro hcontra
          have hlo : lo n (f j) = g j := congrFun hfrho j
          have hwlt : w.val < n := by simpa using w.2
          rw [hcontra] at hlo
          rw [lo_hi n ⟨w.val, by have := w.2; omega⟩ (by simpa using hwlt)] at hlo
          exact hgw (by rw [← hlo])
      rw [key]
      rw [zmod2_eq_zero_iff_even]
      rw [mem_target_iff] at hfN
      have := hfN (hi n ⟨w.val, by have := w.2; omega⟩)
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have := this.mp hodd
      exact absurd this (hi_not_lt n _)
    · intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨_, hsk⟩ := hs
      have hphi : ∀ w : Fin n, phi n k g s w = 0 := fun w => congrFun hsk w
      set f' : Fin k → Fin (2*n) := fun j => if s j = 1 then hi n (g j) else g j with hf'def
      have hrho : rho n k f' = g := by
        ext j
        simp only [rho, hf'def]
        by_cases hsj : s j = 1
        · rw [if_pos hsj, lo_hi n (g j) (g_lt n k g hg j)]
        · rw [if_neg hsj, lo_val_lt n (g j) (g_lt n k g hg j)]
      have hphicard : ∀ i : Fin (2*n), i.val < n →
          Even ((Finset.univ.filter (fun j => g j = i ∧ s j = 1)).card) := by
        intro i hilt
        rw [← zmod2_eq_zero_iff_even]
        have h1 := hphi ⟨i.val, hilt⟩
        rw [phi_eq_card] at h1
        rw [← h1]
        have hfeq : (Finset.univ.filter (fun j => g j = i ∧ s j = 1))
            = (Finset.univ.filter (fun j => (g j).val = (⟨i.val, hilt⟩ : Fin n).val ∧ s j = 1)) := by
          apply Finset.filter_congr
          intro j _
          simp only [eq_iff_iff]
          constructor
          · intro ⟨h, hs1⟩; exact ⟨by rw [h], hs1⟩
          · intro ⟨h, hs1⟩; exact ⟨Fin.ext h, hs1⟩
        rw [hfeq]
      refine Finset.mem_filter.mpr ⟨?_, hrho⟩
      simp only [Nset]; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_target_iff]
      intro i
      by_cases hi_lt : i.val < n
      · have hset : (Finset.univ.filter (fun j => f' j = i))
            = (Finset.univ.filter (fun j => g j = i)) \ (Finset.univ.filter (fun j => g j = i ∧ s j = 1)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hf'def]
          constructor
          · intro hfj
            by_cases hsj : s j = 1
            · rw [if_pos hsj] at hfj
              exfalso
              have hv : (hi n (g j)).val = i.val := congrArg Fin.val hfj
              have := hi_not_lt n (g j)
              omega
            · rw [if_neg hsj] at hfj
              exact ⟨hfj, fun h => hsj h.2⟩
          · intro ⟨hgi, hns⟩
            by_cases hsj : s j = 1
            · exact absurd ⟨hgi, hsj⟩ hns
            · rw [if_neg hsj]; exact hgi
        have hsub : (Finset.univ.filter (fun j => g j = i ∧ s j = 1))
            ⊆ (Finset.univ.filter (fun j => g j = i)) := by
          intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩
        have hodd : Odd ((Finset.univ.filter (fun j => f' j = i)).card) := by
          rw [hset, Finset.card_sdiff_of_subset hsub]
          have hgcard : Odd ((Finset.univ.filter (fun j => g j = i)).card) := by
            simp only [Mset] at hg; rw [Finset.mem_filter] at hg
            have htg := hg.2.2
            rw [mem_target_iff] at htg
            exact (htg i).mpr hi_lt
          have heven := hphicard i hi_lt
          rcases hgcard with ⟨a, ha⟩; rcases heven with ⟨b, hb⟩
          have hble := Finset.card_le_card hsub
          exact ⟨a - b, by omega⟩
        exact ⟨fun _ => hi_lt, fun _ => hodd⟩
      · have hset : (Finset.univ.filter (fun j => f' j = i))
            = (Finset.univ.filter (fun j => g j = lo n i ∧ s j = 1)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf'def]
          constructor
          · intro hfj
            by_cases hsj : s j = 1
            · rw [if_pos hsj] at hfj
              refine ⟨?_, hsj⟩
              have hlofj : lo n (hi n (g j)) = lo n i := by rw [hfj]
              rw [lo_hi n (g j) (g_lt n k g hg j)] at hlofj
              exact hlofj
            · rw [if_neg hsj] at hfj
              exfalso
              have hv : (g j).val = i.val := congrArg Fin.val hfj
              have := g_lt n k g hg j
              omega
          · intro ⟨hgli, hsj⟩
            rw [if_pos hsj, hgli]
            apply Fin.ext
            rw [hi_val]
            rw [lo_val_lt n (lo n i) (lo_lt n i)]
            rw [lo_val_ge n i hi_lt]
            have := i.2; omega
        have heven : Even ((Finset.univ.filter (fun j => f' j = i)).card) := by
          rw [hset]
          exact hphicard (lo n i) (lo_lt n i)
        constructor
        · intro hodd
          exact absurd heven (Nat.not_even_iff_odd.mpr hodd)
        · intro h; exact absurd h hi_lt
    · intro f hf
      simp only [Finset.mem_filter, Nset, Finset.mem_univ, true_and] at hf
      obtain ⟨_, hfrho⟩ := hf
      funext j
      have hgne : g j ≠ hi n (g j) := by
        intro hcontra
        have hv : (g j).val = (hi n (g j)).val := congrArg Fin.val hcontra
        rw [hi_val, lo_val_lt n (g j) (g_lt n k g hg j)] at hv
        omega
      dsimp only
      by_cases hc : f j = hi n (g j)
      · rw [if_pos hc, if_pos rfl, hc]
      · rw [if_neg hc, if_neg (by decide : ¬ (0:ZMod 2) = 1)]
        rcases f_cases n k g f hg hfrho j with h | h
        · exact h.symm
        · exact absurd h hc
    · intro s hs
      rw [Finset.mem_filter] at hs
      funext j
      have hgne : g j ≠ hi n (g j) := by
        intro hcontra
        have hv : (g j).val = (hi n (g j)).val := congrArg Fin.val hcontra
        rw [hi_val, lo_val_lt n (g j) (g_lt n k g hg j)] at hv
        omega
      dsimp only
      by_cases hsj : s j = 1
      · rw [if_pos hsj, if_pos rfl, hsj]
      · rw [if_neg hsj, if_neg (fun h => hgne h)]
        have hs0 : s j = 0 := by
          rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (s j) with h | h
          · exact h
          · exact absurd h hsj
        exact hs0.symm
  have main_count : ∀ (n k : ℕ+) (hnk : (n:ℕ) ≤ k), N n k = 2^((k:ℕ) - n) * M n k := by
    intro n k hnk
    rw [Ncard, Mcard]
    rw [Finset.card_eq_sum_card_fiberwise (fun f hf => rho_mem n k f hf)]
    rw [Finset.sum_congr rfl (fun g hg => fiber_card n k hnk g hg)]
    rw [Finset.sum_const, smul_eq_mul]
    rw [mul_comm]
  have M_pos : ∀ (n k : ℕ+) (hnk : (n:ℕ) ≤ k) (hev : Even ((k:ℕ) - n)), 0 < M n k := by
    intro n k hnk hev
    classical
    rw [Mcard, Finset.card_pos]
    have hn1 : (1:ℕ) ≤ n := n.2
    have hn2 : (0:ℕ) < 2 * n := by omega
    set wf : Fin k → Fin (2*n) := fun j => ⟨if j.val < n then j.val else 0, by
        split
        · rename_i h; omega
        · omega⟩ with hwf
    have hwlt : ∀ j, (wf j).val < n := by
      intro j; simp only [hwf]; split
      · rename_i h; exact h
      · omega
    have hwval : ∀ j, (wf j).val = (if j.val < n then j.val else 0) := fun j => rfl
    refine ⟨wf, ?_⟩
    simp only [Mset]; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hwlt, ?_⟩
    rw [mem_target_iff]
    intro i
    by_cases hin : i.val < n
    · refine ⟨fun _ => hin, fun _ => ?_⟩
      by_cases hi0 : i.val = 0
      · have hset : (Finset.univ.filter (fun j : Fin k => wf j = i))
            = Finset.univ.filter (fun j : Fin k => j.val = 0 ∨ ¬ j.val < n) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj
            have := congrArg Fin.val hj
            rw [hwval] at this
            rw [hi0] at this
            split at this
            · rename_i h; left; omega
            · rename_i h; right; exact h
          · intro hj
            apply Fin.ext
            rw [hwval, hi0]
            rcases hj with h | h
            · rw [if_pos (by omega)]; omega
            · rw [if_neg h]
        rw [hset]
        have hcard : (Finset.univ.filter (fun j : Fin k => j.val = 0 ∨ ¬ j.val < n)).card = 1 + ((k:ℕ) - n) := by
          rw [Finset.filter_or]
          rw [Finset.card_union_of_disjoint]
          · congr 1
            · rw [show (Finset.univ.filter (fun j : Fin k => j.val = 0)) = {(⟨0, by have := k.2; omega⟩ : Fin k)} from by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  constructor
                  · intro h; apply Fin.ext; simpa using h
                  · intro h; rw [h]]
              simp
            · rw [show ((k:ℕ) - n) = (Finset.univ : Finset (Fin ((k:ℕ) - n))).card from (Finset.card_fin _).symm]
              symm
              apply Finset.card_bij (fun m _ => (⟨m.val + n, by have := m.2; omega⟩ : Fin k))
              · intro m _
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega
              · intro m1 _ m2 _ heq
                apply Fin.ext
                have := congrArg Fin.val heq
                simp only at this
                omega
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                refine ⟨⟨j.val - n, by have := j.2; omega⟩, Finset.mem_univ _, ?_⟩
                apply Fin.ext
                simp only
                omega
          · rw [Finset.disjoint_left]
            intro j h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
        rw [hcard]
        rcases hev with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      · have hset : (Finset.univ.filter (fun j : Fin k => wf j = i)) = {(⟨i.val, by have := i.2; omega⟩ : Fin k)} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hj
            have := congrArg Fin.val hj
            rw [hwval] at this
            apply Fin.ext
            split at this
            · rename_i h; simpa using this
            · rename_i h; omega
          · intro hj
            apply Fin.ext
            rw [hwval, hj]
            rw [if_pos hin]
        rw [hset, Finset.card_singleton]
        exact ⟨0, by omega⟩
    · refine ⟨fun hodd => ?_, fun h => absurd h hin⟩
      exfalso
      have hset : (Finset.univ.filter (fun j : Fin k => wf j = i)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hj
        have := hwlt j
        rw [hj] at this
        omega
      rw [hset, Finset.card_empty] at hodd
      exact (by decide : ¬ Odd 0) hodd
  have hnkN : (n:ℕ) ≤ k := hnk
  have hevN : Even ((k:ℕ) - n) := by
    rcases eq_or_lt_of_le hnk with heq | hlt
    · exfalso
      subst heq
      have hk1 : (n - n : ℕ+) = 1 := by
        apply PNat.coe_injective
        rw [PNat.sub_coe, if_neg (by simp), PNat.one_coe]
      rw [hk1] at hnk'
      obtain ⟨r, hr⟩ := hnk'
      have : ((1:ℕ+):ℕ) = (r:ℕ) + (r:ℕ) := by rw [hr]; push_cast; ring
      rw [PNat.one_coe] at this
      omega
    · obtain ⟨r, hr⟩ := hnk'
      refine ⟨(r:ℕ), ?_⟩
      have h1 : ((k - n : ℕ+) : ℕ) = (r:ℕ) + (r:ℕ) := by rw [hr]; push_cast; ring
      rw [PNat.sub_coe, if_pos hlt] at h1
      omega
  have hmain := main_count n k hnkN
  have hMpos : (0:ℝ) < (M n k : ℝ) := by exact_mod_cast M_pos n k hnkN hevN
  simp only []
  rw [div_eq_iff (ne_of_gt hMpos)]
  have hcast : ((N n k : ℕ) : ℝ) = ((2^((k:ℕ) - n) * M n k : ℕ) : ℝ) := by rw [hmain]
  push_cast at hcast ⊢
  exact hcast
