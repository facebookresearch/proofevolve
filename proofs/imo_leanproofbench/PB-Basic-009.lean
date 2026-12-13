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

-- Let $a_1,a_2,...,a_{18}$ be 18 real numbers, not necessarily distinct, with average $m$. Let $A$ denote the number of triples $1 \le i < j < k \le 18$ for which $a_i + a_j + a_k \ge 3m$. What is the minimum possible value of $A$?
-- Answer: $136$

-- Let $a_1,a_2,...,a_{18}$ be 18 real numbers, not necessarily distinct
-- the indexing doesn't matter, so we use Lean's default indexing from zero
variable (a : Fin 18 → ℝ)

-- $m$ is the average of $a$
noncomputable
def m : ℝ := (∑ i : Fin 18, a i) / 18

-- Let $A$ denote the number of triples $1 \le i < j < k \le 18$ for which $a_i + a_j + a_k \ge 3m$.
noncomputable
def A : ℕ :=
    { (i, j, k) : Fin 18 × Fin 18 × Fin 18 |
    i < j ∧ j < k ∧ a i + a j + a k ≥ 3 * (m a) }.ncard

-- prove that the minimum is 136
theorem PBBasic009 : iInf A = 136 := by
    classical
    -- ============ Upper bound: construction achieving 136 ============
    set a0 : Fin 18 → ℝ := fun i => if i = 0 then (17:ℝ) else -1 with ha0
    have hEx : A a0 = 136 := by
      have hm : m a0 = 0 := by
        unfold m
        have hsum : (∑ i : Fin 18, a0 i) = 0 := by
          have step : ∀ i : Fin 18, a0 i = (if i = 0 then (18:ℝ) else 0) - 1 := by
            intro i; simp only [ha0]; split <;> ring
          rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_sub_distrib,
              Finset.sum_ite_eq' Finset.univ (0 : Fin 18) (fun _ => (18:ℝ))]
          simp
        rw [hsum]; norm_num
      unfold A
      rw [hm]
      have hset : { (i, j, k) : Fin 18 × Fin 18 × Fin 18 |
          i < j ∧ j < k ∧ a0 i + a0 j + a0 k ≥ 3 * (0:ℝ) }
          = ↑(Finset.filter (fun (t : Fin 18 × Fin 18 × Fin 18) =>
              t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 = 0) Finset.univ) := by
        ext ⟨i, j, k⟩
        simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hij, hjk, hsum⟩
          refine ⟨hij, hjk, ?_⟩
          have hj0 : j ≠ 0 := by
            intro h; rw [h] at hij; exact absurd hij (Fin.not_lt_zero i)
          have hk0 : k ≠ 0 := by
            intro h; rw [h] at hjk; exact absurd hjk (Fin.not_lt_zero j)
          by_contra hi0
          simp only [ha0, hi0, hj0, hk0] at hsum
          norm_num at hsum
        · rintro ⟨hij, hjk, hi0⟩
          refine ⟨hij, hjk, ?_⟩
          have hj0 : j ≠ 0 := by
            intro h; rw [h] at hij; exact absurd hij (Fin.not_lt_zero i)
          have hk0 : k ≠ 0 := by
            intro h; rw [h] at hjk; exact absurd hjk (Fin.not_lt_zero j)
          simp only [ha0, hi0, hj0, hk0, if_pos]
          norm_num
      rw [hset, Set.ncard_coe_finset]
      set_option maxRecDepth 100000 in decide
    -- ============ Lower bound: ∀ a, 136 ≤ A a ============
    have hLB : ∀ a : Fin 18 → ℝ, 136 ≤ A a := by
      intro a
      set M : ℝ := 3 * (m a) with hMdef
      -- (T) transitivity of Perm on equal-card finsets
      have htrans : ∀ (S T : Finset (Fin 18)), S.card = T.card →
          ∃ g : Equiv.Perm (Fin 18), Finset.image g S = T := by
        intro S T h
        have hST : Nonempty ({x // x ∈ S} ≃ {x // x ∈ T}) :=
          ⟨Fintype.equivOfCardEq (by
            rw [Fintype.card_subtype, Fintype.card_subtype,
                Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
                Finset.univ_inter, Finset.univ_inter]; exact h)⟩
        have hc : (Finset.univ.filter (fun x : Fin 18 => x ∉ S)).card
            = (Finset.univ.filter (fun x : Fin 18 => x ∉ T)).card := by
          rw [Finset.filter_not, Finset.filter_not, Finset.card_univ_diff, Finset.card_univ_diff,
              Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.univ_inter, h]
        have hSTc : Nonempty ({x // ¬ x ∈ S} ≃ {x // ¬ x ∈ T}) :=
          ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hc)⟩
        obtain ⟨e1⟩ := hST; obtain ⟨e2⟩ := hSTc
        set g0 : Equiv.Perm (Fin 18) := (Equiv.sumCompl (· ∈ S)).symm.trans
          ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T))) with hg0
        refine ⟨g0, ?_⟩
        have hforward : ∀ x, x ∈ S → g0 x ∈ T := by
          intro x hx
          rw [hg0]
          simp only [Equiv.trans_apply]
          rw [Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ S)) hx]
          simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
          exact (e1 ⟨x, hx⟩).2
        have hsub : Finset.image g0 S ⊆ T := by
          intro y hy; rw [Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy; exact hforward x hx
        have hcard : (Finset.image g0 S).card = T.card := by
          rw [Finset.card_image_of_injective _ (Equiv.injective _), h]
        exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      -- (F) fiber equality (same base B)
      have hfib : ∀ (B S S' : Finset (Fin 18)), S.card = 3 → S'.card = 3 →
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) => Finset.image σ B = S)).card
          = (Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) => Finset.image σ B = S')).card := by
        intro B S S' hS hS'
        obtain ⟨g, hg⟩ := htrans S S' (by rw [hS, hS'])
        have himg : ∀ (h σ : Equiv.Perm (Fin 18)) (X : Finset (Fin 18)),
            Finset.image (h * σ) X = Finset.image h (Finset.image σ X) := by
          intro h σ X; rw [Finset.image_image]; rfl
        have hg' : Finset.image (⇑(g⁻¹)) S' = S := by
          rw [← hg, Finset.image_image]
          have hcomp : (⇑(g⁻¹) ∘ ⇑g) = id := by funext x; simp
          rw [hcomp, Finset.image_id]
        apply Finset.card_bij' (fun σ _ => g * σ) (fun τ _ => g⁻¹ * τ)
        · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; rw [himg, hσ, hg]
        · intro τ hτ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          rw [himg (g⁻¹) τ B, hτ, hg']
        · intro σ hσ; simp [← mul_assoc]
        · intro τ hτ; simp [← mul_assoc]
      -- base blocks
      set blk : Fin 18 → Fin 6 := fun i => ⟨i.val / 3, by omega⟩ with hblk
      set base : Fin 6 → Finset (Fin 18) := fun b => Finset.univ.filter (fun i => blk i = b) with hbase
      have hbasecard : ∀ b : Fin 6, (base b).card = 3 := by
        intro b; fin_cases b <;> (rw [hbase]; decide)
      -- (L1) each perm has a good block
      have hL1 : ∀ σ : Equiv.Perm (Fin 18), ∃ b : Fin 6, M ≤ ∑ x ∈ Finset.image σ (base b), a x := by
        intro σ
        have hpart : ∑ b : Fin 6, ∑ x ∈ Finset.image σ (base b), a x = ∑ i : Fin 18, a i := by
          have h1 : ∀ b, ∑ x ∈ Finset.image σ (base b), a x = ∑ i ∈ base b, a (σ i) := by
            intro b; rw [Finset.sum_image]; intro x _ y _ hxy; exact σ.injective hxy
          simp_rw [h1]
          have h2 : ∑ b : Fin 6, ∑ i ∈ base b, a (σ i) = ∑ i : Fin 18, a (σ i) := by
            rw [← Finset.sum_fiberwise Finset.univ blk (fun i => a (σ i))]
          rw [h2]; exact Equiv.sum_comp σ a
        have hsum6M : ∑ i : Fin 18, a i = 6 * M := by
          rw [hMdef]; unfold m; field_simp; ring
        rw [hsum6M] at hpart
        by_contra hcon
        push_neg at hcon
        have hlt : ∑ b : Fin 6, ∑ x ∈ Finset.image σ (base b), a x < ∑ _b : Fin 6, M := by
          apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩
          intro b _; exact hcon b
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
        rw [hpart] at hlt; norm_num at hlt
      -- good predicate and Asub
      set good : Finset (Fin 18) → Prop := fun S => M ≤ ∑ x ∈ S, a x with hgood
      set Asub : ℕ := ((Finset.powersetCard 3 (Finset.univ : Finset (Fin 18))).filter good).card with hAsub
      have hBmaps : ∀ (b : Fin 6) (σ : Equiv.Perm (Fin 18)),
          Finset.image σ (base b) ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 18)) := by
        intro b σ
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ σ.injective, hbasecard b]⟩
      set c : Fin 6 → ℕ := fun b =>
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) => Finset.image σ (base b) = base b)).card with hc
      have hfibconst : ∀ (b : Fin 6), ∀ S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 18)),
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) => Finset.image σ (base b) = S)).card = c b := by
        intro b S hS
        rw [Finset.mem_powersetCard] at hS
        rw [hc]; exact hfib (base b) S (base b) hS.2 (hbasecard b)
      -- |P| = 816 * c b
      have hPall : ∀ b : Fin 6, (Finset.univ : Finset (Equiv.Perm (Fin 18))).card = 816 * c b := by
        intro b
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun σ : Equiv.Perm (Fin 18) => Finset.image σ (base b))
          (t := Finset.powersetCard 3 (Finset.univ : Finset (Fin 18))) (fun σ _ => hBmaps b σ)]
        rw [Finset.sum_congr rfl (fun S hS => hfibconst b S hS)]
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
        congr 1
      -- |G_b| = Asub * c b
      have hGb : ∀ b : Fin 6,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) => good (Finset.image σ (base b)))).card
          = Asub * c b := by
        intro b
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun σ : Equiv.Perm (Fin 18) => Finset.image σ (base b))
          (t := (Finset.powersetCard 3 (Finset.univ : Finset (Fin 18))).filter good)
          (fun σ hσ => by
            rw [Finset.mem_coe, Finset.mem_filter] at hσ
            rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨hBmaps b σ, hσ.2⟩)]
        rw [hAsub]
        have hstep : ∀ S ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 18))).filter good,
            (Finset.filter (fun σ : Equiv.Perm (Fin 18) => Finset.image σ (base b) = S)
              (Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) =>
                good (Finset.image σ (base b))))).card = c b := by
          intro S hS
          rw [Finset.mem_filter] at hS
          have hset : Finset.filter (fun σ : Equiv.Perm (Fin 18) => Finset.image σ (base b) = S)
                (Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) => good (Finset.image σ (base b))))
              = Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) => Finset.image σ (base b) = S) := by
            ext σ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, h2⟩; exact h2
            · intro h2; exact ⟨by rw [h2]; exact hS.2, h2⟩
          rw [hset, hfibconst b S hS.1]
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, smul_eq_mul]
      -- |P| ≤ ∑ |G_b|
      have hLe : (Finset.univ : Finset (Equiv.Perm (Fin 18))).card
          ≤ ∑ b : Fin 6, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) =>
              good (Finset.image σ (base b)))).card := by
        have hcover : (Finset.univ : Finset (Equiv.Perm (Fin 18)))
            ⊆ Finset.univ.biUnion (fun b : Fin 6 => Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) =>
                good (Finset.image σ (base b)))) := by
          intro σ _
          rw [Finset.mem_biUnion]
          obtain ⟨b, hb⟩ := hL1 σ
          exact ⟨b, Finset.mem_univ b, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ σ, hb⟩⟩
        calc (Finset.univ : Finset (Equiv.Perm (Fin 18))).card
            ≤ (Finset.univ.biUnion (fun b : Fin 6 => Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) =>
                good (Finset.image σ (base b))))).card := Finset.card_le_card hcover
          _ ≤ ∑ b : Fin 6, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) =>
                good (Finset.image σ (base b)))).card := Finset.card_biUnion_le
      -- arithmetic ⇒ 136 ≤ Asub
      set P : ℕ := (Finset.univ : Finset (Equiv.Perm (Fin 18))).card with hPdef
      set SC : ℕ := ∑ b : Fin 6, c b with hSC
      have hLe2 : P ≤ Asub * SC := by
        calc P ≤ ∑ b : Fin 6, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 18) =>
                  good (Finset.image σ (base b)))).card := hLe
          _ = ∑ b : Fin 6, Asub * c b := by rw [Finset.sum_congr rfl (fun b _ => hGb b)]
          _ = Asub * SC := by rw [hSC, Finset.mul_sum]
      have h816SC : 816 * SC = 6 * P := by
        rw [hSC, Finset.mul_sum, Finset.sum_congr rfl (fun b _ => (hPall b).symm),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hPpos : 0 < P := by rw [hPdef, Finset.card_univ]; exact Fintype.card_pos
      have hfinal : 816 * P ≤ 6 * Asub * P := by
        calc 816 * P ≤ 816 * (Asub * SC) := Nat.mul_le_mul_left 816 hLe2
          _ = Asub * (816 * SC) := by ring
          _ = Asub * (6 * P) := by rw [h816SC]
          _ = 6 * Asub * P := by ring
      have hmul : 816 ≤ 6 * Asub := Nat.le_of_mul_le_mul_right hfinal hPpos
      have hAsub136 : 136 ≤ Asub := by omega
      -- relate Asub to A a
      set Trip : Finset (Fin 18 × Fin 18 × Fin 18) :=
        Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ M ≤ a t.1 + a t.2.1 + a t.2.2)
        with hTrip
      have hinj : Asub ≤ Trip.card := by
        rw [hAsub]
        set f : Finset (Fin 18) → Fin 18 × Fin 18 × Fin 18 := fun S =>
          if h : S.card = 3 then (S.orderEmbOfFin h 0, S.orderEmbOfFin h 1, S.orderEmbOfFin h 2)
          else (0, 0, 0) with hf
        apply Finset.card_le_card_of_injOn f
        · intro S hS
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
          obtain ⟨⟨_, hcard⟩, hgd⟩ := hS
          rw [hf]; simp only [hcard, dif_pos]
          rw [Finset.mem_coe, hTrip, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · apply (S.orderEmbOfFin hcard).strictMono; decide
          · apply (S.orderEmbOfFin hcard).strictMono; decide
          · have hsum : ∑ x ∈ S, a x
                = a (S.orderEmbOfFin hcard 0) + a (S.orderEmbOfFin hcard 1)
                  + a (S.orderEmbOfFin hcard 2) := by
              conv_lhs => rw [← Finset.image_orderEmbOfFin_univ S hcard]
              rw [Finset.sum_image (by intro x _ y _ hxy; exact (S.orderEmbOfFin hcard).injective hxy)]
              rw [Fin.sum_univ_three]
            rw [hgood] at hgd
            rw [← hsum]; exact hgd
        · intro S hS T hT hST
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS hT
          obtain ⟨⟨_, hcS⟩, _⟩ := hS
          obtain ⟨⟨_, hcT⟩, _⟩ := hT
          rw [hf] at hST
          simp only [hcS, hcT, dif_pos, Prod.mk.injEq] at hST
          obtain ⟨h0, h1, h2⟩ := hST
          have hrecS : ({S.orderEmbOfFin hcS 0, S.orderEmbOfFin hcS 1, S.orderEmbOfFin hcS 2}
              : Finset (Fin 18)) = S := by
            conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S hcS]
            rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
            simp [Finset.image_insert]
          have hrecT : ({T.orderEmbOfFin hcT 0, T.orderEmbOfFin hcT 1, T.orderEmbOfFin hcT 2}
              : Finset (Fin 18)) = T := by
            conv_rhs => rw [← Finset.image_orderEmbOfFin_univ T hcT]
            rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
            simp [Finset.image_insert]
          rw [← hrecS, ← hrecT, h0, h1, h2]
      -- A a = Trip.card
      have hAeq : A a = Trip.card := by
        unfold A
        have hset : { (i, j, k) : Fin 18 × Fin 18 × Fin 18 |
            i < j ∧ j < k ∧ a i + a j + a k ≥ 3 * (m a) } = ↑Trip := by
          rw [hTrip]
          ext ⟨i, j, k⟩
          simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and, hMdef,
            ge_iff_le]
        rw [hset, Set.ncard_coe_finset]
      rw [hAeq]
      exact le_trans hAsub136 hinj
    -- ============ Combine ============
    apply le_antisymm
    · exact le_trans (ciInf_le (OrderBot.bddBelow _) a0) (le_of_eq hEx)
    · exact le_ciInf hLB
