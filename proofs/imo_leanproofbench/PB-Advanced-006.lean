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
Find all functions$f:\mathbb{Z}\rightarrow\mathbb{Z}$
such that the equation
\[
f(x-f(xy))=f(x)f(1-y)
\]
holds for all $x,y\in\mathbb{Z}$.

Solution: $f_{1}(x)\equiv0$, $f_{2}(x)\equiv1$,
$f_{3}(x)\equiv x$, $f_{4}(x)=\begin{cases}
0, & x=2n\\
1, & x=2n+1
\end{cases}$, where $n\in\mathbb{Z}$, $f_{5}(x)=\begin{cases}
0, & x=3n\\
1, & x=3n+1\\
-1, & x=3n+2
\end{cases}$, where $n\in\mathbb{Z}$
-/
theorem PBAdvanced006 :
    {f : ℤ → ℤ | ∀ x y, f (x - f (x * y)) = f x * f (1 - y)}
      = {(fun _ => 0), (fun _ => 1), id, (fun x => x % 2),
          (fun x => if 3 ∣ x then 0 else if 3 ∣ x - 1 then 1
            else -1)} := by
    classical
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hf
      have hx0 : ∀ y, f (- f 0) = f 0 * f (1 - y) := by
        intro y; have := hf 0 y; simpa using this
      have hconst0 : ∀ z, f 0 * f z = f 0 * f 0 := by
        intro z
        have h1 := hx0 (1 - z); have h2 := hx0 1
        rw [show (1 - (1 - z)) = z by ring] at h1
        rw [show (1 - 1) = (0:ℤ) by ring] at h2
        rw [← h1, ← h2]
      by_cases hf0 : f 0 = 0
      · have hy0 : ∀ x, f x = f x * f 1 := by
          intro x; have := hf x 0
          rw [mul_zero, hf0, sub_zero, sub_zero] at this; exact this
        by_cases hf1 : f 1 = 1
        · have hC : ∀ x, f (x - f x) = 0 := by
            intro x; have h := hf x 1
            rw [mul_one, show (1 - 1) = (0:ℤ) by ring, hf0, mul_zero] at h
            exact h
          have hD : ∀ y, f (1 - f y) = f (1 - y) := by
            intro y; have h := hf 1 y
            rw [one_mul, hf1, one_mul] at h; exact h
          have hZ : ∀ z, f z = 0 → f (1 - z) = 1 := by
            intro z hz; have h := hD z
            rw [hz, sub_zero, hf1] at h; exact h.symm
          have hfm1 : f (-1) ≠ 0 := by
            intro hc
            have h2 : f 2 = 1 := by
              have := hZ (-1) hc
              rw [show (1 - (-1)) = (2:ℤ) by ring] at this; exact this
            have hCc := hC 2
            rw [h2, show (2 - 1) = (1:ℤ) by ring, hf1] at hCc
            exact one_ne_zero hCc
          by_cases hinj : Function.Injective f
          · right; right; left
            funext x
            have hxx : x - f x = 0 := by apply hinj; rw [hC x, hf0]
            simp only [id_eq]; linarith [hxx]
          · have hshiftup : ∀ u v, f u = f v → f (u + 1) = f (v + 1) := by
              intro u v huv
              have h1 := hf (-1) (-u); have h2 := hf (-1) (-v)
              rw [show (-1) * (-u) = u by ring, show (1 - (-u)) = u + 1 by ring] at h1
              rw [show (-1) * (-v) = v by ring, show (1 - (-v)) = v + 1 by ring] at h2
              rw [huv] at h1
              have : f (-1) * f (u + 1) = f (-1) * f (v + 1) := by rw [← h1, ← h2]
              exact mul_left_cancel₀ hfm1 this
            have hH : ∀ u v, f u = f v → f (1 - u) = f (1 - v) := by
              intro u v huv
              have h1 := hD u; have h2 := hD v
              rw [huv] at h1; rw [← h1, ← h2]
            have hshiftdown : ∀ u v, f u = f v → f (u - 1) = f (v - 1) := by
              intro u v huv
              have hh := hH u v huv
              have hup := hshiftup _ _ hh
              have hh2 := hH _ _ hup
              rw [show (1 - (1 - u + 1)) = u - 1 by ring, show (1 - (1 - v + 1)) = v - 1 by ring] at hh2
              exact hh2
            have hshiftZ : ∀ (u v : ℤ), f u = f v → ∀ k : ℤ, f (u + k) = f (v + k) := by
              intro u v huv k
              refine Int.induction_on k ?_ ?_ ?_
              · simpa using huv
              · intro n ih
                have := hshiftup _ _ ih
                rw [show (u + (n + 1)) = (u + n) + 1 by ring,
                    show (v + (n + 1)) = (v + n) + 1 by ring]
                exact this
              · intro n ih
                have := hshiftdown _ _ ih
                rw [show (u + (-(n:ℤ) - 1)) = (u + (-(n:ℤ))) - 1 by ring,
                    show (v + (-(n:ℤ) - 1)) = (v + (-(n:ℤ))) - 1 by ring]
                exact this
            rw [Function.not_injective_iff] at hinj
            obtain ⟨a, b, hab, hne⟩ := hinj
            have hper : ∀ n : ℤ, f (n + (b - a)) = f n := by
              intro n
              have := hshiftZ a b hab (n - a)
              rw [show (a + (n - a)) = n by ring, show (b + (n - a)) = n + (b - a) by ring] at this
              exact this.symm
            have hsq : ∀ x : ℤ, ∃ w, f x * f x = f w := by
              intro x
              refine ⟨x - f (x * (1 - x)), ?_⟩
              have h := hf x (1 - x)
              rw [show (1 - (1 - x)) = x by ring] at h
              exact h.symm
            set d : ℤ := b - a with hddef
            have hdne : d ≠ 0 := by rw [hddef]; intro hc; apply hne; linarith
            have hperk : ∀ (n : ℤ) (k : ℤ), f (n + k * d) = f n := by
              intro n k
              refine Int.induction_on k ?_ ?_ ?_
              · simp
              · intro m ih
                rw [show n + (m + 1) * d = (n + m * d) + d by ring, hper, ih]
              · intro m ih
                rw [show n + (-(m:ℤ) - 1) * d = (n + (-(m:ℤ)) * d) - d by ring]
                have hh := hper ((n + (-(m:ℤ)) * d) - d)
                rw [show ((n + (-(m:ℤ)) * d) - d) + d = n + (-(m:ℤ)) * d by ring] at hh
                rw [← hh, ih]
            have hDpos : 0 < d.natAbs := Int.natAbs_pos.mpr hdne
            set Dn : ℤ := (d.natAbs : ℤ) with hDdef
            have hDne : Dn ≠ 0 := by rw [hDdef]; exact Int.natCast_ne_zero.mpr (by omega)
            have hDposℤ : 0 < Dn := by rw [hDdef]; exact_mod_cast hDpos
            have hdvdD : ∃ q : ℤ, Dn = q * d := by
              rcases Int.natAbs_eq d with h | h
              · exact ⟨1, by rw [hDdef, ← h, one_mul]⟩
              · refine ⟨-1, ?_⟩; rw [hDdef]; nth_rewrite 2 [h]; ring
            obtain ⟨q, hq⟩ := hdvdD
            have hp3D : ∀ (n : ℤ) (k : ℤ), f (n + k * Dn) = f n := by
              intro n k; rw [hq, show k * (q * d) = (k * q) * d by ring, hperk]
            have hredD : ∀ n : ℤ, f n = f (n % Dn) := by
              intro n
              obtain ⟨qq, hqq⟩ : ∃ qq, n = Dn * qq + n % Dn := ⟨n / Dn, (Int.ediv_add_emod n Dn).symm⟩
              conv_lhs => rw [hqq]
              rw [show Dn * qq + n % Dn = (n % Dn) + qq * Dn by ring, hp3D]
            have hrange : ∀ x : ℤ, f x = 0 ∨ f x = 1 ∨ f x = -1 := by
              set S : Finset ℤ := Finset.Ico 0 Dn with hS
              have hSne : S.Nonempty := ⟨0, by rw [hS, Finset.mem_Ico]; exact ⟨le_refl 0, hDposℤ⟩⟩
              set M : ℤ := S.sup' hSne (fun i => |f i|) with hM
              have hbound : ∀ n : ℤ, |f n| ≤ M := by
                intro n
                have hmem : n % Dn ∈ S := by
                  rw [hS, Finset.mem_Ico]
                  exact ⟨Int.emod_nonneg n hDne, Int.emod_lt_of_pos n hDposℤ⟩
                rw [hredD n]; exact Finset.le_sup' (fun i => |f i|) hmem
              have hpow : ∀ (k : ℕ) (x : ℤ), |f x| ^ (2 ^ k) ≤ M := by
                intro k
                induction k with
                | zero => intro x; simpa using hbound x
                | succ m ih =>
                    intro x
                    obtain ⟨w, hw⟩ := hsq x
                    have h2 : |f x| ^ (2 ^ (m+1)) = |f w| ^ (2^m) := by
                      rw [show 2^(m+1) = 2 * 2^m by ring, pow_mul]
                      congr 1
                      rw [show |f x| ^ 2 = |f x * f x| by rw [abs_mul, sq], hw]
                    rw [h2]; exact ih w
              intro x
              by_contra hcon
              push_neg at hcon
              obtain ⟨hz0, hz1, hzm1⟩ := hcon
              have habs : 2 ≤ |f x| := by
                rcases abs_cases (f x) with ⟨he, _⟩ | ⟨he, _⟩ <;> omega
              obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℤ) < 2)
              have hstep1 : (2:ℤ) ^ (2 ^ k) ≤ |f x| ^ (2 ^ k) := pow_le_pow_left₀ (by norm_num) habs (2^k)
              have hstep2 : (2:ℤ)^k ≤ 2^(2^k) := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt Nat.lt_two_pow_self)
              have hstep3 := hpow k x
              omega
            have hR1 : ∀ x, f x = 1 → f (x - 1) = 0 := by
              intro x hx; have := hC x; rw [hx] at this; exact this
            have hR2 : ∀ x, f x = -1 → f (x + 1) = 0 := by
              intro x hx; have := hC x; rw [hx, sub_neg_eq_add] at this; exact this
            have hD1 : ∀ y, f y = 1 → f (1 - y) = 0 := by
              intro y hy; have := hD y
              rw [hy, show (1:ℤ) - 1 = 0 by ring, hf0] at this; exact this.symm
            have hDm : ∀ y, f y = -1 → f (1 - y) = f 2 := by
              intro y hy; have := hD y; rw [hy] at this
              rw [show (1 - (-1)) = (2:ℤ) by ring] at this; exact this.symm
            rcases hrange (-1) with hm1 | hm1 | hm1
            · exact absurd hm1 hfm1
            · have h2 : f 2 = 0 := by
                have := hD1 (-1) hm1
                rw [show (1 - (-1)) = (2:ℤ) by ring] at this; exact this
              have hcoll : f 0 = f 2 := by rw [hf0, h2]
              have hp2 : ∀ k : ℤ, f k = f (k + 2) := by
                intro k
                have := hshiftZ 0 2 hcoll k
                rw [zero_add, show (2 + k) = k + 2 by ring] at this
                exact this
              right; right; right; left
              have hpk2 : ∀ (n : ℤ) (k : ℤ), f (n + k * 2) = f n := by
                intro n k
                refine Int.induction_on k ?_ ?_ ?_
                · simp
                · intro m ih
                  rw [show n + (m + 1) * 2 = (n + m * 2) + 2 by ring, ← hp2, ih]
                · intro m ih
                  have hh := hp2 (n + (-(m:ℤ) - 1) * 2)
                  rw [show (n + (-(m:ℤ) - 1) * 2) + 2 = n + (-(m:ℤ)) * 2 by ring] at hh
                  rw [hh, ih]
              funext n
              have hred2 : f n = f (n % 2) := by
                obtain ⟨qq, hqq⟩ : ∃ qq, n = 2 * qq + n % 2 := ⟨n / 2, (Int.ediv_add_emod n 2).symm⟩
                conv_lhs => rw [hqq]
                rw [show 2 * qq + n % 2 = (n % 2) + qq * 2 by ring, hpk2]
              rcases Int.emod_two_eq_zero_or_one n with hr | hr
              · rw [hred2, hr, hf0]
              · rw [hred2, hr, hf1]
            · have h2ne1 : f 2 ≠ 1 := by
                intro hc
                have := hR1 2 hc
                rw [show (2 - 1) = (1:ℤ) by ring, hf1] at this
                exact one_ne_zero this
              have h2ne0 : f 2 ≠ 0 := by
                intro hc
                have hcoll : f 0 = f 2 := by rw [hf0, hc]
                have hval : f (-1) = f 1 := by
                  have := hshiftZ 0 2 hcoll (-1)
                  simpa using this
                rw [hm1, hf1] at hval
                exact absurd hval (by norm_num)
              have h2 : f 2 = -1 := by
                rcases hrange 2 with h | h | h
                · exact absurd h h2ne0
                · exact absurd h h2ne1
                · exact h
              have hcoll : f (-1) = f 2 := by rw [hm1, h2]
              have hp3 : ∀ k : ℤ, f k = f (k + 3) := by
                intro k
                have := hshiftZ (-1) 2 hcoll (k + 1)
                rw [show (-1 + (k + 1)) = k by ring, show (2 + (k + 1)) = k + 3 by ring] at this
                exact this
              right; right; right; right
              have hpk3 : ∀ (n : ℤ) (k : ℤ), f (n + k * 3) = f n := by
                intro n k
                refine Int.induction_on k ?_ ?_ ?_
                · simp
                · intro m ih
                  rw [show n + (m + 1) * 3 = (n + m * 3) + 3 by ring, ← hp3, ih]
                · intro m ih
                  have hh := hp3 (n + (-(m:ℤ) - 1) * 3)
                  rw [show (n + (-(m:ℤ) - 1) * 3) + 3 = n + (-(m:ℤ)) * 3 by ring] at hh
                  rw [hh, ih]
              funext n
              have hred3 : f n = f (n % 3) := by
                obtain ⟨qq, hqq⟩ : ∃ qq, n = 3 * qq + n % 3 := ⟨n / 3, (Int.ediv_add_emod n 3).symm⟩
                conv_lhs => rw [hqq]
                rw [show 3 * qq + n % 3 = (n % 3) + qq * 3 by ring, hpk3]
              have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
              rcases hr with hr | hr | hr
              · rw [hred3, hr, hf0]
                have : (3:ℤ) ∣ n := by omega
                simp [this]
              · rw [hred3, hr, hf1]
                have hd1 : ¬ (3:ℤ) ∣ n := by omega
                have hd2 : (3:ℤ) ∣ n - 1 := by omega
                simp [hd1, hd2]
              · rw [hred3, hr, h2]
                have hd1 : ¬ (3:ℤ) ∣ n := by omega
                have hd2 : ¬ (3:ℤ) ∣ n - 1 := by omega
                simp [hd1, hd2]

        · have hzero : ∀ x, f x = 0 := by
            intro x; have := hy0 x
            have h2 : f x * (f 1 - 1) = 0 := by ring_nf; linarith [this]
            rcases mul_eq_zero.mp h2 with h | h
            · exact h
            · exfalso; apply hf1; linarith
          left; funext z; exact hzero z
      · have hfconst : ∀ z, f z = f 0 := fun z => mul_left_cancel₀ hf0 (hconst0 z)
        have hcc : f 0 = f 0 * f 0 := by
          have := hf 0 0
          rw [hfconst (0 - f (0*0)), hfconst 0, hfconst (1 - 0)] at this
          exact this
        have hc1 : f 0 = 1 := by
          have : f 0 * (f 0 - 1) = 0 := by ring_nf; linarith [hcc]
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hf0
          · linarith
        right; left; funext z; rw [hfconst z, hc1]
    · rintro (rfl | rfl | rfl | rfl | rfl) x y
      · simp
      · simp
      · simp only [id_eq]; ring
      · show (x - (x*y) % 2) % 2 = (x % 2) * ((1 - y) % 2)
        have hxy : (x * y) % 2 = ((x % 2) * (y % 2)) % 2 := Int.mul_emod x y 2
        have hsub : (x - (x*y) % 2) % 2 = ((x % 2) - ((x*y) % 2)) % 2 := by
          rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl 2)]
        have h1y : (1 - y) % 2 = ((1 % 2) - (y % 2)) % 2 := Int.sub_emod 1 y 2
        rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
        rcases Int.emod_two_eq_zero_or_one y with hy | hy <;>
          simp only [hx, hy] at hxy hsub h1y ⊢ <;> omega
      · have hval : ∀ n : ℤ, (if 3 ∣ n then (0:ℤ) else if 3 ∣ n - 1 then 1 else -1)
                      = (if n % 3 = 0 then (0:ℤ) else if n % 3 = 1 then 1 else -1) := by
          intro n; split_ifs with h1 h2 h3 h4 <;> omega
        simp only [hval]
        have hmul : (x * y) % 3 = ((x % 3) * (y % 3)) % 3 := Int.mul_emod x y 3
        have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          (rw [hx, hy] at hmul
           rw [hmul]
           norm_num
           split_ifs <;> omega)
