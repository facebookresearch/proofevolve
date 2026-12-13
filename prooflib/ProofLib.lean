/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Mathlib

namespace ProofLib

namespace divis_mod


/-- Divisibility is transitive and respects multiplication: if a∣b and c∣d then a*c ∣ b*d. -/
theorem dvd_mul_dvd {a b c d : ℕ} (h1 : a ∣ b) (h2 : c ∣ d) : a * c ∣ b * d :=
  mul_dvd_mul h1 h2

/-- If d divides both a and b, then d divides any linear combination a*x + b*y. -/
theorem dvd_linear_comb {d a b : ℤ} (ha : d ∣ a) (hb : d ∣ b) (x y : ℤ) :
    d ∣ a * x + b * y :=
  dvd_add (Dvd.dvd.mul_right ha x) (Dvd.dvd.mul_right hb y)

/-- If d divides both a and b, then d divides their difference. -/
theorem dvd_sub_of_dvd {d a b : ℤ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a - b :=
  dvd_sub ha hb

/-- n divides (a - b) iff a ≡ b [ZMOD n]: the bridge between divisibility and congruence. -/
theorem dvd_sub_iff_modEq {n a b : ℤ} : n ∣ (a - b) ↔ a ≡ b [ZMOD n] := by
  rw [Int.modEq_iff_dvd, ← neg_sub b a, dvd_neg]

/-- Coprime divisors combine: if a∣n, b∣n and gcd(a,b)=1, then a*b ∣ n. -/
theorem coprime_mul_dvd {a b n : ℕ} (hab : Nat.Coprime a b) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ha hb

/-- Congruences add: if a≡b and c≡d mod n, then a+c ≡ b+d mod n. -/
theorem modEq_add {n a b c d : ℤ} (h1 : a ≡ b [ZMOD n]) (h2 : c ≡ d [ZMOD n]) :
    a + c ≡ b + d [ZMOD n] :=
  Int.ModEq.add h1 h2

/-- Congruences multiply: if a≡b and c≡d mod n, then a*c ≡ b*d mod n. -/
theorem modEq_mul {n a b c d : ℤ} (h1 : a ≡ b [ZMOD n]) (h2 : c ≡ d [ZMOD n]) :
    a * c ≡ b * d [ZMOD n] :=
  Int.ModEq.mul h1 h2

/-- Congruences raise to powers: if a≡b mod n, then a^k ≡ b^k mod n. -/
theorem modEq_pow {n a b : ℤ} (k : ℕ) (h : a ≡ b [ZMOD n]) : a ^ k ≡ b ^ k [ZMOD n] :=
  Int.ModEq.pow k h

/-- A natural number is divisible by 2 iff its remainder mod 2 is 0 (even characterization). -/
theorem two_dvd_iff_mod_eq_zero (n : ℕ) : 2 ∣ n ↔ n % 2 = 0 :=
  Nat.dvd_iff_mod_eq_zero

/-- Divisibility by a product implies divisibility by each factor. -/
theorem dvd_of_mul_dvd_left {a b n : ℕ} (h : a * b ∣ n) : a ∣ n :=
  dvd_trans (Dvd.intro b rfl) h

/-- Divisibility by a product implies divisibility by the right factor. -/
theorem dvd_of_mul_dvd_right {a b n : ℕ} (h : a * b ∣ n) : b ∣ n :=
  dvd_trans (Dvd.intro_left a rfl) h

/-- (a^k mod n) cycles: a^k ≡ (a mod n)^k mod n, useful for computing large powers mod n. -/
theorem pow_mod_eq {n a : ℤ} (k : ℕ) : a ^ k ≡ (a % n) ^ k [ZMOD n] :=
  Int.ModEq.pow k (Int.emod_emod_of_dvd a dvd_rfl).symm

/-- If d ∣ a then a % d = 0 over the integers. -/
theorem emod_eq_zero_of_dvd {d a : ℤ} (h : d ∣ a) : a % d = 0 :=
  Int.emod_eq_zero_of_dvd h

/-- Divisibility by 9 via digit sum idea: n ≡ (sum of base-10 representation) is captured by
    10 ≡ 1 mod 9, so 10^k ≡ 1 mod 9 for all k. -/
theorem ten_pow_modEq_one_mod_nine (k : ℕ) : (10 : ℤ) ^ k ≡ 1 [ZMOD 9] := by
  have : (10 : ℤ) ≡ 1 [ZMOD 9] := by decide
  simpa using Int.ModEq.pow k this

/-- 10^k ≡ 1 mod 3, the basis of the divisibility-by-3 digit rule. -/
theorem ten_pow_modEq_one_mod_three (k : ℕ) : (10 : ℤ) ^ k ≡ 1 [ZMOD 3] := by
  have : (10 : ℤ) ≡ 1 [ZMOD 3] := by decide
  simpa using Int.ModEq.pow k this

/-- Cancellation: if c is coprime to n and a*c ≡ b*c mod n, then a ≡ b mod n (over ℕ). -/
theorem modEq_cancel_right_of_coprime {n a b c : ℕ} (hc : Nat.gcd n c = 1)
    (h : a * c ≡ b * c [MOD n]) : a ≡ b [MOD n] :=
  Nat.ModEq.cancel_right_of_coprime hc h

end divis_mod

namespace gcd_primes


/-- If a coprime pair both divide n, their product divides n. -/
theorem coprime_mul_dvd_of_dvd_of_dvd {a b n : ℕ}
    (h : Nat.Coprime a b) (ha : a ∣ n) (hb : b ∣ n) : a * b ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd h ha hb

/-- Two coprime numbers each dividing n: the lcm equals the product and divides n. -/
theorem coprime_lcm_eq_mul {a b : ℕ} (h : Nat.Coprime a b) :
    Nat.lcm a b = a * b := by
  unfold Nat.Coprime at h
  rw [Nat.lcm, h, Nat.div_one]

/-- gcd times lcm equals the product of the two numbers. -/
theorem gcd_mul_lcm_eq (a b : ℕ) : Nat.gcd a b * Nat.lcm a b = a * b :=
  Nat.gcd_mul_lcm a b

/-- A prime dividing a product divides one of the factors. -/
theorem prime_dvd_mul_iff {p a b : ℕ} (hp : p.Prime) :
    p ∣ a * b ↔ p ∣ a ∨ p ∣ b :=
  hp.dvd_mul

/-- If a prime divides a^n then it divides a. -/
theorem prime_dvd_pow {p a n : ℕ} (hp : p.Prime) (h : p ∣ a ^ n) : p ∣ a :=
  hp.dvd_of_dvd_pow h

/-- If d divides both a and b, then d divides their gcd. -/
theorem dvd_gcd_of_dvd {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ Nat.gcd a b :=
  Nat.dvd_gcd ha hb

/-- gcd of two numbers divides their sum. -/
theorem gcd_dvd_add (a b : ℕ) : Nat.gcd a b ∣ a + b :=
  Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

/-- If a is coprime to b and a divides b*c, then a divides c (Euclid's lemma, coprime form). -/
theorem coprime_dvd_of_dvd_mul {a b c : ℕ} (h : Nat.Coprime a b) (hd : a ∣ b * c) :
    a ∣ c :=
  (Nat.Coprime.dvd_of_dvd_mul_left h hd)

/-- Coprimality is preserved by powers on both sides. -/
theorem coprime_pow_pow {a b : ℕ} (h : Nat.Coprime a b) (m n : ℕ) :
    Nat.Coprime (a ^ m) (b ^ n) :=
  Nat.Coprime.pow m n h

/-- Multiplying both arguments of gcd by k scales the gcd by k. -/
theorem gcd_mul_left_eq (k a b : ℕ) :
    Nat.gcd (k * a) (k * b) = k * Nat.gcd a b :=
  Nat.gcd_mul_left k a b

/-- There is no largest prime: for every n there is a prime greater than n. -/
theorem exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ p.Prime := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hp, hpp⟩

/-- If gcd a b = 1 and both divide n, then n is a multiple of a*b. -/
theorem coprime_dvd_mul_dvd {a b n : ℕ} (h : Nat.Coprime a b)
    (ha : a ∣ n) (hb : b ∣ n) : a * b ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd h ha hb

/-- A prime p is coprime to a iff p does not divide a. -/
theorem prime_coprime_iff_not_dvd {p a : ℕ} (hp : p.Prime) :
    Nat.Coprime p a ↔ ¬ p ∣ a :=
  hp.coprime_iff_not_dvd

/-- If k is coprime to a, the gcd of k with a*b equals its gcd with b. -/
theorem coprime_gcd_mul_right {k a b : ℕ} (h : Nat.Coprime k a) :
    Nat.gcd k (a * b) = Nat.gcd k b :=
  Nat.Coprime.gcd_mul_left_cancel_right b h.symm

/-- Any common divisor of a and b divides their difference. -/
theorem dvd_sub_of_dvd_dvd {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ (a - b) :=
  Nat.dvd_sub ha hb

/-- gcd is the greatest: any common divisor is ≤ gcd (when gcd ≠ 0). -/
theorem le_gcd_of_dvd {d a b : ℕ} (hg : Nat.gcd a b ≠ 0) (ha : d ∣ a) (hb : d ∣ b) :
    d ≤ Nat.gcd a b :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hg) (Nat.dvd_gcd ha hb)

end gcd_primes

namespace parity_int


/-- The product of two consecutive integers is even. -/
theorem even_mul_succ_self (n : ℤ) : Even (n * (n + 1)) := by
  exact Int.even_mul_succ_self n

/-- The product of two consecutive natural numbers is even. -/
theorem nat_even_mul_succ_self (n : ℕ) : Even (n * (n + 1)) := by
  exact Nat.even_mul_succ_self n

/-- Two consecutive integers always include an even one: n or n+1 is even. -/
theorem even_or_even_succ (n : ℤ) : Even n ∨ Even (n + 1) := by
  rcases Int.even_or_odd n with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using h.add_one)

/-- An integer is even iff it is not odd. -/
theorem even_iff_not_odd_int (n : ℤ) : Even n ↔ ¬ Odd n := by
  exact Int.not_odd_iff_even.symm

/-- The square of an integer has the same parity as the integer. -/
theorem even_sq_iff (n : ℤ) : Even (n ^ 2) ↔ Even n := by
  constructor
  · intro h
    rw [pow_two] at h
    exact (Int.even_mul.mp h).elim id id
  · intro h
    rw [pow_two]
    exact h.mul_right n

/-- Sum of an integer and its square is always even (n^2 + n = n(n+1)). -/
theorem even_sq_add_self (n : ℤ) : Even (n ^ 2 + n) := by
  have : n ^ 2 + n = n * (n + 1) := by ring
  rw [this]
  exact Int.even_mul_succ_self n

/-- Odd times odd is odd. -/
theorem odd_mul_odd (a b : ℤ) (ha : Odd a) (hb : Odd b) : Odd (a * b) := by
  exact ha.mul hb

/-- Even plus odd is odd. -/
theorem even_add_odd_int (a b : ℤ) (ha : Even a) (hb : Odd b) : Odd (a + b) := by
  exact ha.add_odd hb

/-- The product of any two consecutive integers, m*(m+1), is divisible by 2. -/
theorem two_dvd_mul_succ (n : ℤ) : (2 : ℤ) ∣ n * (n + 1) := by
  exact (Int.even_mul_succ_self n).two_dvd

/-- abs of a product equals product of abs values. -/
theorem abs_mul_int (a b : ℤ) : |a * b| = |a| * |b| := by
  exact abs_mul a b

/-- The absolute value of an integer is nonnegative. -/
theorem abs_nonneg_int (a : ℤ) : 0 ≤ |a| := by
  exact abs_nonneg a

/-- For positive divisor b, the floor-division/remainder identity: b * (a / b) + a % b = a. -/
theorem ediv_emod_identity (a b : ℤ) : b * (a / b) + a % b = a := by
  exact Int.ediv_add_emod a b

/-- The remainder a % b is bounded by |b| when b ≠ 0 (nonneg part). -/
theorem emod_nonneg_int (a b : ℤ) (hb : b ≠ 0) : 0 ≤ a % b := by
  exact Int.emod_nonneg a hb

/-- Parity is preserved under addition of an even number. -/
theorem odd_add_even_int (a b : ℤ) (ha : Odd a) (hb : Even b) : Odd (a + b) := by
  exact ha.add_even hb

/-- Natural floor/ceil: for naturals, n / d * d ≤ n (division underestimates). -/
theorem nat_div_mul_le (n d : ℕ) : n / d * d ≤ n := by
  exact Nat.div_mul_le_self n d

/-- An integer n is odd iff there exists k with n = 2k + 1. -/
theorem odd_iff_exists_int (n : ℤ) : Odd n ↔ ∃ k, n = 2 * k + 1 := by
  rfl

end parity_int

namespace inequalities


open Finset

/-- Two-variable AM-GM: for nonnegative reals, the geometric mean bound `2*a*b ≤ a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Two-variable AM-GM in product form: `a*b ≤ ((a+b)/2)^2` for reals. -/
theorem mul_le_sq_avg (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Two-variable AM-GM, root form: for nonnegative reals `√(a*b) ≤ (a+b)/2`. -/
theorem sqrt_mul_le_avg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [show (a + b) / 2 = (Real.sqrt a ^ 2 + Real.sqrt b ^ 2) / 2 by
        rw [Real.sq_sqrt ha, Real.sq_sqrt hb]]
  rw [show a * b = (Real.sqrt a * Real.sqrt b) ^ 2 by
        rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]]
  rw [Real.sqrt_sq (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

/-- The sum of a positive real and its reciprocal is at least 2. -/
theorem add_inv_ge_two {a : ℝ} (ha : 0 < a) : 2 ≤ a + a⁻¹ := by
  have h : a + a⁻¹ - 2 = (a - 1) ^ 2 / a := by
    field_simp; ring
  nlinarith [sq_nonneg (a - 1), div_nonneg (sq_nonneg (a - 1)) ha.le, h]

/-- Square of a sum bounded by twice the sum of squares (convexity / power-mean). -/
theorem sq_add_le_two_mul_add_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- Cauchy–Schwarz for two pairs of reals (Cauchy inequality, 2-dim). -/
theorem cauchy_two (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

/-- Triangle inequality for absolute value, additive chained form. -/
theorem abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  calc |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ |a| + |b| + |c| := by linarith [abs_add_le a b]

/-- Reverse triangle inequality: `| |a| - |b| | ≤ |a - b|`. -/
theorem abs_sub_abs_le (a b : ℝ) : |(|a| - |b|)| ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b

/-- A nonnegative quantity stays nonnegative under any even power-ish square bound:
`0 ≤ a^2 - 2*a*b + b^2`. A nlinarith-friendly auxiliary form of `(a-b)^2 ≥ 0`. -/
theorem sq_diff_expand_nonneg (a b : ℝ) : 0 ≤ a ^ 2 - 2 * a * b + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Three-variable AM-GM auxiliary: `a^2 + b^2 + c^2 ≥ a*b + b*c + c*a` for reals. -/
theorem sum_sq_ge_sum_mul (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Three-variable AM-GM (cube form) for nonnegative reals:
`3*a*b*c ≤ a^3 + b^3 + c^3`. -/
theorem three_mul_le_cube_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
    mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc,
    mul_nonneg (mul_nonneg ha hb) hc, add_nonneg (add_nonneg ha hb) hc]

/-- Young-type inequality (special case): `a*b ≤ (a^2 + b^2)/2`. -/
theorem mul_le_half_sum_sq (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Weighted/scaled AM-GM auxiliary: `2*x*y ≤ t*x^2 + y^2/t` for `t > 0`. Useful for
splitting a cross term with a tunable weight in nlinarith setups. -/
theorem weighted_amgm_split {x y t : ℝ} (ht : 0 < t) :
    2 * x * y ≤ t * x ^ 2 + y ^ 2 / t := by
  have h : t * x ^ 2 + y ^ 2 / t - 2 * x * y = (t * x - y) ^ 2 / t := by
    field_simp; ring
  nlinarith [sq_nonneg (t * x - y), div_nonneg (sq_nonneg (t * x - y)) ht.le]

/-- Sum of squares is nonnegative over a finset: `0 ≤ ∑ i, f i ^ 2`. -/
theorem sum_sq_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ ∑ i ∈ s, f i ^ 2 := by
  apply Finset.sum_nonneg
  intro i _
  exact sq_nonneg _

/-- QM-AM style bound for two reals: the average of squares dominates the square of the
average: `((a+b)/2)^2 ≤ (a^2+b^2)/2`. -/
theorem sq_avg_le_avg_sq (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Triangle inequality for a finite sum: `|∑ i, f i| ≤ ∑ i, |f i|`. -/
theorem abs_sum_le_sum_abs {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s

end inequalities

namespace induction_rec


/-- Sum of the first `n` natural numbers (Gauss): `2 * ∑ i≤n, i = n*(n+1)`. -/
theorem sum_range_id (n : ℕ) : 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- Sum of the first `n` odd numbers is `n^2`. -/
theorem sum_range_odd (n : ℕ) : (∑ i ∈ Finset.range n, (2 * i + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Sum of a constant over `range n` is `n * c`. -/
theorem sum_range_const (n c : ℕ) : (∑ _i ∈ Finset.range n, c) = n * c := by
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Geometric-series-style telescoping: `(x - 1) * ∑ i<n, x^i = x^n - 1` over a commutative ring. -/
theorem geom_telescope {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x - 1) * (∑ i ∈ Finset.range n, x ^ i) = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- General telescoping sum: `∑ i<n, (f (i+1) - f i) = f n - f 0` over an additive group. -/
theorem telescope_sum {G : Type*} [AddCommGroup G] (f : ℕ → G) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- Monotone-by-induction: if each step is nondecreasing then `f` is monotone on `≤`. -/
theorem mono_of_step_le {f : ℕ → ℕ} (h : ∀ n, f n ≤ f (n + 1)) :
    ∀ m n, m ≤ n → f m ≤ f n := by
  intro m n hmn
  induction n with
  | zero =>
    have : m = 0 := Nat.le_zero.mp hmn
    rw [this]
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (h k)
    · have : m = k + 1 := le_antisymm hmn hge
      rw [this]

/-- A sequence dominated step-by-step by addition of `d` grows at most linearly:
    if `f (n+1) ≤ f n + d` then `f n ≤ f 0 + n * d`. -/
theorem linear_bound_of_step {f : ℕ → ℕ} {d : ℕ} (h : ∀ n, f (n + 1) ≤ f n + d) (n : ℕ) :
    f n ≤ f 0 + n * d := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc f (k + 1) ≤ f k + d := h k
      _ ≤ (f 0 + k * d) + d := by omega
      _ = f 0 + (k + 1) * d := by ring

/-- Product of a constant `≥ 1` lower-bounds: `∏ i<n, c = c^n`. -/
theorem prod_range_const {M : Type*} [CommMonoid M] (n : ℕ) (c : M) :
    (∏ _i ∈ Finset.range n, c) = c ^ n := by
  rw [Finset.prod_const, Finset.card_range]

/-- Strong-induction packaging: to prove `P n` for all `n`, it suffices to prove `P n`
    assuming `P` holds for all smaller arguments. -/
theorem strong_induction {P : ℕ → Prop} (H : ∀ n, (∀ m, m < n → P m) → P n) :
    ∀ n, P n := fun n => Nat.strong_induction_on n H

/-- Bernoulli-style inequality: `1 + n * x ≤ (1 + x)^n` for `x ≥ -2` in `ℝ`. -/
theorem one_add_mul_le_pow_nat (x : ℝ) (hx : -2 ≤ x) (n : ℕ) :
    1 + n * x ≤ (1 + x) ^ n := by
  exact one_add_mul_le_pow hx n

/-- Sum of squares closed form: `6 * ∑ i≤n, i^2 = n*(n+1)*(2n+1)`. -/
theorem sum_range_sq (n : ℕ) :
    6 * (∑ i ∈ Finset.range (n + 1), i ^ 2) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- Telescoping product over a commutative group with zero is awkward; instead a
    multiplicative telescoping over a field-free monoid using ratios is omitted.
    Here: a nonneg sequence with `f (n+1) ≤ 2 * f n` is bounded by `2^n * f 0`. -/
theorem geom_bound_of_step {f : ℕ → ℕ} (h : ∀ n, f (n + 1) ≤ 2 * f n) (n : ℕ) :
    f n ≤ 2 ^ n * f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc f (k + 1) ≤ 2 * f k := h k
      _ ≤ 2 * (2 ^ k * f 0) := by omega
      _ = 2 ^ (k + 1) * f 0 := by ring

/-- Monotone partial sums of a nonnegative sequence (over `ℝ`). -/
theorem partial_sum_mono {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Monotone (fun n => ∑ i ∈ Finset.range n, f i) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Finset.sum_range_succ]
  linarith [hf n]

/-- Factorial is positive (handy base fact for recurrence arguments). -/
theorem factorial_pos (n : ℕ) : 0 < n.factorial := Nat.factorial_pos n

/-- `n < 2^n` for all `n` (classic induction bound). -/
theorem lt_two_pow_self (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self

end induction_rec

namespace finset_sum


open Finset BigOperators

/-- Gauss sum: the sum of the first `n` natural numbers (0,...,n-1) is `n*(n-1)/2`,
    stated multiplied-out to avoid division. -/
theorem sum_range_id_mul_two (n : ℕ) :
    (∑ i ∈ range n, i) * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    cases k with
    | zero => simp
    | succ m =>
      have h2 : m + 1 - 1 = m := by omega
      have h3 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [h2, h3]; ring

/-- Closed form for the sum of the first `n` positive integers `1+2+...+n`. -/
theorem sum_range_succ_id_mul_two (n : ℕ) :
    (∑ i ∈ range (n + 1), i) * 2 = n * (n + 1) := by
  rw [sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm]

/-- Sum of squares closed form (Faulhaber), over `range (n+1)`, multiplied by 6 to stay in ℕ. -/
theorem sum_range_succ_sq_mul_six (n : ℕ) :
    (∑ i ∈ range (n + 1), i ^ 2) * 6 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    ring

/-- Gauss sum over ℚ: `0+1+...+(n-1) = n*(n-1)/2`. -/
theorem sum_range_id_rat (n : ℕ) :
    (∑ i ∈ range n, (i : ℚ)) = (n : ℚ) * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ihm]; push_cast; ring

/-- Sum of cubes equals the square of the Gauss sum (Nicomachus), over ℚ. -/
theorem sum_range_cube_eq_sq_sum (n : ℕ) :
    (∑ i ∈ range n, (i : ℚ) ^ 3) = (∑ i ∈ range n, (i : ℚ)) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, sum_range_id_rat]
    push_cast; ring

/-- Telescoping sum: `∑_{i<n} (f(i+1) - f(i)) = f(n) - f(0)` over a commutative ring. -/
theorem sum_range_telescope {R : Type*} [AddCommGroup R] (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; abel

/-- Sum of a constant over `range n` is `n` times the constant. -/
theorem sum_range_const_eq {R : Type*} [AddCommMonoid R] (c : R) (n : ℕ) :
    (∑ _i ∈ range n, c) = n • c := by
  simp

/-- Reindexing a sum by shifting the index: `∑_{i<n} f(i+k) = ∑_{i ∈ [k, n+k)} f i`. -/
theorem sum_range_shift {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n k : ℕ) :
    (∑ i ∈ range n, f (i + k)) = ∑ i ∈ Finset.Ico k (n + k), f i := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- Splitting a sum over `range (m+n)` into the first `m` terms and the rest. -/
theorem sum_range_split_add {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m n : ℕ) :
    (∑ i ∈ range (m + n), f i) =
      (∑ i ∈ range m, f i) + ∑ i ∈ range n, f (m + i) := by
  rw [← Finset.sum_range_add]

/-- Reflecting the index of a sum over `range n`: `∑_{i<n} f(i) = ∑_{i<n} f(n-1-i)`. -/
theorem sum_range_reflect_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, f (n - 1 - i)) = ∑ i ∈ range n, f i := by
  exact Finset.sum_range_reflect f n

/-- Geometric sum identity: `(x - 1) * ∑_{i<n} x^i = x^n - 1` over a commutative ring. -/
theorem geom_sum_mul_pred {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x - 1) * (∑ i ∈ range n, x ^ i) = x ^ n - 1 := by
  rw [mul_comm]
  exact geom_sum_mul x n

/-- Sum of two functions distributes over a Finset sum. -/
theorem sum_add_distrib_finset {R : Type*} [AddCommMonoid R] {ι : Type*}
    (s : Finset ι) (f g : ι → R) :
    (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, f i) + ∑ i ∈ s, g i := by
  exact Finset.sum_add_distrib

/-- Pulling a scalar out of a Finset sum (left distributivity). -/
theorem mul_sum_finset {R : Type*} [NonUnitalNonAssocSemiring R] {ι : Type*}
    (s : Finset ι) (c : R) (f : ι → R) :
    c * (∑ i ∈ s, f i) = ∑ i ∈ s, c * f i := by
  exact Finset.mul_sum s f c

/-- Product over `range n` of a constant `c` is `c ^ n`. -/
theorem prod_range_const_eq {R : Type*} [CommMonoid R] (c : R) (n : ℕ) :
    (∏ _i ∈ range n, c) = c ^ n := by
  simp

/-- Telescoping product: `∏_{i<n} f(i+1)/f(i) = f(n)/f(0)` for nonzero terms in a field. -/
theorem prod_range_telescope_div {K : Type*} [Field K] (f : ℕ → K)
    (hf : ∀ i, f i ≠ 0) (n : ℕ) :
    (∏ i ∈ range n, f (i + 1) / f i) = f n / f 0 := by
  induction n with
  | zero => simp [div_self (hf 0)]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    rw [div_mul_div_comm, mul_comm (f k) (f (k+1)),
        mul_div_mul_right _ _ (hf k)]

/-- The product over `range n` of `(i+1)` equals `n!`. -/
theorem prod_range_succ_eq_factorial (n : ℕ) :
    (∏ i ∈ range n, (i + 1)) = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    ring

/-- Bounding a Finset sum of nonnegative reals below by a single term. -/
theorem single_le_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {j : ι} (hj : j ∈ s) :
    f j ≤ ∑ i ∈ s, f i := by
  exact Finset.single_le_sum hf hj

end finset_sum

namespace binom_comb


open Nat Finset

/-- Pascal's rule: the standard recurrence for binomial coefficients. -/
theorem choose_succ_succ' (n k : ℕ) :
    (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := by
  rw [Nat.choose_succ_succ]

/-- Symmetry of binomial coefficients: C(n,k) = C(n, n-k) for k ≤ n. -/
theorem choose_symm_eq (n k : ℕ) (h : k ≤ n) :
    n.choose k = n.choose (n - k) := by
  rw [Nat.choose_symm h]

/-- Sum of a full row of Pascal's triangle equals 2^n. -/
theorem sum_row_eq_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := by
  rw [Nat.sum_range_choose]

/-- Hockey-stick identity (column form):
    ∑_{i=0}^{n} C(i+k, k) = C(n+k+1, k+1). -/
theorem hockey_stick (n k : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i + k).choose k = (n + k + 1).choose (k + 1) :=
  Nat.sum_range_add_choose n k

/-- Vandermonde's identity over the antidiagonal:
    C(m+n, k) = ∑_{(i,j) : i+j=k} C(m,i)*C(n,j). -/
theorem vandermonde (m n k : ℕ) :
    (m + n).choose k =
      ∑ ij ∈ Finset.antidiagonal k, m.choose ij.1 * n.choose ij.2 :=
  Nat.add_choose_eq m n k

/-- A binomial coefficient is positive exactly when k ≤ n. -/
theorem choose_pos_iff (n k : ℕ) :
    0 < n.choose k ↔ k ≤ n := by
  constructor
  · intro h; by_contra hc
    push_neg at hc
    rw [Nat.choose_eq_zero_of_lt hc] at h
    exact lt_irrefl 0 h
  · intro h; exact Nat.choose_pos h

/-- The product k! * (n-k)! divides n! (factorial divisibility behind C(n,k)). -/
theorem factorial_mul_factorial_dvd (n k : ℕ) (h : k ≤ n) :
    k.factorial * (n - k).factorial ∣ n.factorial :=
  Nat.factorial_mul_factorial_dvd_factorial h

/-- C(n,k) * (k! * (n-k)!) = n! for k ≤ n. -/
theorem choose_mul_factorial_eq (n k : ℕ) (h : k ≤ n) :
    n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
  rw [← Nat.choose_mul_factorial_mul_factorial h]; ring

/-- C(n,1) = n. -/
theorem choose_one (n : ℕ) : n.choose 1 = n := Nat.choose_one_right n

/-- C(n,n) = 1 and C(n,0) = 1 simultaneously. -/
theorem choose_self_zero (n : ℕ) : n.choose n = 1 ∧ n.choose 0 = 1 :=
  ⟨Nat.choose_self n, Nat.choose_zero_right n⟩

/-- Each binomial coefficient is bounded by the central one in its row. -/
theorem choose_le_central (n k : ℕ) :
    (2 * n).choose k ≤ (2 * n).choose n := by
  have h := Nat.choose_le_centralBinom k n
  rwa [Nat.centralBinom_eq_two_mul_choose] at h

/-- Exponential lower bound on the central binomial coefficient: 2^n ≤ C(2n, n). -/
theorem central_binom_lower (n : ℕ) :
    2 ^ n ≤ (2 * n).choose n := by
  induction n with
  | zero => simp
  | succ m ih =>
      have key : (m + 1) * (2 * (m + 1)).choose (m + 1)
          = 2 * (2 * m + 1) * (2 * m).choose m := by
        have := Nat.succ_mul_centralBinom_succ m
        simpa [Nat.centralBinom_eq_two_mul_choose] using this
      -- 2*(m+1)*C(2m,m) ≤ 2*(2m+1)*C(2m,m) = (m+1)*C(2(m+1),m+1)
      have step : (m + 1) * (2 ^ (m + 1)) ≤ (m + 1) * (2 * (m + 1)).choose (m + 1) := by
        rw [key]
        calc (m + 1) * 2 ^ (m + 1)
            = 2 * (m + 1) * 2 ^ m := by ring
          _ ≤ 2 * (m + 1) * (2 * m).choose m := by
              exact Nat.mul_le_mul_left _ ih
          _ ≤ 2 * (2 * m + 1) * (2 * m).choose m := by
              apply Nat.mul_le_mul_right
              apply Nat.mul_le_mul_left
              omega
      exact Nat.le_of_mul_le_mul_left step (Nat.succ_pos m)

/-- Alternating row sum vanishes for n ≠ 0: ∑ (-1)^k C(n,k) = 0. -/
theorem alternating_row_sum (n : ℕ) (hn : n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1), ((-1) ^ k * n.choose k : ℤ)) = 0 :=
  Int.alternating_sum_range_choose_of_ne hn

/-- A prime p divides C(p, k) for 0 < k < p. -/
theorem prime_dvd_choose {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hkp : k < p) :
    p ∣ p.choose k :=
  Nat.Prime.dvd_choose_self hp hk hkp

/-- Explicit value of C(n,2) = n*(n-1)/2. -/
theorem choose_two (n : ℕ) : n.choose 2 = n * (n - 1) / 2 :=
  Nat.choose_two_right n

end binom_comb

namespace poly_roots


open Polynomial

variable {R : Type*}

/-- Factor theorem: `a` is a root of `p` iff `(X - C a)` divides `p`, over a commutative ring. -/
theorem root_iff_dvd [CommRing R] [IsDomain R] (p : R[X]) (a : R) :
    p.IsRoot a ↔ (X - C a) ∣ p := by
  rw [dvd_iff_isRoot]

/-- If `(X - C a)` divides `p` then `a` is a root of `p`. -/
theorem isRoot_of_dvd [CommRing R] (p : R[X]) (a : R) (h : (X - C a) ∣ p) :
    p.IsRoot a := by
  rcases h with ⟨q, rfl⟩
  simp [IsRoot.def]

/-- A nonzero polynomial of degree `n` over an integral domain has at most `n` roots. -/
theorem card_roots_le_degree [CommRing R] [IsDomain R] (p : R[X]) :
    Multiset.card p.roots ≤ p.natDegree :=
  Polynomial.card_roots' p

/-- Evaluation of a product is the product of evaluations. -/
theorem eval_mul_eq [CommSemiring R] (p q : R[X]) (x : R) :
    (p * q).eval x = p.eval x * q.eval x := by
  rw [eval_mul]

/-- A root of a product is a root of one of the factors (over an integral domain). -/
theorem isRoot_mul_iff [CommRing R] [IsDomain R] (p q : R[X]) (a : R) :
    (p * q).IsRoot a ↔ p.IsRoot a ∨ q.IsRoot a := by
  simp only [IsRoot.def, eval_mul, mul_eq_zero]

/-- Degree of a product equals the sum of degrees, for nonzero polynomials over a domain. -/
theorem natDegree_mul_eq [CommRing R] [IsDomain R] (p q : R[X])
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).natDegree = p.natDegree + q.natDegree :=
  Polynomial.natDegree_mul hp hq

/-- The degree of `X - C a` is `1`. -/
theorem natDegree_X_sub_C_eq [CommRing R] [Nontrivial R] (a : R) :
    (X - C a).natDegree = 1 :=
  Polynomial.natDegree_X_sub_C a

/-- A polynomial that vanishes at more points than its degree (when nonzero) is impossible:
contrapositive form — a polynomial with strictly more roots than its degree must be zero. -/
theorem eq_zero_of_natDegree_lt_card_roots [CommRing R] [IsDomain R] (p : R[X])
    (h : p.natDegree < Multiset.card p.roots) : p = 0 := by
  by_contra hp
  exact absurd (Polynomial.card_roots' p) (not_le.mpr h)

/-- Vieta-type: for a monic quadratic `X^2 - C s * X + C t` with roots `a, b`, the sum of roots
relation: if `a` and `b` are the two roots given by the factorization, then `a + b = s`. -/
theorem sum_roots_quadratic [CommRing R] (a b : R) :
    ((X - C a) * (X - C b)).coeff 1 = -(a + b) := by
  have h : (X - C a) * (X - C b) = X^2 - C (a + b) * X + C (a * b) := by
    rw [C_add, C_mul]; ring
  rw [h]
  simp [coeff_X_pow]

/-- Product of roots for a monic quadratic factorization: the constant coefficient is `a * b`. -/
theorem prod_roots_quadratic [CommRing R] (a b : R) :
    ((X - C a) * (X - C b)).coeff 0 = a * b := by
  have h : (X - C a) * (X - C b) = X^2 - C (a + b) * X + C (a * b) := by
    rw [C_add, C_mul]; ring
  rw [h]
  simp [coeff_X_pow]

/-- Evaluating `X - C a` at `x` gives `x - a`. -/
theorem eval_X_sub_C [CommRing R] (a x : R) :
    (X - C a).eval x = x - a := by
  simp

/-- If `p` divides `q` and `a` is a root of `p`, then `a` is a root of `q`. -/
theorem isRoot_of_dvd_of_isRoot [CommSemiring R] (p q : R[X]) (a : R)
    (hdvd : p ∣ q) (hroot : p.IsRoot a) : q.IsRoot a := by
  rcases hdvd with ⟨r, rfl⟩
  simp only [IsRoot.def, eval_mul] at *
  rw [hroot, zero_mul]

/-- Degree bound: if `p.natDegree < n` and `p` has `n` distinct roots (as a finset that all
evaluate to zero), with `p ≠ 0`, contradiction. Reusable form: a nonzero poly's root multiset
card is bounded by natDegree. -/
theorem roots_card_le [CommRing R] [IsDomain R] (p : R[X]) (hp : p ≠ 0) :
    Multiset.card p.roots ≤ p.natDegree :=
  Polynomial.card_roots' p

/-- The number of distinct roots (as a finset) is at most the degree, for nonzero polynomials. -/
theorem card_rootSet_le_natDegree [CommRing R] [IsDomain R] [DecidableEq R] (p : R[X]) :
    p.roots.toFinset.card ≤ p.natDegree :=
  le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)

/-- Monic `X - C a` is nonzero over a nontrivial ring. -/
theorem X_sub_C_ne_zero [CommRing R] [Nontrivial R] (a : R) :
    (X - C a) ≠ 0 :=
  Polynomial.X_sub_C_ne_zero a

/-- A degree-zero polynomial (a nonzero constant) has no roots. -/
theorem no_roots_of_natDegree_zero [CommRing R] [IsDomain R] (p : R[X])
    (hp : p ≠ 0) (hdeg : p.natDegree = 0) : p.roots = 0 := by
  have h := Polynomial.card_roots' p
  rw [hdeg] at h
  exact Multiset.card_eq_zero.mp (Nat.le_zero.mp h)

/-- The roots-finset cardinality bound, stated via `Polynomial.card_roots'`. -/
theorem card_roots_le_natDegree' [CommRing R] [IsDomain R] (p : R[X]) :
    Multiset.card p.roots ≤ p.natDegree :=
  Polynomial.card_roots' p

end poly_roots

namespace seq_series


open Finset BigOperators

/-- Closed form for the sum of the first `n` natural numbers: `2 * ∑ i in range n, i = n*(n-1)`. -/
theorem sum_range_id_closed (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) := by
  rw [Nat.mul_comm]; exact Finset.sum_range_id_mul_two n

/-- Sum of first `n` natural numbers (Gauss), as a real number. -/
theorem sum_range_id_real (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Geometric series closed form (for `x ≠ 1`): `(x - 1) * ∑ i<n, x^i = x^n - 1`. -/
theorem geom_sum_mul_closed {α : Type*} [CommRing α] (x : α) (n : ℕ) :
    (x - 1) * (∑ i ∈ Finset.range n, x ^ i) = x ^ n - 1 := by
  rw [mul_comm]; exact geom_sum_mul x n

/-- Geometric series: `∑ i<n, x^i = (x^n - 1)/(x - 1)` for `x ≠ 1` in a field. -/
theorem geom_sum_eq_div {α : Type*} [Field α] {x : α} (hx : x ≠ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ i) = (x ^ n - 1) / (x - 1) := by
  exact geom_sum_eq hx n

/-- Telescoping sum: `∑ i<n, (f (i+1) - f i) = f n - f 0` in an additive group. -/
theorem sum_range_telescope {α : Type*} [AddCommGroup α] (f : ℕ → α) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  exact Finset.sum_range_sub f n

/-- Telescoping product: `∏ i<n, f(i+1)/f i = f n / f 0` (nonzero terms in a field). -/
theorem prod_range_telescope {α : Type*} [Field α] (f : ℕ → α) (hf : ∀ i, f i ≠ 0) (n : ℕ) :
    (∏ i ∈ Finset.range n, f (i + 1) / f i) = f n / f 0 := by
  induction n with
  | zero => simp [div_self (hf 0)]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    rw [div_mul_div_comm]
    rw [mul_comm (f k) (f (k+1))]
    rw [mul_div_mul_right _ _ (hf k)]

/-- A monotone sequence bounded above converges (real). Existence of a limit. -/
theorem monotone_bdd_above_tendsto {f : ℕ → ℝ} (hmono : Monotone f)
    (hbdd : BddAbove (Set.range f)) :
    ∃ L, Filter.Tendsto f Filter.atTop (nhds L) :=
  ⟨_, tendsto_atTop_ciSup hmono hbdd⟩

/-- An antitone sequence bounded below converges (real). -/
theorem antitone_bdd_below_tendsto {f : ℕ → ℝ} (hanti : Antitone f)
    (hbdd : BddBelow (Set.range f)) :
    ∃ L, Filter.Tendsto f Filter.atTop (nhds L) :=
  ⟨_, tendsto_atTop_ciInf hanti hbdd⟩

/-- The sum of squares closed form: `6 * ∑ i<n, i^2 = (n-1)*n*(2n-1)` as reals via cast. -/
theorem sum_range_sq_real (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ) ^ 2) = (n - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Squeeze / sandwich theorem packaged: if `g ≤ f ≤ h` eventually and `g, h → L` then `f → L`. -/
theorem tendsto_of_squeeze {f g h : ℕ → ℝ} {L : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds L))
    (hh : Filter.Tendsto h Filter.atTop (nhds L))
    (hgf : ∀ n, g n ≤ f n) (hfh : ∀ n, f n ≤ h n) :
    Filter.Tendsto f Filter.atTop (nhds L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hg hh hgf hfh

/-- Geometric sequence tends to 0 when `|r| < 1`. -/
theorem geom_tendsto_zero {r : ℝ} (hr : |r| < 1) :
    Filter.Tendsto (fun n => r ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr

/-- `1/(n+1) → 0`: the basic harmonic-term limit. -/
theorem one_div_succ_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A convergent sequence is bounded: image of a tendsto sequence is bounded. -/
theorem tendsto_bddAbove {f : ℕ → ℝ} {L : ℝ}
    (h : Filter.Tendsto f Filter.atTop (nhds L)) :
    BddAbove (Set.range f) :=
  (h.bddAbove_range)

/-- Sum of a constant over a range: `∑ i<n, c = n*c`. -/
theorem sum_range_const {α : Type*} [AddCommMonoid α] (c : α) (n : ℕ) :
    (∑ _i ∈ Finset.range n, c) = n • c := by
  simp

/-- Arithmetic series closed form (reals): `∑ i<n, (a + i*d) = n*a + d*(n*(n-1)/2)`. -/
theorem arith_series_closed (a d : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (a + i * d)) = n * a + d * (n * (n - 1) / 2) := by
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_mul, sum_range_id_real]
  ring

end seq_series

namespace nt_advanced


open Nat

/-- Fermat's little theorem (ZMod form): for a prime `p`, `a^p = a` in `ZMod p`. -/
theorem flt_zmod_pow_p (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) : a ^ p = a := by
  exact ZMod.pow_card a

/-- Fermat's little theorem, exponent `p-1` form: for prime `p` and `a ≠ 0` in `ZMod p`,
    `a^(p-1) = 1`. -/
theorem flt_zmod_pow_card_sub_one (p : ℕ) [Fact (Nat.Prime p)]
    {a : ZMod p} (ha : a ≠ 0) : a ^ (p - 1) = 1 := by
  exact ZMod.pow_card_sub_one_eq_one ha

/-- Divisibility form of FLT: a prime `p` divides `n^p - n` for every integer `n`. -/
theorem prime_dvd_pow_sub_self (p : ℕ) [hp : Fact (Nat.Prime p)] (n : ℤ) :
    (p : ℤ) ∣ n ^ p - n := by
  have : ((n : ZMod p) ^ p - n) = 0 := by rw [ZMod.pow_card]; ring
  have h2 : ((n ^ p - n : ℤ) : ZMod p) = 0 := by push_cast; exact this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2

/-- Euler's theorem (ZMod form): for `a` coprime to `n` (a unit), `a^φ(n) = 1` in `ZMod n`. -/
theorem euler_zmod_pow_totient (n : ℕ) [NeZero n] (a : (ZMod n)ˣ) :
    a ^ Nat.totient n = 1 := by
  exact ZMod.pow_totient a

/-- Euler's theorem, integer congruence form: if `gcd(a, n) = 1` then
    `a^φ(n) ≡ 1 [MOD n]`. -/
theorem euler_modeq_pow_totient {a n : ℕ} (h : Nat.Coprime a n) :
    a ^ Nat.totient n ≡ 1 [MOD n] := by
  exact Nat.ModEq.pow_totient h

/-- `6 ∣ n^3 - n` for every integer `n`. -/
theorem six_dvd_pow_three_sub_self (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  have key : ∀ x : ZMod 6, x ^ 3 - x = 0 := by decide
  have h2 : ((n ^ 3 - n : ℤ) : ZMod 6) = 0 := by push_cast; exact key _
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2

/-- `30 ∣ n^5 - n` for every integer `n`. -/
theorem thirty_dvd_pow_five_sub_self (n : ℤ) : (30 : ℤ) ∣ n ^ 5 - n := by
  have key : ∀ x : ZMod 30, x ^ 5 - x = 0 := by decide
  have h2 : ((n ^ 5 - n : ℤ) : ZMod 30) = 0 := by push_cast; exact key _
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2

/-- `2 ∣ n^2 - n` (i.e. `n(n-1)` is even) for every integer `n`. -/
theorem two_dvd_pow_two_sub_self (n : ℤ) : (2 : ℤ) ∣ n ^ 2 - n := by
  have key : ∀ x : ZMod 2, x ^ 2 - x = 0 := by decide
  have h2 : ((n ^ 2 - n : ℤ) : ZMod 2) = 0 := by push_cast; exact key _
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2

/-- Order divides any exponent giving identity: if `a^k = 1` then `orderOf a ∣ k`. -/
theorem orderOf_dvd_of_pow_eq_one_general {G : Type*} [Monoid G] {a : G} {k : ℕ}
    (h : a ^ k = 1) : orderOf a ∣ k := by
  exact orderOf_dvd_of_pow_eq_one h

/-- `a^k = 1` iff the order of `a` divides `k`. -/
theorem pow_eq_one_iff_orderOf_dvd {G : Type*} [Monoid G] {a : G} {k : ℕ} :
    a ^ k = 1 ↔ orderOf a ∣ k := by
  exact (orderOf_dvd_iff_pow_eq_one).symm

/-- In `ZMod p` for prime `p`, the multiplicative order of any nonzero element divides `p-1`. -/
theorem orderOf_dvd_card_sub_one (p : ℕ) [Fact (Nat.Prime p)] {a : ZMod p}
    (ha : a ≠ 0) : orderOf a ∣ (p - 1) := by
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)

/-- Coprime-factor divisibility combiner: if `m` and `n` are coprime and each divides `a`,
    then `m * n` divides `a`. Useful for assembling divisibility from prime-power parts. -/
theorem coprime_mul_dvd {m n a : ℕ} (h : Nat.Coprime m n) (hm : m ∣ a) (hn : n ∣ a) :
    m * n ∣ a := by
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h hm hn

/-- Squares in `ZMod p` are the quadratic residues: `a` is a square iff its Legendre-style
    quadratic character is satisfied — here, basic existence form. For odd prime `p`,
    `a^((p-1)/2)` is `1` or `-1` when `a ≠ 0` (Euler's criterion skeleton). -/
theorem euler_criterion_pow_eq_one_or {p : ℕ} [Fact (Nat.Prime p)] {a : ZMod p}
    (ha : a ≠ 0) : (a ^ (p / 2)) ^ 2 = 1 ∨ p = 2 := by
  rcases eq_or_ne p 2 with hp2 | hp2
  · right; exact hp2
  · left
    have hodd : Odd p := (Nat.Prime.odd_of_ne_two (Fact.out) hp2)
    have hp1 : 2 * (p / 2) = p - 1 := by
      obtain ⟨k, hk⟩ := hodd; omega
    have : (a ^ (p / 2)) ^ 2 = a ^ (p - 1) := by
      rw [← pow_mul, mul_comm, hp1]
    rw [this]; exact ZMod.pow_card_sub_one_eq_one ha

/-- A square is always a quadratic residue: `b^2` is the square of `b` (trivial existence
    witness, handy as a building block). -/
theorem isSquare_sq {α : Type*} [Monoid α] (b : α) : IsSquare (b ^ 2) := by
  exact ⟨b, by rw [sq]⟩

/-- `n^p ≡ n [MOD p]` for prime `p` (Fermat's little theorem, natural-number congruence form). -/
theorem nat_pow_card_modEq (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) :
    n ^ p ≡ n [MOD p] := by
  have h : ((n : ZMod p) ^ p - n) = 0 := by rw [ZMod.pow_card]; ring
  have h2 : ((n ^ p : ℕ) : ZMod p) = ((n : ℕ) : ZMod p) := by
    push_cast; linear_combination h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h2

end nt_advanced

end ProofLib
