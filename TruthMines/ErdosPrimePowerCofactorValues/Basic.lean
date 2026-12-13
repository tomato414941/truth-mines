module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TruthMines.Core.NumberTheory.ExplicitPrimeBounds.ChebyshevEffective

/-!
# Erdős's Prime-Power Cofactor Sum $w_1(n)$: Algebraic Structure, Parity Rigidity, and Iterates

Following Erdős (*Congress. Numer.*, 1980), Guy (*Unsolved Problems in Number Theory*, Problem B41,
p. 64), OEIS `A028236` / `A066504`, and John M. Campbell (`arXiv:2611.07617v1`, Nov 5, 2026), we
define the prime-power cofactor sum
$$w_1(n) = \sum_{p^{\alpha_p} \parallel n} \frac{n}{p^{\alpha_p}} \quad (n \ge 1, \; w_1(1) = 0),$$
its $k$-fold iterates $w_k(n) = w_1^{[k]}(n)$, and the value-set counting functions
$$V(x) = \bigl|\{w_1(n) : 1 \le n \le x\}\bigr|, \qquad
  V_k(x) = \bigl|\{w_k(n) : 1 \le n \le x\}\bigr|.$$

## Main results in this module

* `coprime_self_primePowerCofactorSum`: $\gcd(n, w_1(n)) = 1$ for all $n \ge 1$.
* `primePowerCofactorSum_mul_of_coprime`: twisted-Leibniz identity
  $w_1(a b) = a \, w_1(b) + b \, w_1(a)$ for coprime $a, b \ge 1$.
* `odd_primePowerCofactorSum_of_even` & `exists_odd_mem_of_even_mem_valueSet`: **exact parity
  rigidity**—for every even integer $n \ge 2$, $w_1(n)$ is odd, so every even value in
  $\{w_1(n) : 1 \le n \le x\}$ arises from an odd input $n \le x$.
* `tendsto_iteratedValueCount_two_atTop`: **unconditional divergence of the second-iterate value
  count** $\lim_{x \to \infty} V_2(x) = \infty$, addressing Erdős's 1980 iterate problem via
  $2$-adic splitting of $w_2(3 p) = w_1(p + 3)$ and `prime_interval_chebyshev_bounds`.
-/

public noncomputable section

open Finset Filter
open TruthMines.Core.NumberTheory.ExplicitPrimeBounds

namespace TruthMines.ErdosPrimePowerCofactorValues

/-! ### 1. Definitions and foundational evaluations -/

/-- Erdős's prime-power cofactor sum $w_1(n) = \sum_{p \in \mathrm{primeFactors}(n)} n / p^{v_p(n)}$,
taking $w_1(0) = w_1(1) = 0$. -/
@[expose] def primePowerCofactorSum (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n / p ^ (n.factorization p)

/-- The finite set $\{w_1(n) : 1 \le n \le \lfloor x \rfloor_+\}$ of values attained up to $x$. -/
@[expose] def valueSet (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).image primePowerCofactorSum

/-- Erdős's value-counting function $V(x) = |\{w_1(n) : 1 \le n \le x\}|$. -/
@[expose] def valueCount (x : ℝ) : ℕ :=
  (valueSet x).card

/-- The $k$-th iterate $w_k(n) = w_1^{[k]}(n)$ of Erdős's prime-power cofactor sum. -/
@[expose] def iteratedCofactorSum (k n : ℕ) : ℕ :=
  primePowerCofactorSum^[k] n

/-- Value-counting function $V_k(x) = |\{w_k(n) : 1 \le n \le x\}|$ of the $k$-th iterate. -/
@[expose] def iteratedValueCount (k : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).image (iteratedCofactorSum k)).card

theorem primePowerCofactorSum_def (n : ℕ) :
    primePowerCofactorSum n = ∑ p ∈ n.primeFactors, n / p ^ (n.factorization p) := rfl

theorem valueSet_def (x : ℝ) :
    valueSet x = (Finset.Icc 1 ⌊x⌋₊).image primePowerCofactorSum := rfl

theorem valueCount_def (x : ℝ) :
    valueCount x = (valueSet x).card := rfl

theorem iteratedCofactorSum_def (k n : ℕ) :
    iteratedCofactorSum k n = primePowerCofactorSum^[k] n := rfl

theorem iteratedValueCount_def (k : ℕ) (x : ℝ) :
    iteratedValueCount k x = ((Finset.Icc 1 ⌊x⌋₊).image (iteratedCofactorSum k)).card := rfl

@[simp] theorem primePowerCofactorSum_zero : primePowerCofactorSum 0 = 0 := by
  simp [primePowerCofactorSum]

@[simp] theorem primePowerCofactorSum_one : primePowerCofactorSum 1 = 0 := by
  simp [primePowerCofactorSum]

/-- For every prime $p$ and exponent $k \ge 1$, $w_1(p^k) = 1$. -/
theorem primePowerCofactorSum_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    primePowerCofactorSum (p ^ k) = 1 := by
  have hpf : (p ^ k).primeFactors = {p} := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_singleton]
    refine ⟨fun ⟨hq, hqd, _⟩ ↦ (hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqd) |>.symm, ?_⟩
    rintro rfl
    exact ⟨hp, dvd_pow_self q (by omega), pow_ne_zero k hp.ne_zero⟩
  rw [primePowerCofactorSum, hpf, Finset.sum_singleton,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.div_self (pow_pos hp.pos k)]

@[simp] theorem primePowerCofactorSum_prime {p : ℕ} (hp : p.Prime) :
    primePowerCofactorSum p = 1 := by
  simpa using primePowerCofactorSum_prime_pow hp le_rfl

/-- For every integer $n > 1$, $w_1(n) \ge 1$. -/
theorem primePowerCofactorSum_pos {n : ℕ} (hn : 1 < n) : 0 < primePowerCofactorSum n := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  rw [primePowerCofactorSum]
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum (f := fun q ↦ n / q ^ (n.factorization q))
      (fun _ _ ↦ Nat.zero_le _) hmem)
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p))
    (pow_pos hp.pos (n.factorization p))

/-! ### 2. Coprimality, no fixed points, and twisted-Leibniz multiplicativity -/

/-- For every positive integer $n$, $\gcd(n, w_1(n)) = 1$. -/
theorem coprime_self_primePowerCofactorSum {n : ℕ} (hn : 1 ≤ n) :
    n.Coprime (primePowerCofactorSum n) := by
  refine Nat.coprime_of_dvd fun p hp hpn hpw ↦ ?_
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  rw [primePowerCofactorSum, ← Finset.add_sum_erase _ _ hmem] at hpw
  have hdvd_rest : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q ^ (n.factorization q) := by
    refine Finset.dvd_sum fun q hq ↦ ?_
    rcases Finset.mem_erase.mp hq with ⟨hqp, hqmem⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hqmem
    have hcop : p.Coprime (q ^ (n.factorization q)) :=
      ((Nat.coprime_primes hp hq_pr).mpr hqp.symm).pow_right _
    have hmul : n = (n / q ^ (n.factorization q)) * q ^ (n.factorization q) :=
      (Nat.div_mul_cancel (Nat.ordProj_dvd n q)).symm
    exact hcop.dvd_of_dvd_mul_right (hmul ▸ hpn)
  have hdvd_term : p ∣ n / p ^ (n.factorization p) := (Nat.dvd_add_iff_left hdvd_rest).mpr hpw
  exact Nat.not_dvd_ordCompl hp (by omega) hdvd_term

/-- Twisted-Leibniz identity: for coprime positive integers $a, b$,
$w_1(a b) = a \, w_1(b) + b \, w_1(a)$. -/
theorem primePowerCofactorSum_mul_of_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : a.Coprime b) :
    primePowerCofactorSum (a * b) =
      a * primePowerCofactorSum b + b * primePowerCofactorSum a := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  rw [primePowerCofactorSum, hcop.primeFactors_mul,
    Finset.sum_union hcop.disjoint_primeFactors, add_comm (a * _) (b * _)]
  congr 1
  · rw [primePowerCofactorSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpb : ¬ p ∣ b := fun hdiv ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdiv)
    rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
    rw [mul_comm a b, Nat.mul_div_assoc b (Nat.ordProj_dvd a p)]
  · rw [primePowerCofactorSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpa : ¬ p ∣ a := fun hdiv ↦
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdiv (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpa, zero_add,
      Nat.mul_div_assoc a (Nat.ordProj_dvd b p)]

/-- Prime-factor specialization: if $a \ge 1$ and $p$ is a prime with $p \nmid a$, then
$w_1(a p) = p \, w_1(a) + a$. -/
theorem primePowerCofactorSum_mul_prime {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hpa : ¬ p ∣ a) :
    primePowerCofactorSum (a * p) = p * primePowerCofactorSum a + a := by
  rw [primePowerCofactorSum_mul_of_coprime ha hp.one_le (hp.coprime_iff_not_dvd.mpr hpa).symm,
    primePowerCofactorSum_prime hp, mul_one, add_comm]

/-! ### 3. Growth bounds and exact parity rigidity -/

/-- Pointwise upper bound $w_1(n) \le n \, \omega(n)$ for all $n : ℕ$. -/
theorem primePowerCofactorSum_le_mul_card_primeFactors (n : ℕ) :
    primePowerCofactorSum n ≤ n * n.primeFactors.card := by
  rw [primePowerCofactorSum]
  calc ∑ p ∈ n.primeFactors, n / p ^ (n.factorization p)
      ≤ ∑ _p ∈ n.primeFactors, n := Finset.sum_le_sum fun _ _ ↦ Nat.div_le_self _ _
    _ = n * n.primeFactors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Logarithmic upper bound $w_1(n) \le n \frac{\log n}{\log 2}$ for all $n \ge 1$. -/
theorem primePowerCofactorSum_le_mul_log_div_log_two {n : ℕ} (hn : 1 ≤ n) :
    (primePowerCofactorSum n : ℝ) ≤ (n : ℝ) * (Real.log n / Real.log 2) := by
  have h2pow : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hl := Real.log_le_log (by positivity)
      (by exact_mod_cast h2pow : (2 : ℝ) ^ n.primeFactors.card ≤ n)
    rwa [Real.log_pow] at hl
  calc (primePowerCofactorSum n : ℝ)
      ≤ (n : ℝ) * (n.primeFactors.card : ℝ) := by
        exact_mod_cast primePowerCofactorSum_le_mul_card_primeFactors n
    _ ≤ (n : ℝ) * (Real.log n / Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg n)

/-- Lower bound $n / 2 \le w_1(n)$ whenever $2 \parallel n$ (i.e. $2 \mid n$ and $\neg 4 \mid n$). -/
theorem half_le_primePowerCofactorSum_of_two_exact {n : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) :
    n / 2 ≤ primePowerCofactorSum n := by
  have hn0 : n ≠ 0 := fun h0 ↦ h4 (h0 ▸ dvd_zero 4)
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hfac1 : n.factorization 2 = 1 := by
    have hge1 : 1 ≤ n.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2
    have hlt2 : ¬ 2 ≤ n.factorization 2 := fun hge2 ↦
      h4 (by simpa using (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mpr hge2)
    omega
  rw [primePowerCofactorSum]
  calc n / 2 = n / 2 ^ (n.factorization 2) := by rw [hfac1, pow_one]
    _ ≤ ∑ p ∈ n.primeFactors, n / p ^ (n.factorization p) :=
        Finset.single_le_sum (f := fun p ↦ n / p ^ (n.factorization p))
          (fun _ _ ↦ Nat.zero_le _) hmem

/-- **Exact Even-Input Parity Rigidity**: for every even positive integer $n \ge 2$,
$w_1(n)$ is strictly odd. -/
theorem odd_primePowerCofactorSum_of_even {n : ℕ} (hn : 1 ≤ n) (heven : 2 ∣ n) :
    Odd (primePowerCofactorSum n) := by
  have hn0 : n ≠ 0 := by omega
  let a := n.factorization 2
  have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 heven
  let m := n / 2 ^ a
  have hnm : 2 ^ a * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hnm; omega
  have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hcop : (2 ^ a).Coprime m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd).pow_left a
  rw [← hnm, primePowerCofactorSum_mul_of_coprime (Nat.one_le_pow a 2 zero_lt_two) hm_pos hcop,
    primePowerCofactorSum_prime_pow Nat.prime_two ha_pos, mul_one]
  have h2_even : Even (2 ^ a * primePowerCofactorSum m) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨k, hk⟩
    rw [hk, pow_succ', mul_assoc]
    exact even_two_mul _
  have hm_odd' : Odd m := Nat.not_even_iff_odd.mp (fun h ↦ hm_odd (even_iff_two_dvd.mp h))
  exact h2_even.add_odd hm_odd'

/-- Every even value $v \in \mathrm{valueSet}(x)$ (including $v = 0 = w_1(1)$) is attained at an
odd integer $n \in [1, \lfloor x \rfloor_+]$. -/
theorem exists_odd_mem_of_even_mem_valueSet {x : ℝ} {v : ℕ}
    (hv : v ∈ valueSet x) (heven : Even v) :
    ∃ n ∈ Finset.Icc 1 ⌊x⌋₊, ¬ 2 ∣ n ∧ primePowerCofactorSum n = v := by
  rcases Finset.mem_image.mp hv with ⟨n, hnI, rfl⟩
  by_cases h2 : 2 ∣ n
  · exfalso
    exact (Nat.not_even_iff_odd.mpr
      (odd_primePowerCofactorSum_of_even (Finset.mem_Icc.mp hnI).1 h2)) heven
  · exact ⟨n, hnI, h2, rfl⟩

/-! ### 4. Second-iterate divergence $\lim_{x \to \infty} V_2(x) = \infty$ -/

/-- For every odd prime $p > 3$ such that $p + 3$ is not a power of $2$,
$w_2(3 p) = w_1(p + 3)$ satisfies $(w_2(3 p))^2 \ge 4 (p + 3)$. -/
theorem four_mul_add_three_le_sq_iteratedCofactorSum_two {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hnotpow : ∀ k : ℕ, p + 3 ≠ 2 ^ k) :
    4 * (p + 3) ≤ (iteratedCofactorSum 2 (3 * p)) ^ 2 := by
  have hp_not3 : ¬ p ∣ 3 := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  have hw1 : primePowerCofactorSum (3 * p) = p + 3 := by
    rw [primePowerCofactorSum_mul_prime (by decide) hp hp_not3,
      primePowerCofactorSum_prime Nat.prime_three, mul_one]
  have heven : 2 ∣ p + 3 := by
    rcases hp.eq_two_or_odd with rfl | hmod <;> omega
  let a := (p + 3).factorization 2
  have ha1 : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) heven
  let u := (p + 3) / 2 ^ a
  have hfac : 2 ^ a * u = p + 3 := Nat.mul_div_cancel' (Nat.ordProj_dvd (p + 3) 2)
  have hu_odd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hu_gt1 : 1 < u := by
    have hu_ne0 : u ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hfac; omega
    have hu_ne1 : u ≠ 1 := fun h1 ↦ hnotpow a (by rw [← hfac, h1, mul_one])
    exact Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hu_ne0) hu_ne1.symm
  have hcop : (2 ^ a).Coprime u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hu_odd).pow_left a
  have hw2 : iteratedCofactorSum 2 (3 * p) = 2 ^ a * primePowerCofactorSum u + u := by
    change primePowerCofactorSum (primePowerCofactorSum (3 * p)) = _
    rw [hw1, ← hfac,
      primePowerCofactorSum_mul_of_coprime (Nat.one_le_pow a 2 zero_lt_two) hu_gt1.le hcop,
      primePowerCofactorSum_prime_pow Nat.prime_two ha1, mul_one, add_comm]
  have hwu_pos : 1 ≤ primePowerCofactorSum u := primePowerCofactorSum_pos hu_gt1
  have hge : 2 ^ a + u ≤ iteratedCofactorSum 2 (3 * p) := by
    rw [hw2]; nlinarith
  calc 4 * (p + 3) = 4 * (2 ^ a * u) := by rw [hfac]
    _ ≤ (2 ^ a + u) ^ 2 := by nlinarith [sq_nonneg ((2 ^ a : ℤ) - (u : ℤ))]
    _ ≤ (iteratedCofactorSum 2 (3 * p)) ^ 2 := Nat.pow_le_pow_left hge 2

/-- For every threshold $M : ℕ$, there exists $n \ge 1$ with $w_2(n) > M$. -/
theorem exists_gt_iteratedCofactorSum_two (M : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ M < iteratedCofactorSum 2 n := by
  let Q : ℝ := max 15500 (((M + 1 : ℕ) : ℝ) ^ 2 * 1000)
  have hQ : 15500 ≤ Q := le_max_left _ _
  rcases prime_interval_chebyshev_bounds hQ with ⟨_, hsum_log, _, _⟩
  let Pset := (Finset.Icc (1 : ℕ) ⌊Q⌋₊).filter
    (fun p : ℕ => p.Prime ∧ (7 / 8 : ℝ) ^ 36 * Q < (p : ℝ))
  have hexists_good : ∃ p ∈ Pset, ∀ k : ℕ, p + 3 ≠ 2 ^ k := by
    by_contra hno
    push Not at hno
    let k0 := Nat.log 2 ⌊(7 / 8 : ℝ) ^ 36 * Q⌋₊
    have hsub : Pset ⊆ (Finset.Icc k0 (k0 + 8)).image (fun k : ℕ ↦ 2 ^ k - 3) := fun p hp ↦ by
      obtain ⟨k, hk⟩ := hno p hp
      have hp_f := Finset.mem_filter.mp hp
      have hpQ : p ≤ ⌊Q⌋₊ := (Finset.mem_Icc.mp hp_f.1).2
      have hp_lo : (7 / 8 : ℝ) ^ 36 * Q < (p : ℝ) := hp_f.2.2
      have h2k_lo : ⌊(7 / 8 : ℝ) ^ 36 * Q⌋₊ < 2 ^ k := by
        have h1 : (⌊(7 / 8 : ℝ) ^ 36 * Q⌋₊ : ℝ) ≤ (7 / 8 : ℝ) ^ 36 * Q :=
          Nat.floor_le (by positivity)
        have h2 : (7 / 8 : ℝ) ^ 36 * Q < ((2 ^ k : ℕ) : ℝ) := by
          rw [← hk]; push_cast; linarith
        exact_mod_cast h1.trans_lt h2
      have hk_ge : k0 ≤ k := by
        by_contra hlt; push Not at hlt
        have hpow : 2 ^ k ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega)
        have hfl_pos : 0 < ⌊(7 / 8 : ℝ) ^ 36 * Q⌋₊ := Nat.floor_pos.mpr (by
          have : (1 : ℝ) ≤ (7 / 8 : ℝ) ^ 36 * 15500 := by norm_num
          nlinarith)
        have hle := hpow.trans (Nat.pow_log_le_self 2 hfl_pos.ne')
        omega
      have hk_le : k ≤ k0 + 8 := by
        by_contra hgt; push Not at hgt
        have hpow1 : 2 ^ (k0 + 1) * 2 ^ 8 ≤ 2 ^ k := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hgt_fl : ⌊(7 / 8 : ℝ) ^ 36 * Q⌋₊ < 2 ^ (k0 + 1) :=
          Nat.lt_pow_succ_log_self one_lt_two _
        have hreal1 : (7 / 8 : ℝ) ^ 36 * Q < ((2 ^ (k0 + 1) : ℕ) : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt_fl)
        have h256 : (256 : ℝ) * ((7 / 8 : ℝ) ^ 36 * Q) < ((2 ^ k : ℕ) : ℝ) := by
          have hcast : ((2 ^ (k0 + 1) : ℕ) : ℝ) * 256 ≤ ((2 ^ k : ℕ) : ℝ) := by
            exact_mod_cast hpow1
          linarith
        have hp_leQ : (p : ℝ) ≤ Q := (Nat.le_floor_iff (by positivity)).mp hpQ
        have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ Q + 3 := by
          rw [← hk]; push_cast; linarith
        have hnum : (256 : ℝ) * (7 / 8 : ℝ) ^ 36 ≥ 2 := by norm_num
        nlinarith
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, by omega⟩
    have hcard_le : Pset.card ≤ 9 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega))
    have hlogQ_lt : Real.log Q ≤ (1 / 100 : ℝ) * Q := by
      have h2 : Real.log (Q / 1000) ≤ Q / 1000 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h3 : Real.log (1000 : ℝ) ≤ 10 := by
        have hpow10 : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
        have hl := Real.log_le_log (by norm_num) hpow10
        rw [Real.log_pow] at hl; push_cast at hl
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      rw [Real.log_div (by positivity) (by norm_num)] at h2
      linarith
    have hsum_ub : ∑ p ∈ Pset, Real.log (p : ℝ) ≤ (9 : ℝ) * ((1 / 100 : ℝ) * Q) := by
      calc ∑ p ∈ Pset, Real.log (p : ℝ)
          ≤ ∑ _p ∈ Pset, ((1 / 100 : ℝ) * Q) := Finset.sum_le_sum fun p hp ↦ by
            have hp_f := Finset.mem_filter.mp hp
            have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_f.1).1
            have hpQ : p ≤ ⌊Q⌋₊ := (Finset.mem_Icc.mp hp_f.1).2
            exact (Real.log_le_log (by exact_mod_cast hp1)
              ((Nat.le_floor_iff (by positivity)).mp hpQ)).trans hlogQ_lt
        _ = (Pset.card : ℝ) * ((1 / 100 : ℝ) * Q) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 9 * ((1 / 100 : ℝ) * Q) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    change (88 / 100 : ℝ) * Q ≤ ∑ p ∈ Pset, Real.log (p : ℝ) at hsum_log
    linarith
  rcases hexists_good with ⟨p, hpP, hnotpow⟩
  have hp_f := Finset.mem_filter.mp hpP
  have hp_pr : p.Prime := hp_f.2.1
  have hp_lo : (7 / 8 : ℝ) ^ 36 * Q < (p : ℝ) := hp_f.2.2
  have hp_gt3 : 3 < p := by
    have : (30 : ℝ) < (7 / 8 : ℝ) ^ 36 * 15500 := by norm_num
    have hpR : (30 : ℝ) < (p : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (3 : ℝ) < (p : ℝ))
  have hsq := four_mul_add_three_le_sq_iteratedCofactorSum_two hp_pr hp_gt3 hnotpow
  have hQ_geM : ((M + 1 : ℕ) : ℝ) ^ 2 * 1000 ≤ Q := le_max_right _ _
  have hp_gt_Msq : (M + 1) ^ 2 < 4 * (p + 3) := by
    have h78 : (8 / 1000 : ℝ) ≤ (7 / 8 : ℝ) ^ 36 := by norm_num
    have hR : (((M + 1 : ℕ) : ℝ)) ^ 2 < 4 * ((p : ℝ) + 3) := by nlinarith
    exact_mod_cast hR
  have hlt_sq : (M + 1) ^ 2 < (iteratedCofactorSum 2 (3 * p)) ^ 2 := hp_gt_Msq.trans_le hsq
  refine ⟨3 * p, by omega, ?_⟩
  by_contra hle; push Not at hle
  have : (iteratedCofactorSum 2 (3 * p)) ^ 2 ≤ (M + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

/-- **Unconditional divergence of Erdős's second-iterate value count**:
$\lim_{x \to \infty} V_2(x) = \infty$. -/
theorem tendsto_iteratedValueCount_two_atTop :
    Tendsto (iteratedValueCount 2) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro K
  have hex : ∀ m : ℕ, ∃ N : ℕ, m ≤ iteratedValueCount 2 (N : ℝ) := by
    intro m
    induction m with
    | zero => exact ⟨1, Nat.zero_le _⟩
    | succ m ih =>
      rcases ih with ⟨N, hmN⟩
      let S := (Finset.Icc 1 N).image (iteratedCofactorSum 2)
      let M := S.sup id
      rcases exists_gt_iteratedCofactorSum_two M with ⟨n, hn1, hMn⟩
      let N' := max N n
      refine ⟨N', ?_⟩
      unfold iteratedValueCount
      rw [Nat.floor_natCast]
      let S' := (Finset.Icc 1 N').image (iteratedCofactorSum 2)
      have hsub : insert (iteratedCofactorSum 2 n) S ⊆ S' := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_max_right N n⟩, rfl⟩
        · rcases Finset.mem_image.mp hvS with ⟨k, hkI, rfl⟩
          exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hkI).1,
            (Finset.mem_Icc.mp hkI).2.trans (le_max_left N n)⟩, rfl⟩
      have hnotmem : iteratedCofactorSum 2 n ∉ S := fun hmem ↦
        (lt_self_iff_false _).mp (hMn.trans_le (Finset.le_sup (f := id) hmem))
      have hcardS : m ≤ S.card := by
        unfold iteratedValueCount at hmN; rwa [Nat.floor_natCast] at hmN
      have hcard_ins : (insert (iteratedCofactorSum 2 n) S).card = S.card + 1 :=
        Finset.card_insert_of_notMem hnotmem
      calc m + 1 ≤ S.card + 1 := Nat.add_le_add_right hcardS 1
        _ = (insert (iteratedCofactorSum 2 n) S).card := hcard_ins.symm
        _ ≤ S'.card := Finset.card_le_card hsub
  rcases hex K with ⟨N, hKN⟩
  refine ⟨(N : ℝ), fun x hx ↦ hKN.trans ?_⟩
  unfold iteratedValueCount
  rw [Nat.floor_natCast]
  refine Finset.card_le_card (Finset.image_subset_image (Finset.Icc_subset_Icc_right ?_))
  exact (Nat.le_floor_iff (le_trans (Nat.cast_nonneg N) hx)).mpr hx

end TruthMines.ErdosPrimePowerCofactorValues
