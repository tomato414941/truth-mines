import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Discrete Cube Harmonic Analysis, Influences, and Row Certificates

Core definitions and foundational harmonic-analysis identities on the Boolean hypercube
`Cube n := Fin n → Bool` under the uniform measure:

* `expectation f` (`𝔼[f]`), `variance f` (`Var(f)`), `covariance f g` (`Cov(f, g)`);
* `inf2 f j` (`Inf_j(f) = 𝔼[((f(x) - f(x^j)) / 2)^2]`) and `inf1 f j` (`L_j(f) = 𝔼[|f(x) - f(x^j)| / 2]`);
* Walsh–Fourier characters `walsh S x`, Parseval's variance formula, and Poincaré's inequality
  `Var(f) ≤ ∑ j, Inf_j(f)`;
* Two-sided and one-sided fractional certificate (row) systems `IsRowCertificate` and
  `IsOneSidedCertificate` following Aaronson–Ambainis (2014), Turturean (2026),
  Huffstutler–Miloschewsky–Podder (2026), and Bansal–Lovett–Sinha (2026).
-/

set_option autoImplicit false

namespace TruthMines.AaronsonAmbainisInfluence

open scoped BigOperators

/-- The `n`-dimensional Boolean hypercube `{-1, 1}^n` represented as `Fin n → Bool`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Sign map `Bool → ℝ` sending `true ↦ 1` and `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem boolSign_true : boolSign true = 1 := rfl
@[simp] theorem boolSign_false : boolSign false = -1 := rfl

@[simp] theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

@[simp] theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

/-- Flip coordinate `j` of `x : Cube n`. -/
def bitFlip {n : ℕ} (x : Cube n) (j : Fin n) : Cube n :=
  fun i => if i = j then !x i else x i

@[simp] theorem bitFlip_same {n : ℕ} (x : Cube n) (j : Fin n) :
    bitFlip x j j = !x j := by simp [bitFlip]

@[simp] theorem bitFlip_other {n : ℕ} (x : Cube n) {i j : Fin n} (h : i ≠ j) :
    bitFlip x j i = x i := by simp [bitFlip, h]

@[simp] theorem bitFlip_bitFlip {n : ℕ} (x : Cube n) (j : Fin n) :
    bitFlip (bitFlip x j) j = x := by
  ext i
  by_cases h : i = j <;> simp [bitFlip, h]

theorem bitFlip_involutive {n : ℕ} (j : Fin n) : Function.Involutive (fun x : Cube n => bitFlip x j) :=
  fun x => bitFlip_bitFlip x j

theorem bitFlip_bijective {n : ℕ} (j : Fin n) : Function.Bijective (fun x : Cube n => bitFlip x j) :=
  (bitFlip_involutive j).bijective

/-- Uniform expectation over `Cube n`. -/
noncomputable def expectation {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x : Cube n, f x) / (2 ^ n : ℝ)

/-- Uniform variance `Var(f) = 𝔼[(f - 𝔼[f])^2]`. -/
noncomputable def variance {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  expectation (fun x => (f x - expectation f) ^ 2)

/-- Uniform covariance `Cov(f, g) = 𝔼[(f - 𝔼[f]) * g]`. -/
noncomputable def covariance {n : ℕ} (f g : Cube n → ℝ) : ℝ :=
  expectation (fun x => (f x - expectation f) * g x)

/-- `L_2` coordinate influence `Inf_j(f) = 𝔼[((f(x) - f(x^j)) / 2)^2]`. -/
noncomputable def inf2 {n : ℕ} (f : Cube n → ℝ) (j : Fin n) : ℝ :=
  expectation (fun x => ((f x - f (bitFlip x j)) / 2) ^ 2)

/-- `L_1` coordinate influence `L_j(f) = 𝔼[|f(x) - f(x^j)| / 2]`. -/
noncomputable def inf1 {n : ℕ} (f : Cube n → ℝ) (j : Fin n) : ℝ :=
  expectation (fun x => |f x - f (bitFlip x j)| / 2)

/-- Total `L_2` influence `I(f) = ∑ j, Inf_j(f)`. -/
noncomputable def totalInf2 {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ j : Fin n, inf2 f j

/-- Total `L_1` influence `L(f) = ∑ j, L_j(f)`. -/
noncomputable def totalInf1 {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ j : Fin n, inf1 f j

/-- Boolean coordinate influence `I_j(g) = Pr[g(X) ≠ g(X^j)]` for `g : Cube n → Bool`. -/
noncomputable def boolInf {n : ℕ} (g : Cube n → Bool) (j : Fin n) : ℝ :=
  ((Finset.univ.filter (fun x : Cube n => g x ≠ g (bitFlip x j))).card : ℝ) / (2 ^ n : ℝ)

/-- Maximum `L_2` coordinate influence `max_j Inf_j(f)` (0 when `n = 0`). -/
noncomputable def maxInf2 {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  if h : 0 < n then
    Finset.sup' Finset.univ ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j => inf2 f j)
  else 0

/-- Maximum Boolean coordinate influence `max_j I_j(g)` (0 when `n = 0`). -/
noncomputable def maxBoolInf {n : ℕ} (g : Cube n → Bool) : ℝ :=
  if h : 0 < n then
    Finset.sup' Finset.univ ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j => boolInf g j)
  else 0

/-- Two-sided fractional certificate (row) system of cost at most `K` at every point. -/
def IsRowCertificate {n : ℕ} (f : Cube n → ℝ) (K : ℝ) (lam : Cube n → Fin n → ℝ) : Prop :=
  (∀ x j, 0 ≤ lam x j) ∧
  (∀ x, ∑ j : Fin n, lam x j ≤ K) ∧
  (∀ x y, |f x - f y| ≤ ∑ j : Fin n, if x j ≠ y j then lam x j else 0)

/-- One-sided fractional certificate system of cost at most `K` at every point. -/
def IsOneSidedCertificate {n : ℕ} (f : Cube n → ℝ) (K : ℝ) (lam : Cube n → Fin n → ℝ) : Prop :=
  (∀ x j, 0 ≤ lam x j) ∧
  (∀ x, ∑ j : Fin n, lam x j ≤ K) ∧
  (∀ x y, f x - f y ≤ ∑ j : Fin n, if x j ≠ y j then lam x j else 0)

/-- Walsh–Fourier basis character `χ_S(x) = ∏ i ∈ S, boolSign (x i)`. -/
def walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, boolSign (x i)

/-- Multilinear polynomial of degree at most `d` over `Cube n`. -/
def HasDegreeAtMost {n : ℕ} (f : Cube n → ℝ) (d : ℕ) : Prop :=
  ∃ c : Finset (Fin n) → ℝ,
    (∀ S, d < S.card → c S = 0) ∧
    (∀ x, f x = ∑ S : Finset (Fin n), c S * walsh S x)

theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

theorem two_pow_pos (n : ℕ) : (0 : ℝ) < (2 ^ n : ℝ) := by positivity

theorem expectation_const {n : ℕ} (c : ℝ) :
    expectation (fun _ : Cube n => c) = c := by
  unfold expectation
  simp only [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

theorem expectation_add {n : ℕ} (f g : Cube n → ℝ) :
    expectation (fun x => f x + g x) = expectation f + expectation g := by
  simp only [expectation, Finset.sum_add_distrib, add_div]

theorem expectation_sub {n : ℕ} (f g : Cube n → ℝ) :
    expectation (fun x => f x - g x) = expectation f - expectation g := by
  simp only [expectation, Finset.sum_sub_distrib, sub_div]

theorem expectation_smul {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    expectation (fun x => c * f x) = c * expectation f := by
  unfold expectation
  rw [← Finset.mul_sum, mul_div_assoc]

theorem expectation_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Cube n → ℝ) :
    expectation (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, expectation (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectation_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [expectation_add, ih]

theorem expectation_nonneg {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expectation f := by
  unfold expectation
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (by positivity)

theorem expectation_le_expectation {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    expectation f ≤ expectation g := by
  unfold expectation
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem expectation_bitFlip {n : ℕ} (f : Cube n → ℝ) (j : Fin n) :
    expectation (fun x => f (bitFlip x j)) = expectation f := by
  unfold expectation
  congr 1
  exact Fintype.sum_bijective (fun x : Cube n => bitFlip x j) (bitFlip_bijective j)
    (fun x => f (bitFlip x j)) f (fun _ => rfl)

theorem variance_nonneg {n : ℕ} (f : Cube n → ℝ) : 0 ≤ variance f :=
  expectation_nonneg fun _ => sq_nonneg _

theorem inf2_nonneg {n : ℕ} (f : Cube n → ℝ) (j : Fin n) : 0 ≤ inf2 f j :=
  expectation_nonneg fun _ => sq_nonneg _

theorem inf1_nonneg {n : ℕ} (f : Cube n → ℝ) (j : Fin n) : 0 ≤ inf1 f j :=
  expectation_nonneg fun _ => by positivity

theorem inf2_le_maxInf2 {n : ℕ} (f : Cube n → ℝ) (j : Fin n) : inf2 f j ≤ maxInf2 f := by
  unfold maxInf2
  have hn : 0 < n := Fin.pos j
  simp only [hn, ↓reduceDIte]
  exact Finset.le_sup' (fun k => inf2 f k) (Finset.mem_univ j)

theorem boolInf_le_maxBoolInf {n : ℕ} (g : Cube n → Bool) (j : Fin n) :
    boolInf g j ≤ maxBoolInf g := by
  unfold maxBoolInf
  have hn : 0 < n := Fin.pos j
  simp only [hn, ↓reduceDIte]
  exact Finset.le_sup' (fun k => boolInf g k) (Finset.mem_univ j)

theorem expectation_sq_ge_sq_expectation {n : ℕ} (g : Cube n → ℝ) :
    expectation g ^ 2 ≤ expectation (fun x => g x ^ 2) := by
  have hnonneg : 0 ≤ expectation (fun x => (g x - expectation g) ^ 2) :=
    expectation_nonneg fun _ => sq_nonneg _
  have hexp : expectation (fun x => (g x - expectation g) ^ 2) =
      expectation (fun x => g x ^ 2) - expectation g ^ 2 := by
    have h1 : (fun x : Cube n => (g x - expectation g) ^ 2) =
        (fun x => g x ^ 2 + ((-2 * expectation g) * g x + expectation g ^ 2)) := by
      ext x; ring
    rw [h1, expectation_add, expectation_add, expectation_smul, expectation_const]
    ring
  linarith

theorem inf1_sq_le_inf2 {n : ℕ} (f : Cube n → ℝ) (j : Fin n) :
    inf1 f j ^ 2 ≤ inf2 f j := by
  let g : Cube n → ℝ := fun x => |f x - f (bitFlip x j)| / 2
  have hg_sq : (fun x => g x ^ 2) = (fun x => ((f x - f (bitFlip x j)) / 2) ^ 2) := by
    ext x
    simp [g, div_pow, sq_abs]
  change expectation g ^ 2 ≤ expectation (fun x => ((f x - f (bitFlip x j)) / 2) ^ 2)
  rw [← hg_sq]
  exact expectation_sq_ge_sq_expectation g

theorem variance_scale {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    variance (fun x => c * f x) = c ^ 2 * variance f := by
  unfold variance
  rw [expectation_smul]
  have h : (fun x : Cube n => (c * f x - c * expectation f) ^ 2) =
      (fun x => c ^ 2 * (f x - expectation f) ^ 2) := by
    ext x
    ring
  rw [h, expectation_smul]

theorem inf2_scale {n : ℕ} (c : ℝ) (f : Cube n → ℝ) (j : Fin n) :
    inf2 (fun x => c * f x) j = c ^ 2 * inf2 f j := by
  unfold inf2
  have h : (fun x : Cube n => ((c * f x - c * f (bitFlip x j)) / 2) ^ 2) =
      (fun x => c ^ 2 * ((f x - f (bitFlip x j)) / 2) ^ 2) := by
    ext x
    ring
  rw [h, expectation_smul]

theorem isRowCertificate_scale {n : ℕ} {f : Cube n → ℝ} {K : ℝ} {lam : Cube n → Fin n → ℝ}
    (h : IsRowCertificate f K lam) {c : ℝ} (hc : 0 ≤ c) :
    IsRowCertificate (fun x => c * f x) (c * K) (fun x j => c * lam x j) := by
  rcases h with ⟨hnn, hsum, hdiff⟩
  refine ⟨fun x j => mul_nonneg hc (hnn x j), ?_, ?_⟩
  · intro x
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum x) hc
  · intro x y
    have h1 : |c * f x - c * f y| = c * |f x - f y| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    rw [h1]
    have h2 : (∑ j : Fin n, if x j ≠ y j then c * lam x j else 0) =
        c * ∑ j : Fin n, if x j ≠ y j then lam x j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hdiff x y) hc

/-- Expectation of `walsh S` is `1` if `S = ∅` and `0` otherwise. -/
theorem expectation_walsh {n : ℕ} (S : Finset (Fin n)) :
    expectation (walsh S) = if S = ∅ then 1 else 0 := by
  split_ifs with hS
  · subst hS
    have h1 : walsh (∅ : Finset (Fin n)) = fun _ => 1 := by
      ext x; simp [walsh]
    rw [h1, expectation_const]
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hflip : ∀ x : Cube n, walsh S (bitFlip x j) = -walsh S x := by
      intro x
      unfold walsh
      rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj]
      have hrest : (∏ i ∈ S.erase j, boolSign (bitFlip x j i)) =
          ∏ i ∈ S.erase j, boolSign (x i) :=
        Finset.prod_congr rfl fun i hi => by rw [bitFlip_other x (Finset.ne_of_mem_erase hi)]
      rw [hrest, bitFlip_same, boolSign_not]
      ring
    have heq := expectation_bitFlip (walsh S) j
    have hneg : expectation (fun x => walsh S (bitFlip x j)) = -expectation (walsh S) := by
      simp only [hflip]
      have : (fun x : Cube n => -walsh S x) = (fun x => (-1 : ℝ) * walsh S x) := by ext; ring
      rw [this, expectation_smul]
      ring
    linarith

@[simp] theorem walsh_empty {n : ℕ} (x : Cube n) : walsh (∅ : Finset (Fin n)) x = 1 := by
  simp [walsh]

@[simp] theorem walsh_sq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walsh S x ^ 2 = 1 := by
  unfold walsh
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, mul_pow, boolSign_sq, one_mul, ih]

theorem walsh_eq_prod_ite {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walsh S x = ∏ i : Fin n, if i ∈ S then boolSign (x i) else 1 := by
  unfold walsh
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp

theorem walsh_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    walsh S x * walsh T x = walsh (symmDiff S T) x := by
  rw [walsh_eq_prod_ite, walsh_eq_prod_ite, walsh_eq_prod_ite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, Finset.mem_symmDiff]
  have := boolSign_sq (x i)
  linarith

theorem expectation_walsh_mul {n : ℕ} (S T : Finset (Fin n)) :
    expectation (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  rw [show (fun x => walsh S x * walsh T x) = walsh (symmDiff S T) from funext (walsh_mul S T)]
  rw [expectation_walsh]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    simp only [Finset.ext_iff, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_or, not_and]
    exact forall_congr' fun a => by tauto
  by_cases h : S = T
  · simp [h]
  · have hne : symmDiff S T ≠ ∅ := fun hs => h (hiff.mp hs)
    simp [h, hne]

/-- Walsh–Fourier coefficient `f̂(S) = 𝔼[f(X) χ_S(X)]`. -/
noncomputable def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  expectation (fun x => f x * walsh S x)

theorem fourierCoeff_empty {n : ℕ} (f : Cube n → ℝ) :
    fourierCoeff f ∅ = expectation f := by
  simp [fourierCoeff]

theorem fourier_expansion_coeff {n : ℕ} {f : Cube n → ℝ} {c : Finset (Fin n) → ℝ}
    (hf : ∀ x, f x = ∑ S : Finset (Fin n), c S * walsh S x) (T : Finset (Fin n)) :
    fourierCoeff f T = c T := by
  unfold fourierCoeff
  have h1 : (fun x => f x * walsh T x) =
      (fun x => ∑ S : Finset (Fin n), c S * (walsh S x * walsh T x)) := by
    ext x
    rw [hf x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [h1, expectation_sum]
  have h2 : ∀ S : Finset (Fin n),
      expectation (fun x => c S * (walsh S x * walsh T x)) =
        c S * expectation (fun x => walsh S x * walsh T x) :=
    fun S => expectation_smul (c S) _
  simp [h2, expectation_walsh_mul]

/-- Parseval's variance identity for any Walsh expansion `f(x) = ∑ S, c(S) χ_S(x)`. -/
theorem parseval_variance {n : ℕ} {f : Cube n → ℝ} {c : Finset (Fin n) → ℝ}
    (hf : ∀ x, f x = ∑ S : Finset (Fin n), c S * walsh S x) :
    variance f = ∑ S ∈ Finset.univ.erase ∅, c S ^ 2 := by
  have hexp : expectation f = c ∅ := by
    rw [← fourierCoeff_empty, fourier_expansion_coeff hf ∅]
  have hsub : ∀ x, f x - expectation f = ∑ S ∈ Finset.univ.erase ∅, c S * walsh S x := by
    intro x
    rw [hf x, hexp, ← Finset.add_sum_erase Finset.univ (fun S => c S * walsh S x) (Finset.mem_univ ∅)]
    simp
  unfold variance
  have hsq : (fun x => (f x - expectation f) ^ 2) =
      (fun x => ∑ S ∈ Finset.univ.erase ∅, ∑ T ∈ Finset.univ.erase ∅,
        (c S * c T) * (walsh S x * walsh T x)) := by
    ext x
    rw [hsub x, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hsq, expectation_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [expectation_sum]
  have hinner : ∀ T ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      expectation (fun x => c S * c T * (walsh S x * walsh T x)) =
        if S = T then c S * c T else 0 := by
    intro T _
    rw [expectation_smul, expectation_walsh_mul]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner]
  simp [hS, sq]

theorem walsh_bitFlip {n : ℕ} (S : Finset (Fin n)) (x : Cube n) (j : Fin n) :
    walsh S (bitFlip x j) = if j ∈ S then -walsh S x else walsh S x := by
  split_ifs with hj
  · unfold walsh
    rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj]
    have hrest : (∏ i ∈ S.erase j, boolSign (bitFlip x j i)) =
        ∏ i ∈ S.erase j, boolSign (x i) :=
      Finset.prod_congr rfl fun i hi => by rw [bitFlip_other x (Finset.ne_of_mem_erase hi)]
    rw [hrest, bitFlip_same, boolSign_not]
    ring
  · unfold walsh
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [bitFlip_other x hij]

/-- Fourier formula for `Inf_j(f)`: `Inf_j(f) = ∑_{S ∋ j} c(S)^2`. -/
theorem inf2_fourier {n : ℕ} {f : Cube n → ℝ} {c : Finset (Fin n) → ℝ}
    (hf : ∀ x, f x = ∑ S : Finset (Fin n), c S * walsh S x) (j : Fin n) :
    inf2 f j = ∑ S ∈ Finset.univ.filter (fun S => j ∈ S), c S ^ 2 := by
  have hdiff : ∀ x, (f x - f (bitFlip x j)) / 2 =
      ∑ S ∈ Finset.univ.filter (fun S => j ∈ S), c S * walsh S x := by
    intro x
    rw [hf x, hf (bitFlip x j), ← Finset.sum_sub_distrib]
    have hdiv : (∑ S : Finset (Fin n), (c S * walsh S x - c S * walsh S (bitFlip x j))) / 2 =
        ∑ S : Finset (Fin n), (c S * walsh S x - c S * walsh S (bitFlip x j)) / 2 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hdiv, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => j ∈ S)]
    have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬j ∈ S),
        (c S * walsh S x - c S * walsh S (bitFlip x j)) / 2 = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hj : j ∉ S := (Finset.mem_filter.mp hS).2
      simp [walsh_bitFlip S x j, hj]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hj : j ∈ S := (Finset.mem_filter.mp hS).2
    simp [walsh_bitFlip S x j, hj]
  unfold inf2
  have hsq : (fun x => ((f x - f (bitFlip x j)) / 2) ^ 2) =
      (fun x => ∑ S ∈ Finset.univ.filter (fun S => j ∈ S),
        ∑ T ∈ Finset.univ.filter (fun S => j ∈ S),
          (c S * c T) * (walsh S x * walsh T x)) := by
    ext x
    rw [hdiff x, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hsq, expectation_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [expectation_sum]
  have hinner : ∀ T ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S),
      expectation (fun x => c S * c T * (walsh S x * walsh T x)) =
        if S = T then c S * c T else 0 := by
    intro T _
    rw [expectation_smul, expectation_walsh_mul]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner]
  simp [hS, sq]

/-- Total `L_2` influence Fourier formula: `I(f) = ∑ S, |S| * c(S)^2`. -/
theorem totalInf2_fourier {n : ℕ} {f : Cube n → ℝ} {c : Finset (Fin n) → ℝ}
    (hf : ∀ x, f x = ∑ S : Finset (Fin n), c S * walsh S x) :
    totalInf2 f = ∑ S : Finset (Fin n), (S.card : ℝ) * c S ^ 2 := by
  unfold totalInf2
  simp only [inf2_fourier hf]
  have hrewrite : (∑ j : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), c S ^ 2) =
      ∑ j : Fin n, ∑ S : Finset (Fin n), if j ∈ S then c S ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcnt : (∑ j : Fin n, if j ∈ S then c S ^ 2 else 0) = (S.card : ℝ) * c S ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin n => j ∈ S)).card = S.card := by
      congr 1; ext j; simp
    rw [hcard]
  exact hcnt

/-- Poincaré inequality on the discrete cube: `Var(f) ≤ ∑ j, Inf_j(f)` for every `f : Cube n → ℝ`. -/
theorem poincare_inequality {n : ℕ} (f : Cube n → ℝ) :
    variance f ≤ totalInf2 f := by
  let c : Finset (Fin n) → ℝ := fourierCoeff f
  have hf : ∀ x, f x = ∑ S : Finset (Fin n), c S * walsh S x := by
    intro x
    have hsum : (∑ S : Finset (Fin n), c S * walsh S x) =
        expectation (fun y => f y * ∑ S : Finset (Fin n), walsh S y * walsh S x) := by
      unfold c fourierCoeff
      have h1 : ∀ S : Finset (Fin n),
          expectation (fun y => f y * walsh S y) * walsh S x =
            expectation (fun y => f y * (walsh S y * walsh S x)) := by
        intro S
        rw [mul_comm _ (walsh S x), ← expectation_smul (walsh S x) (fun y => f y * walsh S y)]
        congr 1
        ext y
        ring
      simp_rw [h1]
      rw [← expectation_sum]
      congr 1
      ext y
      rw [Finset.mul_sum]
    have hkernel : ∀ y : Cube n, (∑ S : Finset (Fin n), walsh S y * walsh S x) =
        if y = x then (2 ^ n : ℝ) else 0 := by
      intro y
      have hprod : (∑ S : Finset (Fin n), walsh S y * walsh S x) =
          ∑ S : Finset (Fin n), ∏ i ∈ S, (boolSign (y i) * boolSign (x i)) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        unfold walsh
        rw [Finset.prod_mul_distrib]
      rw [hprod]
      have hfactor : (∑ S : Finset (Fin n), ∏ i ∈ S, (boolSign (y i) * boolSign (x i))) =
          ∏ i : Fin n, (1 + boolSign (y i) * boolSign (x i)) := by
        rw [Finset.prod_one_add]
        simp
      rw [hfactor]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        have hterm : ∀ i : Fin n, 1 + boolSign (y i) * boolSign (y i) = (2 : ℝ) := by
          intro i
          have := boolSign_sq (y i)
          linarith
        simp [hterm]
      · simp only [hyx, ↓reduceIte]
        have hne : ∃ i : Fin n, y i ≠ x i := by
          by_contra h
          push Not at h
          exact hyx (funext h)
        obtain ⟨i0, hi0⟩ := hne
        refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        cases hy : y i0 <;> cases hx : x i0 <;> simp_all [boolSign]
    rw [hsum]
    simp only [hkernel, mul_ite, mul_zero]
    unfold expectation
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  rw [parseval_variance hf, totalInf2_fourier hf]
  rw [← Finset.add_sum_erase Finset.univ (fun S => (S.card : ℝ) * c S ^ 2) (Finset.mem_univ ∅)]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun S hS => ?_
  have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hpos
  nlinarith [sq_nonneg (c S)]

end TruthMines.AaronsonAmbainisInfluence
