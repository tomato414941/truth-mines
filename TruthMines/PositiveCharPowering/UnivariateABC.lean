module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.PositiveCharPowering.Defs

/-!
# Sharp Positive-Characteristic Univariate Power-Sum Linear Independence

Establishes the sharp positive-characteristic univariate power-sum ABC / linear-independence
classification underlying our black-box high-power PIT lifting theorem:

1. `linearIndependent_univariate_powers`: for any field `F` of characteristic `p = ringChar F`
   and `d ≥ 1` with `p'`-part `d₀ = charFreeExp p d`, any `m ≤ r` nonzero pairwise non-associate
   polynomials `q_i ∈ F[X]` of degree `≤ Δ` have `F`-linearly independent `d`-th powers whenever
   `PowerSumAdmissible p r d Δ` holds (`r ≤ 2` unconditionally; `r = 3` and `3 ≤ d₀` in all
   characteristics `p ≥ 0` with no degree bound on `Δ`; general `r` under `(r - 1)^2 ≤ d₀ + 1`
   and `p = 0 ∨ d₀ * Δ < p`). This removes the `(r - 1)` and `p^{v_p(d)}` factors from
   Theorem 2.5 of Kaplan, Shpilka, and Tal (`arXiv:2611.07106`, requiring `p > (r - 1) d Δ`) and
   removes the `p^{v_p(d)}` factor and `r = 3` degree restriction from Corollary 1 of Gyarmati
   and Ruzsa (`arXiv:2612.12187`).
2. `r3_univariate_power_linearIndependent_iff`: exact `↔` equivalence for `r = 3` over every field
   `F` and every `d ≥ 1` (`3 ≤ charFreeExp (ringChar F) d` is both necessary and sufficient).
3. `not_linearIndependent_r4_frobenius_boundary`: matching Frobenius counterexamples at `r = 4`
   over every odd-characteristic field `F` whenever `d₀ = charFreeExp p d ≥ 2` divides `p + 1`
   and `Δ = (p + 1) / d₀` (`d₀ * Δ = p + 1`, i.e. `p = d₀ * Δ - 1`), proving that the threshold
   `d₀ * Δ < p` for `r ≥ 4` is tight to within `+1` even for arbitrarily large `d₀ ≥ 8`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PositiveCharPowering

open Polynomial Matrix

/-! ## Internal Algebraic-Closure, Frobenius, and PID Helpers -/

private theorem ringChar_eq_of_algebra (F K : Type*) [Field F] [Field K] [Algebra F K] :
    ringChar K = ringChar F := by
  apply Nat.dvd_antisymm
  · rw [← ringChar.spec, ← map_natCast (algebraMap F K), ringChar.Nat.cast_ringChar, map_zero]
  · rw [← ringChar.spec]
    have h : (algebraMap F K) (ringChar K : F) = 0 := by
      rw [map_natCast, ringChar.Nat.cast_ringChar]
    exact (RingHom.injective (algebraMap F K)) (h.trans (map_zero _).symm)

private theorem associated_poly_iff_scalar {L : Type*} [Field L] {f g : Polynomial L} :
    Associated f g ↔ ∃ c : L, c ≠ 0 ∧ C c * f = g := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : IsUnit (u : Polynomial L) := u.isUnit
    rw [Polynomial.isUnit_iff] at hu
    rcases hu with ⟨c, hc, hcu⟩
    refine ⟨c, hc.ne_zero, ?_⟩
    rw [hcu, mul_comm]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Units.map Polynomial.C.toMonoidHom (Units.mk0 c hc), ?_⟩
    simp [mul_comm]

private theorem not_associated_map_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K]
    {f g : Polynomial F} (hf : f ≠ 0) (hna : ¬ Associated f g) :
    ¬ Associated (f.map (algebraMap F K)) (g.map (algebraMap F K)) := by
  have hinj : Function.Injective (algebraMap F K) := RingHom.injective _
  rw [associated_poly_iff_scalar]
  rintro ⟨c, hc, hmul⟩
  apply hna
  rw [associated_poly_iff_scalar]
  let k := f.natDegree
  have hfk : f.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hcoeff_k := congr_arg (fun P => P.coeff k) hmul
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map] at hcoeff_k
  let b : F := g.coeff k / f.coeff k
  have hcb : c = algebraMap F K b := by
    have ha : algebraMap F K (f.coeff k) ≠ 0 := by
      intro h0
      exact hfk (hinj (h0.trans (map_zero _).symm))
    dsimp [b]
    rw [map_div₀, eq_div_iff ha, hcoeff_k]
  have hb : b ≠ 0 := by
    intro hb0
    apply hc
    rw [hcb, hb0, map_zero]
  refine ⟨b, hb, ?_⟩
  ext n
  have hn := congr_arg (fun P => P.coeff n) hmul
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, hcb, ← map_mul] at hn
  rw [Polynomial.coeff_C_mul]
  exact hinj hn

private theorem sum_pow_char_pow_ring {R ι : Type*} [CommRing R] (p e : ℕ)
    [Fact (Nat.Prime p)] [CharP R p] (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ e) = ∑ i ∈ s, (f i) ^ (p ^ e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hpos : 0 < p ^ e := pow_pos (Fact.out : Nat.Prime p).pos e
    simp [zero_pow hpos.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]

private theorem associated_of_pow_eq_pow {K : Type*} [Field K] {A B : Polynomial K} {d : ℕ}
    (hd : 0 < d) (hA : A ≠ 0) (hpow : A ^ d = B ^ d) :
    Associated A B := by
  classical
  have hB : B ≠ 0 := by
    intro hB0
    rw [hB0, zero_pow hd.ne'] at hpow
    exact hA (eq_zero_of_pow_eq_zero hpow)
  let g := EuclideanDomain.gcd A B
  have hgA : g ∣ A := EuclideanDomain.gcd_dvd_left A B
  have hgB : g ∣ B := EuclideanDomain.gcd_dvd_right A B
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0] at hgA
    exact hA (zero_dvd_iff.mp hgA)
  rcases hgA with ⟨A₁, hA₁⟩
  rcases hgB with ⟨B₁, hB₁⟩
  have hcop : IsCoprime A₁ B₁ := by
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    have hbez : g = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
      EuclideanDomain.gcd_eq_gcd_ab A B
    apply mul_left_cancel₀ hg_ne
    calc
      g * (EuclideanDomain.gcdA A B * A₁ + EuclideanDomain.gcdB A B * B₁)
          = (g * A₁) * EuclideanDomain.gcdA A B + (g * B₁) * EuclideanDomain.gcdB A B := by ring
      _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hA₁, ← hB₁]
      _ = g * 1 := by rw [← hbez, mul_one]
  have hpow₁ : A₁ ^ d = B₁ ^ d := by
    apply mul_left_cancel₀ (pow_ne_zero d hg_ne)
    calc
      g ^ d * A₁ ^ d = (g * A₁) ^ d := (mul_pow g A₁ d).symm
      _ = A ^ d := by rw [← hA₁]
      _ = B ^ d := hpow
      _ = (g * B₁) ^ d := by rw [hB₁]
      _ = g ^ d * B₁ ^ d := mul_pow g B₁ d
  have hcop_pow : IsCoprime (A₁ ^ d) (B₁ ^ d) := hcop.pow
  have hcopA : IsCoprime (A₁ ^ d) (A₁ ^ d) := by rwa [← hpow₁] at hcop_pow
  have huA : IsUnit (A₁ ^ d) := isCoprime_self.mp hcopA
  have huA₁ : IsUnit A₁ := by
    rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨k, rfl⟩
    exact (by simpa [pow_succ'] using huA : IsUnit A₁ ∧ IsUnit (A₁ ^ k)).1
  have hcopB : IsCoprime (B₁ ^ d) (B₁ ^ d) := by rwa [hpow₁] at hcop_pow
  have huB : IsUnit (B₁ ^ d) := isCoprime_self.mp hcopB
  have huB₁ : IsUnit B₁ := by
    rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨k, rfl⟩
    exact (by simpa [pow_succ'] using huB : IsUnit B₁ ∧ IsUnit (B₁ ^ k)).1
  rw [hA₁, hB₁]
  refine Associated.mul_left g ⟨huA₁.unit⁻¹ * huB₁.unit, ?_⟩
  simp only [Units.val_mul]
  rw [← mul_assoc, huA₁.mul_val_inv, one_mul, IsUnit.unit_spec]

private theorem exists_bezout_of_no_common_root {K : Type*} [Field K] [IsAlgClosed K]
    {s : ℕ} (hs : 0 < s) (g : Fin s → Polynomial K) (hg0 : g ⟨0, hs⟩ ≠ 0)
    (hnoroot : ∀ x : K, ∃ i : Fin s, (g i).eval x ≠ 0) :
    ∃ v : Fin s → Polynomial K, ∑ i : Fin s, v i * g i = 1 := by
  let I : Ideal (Polynomial K) := Ideal.span (Set.range g)
  rcases Submodule.IsPrincipal.principal I with ⟨d, hd_eq⟩
  have hg0_mem : g ⟨0, hs⟩ ∈ I := Ideal.subset_span ⟨⟨0, hs⟩, rfl⟩
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd_eq, hd0, Ideal.submodule_span_eq, Ideal.span_singleton_zero] at hg0_mem
    exact hg0 hg0_mem
  have hd_unit : IsUnit d := by
    by_contra hnu
    have hdeg_ne : d.degree ≠ 0 := by
      intro hdeg0
      exact hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg0)
    rcases IsAlgClosed.exists_root d hdeg_ne with ⟨x₀, hx₀⟩
    rcases hnoroot x₀ with ⟨i, hi_ne⟩
    have hgi_mem : g i ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rw [hd_eq, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hgi_mem
    rcases hgi_mem with ⟨q, hq⟩
    apply hi_ne
    rw [hq, Polynomial.eval_mul, hx₀.eq_zero, zero_mul]
  have h1_mem : (1 : Polynomial K) ∈ Submodule.span (Polynomial K) (Set.range g) := by
    change (1 : Polynomial K) ∈ I
    rw [hd_eq, Ideal.submodule_span_eq, Ideal.span_singleton_eq_top.mpr hd_unit]
    trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at h1_mem
  rcases h1_mem with ⟨v, hv⟩
  exact ⟨v, by simpa [smul_eq_mul] using hv⟩

/-! ## Degree-Free Three-Term Power-Sum Obstruction in Arbitrary Characteristic -/

private theorem exists_pth_root_of_derivative_eq_zero {K : Type*} [Field K] [IsAlgClosed K]
    (p : ℕ) [hp : Fact (Nat.Prime p)] [CharP K p] {f : Polynomial K}
    (hf : f.derivative = 0) :
    ∃ r : Polynomial K, r ^ p = f := by
  have hp_pos : 0 < p := hp.out.pos
  let b : ℕ → K := fun m =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq (f.coeff (p * m)) hp_pos)
  have hb : ∀ m, (b m) ^ p = f.coeff (p * m) := fun m =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (f.coeff (p * m)) hp_pos)
  let r : Polynomial K := ∑ m ∈ Finset.range (f.natDegree + 1), Polynomial.monomial m (b m)
  refine ⟨r, ?_⟩
  have hrp : r ^ p =
      ∑ m ∈ Finset.range (f.natDegree + 1), Polynomial.monomial (p * m) (f.coeff (p * m)) := by
    have h1 := sum_pow_char_pow_ring p 1 (Finset.range (f.natDegree + 1))
      (fun m => Polynomial.monomial m (b m))
    rw [pow_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.monomial_pow, hb m, mul_comm]
  rw [hrp]
  ext n
  rw [Polynomial.finsetSum_coeff]
  by_cases hdvd : p ∣ n
  · rcases hdvd with ⟨m, rfl⟩
    by_cases hm : m < f.natDegree + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm
        rw [Polynomial.coeff_monomial]
        split_ifs with heq
        · exact absurd (Nat.eq_of_mul_eq_mul_left hp_pos heq) hkm
        · rfl
      · intro hnot
        exact absurd (Finset.mem_range.mpr hm) hnot
    · have hgt : f.natDegree < p * m := by
        have hp2 : 2 ≤ p := hp.out.two_le
        nlinarith
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Finset.sum_eq_zero]
      intro k hk
      rw [Polynomial.coeff_monomial]
      split_ifs with heq
      · have hkm : k = m := Nat.eq_of_mul_eq_mul_left hp_pos heq
        exact absurd (hkm ▸ Finset.mem_range.mp hk) hm
      · rfl
  · have hn_ne : n ≠ 0 := by
      intro hn0
      exact hdvd (hn0 ▸ dvd_zero p)
    rcases Nat.exists_eq_succ_of_ne_zero hn_ne with ⟨k, rfl⟩
    have hfn : f.coeff (k + 1) = 0 := by
      have hder := congr_arg (fun P => P.coeff k) hf
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hder
      have hcast_ne : ((k + 1 : ℕ) : K) ≠ 0 := by
        intro hc0
        rw [CharP.cast_eq_zero_iff K p] at hc0
        exact hdvd hc0
      have hder' : f.coeff (k + 1) * ((k + 1 : ℕ) : K) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hder
      exact (mul_eq_zero.mp hder').resolve_right hcast_ne
    rw [hfn, Finset.sum_eq_zero]
    intro m _
    rw [Polynomial.coeff_monomial]
    split_ifs with heq
    · exact absurd ⟨m, heq.symm⟩ hdvd
    · rfl

private theorem isCoprime_of_no_common_root {K : Type*} [Field K] [IsAlgClosed K]
    {A B : Polynomial K} (hA : A ≠ 0)
    (hnoroot : ∀ x : K, ¬ (A.eval x = 0 ∧ B.eval x = 0)) :
    IsCoprime A B := by
  have h1 := exists_bezout_of_no_common_root (by decide : 0 < 2) ![A, B] (by simpa using hA) fun x => by
    by_cases hx : A.eval x = 0
    · refine ⟨1, ?_⟩
      intro hBx
      exact hnoroot x ⟨hx, hBx⟩
    · exact ⟨0, hx⟩
  rcases h1 with ⟨v, hv⟩
  refine ⟨v 0, v 1, ?_⟩
  simpa [Fin.sum_univ_two] using hv

private theorem associated_pow_of_associated {R : Type*} [CommMonoid R] {a b : R}
    (h : Associated a b) (n : ℕ) : Associated (a ^ n) (b ^ n) := by
  rcases h with ⟨u, rfl⟩
  refine ⟨u ^ n, ?_⟩
  rw [Units.val_pow_eq_pow_val, mul_pow]

private theorem r3_no_solution_algClosed {K : Type*} [Field K] [IsAlgClosed K]
    {d₀ : ℕ} (hd₀ : 3 ≤ d₀) (hchar : (d₀ : K) ≠ 0) :
    ∀ S : ℕ, ∀ (f₀ f₁ f₂ : Polynomial K),
      f₀ ≠ 0 → f₁ ≠ 0 → f₂ ≠ 0 →
      ¬ Associated f₀ f₁ → ¬ Associated f₀ f₂ → ¬ Associated f₁ f₂ →
      f₀.natDegree + f₁.natDegree + f₂.natDegree = S →
      f₀ ^ d₀ + f₁ ^ d₀ + f₂ ^ d₀ ≠ 0 := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro f₀ f₁ f₂ hf₀ hf₁ hf₂ h01 h02 h12 hS hsum
    have hd₀_pos : 0 < d₀ := by omega
    -- Step 1: S > 0 (not all three are constants)
    have hS_pos : 0 < S := by
      refine Nat.pos_of_ne_zero fun hS0 => ?_
      rw [hS0] at hS
      have hdeg0 : f₀.natDegree = 0 := by omega
      have hdeg1 : f₁.natDegree = 0 := by omega
      have hc0 : f₀.coeff 0 ≠ 0 := fun h0 => hf₀ (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero])
      have hc1 : f₁.coeff 0 ≠ 0 := fun h0 => hf₁ (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg1, h0, map_zero])
      apply h01
      rw [associated_poly_iff_scalar]
      refine ⟨f₁.coeff 0 / f₀.coeff 0, div_ne_zero hc1 hc0, ?_⟩
      have hf0_eq : f₀ = C (f₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hf1_eq : f₁ = C (f₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg1
      calc
        C (f₁.coeff 0 / f₀.coeff 0) * f₀
            = C (f₁.coeff 0 / f₀.coeff 0) * C (f₀.coeff 0) := by rw [← hf0_eq]
        _ = C (f₁.coeff 0) := by rw [← Polynomial.C_mul, div_mul_cancel₀ _ hc0]
        _ = f₁ := hf1_eq.symm
    -- Step 2: No two polynomials share a root in K
    have hno_shared : ∀ x : K, ¬ (f₀.eval x = 0 ∧ f₁.eval x = 0) := by
      rintro x ⟨hx0, hx1⟩
      have hx2 : f₂.eval x = 0 := by
        have hev := congr_arg (Polynomial.eval x) hsum
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_zero, hx0, hx1,
          zero_pow hd₀_pos.ne', add_zero, zero_add] at hev
        exact eq_zero_of_pow_eq_zero hev
      rcases Polynomial.dvd_iff_isRoot.mpr hx0 with ⟨g₀, hg₀⟩
      rcases Polynomial.dvd_iff_isRoot.mpr hx1 with ⟨g₁, hg₁⟩
      rcases Polynomial.dvd_iff_isRoot.mpr hx2 with ⟨g₂, hg₂⟩
      have hlin_ne : (X - C x : Polynomial K) ≠ 0 := Polynomial.X_sub_C_ne_zero x
      have hg₀_ne : g₀ ≠ 0 := fun h => hf₀ (by rw [hg₀, h, mul_zero])
      have hg₁_ne : g₁ ≠ 0 := fun h => hf₁ (by rw [hg₁, h, mul_zero])
      have hg₂_ne : g₂ ≠ 0 := fun h => hf₂ (by rw [hg₂, h, mul_zero])
      have hd0 : f₀.natDegree = g₀.natDegree + 1 := by
        rw [hg₀, Polynomial.natDegree_mul hlin_ne hg₀_ne, Polynomial.natDegree_X_sub_C]; omega
      have hd1 : f₁.natDegree = g₁.natDegree + 1 := by
        rw [hg₁, Polynomial.natDegree_mul hlin_ne hg₁_ne, Polynomial.natDegree_X_sub_C]; omega
      have hd2 : f₂.natDegree = g₂.natDegree + 1 := by
        rw [hg₂, Polynomial.natDegree_mul hlin_ne hg₂_ne, Polynomial.natDegree_X_sub_C]; omega
      have hg_sum : g₀ ^ d₀ + g₁ ^ d₀ + g₂ ^ d₀ = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero d₀ hlin_ne)
        calc
          (X - C x) ^ d₀ * (g₀ ^ d₀ + g₁ ^ d₀ + g₂ ^ d₀)
              = ((X - C x) * g₀) ^ d₀ + ((X - C x) * g₁) ^ d₀ + ((X - C x) * g₂) ^ d₀ := by
                  rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow]
          _ = f₀ ^ d₀ + f₁ ^ d₀ + f₂ ^ d₀ := by rw [← hg₀, ← hg₁, ← hg₂]
          _ = (X - C x) ^ d₀ * 0 := by rw [hsum, mul_zero]
      exact ih (g₀.natDegree + g₁.natDegree + g₂.natDegree) (by omega) g₀ g₁ g₂
        hg₀_ne hg₁_ne hg₂_ne
        (fun ha => h01 (hg₀ ▸ hg₁ ▸ Associated.mul_left _ ha))
        (fun ha => h02 (hg₀ ▸ hg₂ ▸ Associated.mul_left _ ha))
        (fun ha => h12 (hg₁ ▸ hg₂ ▸ Associated.mul_left _ ha))
        rfl hg_sum
    have hcop01 : IsCoprime f₀ f₁ := isCoprime_of_no_common_root hf₀ hno_shared
    have hcop02 : IsCoprime f₀ f₂ := isCoprime_of_no_common_root hf₀ fun x ⟨hx0, hx2⟩ => by
      have hx1 : f₁.eval x = 0 := by
        have hev := congr_arg (Polynomial.eval x) hsum
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_zero, hx0, hx2,
          zero_pow hd₀_pos.ne', add_zero, zero_add] at hev
        exact eq_zero_of_pow_eq_zero hev
      exact hno_shared x ⟨hx0, hx1⟩
    have hcop12 : IsCoprime f₁ f₂ := isCoprime_of_no_common_root hf₁ fun x ⟨hx1, hx2⟩ => by
      have hx0 : f₀.eval x = 0 := by
        have hev := congr_arg (Polynomial.eval x) hsum
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_zero, hx1, hx2,
          zero_pow hd₀_pos.ne', add_zero] at hev
        exact eq_zero_of_pow_eq_zero hev
      exact hno_shared x ⟨hx0, hx1⟩
    -- Step 3: Not all three derivatives vanish
    have hnot_all_der0 : ¬ (f₀.derivative = 0 ∧ f₁.derivative = 0 ∧ f₂.derivative = 0) := by
      rintro ⟨hd0', hd1', hd2'⟩
      let p := ringChar K
      have hcharP : CharP K p := ringChar.charP K
      rcases CharP.char_is_prime_or_zero K p with hp | hp0
      · have hfact : Fact p.Prime := ⟨hp⟩
        rcases exists_pth_root_of_derivative_eq_zero p hd0' with ⟨r₀, hr₀⟩
        rcases exists_pth_root_of_derivative_eq_zero p hd1' with ⟨r₁, hr₁⟩
        rcases exists_pth_root_of_derivative_eq_zero p hd2' with ⟨r₂, hr₂⟩
        have hr₀_ne : r₀ ≠ 0 := fun h => hf₀ (by rw [← hr₀, h, zero_pow hp.ne_zero])
        have hr₁_ne : r₁ ≠ 0 := fun h => hf₁ (by rw [← hr₁, h, zero_pow hp.ne_zero])
        have hr₂_ne : r₂ ≠ 0 := fun h => hf₂ (by rw [← hr₂, h, zero_pow hp.ne_zero])
        have hr_sum : r₀ ^ d₀ + r₁ ^ d₀ + r₂ ^ d₀ = 0 := by
          have hp_sum : (r₀ ^ d₀ + r₁ ^ d₀ + r₂ ^ d₀) ^ p = 0 := by
            have hA := add_pow_char_pow (r₀ ^ d₀ + r₁ ^ d₀) (r₂ ^ d₀) p 1
            have hB := add_pow_char_pow (r₀ ^ d₀) (r₁ ^ d₀) p 1
            rw [pow_one] at hA hB
            rw [hA, hB, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm d₀ p,
              pow_mul, pow_mul, pow_mul, hr₀, hr₁, hr₂, hsum]
          exact eq_zero_of_pow_eq_zero hp_sum
        have hdeg_mul : p * (r₀.natDegree + r₁.natDegree + r₂.natDegree) = S := by
          have hdeg0 : f₀.natDegree = p * r₀.natDegree := by
            rw [← hr₀, Polynomial.natDegree_pow]
          have hdeg1 : f₁.natDegree = p * r₁.natDegree := by
            rw [← hr₁, Polynomial.natDegree_pow]
          have hdeg2 : f₂.natDegree = p * r₂.natDegree := by
            rw [← hr₂, Polynomial.natDegree_pow]
          linarith
        have hp2 : 2 ≤ p := hp.two_le
        have hlt : r₀.natDegree + r₁.natDegree + r₂.natDegree < S := by nlinarith
        exact ih _ hlt r₀ r₁ r₂ hr₀_ne hr₁_ne hr₂_ne
          (fun ha => h01 (hr₀ ▸ hr₁ ▸ associated_pow_of_associated ha p))
          (fun ha => h02 (hr₀ ▸ hr₂ ▸ associated_pow_of_associated ha p))
          (fun ha => h12 (hr₁ ▸ hr₂ ▸ associated_pow_of_associated ha p))
          rfl hr_sum
      · have hzero_deg : ∀ g : Polynomial K, g.derivative = 0 → g.natDegree = 0 := by
          intro g hg
          by_contra hne
          rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨k, hk⟩
          have hcoeff : g.coeff (k + 1) ≠ 0 := by
            have hk' : k + 1 = g.natDegree := hk.symm
            rw [hk']
            exact Polynomial.leadingCoeff_ne_zero.mpr fun hg0 => hne (by simp [hg0])
          have hder := congr_arg (fun P => P.coeff k) hg
          rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hder
          have hcast_ne : ((k + 1 : ℕ) : K) ≠ 0 := by
            intro hc0
            rw [ringChar.spec, show ringChar K = 0 from hp0, zero_dvd_iff] at hc0
            omega
          have hder' : g.coeff (k + 1) * ((k + 1 : ℕ) : K) = 0 := by
            simpa [Nat.cast_add, Nat.cast_one] using hder
          exact hcoeff ((mul_eq_zero.mp hder').resolve_right hcast_ne)
        have hc0 := hzero_deg f₀ hd0'
        have hc1 := hzero_deg f₁ hd1'
        have hc2 := hzero_deg f₂ hd2'
        omega
    -- Step 4: Pairwise Wronskian bound for whichever polynomial has maximum natDegree
    have hwron_contradiction :
        ∀ (A B G : Polynomial K),
          A ≠ 0 → B ≠ 0 → G ≠ 0 →
          IsCoprime A B → IsCoprime A G → IsCoprime B G →
          ¬ (A.derivative = 0 ∧ B.derivative = 0 ∧ G.derivative = 0) →
          A.natDegree ≤ G.natDegree → B.natDegree ≤ G.natDegree →
          1 ≤ G.natDegree →
          A ^ d₀ + B ^ d₀ + G ^ d₀ = 0 → False := by
      intro A B G hA hB hG hAB hAG hBG hnder hAG_deg hBG_deg hG_pos hABG
      have hder_eq : A ^ (d₀ - 1) * A.derivative + B ^ (d₀ - 1) * B.derivative +
          G ^ (d₀ - 1) * G.derivative = 0 := by
        have hd1 := congr_arg Polynomial.derivative hABG
        rcases Nat.exists_eq_succ_of_ne_zero hd₀_pos.ne' with ⟨m, rfl⟩
        simp only [Polynomial.derivative_add, Polynomial.derivative_pow,
          Polynomial.derivative_zero] at hd1
        have hc_ne : (C ((m + 1 : ℕ) : K)) ≠ 0 := by
          intro hc0
          exact hchar (by simpa using congr_arg (fun P => P.coeff 0) hc0)
        apply mul_left_cancel₀ hc_ne
        rw [mul_zero, ← hd1]
        simp only [Polynomial.C_eq_natCast]
        ring
      have hw_id : B ^ (d₀ - 1) * (A * B.derivative - A.derivative * B) =
          G ^ (d₀ - 1) * (A.derivative * G - A * G.derivative) := by
        have h1 : A ^ d₀ = A * A ^ (d₀ - 1) := by
          rcases Nat.exists_eq_succ_of_ne_zero hd₀_pos.ne' with ⟨m, rfl⟩
          simp [pow_succ']
        have h2 : B ^ d₀ = B * B ^ (d₀ - 1) := by
          rcases Nat.exists_eq_succ_of_ne_zero hd₀_pos.ne' with ⟨m, rfl⟩
          simp [pow_succ']
        have h3 : G ^ d₀ = G * G ^ (d₀ - 1) := by
          rcases Nat.exists_eq_succ_of_ne_zero hd₀_pos.ne' with ⟨m, rfl⟩
          simp [pow_succ']
        have hcomb : A * (A ^ (d₀ - 1) * A.derivative + B ^ (d₀ - 1) * B.derivative +
            G ^ (d₀ - 1) * G.derivative) -
            A.derivative * (A ^ d₀ + B ^ d₀ + G ^ d₀) = 0 := by
          rw [hder_eq, hABG, mul_zero, mul_zero, sub_self]
        rw [h1, h2, h3] at hcomb
        linear_combination hcomb
      have hw_ne : A * B.derivative - A.derivative * B ≠ 0 := by
        intro hw0
        have heq : A * B.derivative = A.derivative * B := sub_eq_zero.mp hw0
        have hAdvd : A ∣ A.derivative * B := ⟨B.derivative, heq.symm⟩
        have hAdvd_der : A ∣ A.derivative := hAB.dvd_of_dvd_mul_right hAdvd
        have hAder0 : A.derivative = 0 := by
          by_contra hAne
          have hApos : A.natDegree ≠ 0 := fun h0 => hAne (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
          have hlt : A.derivative.natDegree < A.natDegree :=
            Polynomial.natDegree_derivative_lt hApos
          exact Nat.not_lt.mpr (Polynomial.natDegree_le_of_dvd hAdvd_der hAne) hlt
        rw [hAder0, zero_mul] at heq
        have hBder0 : B.derivative = 0 := (mul_eq_zero.mp heq).resolve_left hA
        rw [hAder0, hBder0, mul_zero, mul_zero, zero_add, zero_add] at hder_eq
        have hGder0 : G.derivative = 0 :=
          (mul_eq_zero.mp hder_eq).resolve_left (pow_ne_zero _ hG)
        exact hnder ⟨hAder0, hBder0, hGder0⟩
      have hGdvd : G ^ (d₀ - 1) ∣ A * B.derivative - A.derivative * B := by
        have hGdvd_mul : G ^ (d₀ - 1) ∣ B ^ (d₀ - 1) * (A * B.derivative - A.derivative * B) :=
          ⟨A.derivative * G - A * G.derivative, hw_id⟩
        exact (hBG.symm.pow).dvd_of_dvd_mul_left hGdvd_mul
      have hdeg_low : (d₀ - 1) * G.natDegree ≤ (A * B.derivative - A.derivative * B).natDegree := by
        have hle := Polynomial.natDegree_le_of_dvd hGdvd hw_ne
        rwa [Polynomial.natDegree_pow] at hle
      have hterm_le : ∀ (P Q : Polynomial K), P.natDegree ≤ G.natDegree → Q.natDegree ≤ G.natDegree →
          (P * Q.derivative).natDegree ≤ 2 * G.natDegree - 1 := by
        intro P Q hP hQ
        by_cases hQ0 : Q.derivative = 0
        · simp [hQ0]
        · have hQpos : Q.natDegree ≠ 0 := fun h0 => hQ0 (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])
          have hQd : Q.derivative.natDegree ≤ Q.natDegree - 1 := by
            have hlt := Polynomial.natDegree_derivative_lt hQpos
            omega
          calc
            (P * Q.derivative).natDegree ≤ P.natDegree + Q.derivative.natDegree :=
              Polynomial.natDegree_mul_le
            _ ≤ 2 * G.natDegree - 1 := by omega
      have hdeg_up : (A * B.derivative - A.derivative * B).natDegree ≤ 2 * G.natDegree - 1 := by
        calc
          (A * B.derivative - A.derivative * B).natDegree
              ≤ max (A * B.derivative).natDegree (A.derivative * B).natDegree :=
            Polynomial.natDegree_sub_le _ _
          _ ≤ 2 * G.natDegree - 1 := by
            rw [mul_comm A.derivative B]
            exact max_le (hterm_le A B hAG_deg hBG_deg) (hterm_le B A hBG_deg hAG_deg)
      have h2le : 2 * G.natDegree ≤ (d₀ - 1) * G.natDegree :=
        Nat.mul_le_mul_right G.natDegree (by omega)
      have hfinal : 2 * G.natDegree ≤ 2 * G.natDegree - 1 :=
        le_trans h2le (le_trans hdeg_low hdeg_up)
      omega
    -- Pick whichever of f₀, f₁, f₂ has maximum natDegree
    by_cases h2max : f₀.natDegree ≤ f₂.natDegree ∧ f₁.natDegree ≤ f₂.natDegree
    · exact hwron_contradiction f₀ f₁ f₂ hf₀ hf₁ hf₂ hcop01 hcop02 hcop12 hnot_all_der0
        h2max.1 h2max.2 (by omega) hsum
    · by_cases h1max : f₀.natDegree ≤ f₁.natDegree ∧ f₂.natDegree ≤ f₁.natDegree
      · exact hwron_contradiction f₀ f₂ f₁ hf₀ hf₂ hf₁ hcop02 hcop01 hcop12.symm
          (fun ⟨h0, h2, h1⟩ => hnot_all_der0 ⟨h0, h1, h2⟩)
          h1max.1 h1max.2 (by omega) (by linear_combination hsum)
      · exact hwron_contradiction f₁ f₂ f₀ hf₁ hf₂ hf₀ hcop12 hcop01.symm hcop02.symm
          (fun ⟨h1, h2, h0⟩ => hnot_all_der0 ⟨h0, h1, h2⟩)
          (by omega) (by omega) (by omega) (by linear_combination hsum)

/-! ## Falling-Factorial Vandermonde Wronskian Machinery -/

private noncomputable def wronskianMatrix {R : Type*} [CommSemiring R] {m : ℕ}
    (f : Fin m → Polynomial R) : Matrix (Fin m) (Fin m) (Polynomial R) :=
  Matrix.of fun i j => Polynomial.derivative^[(i : ℕ)] (f j)

private theorem coeff_iterate_derivative {R : Type*} [CommSemiring R]
    (i : ℕ) (g : Polynomial R) (k : ℕ) :
    (Polynomial.derivative^[i] g).coeff k = g.coeff (k + i) * ((k + i).descFactorial i : R) := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (k + 1)]
    have hidx : k + 1 + i = k + (i + 1) := by omega
    have hdesc : (k + 1 + i).descFactorial (i + 1) = (k + 1) * (k + 1 + i).descFactorial i := by
      rw [Nat.descFactorial_succ, Nat.add_sub_cancel]
    rw [← hidx]
    push_cast [hdesc]
    ring

private theorem iterate_derivative_eq_zero_of_lt {R : Type*} [CommSemiring R]
    {i : ℕ} {g : Polynomial R} (hlt : g.natDegree < i) :
    Polynomial.derivative^[i] g = 0 := by
  ext k
  rw [coeff_iterate_derivative, Polynomial.coeff_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private theorem coeff_prod_top_and_above {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (P : ι → Polynomial R) (e : ι → ℕ)
    (hzero : ∀ i ∈ s, ∀ k, e i < k → (P i).coeff k = 0) :
    (∀ k, (∑ i ∈ s, e i) < k → (∏ i ∈ s, P i).coeff k = 0) ∧
      (∏ i ∈ s, P i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (P i).coeff (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp⟩
    intro k hk
    simp only [Finset.sum_empty] at hk
    simp [Polynomial.coeff_one, hk.ne']
  | @insert a s ha ih =>
    rcases ih (fun i hi => hzero i (Finset.mem_insert_of_mem hi)) with ⟨ih_above, ih_top⟩
    have ha_above : ∀ k, e a < k → (P a).coeff k = 0 :=
      hzero a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [Finset.sum_insert ha] at hk
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : e a < u
      · rw [ha_above u hu, zero_mul]
      · have hv : (∑ i ∈ s, e i) < v := by omega
        rw [ih_above v hv, mul_zero]
    · rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
        Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (e a, ∑ i ∈ s, e i)]
      · rw [ih_top]
      · rintro ⟨u, v⟩ huv hne
        rw [Finset.mem_antidiagonal] at huv
        by_cases hu : e a < u
        · rw [ha_above u hu, zero_mul]
        · by_cases hv : (∑ i ∈ s, e i) < v
          · rw [ih_above v hv, mul_zero]
          · exfalso
            apply hne
            ext <;> omega
      · intro hnot
        exfalso
        exact hnot (Finset.mem_antidiagonal.mpr rfl)

private noncomputable def descPoly (K : Type*) [CommRing K] : ℕ → Polynomial K
  | 0 => 1
  | i + 1 => descPoly K i * (X - C (i : K))

private theorem descPoly_eval_natCast {K : Type*} [CommRing K] (i n : ℕ) :
    (descPoly K i).eval (n : K) = (n.descFactorial i : K) := by
  induction i with
  | zero => simp [descPoly]
  | succ i ih =>
    simp only [descPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih]
    by_cases hle : i ≤ n
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hle, mul_comm]
    · have hlt : n < i := Nat.lt_of_not_ge hle
      have h0 : n.descFactorial i = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      have h0' : n.descFactorial (i + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hlt)
      rw [h0, h0']
      simp

private theorem descPoly_coeff_diag_and_above {K : Type*} [CommRing K] (i : ℕ) :
    (descPoly K i).coeff i = 1 ∧ ∀ k, i < k → (descPoly K i).coeff k = 0 := by
  induction i with
  | zero =>
    refine ⟨by simp [descPoly], ?_⟩
    intro k hk
    simp [descPoly, Polynomial.coeff_one, hk.ne']
  | succ i ih =>
    rcases ih with ⟨hdiag, habove⟩
    have hexp : descPoly K (i + 1) = descPoly K i * X - descPoly K i * C (i : K) := by
      simp [descPoly, mul_sub]
    refine ⟨?_, ?_⟩
    · rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        hdiag, habove (i + 1) (Nat.lt_succ_self i), zero_mul, sub_zero]
    · intro k hk
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
      rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        habove k' (by omega), habove (k' + 1) (by omega), zero_mul, sub_self]

private theorem det_descFactorial_eq_vandermonde {K : Type*} [CommRing K] {m : ℕ}
    (d : Fin m → ℕ) :
    (Matrix.of fun i j : Fin m => ((d j).descFactorial (i : ℕ) : K)).det =
      ∏ i : Fin m, ∏ j > i, ((d j : K) - (d i : K)) := by
  let L : Matrix (Fin m) (Fin m) K := Matrix.of fun i k => (descPoly K (i : ℕ)).coeff (k : ℕ)
  let V : Matrix (Fin m) (Fin m) K := Matrix.vandermonde fun j => (d j : K)
  have hmat : (Matrix.of fun i j : Fin m => ((d j).descFactorial (i : ℕ) : K)) = L * V.transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, L, V,
      Matrix.vandermonde_apply]
    rw [← descPoly_eval_natCast (i : ℕ) (d j), Polynomial.eval_eq_sum_range]
    have hdeg : (descPoly K (i : ℕ)).natDegree ≤ (i : ℕ) :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (descPoly_coeff_diag_and_above (i : ℕ)).2
    have hsub : Finset.range ((descPoly K (i : ℕ)).natDegree + 1) ⊆ Finset.range m :=
      Finset.range_mono (by omega)
    rw [Finset.sum_subset hsub]
    · rw [← Fin.sum_univ_eq_sum_range]
    · intro k _ hk_not
      rw [Finset.mem_range] at hk_not
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hlow : L.IsLowerTriangular := by
    intro i k hik
    exact (descPoly_coeff_diag_and_above (i : ℕ)).2 (k : ℕ) hik
  have hdetL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hlow]
    refine Finset.prod_eq_one fun i _ => ?_
    exact (descPoly_coeff_diag_and_above (i : ℕ)).1
  rw [hmat, Matrix.det_mul, hdetL, one_mul, Matrix.det_transpose, Matrix.det_vandermonde]

private theorem sum_fin_le_of_injective {m : ℕ} (d : Fin m → ℕ) (hinj : Function.Injective d) :
    (∑ i : Fin m, (i : ℕ)) ≤ ∑ j : Fin m, d j := by
  have hcard : (Finset.univ.image d).card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsum_img : ∑ x ∈ Finset.univ.image d, x = ∑ j : Fin m, d j :=
    Finset.sum_image fun _ _ _ _ h => hinj h
  rw [← hsum_img, Fin.sum_univ_eq_sum_range (fun i => i)]
  have hgen : ∀ (k : ℕ) (T : Finset ℕ), T.card = k → ∑ i ∈ Finset.range k, i ≤ ∑ x ∈ T, x := by
    intro k
    induction k with
    | zero =>
      intro T _
      simp
    | succ k ih =>
      intro T hT
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let M := T.max' hne
      have hM_mem : M ∈ T := Finset.max'_mem T hne
      have hT'_card : (T.erase M).card = k := by
        rw [Finset.card_erase_of_mem hM_mem, hT]; omega
      have hk_le_M : k ≤ M := by
        by_contra hlt
        have hsub : T ⊆ Finset.range k := by
          intro x hx
          exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_max' T x hx) (by omega))
        have hle := Finset.card_le_card hsub
        rw [hT, Finset.card_range] at hle
        omega
      rw [Finset.sum_range_succ, ← Finset.add_sum_erase T (fun x => x) hM_mem]
      have hih := ih (T.erase M) hT'_card
      linarith
  exact hgen m (Finset.univ.image d) hcard

private theorem wronskian_ne_zero {K : Type*} [Field K] {m N : ℕ}
    (hchar : ∀ k : ℕ, 0 < k → k ≤ N → (k : K) ≠ 0) :
    ∀ S : ℕ, ∀ (f : Fin m → Polynomial K),
      (∀ j, (f j).natDegree ≤ N) →
      LinearIndependent K f →
      (∑ j : Fin m, (f j).natDegree) = S →
      (wronskianMatrix f).det ≠ 0 := by
  classical
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro f hdeg hlin hS
    have hf_ne : ∀ j, f j ≠ 0 := fun j => hlin.ne_zero j
    by_cases hinj : Function.Injective (fun j : Fin m => (f j).natDegree)
    · -- All column degrees are distinct: check top degree coefficient D_top
      let d : Fin m → ℕ := fun j => (f j).natDegree
      have hle_sum : (∑ i : Fin m, (i : ℕ)) ≤ ∑ j : Fin m, d j := sum_fin_le_of_injective d hinj
      let D_top : ℕ := (∑ j : Fin m, d j) - (∑ i : Fin m, (i : ℕ))
      suffices htop_ne : ((wronskianMatrix f).det).coeff D_top ≠ 0 by
        intro hdet0
        exact htop_ne (by simp [hdet0])
      have hperm_coeff : ∀ σ : Equiv.Perm (Fin m),
          (∏ i : Fin m, Polynomial.derivative^[(i : ℕ)] (f (σ i))).coeff D_top =
            ∏ i : Fin m, ((f (σ i)).leadingCoeff * ((d (σ i)).descFactorial (i : ℕ) : K)) := by
        intro σ
        by_cases hall : ∀ i : Fin m, (i : ℕ) ≤ d (σ i)
        · have hD_eq : D_top = ∑ i : Fin m, (d (σ i) - (i : ℕ)) := by
            have h1 : (∑ i : Fin m, (d (σ i) - (i : ℕ))) + ∑ i : Fin m, (i : ℕ) =
                ∑ i : Fin m, d (σ i) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hall i)
            have h2 : ∑ i : Fin m, d (σ i) = ∑ j : Fin m, d j :=
              Equiv.sum_comp σ d
            omega
          rw [hD_eq]
          have hprod := (coeff_prod_top_and_above Finset.univ
            (fun i : Fin m => Polynomial.derivative^[(i : ℕ)] (f (σ i)))
            (fun i : Fin m => d (σ i) - (i : ℕ)) ?_).2
          · rw [hprod]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [coeff_iterate_derivative, Nat.sub_add_cancel (hall i), Polynomial.coeff_natDegree]
          · intro i _ k hk
            rw [coeff_iterate_derivative,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hall i; dsimp [d] at *; omega),
              zero_mul]
        · push Not at hall
          rcases hall with ⟨i₀, hi₀⟩
          have hzero_fac : Polynomial.derivative^[(i₀ : ℕ)] (f (σ i₀)) = 0 :=
            iterate_derivative_eq_zero_of_lt hi₀
          have hprod0 : (∏ i : Fin m, Polynomial.derivative^[(i : ℕ)] (f (σ i))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_fac
          have hrhs0 : (∏ i : Fin m,
              ((f (σ i)).leadingCoeff * ((d (σ i)).descFactorial (i : ℕ) : K))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by
              rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi₀, Nat.cast_zero, mul_zero])
          rw [hprod0, Polynomial.coeff_zero, hrhs0]
      have hdet_coeff : ((wronskianMatrix f).det).coeff D_top =
          (∏ j : Fin m, (f j).leadingCoeff) *
            (∏ i : Fin m, ∏ j > i, ((d j : K) - (d i : K))) := by
        rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
        have hstep : (∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ • ∏ i : Fin m, (wronskianMatrix f) (σ i) i).coeff D_top) =
            (Matrix.of fun i j : Fin m =>
              (f j).leadingCoeff * ((d j).descFactorial (i : ℕ) : K)).det := by
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hsmul : ∀ (u : ℤˣ) (P : Polynomial K), (u • P).coeff D_top = u • (P.coeff D_top) := by
            intro u P
            rcases Int.units_eq_one_or u with rfl | rfl <;> simp
          rw [hsmul]
          congr 1
          simp only [wronskianMatrix, Matrix.of_apply]
          have hbij1 : (∏ i : Fin m, Polynomial.derivative^[(σ i : ℕ)] (f i)) =
              ∏ i : Fin m, Polynomial.derivative^[(i : ℕ)] (f (σ.symm i)) := by
            exact (Equiv.prod_comp σ.symm (fun i => Polynomial.derivative^[(σ i : ℕ)] (f i))).symm.trans
              (Finset.prod_congr rfl fun i _ => by simp)
          have hbij2 : (∏ i : Fin m, ((f i).leadingCoeff * ((d i).descFactorial (σ i : ℕ) : K))) =
              ∏ i : Fin m, ((f (σ.symm i)).leadingCoeff * ((d (σ.symm i)).descFactorial (i : ℕ) : K)) := by
            exact (Equiv.prod_comp σ.symm
              (fun i => (f i).leadingCoeff * ((d i).descFactorial (σ i : ℕ) : K))).symm.trans
              (Finset.prod_congr rfl fun i _ => by simp)
          rw [hbij1, hbij2, hperm_coeff σ.symm]
        rw [hstep, ← det_descFactorial_eq_vandermonde d, Matrix.det_apply, Matrix.det_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [Matrix.of_apply, Finset.prod_mul_distrib]
        rw [mul_smul_comm]
      rw [hdet_coeff]
      apply mul_ne_zero
      · exact Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.leadingCoeff_ne_zero.mpr (hf_ne j)
      · refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
        have hd_ne : d i ≠ d j := fun h => hij (hinj h)
        rcases lt_or_gt_of_ne hd_ne with hlt | hgt
        · have hk_pos : 0 < d j - d i := by omega
          have hk_le : d j - d i ≤ N := le_trans (Nat.sub_le _ _) (hdeg j)
          have hsub : ((d j : K) - (d i : K)) = ((d j - d i : ℕ) : K) :=
            (Nat.cast_sub (le_of_lt hlt)).symm
          rw [hsub]
          exact hchar _ hk_pos hk_le
        · have hk_pos : 0 < d i - d j := by omega
          have hk_le : d i - d j ≤ N := le_trans (Nat.sub_le _ _) (hdeg i)
          have hsub : ((d j : K) - (d i : K)) = - (((d i - d j : ℕ) : K)) := by
            rw [Nat.cast_sub (le_of_lt hgt)]; ring
          rw [hsub, neg_ne_zero]
          exact hchar _ hk_pos hk_le
    · -- Two columns share the same natDegree: cancel leading term via column operation
      unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨j₁, j₂, hdeg_eq, hj₁₂⟩
      let c : K := - ((f j₁).leadingCoeff / (f j₂).leadingCoeff)
      let f' : Fin m → Polynomial K := Function.update f j₁ (f j₁ + C c * f j₂)
      have hlin' : LinearIndependent K f' := by
        rw [Fintype.linearIndependent_iff] at hlin ⊢
        intro g hg
        have hsum_eq : ∑ j : Fin m, g j • f' j =
            ∑ j : Fin m, (if j = j₁ then g j₁ else if j = j₂ then g j₂ + g j₁ * c else g j) • f j := by
          have hsplit1 := (Finset.add_sum_erase Finset.univ (fun j => g j • f' j) (Finset.mem_univ j₁)).symm
          rw [hsplit1]
          have hsplit2 := (Finset.add_sum_erase (Finset.univ.erase j₁) (fun j => g j • f' j)
            (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩)).symm
          rw [hsplit2]
          have hr1 := (Finset.add_sum_erase Finset.univ
            (fun j => (if j = j₁ then g j₁ else if j = j₂ then g j₂ + g j₁ * c else g j) • f j)
            (Finset.mem_univ j₁)).symm
          rw [hr1]
          have hr2 := (Finset.add_sum_erase (Finset.univ.erase j₁)
            (fun j => (if j = j₁ then g j₁ else if j = j₂ then g j₂ + g j₁ * c else g j) • f j)
            (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩)).symm
          rw [hr2]
          have hrest : ∑ x ∈ (Finset.univ.erase j₁).erase j₂, g x • f' x =
              ∑ x ∈ (Finset.univ.erase j₁).erase j₂,
                (if x = j₁ then g j₁ else if x = j₂ then g j₂ + g j₁ * c else g x) • f x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx2 : x ≠ j₂ := (Finset.mem_erase.mp hx).1
            have hx1 : x ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [f', hx1, hx2]
          rw [hrest]
          simp only [f', Function.update_self, Function.update_of_ne hj₁₂.symm,
            ↓reduceIte, hj₁₂.symm]
          have hC : C c * f j₂ = c • f j₂ := Polynomial.C_mul' c (f j₂)
          rw [hC, smul_add, smul_smul, add_smul]
          abel
        rw [hsum_eq] at hg
        have hg1 : g j₁ = 0 := by simpa using hlin _ hg j₁
        intro j
        by_cases hj1 : j = j₁
        · exact hj1 ▸ hg1
        · by_cases hj2 : j = j₂
          · have h2 := hlin _ hg j₂
            simp only [hj₁₂.symm, ↓reduceIte, hg1, zero_mul, add_zero] at h2
            exact hj2 ▸ h2
          · have hx := hlin _ hg j
            simpa [hj1, hj2] using hx
      have hf'j₁_ne : f' j₁ ≠ 0 := hlin'.ne_zero j₁
      have hdeg_lt : (f' j₁).natDegree < (f j₁).natDegree := by
        have hle : (f' j₁).natDegree ≤ (f j₁).natDegree := by
          dsimp [f']
          rw [Function.update_self]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_refl _) ?_)
          refine le_trans (Polynomial.natDegree_C_mul_le c (f j₂)) ?_
          omega
        refine lt_of_le_of_ne hle fun heq => ?_
        have hlc_ne : (f' j₁).coeff (f j₁).natDegree ≠ 0 := by
          rw [← heq]
          exact Polynomial.leadingCoeff_ne_zero.mpr hf'j₁_ne
        apply hlc_ne
        dsimp [f', c]
        rw [Function.update_self, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        have hlc2 : (f j₂).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hf_ne j₂)
        have hc1 : (f j₁).coeff (f j₁).natDegree = (f j₁).leadingCoeff := rfl
        have hc2 : (f j₂).coeff (f j₁).natDegree = (f j₂).leadingCoeff := by
          rw [hdeg_eq]; rfl
        rw [hc1, hc2, neg_mul, div_mul_cancel₀ _ hlc2, add_neg_cancel]
      have hdeg' : ∀ j, (f' j).natDegree ≤ N := by
        intro j
        by_cases hj : j = j₁
        · rw [hj]; exact le_of_lt (lt_of_lt_of_le hdeg_lt (hdeg j₁))
        · dsimp [f']; rw [Function.update_of_ne hj]; exact hdeg j
      have hsum_lt : (∑ j : Fin m, (f' j).natDegree) < S := by
        rw [← hS]
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₁, Finset.mem_univ j₁, hdeg_lt⟩
        by_cases hj : j = j₁
        · rw [hj]; exact le_of_lt hdeg_lt
        · dsimp [f']; rw [Function.update_of_ne hj]
      have hdet_eq : (wronskianMatrix f').det = (wronskianMatrix f).det := by
        have hcol_eq : wronskianMatrix f' =
            (wronskianMatrix f).updateCol j₁
              (fun i => (wronskianMatrix f) i j₁ + (C c) • (wronskianMatrix f) i j₂) := by
          refine Matrix.ext fun i j => ?_
          by_cases hj : j = j₁
          · subst hj
            simp only [wronskianMatrix, Matrix.of_apply, Matrix.updateCol_self, f',
              Function.update_self, smul_eq_mul]
            have hlin_iter : ∀ n (P Q : Polynomial K),
                Polynomial.derivative^[n] (P + C c * Q) =
                  Polynomial.derivative^[n] P + C c * Polynomial.derivative^[n] Q := by
              intro n P Q
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  Function.iterate_succ_apply', ihn, Polynomial.derivative_add,
                  Polynomial.derivative_C_mul]
            exact hlin_iter (i : ℕ) (f j) (f j₂)
          · simp [wronskianMatrix, Matrix.updateCol_ne hj, f', Function.update_of_ne hj]
        rw [hcol_eq, Matrix.det_updateCol_add_smul_self _ hj₁₂ (C c)]
      rw [← hdet_eq]
      exact ih _ hsum_lt f' hdeg' hlin' rfl

private theorem wronskian_natDegree_le {K : Type*} [Field K] {m : ℕ}
    (f : Fin m → Polynomial K) (hne : (wronskianMatrix f).det ≠ 0) :
    ((wronskianMatrix f).det).natDegree + (∑ i : Fin m, (i : ℕ)) ≤
      ∑ j : Fin m, (f j).natDegree := by
  classical
  have hex_perm : ∃ σ : Equiv.Perm (Fin m),
      (∏ i : Fin m, (wronskianMatrix f) (σ i) i) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    apply hne
    rw [Matrix.det_apply]
    exact Finset.sum_eq_zero fun σ _ => by rw [hall0 σ, smul_zero]
  have hle_sum : (∑ i : Fin m, (i : ℕ)) ≤ ∑ j : Fin m, (f j).natDegree := by
    rcases hex_perm with ⟨σ, hσ⟩
    have hi_le : ∀ i : Fin m, (σ i : ℕ) ≤ (f i).natDegree := by
      intro i
      by_contra hlt
      have h0 : (wronskianMatrix f) (σ i) i = 0 :=
        iterate_derivative_eq_zero_of_lt (by omega)
      exact hσ (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    calc
      (∑ i : Fin m, (i : ℕ)) = ∑ i : Fin m, (σ i : ℕ) :=
        (Equiv.sum_comp σ (fun i : Fin m => (i : ℕ))).symm
      _ ≤ ∑ i : Fin m, (f i).natDegree := Finset.sum_le_sum fun i _ => hi_le i
  let D_top : ℕ := (∑ j : Fin m, (f j).natDegree) - (∑ i : Fin m, (i : ℕ))
  have hdeg_le : ((wronskianMatrix f).det).natDegree ≤ D_top := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hsmul : ∀ (u : ℤˣ) (P : Polynomial K), (u • P).coeff k = u • (P.coeff k) := by
      intro u P
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    rw [hsmul]
    suffices h0 : (∏ i : Fin m, (wronskianMatrix f) (σ i) i).coeff k = 0 by
      rw [h0, smul_zero]
    by_cases hall : ∀ i : Fin m, (σ i : ℕ) ≤ (f i).natDegree
    · have hsum_e : (∑ i : Fin m, ((f i).natDegree - (σ i : ℕ))) = D_top := by
        have h1 : (∑ i : Fin m, ((f i).natDegree - (σ i : ℕ))) + ∑ i : Fin m, (σ i : ℕ) =
            ∑ i : Fin m, (f i).natDegree := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hall i)
        have h2 : (∑ i : Fin m, (σ i : ℕ)) = ∑ i : Fin m, (i : ℕ) :=
          Equiv.sum_comp σ (fun i : Fin m => (i : ℕ))
        omega
      refine (coeff_prod_top_and_above Finset.univ
        (fun i : Fin m => (wronskianMatrix f) (σ i) i)
        (fun i : Fin m => (f i).natDegree - (σ i : ℕ)) ?_).1 k (hsum_e ▸ hk)
      intro i _ r hr
      simp only [wronskianMatrix, Matrix.of_apply]
      rw [coeff_iterate_derivative,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hall i; omega), zero_mul]
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have h0 : (wronskianMatrix f) (σ i₀) i₀ = 0 :=
        iterate_derivative_eq_zero_of_lt hi₀
      have hprod0 : (∏ i : Fin m, (wronskianMatrix f) (σ i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) h0
      rw [hprod0, Polynomial.coeff_zero]
  omega

private theorem pow_dvd_iterate_derivative_pow {K : Type*} [CommRing K]
    (p : Polynomial K) (d₀ i : ℕ) (hi : i ≤ d₀) :
    p ^ (d₀ - i) ∣ Polynomial.derivative^[i] (p ^ d₀) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases ih (by omega) with ⟨q, hq⟩
    rw [Function.iterate_succ_apply', hq]
    have hexp : d₀ - i = (d₀ - (i + 1)) + 1 := by omega
    rw [hexp, Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.add_sub_cancel]
    refine ⟨C (((d₀ - (i + 1) + 1 : ℕ) : K)) * p.derivative * q + p * q.derivative, ?_⟩
    rw [pow_succ, Polynomial.C_eq_natCast]
    ring

private theorem prod_dvd_det_of_col_dvd {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (g : Fin m → R)
    (hdvd : ∀ i j : Fin m, g j ∣ M i j) :
    (∏ j : Fin m, g j) ∣ M.det := by
  classical
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  choose Q hQ using fun i : Fin m => hdvd (σ i) i
  have hprod : (∏ i : Fin m, M (σ i) i) = (∏ i : Fin m, g i) * (∏ i : Fin m, Q i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hQ i
  rw [hprod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simp [hs, dvd_mul_right, dvd_neg]

private theorem det_updateCol_add_sum {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin m) (Fin m) R) (j₀ : Fin m) (S : Finset (Fin m))
    (hnot : j₀ ∉ S) (c : Fin m → R) :
    (B.updateCol j₀ fun i => B i j₀ + ∑ j ∈ S, c j * B i j).det = B.det := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : (B.updateCol j₀ fun i => B i j₀ + ∑ j ∈ (∅ : Finset (Fin m)), c j * B i j) = B := by
      ext i j
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [Matrix.updateCol_ne hj]
    rw [heq]
  | @insert a S ha ih =>
    have ha_ne : j₀ ≠ a := fun h => hnot (h ▸ Finset.mem_insert_self a S)
    have hnotS : j₀ ∉ S := fun h => hnot (Finset.mem_insert_of_mem h)
    let B' := B.updateCol j₀ fun i => B i j₀ + ∑ j ∈ S, c j * B i j
    have hstep : (B.updateCol j₀ fun i => B i j₀ + ∑ j ∈ insert a S, c j * B i j) =
        B'.updateCol j₀ fun i => B' i j₀ + (c a) • B' i a := by
      ext i j
      by_cases hj : j = j₀
      · subst hj
        simp only [Matrix.updateCol_self, Finset.sum_insert ha, B',
          Matrix.updateCol_ne ha_ne.symm, smul_eq_mul]
        ring
      · simp [Matrix.updateCol_ne hj, B']
    rw [hstep, Matrix.det_updateCol_add_smul_self B' ha_ne (c a), ih hnotS]

private theorem iterate_derivative_finset_sum {R ι : Type*} [CommSemiring R]
    (n : ℕ) (S : Finset ι) (f : ι → Polynomial R) :
    Polynomial.derivative^[n] (∑ j ∈ S, f j) = ∑ j ∈ S, Polynomial.derivative^[n] (f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun j _ => (Function.iterate_succ_apply' _ _ _).symm

private theorem general_abc_no_solution_algClosed {K : Type*} [Field K] [IsAlgClosed K]
    {m d₀ Δ : ℕ} (hm : 2 ≤ m) (hd₀ : m ^ 2 ≤ d₀ + 1)
    (hchar : ∀ k : ℕ, 0 < k → k ≤ d₀ * Δ → (k : K) ≠ 0) :
    ∀ S : ℕ, ∀ (p : Fin (m + 1) → Polynomial K),
      (∀ h, p h ≠ 0) →
      (∀ h, (p h).natDegree ≤ Δ) →
      Pairwise (fun h₁ h₂ => ¬ Associated (p h₁) (p h₂)) →
      (∀ (emb : Fin m → Fin (m + 1)), Function.Injective emb →
        LinearIndependent K (fun j : Fin m => (p (emb j)) ^ d₀)) →
      (∑ h : Fin (m + 1), (p h).natDegree) = S →
      ∑ h : Fin (m + 1), (p h) ^ d₀ ≠ 0 := by
  classical
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro p hp_ne hp_deg hp_na hp_lin hS hsum
    have hd₀_pos : 0 < d₀ := by nlinarith
    -- Step 1: Eliminate any common root across all m + 1 polynomials
    by_cases hroot : ∃ x : K, ∀ h : Fin (m + 1), (p h).eval x = 0
    · rcases hroot with ⟨x, hx⟩
      have hlin_ne : (X - C x : Polynomial K) ≠ 0 := Polynomial.X_sub_C_ne_zero x
      choose q hq using fun h : Fin (m + 1) => Polynomial.dvd_iff_isRoot.mpr (hx h)
      have hq_ne : ∀ h, q h ≠ 0 := fun h h0 => hp_ne h (by rw [hq h, h0, mul_zero])
      have hq_deg_eq : ∀ h, (p h).natDegree = (q h).natDegree + 1 := fun h => by
        rw [hq h, Polynomial.natDegree_mul hlin_ne (hq_ne h), Polynomial.natDegree_X_sub_C]; omega
      have hq_deg : ∀ h, (q h).natDegree ≤ Δ := fun h => by have := hp_deg h; have := hq_deg_eq h; omega
      have hq_na : Pairwise fun h₁ h₂ => ¬ Associated (q h₁) (q h₂) := by
        intro h₁ h₂ hne ha
        exact hp_na hne (hq h₁ ▸ hq h₂ ▸ Associated.mul_left _ ha)
      have hq_lin : ∀ (emb : Fin m → Fin (m + 1)), Function.Injective emb →
          LinearIndependent K (fun j : Fin m => (q (emb j)) ^ d₀) := by
        intro emb hemb
        have h1 := hp_lin emb hemb
        rw [Fintype.linearIndependent_iff] at h1 ⊢
        intro g hg
        apply h1 g
        have hmul : (X - C x) ^ d₀ * ∑ j : Fin m, g j • (q (emb j)) ^ d₀ =
            ∑ j : Fin m, g j • (p (emb j)) ^ d₀ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hq (emb j), mul_pow, mul_smul_comm]
        rw [← hmul, hg, mul_zero]
      have hq_sum : ∑ h : Fin (m + 1), (q h) ^ d₀ = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero d₀ hlin_ne)
        rw [Finset.mul_sum, mul_zero, ← hsum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [hq h, mul_pow]
      have hq_lt : (∑ h : Fin (m + 1), (q h).natDegree) < S := by
        rw [← hS]
        refine Finset.sum_lt_sum (fun h _ => by have := hq_deg_eq h; omega)
          ⟨0, Finset.mem_univ 0, by have := hq_deg_eq 0; omega⟩
      exact ih _ hq_lt q hq_ne hq_deg hq_na hq_lin rfl hq_sum
    · push Not at hroot
      -- Step 2: Permute so index 0 has maximum natDegree
      rcases Finset.exists_max_image Finset.univ (fun h : Fin (m + 1) => (p h).natDegree)
        Finset.univ_nonempty with ⟨h_max, _, hmax_le⟩
      let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 h_max
      let p' : Fin (m + 1) → Polynomial K := fun h => p (τ h)
      have hp'_ne : ∀ h, p' h ≠ 0 := fun h => hp_ne (τ h)
      have hp'_deg : ∀ h, (p' h).natDegree ≤ Δ := fun h => hp_deg (τ h)
      have hp'_max : ∀ h, (p' h).natDegree ≤ (p' 0).natDegree := by
        intro h
        dsimp [p', τ]
        rw [Equiv.swap_apply_left]
        exact hmax_le (Equiv.swap 0 h_max h) (Finset.mem_univ _)
      have hp'0_pos : 1 ≤ (p' 0).natDegree := by
        by_contra h0
        let idx1 : Fin (m + 1) := ⟨1, by omega⟩
        have h01_ne : (0 : Fin (m + 1)) ≠ idx1 := fun h => by
          simp [idx1, Fin.ext_iff] at h
        have hd0_eq : (p' 0).natDegree = 0 := by omega
        have hd1_eq : (p' idx1).natDegree = 0 := by have := hp'_max idx1; omega
        have hc0 : (p' 0).coeff 0 ≠ 0 := fun hc => hp'_ne 0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0_eq, hc, map_zero])
        have hc1 : (p' idx1).coeff 0 ≠ 0 := fun hc => hp'_ne idx1 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd1_eq, hc, map_zero])
        have hna01 : ¬ Associated (p' 0) (p' idx1) := hp_na (τ.injective.ne h01_ne)
        apply hna01
        rw [associated_poly_iff_scalar]
        refine ⟨(p' idx1).coeff 0 / (p' 0).coeff 0, div_ne_zero hc1 hc0, ?_⟩
        have he0 : p' 0 = C ((p' 0).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0_eq
        have he1 : p' idx1 = C ((p' idx1).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd1_eq
        calc
          C ((p' idx1).coeff 0 / (p' 0).coeff 0) * p' 0
              = C ((p' idx1).coeff 0 / (p' 0).coeff 0) * C ((p' 0).coeff 0) := by rw [← he0]
          _ = C ((p' idx1).coeff 0) := by rw [← Polynomial.C_mul, div_mul_cancel₀ _ hc0]
          _ = p' idx1 := he1.symm
      have hp'_sum : ∑ h : Fin (m + 1), (p' h) ^ d₀ = 0 := by
        dsimp [p']
        rw [Equiv.sum_comp τ (fun h => (p h) ^ d₀), hsum]
      have hlin_tail : LinearIndependent K (fun j : Fin m => (p' j.succ) ^ d₀) :=
        hp_lin (fun j => τ j.succ) (τ.injective.comp (Fin.succ_injective m))
      -- Step 3: Nonvanishing and degree bound of Wronskian of (p' 1 ^ d₀, ..., p' m ^ d₀)
      let f_tail : Fin m → Polynomial K := fun j => (p' j.succ) ^ d₀
      have hf_deg : ∀ j : Fin m, (f_tail j).natDegree ≤ d₀ * Δ := by
        intro j
        dsimp [f_tail]
        rw [Polynomial.natDegree_pow]
        exact Nat.mul_le_mul_left d₀ (hp'_deg j.succ)
      have hD_ne : (wronskianMatrix f_tail).det ≠ 0 :=
        wronskian_ne_zero hchar _ f_tail hf_deg hlin_tail rfl
      let D : Polynomial K := (wronskianMatrix f_tail).det
      have hD_deg : D.natDegree + (∑ i : Fin m, (i : ℕ)) ≤
          d₀ * ∑ j : Fin m, (p' j.succ).natDegree := by
        have h1 := wronskian_natDegree_le f_tail hD_ne
        have h2 : (∑ j : Fin m, (f_tail j).natDegree) =
            d₀ * ∑ j : Fin m, (p' j.succ).natDegree := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [f_tail]
          rw [Polynomial.natDegree_pow]
        dsimp [D]
        omega
      -- Step 4: Power divisibility (∏ h, (p' h) ^ e) ∣ D where e = d₀ - (m - 1)
      have hm_le_d₀ : m - 1 < d₀ := by
        have hm1 : (m - 1) + 1 = m := by omega
        nlinarith
      let e : ℕ := d₀ - (m - 1)
      have he_pos : 0 < e := by omega
      let g : Fin (m + 1) → Polynomial K := fun h => (p' h) ^ e
      have hbez : ∃ v : Fin (m + 1) → Polynomial K, ∑ h : Fin (m + 1), v h * g h = 1 := by
        refine exists_bezout_of_no_common_root (Nat.succ_pos m) g (pow_ne_zero e (hp'_ne 0))
          fun x => ?_
        rcases hroot x with ⟨h, hh⟩
        refine ⟨τ.symm h, ?_⟩
        dsimp [g, p']
        rw [Equiv.apply_symm_apply, Polynomial.eval_pow]
        exact pow_ne_zero e hh
      rcases hbez with ⟨v, hv⟩
      have hdvd_each : ∀ h : Fin (m + 1), (∏ u : Fin (m + 1), g u) ∣ D * g h := by
        intro h
        refine Fin.cases ?_ ?_ h
        · -- Case h = 0: direct column divisibility on f_tail
          have htail_dvd : (∏ j : Fin m, g j.succ) ∣ D := by
            refine prod_dvd_det_of_col_dvd (wronskianMatrix f_tail) (fun j => g j.succ) fun i j => ?_
            simp only [wronskianMatrix, Matrix.of_apply, f_tail, g]
            have hi_le : (i : ℕ) ≤ d₀ := by omega
            have he_le : e ≤ d₀ - (i : ℕ) := by omega
            exact dvd_trans (pow_dvd_pow _ he_le)
              (pow_dvd_iterate_derivative_pow (p' j.succ) d₀ (i : ℕ) hi_le)
          rw [Fin.prod_univ_succ, mul_comm (g 0)]
          exact mul_dvd_mul_right htail_dvd (g 0)
        · -- Case h = j₀.succ: replace column j₀ using ∑ u, (p' u) ^ d₀ = 0
          intro j₀
          let B : Matrix (Fin m) (Fin m) (Polynomial K) :=
            wronskianMatrix (Function.update f_tail j₀ (- ((p' 0) ^ d₀)))
          have hDB : D = B.det := by
            have hrel : f_tail j₀ = - ((p' 0) ^ d₀) +
                ∑ j ∈ Finset.univ.erase j₀, (-1 : Polynomial K) * f_tail j := by
              have h0 := hp'_sum
              rw [Fin.sum_univ_succ] at h0
              have hsplit := (Finset.add_sum_erase Finset.univ f_tail (Finset.mem_univ j₀)).symm
              dsimp [f_tail] at hsplit ⊢
              have hsum_neg : ∑ x ∈ Finset.univ.erase j₀, (-1 : Polynomial K) * (p' x.succ) ^ d₀ =
                  - ∑ x ∈ Finset.univ.erase j₀, (p' x.succ) ^ d₀ := by
                simp [Finset.sum_neg_distrib]
              rw [hsum_neg]
              linear_combination h0 - hsplit
            have hA_eq : wronskianMatrix f_tail =
                B.updateCol j₀ fun i => B i j₀ +
                  ∑ j ∈ Finset.univ.erase j₀, (-1 : Polynomial K) * B i j := by
              refine Matrix.ext fun i j => ?_
              by_cases hj : j = j₀
              · subst hj
                simp only [wronskianMatrix, Matrix.of_apply, Matrix.updateCol_self, B,
                  Function.update_self]
                rw [hrel]
                have hadd : ∀ n (P Q : Polynomial K),
                    Polynomial.derivative^[n] (P + Q) =
                      Polynomial.derivative^[n] P + Polynomial.derivative^[n] Q := by
                  intro n P Q
                  induction n with
                  | zero => simp
                  | succ n ihn =>
                    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                      Function.iterate_succ_apply', ihn, Polynomial.derivative_add]
                have hneg : ∀ n (P : Polynomial K),
                    Polynomial.derivative^[n] (-P) = - Polynomial.derivative^[n] P := by
                  intro n P
                  induction n with
                  | zero => simp
                  | succ n ihn =>
                    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn,
                      Polynomial.derivative_neg]
                rw [hadd, iterate_derivative_finset_sum]
                congr 1
                refine Finset.sum_congr rfl fun x hx => ?_
                have hx_ne : x ≠ j := (Finset.mem_erase.mp hx).1
                simp [Function.update_of_ne hx_ne, hneg]
              · simp [wronskianMatrix, Matrix.updateCol_ne hj, B, Function.update_of_ne hj]
            dsimp [D]
            rw [hA_eq, det_updateCol_add_sum B j₀ (Finset.univ.erase j₀)
              (fun hmem => (Finset.mem_erase.mp hmem).1 rfl) (fun _ => -1)]
          have hB_dvd : (∏ j : Fin m, (if j = j₀ then g 0 else g j.succ)) ∣ B.det := by
            refine prod_dvd_det_of_col_dvd B (fun j => if j = j₀ then g 0 else g j.succ) fun i j => ?_
            have hi_le : (i : ℕ) ≤ d₀ := by omega
            have he_le : e ≤ d₀ - (i : ℕ) := by omega
            by_cases hj : j = j₀
            · subst hj
              simp only [↓reduceIte, B, wronskianMatrix, Matrix.of_apply, Function.update_self, g]
              have hneg : Polynomial.derivative^[(i : ℕ)] (- ((p' 0) ^ d₀)) =
                  - Polynomial.derivative^[(i : ℕ)] ((p' 0) ^ d₀) := by
                 generalize (i : ℕ) = n
                 induction n with
                 | zero => simp
                 | succ n ihn =>
                   rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn,
                     Polynomial.derivative_neg]
              rw [hneg]
              exact (dvd_trans (pow_dvd_pow _ he_le)
                (pow_dvd_iterate_derivative_pow (p' 0) d₀ (i : ℕ) hi_le)).neg_right
            · simp only [hj, ↓reduceIte, B, wronskianMatrix, Matrix.of_apply,
                Function.update_of_ne hj, f_tail, g]
              exact dvd_trans (pow_dvd_pow _ he_le)
                (pow_dvd_iterate_derivative_pow (p' j.succ) d₀ (i : ℕ) hi_le)
          rw [hDB]
          have hprod_eq : (∏ u : Fin (m + 1), g u) =
              (∏ j : Fin m, (if j = j₀ then g 0 else g j.succ)) * g j₀.succ := by
            rw [Fin.prod_univ_succ]
            have h1 := (Finset.mul_prod_erase Finset.univ (fun j : Fin m => g j.succ)
              (Finset.mem_univ j₀)).symm
            have h2 := (Finset.mul_prod_erase Finset.univ
              (fun j : Fin m => if j = j₀ then g 0 else g j.succ)
              (Finset.mem_univ j₀)).symm
            rw [h1, h2]
            have hrest : (∏ x ∈ Finset.univ.erase j₀, (if x = j₀ then g 0 else g x.succ)) =
                ∏ x ∈ Finset.univ.erase j₀, g x.succ := by
              refine Finset.prod_congr rfl fun x hx => ?_
              simp [(Finset.mem_erase.mp hx).1]
            rw [hrest]
            simp only [↓reduceIte]
            ring
          rw [hprod_eq]
          exact mul_dvd_mul_right hB_dvd (g j₀.succ)
      have hprod_dvd_D : (∏ u : Fin (m + 1), g u) ∣ D := by
        have hD1 : D = ∑ h : Fin (m + 1), v h * (D * g h) := by
          calc
            D = D * 1 := (mul_one D).symm
            _ = D * ∑ h : Fin (m + 1), v h * g h := by rw [hv]
            _ = ∑ h : Fin (m + 1), v h * (D * g h) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun h _ => by ring
        rw [hD1]
        exact Finset.dvd_sum fun h _ => dvd_mul_of_dvd_right (hdvd_each h) (v h)
      -- Step 5: Final degree contradiction
      have hdeg_low : e * ((p' 0).natDegree + ∑ j : Fin m, (p' j.succ).natDegree) ≤
          D.natDegree := by
        have hle := Polynomial.natDegree_le_of_dvd hprod_dvd_D hD_ne
        have hprod_deg : (∏ u : Fin (m + 1), g u).natDegree =
            e * ((p' 0).natDegree + ∑ j : Fin m, (p' j.succ).natDegree) := by
          have h1 : ∀ (S : Finset (Fin (m + 1))),
              (∏ u ∈ S, g u).natDegree = ∑ u ∈ S, (g u).natDegree := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ihS =>
              have hga : g a ≠ 0 := pow_ne_zero e (hp'_ne a)
              have hS_ne : (∏ u ∈ S, g u) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero e (hp'_ne u)
              rw [Finset.prod_insert ha, Polynomial.natDegree_mul hga hS_ne, ihS,
                Finset.sum_insert ha]
          rw [h1 Finset.univ, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
          simp only [g, Polynomial.natDegree_pow]
        rwa [hprod_deg] at hle
      have hsum_i_pos : 1 ≤ ∑ i : Fin m, (i : ℕ) := by
        have h1mem : (⟨1, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) :=
          Finset.mem_univ _
        exact le_trans (by simp) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1mem)
      let A_deg : ℕ := (p' 0).natDegree
      let B_deg : ℕ := ∑ j : Fin m, (p' j.succ).natDegree
      have hB_le : B_deg ≤ m * A_deg := by
        calc
          B_deg = ∑ j : Fin m, (p' j.succ).natDegree := rfl
          _ ≤ ∑ _ : Fin m, A_deg := Finset.sum_le_sum fun j _ => hp'_max j.succ
          _ = m * A_deg := by simp
      have hcomb1 : e * (A_deg + B_deg) + 1 ≤ d₀ * B_deg :=
        le_trans (Nat.add_le_add hdeg_low hsum_i_pos) hD_deg
      have hm1_le : m - 1 ≤ d₀ := by omega
      have he_add : e + (m - 1) = d₀ := Nat.sub_add_cancel hm1_le
      have hm_add : (m - 1) + 1 = m := by omega
      have hA_pos : 1 ≤ A_deg := hp'0_pos
      nlinarith

/-! ## Public Theorems: Sharp Positive-Characteristic Univariate Power-Sum ABC -/

/-- **Positive-Characteristic Univariate Power-Sum Linear Independence.**
Over any field `F` of characteristic `p = ringChar F` and any `d ≥ 1` with `p'`-part
`d₀ = charFreeExp p d`, any `m ≤ r` nonzero pairwise non-associate polynomials `q_i ∈ F[X]`
of degree at most `Δ` have `F`-linearly independent `d`-th powers whenever
`PowerSumAdmissible p r d Δ` holds (`r ≤ 2` unconditionally; `r = 3` and `3 ≤ d₀` in any
characteristic `p ≥ 0` independent of `Δ`; general `r` under `(r - 1)^2 ≤ d₀ + 1` and
`p = 0 ∨ d₀ * Δ < p`). -/
theorem linearIndependent_univariate_powers
    {F : Type*} [Field F] {r d Δ m : ℕ} (hd : 0 < d) (hm : m ≤ r)
    (hadm : PowerSumAdmissible (ringChar F) r d Δ)
    (q : Fin m → Polynomial F)
    (hq_ne : ∀ i, q i ≠ 0)
    (hq_deg : ∀ i, (q i).natDegree ≤ Δ)
    (hq_nonAssoc : Pairwise fun i j => ¬ Associated (q i) (q j)) :
    LinearIndependent F (fun i => (q i) ^ d) := by
  classical
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨c, hc_sum, i₀, hci₀⟩
  let K := AlgebraicClosure F
  have hinj : Function.Injective (algebraMap F K) := RingHom.injective _
  let p := ringChar F
  have hpK : ringChar K = p := ringChar_eq_of_algebra F K
  let Q : Fin m → Polynomial K := fun i => (q i).map (algebraMap F K)
  let cK : Fin m → K := fun i => algebraMap F K (c i)
  have hQ_ne : ∀ i, Q i ≠ 0 := fun i => Polynomial.map_ne_zero (hq_ne i)
  have hQ_deg : ∀ i, (Q i).natDegree ≤ Δ := fun i => by
    rw [Polynomial.natDegree_map_eq_of_injective hinj]; exact hq_deg i
  have hQ_na : Pairwise fun i j => ¬ Associated (Q i) (Q j) := fun i j hij =>
    not_associated_map_algebraMap (hq_ne i) (hq_nonAssoc hij)
  have hcK_sum : ∑ i : Fin m, cK i • (Q i) ^ d = 0 := by
    have hmap := congr_arg (Polynomial.map (algebraMap F K)) hc_sum
    rw [Polynomial.map_zero, Polynomial.map_sum] at hmap
    rw [← hmap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Polynomial.C_mul' (c i), Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.C_mul']
  let HasRel : ℕ → Prop := fun s =>
    1 ≤ s ∧ s ≤ m ∧
      ∃ (a : Fin s → K) (f : Fin s → Polynomial K),
        (∀ i, a i ≠ 0) ∧
        (∀ i, f i ≠ 0) ∧
        (∀ i, (f i).natDegree ≤ Δ) ∧
        Pairwise (fun i j => ¬ Associated (f i) (f j)) ∧
        ∑ i : Fin s, a i • (f i) ^ d = 0
  have hex_rel : ∃ s, HasRel s := by
    let S : Finset (Fin m) := Finset.univ.filter fun i => cK i ≠ 0
    have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun h0 =>
      hci₀ (hinj (h0.trans (map_zero _).symm))⟩
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i₀, hi₀S⟩
    have hS_le : S.card ≤ m := le_trans (Finset.card_le_univ S) (by simp)
    let emb : Fin S.card ≃ {x // x ∈ S} := S.equivFin.symm
    refine ⟨S.card, hS_pos, hS_le, (fun j => cK (emb j).1), (fun j => Q (emb j).1),
      (fun j => (Finset.mem_filter.mp (emb j).2).2),
      (fun j => hQ_ne (emb j).1),
      (fun j => hQ_deg (emb j).1),
      (fun j₁ j₂ hne => hQ_na fun heq => hne (emb.injective (Subtype.ext heq))), ?_⟩
    have hsub : ∑ i ∈ S, cK i • (Q i) ^ d = ∑ i : Fin m, cK i • (Q i) ^ d := by
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hnot => ?_
      have hc0 : cK i = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hc0, zero_smul]
    have hbij : (∑ j : Fin S.card, cK (emb j).1 • (Q (emb j).1) ^ d) =
        ∑ x : {x // x ∈ S}, cK x.1 • (Q x.1) ^ d :=
      Equiv.sum_comp emb fun x => cK x.1 • (Q x.1) ^ d
    rw [hbij, Finset.univ_eq_attach, Finset.sum_attach S fun i => cK i • (Q i) ^ d,
      hsub, hcK_sum]
  obtain ⟨s, hs_spec, hs_min⟩ : ∃ s, HasRel s ∧ ∀ s' < s, ¬ HasRel s' :=
    ⟨Nat.find hex_rel, Nat.find_spec hex_rel, fun s' hlt => Nat.find_min hex_rel hlt⟩
  rcases hs_spec with ⟨hs_pos, hs_le_m, a, f, ha_ne, hf_ne, hf_deg, hf_na, hf_sum⟩
  -- Absorb scalar d-th roots into f̃ i = C (α i) * f i
  let α : Fin s → K := fun i =>
    Classical.choose (IsAlgClosed.exists_pow_nat_eq (a i) hd)
  have hα_pow : ∀ i, (α i) ^ d = a i := fun i =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (a i) hd)
  have hα_ne : ∀ i, α i ≠ 0 := fun i h0 =>
    ha_ne i (by rw [← hα_pow i, h0, zero_pow hd.ne'])
  let fTilde : Fin s → Polynomial K := fun i => C (α i) * f i
  have hfT_ne : ∀ i, fTilde i ≠ 0 := fun i =>
    mul_ne_zero (Polynomial.C_ne_zero.mpr (hα_ne i)) (hf_ne i)
  have hfT_deg : ∀ i, (fTilde i).natDegree ≤ Δ := fun i =>
    le_trans (Polynomial.natDegree_C_mul_le (α i) (f i)) (hf_deg i)
  have hfT_assoc : ∀ i, Associated (f i) (fTilde i) := fun i => by
    rw [associated_poly_iff_scalar]
    exact ⟨α i, hα_ne i, rfl⟩
  have hfT_na : Pairwise fun i j => ¬ Associated (fTilde i) (fTilde j) := fun i j hij ha =>
    hf_na hij ((hfT_assoc i).trans (ha.trans (hfT_assoc j).symm))
  have hfT_pow : ∀ i, (fTilde i) ^ d = a i • (f i) ^ d := fun i => by
    dsimp [fTilde]
    rw [mul_pow, ← Polynomial.C_pow, hα_pow i, Polynomial.C_mul']
  have hfT_sum_d : ∑ i : Fin s, (fTilde i) ^ d = 0 := by
    simpa only [hfT_pow] using hf_sum
  have hsub_lin_d : ∀ {t : ℕ} (_ : t < s) (emb : Fin t → Fin s), Function.Injective emb →
      LinearIndependent K (fun j : Fin t => (fTilde (emb j)) ^ d) := by
    intro t ht emb hemb
    by_contra hdep_sub
    rw [Fintype.linearIndependent_iff] at hdep_sub
    push Not at hdep_sub
    rcases hdep_sub with ⟨b, hb_sum, j₀, hbj₀⟩
    let T : Finset (Fin t) := Finset.univ.filter fun j => b j ≠ 0
    have hj₀T : j₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hbj₀⟩
    have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨j₀, hj₀T⟩
    have hT_lt : T.card < s := lt_of_le_of_lt (le_trans (Finset.card_le_univ T) (by simp)) ht
    let eT : Fin T.card ≃ {x // x ∈ T} := T.equivFin.symm
    apply hs_min T.card hT_lt
    refine ⟨hT_pos, le_trans (le_of_lt hT_lt) hs_le_m,
      (fun u => b (eT u).1 * a (emb (eT u).1)),
      (fun u => f (emb (eT u).1)),
      (fun u => mul_ne_zero (Finset.mem_filter.mp (eT u).2).2 (ha_ne _)),
      (fun u => hf_ne _),
      (fun u => hf_deg _),
      (fun u₁ u₂ hne => hf_na (hemb.ne fun heq => hne (eT.injective (Subtype.ext heq)))), ?_⟩
    have hsub : ∑ j ∈ T, b j • (fTilde (emb j)) ^ d = ∑ j : Fin t, b j • (fTilde (emb j)) ^ d := by
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hnot => ?_
      have hb0 : b j = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [hb0, zero_smul]
    have hbij : (∑ u : Fin T.card, (b (eT u).1 * a (emb (eT u).1)) • (f (emb (eT u).1)) ^ d) =
        ∑ x : {x // x ∈ T}, b x.1 • (fTilde (emb x.1)) ^ d := by
      rw [Equiv.sum_comp eT (fun x => (b x.1 * a (emb x.1)) • (f (emb x.1)) ^ d)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hfT_pow, smul_smul]
    rw [hbij, Finset.univ_eq_attach, Finset.sum_attach T fun j => b j • (fTilde (emb j)) ^ d,
      hsub, hb_sum]
  -- Peel off p^{v_p(d)} to exponent d₀ = charFreeExp p d
  let d₀ : ℕ := charFreeExp p d
  have hd₀_pos : 0 < d₀ := charFreeExp_pos hd
  have hcharP_K : CharP K p := hpK ▸ ringChar.charP K
  have hfT_sum_d₀ : ∑ i : Fin s, (fTilde i) ^ d₀ = 0 := by
    rcases CharP.char_is_prime_or_zero K p with hp_prime | hp0
    · have hfact : Fact p.Prime := ⟨hp_prime⟩
      have hpe : (∑ i : Fin s, (fTilde i) ^ d₀) ^ (p ^ d.factorization p) = 0 := by
        rw [sum_pow_char_pow_ring p (d.factorization p)]
        have heq : (∑ i : Fin s, ((fTilde i) ^ d₀) ^ (p ^ d.factorization p)) =
            ∑ i : Fin s, (fTilde i) ^ d := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← pow_mul, mul_comm d₀, pow_factorization_mul_charFreeExp]
        rw [heq, hfT_sum_d]
      exact eq_zero_of_pow_eq_zero hpe
    · have hd_eq : d₀ = d := by
        dsimp [d₀]
        rw [hp0, charFreeExp_zero_left]
      rwa [hd_eq]
  have hsub_lin_d₀ : ∀ {t : ℕ} (_ : t < s) (emb : Fin t → Fin s), Function.Injective emb →
      LinearIndependent K (fun j : Fin t => (fTilde (emb j)) ^ d₀) := by
    intro t ht emb hemb
    have h1 := hsub_lin_d ht emb hemb
    rcases CharP.char_is_prime_or_zero K p with hp_prime | hp0
    · have hfact : Fact p.Prime := ⟨hp_prime⟩
      rw [Fintype.linearIndependent_iff] at h1 ⊢
      intro b hb j
      have hpe : ∑ u : Fin t, (b u ^ (p ^ d.factorization p)) • (fTilde (emb u)) ^ d = 0 := by
        have hzero : (∑ u : Fin t, C (b u) * (fTilde (emb u)) ^ d₀) ^ (p ^ d.factorization p) = 0 := by
          have hb' : (∑ u : Fin t, C (b u) * (fTilde (emb u)) ^ d₀) = 0 := by
            simpa only [Polynomial.C_mul'] using hb
          rw [hb', zero_pow (pow_pos hp_prime.pos _).ne']
        rw [sum_pow_char_pow_ring p (d.factorization p)] at hzero
        rw [← hzero]
        refine Finset.sum_congr rfl fun u _ => ?_
        conv_rhs =>
          rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm d₀,
            pow_factorization_mul_charFreeExp, Polynomial.C_mul']
      exact eq_zero_of_pow_eq_zero (h1 _ hpe j)
    · have hd_eq : d₀ = d := by dsimp [d₀]; rw [hp0, charFreeExp_zero_left]
      rwa [hd_eq]
  -- Rule out s = 1, s = 2, and s ≥ 3
  have hs_ne1 : s ≠ 1 := by
    rintro rfl
    rw [Fin.sum_univ_one] at hfT_sum_d₀
    exact hfT_ne 0 (eq_zero_of_pow_eq_zero hfT_sum_d₀)
  have hs_ne2 : s ≠ 2 := by
    rintro rfl
    rw [Fin.sum_univ_two] at hfT_sum_d₀
    rcases IsAlgClosed.exists_pow_nat_eq (-1 : K) hd₀_pos with ⟨ζ, hζ⟩
    have hζ_ne : ζ ≠ 0 := fun h0 => by
      rw [h0, zero_pow hd₀_pos.ne'] at hζ
      exact one_ne_zero (neg_eq_zero.mp hζ.symm)
    have hpow_eq : (fTilde 0) ^ d₀ = (C ζ * fTilde 1) ^ d₀ := by
      conv_rhs => rw [mul_pow, ← Polynomial.C_pow, hζ, map_neg, map_one]
      linear_combination hfT_sum_d₀
    have hassoc := associated_of_pow_eq_pow hd₀_pos (hfT_ne 0) hpow_eq
    have hassoc1 : Associated (C ζ * fTilde 1) (fTilde 1) := by
      rw [associated_poly_iff_scalar]
      exact ⟨ζ⁻¹, inv_ne_zero hζ_ne, by rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hζ_ne, map_one, one_mul]⟩
    exact hfT_na (by decide : (0 : Fin 2) ≠ 1) (hassoc.trans hassoc1)
  have hs_ge3 : 3 ≤ s := by omega
  have hr_ge3 : 3 ≤ r := le_trans hs_ge3 (le_trans hs_le_m hm)
  rcases hadm with hr2 | ⟨hr3, hd₀3⟩ | ⟨hsq, hchar_cond⟩
  · omega
  · have hs_eq3 : s = 3 := by omega
    subst hs_eq3
    rw [Fin.sum_univ_three, add_assoc] at hfT_sum_d₀
    have hd₀_cast_ne : (d₀ : K) ≠ 0 := by
      intro hc0
      rw [ringChar.spec, hpK] at hc0
      rcases CharP.char_is_prime_or_zero K p with hp_prime | hp0
      · exact not_dvd_charFreeExp hp_prime hd.ne' hc0
      · rw [hp0, zero_dvd_iff] at hc0
        omega
    exact r3_no_solution_algClosed hd₀3 hd₀_cast_ne
      ((fTilde 0).natDegree + (fTilde 1).natDegree + (fTilde 2).natDegree)
      (fTilde 0) (fTilde 1) (fTilde 2)
      (hfT_ne 0) (hfT_ne 1) (hfT_ne 2)
      (hfT_na (by decide)) (hfT_na (by decide)) (hfT_na (by decide))
      rfl (by linear_combination hfT_sum_d₀)
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨m', rfl⟩
    have hm'2 : 2 ≤ m' := by omega
    have hm'_le : m' ≤ r - 1 := by omega
    have hm'_sq : m' ^ 2 ≤ d₀ + 1 := le_trans (Nat.pow_le_pow_left hm'_le 2) hsq
    have hchar_K : ∀ k : ℕ, 0 < k → k ≤ d₀ * Δ → (k : K) ≠ 0 := by
      intro k hk_pos hk_le hc0
      rw [ringChar.spec, hpK] at hc0
      dsimp only [p, d₀] at hc0 hk_le hchar_cond
      rcases hchar_cond with hp0 | hlt
      · rw [hp0, zero_dvd_iff] at hc0; omega
      · have hp_le_k : ringChar F ≤ k := Nat.le_of_dvd hk_pos hc0
        omega
    exact general_abc_no_solution_algClosed hm'2 hm'_sq hchar_K
      (∑ h : Fin (m' + 1), (fTilde h).natDegree)
      fTilde hfT_ne hfT_deg hfT_na
      (fun emb hemb => hsub_lin_d₀ (Nat.lt_succ_self m') emb hemb)
      rfl hfT_sum_d₀

/-- **Exact Characteristic-Free `↔` Classification for Three-Term Power Sums (`r = 3`).**
Over any field `F` (of characteristic `0` or `p > 0`) and for any `d ≥ 1`, every triple of
nonzero pairwise non-associate polynomials `q₀, q₁, q₂ ∈ F[X]` (of arbitrary unbounded degree)
has `F`-linearly independent `d`-th powers if and only if `3 ≤ charFreeExp (ringChar F) d`. -/
theorem r3_univariate_power_linearIndependent_iff
    {F : Type*} [Field F] {d : ℕ} (hd : 0 < d) :
    (∀ (q : Fin 3 → Polynomial F),
      (∀ i, q i ≠ 0) →
      Pairwise (fun i j => ¬ Associated (q i) (q j)) →
      LinearIndependent F (fun i => (q i) ^ d)) ↔
    3 ≤ charFreeExp (ringChar F) d := by
  constructor
  · intro hall
    by_contra hlt3
    let p := ringChar F
    have hcharP : CharP F p := ringChar.charP F
    have hd₀_pos : 0 < charFreeExp p d := charFreeExp_pos hd
    have h12 : charFreeExp p d = 1 ∨ charFreeExp p d = 2 := by
      dsimp only [p] at *; omega
    rcases h12 with hd₀1 | hd₀2
    · -- Counterexample for charFreeExp p d = 1: X^d + 1^d - (X + 1)^d = 0
      let q : Fin 3 → Polynomial F := ![X, 1, X + 1]
      have hq_ne : ∀ i, q i ≠ 0 := by
        intro i
        fin_cases i
        · exact Polynomial.X_ne_zero
        · exact one_ne_zero
        · exact (by simpa using Polynomial.monic_X_add_C (1 : F) : (X + 1 : Polynomial F).Monic).ne_zero
      have hq_na : Pairwise fun i j => ¬ Associated (q i) (q j) := by
        have hna_helper : ∀ {A B : Polynomial F}, Associated A B →
            A.natDegree = B.natDegree ∧ (A.eval 0 = 0 ↔ B.eval 0 = 0) := by
          intro A B ha
          rw [associated_poly_iff_scalar] at ha
          rcases ha with ⟨c, hc, rfl⟩
          refine ⟨(Polynomial.natDegree_C_mul hc).symm, ?_⟩
          simp [hc]
        intro i j hij ha
        rcases hna_helper ha with ⟨hdeg, hev⟩
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · simp [q] at hdeg
        · simp [q] at hev
        · simp [q] at hdeg
        · exact hij rfl
        · have hd2 : (X + 1 : Polynomial F).natDegree = 1 := Polynomial.natDegree_X_add_C 1
          simp [q, hd2] at hdeg
        · simp [q] at hev
        · have hd2 : (X + 1 : Polynomial F).natDegree = 1 := Polynomial.natDegree_X_add_C 1
          simp [q, hd2] at hdeg
        · exact hij rfl
      have hlin := hall q hq_ne hq_na
      rw [Fintype.linearIndependent_iff] at hlin
      let c_vec : Fin 3 → F := ![1, 1, -1]
      have hrel : ∑ i : Fin 3, c_vec i • (q i) ^ d = 0 := by
        have hsum_exp : ∑ i : Fin 3, c_vec i • (q i) ^ d = X ^ d + 1 - (X + 1) ^ d := by
          simp [Fin.sum_univ_three, c_vec, q, sub_eq_add_neg, add_assoc]
        rw [hsum_exp]
        rcases CharP.char_is_prime_or_zero F p with hp_prime | hp0
        · have hfact : Fact p.Prime := ⟨hp_prime⟩
          have hd_eq : d = p ^ d.factorization p := by
            have hm := pow_factorization_mul_charFreeExp p d
            rw [hd₀1, mul_one] at hm
            exact hm.symm
          rw [hd_eq, add_pow_char_pow, one_pow, sub_self]
        · have hd_eq : d = 1 := by
            have hm := charFreeExp_zero_left d
            have : charFreeExp 0 d = 1 := hp0 ▸ hd₀1
            omega
          rw [hd_eq]
          ring
      exact one_ne_zero (hlin c_vec hrel 0)
    · -- Counterexample for charFreeExp p d = 2: (X^2 - 1)^d + (2X)^d - (X^2 + 1)^d = 0
      have htwo_ne : (2 : F) ≠ 0 := by
        intro h20
        have hdvd2 : p ∣ 2 := (ringChar.spec F 2).mp (by exact_mod_cast h20)
        rcases CharP.char_is_prime_or_zero F p with hp_prime | hp0
        · have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp_prime.ne_one
          exact not_dvd_charFreeExp hp_prime hd.ne' (by rw [hd₀2, hp2])
        · rw [hp0, zero_dvd_iff] at hdvd2
          omega
      let q : Fin 3 → Polynomial F := ![X ^ 2 - 1, C 2 * X, X ^ 2 + 1]
      have hdeg0 : (X ^ 2 - 1 : Polynomial F).natDegree = 2 := by
        simpa using Polynomial.natDegree_X_pow_sub_C (R := F) (n := 2) (r := 1)
      have hdeg1 : (C (2 : F) * X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul htwo_ne, Polynomial.natDegree_X]
      have hdeg2 : (X ^ 2 + 1 : Polynomial F).natDegree = 2 := by
        have hsub : (X ^ 2 + 1 : Polynomial F) = X ^ 2 - C (-1 : F) := by simp [sub_neg_eq_add]
        rw [hsub]
        exact Polynomial.natDegree_X_pow_sub_C
      have hq_ne : ∀ i, q i ≠ 0 := by
        intro i
        fin_cases i
        · exact fun h0 => by rw [show (X ^ 2 - 1 : Polynomial F) = 0 from h0] at hdeg0; simp at hdeg0
        · exact fun h0 => by rw [show (C (2 : F) * X) = 0 from h0] at hdeg1; simp at hdeg1
        · exact fun h0 => by rw [show (X ^ 2 + 1 : Polynomial F) = 0 from h0] at hdeg2; simp at hdeg2
      have hq_na : Pairwise fun i j => ¬ Associated (q i) (q j) := by
        have hna_helper : ∀ {A B : Polynomial F}, Associated A B →
            A.natDegree = B.natDegree ∧ (A.eval 1 = 0 ↔ B.eval 1 = 0) := by
          intro A B ha
          rw [associated_poly_iff_scalar] at ha
          rcases ha with ⟨c, hc, rfl⟩
          refine ⟨(Polynomial.natDegree_C_mul hc).symm, ?_⟩
          simp [hc]
        intro i j hij ha
        rcases hna_helper ha with ⟨hdeg, hev⟩
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · simp [q, hdeg0, hdeg1] at hdeg
        · simp [q, one_add_one_eq_two, htwo_ne] at hev
        · simp [q, hdeg0, hdeg1] at hdeg
        · exact hij rfl
        · simp [q, hdeg1, hdeg2] at hdeg
        · simp [q, one_add_one_eq_two, htwo_ne] at hev
        · simp [q, hdeg1, hdeg2] at hdeg
        · exact hij rfl
      have hlin := hall q hq_ne hq_na
      rw [Fintype.linearIndependent_iff] at hlin
      have hpyth : (q 0) ^ 2 + (q 1) ^ 2 = (q 2) ^ 2 := by
        dsimp [q]
        have hC2 : (C (2 : F)) = 1 + 1 := by
          rw [← map_one Polynomial.C, ← map_add, one_add_one_eq_two]
        rw [hC2]
        ring
      let c_vec : Fin 3 → F := ![1, 1, -1]
      have hrel : ∑ i : Fin 3, c_vec i • (q i) ^ d = 0 := by
        have hsum_exp : ∑ i : Fin 3, c_vec i • (q i) ^ d = (q 0) ^ d + (q 1) ^ d - (q 2) ^ d := by
          simp [Fin.sum_univ_three, c_vec, sub_eq_add_neg, add_assoc]
        rw [hsum_exp]
        rcases CharP.char_is_prime_or_zero F p with hp_prime | hp0
        · have hfact : Fact p.Prime := ⟨hp_prime⟩
          have hd_eq : d = 2 * p ^ d.factorization p := by
            have hm := pow_factorization_mul_charFreeExp p d
            rw [hd₀2, mul_comm] at hm
            exact hm.symm
          rw [hd_eq, pow_mul, pow_mul, pow_mul, ← add_pow_char_pow, hpyth, sub_self]
        · have hd_eq : d = 2 := by
            have hm := charFreeExp_zero_left d
            have : charFreeExp 0 d = 2 := hp0 ▸ hd₀2
            omega
          rw [hd_eq, hpyth, sub_self]
      exact one_ne_zero (hlin c_vec hrel 0)
  · intro hd₀3 q hq_ne hq_na
    let Δ := max (q 0).natDegree (max (q 1).natDegree (q 2).natDegree)
    have hq_deg : ∀ i : Fin 3, (q i).natDegree ≤ Δ := by
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact linearIndependent_univariate_powers hd (le_refl 3)
      (Or.inr (Or.inl ⟨rfl, hd₀3⟩)) q hq_ne hq_deg hq_na

/-- **Sharpness of `charFreeExp p d * Δ < p` for `r = 4` (`p = d₀ * Δ - 1` Frobenius Boundary).**
Over any field `F` of odd prime characteristic `p = ringChar F`, whenever `d` has `p'`-part
`d₀ = charFreeExp p d` dividing `p + 1` (including arbitrarily large `d₀ ≥ 8 = (4 - 1)^2 - 1`)
and `Δ = (p + 1) / d₀` (so `d₀ * Δ = p + 1`, i.e., `p = d₀ * Δ - 1`), the four explicit nonzero
pairwise non-associate polynomials `X^Δ, (X + 1)^Δ, (X - 1)^Δ, 1 ∈ F[X]` of degree at most `Δ`
have `F`-linearly dependent `d`-th powers. -/
theorem not_linearIndependent_r4_frobenius_boundary
    {F : Type*} [Field F] {d : ℕ}
    (hp_prime : Nat.Prime (ringChar F)) (hp_odd : ringChar F ≠ 2)
    (hdvd : charFreeExp (ringChar F) d ∣ ringChar F + 1) :
    let p := ringChar F
    let d₀ := charFreeExp p d
    let Δ := (p + 1) / d₀
    d₀ * Δ = p + 1 ∧
      ∃ (q : Fin 4 → Polynomial F),
        (∀ i, q i ≠ 0) ∧
        (∀ i, (q i).natDegree ≤ Δ) ∧
        Pairwise (fun i j => ¬ Associated (q i) (q j)) ∧
        ¬ LinearIndependent F (fun i => (q i) ^ d) := by
  dsimp only
  let p := ringChar F
  let d₀ := charFreeExp p d
  let Δ := (p + 1) / d₀
  have hcharP : CharP F p := ringChar.charP F
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  have hmul : d₀ * Δ = p + 1 := Nat.mul_div_cancel' hdvd
  have hΔ_pos : 0 < Δ := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, mul_zero] at hmul
    omega
  have htwo_ne : (2 : F) ≠ 0 := by
    intro h20
    have hdvd2 : p ∣ 2 := (ringChar.spec F 2).mp (by exact_mod_cast h20)
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp_prime.ne_one
    exact hp_odd hp2
  refine ⟨hmul, ?_⟩
  let q : Fin 4 → Polynomial F := ![X ^ Δ, (X + 1) ^ Δ, (X - 1) ^ Δ, 1]
  have hmon0 : (X : Polynomial F).Monic := Polynomial.monic_X
  have hmon1 : (X + 1 : Polynomial F).Monic := by
    simpa using Polynomial.monic_X_add_C (1 : F)
  have hmon2 : (X - 1 : Polynomial F).Monic := by
    simpa using Polynomial.monic_X_sub_C (1 : F)
  have hdeg0' : (X ^ Δ : Polynomial F).natDegree = Δ := by
    rw [hmon0.natDegree_pow, Polynomial.natDegree_X, mul_one]
  have hdeg1' : ((X + 1 : Polynomial F) ^ Δ).natDegree = Δ := by
    have hd1 : (X + 1 : Polynomial F).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    rw [hmon1.natDegree_pow, hd1, mul_one]
  have hdeg2' : ((X - 1 : Polynomial F) ^ Δ).natDegree = Δ := by
    have hd2 : (X - 1 : Polynomial F).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
    rw [hmon2.natDegree_pow, hd2, mul_one]
  have hq_ne : ∀ i, q i ≠ 0 := by
    intro i
    fin_cases i
    · exact (hmon0.pow Δ).ne_zero
    · exact (hmon1.pow Δ).ne_zero
    · exact (hmon2.pow Δ).ne_zero
    · exact one_ne_zero
  have hq_deg : ∀ i, (q i).natDegree ≤ Δ := by
    intro i
    fin_cases i
    · exact le_of_eq hdeg0'
    · exact le_of_eq hdeg1'
    · exact le_of_eq hdeg2'
    · simp [q]
  have hq_na : Pairwise fun i j => ¬ Associated (q i) (q j) := by
    have hna_helper : ∀ {A B : Polynomial F}, Associated A B →
        A.natDegree = B.natDegree ∧
          (A.eval 0 = 0 ↔ B.eval 0 = 0) ∧
          (A.eval (-1) = 0 ↔ B.eval (-1) = 0) := by
      intro A B ha
      rw [associated_poly_iff_scalar] at ha
      rcases ha with ⟨c, hc, rfl⟩
      refine ⟨(Polynomial.natDegree_C_mul hc).symm, ?_, ?_⟩ <;> simp [hc]
    have hneg1_pow : (-1 : F) ^ Δ ≠ 0 := pow_ne_zero Δ (neg_ne_zero.mpr one_ne_zero)
    have hneg2_pow : (-1 - 1 : F) ^ Δ ≠ 0 := by
      have hn2 : (-1 - 1 : F) = -2 := by ring
      rw [hn2]
      exact pow_ne_zero Δ (neg_ne_zero.mpr htwo_ne)
    intro i j hij ha
    rcases hna_helper ha with ⟨hdeg, hev0, hevm1⟩
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp [q, zero_pow hΔ_pos.ne'] at hev0
    · simp [q, zero_pow hΔ_pos.ne', hneg1_pow] at hev0
    · simp [q, hdeg0', hΔ_pos.ne'] at hdeg
    · simp [q, zero_pow hΔ_pos.ne'] at hev0
    · exact hij rfl
    · simp [q, zero_pow hΔ_pos.ne', hneg2_pow] at hevm1
    · simp [q, hdeg1', hΔ_pos.ne'] at hdeg
    · simp [q, zero_pow hΔ_pos.ne', hneg1_pow] at hev0
    · simp [q, zero_pow hΔ_pos.ne', hneg2_pow] at hevm1
    · exact hij rfl
    · simp [q, hdeg2', hΔ_pos.ne'] at hdeg
    · simp [q, hdeg0'] at hdeg; omega
    · simp [q, hdeg1'] at hdeg; omega
    · simp [q, hdeg2'] at hdeg; omega
    · exact hij rfl
  refine ⟨q, hq_ne, hq_deg, hq_na, ?_⟩
  rw [Fintype.linearIndependent_iff]
  push Not
  let c4 : Fin 4 → F := ![(-2 : F), 1, 1, -2]
  refine ⟨c4, ?_, 1, by simp [c4]⟩
  have hodd : Odd p := hp_prime.odd_of_ne_two hp_odd
  have hp1_id : (X + 1 : Polynomial F) ^ (p + 1) + (X - 1 : Polynomial F) ^ (p + 1) =
      X ^ (p + 1) + X ^ (p + 1) + 1 + 1 := by
    have hplus : (X + 1 : Polynomial F) ^ (p + 1) = (X ^ p + 1) * (X + 1) := by
      have hp_add := add_pow_char_pow (X : Polynomial F) 1 p 1
      rw [pow_one, one_pow] at hp_add
      rw [pow_succ, hp_add]
    have hminus : (X - 1 : Polynomial F) ^ (p + 1) = (X ^ p - 1) * (X - 1) := by
      have hsub : (X - 1 : Polynomial F) ^ p = X ^ p - 1 := by
        calc
          (X - 1 : Polynomial F) ^ p = (X + (-1 : Polynomial F)) ^ p := by rw [sub_eq_add_neg]
          _ = X ^ p + (-1 : Polynomial F) ^ p := by
              simpa [pow_one] using add_pow_char_pow X (-1 : Polynomial F) p 1
          _ = X ^ p - 1 := by rw [hodd.neg_one_pow, sub_eq_add_neg]
      rw [pow_succ, hsub]
    rw [hplus, hminus]
    have hexp : (X : Polynomial F) ^ p * X = X ^ (p + 1) := (pow_succ X p).symm
    linear_combination -2 * hexp
  have hd_mul : Δ * d = (p + 1) * p ^ d.factorization p := by
    calc
      Δ * d = Δ * (p ^ d.factorization p * d₀) := by rw [pow_factorization_mul_charFreeExp]
      _ = (d₀ * Δ) * p ^ d.factorization p := by ring
      _ = (p + 1) * p ^ d.factorization p := by rw [hmul]
  have hpow_id : (q 1) ^ d + (q 2) ^ d = (q 0) ^ d + (q 0) ^ d + 1 + 1 := by
    dsimp [q]
    rw [← pow_mul, ← pow_mul, ← pow_mul, hd_mul, pow_mul, pow_mul, pow_mul,
      ← add_pow_char_pow, hp1_id, add_pow_char_pow, add_pow_char_pow, add_pow_char_pow, one_pow]
  have hsum4 : ∑ i : Fin 4, c4 i • (q i) ^ d =
      (-2 : F) • (q 0) ^ d + (q 1) ^ d + (q 2) ^ d + (-2 : F) • (q 3) ^ d := by
    simp [Fin.sum_univ_four, c4, add_assoc]
  have h2smul : ∀ P : Polynomial F, (-2 : F) • P = - (P + P) := by
    intro P
    have h : (-2 : F) = - (1 + 1) := by ring
    rw [h, neg_smul, add_smul, one_smul]
  have hq3_pow : (q 3) ^ d = 1 := by dsimp [q]; exact one_pow d
  rw [hsum4, hq3_pow, h2smul ((q 0) ^ d), h2smul 1]
  linear_combination hpow_id

end TruthMines.PositiveCharPowering
