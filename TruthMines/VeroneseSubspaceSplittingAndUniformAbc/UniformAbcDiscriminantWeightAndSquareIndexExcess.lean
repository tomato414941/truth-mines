import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.Questions

/-!
# Effective Bounded-Radical Square-Index Excess and Unit Discriminant Weight in Uniform `abc`

This module studies the discriminant term `(1 / [F : ℚ]) * log |discr F|` in uniform number-field
formulations of the `abc` conjecture (Vojta 1987, *Diophantine Approximation and Value Distribution
Theory*, LNM 1239; Elkies 1991; Masser 2002, *"On abc and discriminants"*, *Proc. Amer. Math. Soc.*
130 (2002), 3141–3150; Győry 2008; Alpöge's December 7, 2026 `AbcInequalityFields.lean`,
`https://alpo.ge/statements_only.tar.gz`).

## Relationship to Masser (2002) and Prior Literature

Masser (*Proc. Amer. Math. Soc.* 130 (2002), 3141–3150, Theorem, p. 3144) introduced the
extension-invariant ramified support `S_K(a, b, c) = ∏_v (N 𝔭_v)^{e(𝔭_v / p_v)}` and proved that
for every degree `d ≥ 2`, `λ ≥ 1`, `ν < 1 / (λ d + 1)`, and `C ∈ ℝ`, there exist a degree-`d`
number field `K` and `a + b + c = 0` in `Kˣ` with
`H_K(a, b, c) > C * |discr K| * exp((log |discr K|)^ν / log log |discr K|) * S_K(a, b, c)^λ`.
Two structural features of Masser's construction leave the fixed-radical / nonlinear-radical regime
and effective constructibility open:

1. **Ineffectivity via Faltings's theorem**: Masser's irreducibility step (Masser 2002, §2
   Proposition, pp. 3145–3146) applies Faltings's theorem to curves covering
   `Y^d - d Y + (d - 1) T^d = 0`, so the exceptional rational parameter set is not effectively
   computable.
2. **Unbounded radical `S_K(a, b, c) → ∞`**: Masser's smooth-integer box-principle construction
   (§3, pp. 3147–3149) takes a growing prime smoothness cutoff `y → ∞` as `|discr K| → ∞`, so
   the radical diverges with `|discr K|` and the exponent `ν < 1 / (λ d + 1)` decays to `0` as
   `λ → ∞`. In particular, Masser's family does not remain inside a fixed finite rational prime
   support and does not rule out unit discriminant weight `κ_disc = 1` under superpolynomial or
   arbitrary nonlinear radical penalties `Φ(masserRamifiedLogRadical x)`.

## Main Results of This Module

1. **Masser's Extension-Invariant Ramified Logarithmic Radical (`masserRamifiedLogRadical`,
   `logarithmicRadical_le_masserRamifiedLogRadical`)**:
   Formalizes Masser's ramified logarithmic radical
   `(1 / [K : ℚ]) * ∑_{𝔭 ∈ supp(x)} e(𝔭 / p) * log (N 𝔭)` and proves the dominance inequality
   `logarithmicRadical x ≤ masserRamifiedLogRadical x` (Masser 2002, (1.12)).
2. **Faltings-Free All-Degree Polynomial Family and Exact Double-Root Square-Index Drop
   (`squareIndexAbcPoly`, `irreducible_squareIndexAbcPoly`,
   `exists_squareIndex_bounded_radical_abc_witness`)**:
   For every degree `d ≥ 2` and integer `m ≥ 4 * (d - 1)^(d - 1) + 4`, the monic polynomial
   `P_{d, m}(X) = X (X - d m)^{d - 1} + (-1)^d (d - 1)^{d - 1} ∈ ℤ[X]` is proved irreducible over
   `ℚ` unconditionally and without Faltings's theorem via complex root-product separation. At the
   exact integer center `X = m`, `P'_{d, m}(m) = 0` and
   `P_{d, m}(X) - (-1)^{d - 1} (d - 1)^{d - 1} (m^d - 1) = (X - m)^2 Q_{d, m}(X)` for a monic
   degree-`(d - 2)` polynomial `Q_{d, m} ∈ ℤ[X]`. Consequently, every integer `z ≥ 1` with
   `z^2 ∣ (m^d - 1)` yields the explicit algebraic integer `β = ((θ - m) Q_{d, m}(θ)) / z ∈ 𝓞 F`
   (`β^2 ∈ ℤ[θ]`) and drops the field discriminant unconditionally to
   `z^2 * |discr F| ≤ (d - 1)^{(d - 1)^2} * d^d * (m^d - 1)`.
3. **Effective Bounded-Radical `log log |discr F|` Excess Over Unit Discriminant Weight
   (`exists_effective_bounded_radical_loglog_discriminant_excess`)**:
   Choosing `m = 2^{k_Y}` with `k_Y = k_0(d) * (Nat.lcmUpto Y)^2` forces `q^2 ∣ (2^{d k_Y} - 1)`
   simultaneously for all odd primes `q ≤ Y` by Euler's totient theorem while keeping all active
   places above rational primes dividing `2 d (d - 1)`. Combining Chebyshev's bounds on `θ(Y)` and
   `ψ(Y)` with the unconditional field-uniform sub-exponential `abc` lower bound on `|discr F|`
   (`fieldUniformNumberFieldAbcDiscriminantPolynomial_proved`) produces, for every `d ≥ 2`,
   `D_min ≥ 3`, and `M : ℝ`, a degree-`d` number field `F` with `|discr F| ≥ D_min` and
   `x ∈ F \ {0, 1}` satisfying `masserRamifiedLogRadical x ≤ log (2 d (d - 1))` together with both
   `absoluteLogHeight x - log |discr F| / d ≥ (1 / (20 d)) * log log |discr F|` and `≥ M`.
4. **Refutation of `κ_disc ≤ 1` Under Arbitrary Nonlinear Radical Penalties and Conditional
   Infimum Characterization
   (`not_degree_uniform_abc_le_unit_discriminant_weight_any_ramified_radical_fn`,
   `not_degree_uniform_abc_le_unit_discriminant_weight_any_radical_fn`,
   `not_alpogeSharpAbcInequalityAt_of_nonpos_eps`,
   `admissibleDiscriminantWeights_subset_Ioi_one`,
   `sInf_admissibleDiscriminantWeights_eq_one_of_fieldUniformLinearAbc`)**:
   Unconditionally rules out `absoluteLogHeight x ≤ Φ(masserRamifiedLogRadical x) + κ_disc * (log |discr F| / d)`
   for every `d ≥ 2`, every `κ_disc ≤ 1` (including `κ_disc = 1`), and every arbitrary function
   `Φ : ℝ → ℝ`, refutes `AlpogeSharpAbcInequalityAt d ε C` for all `d ≥ 2` and `ε ≤ 0`, proves
   `admissibleDiscriminantWeights d ⊆ Set.Ioi 1` unconditionally, and proves conditionally on
   `FieldUniformLinearAbcConjecture` that `sInf (admissibleDiscriminantWeights d) = 1`.
-/

set_option autoImplicit false

namespace TruthMines.VeroneseSubspaceSplittingAndUniformAbc

open scoped Classical Finset BigOperators NumberField Matrix Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Section 1: Masser's Extension-Invariant Ramified Logarithmic Radical -/

/-- Degree-uniform `(1 + ε)` number-field `abc` inequality at fixed degree `d`, slope parameter `ε`,
and additive constant `C`, matching `SharpInequalityAt` in Alpöge's `AbcInequalityFields.lean`
(`https://alpo.ge/statements_only.tar.gz`). -/
def AlpogeSharpAbcInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      absoluteLogHeight x ≤
        (1 + ε) * (logarithmicRadical x + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + C

/-- Masser's extension-invariant ramified logarithmic radical
`(1 / [K : ℚ]) * log S_K(x, 1 - x, 1)` (Masser 2002, eq. (1.11); Győry 2008, eq. (3.2)), summing
`e(𝔭 / p) * log N_{K/ℚ}(𝔭)` over all nonzero prime ideals `𝔭` of `𝓞 K` at which `x` or `1 - x`
fails to be a `𝔭`-adic unit, where `p = ringChar (𝓞 K ⧸ 𝔭)` is the underlying rational prime and
`e(𝔭 / p) = -WithZero.log (𝔭.valuation K (p : K))` is the ramification index. -/
noncomputable def masserRamifiedLogRadical {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    if v.valuation K x ≠ 1 ∨ v.valuation K (1 - x) ≠ 1 then
      ((-WithZero.log (v.valuation K (ringChar (𝓞 K ⧸ v.asIdeal) : K)) : ℤ) : ℝ) *
        Real.log (Ideal.absNorm v.asIdeal : ℝ)
    else 0) / (Module.finrank ℚ K : ℝ)

/-- For every nonzero prime ideal `v` of `𝓞 K`, the residue characteristic
`p = ringChar (𝓞 K ⧸ v.asIdeal)` is a rational prime belonging to `v.asIdeal`, and its ramification
index `-WithZero.log (v.valuation K (p : K))` is at least `1`. -/
lemma heightOneSpectrum_ringChar_prime_and_ramification_ge_one
    {K : Type*} [Field K] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    let p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)
    Nat.Prime p ∧ (p : 𝓞 K) ∈ v.asIdeal ∧
      1 ≤ -WithZero.log (v.valuation K (p : K)) := by
  intro p
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hp_mem : (p : 𝓞 K) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact CharP.cast_eq_zero (𝓞 K ⧸ v.asIdeal) p
  have hp_ne_zero : p ≠ 0 := by
    intro h0
    have hN_gt1 : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hN_mem : (Ideal.absNorm v.asIdeal : 𝓞 K) ∈ v.asIdeal :=
      Ideal.absNorm_mem v.asIdeal
    have hN_zero_quot : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hN_mem)
    have hdvd : p ∣ Ideal.absNorm v.asIdeal :=
      (CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) p (Ideal.absNorm v.asIdeal)).mp hN_zero_quot
    rw [h0, zero_dvd_iff] at hdvd
    omega
  have hp_prime : Nat.Prime p := by
    rcases CharP.char_is_prime_or_zero (𝓞 K ⧸ v.asIdeal) p with hp | h0
    · exact hp
    · exact absurd h0 hp_ne_zero
  have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hval_lt1 : v.valuation K (p : K) < 1 := by
    have hp_coe : ((p : 𝓞 K) : K) = (p : K) := by push_cast; rfl
    rw [← hp_coe, v.valuation_of_algebraMap]
    exact (v.intValuation_lt_one_iff_mem (p : 𝓞 K)).mpr hp_mem
  have hval_ne0 : v.valuation K (p : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr hpK_ne
  have hlog_lt0 : WithZero.log (v.valuation K (p : K)) < 0 := by
    rw [← WithZero.exp_log hval_ne0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hval_lt1
    exact hval_lt1
  exact ⟨hp_prime, hp_mem, by omega⟩

/-- Every `FinitePlace v` of `K` satisfies `v (α : K) ≤ 1` for algebraic integers `α ∈ 𝓞 K`,
`v x = (N 𝔭_v)^{WithZero.log (𝔭_v.valuation K x)}` for `x ≠ 0`, and
`(N 𝔭_v : ℝ) ≤ (v x)⁻¹` whenever `x ≠ 0` and `v x < 1`. -/
lemma finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv
    {K : Type*} [Field K] [NumberField K] (v : NumberField.FinitePlace K) :
    (∀ α : 𝓞 K, v (α : K) ≤ 1) ∧
      (∀ {x : K}, x ≠ 0 →
        v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
          (WithZero.log (v.maximalIdeal.valuation K x))) ∧
      (∀ {x : K}, x ≠ 0 → v x < 1 →
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ (v x)⁻¹) := by
  have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by linarith
  have hv_eq :
      ∀ {x : K} (hx : x ≠ 0),
        v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
          (WithZero.log (v.maximalIdeal.valuation K x)) := by
    intro x hx
    conv_lhs => rw [← NumberField.FinitePlace.mk_maximalIdeal v]
    rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hx)]
    push_cast
    rfl
  refine ⟨?_, fun {_} hx => hv_eq hx, ?_⟩
  · intro α
    by_cases hα0 : (α : K) = 0
    · rw [hα0]; simp
    · rw [hv_eq hα0]
      have hval_le1 : v.maximalIdeal.valuation K (α : K) ≤ 1 :=
        v.maximalIdeal.valuation_le_one α
      have hlog_le0 : WithZero.log (v.maximalIdeal.valuation K (α : K)) ≤ 0 := by
        have hne : v.maximalIdeal.valuation K (α : K) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr hα0
        rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_le_exp] at hval_le1
        exact hval_le1
      exact zpow_le_one_of_nonpos₀ hN_gt1.le hlog_le0
  · intro x hx hv_lt1
    rw [hv_eq hx] at hv_lt1 ⊢
    have hlog_lt0 : WithZero.log (v.maximalIdeal.valuation K x) < 0 := by
      by_contra hge
      push Not at hge
      have : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
          (WithZero.log (v.maximalIdeal.valuation K x)) :=
        one_le_zpow₀ hN_gt1.le hge
      linarith
    have hlog_le_neg1 : WithZero.log (v.maximalIdeal.valuation K x) ≤ -1 := by omega
    have hzpow_le :
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
          (WithZero.log (v.maximalIdeal.valuation K x)) ≤
          (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ hN_gt1.le hlog_le_neg1
    have hzpow_pos :
        0 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
          (WithZero.log (v.maximalIdeal.valuation K x)) :=
      zpow_pos hN_pos _
    rw [zpow_neg_one] at hzpow_le
    exact (le_inv_comm₀ hN_pos hzpow_pos).mpr hzpow_le

/-- Expresses `[K : ℚ] * masserRamifiedLogRadical x` for `x ∈ K \ {0, 1}` as the finite sum over
`v ∈ abcFinSupport x hx0 hx1` of `Real.log ((v (ringChar (𝓞 K ⧸ v.maximalIdeal.asIdeal) : K))⁻¹)`. -/
lemma finrank_mul_masserRamifiedLogRadical_eq {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (Module.finrank ℚ K : ℝ) * masserRamifiedLogRadical x =
      ∑ v ∈ abcFinSupport x hx0 hx1,
        Real.log ((v (ringChar (𝓞 K ⧸ v.maximalIdeal.asIdeal) : K))⁻¹) := by
  unfold masserRamifiedLogRadical
  rw [mul_div_cancel₀ _ (finrank_rat_cast_pos K).ne']
  rw [← finsum_comp_equiv (NumberField.FinitePlace.equivHeightOneSpectrum (K := K))]
  have hterm :
      (fun v : NumberField.FinitePlace K =>
        if (NumberField.FinitePlace.equivHeightOneSpectrum v).valuation K x ≠ 1 ∨
            (NumberField.FinitePlace.equivHeightOneSpectrum v).valuation K (1 - x) ≠ 1 then
          ((-WithZero.log ((NumberField.FinitePlace.equivHeightOneSpectrum v).valuation K
              (ringChar (𝓞 K ⧸ (NumberField.FinitePlace.equivHeightOneSpectrum v).asIdeal) : K)) : ℤ) : ℝ) *
            Real.log (Ideal.absNorm (NumberField.FinitePlace.equivHeightOneSpectrum v).asIdeal : ℝ)
        else 0) =
      (fun v : NumberField.FinitePlace K =>
        if v ∈ abcFinSupport x hx0 hx1 then
          Real.log ((v (ringChar (𝓞 K ⧸ v.maximalIdeal.asIdeal) : K))⁻¹)
        else 0) := by
    ext v
    rw [NumberField.FinitePlace.equivHeightOneSpectrum_apply]
    have hiff :
        (v.maximalIdeal.valuation K x ≠ 1 ∨ v.maximalIdeal.valuation K (1 - x) ≠ 1) ↔
          v ∈ abcFinSupport x hx0 hx1 := by
      rw [mem_abcFinSupport_iff hx0 hx1 v, ne_eq, ne_eq,
        heightOneSpectrum_valuation_eq_one_iff v.maximalIdeal x,
        heightOneSpectrum_valuation_eq_one_iff v.maximalIdeal (1 - x),
        NumberField.FinitePlace.mk_maximalIdeal]
    set p : ℕ := ringChar (𝓞 K ⧸ v.maximalIdeal.asIdeal)
    obtain ⟨hp_prime, _, _⟩ := heightOneSpectrum_ringChar_prime_and_ramification_ge_one v.maximalIdeal
    have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hv_p_eq := (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).2.1 hpK_ne
    have hlog_inv :
        Real.log ((v (p : K))⁻¹) =
          ((-WithZero.log (v.maximalIdeal.valuation K (p : K)) : ℤ) : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      rw [hv_p_eq, ← zpow_neg, Real.log_zpow]
    by_cases hv : v ∈ abcFinSupport x hx0 hx1
    · have h1 := hiff.mpr hv
      simp only [hv, h1, ↓reduceIte, hlog_inv]
    · have hnot : ¬ (v.maximalIdeal.valuation K x ≠ 1 ∨ v.maximalIdeal.valuation K (1 - x) ≠ 1) :=
        fun h => hv (hiff.mp h)
      simp only [hv, hnot, ↓reduceIte]
  rw [hterm, finsum_eq_sum_of_support_subset _ (s := abcFinSupport x hx0 hx1)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    simp only [hv, ↓reduceIte]
  · intro v hv
    rw [Function.mem_support] at hv
    by_contra hnot
    have hnot' : v ∉ abcFinSupport x hx0 hx1 := fun hm => hnot (Finset.mem_coe.mpr hm)
    simp only [hnot', ↓reduceIte] at hv
    exact hv rfl

/-- Masser's support comparison `S_K^{Elkies}(a, b, c) ≤ S_K^{Masser}(a, b, c)` (Masser 2002,
left inequality of (1.12)): for every `x ∈ K \ {0, 1}`,
`logarithmicRadical x ≤ masserRamifiedLogRadical x`. -/
theorem logarithmicRadical_le_masserRamifiedLogRadical {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    logarithmicRadical x ≤ masserRamifiedLogRadical x := by
  have hpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  rw [← mul_le_mul_iff_right₀ hpos, finrank_mul_logarithmicRadical_eq hx0 hx1,
    finrank_mul_masserRamifiedLogRadical_eq hx0 hx1]
  refine Finset.sum_le_sum fun v _ => ?_
  set p : ℕ := ringChar (𝓞 K ⧸ v.maximalIdeal.asIdeal)
  obtain ⟨hp_prime, _, hram_ge1⟩ :=
    heightOneSpectrum_ringChar_prime_and_ramification_ge_one v.maximalIdeal
  have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hv_p_eq := (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).2.1 hpK_ne
  rw [hv_p_eq, ← zpow_neg, Real.log_zpow]
  have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlogN_pos : 0 < Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Real.log_pos hN_gt1
  have hram_real : (1 : ℝ) ≤ ((-WithZero.log (v.maximalIdeal.valuation K (p : K)) : ℤ) : ℝ) := by
    exact_mod_cast hram_ge1
  nlinarith

/-! ## Section 2: All-Degree Square-Index Polynomial Family `P_{d, m}(X)` and Faltings-Free Irreducibility -/

/-- The monic degree-`d` polynomial
`P_{d, m}(X) = X (X - d m)^{d - 1} + (-1)^d (d - 1)^{d - 1} ∈ ℤ[X]`.
Its derivative `P'_{d, m}(X) = d (X - m) (X - d m)^{d - 2}` vanishes identically at the integer
point `X = m`, while `P_{d, m}(m) = (-1)^{d - 1} (d - 1)^{d - 1} (m^d - 1)`. -/
noncomputable def squareIndexAbcPoly (d m : ℕ) : ℤ[X] :=
  Polynomial.X * (Polynomial.X - Polynomial.C ((d * m : ℕ) : ℤ)) ^ (d - 1) +
    Polynomial.C ((-1 : ℤ) ^ d * ((d - 1 : ℕ) : ℤ) ^ (d - 1))

lemma monic_and_natDegree_squareIndexAbcPoly {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    (squareIndexAbcPoly d m).Monic ∧ (squareIndexAbcPoly d m).natDegree = d := by
  set A : ℤ := ((d * m : ℕ) : ℤ)
  set c0 : ℤ := (-1 : ℤ) ^ d * ((d - 1 : ℕ) : ℤ) ^ (d - 1)
  set Q : ℤ[X] := Polynomial.X * (Polynomial.X - Polynomial.C A) ^ (d - 1)
  have hQ_monic : Q.Monic :=
    Polynomial.monic_X.mul ((Polynomial.monic_X_sub_C A).pow (d - 1))
  have hQ_deg : Q.natDegree = d := by
    rw [Polynomial.monic_X.natDegree_mul ((Polynomial.monic_X_sub_C A).pow (d - 1)),
      Polynomial.natDegree_X, (Polynomial.monic_X_sub_C A).natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one]
    omega
  have hc_lt : (Polynomial.C c0).degree < Q.degree := by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]
    exact_mod_cast (show 0 < d by omega)
  have hc_nat_lt : (Polynomial.C c0).natDegree < Q.natDegree := by
    rw [Polynomial.natDegree_C, hQ_deg]
    omega
  refine ⟨hQ_monic.add_of_left hc_lt, ?_⟩
  change (Q + Polynomial.C c0).natDegree = d
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hc_nat_lt, hQ_deg]

/-- Exact derivative factorization
`(squareIndexAbcPoly d m).derivative = C d * (X - C m) * (X - C (d * m))^(d - 2)` in `ℤ[X]`. -/
lemma derivative_squareIndexAbcPoly {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    (squareIndexAbcPoly d m).derivative =
      Polynomial.C (d : ℤ) * (Polynomial.X - Polynomial.C (m : ℤ)) *
        (Polynomial.X - Polynomial.C ((d * m : ℕ) : ℤ)) ^ (d - 2) := by
  unfold squareIndexAbcPoly
  rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
    Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
    Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, mul_one]
  have hsub2 : d - 1 - 1 = d - 2 := by omega
  rw [hsub2]
  have hd_sub : d - 1 = (d - 2) + 1 := by omega
  conv_lhs => arg 1; rw [hd_sub, pow_succ]
  have hd1_cast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdm_cast : ((d * m : ℕ) : ℤ) = (d : ℤ) * (m : ℤ) := by push_cast; rfl
  rw [hd1_cast, hdm_cast]
  simp only [map_sub, map_mul, map_one]
  ring

/-- Exact integer double-root Taylor decomposition at `X = m`:
`squareIndexAbcPoly d m - C ((-1)^{d - 1} (d - 1)^{d - 1} (m^d - 1)) = (X - C m)^2 * Q`
for a monic polynomial `Q ∈ ℤ[X]` of degree `d - 2`. -/
lemma squareIndexAbcPoly_taylor_double_root {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ Q : ℤ[X],
      Q.Monic ∧ Q.natDegree = d - 2 ∧
        squareIndexAbcPoly d m -
            Polynomial.C ((-1 : ℤ) ^ (d - 1) * ((d - 1 : ℕ) : ℤ) ^ (d - 1) *
              ((m : ℤ) ^ d - 1)) =
          (Polynomial.X - Polynomial.C (m : ℤ)) ^ 2 * Q := by
  set val_m : ℤ := (-1 : ℤ) ^ (d - 1) * ((d - 1 : ℕ) : ℤ) ^ (d - 1) * ((m : ℤ) ^ d - 1)
  set H : ℤ[X] := squareIndexAbcPoly d m - Polynomial.C val_m
  have hP_eval_m : (squareIndexAbcPoly d m).eval (m : ℤ) = val_m := by
    unfold squareIndexAbcPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hdm : ((d * m : ℕ) : ℤ) = (d : ℤ) * (m : ℤ) := by push_cast; rfl
    have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub : (m : ℤ) - ((d * m : ℕ) : ℤ) = (-1 : ℤ) * ((d - 1 : ℕ) : ℤ) * (m : ℤ) := by
      rw [hdm, hd1]; ring
    rw [hsub, mul_pow, mul_pow]
    have hm_pow : (m : ℤ) * ((m : ℤ) ^ (d - 1)) = (m : ℤ) ^ d := by
      rw [← pow_succ']
      congr 1; omega
    have hneg_d : (-1 : ℤ) ^ d = -((-1 : ℤ) ^ (d - 1)) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      ring
    dsimp only [val_m]
    rw [hneg_d]
    calc
      (m : ℤ) * (((-1 : ℤ) ^ (d - 1) * ((d - 1 : ℕ) : ℤ) ^ (d - 1)) * (m : ℤ) ^ (d - 1)) +
          -((-1 : ℤ) ^ (d - 1)) * ((d - 1 : ℕ) : ℤ) ^ (d - 1)
        = (-1 : ℤ) ^ (d - 1) * ((d - 1 : ℕ) : ℤ) ^ (d - 1) * ((m : ℤ) * (m : ℤ) ^ (d - 1)) -
            (-1 : ℤ) ^ (d - 1) * ((d - 1 : ℕ) : ℤ) ^ (d - 1) := by ring
      _ = (-1 : ℤ) ^ (d - 1) * ((d - 1 : ℕ) : ℤ) ^ (d - 1) * ((m : ℤ) ^ d - 1) := by
          rw [hm_pow]; ring
  have hH_root : H.IsRoot (m : ℤ) := by
    change (squareIndexAbcPoly d m - Polynomial.C val_m).eval (m : ℤ) = 0
    rw [Polynomial.eval_sub, Polynomial.eval_C, hP_eval_m, sub_self]
  obtain ⟨H₁, hH₁⟩ := Polynomial.dvd_iff_isRoot.mpr hH_root
  have hH_deriv_m : H.derivative.eval (m : ℤ) = 0 := by
    have hdH : H.derivative = (squareIndexAbcPoly d m).derivative := by
      dsimp only [H]
      rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero]
    rw [hdH, derivative_squareIndexAbcPoly hd m]
    simp
  have hH₁_root : H₁.IsRoot (m : ℤ) := by
    have hd_prod :
        H.derivative = H₁ + (Polynomial.X - Polynomial.C (m : ℤ)) * H₁.derivative := by
      rw [hH₁, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    have hev := congr_arg (Polynomial.eval (m : ℤ)) hd_prod
    rw [hH_deriv_m] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
    exact hev.symm
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hH₁_root
  have hH_eq : H = (Polynomial.X - Polynomial.C (m : ℤ)) ^ 2 * Q := by
    rw [hH₁, hQ, sq, mul_assoc]
  obtain ⟨hP_monic, hP_deg⟩ := monic_and_natDegree_squareIndexAbcPoly hd m
  have hc_lt : (Polynomial.C val_m).degree < (squareIndexAbcPoly d m).degree := by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]
    exact_mod_cast (show 0 < d by omega)
  have hc_nat_lt : (Polynomial.C val_m).natDegree < (squareIndexAbcPoly d m).natDegree := by
    rw [Polynomial.natDegree_C, hP_deg]; omega
  have hH_monic : H.Monic := hP_monic.sub_of_left hc_lt
  have hH_deg : H.natDegree = d := by
    dsimp only [H]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hc_nat_lt, hP_deg]
  have hsq_monic : ((Polynomial.X - Polynomial.C (m : ℤ)) ^ 2).Monic :=
    (Polynomial.monic_X_sub_C (m : ℤ)).pow 2
  have hsq_deg : ((Polynomial.X - Polynomial.C (m : ℤ)) ^ 2).natDegree = 2 := by
    rw [(Polynomial.monic_X_sub_C (m : ℤ)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hQ_monic : Q.Monic := by
    have hlc : ((Polynomial.X - Polynomial.C (m : ℤ)) ^ 2 * Q).leadingCoeff = 1 := by
      rw [← hH_eq]; exact hH_monic.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, hsq_monic.leadingCoeff, one_mul] at hlc
    exact hlc
  have hQ_deg : Q.natDegree = d - 2 := by
    have hdeg_mul :
        ((Polynomial.X - Polynomial.C (m : ℤ)) ^ 2 * Q).natDegree =
          ((Polynomial.X - Polynomial.C (m : ℤ)) ^ 2).natDegree + Q.natDegree :=
      Polynomial.natDegree_mul hsq_monic.ne_zero hQ_monic.ne_zero
    rw [← hH_eq, hH_deg, hsq_deg] at hdeg_mul
    omega
  exact ⟨Q, hQ_monic, hQ_deg, hH_eq⟩

private lemma exists_mem_multiset_norm_le_bound {M : Multiset ℂ} (hM : M ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) (hprod : ‖M.prod‖ ≤ R) :
    ∃ ζ ∈ M, ‖ζ‖ ≤ R := by
  by_contra hnot
  push Not at hnot
  have hgt : R < ‖M.prod‖ := by
    clear hprod
    revert hM hnot
    induction M using Multiset.induction_on with
    | empty =>
      intro hM; exact absurd rfl hM
    | @cons a s ih =>
      intro _ hall
      have ha : R < ‖a‖ := hall a (Multiset.mem_cons_self a s)
      rw [Multiset.prod_cons, norm_mul]
      by_cases hs : s = 0
      · subst hs; simpa using ha
      · have hs_gt : R < ‖s.prod‖ :=
          ih hs (fun z hz => hall z (Multiset.mem_cons_of_mem hz))
        nlinarith
  linarith

/-- **Unconditional Faltings-Free Irreducibility of `squareIndexAbcPoly d m` Over `ℚ`**:
For every degree `d ≥ 2` and every `m ≥ 4 * (d - 1)^(d - 1) + 4`, the monic polynomial
`P_{d, m}(X) = X (X - d m)^{d - 1} + (-1)^d (d - 1)^{d - 1}` is irreducible over `ℚ`. -/
theorem irreducible_squareIndexAbcPoly {d m : ℕ} (hd : 2 ≤ d)
    (hm : 4 * (d - 1) ^ (d - 1) + 4 ≤ m) :
    Irreducible ((squareIndexAbcPoly d m).map (Int.castRingHom ℚ)) := by
  obtain ⟨hmonic, hdeg⟩ := monic_and_natDegree_squareIndexAbcPoly hd m
  rw [← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive]
  set R_nat : ℕ := (d - 1) ^ (d - 1)
  have hR_pos : 1 ≤ R_nat := Nat.one_le_pow (d - 1) (d - 1) (by omega)
  set R : ℝ := (R_nat : ℝ)
  have hR_ge1 : (1 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast hR_pos
  set A_nat : ℕ := d * m
  set A : ℝ := (A_nat : ℝ)
  have hm_real : 4 * R + 4 ≤ (m : ℝ) := by
    dsimp only [R, R_nat]
    exact_mod_cast hm
  have hd_ge2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hA_eq_dm : A = (d : ℝ) * (m : ℝ) := by
    dsimp only [A, A_nat]; push_cast; rfl
  have hA_gt_dR : (d : ℝ) * R + 4 ≤ A := by
    rw [hA_eq_dm]
    have h1 : (d : ℝ) * (4 * R + 4) ≤ (d : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm_real (by linarith)
    have h2 : (2 : ℝ) * 4 ≤ (d : ℝ) * 4 :=
      mul_le_mul_of_nonneg_right hd_ge2_real (by norm_num)
    have h3 : (0 : ℝ) ≤ (d : ℝ) * R := mul_nonneg (by linarith) (by linarith)
    linarith
  set P : ℤ[X] := squareIndexAbcPoly d m
  have hP_ne : P ≠ 0 := hmonic.ne_zero
  have hP_not_unit : ¬ IsUnit P := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hP_not_unit, ?_⟩
  intro G H hGH
  by_contra hnot_or
  push Not at hnot_or
  rcases hnot_or with ⟨hG_nu, hH_nu⟩
  have hG_ne : G ≠ 0 := by intro h0; apply hP_ne; rw [hGH, h0, zero_mul]
  have hH_ne : H ≠ 0 := by intro h0; apply hP_ne; rw [hGH, h0, mul_zero]
  have hlead_mul : G.leadingCoeff * H.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hGH, hmonic.leadingCoeff]
  have hG_lead_abs : G.leadingCoeff.natAbs = 1 := by
    have hmul_abs := congr_arg Int.natAbs hlead_mul
    rw [Int.natAbs_mul] at hmul_abs
    exact Nat.eq_one_of_mul_eq_one_right hmul_abs
  have hH_lead_abs : H.leadingCoeff.natAbs = 1 := by
    have hmul_abs := congr_arg Int.natAbs hlead_mul
    rw [Int.natAbs_mul] at hmul_abs
    exact Nat.eq_one_of_mul_eq_one_left hmul_abs
  have hdeg_pos_of_nu :
      ∀ {Q : ℤ[X]}, Q ≠ 0 → ¬ IsUnit Q → Q.leadingCoeff.natAbs = 1 → 1 ≤ Q.natDegree := by
    intro Q _ hQ_nu hQ_abs
    by_contra hlt
    have h0 : Q.natDegree = 0 := by omega
    have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc_abs : (Q.coeff 0).natAbs = 1 := by
      simpa [Polynomial.leadingCoeff, h0] using hQ_abs
    have hc_unit : IsUnit (Q.coeff 0) := Int.isUnit_iff_natAbs_eq.mpr hc_abs
    exact hQ_nu (hQC ▸ hc_unit.map Polynomial.C)
  have hG_deg_pos : 1 ≤ G.natDegree := hdeg_pos_of_nu hG_ne hG_nu hG_lead_abs
  have hH_deg_pos : 1 ≤ H.natDegree := hdeg_pos_of_nu hH_ne hH_nu hH_lead_abs
  have hP0_abs : (P.coeff 0).natAbs = R_nat := by
    dsimp only [P, squareIndexAbcPoly]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero,
      Polynomial.coeff_X_zero, zero_mul, zero_add, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hGH0_abs : (G.coeff 0).natAbs * (H.coeff 0).natAbs = R_nat := by
    rw [← Int.natAbs_mul, ← Polynomial.mul_coeff_zero, ← hGH, hP0_abs]
  have hG0_le : (G.coeff 0).natAbs ≤ R_nat := by
    have hH0_pos : 0 < (H.coeff 0).natAbs := by
      by_contra h0
      have hz : (H.coeff 0).natAbs = 0 := by omega
      rw [hz, mul_zero] at hGH0_abs
      omega
    rw [← hGH0_abs]
    exact Nat.le_mul_of_pos_right _ hH0_pos
  have hH0_le : (H.coeff 0).natAbs ≤ R_nat := by
    have hG0_pos : 0 < (G.coeff 0).natAbs := by
      by_contra h0
      have hz : (G.coeff 0).natAbs = 0 := by omega
      rw [hz, zero_mul] at hGH0_abs
      omega
    rw [← hGH0_abs]
    exact Nat.le_mul_of_pos_left _ hG0_pos
  have hexists_small_root :
      ∀ {Q : ℤ[X]}, 1 ≤ Q.natDegree → Q.leadingCoeff.natAbs = 1 → (Q.coeff 0).natAbs ≤ R_nat →
        ∃ ζ ∈ (Q.map (Int.castRingHom ℂ)).roots, ‖ζ‖ ≤ R := by
    intro Q hQ_deg hQ_lead hQ_c0
    set Q_C : ℂ[X] := Q.map (Int.castRingHom ℂ)
    have hQC_deg : Q_C.natDegree = Q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
    have hQC_sp : Q_C.Splits := IsAlgClosed.splits Q_C
    have hroots_card : Q_C.roots.card = Q.natDegree := by
      rw [← hQC_sp.natDegree_eq_card_roots, hQC_deg]
    have hroots_ne : Q_C.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hroots_card
      omega
    have hprod_eq := hQC_sp.coeff_zero_eq_leadingCoeff_mul_prod_roots
    have hc0_norm : ‖Q_C.coeff 0‖ ≤ R := by
      dsimp only [Q_C, R]
      rw [Polynomial.coeff_map]
      change ‖(Q.coeff 0 : ℂ)‖ ≤ (R_nat : ℝ)
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hQ_c0
    have hlead_norm : ‖Q_C.leadingCoeff‖ = 1 := by
      have hlc : Q_C.leadingCoeff = (Q.leadingCoeff : ℂ) := by
        dsimp only [Q_C, Polynomial.leadingCoeff]
        rw [hQC_deg, Polynomial.coeff_map]
        rfl
      rw [hlc, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, hQ_lead]
      norm_num
    have hprod_norm : ‖Q_C.roots.prod‖ ≤ R := by
      have hn := congr_arg (‖·‖) hprod_eq
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hlead_norm] at hn
      linarith
    exact exists_mem_multiset_norm_le_bound hroots_ne hR_ge1 hprod_norm
  obtain ⟨ζ₁, hζ₁_mem, hζ₁_le⟩ := hexists_small_root hG_deg_pos hG_lead_abs hG0_le
  obtain ⟨ζ₂, hζ₂_mem, hζ₂_le⟩ := hexists_small_root hH_deg_pos hH_lead_abs hH0_le
  set P_C : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPC_ne : P_C ≠ 0 := (hmonic.map (Int.castRingHom ℂ)).ne_zero
  have hroots_add :
      P_C.roots = (G.map (Int.castRingHom ℂ)).roots + (H.map (Int.castRingHom ℂ)).roots := by
    have hmap_mul : P_C = G.map (Int.castRingHom ℂ) * H.map (Int.castRingHom ℂ) := by
      dsimp only [P_C]
      rw [hGH, Polynomial.map_mul]
    rw [hmap_mul]
    exact Polynomial.roots_mul (hmap_mul ▸ hPC_ne)
  by_cases hEq : ζ₁ = ζ₂
  · subst hEq
    have hcount2 : 2 ≤ P_C.rootMultiplicity ζ₁ := by
      rw [← Polynomial.count_roots, hroots_add, Multiset.count_add]
      have h1 : 1 ≤ Multiset.count ζ₁ (G.map (Int.castRingHom ℂ)).roots :=
        Multiset.one_le_count_iff_mem.mpr hζ₁_mem
      have h2 : 1 ≤ Multiset.count ζ₁ (H.map (Int.castRingHom ℂ)).roots :=
        Multiset.one_le_count_iff_mem.mpr hζ₂_mem
      omega
    have hdvd2 : (Polynomial.X - Polynomial.C ζ₁) ^ 2 ∣ P_C :=
      (pow_dvd_pow _ hcount2).trans (Polynomial.pow_rootMultiplicity_dvd P_C ζ₁)
    have hderiv0 : P_C.derivative.eval ζ₁ = 0 := by
      rcases hdvd2 with ⟨S, hS⟩
      rw [hS, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
      simp
    have hderiv_map :
        P_C.derivative.eval ζ₁ =
          (d : ℂ) * (ζ₁ - (m : ℂ)) * (ζ₁ - (A_nat : ℂ)) ^ (d - 2) := by
      have hdP := congr_arg (Polynomial.map (Int.castRingHom ℂ)) (derivative_squareIndexAbcPoly hd m)
      rw [← Polynomial.derivative_map] at hdP
      change (P.map (Int.castRingHom ℂ)).derivative.eval ζ₁ = _
      rw [hdP]
      have hAc : ((d * m : ℕ) : ℂ) = (A_nat : ℂ) := rfl
      simp [ ← hAc ]
    rw [hderiv_map] at hderiv0
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hζm_ne : ζ₁ - (m : ℂ) ≠ 0 := by
      intro h0
      have heqm : ζ₁ = (m : ℂ) := sub_eq_zero.mp h0
      have hnm : ‖(m : ℂ)‖ = ‖ζ₁‖ := by rw [heqm]
      rw [Complex.norm_natCast] at hnm
      linarith
    have hζA_ne : ζ₁ - (A_nat : ℂ) ≠ 0 := by
      intro h0
      have heqA : ζ₁ = (A_nat : ℂ) := sub_eq_zero.mp h0
      have hnA : ‖(A_nat : ℂ)‖ = ‖ζ₁‖ := by rw [heqA]
      rw [Complex.norm_natCast] at hnA
      change A = ‖ζ₁‖ at hnA
      have h2R : 2 * R ≤ (d : ℝ) * R :=
        mul_le_mul_of_nonneg_right hd_ge2_real (by linarith)
      linarith
    exact mul_ne_zero (mul_ne_zero hd_ne hζm_ne) (pow_ne_zero _ hζA_ne) hderiv0
  · have hPC_eq :
        P_C = Polynomial.X * (Polynomial.X - Polynomial.C (A_nat : ℂ)) ^ (d - 1) +
          Polynomial.C ((-1 : ℂ) ^ d * (R_nat : ℂ)) := by
      dsimp only [P_C, P, squareIndexAbcPoly, A_nat, R_nat]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
    have hζ₁_root : P_C.eval ζ₁ = 0 := by
      have hmem : ζ₁ ∈ P_C.roots := by
        rw [hroots_add]; exact Multiset.mem_add.mpr (Or.inl hζ₁_mem)
      exact (Polynomial.mem_roots hPC_ne).mp hmem
    have hζ₂_root : P_C.eval ζ₂ = 0 := by
      have hmem : ζ₂ ∈ P_C.roots := by
        rw [hroots_add]; exact Multiset.mem_add.mpr (Or.inr hζ₂_mem)
      exact (Polynomial.mem_roots hPC_ne).mp hmem
    have heq₁ : ζ₁ * (ζ₁ - (A_nat : ℂ)) ^ (d - 1) = -((-1 : ℂ) ^ d * (R_nat : ℂ)) := by
      rw [hPC_eq] at hζ₁_root
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hζ₁_root
      exact eq_neg_of_add_eq_zero_left hζ₁_root
    have heq₂ : ζ₂ * (ζ₂ - (A_nat : ℂ)) ^ (d - 1) = -((-1 : ℂ) ^ d * (R_nat : ℂ)) := by
      rw [hPC_eq] at hζ₂_root
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hζ₂_root
      exact eq_neg_of_add_eq_zero_left hζ₂_root
    have hlow₁ : A - R ≤ ‖ζ₁ - (A_nat : ℂ)‖ := by
      have htri : ‖(A_nat : ℂ)‖ ≤ ‖ζ₁ - (A_nat : ℂ)‖ + ‖ζ₁‖ := by
        have : (A_nat : ℂ) = -(ζ₁ - (A_nat : ℂ)) + ζ₁ := by ring
        conv_lhs => rw [this]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      rw [Complex.norm_natCast] at htri
      dsimp only [A]
      linarith
    have hlow₂ : A - R ≤ ‖ζ₂ - (A_nat : ℂ)‖ := by
      have htri : ‖(A_nat : ℂ)‖ ≤ ‖ζ₂ - (A_nat : ℂ)‖ + ‖ζ₂‖ := by
        have : (A_nat : ℂ) = -(ζ₂ - (A_nat : ℂ)) + ζ₂ := by ring
        conv_lhs => rw [this]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      rw [Complex.norm_natCast] at htri
      dsimp only [A]
      linarith
    have hup₁ : ‖ζ₁ - (A_nat : ℂ)‖ ≤ A + R := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast]; dsimp only [A]; linarith
    have hup₂ : ‖ζ₂ - (A_nat : ℂ)‖ ≤ A + R := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast]; dsimp only [A]; linarith
    have h2R_le_dR : 2 * R ≤ (d : ℝ) * R :=
      mul_le_mul_of_nonneg_right hd_ge2_real (by linarith)
    have hAR_pos : 0 < A - R := by linarith
    have hApR_pos : 0 < A + R := by linarith
    have hζ₂_small : ‖ζ₂‖ * (A - R) ^ (d - 1) ≤ R := by
      have hn := congr_arg (‖·‖) heq₂
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast] at hn
      calc
        ‖ζ₂‖ * (A - R) ^ (d - 1)
          ≤ ‖ζ₂‖ * ‖ζ₂ - (A_nat : ℂ)‖ ^ (d - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hAR_pos.le hlow₂ _) (norm_nonneg _)
        _ = R := hn
    have hgeom :
        (ζ₁ - (A_nat : ℂ)) ^ (d - 1) - (ζ₂ - (A_nat : ℂ)) ^ (d - 1) =
          (ζ₁ - ζ₂) *
            ∑ j ∈ Finset.range (d - 1),
              (ζ₁ - (A_nat : ℂ)) ^ j * (ζ₂ - (A_nat : ℂ)) ^ (d - 1 - 1 - j) := by
      have h := geom_sum₂_mul (ζ₁ - (A_nat : ℂ)) (ζ₂ - (A_nat : ℂ)) (d - 1)
      have hsub : (ζ₁ - (A_nat : ℂ)) - (ζ₂ - (A_nat : ℂ)) = ζ₁ - ζ₂ := by ring
      rw [hsub, mul_comm] at h
      exact h.symm
    have hdiff_id :
        (ζ₁ - (A_nat : ℂ)) ^ (d - 1) =
          -ζ₂ * ∑ j ∈ Finset.range (d - 1),
            (ζ₁ - (A_nat : ℂ)) ^ j * (ζ₂ - (A_nat : ℂ)) ^ (d - 1 - 1 - j) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hEq)
      have h0 : ζ₁ * (ζ₁ - (A_nat : ℂ)) ^ (d - 1) - ζ₂ * (ζ₂ - (A_nat : ℂ)) ^ (d - 1) = 0 := by
        rw [heq₁, heq₂, sub_self]
      calc
        (ζ₁ - ζ₂) * (ζ₁ - (A_nat : ℂ)) ^ (d - 1)
          = (ζ₁ * (ζ₁ - (A_nat : ℂ)) ^ (d - 1) - ζ₂ * (ζ₂ - (A_nat : ℂ)) ^ (d - 1)) -
              ζ₂ * ((ζ₁ - (A_nat : ℂ)) ^ (d - 1) - (ζ₂ - (A_nat : ℂ)) ^ (d - 1)) := by ring
        _ = -ζ₂ * ((ζ₁ - (A_nat : ℂ)) ^ (d - 1) - (ζ₂ - (A_nat : ℂ)) ^ (d - 1)) := by
            rw [h0]; ring
        _ = (ζ₁ - ζ₂) * (-ζ₂ * ∑ j ∈ Finset.range (d - 1),
              (ζ₁ - (A_nat : ℂ)) ^ j * (ζ₂ - (A_nat : ℂ)) ^ (d - 1 - 1 - j)) := by
            rw [hgeom]; ring
    have hsum_norm :
        ‖∑ j ∈ Finset.range (d - 1),
          (ζ₁ - (A_nat : ℂ)) ^ j * (ζ₂ - (A_nat : ℂ)) ^ (d - 1 - 1 - j)‖ ≤
          ((d - 1 : ℕ) : ℝ) * (A + R) ^ (d - 2) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ j ∈ Finset.range (d - 1),
            ‖(ζ₁ - (A_nat : ℂ)) ^ j * (ζ₂ - (A_nat : ℂ)) ^ (d - 1 - 1 - j)‖
          ≤ ∑ _j ∈ Finset.range (d - 1), (A + R) ^ (d - 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < d - 1 := Finset.mem_range.mp hj
            rw [norm_mul, norm_pow, norm_pow]
            calc
              ‖ζ₁ - (A_nat : ℂ)‖ ^ j * ‖ζ₂ - (A_nat : ℂ)‖ ^ (d - 1 - 1 - j)
                ≤ (A + R) ^ j * (A + R) ^ (d - 1 - 1 - j) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hup₁ _)
                    (pow_le_pow_left₀ (norm_nonneg _) hup₂ _)
                    (norm_nonneg _ |> fun h => pow_nonneg h _) (pow_nonneg hApR_pos.le _)
              _ = (A + R) ^ (d - 2) := by
                  rw [← pow_add]; congr 1; omega
        _ = ((d - 1 : ℕ) : ℝ) * (A + R) ^ (d - 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hd1_nn : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlhs_le :
        (A - R) ^ (2 * (d - 1)) ≤
          R * (((d - 1 : ℕ) : ℝ) * (A + R) ^ (d - 2)) := by
      have hn := congr_arg (‖·‖) hdiff_id
      rw [norm_pow, norm_mul, norm_neg] at hn
      have h1 : (A - R) ^ (d - 1) ≤ ‖ζ₂‖ * (((d - 1 : ℕ) : ℝ) * (A + R) ^ (d - 2)) := by
        calc
          (A - R) ^ (d - 1) ≤ ‖ζ₁ - (A_nat : ℂ)‖ ^ (d - 1) :=
            pow_le_pow_left₀ hAR_pos.le hlow₁ _
          _ = ‖ζ₂‖ * ‖∑ j ∈ Finset.range (d - 1),
                (ζ₁ - (A_nat : ℂ)) ^ j * (ζ₂ - (A_nat : ℂ)) ^ (d - 1 - 1 - j)‖ := hn
          _ ≤ ‖ζ₂‖ * (((d - 1 : ℕ) : ℝ) * (A + R) ^ (d - 2)) :=
            mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hAR_pos.le (d - 1))
      calc
        (A - R) ^ (2 * (d - 1))
          = (A - R) ^ (d - 1) * (A - R) ^ (d - 1) := by rw [two_mul, pow_add]
        _ ≤ (A - R) ^ (d - 1) *
              (‖ζ₂‖ * (((d - 1 : ℕ) : ℝ) * (A + R) ^ (d - 2))) := hmul
        _ = (‖ζ₂‖ * (A - R) ^ (d - 1)) *
              (((d - 1 : ℕ) : ℝ) * (A + R) ^ (d - 2)) := by ring
        _ ≤ R * (((d - 1 : ℕ) : ℝ) * (A + R) ^ (d - 2)) :=
            mul_le_mul_of_nonneg_right hζ₂_small (mul_nonneg hd1_nn (pow_nonneg hApR_pos.le _))
    have hAR_ge3 : 3 * R + 4 ≤ A - R := by
      have : (2 : ℝ) * (4 * R + 4) ≤ (d : ℝ) * (m : ℝ) :=
        mul_le_mul hd_ge2_real hm_real (by linarith) (by linarith)
      linarith
    have hAR_sq : A + R ≤ (A - R) ^ 2 := by
      have h1 : A + R = (A - R) + 2 * R := by ring
      have h2 : (3 : ℝ) ≤ A - R := by linarith
      have h3 : (A - R) + 2 * R ≤ (A - R) + (A - R) := by linarith
      have h4 : (A - R) + (A - R) ≤ (A - R) * (A - R) := by
        have : 0 ≤ ((A - R) - 2) * (A - R) := mul_nonneg (by linarith) (by linarith)
        linarith
      linarith [sq (A - R)]
    have hRd_lt : R * ((d - 1 : ℕ) : ℝ) < (A - R) ^ 2 := by
      have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h1 : R * ((d - 1 : ℕ) : ℝ) < A - R := by
        rw [hd1_eq]
        linarith
      have h2 : A - R ≤ (A - R) ^ 2 := by
        have : 1 ≤ A - R := by linarith
        have : 0 ≤ ((A - R) - 1) * (A - R) := mul_nonneg (by linarith) (by linarith)
        linarith [sq (A - R)]
      exact h1.trans_le h2
    have hrhs_lt :
        R * (((d - 1 : ℕ) : ℝ) * (A + R) ^ (d - 2)) < (A - R) ^ (2 * (d - 1)) := by
      have hpow_pos : 0 < (A + R) ^ (d - 2) := pow_pos hApR_pos (d - 2)
      calc
        R * (((d - 1 : ℕ) : ℝ) * (A + R) ^ (d - 2))
          = (R * ((d - 1 : ℕ) : ℝ)) * (A + R) ^ (d - 2) := by ring
        _ < (A - R) ^ 2 * (A + R) ^ (d - 2) :=
            mul_lt_mul_of_pos_right hRd_lt hpow_pos
        _ ≤ (A - R) ^ 2 * ((A - R) ^ 2) ^ (d - 2) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hApR_pos.le hAR_sq (d - 2)) (sq_nonneg _)
        _ = (A - R) ^ (2 * (d - 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1; omega
    linarith

/-! ## Section 3: Explicit Square-Index Discriminant Drop on Bounded-Radical Number-Field Witnesses -/

/-- Product-formula evaluation on any positive natural number `N > 0` in an algebraic number field
`K`: `(∏ᶠ v : FinitePlace K, v (N : K)) = ((N : ℝ) ^ [K : ℚ])⁻¹` and
`(∏ᶠ v : FinitePlace K, (v (N : K))⁻¹) = (N : ℝ) ^ [K : ℚ]`. -/
lemma finprod_finitePlace_natCast_eq_and_inv {K : Type*} [Field K] [NumberField K]
    {N : ℕ} (hN : 0 < N) :
    (∏ᶠ v : NumberField.FinitePlace K, v (N : K)) =
        ((N : ℝ) ^ (Module.finrank ℚ K))⁻¹ ∧
      (∏ᶠ v : NumberField.FinitePlace K, (v (N : K))⁻¹) =
        (N : ℝ) ^ (Module.finrank ℚ K) ∧
      (fun v : NumberField.FinitePlace K => (v (N : K))⁻¹).HasFiniteMulSupport := by
  have hNK_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hp := NumberField.prod_abs_eq_one hNK_ne
  have hinf :
      (∏ w : NumberField.InfinitePlace K, w (N : K) ^ w.mult) =
        (N : ℝ) ^ (Module.finrank ℚ K) := by
    have hw : ∀ w : NumberField.InfinitePlace K, w (N : K) = (N : ℝ) := by
      intro w
      rw [← NumberField.InfinitePlace.norm_embedding_eq w (N : K), map_natCast,
        Complex.norm_natCast]
    simp_rw [hw]
    rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
  rw [hinf] at hp
  have hprod :
      (∏ᶠ v : NumberField.FinitePlace K, v (N : K)) =
        ((N : ℝ) ^ (Module.finrank ℚ K))⁻¹ :=
    eq_inv_of_mul_eq_one_right hp
  have hsupp_inv :
      (fun v : NumberField.FinitePlace K => (v (N : K))⁻¹).HasFiniteMulSupport := by
    refine Set.Finite.subset (NumberField.FinitePlace.hasFiniteMulSupport hNK_ne) fun v hv => ?_
    rw [Function.mem_mulSupport] at hv ⊢
    intro h1; apply hv; rw [h1, inv_one]
  have hmul_fin :
      (∏ᶠ v : NumberField.FinitePlace K, v (N : K)) *
        (∏ᶠ v : NumberField.FinitePlace K, (v (N : K))⁻¹) = 1 := by
    rw [← finprod_mul_distrib (NumberField.FinitePlace.hasFiniteMulSupport hNK_ne) hsupp_inv]
    convert finprod_one with v
    exact mul_inv_cancel₀ (show 0 < v (N : K) from v.val.pos hNK_ne).ne'
  rw [hprod] at hmul_fin
  have hNd_ne : (N : ℝ) ^ (Module.finrank ℚ K) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
  have hprod_inv :
      (∏ᶠ v : NumberField.FinitePlace K, (v (N : K))⁻¹) =
        (N : ℝ) ^ (Module.finrank ℚ K) := by
    have := (inv_mul_eq_one₀ hNd_ne).mp hmul_fin
    exact this.symm
  exact ⟨hprod, hprod_inv, hsupp_inv⟩

/-- **Explicit Square-Index Discriminant-Drop Witness Theorem**:
For every degree `d ≥ 2`, every dyadic exponent `k ≥ 1` with `4 * (d - 1)^(d - 1) + 4 ≤ 2 ^ k`,
and every integer `z ≥ 1` satisfying `z ^ 2 ∣ (2 ^ (d * k) - 1)`, there exist an algebraic number
field `F : Type` (`[Field F] [NumberField F]`) of degree `[F : ℚ] = d` and an element
`x ∈ F \ {0, 1}` satisfying simultaneously:
1. `logarithmicRadical x ≤ masserRamifiedLogRadical x` and
   `masserRamifiedLogRadical x ≤ Real.log (2 * (d : ℝ) * ((d : ℝ) - 1))`,
2. `(k : ℝ) * Real.log 2 - ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) ≤ absoluteLogHeight x`, and
3. `(z : ℝ) ^ 2 * |(NumberField.discr F : ℝ)| ≤ (2 * (d : ℝ) ^ d * (2 : ℝ) ^ k) ^ d`
   (so `Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) ≤ (k : ℝ) * Real.log 2 + Real.log (2 * (d : ℝ) ^ d) - (2 / (d : ℝ)) * Real.log (z : ℝ)`). -/
theorem exists_squareIndex_bounded_radical_abc_witness
    {d k z : ℕ} (hd : 2 ≤ d) (hk_pos : 1 ≤ k)
    (hm : 4 * (d - 1) ^ (d - 1) + 4 ≤ 2 ^ k)
    (hz_pos : 1 ≤ z) (hz_dvd : z ^ 2 ∣ (2 ^ (d * k) - 1)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (x : F),
      Module.finrank ℚ F = d ∧
      x ≠ 0 ∧ x ≠ 1 ∧
      logarithmicRadical x ≤ masserRamifiedLogRadical x ∧
      masserRamifiedLogRadical x ≤ Real.log (2 * (d : ℝ) * ((d : ℝ) - 1)) ∧
      (k : ℝ) * Real.log 2 - ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) ≤ absoluteLogHeight x ∧
      (z : ℝ) ^ 2 * |(NumberField.discr F : ℝ)| ≤
        (2 * (d : ℝ) ^ d * (2 : ℝ) ^ k) ^ d := by
  set m : ℕ := 2 ^ k
  have hm_pos : 0 < m := Nat.pow_pos (by decide)
  set P : ℤ[X] := squareIndexAbcPoly d m
  obtain ⟨hP_monic, hP_deg⟩ := monic_and_natDegree_squareIndexAbcPoly hd m
  have hP_irr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    irreducible_squareIndexAbcPoly hd hm
  set f_Q : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hf_Q_monic : f_Q.Monic := hP_monic.map (Int.castRingHom ℚ)
  have hf_Q_deg : f_Q.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
  have : Fact (Irreducible f_Q) := ⟨hP_irr⟩
  let F : Type := AdjoinRoot f_Q
  let pb := AdjoinRoot.powerBasis hP_irr.ne_zero
  have : FiniteDimensional ℚ F := pb.finite
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have : NumberField F :=
    { to_charZero := inferInstance
      to_finiteDimensional := inferInstance }
  have hfinrank : Module.finrank ℚ F = d := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_Q_deg]
  have hpb_dim : pb.dim = d := by
    rw [AdjoinRoot.powerBasis_dim, hf_Q_deg]
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  set A_nat : ℕ := d * m
  have hA_pos : 0 < A_nat := Nat.mul_pos (by omega) hm_pos
  have hAF_ne : (A_nat : F) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
  set R_nat : ℕ := (d - 1) ^ (d - 1)
  have hR_pos : 0 < R_nat := Nat.pow_pos (by omega)
  have hRF_ne : (R_nat : F) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
  set θ : F := AdjoinRoot.root f_Q
  have hθ_eval_Z : Polynomial.eval₂ (algebraMap ℤ F) θ P = 0 := by
    have hcomp : (AdjoinRoot.of f_Q).comp (Int.castRingHom ℚ) = algebraMap ℤ F := by
      ext r; simp
    rw [← hcomp, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root f_Q
  have hθ_aeval_fQ : Polynomial.aeval θ f_Q = 0 := by
    have halg_of : algebraMap ℚ F = AdjoinRoot.of f_Q := by ext r; simp
    dsimp only [θ]
    rw [Polynomial.aeval_def, halg_of, AdjoinRoot.eval₂_root]
  have hθ_eq : θ * (θ - (A_nat : F)) ^ (d - 1) = -((-1 : F) ^ d * (R_nat : F)) := by
    have hroot : Polynomial.eval₂ (algebraMap ℤ F) θ (squareIndexAbcPoly d m) = 0 := hθ_eval_Z
    unfold squareIndexAbcPoly at hroot
    rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, eq_intCast, Int.cast_natCast,
      eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_pow, Int.cast_natCast] at hroot
    have hA_eq : (((d * m : ℕ) : F)) = (A_nat : F) := rfl
    have hR_eq : (((d - 1 : ℕ) : F) ^ (d - 1)) = (R_nat : F) := by
      dsimp only [R_nat]; rw [Nat.cast_pow]
    rw [hA_eq, hR_eq] at hroot
    exact eq_neg_of_add_eq_zero_left hroot
  have hrhs_ne : -((-1 : F) ^ d * (R_nat : F)) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero d ?_) hRF_ne)
    norm_num
  have hθ_ne : θ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hθ_eq; exact hrhs_ne hθ_eq.symm
  have hθA_ne : θ - (A_nat : F) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), mul_zero] at hθ_eq
    exact hrhs_ne hθ_eq.symm
  have hθ_int : IsIntegral ℤ θ := ⟨P, hP_monic, hθ_eval_Z⟩
  let θ_O : 𝓞 F := ⟨θ, hθ_int⟩
  let θA_O : 𝓞 F := θ_O - (A_nat : 𝓞 F)
  have hθA_coe : (θA_O : F) = θ - (A_nat : F) := rfl
  have hv_θ_le1 : ∀ v : NumberField.FinitePlace F, v θ ≤ 1 := fun v =>
    (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).1 θ_O
  have hv_θA_le1 : ∀ v : NumberField.FinitePlace F, v (θ - (A_nat : F)) ≤ 1 := by
    intro v
    rw [← hθA_coe]
    exact (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).1 θA_O
  have hv_nat_le1 : ∀ (n : ℕ) (v : NumberField.FinitePlace F), v (n : F) ≤ 1 := by
    intro n v
    have h := (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).1 (n : 𝓞 F)
    push_cast at h
    exact h
  have hv_prod_eq :
      ∀ v : NumberField.FinitePlace F,
        v θ * (v (θ - (A_nat : F))) ^ (d - 1) = v (R_nat : F) := by
    intro v
    have hv := congr_arg v hθ_eq
    rw [map_mul, map_pow, map_neg_eq_map, map_mul, map_pow, map_neg_eq_map, map_one,
      one_pow, one_mul] at hv
    exact hv
  have hv_R_le_θ : ∀ v : NumberField.FinitePlace F, v (R_nat : F) ≤ v θ := by
    intro v
    rw [← hv_prod_eq v]
    have hpow_le1 : (v (θ - (A_nat : F))) ^ (d - 1) ≤ 1 :=
      pow_le_one₀ (apply_nonneg v _) (hv_θA_le1 v)
    exact mul_le_of_le_one_right (apply_nonneg v _) hpow_le1
  set x : F := θ / (A_nat : F)
  have hx0 : x ≠ 0 := div_ne_zero hθ_ne hAF_ne
  have hx1 : x ≠ 1 := by
    intro h1
    have : θ = (A_nat : F) := (div_eq_one_iff_eq hAF_ne).mp h1
    exact hθA_ne (sub_eq_zero.mpr this)
  have hrad_cmp : logarithmicRadical x ≤ masserRamifiedLogRadical x :=
    logarithmicRadical_le_masserRamifiedLogRadical hx0 hx1
  -- Estimate 1: masserRamifiedLogRadical x ≤ Real.log (2 * d * (d - 1))
  set B_nat : ℕ := 2 * d * (d - 1)
  have hB_pos : 0 < B_nat :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hBF_ne : (B_nat : F) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hrad_ram_le :
      masserRamifiedLogRadical x ≤ Real.log (2 * (d : ℝ) * ((d : ℝ) - 1)) := by
    have hB_cast_real : (B_nat : ℝ) = 2 * (d : ℝ) * ((d : ℝ) - 1) := by
      dsimp only [B_nat]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hB_cast_real]
    have hsum_ram := finrank_mul_masserRamifiedLogRadical_eq hx0 hx1
    rw [hfinrank] at hsum_ram
    have hv_active_B_lt1 : ∀ v ∈ abcFinSupport x hx0 hx1, v (B_nat : F) < 1 := by
      intro v hv
      have hmem := (mem_abcFinSupport_iff hx0 hx1 v).mp hv
      refine lt_of_le_of_ne (hv_nat_le1 B_nat v) ?_
      intro hB1
      have hB_split :
          v (2 : F) * v (d : F) * v ((d - 1 : ℕ) : F) = 1 := by
        have hc : (B_nat : F) = (2 : F) * (d : F) * ((d - 1 : ℕ) : F) := by
          dsimp only [B_nat]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        rw [← map_mul, ← map_mul, ← hc, hB1]
      have hv2_le : v (2 : F) ≤ 1 := hv_nat_le1 2 v
      have hvd_le : v (d : F) ≤ 1 := hv_nat_le1 d v
      have hvd1_le : v ((d - 1 : ℕ) : F) ≤ 1 := hv_nat_le1 (d - 1) v
      have hv2_pos : 0 < v (2 : F) := v.val.pos (by norm_num)
      have hvd_pos : 0 < v (d : F) := v.val.pos (Nat.cast_ne_zero.mpr (by omega))
      have hv2_eq1 : v (2 : F) = 1 := by
        apply le_antisymm hv2_le
        have h23 : v (d : F) * v ((d - 1 : ℕ) : F) ≤ 1 :=
          (mul_le_of_le_one_right hvd_pos.le hvd1_le).trans hvd_le
        have hmul : v (2 : F) * (v (d : F) * v ((d - 1 : ℕ) : F)) ≤ v (2 : F) :=
          mul_le_of_le_one_right hv2_pos.le h23
        have h1 : 1 = v (2 : F) * (v (d : F) * v ((d - 1 : ℕ) : F)) := by
          rw [← mul_assoc, hB_split]
        exact h1 ▸ hmul
      have hvd_eq1 : v (d : F) = 1 := by
        apply le_antisymm hvd_le
        rw [hv2_eq1, one_mul] at hB_split
        have hmul : v (d : F) * v ((d - 1 : ℕ) : F) ≤ v (d : F) :=
          mul_le_of_le_one_right hvd_pos.le hvd1_le
        exact hB_split.symm ▸ hmul
      have hvd1_eq1 : v ((d - 1 : ℕ) : F) = 1 := by
        rw [hv2_eq1, hvd_eq1, one_mul, one_mul] at hB_split
        exact hB_split
      have hvA_eq1 : v (A_nat : F) = 1 := by
        have hc : (A_nat : F) = (d : F) * (2 : F) ^ k := by
          dsimp only [A_nat, m]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hc, map_mul, map_pow, hvd_eq1, hv2_eq1, one_pow, one_mul]
      have hvR_eq1 : v (R_nat : F) = 1 := by
        have hc : (R_nat : F) = ((d - 1 : ℕ) : F) ^ (d - 1) := by
          dsimp only [R_nat]; rw [Nat.cast_pow]
        rw [hc, map_pow, hvd1_eq1, one_pow]
      have hprod1 : v θ * (v (θ - (A_nat : F))) ^ (d - 1) = 1 := by
        rw [hv_prod_eq v, hvR_eq1]
      have hvθ_eq1 : v θ = 1 := by
        apply le_antisymm (hv_θ_le1 v)
        have hpow_le1 : (v (θ - (A_nat : F))) ^ (d - 1) ≤ 1 :=
          pow_le_one₀ (apply_nonneg v _) (hv_θA_le1 v)
        have hmul : v θ * (v (θ - (A_nat : F))) ^ (d - 1) ≤ v θ :=
          mul_le_of_le_one_right (apply_nonneg v _) hpow_le1
        exact hprod1.symm ▸ hmul
      have hvθA_eq1 : v (θ - (A_nat : F)) = 1 := by
        apply le_antisymm (hv_θA_le1 v)
        by_contra hlt
        push Not at hlt
        have hpow_lt : (v (θ - (A_nat : F))) ^ (d - 1) < 1 ^ (d - 1) :=
          pow_lt_pow_left₀ hlt (apply_nonneg v _) (by omega)
        rw [hvθ_eq1, one_mul] at hprod1
        rw [one_pow] at hpow_lt
        linarith
      have hvx_eq1 : v x = 1 := by
        dsimp only [x]; rw [map_div₀, hvθ_eq1, hvA_eq1, div_one]
      have hv1x_eq1 : v (1 - x) = 1 := by
        have h1x : 1 - x = -((θ - (A_nat : F)) / (A_nat : F)) := by
          dsimp only [x]; rw [sub_div, div_self hAF_ne]; ring
        rw [h1x, map_neg_eq_map, map_div₀, hvθA_eq1, hvA_eq1, div_one]
      rcases hmem with hne | hne
      · exact hne hvx_eq1
      · exact hne hv1x_eq1
    have hv_local_le :
        ∀ v ∈ abcFinSupport x hx0 hx1,
          (v (ringChar (𝓞 F ⧸ v.maximalIdeal.asIdeal) : F))⁻¹ ≤ (v (B_nat : F))⁻¹ := by
      intro v hv
      set p : ℕ := ringChar (𝓞 F ⧸ v.maximalIdeal.asIdeal)
      obtain ⟨hp_prime, _, _⟩ :=
        heightOneSpectrum_ringChar_prime_and_ramification_ge_one v.maximalIdeal
      have hpF_ne : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      have hvB_lt1 : v (B_nat : F) < 1 := hv_active_B_lt1 v hv
      have hB_mem : (B_nat : 𝓞 F) ∈ v.maximalIdeal.asIdeal := by
        have hv_eq := (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).2.1 hBF_ne
        rw [hv_eq] at hvB_lt1
        have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
        have hlog_lt0 : WithZero.log (v.maximalIdeal.valuation F (B_nat : F)) < 0 := by
          by_contra hge
          push Not at hge
          have := one_le_zpow₀ hN_gt1.le hge
          linarith
        have hval_lt1 : v.maximalIdeal.valuation F (B_nat : F) < 1 := by
          have hne : v.maximalIdeal.valuation F (B_nat : F) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr hBF_ne
          rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          exact hlog_lt0
        have hcoe : ((B_nat : 𝓞 F) : F) = (B_nat : F) := by push_cast; rfl
        rw [← hcoe, v.maximalIdeal.valuation_of_algebraMap] at hval_lt1
        exact (v.maximalIdeal.intValuation_lt_one_iff_mem (B_nat : 𝓞 F)).mp hval_lt1
      have hp_dvd_B : p ∣ B_nat := by
        have hquot0 : ((B_nat : ℕ) : 𝓞 F ⧸ v.maximalIdeal.asIdeal) = 0 := by
          simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hB_mem)
        exact (CharP.cast_eq_zero_iff (𝓞 F ⧸ v.maximalIdeal.asIdeal) p B_nat).mp hquot0
      rcases hp_dvd_B with ⟨q_B, hBq⟩
      have hvB_le_vp : v (B_nat : F) ≤ v (p : F) := by
        have hc : (B_nat : F) = (p : F) * (q_B : F) := by rw [hBq, Nat.cast_mul]
        rw [hc, map_mul]
        exact mul_le_of_le_one_right (apply_nonneg v _) (hv_nat_le1 q_B v)
      exact inv_anti₀ (v.val.pos hBF_ne) hvB_le_vp
    obtain ⟨_, hfinprod_B_inv, hsupp_B_inv⟩ := finprod_finitePlace_natCast_eq_and_inv (K := F) hB_pos
    rw [hfinrank] at hfinprod_B_inv
    let S_B : Finset (NumberField.FinitePlace F) :=
      abcFinSupport x hx0 hx1 ∪ hsupp_B_inv.toFinset
    have hprod_le :
        (∏ v ∈ abcFinSupport x hx0 hx1,
          (v (ringChar (𝓞 F ⧸ v.maximalIdeal.asIdeal) : F))⁻¹) ≤ (B_nat : ℝ) ^ d := by
      calc
        (∏ v ∈ abcFinSupport x hx0 hx1,
            (v (ringChar (𝓞 F ⧸ v.maximalIdeal.asIdeal) : F))⁻¹)
          ≤ ∏ v ∈ abcFinSupport x hx0 hx1, (v (B_nat : F))⁻¹ :=
            Finset.prod_le_prod₀
              (fun v _ => inv_nonneg.mpr (apply_nonneg v _))
              (fun v hv => hv_local_le v hv)
        _ ≤ ∏ v ∈ S_B, (v (B_nat : F))⁻¹ := by
            refine Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
              (fun v _ => inv_nonneg.mpr (apply_nonneg v _)) ?_
            intro v _ _
            exact (one_le_inv₀ (v.val.pos hBF_ne)).mpr (hv_nat_le1 B_nat v)
        _ = ∏ᶠ v : NumberField.FinitePlace F, (v (B_nat : F))⁻¹ := by
            symm
            refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
            exact Finset.mem_union_right _ (hsupp_B_inv.mem_toFinset.mpr hv)
        _ = (B_nat : ℝ) ^ d := hfinprod_B_inv
    have hfac_pos :
        ∀ v ∈ abcFinSupport x hx0 hx1,
          0 < (v (ringChar (𝓞 F ⧸ v.maximalIdeal.asIdeal) : F))⁻¹ := by
      intro v _
      obtain ⟨hp_prime, _, _⟩ :=
        heightOneSpectrum_ringChar_prime_and_ramification_ge_one v.maximalIdeal
      exact inv_pos.mpr (v.val.pos (Nat.cast_ne_zero.mpr hp_prime.ne_zero))
    have hlog_le := Real.log_le_log (Finset.prod_pos hfac_pos) hprod_le
    rw [Real.log_prod (fun v hv => (hfac_pos v hv).ne'), Real.log_pow, ← hsum_ram] at hlog_le
    exact (mul_le_mul_iff_right₀ hd_pos_real).mp hlog_le
  -- Estimate 2: (k : ℝ) * Real.log 2 - (d - 1) * Real.log (d - 1) ≤ absoluteLogHeight x
  have hht_ge :
      (k : ℝ) * Real.log 2 - ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) ≤ absoluteLogHeight x := by
    obtain ⟨hfinprod_R, _, _⟩ := finprod_finitePlace_natCast_eq_and_inv (K := F) hR_pos
    obtain ⟨_, hfinprod_A_inv, hsupp_A_inv⟩ := finprod_finitePlace_natCast_eq_and_inv (K := F) hA_pos
    rw [hfinrank] at hfinprod_R hfinprod_A_inv
    have hsupp_R : (fun v : NumberField.FinitePlace F => v (R_nat : F)).HasFiniteMulSupport :=
      NumberField.FinitePlace.hasFiniteMulSupport hRF_ne
    have hsupp_max_x :
        (fun v : NumberField.FinitePlace F => max (v x) 1).HasFiniteMulSupport := by
      refine Set.Finite.subset (NumberField.FinitePlace.hasFiniteMulSupport hx0) fun v hv => ?_
      rw [Function.mem_mulSupport] at hv ⊢
      intro h1; apply hv; rw [h1, max_self]
    let S_ht : Finset (NumberField.FinitePlace F) :=
      (hsupp_R.toFinset ∪ hsupp_A_inv.toFinset) ∪ hsupp_max_x.toFinset
    have hfin_ge :
        ((A_nat : ℝ) ^ d) * (((R_nat : ℝ) ^ d)⁻¹) ≤
          ∏ᶠ v : NumberField.FinitePlace F, max (v x) 1 := by
      have hprod_S_R :
          (∏ v ∈ S_ht, v (R_nat : F)) = ((R_nat : ℝ) ^ d)⁻¹ := by
        rw [← hfinprod_R]
        symm
        refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hsupp_R.mem_toFinset.mpr hv))
      have hprod_S_A :
          (∏ v ∈ S_ht, (v (A_nat : F))⁻¹) = (A_nat : ℝ) ^ d := by
        rw [← hfinprod_A_inv]
        symm
        refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (hsupp_A_inv.mem_toFinset.mpr hv))
      have hprod_S_x :
          (∏ v ∈ S_ht, max (v x) 1) = ∏ᶠ v : NumberField.FinitePlace F, max (v x) 1 := by
        symm
        refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
        exact Finset.mem_union_right _ (hsupp_max_x.mem_toFinset.mpr hv)
      rw [← hprod_S_x, mul_comm ((A_nat : ℝ) ^ d), ← hprod_S_R, ← hprod_S_A,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀
        (fun v _ => mul_nonneg (apply_nonneg v _) (inv_nonneg.mpr (apply_nonneg v _))) ?_
      intro v _
      calc
        v (R_nat : F) * (v (A_nat : F))⁻¹
          ≤ v θ * (v (A_nat : F))⁻¹ :=
            mul_le_mul_of_nonneg_right (hv_R_le_θ v) (inv_nonneg.mpr (apply_nonneg v _))
        _ = v x := by dsimp only [x]; rw [map_div₀, div_eq_mul_inv]
        _ ≤ max (v x) 1 := le_max_left _ _
    have hmul_ht :
        ((m : ℝ) / (R_nat : ℝ)) ^ d ≤ Height.mulHeight₁ x := by
      rw [NumberField.mulHeight₁_eq x]
      have hinf_ge1 : (1 : ℝ) ≤ ∏ w : NumberField.InfinitePlace F, max (w x) 1 ^ w.mult := by
        calc
          (1 : ℝ) = ∏ _w : NumberField.InfinitePlace F, (1 : ℝ) := by simp
          _ ≤ ∏ w : NumberField.InfinitePlace F, max (w x) 1 ^ w.mult :=
              Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ =>
                one_le_pow₀ (le_max_right _ _)
      have hm_le_A : (m : ℝ) ≤ (A_nat : ℝ) := by
        dsimp only [A_nat]
        have : 1 * m ≤ d * m := Nat.mul_le_mul_right m (by omega)
        rw [one_mul] at this
        exact_mod_cast this
      have hR_pos_real : (0 : ℝ) < (R_nat : ℝ) := by exact_mod_cast hR_pos
      have hmR_pow :
          ((m : ℝ) / (R_nat : ℝ)) ^ d ≤ ((A_nat : ℝ) ^ d) * (((R_nat : ℝ) ^ d)⁻¹) := by
        rw [← div_eq_mul_inv, ← div_pow]
        exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg m) hR_pos_real.le)
          (div_le_div_of_nonneg_right hm_le_A hR_pos_real.le) d
      have hfin_total := hmR_pow.trans hfin_ge
      calc
        ((m : ℝ) / (R_nat : ℝ)) ^ d
          = 1 * ((m : ℝ) / (R_nat : ℝ)) ^ d := (one_mul _).symm
        _ ≤ (∏ w : NumberField.InfinitePlace F, max (w x) 1 ^ w.mult) *
              (∏ᶠ v : NumberField.FinitePlace F, max (v x) 1) :=
            mul_le_mul hinf_ge1 hfin_total
              (pow_nonneg (div_nonneg (Nat.cast_nonneg m) hR_pos_real.le) d)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (by positivity) _)
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hR_pos_real : (0 : ℝ) < (R_nat : ℝ) := by exact_mod_cast hR_pos
    have hlog_ht := Real.log_le_log (pow_pos (div_pos hm_pos_real hR_pos_real) d) hmul_ht
    rw [← Height.logHeight₁_eq_log_mulHeight₁, Real.log_pow,
      Real.log_div hm_pos_real.ne' hR_pos_real.ne'] at hlog_ht
    have hlog_m : Real.log (m : ℝ) = (k : ℝ) * Real.log 2 := by
      dsimp only [m]; push_cast; rw [Real.log_pow]
    have hlog_R : Real.log (R_nat : ℝ) = ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) := by
      dsimp only [R_nat]
      push_cast
      rw [Real.log_pow, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hlog_m, hlog_R] at hlog_ht
    unfold absoluteLogHeight
    rw [hfinrank, le_div_iff₀ hd_pos_real]
    linarith
  -- Estimate 3: Explicit Taylor double-root algebraic integer β_O ∈ 𝓞 F and z^2 discriminant drop
  have _ := hk_pos
  have _ := hz_pos
  have hdisc_drop :
      (z : ℝ) ^ 2 * |(NumberField.discr F : ℝ)| ≤
        (2 * (d : ℝ) ^ d * (2 : ℝ) ^ k) ^ d := by
    obtain ⟨Q, hQ_monic, hQ_deg, hTaylor⟩ := squareIndexAbcPoly_taylor_double_root hd m
    set T : ℤ[X] := (Polynomial.X - Polynomial.C (m : ℤ)) * Q
    have hT_monic : T.Monic := (Polynomial.monic_X_sub_C (m : ℤ)).mul hQ_monic
    have hT_deg : T.natDegree = d - 1 := by
      rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C (m : ℤ)).ne_zero hQ_monic.ne_zero,
        Polynomial.natDegree_X_sub_C, hQ_deg]
      omega
    -- Factor z^2 ∣ (m^d - 1)
    have hmd_eq : m ^ d = 2 ^ (d * k) := by
      dsimp only [m]
      rw [← pow_mul, mul_comm]
    have hmd_ge1 : 1 ≤ m ^ d := Nat.one_le_pow d m hm_pos
    have hz_dvd_md : z ^ 2 ∣ (m ^ d - 1) := by rwa [hmd_eq]
    rcases hz_dvd_md with ⟨W_nat, hW_eq⟩
    have hW_int : ((m : ℤ) ^ d - 1) = (z : ℤ) ^ 2 * (W_nat : ℤ) := by
      have hnat_sub : (((m ^ d - 1 : ℕ) : ℤ)) = (m : ℤ) ^ d - 1 := by
        rw [Nat.cast_sub hmd_ge1, Nat.cast_pow, Nat.cast_one]
      rw [← hnat_sub, hW_eq]
      push_cast; rfl
    -- Evaluate Taylor identity at θ ∈ F
    have hT_sq_eval :
        (Polynomial.eval₂ (algebraMap ℤ F) θ T) ^ 2 =
          (-1 : F) ^ d * (R_nat : F) * ((z : F) ^ 2 * (W_nat : F)) *
            (Polynomial.eval₂ (algebraMap ℤ F) θ Q) := by
      have hev := congr_arg (Polynomial.eval₂ (algebraMap ℤ F) θ) hTaylor
      rw [Polynomial.eval₂_sub, hθ_eval_Z, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at hev
      have hT_ev :
          Polynomial.eval₂ (algebraMap ℤ F) θ T =
            (θ - (m : F)) * Polynomial.eval₂ (algebraMap ℤ F) θ Q := by
        dsimp only [T]
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
          Polynomial.eval₂_C, eq_intCast, Int.cast_natCast]
      rw [hW_int] at hev
      have hneg_sign :
          -(algebraMap ℤ F ((-1 : ℤ) ^ (d - 1) * ((d - 1 : ℕ) : ℤ) ^ (d - 1) *
              ((z : ℤ) ^ 2 * (W_nat : ℤ)))) =
            (-1 : F) ^ d * (R_nat : F) * ((z : F) ^ 2 * (W_nat : F)) := by
        rw [eq_intCast, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one, Int.cast_pow, Int.cast_natCast, Int.cast_mul,
          Int.cast_pow, Int.cast_natCast, Int.cast_natCast]
        have hR_eq : (((d - 1 : ℕ) : F) ^ (d - 1)) = (R_nat : F) := by
          dsimp only [R_nat]; rw [Nat.cast_pow]
        have hneg_dF : (-1 : F) ^ d = -((-1 : F) ^ (d - 1)) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
          ring
        rw [hR_eq, hneg_dF]
        ring
      rw [zero_sub] at hev
      rw [hneg_sign] at hev
      have hev' :
          (θ - (m : F)) ^ 2 * Polynomial.eval₂ (algebraMap ℤ F) θ Q =
            (-1 : F) ^ d * (R_nat : F) * ((z : F) ^ 2 * (W_nat : F)) := by
        simpa [eq_intCast] using hev.symm
      calc
        (Polynomial.eval₂ (algebraMap ℤ F) θ T) ^ 2
          = ((θ - (m : F)) ^ 2 * Polynomial.eval₂ (algebraMap ℤ F) θ Q) *
              Polynomial.eval₂ (algebraMap ℤ F) θ Q := by
              rw [hT_ev]; ring
        _ = (-1 : F) ^ d * (R_nat : F) * ((z : F) ^ 2 * (W_nat : F)) *
              Polynomial.eval₂ (algebraMap ℤ F) θ Q := by
              rw [hev']
    -- Prove β = T(θ) / z is integral over ℤ
    have hzF_ne : (z : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set β : F := (Polynomial.eval₂ (algebraMap ℤ F) θ T) / (z : F)
    let γ_O : 𝓞 F :=
      (-1 : 𝓞 F) ^ d * (R_nat : 𝓞 F) * (W_nat : 𝓞 F) *
        Polynomial.eval₂ (algebraMap ℤ (𝓞 F)) θ_O Q
    have hγ_coe :
        (algebraMap (𝓞 F) F) γ_O =
          (-1 : F) ^ d * (R_nat : F) * (W_nat : F) *
            Polynomial.eval₂ (algebraMap ℤ F) θ Q := by
      dsimp only [γ_O]
      have hQ_coe :
          (algebraMap (𝓞 F) F) (Polynomial.eval₂ (algebraMap ℤ (𝓞 F)) θ_O Q) =
            Polynomial.eval₂ (algebraMap ℤ F) θ Q := by
        have hcomp :
            (algebraMap (𝓞 F) F).comp (algebraMap ℤ (𝓞 F)) = algebraMap ℤ F := by
          ext r; simp
        have hθ_coe : (algebraMap (𝓞 F) F) θ_O = θ := rfl
        rw [← hcomp, ← hθ_coe]
        exact Polynomial.hom_eval₂ Q (algebraMap ℤ (𝓞 F)) (algebraMap (𝓞 F) F) θ_O
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_natCast, hQ_coe]
    have hβ_sq : β ^ 2 = (algebraMap (𝓞 F) F) γ_O := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hzF_ne)
      dsimp only [β]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hzF_ne), hT_sq_eval, hγ_coe]
      ring
    have hβ_int_OF : IsIntegral (𝓞 F) β := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C γ_O, (Polynomial.monic_X_pow 2).sub_of_left ?_, ?_⟩
      · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
        rw [Polynomial.degree_X_pow]
        decide
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C, hβ_sq, sub_self]
    have hβ_int : IsIntegral ℤ β := isIntegral_trans (R := ℤ) β hβ_int_OF
    let β_O : 𝓞 F := ⟨β, hβ_int⟩
    have hzβ_O :
        (z : 𝓞 F) * β_O = Polynomial.eval₂ (algebraMap ℤ (𝓞 F)) θ_O T := by
      apply FaithfulSMul.algebraMap_injective (𝓞 F) F
      have hT_coe :
          (algebraMap (𝓞 F) F) (Polynomial.eval₂ (algebraMap ℤ (𝓞 F)) θ_O T) =
            Polynomial.eval₂ (algebraMap ℤ F) θ T := by
        have hcomp :
            (algebraMap (𝓞 F) F).comp (algebraMap ℤ (𝓞 F)) = algebraMap ℤ F := by
          ext r; simp
        have hθ_coe : (algebraMap (𝓞 F) F) θ_O = θ := rfl
        rw [← hcomp, ← hθ_coe]
        exact Polynomial.hom_eval₂ T (algebraMap ℤ (𝓞 F)) (algebraMap (𝓞 F) F) θ_O
      rw [map_mul, map_natCast, hT_coe]
      have hβ_coe : (algebraMap (𝓞 F) F) β_O = β := rfl
      rw [hβ_coe]
      dsimp only [β]
      exact mul_div_cancel₀ _ hzF_ne
    -- Express θ_O^(d - 1) in terms of {1, θ_O, ..., θ_O^(d - 2), β_O} via lower-triangular matrix U
    have hθ_top :
        θ_O ^ (d - 1) =
          (z : 𝓞 F) * β_O +
            ∑ j ∈ Finset.range (d - 1), ((-T.coeff j : ℤ) : 𝓞 F) * θ_O ^ j := by
      rw [hzβ_O]
      have hev_sum := Polynomial.eval₂_eq_sum_range (p := T) (algebraMap ℤ (𝓞 F)) θ_O
      rw [hT_deg, Finset.sum_range_succ] at hev_sum
      have hlc : T.coeff (d - 1) = 1 := by
        rw [← hT_deg]; exact hT_monic.leadingCoeff
      rw [hev_sum, hlc, map_one, one_mul]
      have hcancel :
          (∑ x ∈ Finset.range (d - 1), (algebraMap ℤ (𝓞 F)) (T.coeff x) * θ_O ^ x +
              θ_O ^ (d - 1)) +
            ∑ j ∈ Finset.range (d - 1), ((-T.coeff j : ℤ) : 𝓞 F) * θ_O ^ j =
          θ_O ^ (d - 1) := by
        have hsum0 :
            (∑ j ∈ Finset.range (d - 1), (algebraMap ℤ (𝓞 F)) (T.coeff j) * θ_O ^ j) +
              (∑ j ∈ Finset.range (d - 1), ((-T.coeff j : ℤ) : 𝓞 F) * θ_O ^ j) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [eq_intCast, Int.cast_neg]
          ring
        calc
          (∑ x ∈ Finset.range (d - 1), (algebraMap ℤ (𝓞 F)) (T.coeff x) * θ_O ^ x +
              θ_O ^ (d - 1)) +
            ∑ j ∈ Finset.range (d - 1), ((-T.coeff j : ℤ) : 𝓞 F) * θ_O ^ j
            = θ_O ^ (d - 1) +
                ((∑ j ∈ Finset.range (d - 1), (algebraMap ℤ (𝓞 F)) (T.coeff j) * θ_O ^ j) +
                  (∑ j ∈ Finset.range (d - 1), ((-T.coeff j : ℤ) : 𝓞 F) * θ_O ^ j)) := by ring
          _ = θ_O ^ (d - 1) := by rw [hsum0, add_zero]
      exact hcancel.symm
    let v_O : Fin pb.dim → 𝓞 F := fun i => θ_O ^ (i : ℕ)
    let w_O : Fin pb.dim → 𝓞 F := fun i =>
      if (i : ℕ) < d - 1 then θ_O ^ (i : ℕ) else β_O
    let U : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := fun i j =>
      if (i : ℕ) < d - 1 then
        if i = j then 1 else 0
      else
        if (j : ℕ) < d - 1 then -T.coeff (j : ℕ) else (z : ℤ)
    have hU_lower : U.IsLowerTriangular := by
      intro i j hij
      have hij_nat : (i : ℕ) < (j : ℕ) := hij
      have hj_lt : (j : ℕ) < d := by rw [← hpb_dim]; exact j.isLt
      have hi_lt : (i : ℕ) < d - 1 := by omega
      have hne : i ≠ j := ne_of_lt hij
      dsimp only [U]
      simp [hi_lt, hne]
    have hU_det : U.det = (z : ℤ) := by
      rw [Matrix.det_of_isLowerTriangular U hU_lower]
      let i_top : Fin pb.dim := ⟨d - 1, by rw [hpb_dim]; omega⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun i => U i i) (Finset.mem_univ i_top)]
      have htop_val : U i_top i_top = (z : ℤ) := by
        dsimp only [U, i_top]
        simp
      have hrest_one :
          ∏ i ∈ Finset.univ.erase i_top, U i i = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ i_top := (Finset.mem_erase.mp hi).1
        have hi_lt_d : (i : ℕ) < d := by rw [← hpb_dim]; exact i.isLt
        have hi_ne_val : (i : ℕ) ≠ d - 1 := fun h => hne (Fin.ext h)
        have hi_lt : (i : ℕ) < d - 1 := by omega
        dsimp only [U]
        simp [hi_lt]
      rw [htop_val, hrest_one, mul_one]
    have hU_mulVec : (U.map ⇑(algebraMap ℤ (𝓞 F))).mulVec w_O = v_O := by
      funext i
      rw [Matrix.mulVec, dotProduct]
      have hi_lt_d : (i : ℕ) < d := by rw [← hpb_dim]; exact i.isLt
      by_cases hi_lt : (i : ℕ) < d - 1
      · rw [Finset.sum_eq_single i]
        · rw [Matrix.map_apply]
          dsimp only [U, w_O, v_O]
          simp [hi_lt]
        · intro j _ hji
          have hij : i ≠ j := hji.symm
          rw [Matrix.map_apply]
          dsimp only [U]
          simp [hi_lt, hij]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      · have hi_eq : (i : ℕ) = d - 1 := by omega
        let i_top : Fin pb.dim := ⟨d - 1, by rw [hpb_dim]; omega⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_top)]
        have htop_term :
            (U.map ⇑(algebraMap ℤ (𝓞 F))) i i_top * w_O i_top = (z : 𝓞 F) * β_O := by
          have hnot_top : ¬ ((i_top : ℕ) < d - 1) := by dsimp only [i_top]; omega
          rw [Matrix.map_apply]
          dsimp only [U, w_O]
          simp [hi_lt, hnot_top]
        have herase_sum :
            ∑ j ∈ Finset.univ.erase i_top,
              (U.map ⇑(algebraMap ℤ (𝓞 F))) i j * w_O j =
            ∑ j ∈ Finset.range (d - 1), ((-T.coeff j : ℤ) : 𝓞 F) * θ_O ^ j := by
          refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
          · intro j hj
            have hne : j ≠ i_top := (Finset.mem_erase.mp hj).1
            have hj_lt_d : (j : ℕ) < d := by rw [← hpb_dim]; exact j.isLt
            have hj_ne : (j : ℕ) ≠ d - 1 := fun h => hne (Fin.ext h)
            exact Finset.mem_range.mpr (by omega)
          · intro j₁ _ j₂ _ hEq
            exact Fin.ext hEq
          · intro m_idx hm_idx
            have hm_lt : m_idx < d - 1 := Finset.mem_range.mp hm_idx
            let j : Fin pb.dim := ⟨m_idx, by rw [hpb_dim]; omega⟩
            refine ⟨j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩, rfl⟩
            intro hEq
            have : m_idx = d - 1 := congr_arg Fin.val hEq
            omega
          · intro j hj
            have hne : j ≠ i_top := (Finset.mem_erase.mp hj).1
            have hj_lt_d : (j : ℕ) < d := by rw [← hpb_dim]; exact j.isLt
            have hj_ne : (j : ℕ) ≠ d - 1 := fun h => hne (Fin.ext h)
            have hj_lt : (j : ℕ) < d - 1 := by omega
            rw [Matrix.map_apply]
            dsimp only [U, w_O]
            simp [hi_lt, hj_lt]
        rw [htop_term, herase_sum, ← hθ_top]
        dsimp only [v_O]
        rw [hi_eq]
    -- Relate Algebra.discr ℤ v_O, Algebra.discr ℤ w_O, and NumberField.discr F
    have hdiscr_v_w : Algebra.discr ℤ v_O = (z : ℤ) ^ 2 * Algebra.discr ℤ w_O := by
      rw [← hU_mulVec, Algebra.discr_of_matrix_mulVec, hU_det]
    have hrank_Z : Module.finrank ℤ (𝓞 F) = pb.dim := by
      rw [NumberField.RingOfIntegers.rank F, pb.finrank]
    let b_Z : Module.Basis (Fin pb.dim) ℤ (𝓞 F) := Module.finBasisOfFinrankEq ℤ (𝓞 F) hrank_Z
    let M_w : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := fun i j => b_Z.repr (w_O i) j
    have hMw_mulVec : (M_w.map ⇑(algebraMap ℤ (𝓞 F))).mulVec ⇑b_Z = w_O := by
      funext i
      rw [Matrix.mulVec, dotProduct]
      conv_rhs => rw [← b_Z.sum_repr (w_O i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.map_apply, Algebra.smul_def]
    have hdiscr_w_F : Algebra.discr ℤ w_O = M_w.det ^ 2 * NumberField.discr F := by
      rw [← hMw_mulVec, Algebra.discr_of_matrix_mulVec, NumberField.discr_eq_discr F b_Z]
    have hdiscr_Z_cast : ((Algebra.discr ℤ v_O : ℤ) : ℚ) = Algebra.discr ℚ pb.basis := by
      have htr_loc : ∀ a : 𝓞 F, ((Algebra.trace ℤ (𝓞 F) a : ℤ) : ℚ) = Algebra.trace ℚ F (a : F) :=
        fun a => (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := F) a).symm
      rw [Algebra.discr_def, Algebra.discr_def, ← eq_intCast (Int.castRingHom ℚ), RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply, eq_intCast, htr_loc]
      have hv_mul : ((v_O i * v_O j : 𝓞 F) : F) = pb.basis i * pb.basis j := by
        rw [pb.basis_eq_pow, pb.basis_eq_pow]
        dsimp only [v_O, θ_O]; push_cast; rfl
      rw [hv_mul]
    have hdiscr_Q_ne : Algebra.discr ℚ pb.basis ≠ 0 :=
      Algebra.discr_not_zero_of_basis ℚ pb.basis
    have hMw_det_ne : M_w.det ≠ 0 := by
      intro h0
      apply hdiscr_Q_ne
      rw [← hdiscr_Z_cast, hdiscr_v_w, hdiscr_w_F, h0, zero_pow (by decide), zero_mul,
        mul_zero, Int.cast_zero]
    have hz2_discr_le_pb :
        (z : ℝ) ^ 2 * |(NumberField.discr F : ℝ)| ≤ |(Algebra.discr ℚ pb.basis : ℝ)| := by
      have hsq_ge1 : (1 : ℤ) ≤ M_w.det ^ 2 := by
        have h1 : (1 : ℤ) ≤ |M_w.det| := Int.one_le_abs hMw_det_ne
        rw [← sq_abs]
        exact one_le_pow₀ h1
      have habs_int : (z : ℤ) ^ 2 * |NumberField.discr F| ≤ |Algebra.discr ℤ v_O| := by
        rw [hdiscr_v_w, hdiscr_w_F, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (z : ℤ)), abs_of_nonneg (sq_nonneg M_w.det)]
        have hz2_nn : (0 : ℤ) ≤ (z : ℤ) ^ 2 := sq_nonneg _
        have hD_nn : (0 : ℤ) ≤ |NumberField.discr F| := abs_nonneg _
        calc
          (z : ℤ) ^ 2 * |NumberField.discr F|
            = (z : ℤ) ^ 2 * (1 * |NumberField.discr F|) := by ring
          _ ≤ (z : ℤ) ^ 2 * (M_w.det ^ 2 * |NumberField.discr F|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_ge1 hD_nn) hz2_nn
      have hcast_eq : (Algebra.discr ℚ pb.basis : ℝ) = ((Algebra.discr ℤ v_O : ℤ) : ℝ) := by
        rw [← hdiscr_Z_cast]; push_cast; rfl
      rw [hcast_eq]
      exact_mod_cast habs_int
    -- Bound |Algebra.discr ℚ pb.basis| = |Algebra.norm ℚ (f_Q.derivative.aeval θ)| via embeddings
    have hpb_gen : pb.gen = θ := AdjoinRoot.powerBasis_gen hP_irr.ne_zero
    have hmin_gen : minpoly ℚ pb.gen = f_Q := by
      symm; rw [hpb_gen]
      exact minpoly.eq_of_irreducible_of_monic hP_irr hθ_aeval_fQ hf_Q_monic
    have hdiscr_norm_eq :
        |(Algebra.discr ℚ pb.basis : ℝ)| =
          |(Algebra.norm ℚ (Polynomial.aeval θ f_Q.derivative) : ℝ)| := by
      have hdfQ_min : f_Q.derivative = (minpoly ℚ pb.gen).derivative := by rw [hmin_gen]
      have hdiscr_eq :
          Algebra.discr ℚ pb.basis =
            (-1) ^ (Module.finrank ℚ (AdjoinRoot f_Q) *
                (Module.finrank ℚ (AdjoinRoot f_Q) - 1) / 2) *
              Algebra.norm ℚ (Polynomial.aeval θ f_Q.derivative) := by
        rw [hdfQ_min, ← hpb_gen]
        convert Algebra.discr_powerBasis_eq_norm ℚ pb <;> exact Subsingleton.elim _ _
      rw [hdiscr_eq]
      push_cast
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hderiv_aeval :
        Polynomial.aeval θ f_Q.derivative =
          (d : F) * (θ - (m : F)) * (θ - (A_nat : F)) ^ (d - 2) := by
      have hd_map := congr_arg (Polynomial.map (Int.castRingHom ℚ))
        (derivative_squareIndexAbcPoly hd m)
      rw [← Polynomial.derivative_map] at hd_map
      change Polynomial.aeval θ (P.map (Int.castRingHom ℚ)).derivative = _
      rw [hd_map]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_natCast, map_mul, map_pow, map_sub,
        Polynomial.aeval_X, map_natCast]
      rfl
    -- Bound |Algebra.norm ℚ (f_Q.derivative.aeval θ)| via factor norms and complex embeddings
    have hemb_norm :
        |(Algebra.norm ℚ (Polynomial.aeval θ f_Q.derivative) : ℝ)| ≤
          (2 * (d : ℝ) ^ d * (2 : ℝ) ^ k) ^ d := by
      rw [hderiv_aeval, map_mul, map_mul, map_pow]
      push_cast
      rw [abs_mul, abs_mul, abs_pow]
      -- Factor 1: |Algebra.norm ℚ (d : F)| = d ^ d
      have hnorm_d : |(Algebra.norm ℚ (d : F) : ℝ)| = (d : ℝ) ^ d := by
        have halg_d : (d : F) = algebraMap ℚ F (d : ℚ) := (map_natCast (algebraMap ℚ F) d).symm
        rw [halg_d, Algebra.norm_algebraMap, hfinrank]
        push_cast
        rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg d)]
      -- Factor 2: |Algebra.norm ℚ (θ - A_nat)| ≤ d ^ d
      have hnorm_θA : |(Algebra.norm ℚ (θ - (A_nat : F)) : ℝ)| ≤ (d : ℝ) ^ d := by
        have hunit_O :
            θ_O * θA_O ^ (d - 1) = -((-1 : 𝓞 F) ^ d * (R_nat : 𝓞 F)) := by
          apply FaithfulSMul.algebraMap_injective (𝓞 F) F
          dsimp only [θA_O]
          push_cast
          exact hθ_eq
        have hnm_O := congr_arg (fun u : 𝓞 F => (Algebra.norm ℤ u).natAbs) hunit_O
        have hrhs_abs :
            (Algebra.norm ℤ (-((-1 : 𝓞 F) ^ d * (R_nat : 𝓞 F)))).natAbs = R_nat ^ d := by
          have hneg_eq :
              -((-1 : 𝓞 F) ^ d * (R_nat : 𝓞 F)) =
                algebraMap ℤ (𝓞 F) (-((-1 : ℤ) ^ d * (R_nat : ℤ))) := by
            push_cast; rfl
          rw [hneg_eq, Algebra.norm_algebraMap, hrank_Z, hpb_dim]
          simp [Int.natAbs_pow, Int.natAbs_mul]
        rw [map_mul, map_pow, Int.natAbs_mul, Int.natAbs_pow, hrhs_abs] at hnm_O
        have hθ_nm_pos : 1 ≤ (Algebra.norm ℤ θ_O).natAbs := by
          have hnm_ne : Algebra.norm ℤ θ_O ≠ 0 := by
            intro h0
            have hloc : Algebra.norm ℚ ((algebraMap (𝓞 F) F) θ_O) = (Algebra.norm ℤ θ_O : ℚ) :=
              (Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := F) θ_O)
            have hθ_coe : (algebraMap (𝓞 F) F) θ_O = θ := rfl
            rw [hθ_coe] at hloc
            have hQ0 : Algebra.norm ℚ θ = 0 := by rw [hloc, h0, Int.cast_zero]
            exact hθ_ne (Algebra.norm_eq_zero_iff.mp hQ0)
          exact Int.natAbs_pos.mpr hnm_ne
        have hpow_le_R :
            ((Algebra.norm ℤ θA_O).natAbs) ^ (d - 1) ≤ ((d - 1) ^ d) ^ (d - 1) := by
          have hRd_eq : R_nat ^ d = ((d - 1) ^ d) ^ (d - 1) := by
            dsimp only [R_nat]
            rw [← pow_mul, ← pow_mul, mul_comm]
          rw [← hRd_eq, ← hnm_O]
          exact Nat.le_mul_of_pos_left _ hθ_nm_pos
        have habs_le_d1 : (Algebra.norm ℤ θA_O).natAbs ≤ (d - 1) ^ d := by
          by_contra hgt
          push Not at hgt
          have hpow_gt : ((d - 1) ^ d) ^ (d - 1) < ((Algebra.norm ℤ θA_O).natAbs) ^ (d - 1) :=
            Nat.pow_lt_pow_left hgt (by omega)
          omega
        have habs_le_d : (Algebra.norm ℤ θA_O).natAbs ≤ d ^ d :=
          habs_le_d1.trans (Nat.pow_le_pow_left (by omega) d)
        have hnm_loc : Algebra.norm ℚ (θ - (A_nat : F)) = (Algebra.norm ℤ θA_O : ℚ) := by
          rw [← hθA_coe]
          simpa using Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := F) θA_O
        rw [hnm_loc]
        push_cast
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast habs_le_d
      -- Factor 3: |Algebra.norm ℚ (θ - m)| ≤ (2 * d * m) ^ d via embeddings F →ₐ[ℚ] ℂ
      have hnorm_θm :
          |(Algebra.norm ℚ (θ - (m : F)) : ℝ)| ≤ (2 * (d : ℝ) * (m : ℝ)) ^ d := by
        have hemb_prod :
            (algebraMap ℚ ℂ) (Algebra.norm ℚ (θ - (m : F))) =
              ∏ σ : F →ₐ[ℚ] ℂ, σ (θ - (m : F)) :=
          Algebra.norm_eq_prod_embeddings ℚ ℂ (θ - (m : F))
        have hnorm_C := congr_arg (‖·‖) hemb_prod
        have hlhs_C :
            ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ (θ - (m : F)))‖ =
              |(Algebra.norm ℚ (θ - (m : F)) : ℝ)| := by
          rw [eq_ratCast, Complex.norm_ratCast]
        rw [hlhs_C, norm_prod] at hnorm_C
        rw [hnorm_C]
        have hcard_emb : Fintype.card (F →ₐ[ℚ] ℂ) = d := by
          rw [AlgHom.card ℚ F ℂ, hfinrank]
        have hσ_bound : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (θ - (m : F))‖ ≤ 2 * (d : ℝ) * (m : ℝ) := by
          intro σ
          have hσθ_le : ‖σ θ‖ ≤ (A_nat : ℝ) + (R_nat : ℝ) := by
            by_contra hgt
            push Not at hgt
            have hσ_eq := congr_arg (fun u => ‖σ u‖) hθ_eq
            rw [map_mul, map_pow, map_sub, map_natCast, map_neg, map_mul, map_pow,
              map_neg, map_one, map_natCast, norm_mul, norm_pow, norm_neg, norm_mul,
              norm_pow, norm_neg, norm_one, one_pow, one_mul,
              Complex.norm_natCast] at hσ_eq
            have hR_ge1 : (1 : ℝ) ≤ (R_nat : ℝ) := by
              have : 1 ≤ R_nat := hR_pos
              exact_mod_cast this
            have hA_nn : (0 : ℝ) ≤ (A_nat : ℝ) := Nat.cast_nonneg _
            have hsub_gt_R : (R_nat : ℝ) < ‖σ θ - (A_nat : ℂ)‖ := by
              have htri : ‖σ θ‖ ≤ ‖σ θ - (A_nat : ℂ)‖ + ‖(A_nat : ℂ)‖ := by
                have : σ θ = (σ θ - (A_nat : ℂ)) + (A_nat : ℂ) := by ring
                conv_lhs => rw [this]
                exact norm_add_le _ _
              rw [Complex.norm_natCast] at htri
              linarith
            have hpow_ge_R : (R_nat : ℝ) ≤ ‖σ θ - (A_nat : ℂ)‖ ^ (d - 1) := by
              calc
                (R_nat : ℝ) = (R_nat : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ (R_nat : ℝ) ^ (d - 1) := pow_le_pow_right₀ hR_ge1 (by omega)
                _ ≤ ‖σ θ - (A_nat : ℂ)‖ ^ (d - 1) :=
                    pow_le_pow_left₀ (by linarith) hsub_gt_R.le (d - 1)
            have hθ_gt1 : (1 : ℝ) < ‖σ θ‖ := by linarith
            have hprod_gt : (R_nat : ℝ) < ‖σ θ‖ * ‖σ θ - (A_nat : ℂ)‖ ^ (d - 1) := by
              calc
                (R_nat : ℝ) = 1 * (R_nat : ℝ) := (one_mul _).symm
                _ < ‖σ θ‖ * (R_nat : ℝ) := mul_lt_mul_of_pos_right hθ_gt1 (by linarith)
                _ ≤ ‖σ θ‖ * ‖σ θ - (A_nat : ℂ)‖ ^ (d - 1) :=
                    mul_le_mul_of_nonneg_left hpow_ge_R (norm_nonneg _)
            linarith
          have hRm_le_dm : (R_nat : ℝ) + (m : ℝ) ≤ (d : ℝ) * (m : ℝ) := by
            have hR_le_m : R_nat ≤ m := by
              dsimp only [R_nat, m] at hm ⊢
              omega
            have hR_le_m_real : (R_nat : ℝ) ≤ (m : ℝ) := by exact_mod_cast hR_le_m
            have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            have h2m : 2 * (m : ℝ) ≤ (d : ℝ) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right hd2 (Nat.cast_nonneg m)
            linarith
          have hA_eq : (A_nat : ℝ) = (d : ℝ) * (m : ℝ) := by
            dsimp only [A_nat]; push_cast; rfl
          rw [map_sub, map_natCast]
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_natCast]
          linarith
        calc
          ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (θ - (m : F))‖
            ≤ ∏ _σ : F →ₐ[ℚ] ℂ, (2 * (d : ℝ) * (m : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => hσ_bound σ)
          _ = (2 * (d : ℝ) * (m : ℝ)) ^ d := by
              rw [Finset.prod_const, Finset.card_univ, hcard_emb]
      -- Combine Factors 1, 2, 3: d^d * (2*d*m)^d * (d^d)^(d-2) = (2 * d^d * 2^k)^d
      rw [hnorm_d]
      have hm_eq : (m : ℝ) = (2 : ℝ) ^ k := by dsimp only [m]; push_cast; rfl
      calc
        (d : ℝ) ^ d * |(Algebra.norm ℚ (θ - (m : F)) : ℝ)| *
            |(Algebra.norm ℚ (θ - (A_nat : F)) : ℝ)| ^ (d - 2)
          ≤ (d : ℝ) ^ d * (2 * (d : ℝ) * (m : ℝ)) ^ d * ((d : ℝ) ^ d) ^ (d - 2) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hnorm_θm (by positivity))
              (pow_le_pow_left₀ (abs_nonneg _) hnorm_θA (d - 2))
              (pow_nonneg (abs_nonneg _) _) (by positivity)
        _ = (2 * ((d : ℝ) ^ 2 * (d : ℝ) ^ (d - 2)) * (m : ℝ)) ^ d := by
            rw [← pow_mul, mul_comm d (d - 2), pow_mul (d : ℝ) (d - 2) d,
              ← mul_pow, ← mul_pow]
            congr 1
            ring
        _ = (2 * (d : ℝ) ^ d * (2 : ℝ) ^ k) ^ d := by
            rw [← pow_add, show 2 + (d - 2) = d by omega, hm_eq]
    exact hz2_discr_le_pb.trans (hdiscr_norm_eq.le.trans hemb_norm)
  exact ⟨F, inferInstance, ‹NumberField F›, x, hfinrank, hx0, hx1, hrad_cmp,
    hrad_ram_le, hht_ge, hdisc_drop⟩

/-! ## Section 4: Simultaneous Euler-Totient Square Divisibility and Effective `log log |discr F|` Excess -/

private lemma finset_prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {N : ℕ} (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ N) :
    (∏ i ∈ s, f i) ∣ N := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons]
    have ha_cop : Nat.Coprime (f a) (∏ j ∈ t, f j) :=
      Nat.Coprime.prod_right fun j hj =>
        hcop a (Finset.mem_cons_self a t) j (Finset.mem_cons_of_mem hj)
          (fun hEq => hat (hEq ▸ hj))
    exact ha_cop.mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_cons_self a t))
      (ih (fun i hi j hj hij =>
            hcop i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij)
          (fun i hi => hdvd i (Finset.mem_cons_of_mem hi)))

/-- Product of all odd primes `3 ≤ q ≤ Y`. -/
def oddPrimesProd (Y : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Icc 3 Y).filter Nat.Prime, q

/-- Explicit dyadic exponent `k_{d, Y} = (4 (d - 1)^{d - 1} + 4) * (lcm(1, ..., Y))^2`, ensuring
both the irreducibility threshold `4 (d - 1)^{d - 1} + 4 ≤ 2^{k_{d, Y}}` and simultaneous Euler
totient divisibility `φ(q^2) = q (q - 1) ∣ k_{d, Y}` for all odd primes `q ≤ Y`. -/
def dyadicLcmExp (d Y : ℕ) : ℕ :=
  (4 * (d - 1) ^ (d - 1) + 4) * (Nat.lcmUpto Y) ^ 2

lemma two_mul_oddPrimesProd_eq_primorial {Y : ℕ} (hY : 2 ≤ Y) :
    2 * oddPrimesProd Y = primorial Y := by
  have h2_mem : 2 ∈ (Finset.range (Y + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have herase :
      ((Finset.range (Y + 1)).filter Nat.Prime).erase 2 =
        (Finset.Icc 3 Y).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hne2, hlt, hqp⟩
      have hge2 : 2 ≤ q := hqp.two_le
      exact ⟨⟨by omega, by omega⟩, hqp⟩
    · rintro ⟨⟨hge3, hle⟩, hqp⟩
      exact ⟨by omega, by omega, hqp⟩
  unfold primorial oddPrimesProd
  rw [← Finset.mul_prod_erase _ _ h2_mem, herase]

lemma oddPrimesProd_pos_and_log_eq {Y : ℕ} (hY : 2 ≤ Y) :
    1 ≤ oddPrimesProd Y ∧
      Real.log (oddPrimesProd Y : ℝ) = Chebyshev.theta (Y : ℝ) - Real.log 2 := by
  have heq := two_mul_oddPrimesProd_eq_primorial hY
  have hp_pos : 0 < primorial Y := primorial_pos Y
  have hodd_pos : 0 < oddPrimesProd Y := by
    by_contra h0
    have hz : oddPrimesProd Y = 0 := by omega
    rw [hz, mul_zero] at heq
    omega
  refine ⟨hodd_pos, ?_⟩
  have hreal : (2 : ℝ) * (oddPrimesProd Y : ℝ) = (primorial Y : ℝ) := by
    exact_mod_cast heq
  have htheta : Chebyshev.theta (Y : ℝ) = Real.log (primorial Y : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hodd_ne : (oddPrimesProd Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hodd_pos.ne'
  rw [htheta, ← hreal, Real.log_mul (by norm_num) hodd_ne]
  ring

/-- Simultaneous Euler-totient square divisibility: for every `d ≥ 1` and `Y : ℕ`,
`(oddPrimesProd Y)^2 ∣ (2^(d * dyadicLcmExp d Y) - 1)`. -/
lemma oddPrimesProd_sq_dvd_two_pow_sub_one {d Y : ℕ} (hd : 1 ≤ d) :
    (oddPrimesProd Y) ^ 2 ∣ (2 ^ (d * dyadicLcmExp d Y) - 1) := by
  unfold oddPrimesProd
  rw [← Finset.prod_pow]
  refine finset_prod_dvd_of_pairwise_coprime _ (fun q => q ^ 2) ?_ ?_
  · intro q₁ hq₁ q₂ hq₂ hne
    have hp₁ : q₁.Prime := (Finset.mem_filter.mp hq₁).2
    have hp₂ : q₂.Prime := (Finset.mem_filter.mp hq₂).2
    exact ((Nat.coprime_primes hp₁ hp₂).mpr hne).pow 2 2
  · intro q hq
    obtain ⟨hq_icc, hq_prime⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_ge3, hq_leY⟩ := Finset.mem_Icc.mp hq_icc
    have hcop2_q : Nat.Coprime 2 q := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro hdvd
      have heq2 : q = 2 := (hq_prime.dvd_iff_eq (by decide)).mp hdvd
      omega
    have hcop2_q2 : Nat.Coprime 2 (q ^ 2) := hcop2_q.pow_right 2
    have htot : Nat.totient (q ^ 2) = q * (q - 1) := by
      rw [Nat.totient_prime_pow hq_prime (by decide : 0 < 2)]
      simp
    have hq_dvd_lcm : q ∣ Nat.lcmUpto Y :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, hq_leY⟩)
    have hq1_dvd_lcm : (q - 1) ∣ Nat.lcmUpto Y :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have htot_dvd : Nat.totient (q ^ 2) ∣ d * dyadicLcmExp d Y := by
      rw [htot]
      refine (Nat.mul_dvd_mul hq_dvd_lcm hq1_dvd_lcm).trans ?_
      rw [← sq]
      unfold dyadicLcmExp
      exact ⟨d * (4 * (d - 1) ^ (d - 1) + 4), by ring⟩
    rcases htot_dvd with ⟨r, hr⟩
    have hmod1 : 2 ^ Nat.totient (q ^ 2) ≡ 1 [MOD q ^ 2] :=
      Nat.ModEq.pow_totient hcop2_q2
    have hmod_r : 2 ^ (d * dyadicLcmExp d Y) ≡ 1 [MOD q ^ 2] := by
      rw [hr, pow_mul]
      simpa using hmod1.pow r
    have hpow_ge1 : 1 ≤ 2 ^ (d * dyadicLcmExp d Y) :=
      Nat.one_le_pow (d * dyadicLcmExp d Y) 2 (by decide)
    have _ := hd
    exact (Nat.modEq_iff_dvd' hpow_ge1).mp hmod_r.symm

private lemma sixteen_mul_add_two_le_four_pow {u : ℕ} (hu : 3 ≤ u) :
    16 * u + 2 ≤ 4 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u _ ih =>
    rw [pow_succ']
    omega

/-- Explicit Chebyshev lower bound along `Y = 16^u` (`u ≥ 3`):
`(Real.log 2 / 2) * 16^u ≤ Real.log (oddPrimesProd (16^u))`. -/
lemma log_oddPrimesProd_pow16_ge {u : ℕ} (hu : 3 ≤ u) :
    (Real.log 2 / 2) * (16 : ℝ) ^ u ≤ Real.log (oddPrimesProd (16 ^ u) : ℝ) := by
  have hY_ge2 : 2 ≤ 16 ^ u := by
    calc
      2 ≤ 16 ^ 1 := by decide
      _ ≤ 16 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
  rw [(oddPrimesProd_pos_and_log_eq hY_ge2).2]
  have hth := Chebyshev.theta_ge (16 ^ u)
  have hcast16 : ((16 ^ u : ℕ) : ℝ) = (16 : ℝ) ^ u := by push_cast; rfl
  rw [hcast16]
  have hsqrt16 : Real.sqrt ((16 : ℝ) ^ u) = (4 : ℝ) ^ u := by
    have hsq : (16 : ℝ) ^ u = ((4 : ℝ) ^ u) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hlog16 : Real.log ((16 : ℝ) ^ u) = 4 * (u : ℝ) * Real.log 2 := by
    have hp2 : (16 : ℝ) ^ u = (2 : ℝ) ^ (4 * u) := by
      rw [pow_mul]
      norm_num
    rw [hp2, Real.log_pow]
    push_cast
    ring
  have hlog16_add1 : Real.log ((16 : ℝ) ^ u + 1) ≤ (4 * (u : ℝ) + 1) * Real.log 2 := by
    have h1 : (1 : ℝ) ≤ (16 : ℝ) ^ u := one_le_pow₀ (by norm_num)
    have hle : (16 : ℝ) ^ u + 1 ≤ 2 * (16 : ℝ) ^ u := by linarith
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (by positivity), hlog16] at hlog
    linarith
  rw [hcast16, hsqrt16, hlog16] at hth
  have hind_real : 16 * (u : ℝ) + 2 ≤ (4 : ℝ) ^ u := by
    exact_mod_cast sixteen_mul_add_two_le_four_pow hu
  have h4_16 : (4 : ℝ) ^ u * (4 : ℝ) ^ u = (16 : ℝ) ^ u := by
    rw [← mul_pow]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have haux :
      (4 * (u : ℝ) + 2) + 8 * (u : ℝ) * (4 : ℝ) ^ u ≤ ((16 : ℝ) ^ u) / 2 := by
    have h1 : 4 * (u : ℝ) + 2 ≤ (4 : ℝ) ^ u := by linarith
    have h2 :
        8 * (u : ℝ) * (4 : ℝ) ^ u + (4 : ℝ) ^ u =
          ((16 * (u : ℝ) + 2) / 2) * (4 : ℝ) ^ u := by ring
    have h3 :
        ((16 * (u : ℝ) + 2) / 2) * (4 : ℝ) ^ u ≤ ((4 : ℝ) ^ u / 2) * (4 : ℝ) ^ u :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hmul_log := mul_le_mul_of_nonneg_right haux hlog2_pos.le
  have hlhs :
      ((4 * (u : ℝ) + 2) + 8 * (u : ℝ) * (4 : ℝ) ^ u) * Real.log 2 =
        (4 * (u : ℝ) + 1) * Real.log 2 + Real.log 2 +
          2 * (4 : ℝ) ^ u * (4 * (u : ℝ) * Real.log 2) := by ring
  have hrhs :
      (((16 : ℝ) ^ u) / 2) * Real.log 2 =
        (16 : ℝ) ^ u * Real.log 2 - (Real.log 2 / 2) * (16 : ℝ) ^ u := by ring
  rw [hlhs, hrhs] at hmul_log
  linarith

/-- Explicit Chebyshev upper bound on `Real.log (dyadicLcmExp d (16^u))`:
`Real.log (dyadicLcmExp d (16^u)) ≤ Real.log (4 (d - 1)^{d - 1} + 4) + 12 * 16^u`. -/
lemma log_dyadicLcmExp_pow16_le (d u : ℕ) :
    Real.log (dyadicLcmExp d (16 ^ u) : ℝ) ≤
      Real.log ((4 * (d - 1) ^ (d - 1) + 4 : ℕ) : ℝ) + 12 * (16 : ℝ) ^ u := by
  set k0 : ℕ := 4 * (d - 1) ^ (d - 1) + 4
  have hk0_pos : (0 : ℝ) < (k0 : ℝ) := by dsimp only [k0]; positivity
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto (16 ^ u) : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos (16 ^ u)
  have hcast :
      (dyadicLcmExp d (16 ^ u) : ℝ) = (k0 : ℝ) * (Nat.lcmUpto (16 ^ u) : ℝ) ^ 2 := by
    unfold dyadicLcmExp
    dsimp only [k0]
    push_cast
    rfl
  rw [hcast, Real.log_mul hk0_pos.ne' (pow_ne_zero 2 hlcm_pos.ne'), Real.log_pow]
  have hpsi_eq : Real.log (Nat.lcmUpto (16 ^ u) : ℝ) = Chebyshev.psi ((16 ^ u : ℕ) : ℝ) :=
    (Chebyshev.psi_eq_log_lcmUpto (16 ^ u)).symm
  have hpsi_le :
      Chebyshev.psi ((16 ^ u : ℕ) : ℝ) ≤ (Real.log 4 + 4) * ((16 ^ u : ℕ) : ℝ) :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
  have hlog4_le2 : Real.log 4 + 4 ≤ 6 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hcast16 : ((16 ^ u : ℕ) : ℝ) = (16 : ℝ) ^ u := by push_cast; rfl
  rw [hpsi_eq, hcast16]
  rw [hcast16] at hpsi_le
  have hpsi_6 : Chebyshev.psi ((16 : ℝ) ^ u) ≤ 6 * (16 : ℝ) ^ u :=
    hpsi_le.trans (mul_le_mul_of_nonneg_right hlog4_le2 (by positivity))
  push_cast
  linarith

/-- **Effective Bounded-Radical `log log |discr F|` Excess Over Unit Discriminant Weight**:
For every field degree `d ≥ 2`, every discriminant threshold `D_min ≥ 3`, and every additive target
`M : ℝ`, there exist an algebraic number field `F : Type` (`[Field F] [NumberField F]`) of degree
`[F : ℚ] = d` and an element `x ∈ F \ {0, 1}` satisfying simultaneously:
1. `D_min ≤ |(NumberField.discr F : ℝ)|`,
2. `logarithmicRadical x ≤ masserRamifiedLogRadical x` and
   `masserRamifiedLogRadical x ≤ Real.log (2 * (d : ℝ) * ((d : ℝ) - 1))`,
3. `(1 / (20 * (d : ℝ))) * Real.log (Real.log |(NumberField.discr F : ℝ)|) ≤ absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)`, and
4. `M ≤ absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)`.

Unlike Masser (*Proc. Amer. Math. Soc.* 130 (2002), 3141–3150), the witness field and triple are
constructed without Faltings's theorem and have `masserRamifiedLogRadical x` bounded uniformly by
`Real.log (2 d (d - 1))` independent of `|discr F|`. -/
theorem exists_effective_bounded_radical_loglog_discriminant_excess
    {d : ℕ} (hd : 2 ≤ d) {D_min : ℝ} (hD_min : 3 ≤ D_min) (M : ℝ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (x : F),
      Module.finrank ℚ F = d ∧
      x ≠ 0 ∧ x ≠ 1 ∧
      D_min ≤ |(NumberField.discr F : ℝ)| ∧
      logarithmicRadical x ≤ masserRamifiedLogRadical x ∧
      masserRamifiedLogRadical x ≤ Real.log (2 * (d : ℝ) * ((d : ℝ) - 1)) ∧
      (1 / (20 * (d : ℝ))) * Real.log (Real.log |(NumberField.discr F : ℝ)|) ≤
        absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) ∧
      M ≤ absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  -- Extract unconditional polynomial-discriminant sub-exponential abc constant at degree d
  obtain ⟨C_abc, hC_abc_pos, habc_poly⟩ :=
    fieldUniformNumberFieldAbcDiscriminantPolynomial_proved d
  set B_rad : ℝ := Real.log (2 * (d : ℝ) * ((d : ℝ) - 1))
  set W_max : ℝ := max B_rad 16
  have hW_max_ge16 : (16 : ℝ) ≤ W_max := le_max_right _ _
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  set K_rad : ℝ :=
    Real.exp (C_abc * (W_max * max (Real.log (Real.log W_max)) 0 / Real.log 16))
  set k0_nat : ℕ := 4 * (d - 1) ^ (d - 1) + 4
  set C1_d : ℝ :=
    ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) + Real.log (2 * (d : ℝ) ^ d)
  have h2dd_ge8 : (8 : ℝ) ≤ 2 * (d : ℝ) ^ d := by
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpow_ge4 : (4 : ℝ) ≤ (d : ℝ) ^ d := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
        _ ≤ (d : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) hd_ge2 d
    linarith
  have hlog_2dd_gt1 : 1 < Real.log (2 * (d : ℝ) ^ d) := by
    have hlog8 : 1 < Real.log 8 := by
      have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [this, Real.log_pow]
      push_cast
      linarith [Real.log_two_gt_d9]
    exact hlog8.trans_le (Real.log_le_log (by norm_num) h2dd_ge8)
  have hC1_pos : 0 < C1_d := by
    have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hterm1_nn : 0 ≤ ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) :=
      mul_nonneg (by linarith) (Real.log_nonneg hd1_ge1)
    dsimp only [C1_d]
    linarith
  set C2_d : ℝ :=
    Real.log (2 * (d : ℝ) * Real.log (2 * (d : ℝ) ^ d)) + Real.log (k0_nat : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Threshold Target_Y so that 16^u ≥ Target_Y guarantees all four conclusions simultaneously
  set H_target : ℝ :=
    (K_rad * D_min ^ (C_abc / (d : ℝ)) +
      ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) + 1) / Real.log 2
  set Target_Y : ℝ :=
    max (max C2_d 1)
      (max H_target
        (max (25 * (d : ℝ) * C1_d) ((2 * (d : ℝ) / Real.log 2) * (C1_d + max M 0))))
  obtain ⟨u0, hu0⟩ := exists_nat_gt Target_Y
  let u : ℕ := max 3 u0
  have hu_ge3 : 3 ≤ u := le_max_left 3 u0
  have h16u_gt : Target_Y < (16 : ℝ) ^ u := by
    have hu0_le : u0 ≤ u := le_max_right 3 u0
    have h1 : (u0 : ℝ) < (16 : ℝ) ^ u0 := by
      exact_mod_cast (show u0 < 16 ^ u0 from
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) u0))
    have h2 : (16 : ℝ) ^ u0 ≤ (16 : ℝ) ^ u := pow_le_pow_right₀ (by norm_num) hu0_le
    exact (hu0.trans h1).trans_le h2
  set k : ℕ := dyadicLcmExp d (16 ^ u)
  set z : ℕ := oddPrimesProd (16 ^ u)
  have hY_ge2 : 2 ≤ 16 ^ u := by
    calc
      2 ≤ 16 ^ 1 := by decide
      _ ≤ 16 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
  have hz_pos : 1 ≤ z := (oddPrimesProd_pos_and_log_eq hY_ge2).1
  have hlcm_ge_Y : 16 ^ u ≤ Nat.lcmUpto (16 ^ u) := by
    have hpos_Y : 1 ≤ 16 ^ u := by omega
    exact Nat.le_of_dvd (Nat.lcmUpto_pos _)
      (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hpos_Y, le_rfl⟩))
  have hk_ge_k0 : k0_nat ≤ k := by
    dsimp only [k, dyadicLcmExp, k0_nat]
    have hsq_pos : 1 ≤ (Nat.lcmUpto (16 ^ u)) ^ 2 :=
      Nat.one_le_pow 2 _ (Nat.lcmUpto_pos _)
    exact Nat.le_mul_of_pos_right _ hsq_pos
  have hk_ge_Y : 16 ^ u ≤ k := by
    have hk0_pos : 1 ≤ k0_nat := by dsimp only [k0_nat]; omega
    have hsq_ge : 16 ^ u ≤ (Nat.lcmUpto (16 ^ u)) ^ 2 := by
      calc
        16 ^ u = 16 ^ u * 1 := (mul_one _).symm
        _ ≤ Nat.lcmUpto (16 ^ u) * Nat.lcmUpto (16 ^ u) :=
            Nat.mul_le_mul hlcm_ge_Y (by omega)
        _ = (Nat.lcmUpto (16 ^ u)) ^ 2 := (sq _).symm
    dsimp only [k, dyadicLcmExp]
    calc
      16 ^ u ≤ (Nat.lcmUpto (16 ^ u)) ^ 2 := hsq_ge
      _ ≤ k0_nat * (Nat.lcmUpto (16 ^ u)) ^ 2 := Nat.le_mul_of_pos_left _ hk0_pos
  have hk_pos : 1 ≤ k := by omega
  have hm_thresh : 4 * (d - 1) ^ (d - 1) + 4 ≤ 2 ^ k :=
    hk_ge_k0.trans Nat.lt_two_pow_self.le
  have hz_dvd : z ^ 2 ∣ (2 ^ (d * k) - 1) :=
    oddPrimesProd_sq_dvd_two_pow_sub_one (by omega)
  obtain ⟨F, hField, hNF, x, hfinrank, hx0, hx1, hrad_cmp, hrad_ram, hht_ge, hdisc_drop⟩ :=
    exists_squareIndex_bounded_radical_abc_witness hd hk_pos hm_thresh hz_pos hz_dvd
  let _ : Field F := hField
  have _ : NumberField F := hNF
  -- 1) Prove D_min ≤ |(NumberField.discr F : ℝ)| from field-uniform sub-exponential abc
  have hD_ge_min : D_min ≤ |(NumberField.discr F : ℝ)| := by
    by_contra hlt
    push Not at hlt
    have hdiscr_pos : 0 < |(NumberField.discr F : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
    have habc_F := habc_poly F (le_of_eq hfinrank) x hx0 hx1
    rw [hfinrank] at habc_F
    set W_x : ℝ := max (logarithmicRadical x) 16
    have hWx_ge16 : (16 : ℝ) ≤ W_x := le_max_right _ _
    have hWx_le : W_x ≤ W_max :=
      max_le_max_right 16 (hrad_cmp.trans hrad_ram)
    have hlogWx_ge : Real.log 16 ≤ Real.log W_x :=
      Real.log_le_log (by norm_num) hWx_ge16
    have hlogWx_pos : 0 < Real.log W_x := hlog16_pos.trans_le hlogWx_ge
    have hlogWx_le : Real.log W_x ≤ Real.log W_max :=
      Real.log_le_log (by linarith) hWx_le
    have hllWx_le : Real.log (Real.log W_x) ≤ max (Real.log (Real.log W_max)) 0 :=
      (Real.log_le_log hlogWx_pos hlogWx_le).trans (le_max_left _ _)
    have hfrac_le :
        W_x * Real.log (Real.log W_x) / Real.log W_x ≤
          W_max * max (Real.log (Real.log W_max)) 0 / Real.log 16 := by
      have hll_pos : 0 < Real.log (Real.log W_x) := by
        have hlog16_gt1 : 1 < Real.log 16 := by
          have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
        exact Real.log_pos (hlog16_gt1.trans_le hlogWx_ge)
      have hnum_le :
          W_x * Real.log (Real.log W_x) ≤ W_max * max (Real.log (Real.log W_max)) 0 :=
        mul_le_mul hWx_le hllWx_le hll_pos.le (by linarith)
      exact div_le_div₀ (mul_nonneg (by linarith) (le_max_right _ _))
        hnum_le hlog16_pos hlogWx_ge
    have hexp_le :
        Real.exp (C_abc * (W_x * Real.log (Real.log W_x) / Real.log W_x)) ≤ K_rad :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfrac_le hC_abc_pos.le)
    have hrpow_le :
        |(NumberField.discr F : ℝ)| ^ (C_abc / (d : ℝ)) ≤ D_min ^ (C_abc / (d : ℝ)) :=
      Real.rpow_le_rpow hdiscr_pos.le hlt.le (div_nonneg hC_abc_pos.le hd_pos.le)
    have hht_upper :
        absoluteLogHeight x ≤ K_rad * D_min ^ (C_abc / (d : ℝ)) := by
      calc
        absoluteLogHeight x
          ≤ |(NumberField.discr F : ℝ)| ^ (C_abc / (d : ℝ)) *
              Real.exp (C_abc * (W_x * Real.log (Real.log W_x) / Real.log W_x)) := habc_F
        _ ≤ D_min ^ (C_abc / (d : ℝ)) * K_rad :=
            mul_le_mul hrpow_le hexp_le (Real.exp_pos _).le
              (Real.rpow_nonneg (by linarith) _)
        _ = K_rad * D_min ^ (C_abc / (d : ℝ)) := mul_comm _ _
    have hk_gt_H : H_target < (k : ℝ) := by
      have h1 : H_target ≤ Target_Y :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h2 : (16 : ℝ) ^ u ≤ (k : ℝ) := by exact_mod_cast hk_ge_Y
      exact (h1.trans_lt h16u_gt).trans_le h2
    have hk_log2_gt :
        K_rad * D_min ^ (C_abc / (d : ℝ)) +
            ((d : ℝ) - 1) * Real.log ((d : ℝ) - 1) + 1 <
          (k : ℝ) * Real.log 2 := by
      dsimp only [H_target] at hk_gt_H
      rwa [div_lt_iff₀ hlog2_pos] at hk_gt_H
    linarith
  -- 2) Deduce excess lower bound: h(x) - log |discr F| / d ≥ (2 / d) * log z - C1_d
  have hdiscr_pos : 0 < |(NumberField.discr F : ℝ)| := by linarith
  have hz_pos_real : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_pos
  have hlog_drop :
      Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) ≤
        (k : ℝ) * Real.log 2 + Real.log (2 * (d : ℝ) ^ d) -
          (2 / (d : ℝ)) * Real.log (z : ℝ) := by
    have hlog_prod :=
      Real.log_le_log (mul_pos (pow_pos hz_pos_real 2) hdiscr_pos) hdisc_drop
    rw [Real.log_mul (pow_ne_zero 2 hz_pos_real.ne') hdiscr_pos.ne',
      Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_prod
    push_cast at hlog_prod
    rw [div_le_iff₀ hd_pos]
    have hdiv_d : ((2 / (d : ℝ)) * Real.log (z : ℝ)) * (d : ℝ) = 2 * Real.log (z : ℝ) := by
      field_simp [hd_pos.ne']
    linarith
  have hexcess_z :
      (2 / (d : ℝ)) * Real.log (z : ℝ) - C1_d ≤
        absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) := by
    dsimp only [C1_d]
    linarith
  have hlog_z_ge : (Real.log 2 / 2) * (16 : ℝ) ^ u ≤ Real.log (z : ℝ) :=
    log_oddPrimesProd_pow16_ge hu_ge3
  have hexcess_16u :
      (Real.log 2 / (d : ℝ)) * (16 : ℝ) ^ u - C1_d ≤
        absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) := by
    have hmul :
        (2 / (d : ℝ)) * ((Real.log 2 / 2) * (16 : ℝ) ^ u) ≤
          (2 / (d : ℝ)) * Real.log (z : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_z_ge (by positivity)
    have hsimp :
        (2 / (d : ℝ)) * ((Real.log 2 / 2) * (16 : ℝ) ^ u) =
          (Real.log 2 / (d : ℝ)) * (16 : ℝ) ^ u := by ring
    rw [hsimp] at hmul
    linarith
  -- 3) Upper-bound log log |discr F| ≤ 13 * 16^u
  have hll_discr_le : Real.log (Real.log |(NumberField.discr F : ℝ)|) ≤ 13 * (16 : ℝ) ^ u := by
    have hz2_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hz_pos)
    have hdiscr_le_raw :
        |(NumberField.discr F : ℝ)| ≤ (2 * (d : ℝ) ^ d * (2 : ℝ) ^ k) ^ d := by
      calc
        |(NumberField.discr F : ℝ)|
          = 1 * |(NumberField.discr F : ℝ)| := (one_mul _).symm
        _ ≤ (z : ℝ) ^ 2 * |(NumberField.discr F : ℝ)| :=
            mul_le_mul_of_nonneg_right hz2_ge1 hdiscr_pos.le
        _ ≤ (2 * (d : ℝ) ^ d * (2 : ℝ) ^ k) ^ d := hdisc_drop
    have hlog_discr_le :
        Real.log |(NumberField.discr F : ℝ)| ≤
          2 * (d : ℝ) * Real.log (2 * (d : ℝ) ^ d) * (k : ℝ) := by
      have hl := Real.log_le_log hdiscr_pos hdiscr_le_raw
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hsum_le :
          Real.log (2 * (d : ℝ) ^ d) + (k : ℝ) * Real.log 2 ≤
            2 * Real.log (2 * (d : ℝ) ^ d) * (k : ℝ) := by
        have h1 : Real.log (2 * (d : ℝ) ^ d) ≤ Real.log (2 * (d : ℝ) ^ d) * (k : ℝ) :=
          le_mul_of_one_le_right (by linarith) hk_ge1
        have h2 : (k : ℝ) * Real.log 2 ≤ Real.log (2 * (d : ℝ) ^ d) * (k : ℝ) := by
          calc
            (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hlog2_lt1 (by positivity)
            _ ≤ (k : ℝ) * Real.log (2 * (d : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_left hlog_2dd_gt1.le (by positivity)
            _ = Real.log (2 * (d : ℝ) ^ d) * (k : ℝ) := mul_comm _ _
        linarith
      calc
        Real.log |(NumberField.discr F : ℝ)|
          ≤ (d : ℝ) * (Real.log (2 * (d : ℝ) ^ d) + (k : ℝ) * Real.log 2) := hl
        _ ≤ (d : ℝ) * (2 * Real.log (2 * (d : ℝ) ^ d) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le hd_pos.le
        _ = 2 * (d : ℝ) * Real.log (2 * (d : ℝ) ^ d) * (k : ℝ) := by ring
    have hlog_discr_pos : 0 < Real.log |(NumberField.discr F : ℝ)| :=
      Real.log_pos (by linarith : 1 < |(NumberField.discr F : ℝ)|)
    have hll := Real.log_le_log hlog_discr_pos hlog_discr_le
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hfac_pos : 0 < 2 * (d : ℝ) * Real.log (2 * (d : ℝ) ^ d) :=
      mul_pos (mul_pos (by norm_num) hd_pos) (by linarith)
    rw [Real.log_mul hfac_pos.ne' hk_pos_real.ne'] at hll
    have hlog_k_le := log_dyadicLcmExp_pow16_le d u
    have hC2_le_16u : C2_d ≤ (16 : ℝ) ^ u := by
      have : C2_d ≤ Target_Y := (le_max_left _ _).trans (le_max_left _ _)
      exact this.trans h16u_gt.le
    dsimp only [C2_d, k, k0_nat] at hC2_le_16u hll hlog_k_le ⊢
    linarith
  -- 4) Conclude both (1 / (20 d)) * log log |discr F| ≤ excess and M ≤ excess
  have hloglog_bound :
      (1 / (20 * (d : ℝ))) * Real.log (Real.log |(NumberField.discr F : ℝ)|) ≤
        absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) := by
    have h25_le : 25 * (d : ℝ) * C1_d ≤ (16 : ℝ) ^ u := by
      have : 25 * (d : ℝ) * C1_d ≤ Target_Y :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact this.trans h16u_gt.le
    have hgap : (1 / 25 : ℝ) ≤ Real.log 2 - 13 / 20 := by
      linarith [Real.log_two_gt_d9]
    have hC1_le_gap :
        (d : ℝ) * C1_d ≤ (Real.log 2 - 13 / 20) * (16 : ℝ) ^ u := by
      calc
        (d : ℝ) * C1_d = (1 / 25 : ℝ) * (25 * (d : ℝ) * C1_d) := by ring
        _ ≤ (1 / 25 : ℝ) * (16 : ℝ) ^ u :=
            mul_le_mul_of_nonneg_left h25_le (by norm_num)
        _ ≤ (Real.log 2 - 13 / 20) * (16 : ℝ) ^ u :=
            mul_le_mul_of_nonneg_right hgap (by positivity)
    have hdiv_d :
        (13 / (20 * (d : ℝ))) * (16 : ℝ) ^ u ≤
          (Real.log 2 / (d : ℝ)) * (16 : ℝ) ^ u - C1_d := by
      rw [le_sub_iff_add_le]
      have h1 :
          (13 / (20 * (d : ℝ))) * (16 : ℝ) ^ u + C1_d =
            ((13 / 20 : ℝ) * (16 : ℝ) ^ u + (d : ℝ) * C1_d) / (d : ℝ) := by
        field_simp [hd_pos.ne']
      have h2 :
          (Real.log 2 / (d : ℝ)) * (16 : ℝ) ^ u =
            (Real.log 2 * (16 : ℝ) ^ u) / (d : ℝ) := by ring
      rw [h1, h2, div_le_div_iff_of_pos_right hd_pos]
      have hring :
          (Real.log 2 - 13 / 20) * (16 : ℝ) ^ u =
            Real.log 2 * (16 : ℝ) ^ u - (13 / 20 : ℝ) * (16 : ℝ) ^ u := by ring
      linarith
    have hll_scaled :
        (1 / (20 * (d : ℝ))) * Real.log (Real.log |(NumberField.discr F : ℝ)|) ≤
          (13 / (20 * (d : ℝ))) * (16 : ℝ) ^ u := by
      have hmul := mul_le_mul_of_nonneg_left hll_discr_le (show 0 ≤ 1 / (20 * (d : ℝ)) by positivity)
      exact hmul.trans_eq (by ring)
    exact (hll_scaled.trans hdiv_d).trans hexcess_16u
  have hM_bound :
      M ≤ absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) := by
    have hM_le_16u : (2 * (d : ℝ) / Real.log 2) * (C1_d + max M 0) ≤ (16 : ℝ) ^ u := by
      have : (2 * (d : ℝ) / Real.log 2) * (C1_d + max M 0) ≤ Target_Y :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact this.trans h16u_gt.le
    have hmul := mul_le_mul_of_nonneg_left hM_le_16u (show 0 ≤ Real.log 2 / (d : ℝ) by positivity)
    have hlhs_eq :
        (Real.log 2 / (d : ℝ)) * ((2 * (d : ℝ) / Real.log 2) * (C1_d + max M 0)) =
          2 * (C1_d + max M 0) := by
      field_simp [hd_pos.ne', hlog2_pos.ne']
    rw [hlhs_eq] at hmul
    have hM_le_max : M ≤ max M 0 := le_max_left M 0
    have hmax_nn : 0 ≤ max M 0 := le_max_right M 0
    linarith
  exact ⟨F, hField, hNF, x, hfinrank, hx0, hx1, hD_ge_min, hrad_cmp, hrad_ram,
    hloglog_bound, hM_bound⟩

/-! ## Section 5: Refutation of `κ_disc ≤ 1` Under Arbitrary Radical Penalties and Conditional Infimum -/

/-- Discreteness of `logarithmicRadical x` and `masserRamifiedLogRadical x` at fixed field degree
`d ≥ 1`: whenever `[K : ℚ] = d`, `x ∈ K \ {0, 1}`, and `masserRamifiedLogRadical x ≤ Real.log B`
(`1 ≤ B : ℕ`), both `logarithmicRadical x` and `masserRamifiedLogRadical x` lie in the finite grid
`{(Real.log n) / d | n ∈ Finset.Icc 1 (B ^ d)}`. -/
lemma radicals_mem_finite_log_grid {K : Type*} [Field K] [NumberField K]
    {d B : ℕ} (hd : 1 ≤ d) (hB : 1 ≤ B) (hfin : Module.finrank ℚ K = d)
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hrad_le : masserRamifiedLogRadical x ≤ Real.log (B : ℝ)) :
    let grid : Finset ℝ :=
      (Finset.Icc 1 (B ^ d)).image (fun n : ℕ => Real.log (n : ℝ) / (d : ℝ))
    logarithmicRadical x ∈ grid ∧ masserRamifiedLogRadical x ∈ grid := by
  intro grid
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  -- Part 1: logarithmicRadical x ∈ grid
  have hunram : logarithmicRadical x ∈ grid := by
    let N_unram : ℕ :=
      ∏ v ∈ abcFinSupport x hx0 hx1, Ideal.absNorm v.maximalIdeal.asIdeal
    have hN_pos : 1 ≤ N_unram := by
      refine Finset.one_le_prod fun v _ => ?_
      exact le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
    have hlog_eq : logarithmicRadical x = Real.log (N_unram : ℝ) / (d : ℝ) := by
      have hsum := finrank_mul_logarithmicRadical_eq hx0 hx1
      rw [hfin] at hsum
      rw [eq_div_iff hd_pos.ne', mul_comm, hsum]
      dsimp only [N_unram]
      push_cast
      rw [Real.log_prod]
      intro v _
      have : 0 < Ideal.absNorm v.maximalIdeal.asIdeal :=
        zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
      exact Nat.cast_ne_zero.mpr this.ne'
    have hle_B : logarithmicRadical x ≤ Real.log (B : ℝ) :=
      (logarithmicRadical_le_masserRamifiedLogRadical hx0 hx1).trans hrad_le
    have hN_le : N_unram ≤ B ^ d := by
      rw [hlog_eq, div_le_iff₀ hd_pos, mul_comm, ← Real.log_pow] at hle_B
      have hN_real : (N_unram : ℝ) ≤ ((B ^ d : ℕ) : ℝ) := by
        push_cast
        exact (Real.log_le_log_iff (by exact_mod_cast hN_pos) (pow_pos hB_pos d)).mp hle_B
      exact_mod_cast hN_real
    exact Finset.mem_image.mpr ⟨N_unram, Finset.mem_Icc.mpr ⟨hN_pos, hN_le⟩, hlog_eq.symm⟩
  -- Part 2: masserRamifiedLogRadical x ∈ grid
  have hram : masserRamifiedLogRadical x ∈ grid := by
    let e_ram : NumberField.FinitePlace K → ℕ := fun v =>
      (-WithZero.log (v.maximalIdeal.valuation K
        (ringChar (𝓞 K ⧸ v.maximalIdeal.asIdeal) : K))).toNat
    let N_ram : ℕ :=
      ∏ v ∈ abcFinSupport x hx0 hx1, (Ideal.absNorm v.maximalIdeal.asIdeal) ^ (e_ram v)
    have hN_pos : 1 ≤ N_ram := by
      refine Finset.one_le_prod fun v _ => ?_
      refine Nat.one_le_pow _ _ ?_
      exact zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
    have hlog_eq : masserRamifiedLogRadical x = Real.log (N_ram : ℝ) / (d : ℝ) := by
      have hsum := finrank_mul_masserRamifiedLogRadical_eq hx0 hx1
      rw [hfin] at hsum
      rw [eq_div_iff hd_pos.ne', mul_comm, hsum]
      dsimp only [N_ram]
      push_cast
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun v _ => ?_
        set p : ℕ := ringChar (𝓞 K ⧸ v.maximalIdeal.asIdeal)
        obtain ⟨hp_prime, _, hram_ge1⟩ :=
          heightOneSpectrum_ringChar_prime_and_ramification_ge_one v.maximalIdeal
        have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        have hv_p := (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).2.1 hpK_ne
        rw [hv_p, ← zpow_neg, Real.log_zpow, Real.log_pow]
        have htoNat :
            ((e_ram v : ℕ) : ℝ) =
              ((-WithZero.log (v.maximalIdeal.valuation K (p : K)) : ℤ) : ℝ) := by
          dsimp only [e_ram, p]
          have hnn : 0 ≤ -WithZero.log (v.maximalIdeal.valuation K
              (ringChar (𝓞 K ⧸ v.maximalIdeal.asIdeal) : K)) :=
            le_trans zero_le_one hram_ge1
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [htoNat]
      · intro v _
        have : 0 < Ideal.absNorm v.maximalIdeal.asIdeal :=
          zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr this.ne')
    have hN_le : N_ram ≤ B ^ d := by
      have hle_B := hrad_le
      rw [hlog_eq, div_le_iff₀ hd_pos, mul_comm, ← Real.log_pow] at hle_B
      have hN_real : (N_ram : ℝ) ≤ ((B ^ d : ℕ) : ℝ) := by
        push_cast
        exact (Real.log_le_log_iff (by exact_mod_cast hN_pos) (pow_pos hB_pos d)).mp hle_B
      exact_mod_cast hN_real
    exact Finset.mem_image.mpr ⟨N_ram, Finset.mem_Icc.mpr ⟨hN_pos, hN_le⟩, hlog_eq.symm⟩
  exact ⟨hunram, hram⟩

/-- **Refutation of Discriminant Weight `κ_disc ≤ 1` Under Arbitrary (Nonlinear) Radical Penalties
on `masserRamifiedLogRadical`**:
For every degree `d ≥ 2`, every discriminant weight `κ_disc ≤ 1` (including `κ_disc = 1`), and
every arbitrary function `Φ : ℝ → ℝ` (without monotonicity or continuity assumptions), there exist
a degree-`d` number field `F` and `x ∈ F \ {0, 1}` violating
`absoluteLogHeight x ≤ Φ (masserRamifiedLogRadical x) + κ_disc * (Real.log |discr F| / d)`. -/
theorem not_degree_uniform_abc_le_unit_discriminant_weight_any_ramified_radical_fn
    {d : ℕ} (hd : 2 ≤ d) {κ_disc : ℝ} (hκ : κ_disc ≤ 1) (Φ : ℝ → ℝ) :
    ¬ (∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
        ∀ x : F, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤
            Φ (masserRamifiedLogRadical x) +
              κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ))) := by
  intro hall
  set B_nat : ℕ := 2 * d * (d - 1)
  have hB_ge1 : 1 ≤ B_nat := by
    have : 0 < B_nat := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
    omega
  let grid : Finset ℝ :=
    (Finset.Icc 1 (B_nat ^ d)).image (fun n : ℕ => Real.log (n : ℝ) / (d : ℝ))
  have hgrid_ne : grid.Nonempty := by
    refine ⟨Real.log (1 : ℝ) / (d : ℝ), Finset.mem_image.mpr ⟨1, ?_, by simp⟩⟩
    exact Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow d B_nat hB_ge1⟩
  set M_Φ : ℝ := grid.sup' hgrid_ne Φ
  obtain ⟨F, hField, hNF, x, hfinrank, hx0, hx1, hD_ge3, _, hrad_ram, _, hM_excess⟩ :=
    exists_effective_bounded_radical_loglog_discriminant_excess hd (le_rfl : (3 : ℝ) ≤ 3) (M_Φ + 1)
  let _ : Field F := hField
  have _ : NumberField F := hNF
  have hspec := hall F hfinrank x hx0 hx1
  have hB_cast : (B_nat : ℝ) = 2 * (d : ℝ) * ((d : ℝ) - 1) := by
    dsimp only [B_nat]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hB_cast] at hrad_ram
  have hmem_ram : masserRamifiedLogRadical x ∈ grid :=
    (radicals_mem_finite_log_grid (by omega) hB_ge1 hfinrank hx0 hx1 hrad_ram).2
  have hΦ_le : Φ (masserRamifiedLogRadical x) ≤ M_Φ :=
    Finset.le_sup' Φ hmem_ram
  have hdisc_nn : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg d)
  have hκ_le :
      κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) ≤
        Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) :=
    mul_le_of_le_one_left hdisc_nn hκ
  linarith

/-- **Refutation of Discriminant Weight `κ_disc ≤ 1` Under Arbitrary (Nonlinear) Radical Penalties
on `logarithmicRadical`**:
For every degree `d ≥ 2`, every discriminant weight `κ_disc ≤ 1` (including `κ_disc = 1`), and
every arbitrary function `Φ : ℝ → ℝ`, there exist a degree-`d` number field `F` and
`x ∈ F \ {0, 1}` violating
`absoluteLogHeight x ≤ Φ (logarithmicRadical x) + κ_disc * (Real.log |discr F| / d)`. -/
theorem not_degree_uniform_abc_le_unit_discriminant_weight_any_radical_fn
    {d : ℕ} (hd : 2 ≤ d) {κ_disc : ℝ} (hκ : κ_disc ≤ 1) (Φ : ℝ → ℝ) :
    ¬ (∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
        ∀ x : F, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤
            Φ (logarithmicRadical x) +
              κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ))) := by
  intro hall
  set B_nat : ℕ := 2 * d * (d - 1)
  have hB_ge1 : 1 ≤ B_nat := by
    have : 0 < B_nat := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
    omega
  let grid : Finset ℝ :=
    (Finset.Icc 1 (B_nat ^ d)).image (fun n : ℕ => Real.log (n : ℝ) / (d : ℝ))
  have hgrid_ne : grid.Nonempty := by
    refine ⟨Real.log (1 : ℝ) / (d : ℝ), Finset.mem_image.mpr ⟨1, ?_, by simp⟩⟩
    exact Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow d B_nat hB_ge1⟩
  set M_Φ : ℝ := grid.sup' hgrid_ne Φ
  obtain ⟨F, hField, hNF, x, hfinrank, hx0, hx1, hD_ge3, _, hrad_ram, _, hM_excess⟩ :=
    exists_effective_bounded_radical_loglog_discriminant_excess hd (le_rfl : (3 : ℝ) ≤ 3) (M_Φ + 1)
  let _ : Field F := hField
  have _ : NumberField F := hNF
  have hspec := hall F hfinrank x hx0 hx1
  have hB_cast : (B_nat : ℝ) = 2 * (d : ℝ) * ((d : ℝ) - 1) := by
    dsimp only [B_nat]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hB_cast] at hrad_ram
  have hmem_unram : logarithmicRadical x ∈ grid :=
    (radicals_mem_finite_log_grid (by omega) hB_ge1 hfinrank hx0 hx1 hrad_ram).1
  have hΦ_le : Φ (logarithmicRadical x) ≤ M_Φ :=
    Finset.le_sup' Φ hmem_unram
  have hdisc_nn : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg d)
  have hκ_le :
      κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) ≤
        Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) :=
    mul_le_of_le_one_left hdisc_nn hκ
  linarith

/-- Linear specialization: for every `d ≥ 2`, every `C_rad, C_add : ℝ`, and every `κ_disc ≤ 1`
(including `κ_disc = 1`), no degree-uniform linear bound with discriminant weight `κ_disc` holds. -/
theorem not_degree_uniform_abc_le_unit_discriminant_weight
    {d : ℕ} (hd : 2 ≤ d) (C_rad κ_disc C_add : ℝ) (hκ : κ_disc ≤ 1) :
    ¬ (∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
        ∀ x : F, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤
            C_rad * logarithmicRadical x +
              κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + C_add) := by
  intro hall
  apply not_degree_uniform_abc_le_unit_discriminant_weight_any_radical_fn hd hκ
    (fun r => C_rad * r + C_add)
  intro F _ _ hfin x hx0 hx1
  have h := hall F hfin x hx0 hx1
  linarith

/-- Unconditional refutation of `AlpogeSharpAbcInequalityAt d ε C` (`AbcInequalityFields.lean`) for
all degrees `d ≥ 2`, all `ε ≤ 0` (including the critical boundary `ε = 0`), and all `C : ℝ`. -/
theorem not_alpogeSharpAbcInequalityAt_of_nonpos_eps
    {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : ε ≤ 0) (C : ℝ) :
    ¬ AlpogeSharpAbcInequalityAt d ε C := by
  intro habc
  apply not_degree_uniform_abc_le_unit_discriminant_weight hd (1 + ε) (1 + ε) C (by linarith)
  intro F _ _ hfin x hx0 hx1
  have h := habc F hfin x hx0 hx1
  linarith

/-- Set of admissible linear discriminant weights `κ_disc : ℝ` at fixed field degree `d`. -/
def admissibleDiscriminantWeights (d : ℕ) : Set ℝ :=
  {κ_disc : ℝ | ∃ C_rad C_add : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
      ∀ x : F, x ≠ 0 → x ≠ 1 →
        absoluteLogHeight x ≤
          C_rad * logarithmicRadical x +
            κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + C_add}

/-- **Unconditional Strict Lower Bound on Admissible Discriminant Weights**:
For every degree `d ≥ 2`, every admissible linear discriminant weight `κ ∈ admissibleDiscriminantWeights d`
satisfies `1 < κ` (`admissibleDiscriminantWeights d ⊆ Set.Ioi 1`). -/
theorem admissibleDiscriminantWeights_subset_Ioi_one {d : ℕ} (hd : 2 ≤ d) :
    admissibleDiscriminantWeights d ⊆ Set.Ioi 1 := by
  rintro κ ⟨C_rad, C_add, hall⟩
  rw [Set.mem_Ioi]
  by_contra hnot
  push Not at hnot
  exact not_degree_uniform_abc_le_unit_discriminant_weight hd C_rad κ C_add hnot hall

/-- **Conditional Infimum Characterization Under `FieldUniformLinearAbcConjecture`**:
Assuming `FieldUniformLinearAbcConjecture` (from
`TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.Questions`), for every degree `d ≥ 2`,
`(admissibleDiscriminantWeights d).Nonempty` and `sInf (admissibleDiscriminantWeights d) = 1`. -/
theorem sInf_admissibleDiscriminantWeights_eq_one_of_fieldUniformLinearAbc
    (hConj : FieldUniformLinearAbcConjecture) {d : ℕ} (hd : 2 ≤ d) :
    (admissibleDiscriminantWeights d).Nonempty ∧
      sInf (admissibleDiscriminantWeights d) = 1 := by
  have hmem_one_add : ∀ {ε : ℝ}, 0 < ε → 1 + ε ∈ admissibleDiscriminantWeights d := by
    intro ε hε
    obtain ⟨C, _, hC⟩ := hConj d ε hε
    refine ⟨1 + ε, C, fun F _ _ hfin x hx0 hx1 => ?_⟩
    have h := hC F (le_of_eq hfin) x hx0 hx1
    rw [hfin] at h
    linarith
  have hne : (admissibleDiscriminantWeights d).Nonempty :=
    ⟨1 + 1, hmem_one_add zero_lt_one⟩
  have hbdd : BddBelow (admissibleDiscriminantWeights d) := by
    refine ⟨1, fun κ hκ => ?_⟩
    exact le_of_lt (admissibleDiscriminantWeights_subset_Ioi_one hd hκ)
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    set ε : ℝ := (sInf (admissibleDiscriminantWeights d) - 1) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hle := csInf_le hbdd (hmem_one_add hε_pos)
    dsimp only [ε] at hle
    linarith
  · refine le_csInf hne fun κ hκ => ?_
    exact le_of_lt (admissibleDiscriminantWeights_subset_Ioi_one hd hκ)

end TruthMines.VeroneseSubspaceSplittingAndUniformAbc
