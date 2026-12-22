module

public import TruthMines.NumberFieldBsdRegulatorAndPeriods.NumberFieldHeightsAndPeriods
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.RationalEuler
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoPrimitiveTwist
public import TruthMines.Core.NumberTheory.Arith.Local.Defs
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.Padics.PadicVal.Defs

/-!
# Definitions for `5`-Part Strong BSD of the `11a` Isogeny Class Over Cyclic Quintic Fields

Core definitions for `TruthMines.QuinticX011FivePartBsd`:

1. **Cyclic Quintic Subfields `CyclicQuinticField ℓ ⊂ ℚ(ζ_ℓ)^+`**:
   Realized inside `IntermediateField ℚ ℂ` as `ℚ⟮quinticGaussPeriod ℓ⟯` via the degree-`5` Gauss
   period `η_ℓ = ∑_{u ∈ ((ℤ/ℓℤ)ˣ)^5} exp(2πi u / ℓ)`, with an unconditional `NumberField`
   instance for every `ℓ ≠ 0`.
2. **The Non-CM Prime-Conductor `11a` `5`-Isogeny Class**:
   Minimal global Weierstrass models `curve11a1` ($X_0(11)$, Cremona `11a1` / LMFDB `11.a2`),
   `curve11a2` (Cremona `11a2` / LMFDB `11.a1`), and `curve11a3` ($X_1(11)$, Cremona `11a3` /
   LMFDB `11.a3`), together with `CyclotomicFiveSubfield = ℚ(ζ_5)`, `primeOneSubZeta5 = (1 - ζ_5)`,
   mod-`5` discrete logarithm `modElevenLog5 : ℕ → ZMod 5` with base `2 ∈ 𝔽_{11}ˣ`, and entire
   Dirichlet-character twisted Hasse–Weil `L`-functions `HasEntireDirichletTwistedL` and Birch–Stevens
   algebraic `L`-values `birchStevensAlgLValue`.
3. **Number-Field Weak BSD and `p`-Part Strong BSD**:
   Global/local minimal Weierstrass models, DVR Tamagawa component indices `dvrLocalTamagawa` and
   `numberFieldGlobalTamagawa`, `VariableChange K`-invariant archimedean Néron period
   `numberFieldArchimedeanPeriod`, continuous Galois-cohomological Tate–Shafarevich group
   `numberFieldTateShafarevich` and `p`-primary subgroup `numberFieldShaPrimary` (imposing triviality
   at every non-archimedean completion `localGal K ι` and every real archimedean place), and the
   exact predicates `NumberFieldWeakBsdFor`, `NumberFieldStrongBsdFor`, and
   `NumberFieldStrongBsdAtPrimeFor`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter Topology Polynomial NumberField MeasureTheory
open WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.UniversalBsdRegulatorAndPeriods (realPeriod)
open TruthMines.NumberFieldBsdRegulatorAndPeriods
open scoped BigOperators Matrix Topology ZMod

namespace TruthMines.QuinticX011FivePartBsd

/-! ## Section 1: Cyclic Quintic Subfields `K_ℓ ⊂ ℚ(ζ_ℓ)^+` and `ℚ(ζ_5)` -/

/-- Canonical complex `n`-th root of unity `ζ_n = exp(2πi / n) ∈ ℂ`. -/
def cycloRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

theorem cycloRoot_pow (n : ℕ) [NeZero n] : cycloRoot n ^ n = 1 := by
  unfold cycloRoot
  rw [← Complex.exp_nat_mul]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmul : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := mul_div_cancel₀ _ hn
  rw [hmul]
  exact Complex.exp_two_pi_mul_I

theorem isIntegral_cycloRoot (n : ℕ) [NeZero n] : IsIntegral ℚ (cycloRoot n) := by
  refine ⟨X ^ n - 1, monic_X_pow_sub_C 1 (NeZero.ne n), ?_⟩
  simp [cycloRoot_pow n]

/-- Subgroup `H_5(ℓ) = ((ℤ/ℓℤ)ˣ)^5` of fifth powers in `(ZMod ℓ)ˣ`. -/
def fifthPowerUnits (ℓ : ℕ) : Subgroup (ZMod ℓ)ˣ :=
  (powMonoidHom (α := (ZMod ℓ)ˣ) 5).range

/-- Degree-`5` Gauss period `η_ℓ = ∑_{u ∈ H_5(ℓ)} ζ_ℓ^u ∈ ℂ`. When `ℓ` is a prime with
`ℓ ≡ 1 (mod 5)`, `η_ℓ` is totally real and generates the unique cyclic quintic subfield
`K_ℓ ⊂ ℚ(ζ_ℓ)^+`. -/
def quinticGaussPeriod (ℓ : ℕ) : ℂ :=
  letI := Classical.decPred (fun u : (ZMod ℓ)ˣ ↦ u ∈ fifthPowerUnits ℓ)
  ∑ u ∈ (Finset.univ : Finset (ZMod ℓ)ˣ).filter (fun u ↦ u ∈ fifthPowerUnits ℓ),
    cycloRoot ℓ ^ (u : ZMod ℓ).val

theorem isIntegral_quinticGaussPeriod (ℓ : ℕ) [NeZero ℓ] :
    IsIntegral ℚ (quinticGaussPeriod ℓ) := by
  classical
  unfold quinticGaussPeriod
  refine IsIntegral.sum _ fun u _ ↦ ?_
  exact (isIntegral_cycloRoot ℓ).pow _

/-- The cyclic quintic number field `K_ℓ = ℚ(η_ℓ) : IntermediateField ℚ ℂ`. -/
def CyclicQuinticField (ℓ : ℕ) : IntermediateField ℚ ℂ :=
  ℚ⟮quinticGaussPeriod ℓ⟯

instance instNumberFieldCyclicQuinticField (ℓ : ℕ) [NeZero ℓ] :
    NumberField (CyclicQuinticField ℓ) := by
  let : FiniteDimensional ℚ (CyclicQuinticField ℓ) :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_quinticGaussPeriod ℓ)
  exact NumberField.of_module_finite ℚ (CyclicQuinticField ℓ)

/-- The fifth cyclotomic subfield `ℚ(ζ_5) : IntermediateField ℚ ℂ`. -/
def CyclotomicFiveSubfield : IntermediateField ℚ ℂ :=
  ℚ⟮cycloRoot 5⟯

instance instNumberFieldCyclotomicFiveSubfield : NumberField CyclotomicFiveSubfield := by
  let : FiniteDimensional ℚ CyclotomicFiveSubfield :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_cycloRoot 5)
  exact NumberField.of_module_finite ℚ CyclotomicFiveSubfield

/-- The primitive fifth root of unity `ζ_5` inside `𝓞 ℚ(ζ_5)`. -/
def zeta5Int : 𝓞 CyclotomicFiveSubfield :=
  ⟨⟨cycloRoot 5, IntermediateField.mem_adjoin_simple_self ℚ (cycloRoot 5)⟩, by
    refine ⟨X ^ 5 - 1, monic_X_pow_sub_C 1 (by decide), ?_⟩
    apply Subtype.ext
    simp [cycloRoot_pow 5]⟩

/-- The unique prime ideal `(1 - ζ_5)` above `5` in `𝓞 ℚ(ζ_5)`. -/
def primeOneSubZeta5 : Ideal (𝓞 CyclotomicFiveSubfield) :=
  Ideal.span {1 - zeta5Int}

/-- Mod-`5` discrete logarithm `log_{11}(n) ∈ ZMod 5` with respect to the primitive root
`2 ∈ (ℤ/11ℤ)ˣ`: for `n ≡ 2^k (mod 11)` (`0 ≤ k < 10`), `modElevenLog5 n = (k : ZMod 5)`
(and `0` if `11 ∣ n`). -/
def modElevenLog5 (n : ℕ) : ZMod 5 :=
  match n % 11 with
  | 1 => 0
  | 2 => 1
  | 4 => 2
  | 8 => 3
  | 5 => 4
  | 10 => 0
  | 9 => 1
  | 7 => 2
  | 3 => 3
  | 6 => 4
  | _ => 0

/-- Split condition for the prime `11` in `CyclicQuinticField ℓ`: for a prime `ℓ ≡ 1 (mod 5)`
(`ℓ ≠ 11`), `11` splits completely into `5` degree-`1` primes of `𝓞 (CyclicQuinticField ℓ)` iff
`11` is a fifth power modulo `ℓ`, i.e., `(11 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1`. -/
def ElevenSplitsInQuintic (ℓ : ℕ) : Prop :=
  ((11 : ZMod ℓ) ^ ((ℓ - 1) / 5)) = 1

/-! ## Section 2: The Non-CM Prime-Conductor `11a` `5`-Isogeny Class and Twisted `L`-Values -/

/-- The modular curve $X_0(11)$ (Cremona `11a1`, LMFDB `11.a2`):
$y^2 + y = x^3 - x^2 - 10 x - 20$, with $\Delta = -11^5$, $c_4 = 496$, $j = -2^{12} \cdot 31^3 / 11$. -/
def curve11a1 : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -1
  a₃ := 1
  a₄ := -10
  a₆ := -20

/-- The unique curve in the `11a` `5`-isogeny class with trivial rational torsion
(Cremona `11a2`, LMFDB `11.a1`):
$y^2 + y = x^3 - x^2 - 7820 x - 263580$, with $\Delta = -11$, $c_4 = 375376$. -/
def curve11a2 : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -1
  a₃ := 1
  a₄ := -7820
  a₆ := -263580

/-- The modular curve $X_1(11)$ (Cremona `11a3`, LMFDB `11.a3`):
$y^2 + y = x^3 - x^2$, with $\Delta = -11$, $c_4 = 16$, $j = -2^{12} / 11$. -/
def curve11a3 : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -1
  a₃ := 1
  a₄ := 0
  a₆ := 0

theorem curve11a1_Δ : curve11a1.Δ = -161051 := by
  norm_num [curve11a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem curve11a2_Δ : curve11a2.Δ = -11 := by
  norm_num [curve11a2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem curve11a3_Δ : curve11a3.Δ = -11 := by
  norm_num [curve11a3, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance instIsEllipticCurve11a1 : curve11a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, curve11a1_Δ]
  exact IsUnit.mk0 _ (by norm_num)

instance instIsEllipticCurve11a2 : curve11a2.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, curve11a2_Δ]
  exact IsUnit.mk0 _ (by norm_num)

instance instIsEllipticCurve11a3 : curve11a3.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, curve11a3_Δ]
  exact IsUnit.mk0 _ (by norm_num)

/-- Generator `T₁ = (5, 5)` of the rational `5`-torsion subgroup `X₀(11)(ℚ)_tors ≅ ℤ/5ℤ`. -/
def point11a1Torsion : curve11a1.toAffine.Point :=
  Point.some 5 5 ((curve11a1.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curve11a1]))

/-- Generator `T₀ = (0, 0)` of the rational `5`-torsion subgroup `X₁(11)(ℚ)_tors ≅ ℤ/5ℤ`. -/
def point11a3Torsion : curve11a3.toAffine.Point :=
  Point.some 0 0 ((curve11a3.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curve11a3]))

/-- Automorphic Dirichlet-twisted `L`-series `L_a(W, χ, s) = ∑_{n ≥ 1} χ(n) a_n(W) n^{-s}` of a
rational Weierstrass curve `W : WeierstrassCurve ℚ` by a Dirichlet character `χ` of modulus `m`. -/
def dirichletTwistedLSeries (W : WeierstrassCurve ℚ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  LSeries (fun n : ℕ ↦ χ n * (W.LFunction n : ℂ)) s

/-- Entire analytic continuation of the Dirichlet-twisted Hasse–Weil `L`-series `L_a(W, χ, s)` from
the absolute convergence half-plane `{s ∈ ℂ | 3 / 2 < Re(s)}`. -/
def HasEntireDirichletTwistedL (W : WeierstrassCurve ℚ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (L_χ : ℂ → ℂ) : Prop :=
  Differentiable ℂ L_χ ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L_χ s = dirichletTwistedLSeries W χ s

/-- Birch–Stevens algebraic twisted central `L`-value
`𝓛(W, χ) = gaussSum χ⁻¹ ZMod.stdAddChar * L_χ(1) / realPeriod W ∈ ℂ` attached to an entire
analytic continuation `L_χ` of `L_a(W, χ, s)` for an even primitive Dirichlet character `χ` of
conductor `m` coprime to the conductor of `W` (matching Birch 1968 and Wiersema–Wuthrich,
*Doc. Math.* **27** (2022), eq. (1), up to `χ ↔ χ⁻¹` between arithmetic and geometric Frobenius). -/
def birchStevensAlgLValue (W : WeierstrassCurve ℚ) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (L_χ : ℂ → ℂ) : ℂ :=
  gaussSum χ⁻¹ ZMod.stdAddChar * L_χ 1 / (realPeriod W : ℂ)

/-! ## Section 3: Minimal Models, Tamagawa Numbers, Archimedean Periods, Cohomological `Ш`, and Number-Field BSD -/

/-- A Weierstrass equation `E : WeierstrassCurve K` over a number field `K` is a global minimal
model over `𝓞 K` if its base change to every `v`-adic completion `v.adicCompletion K` is minimal
over `v.adicCompletionIntegers K`. -/
def IsNumberFieldGlobalMinimalModel {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K),
    WeierstrassCurve.IsMinimal (v.adicCompletionIntegers K) (E.baseChange (v.adicCompletion K))

/-- Nonsingular reduction predicate on a minimal Weierstrass equation `W₀` over a DVR `R` with
fraction field `F` (Silverman, *The Arithmetic of Elliptic Curves*, GTM 106, Ch. VII, §2):
`0` and non-integral affine points (which reduce in projective coordinates to `[0 : 1 : 0]`) have
nonsingular reduction, while integral affine points `(algebraMap R F xR, algebraMap R F yR)` have
nonsingular reduction iff `(residue R xR, residue R yR)` is nonsingular on `W₀.reduction R`. -/
def HasNonsingularReduction (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W₀ : WeierstrassCurve F) [W₀.IsMinimal R] : W₀.toAffine.Point → Prop
  | 0 => True
  | Point.some x y _ =>
      ∀ (xR yR : R), algebraMap R F xR = x → algebraMap R F yR = y →
        (W₀.reduction R).toAffine.Nonsingular (IsLocalRing.residue R xR)
          (IsLocalRing.residue R yR)

/-- The identity-component subgroup `W₀,₀(F) ≤ W₀(F)` generated by points of nonsingular reduction
(equal as a set to `{P | HasNonsingularReduction R W₀ P}` by Silverman GTM 106, Prop. VII.2.1). -/
def dvrSmoothSubgroup (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W₀ : WeierstrassCurve F) [W₀.IsMinimal R] : AddSubgroup W₀.toAffine.Point :=
  AddSubgroup.closure {P | HasNonsingularReduction R W₀ P}

/-- Local Tamagawa number `c(W / F) = [W_min(F) : W_{min, 0}(F)]` over the fraction field `F` of a
discrete valuation ring `R`. -/
def dvrLocalTamagawa (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) : ℕ :=
  (dvrSmoothSubgroup R (W.minimal R)).index

/-- Local Tamagawa number `c_v(E / K)` at a finite prime `v : HeightOneSpectrum (𝓞 K)`. -/
def numberFieldLocalTamagawa {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  dvrLocalTamagawa (v.adicCompletionIntegers K) (E.baseChange (v.adicCompletion K))

/-- Global Tamagawa product `Tam(E / K) = ∏ᶠ v, c_v(E / K)` across all finite places `v` of `K`. -/
def numberFieldGlobalTamagawa {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) : ℕ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), numberFieldLocalTamagawa E v

/-- Torsion subgroup `E(K)_tors` of an elliptic curve `E : WeierstrassCurve K`. -/
def numberFieldTorsionSubgroup {K : Type*} [Field K]
    (E : WeierstrassCurve K) : AddSubgroup E.toAffine.Point where
  carrier := {P | IsOfFinAddOrder P}
  zero_mem' := isOfFinAddOrder_zero
  add_mem' {P Q} hP hQ := (AddCommute.all P Q).isOfFinAddOrder_add hP hQ
  neg_mem' {P} hP := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hP ⊢
    obtain ⟨n, hn, h0⟩ := hP
    exact ⟨n, hn, by rw [nsmul_neg, h0, neg_zero]⟩

/-- Cardinality `#E(K)_tors` of the `K`-rational torsion subgroup of `E`. -/
def numberFieldTorsionCard {K : Type*} [Field K] (E : WeierstrassCurve K) : ℕ :=
  Nat.card (numberFieldTorsionSubgroup E)

/-- Predicate expressing that `P : Fin r → E.toAffine.Point` is a `ℤ`-basis of `E(K) / E(K)_tors`. -/
def IsNumberFieldMordellWeilBasisModTorsion {K : Type*} [Field K]
    (E : WeierstrassCurve K) {r : ℕ} (P : Fin r → E.toAffine.Point) : Prop :=
  LinearIndependent ℤ P ∧
    ∀ Q : E.toAffine.Point,
      ∃ (c : Fin r → ℤ) (T : E.toAffine.Point),
        IsOfFinAddOrder T ∧ Q = (∑ i : Fin r, c i • P i) + T

/-- Real Weierstrass period `Ω_ℝ(V) = ∫_{V(ℝ)} |ω_V|` of a real Weierstrass equation
`V : WeierstrassCurve ℝ`. -/
def realWeierstrassPeriod (V : WeierstrassCurve ℝ) : ℝ :=
  ∫ x in {x : ℝ | 0 < 4 * x ^ 3 + V.b₂ * x ^ 2 + 2 * V.b₄ * x + V.b₆},
    2 / Real.sqrt (4 * x ^ 3 + V.b₂ * x ^ 2 + 2 * V.b₄ * x + V.b₆)

/-- Local archimedean period of `E : WeierstrassCurve K` at `w : InfinitePlace K`:
`realWeierstrassPeriod` at real places and `complexWeierstrassPeriod` (`= 2 · area(ℂ / Λ)`) at
complex places (Dokchitser–Dokchitser, *Ann. of Math.* **171** (2010), Conjecture 2.1). -/
def localArchimedeanPeriod {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (w : InfinitePlace K) : ℝ :=
  letI := Classical.propDecidable
  if hw : w.IsReal then
    realWeierstrassPeriod (E.map (InfinitePlace.embedding_of_isReal hw))
  else
    complexWeierstrassPeriod (E.map w.embedding)

/-- Local Néron differential scaling factor `‖C_v.u‖_v⁻¹` correcting `ω_E` to a local minimal
differential `ω_{E, min, v}` at `v : HeightOneSpectrum (𝓞 K)` (equal to `1` whenever `E` is
already minimal at `v`). -/
def localMinimalDifferentialScale {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ‖((((E.baseChange (v.adicCompletion K)).exists_isMinimal
      (v.adicCompletionIntegers K)).choose.u : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖⁻¹

/-- Global `VariableChange K`-invariant Néron period `Ω(E / K)` across all infinite and finite
places of `K` (Dokchitser–Dokchitser `[DD2010]`, Conjecture 2.1). When
`IsNumberFieldGlobalMinimalModel E` holds, every finite-place factor equals `1` and
`numberFieldArchimedeanPeriod E = ∏ w : InfinitePlace K, localArchimedeanPeriod E w`. -/
def numberFieldArchimedeanPeriod {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) : ℝ :=
  (∏ w : InfinitePlace K, localArchimedeanPeriod E w) *
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), localMinimalDifferentialScale E v)

section CohomologicalTateShafarevich

open scoped WeierstrassCurve.Affine
attribute [local instance] qbAlg

/-- `K`-algebra structure on `Qpbar p` induced by a pointed `p`-adic place `ι : qbar →+* Qpbar p`. -/
def localQpbarAlg (K : IntermediateField ℚ ℂ) [NumberField K]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Algebra K (Qpbar p) :=
  (emb K ι).toAlgebra

/-- View an element `g : localGal K ι` as a `K`-algebra automorphism of `Qpbar p`. -/
def localGalKAlgEquiv (K : IntermediateField ℚ ℂ) [NumberField K]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : localGal K ι) :
    letI := localQpbarAlg K ι
    Qpbar p ≃ₐ[K] Qpbar p :=
  letI := localQpbarAlg K ι
  { (g : GQp p) with
    commutes' := fun x ↦
      (mem_localField K ι).mp (emb_mem_localField K ι (inclQbar K x) x.prop) (g : GQp p) g.prop }

/-- View `ι : qbar →+* Qpbar p` as a `K`-algebra homomorphism `qbar →ₐ[K] Qpbar p`. -/
def localEmbKAlgHom (K : IntermediateField ℚ ℂ) [NumberField K]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    letI := localQpbarAlg K ι
    qbar →ₐ[K] Qpbar p :=
  letI := localQpbarAlg K ι
  { ι with
    commutes' := fun _ ↦ rfl }

/-- Local geometric point module `E(Qpbar p)` as a discrete `Rep ℤ (localGal K ι)` at a pointed
`p`-adic place `ι : qbar →+* Qpbar p` of `K : IntermediateField ℚ ℂ`. -/
def localPointRep {K : IntermediateField ℚ ℂ} [NumberField K]
    (E : WeierstrassCurve K) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    Rep ℤ (localGal K ι) :=
  letI := localQpbarAlg K ι
  Rep.of {
    toFun := fun g ↦
      (Point.map (W' := E.toAffine) (localGalKAlgEquiv K ι g).toAlgHom).toIntLinearMap
    map_one' := LinearMap.ext fun P ↦ by
      change Point.map (W' := E.toAffine) (AlgHom.id K (Qpbar p)) P = P
      exact Point.map_id P
    map_mul' := fun g h ↦ LinearMap.ext fun P ↦
      (Point.map_map (W' := E.toAffine) (localGalKAlgEquiv K ι h).toAlgHom
        (localGalKAlgEquiv K ι g).toAlgHom P).symm }

/-- Equivariant morphism `Rep.res (resK K ι) (pointRep E) ⟶ localPointRep E ι` induced by
`ι : qbar →+* Qpbar p`. -/
def localPointRepHom {K : IntermediateField ℚ ℂ} [NumberField K]
    (E : WeierstrassCurve K) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    Rep.res (resK K ι) (pointRep E) ⟶ localPointRep E ι :=
  letI := localQpbarAlg K ι
  Rep.ofHom
    { toLinearMap := (Point.map (W' := E.toAffine) (localEmbKAlgHom K ι)).toIntLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun P ↦ by
        change Point.map (W' := E.toAffine) (localEmbKAlgHom K ι)
            (Point.map (W' := E.toAffine) (GKEquiv K (resK K ι g)).toAlgHom P) =
          Point.map (W' := E.toAffine) (localGalKAlgEquiv K ι g).toAlgHom
            (Point.map (W' := E.toAffine) (localEmbKAlgHom K ι) P)
        rw [Point.map_map, Point.map_map]
        have hcomp : (localEmbKAlgHom K ι).comp (GKEquiv K (resK K ι g)).toAlgHom =
            (localGalKAlgEquiv K ι g).toAlgHom.comp (localEmbKAlgHom K ι) := by
          ext x
          exact resQ_apply ι (g : GQp p) x
        rw [hcomp] }

/-- Continuous Galois-cohomology restriction map
`H¹_cts(GK K, E(qbar)) ⟶ H¹_cts(localGal K ι, E(Qpbar p))` at a pointed `p`-adic place `ι`. -/
def localPointRestriction {K : IntermediateField ℚ ℂ} [NumberField K]
    (E : WeierstrassCurve K) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    nativeH1 (pointRep E) ⟶ nativeH1 (localPointRep E ι) :=
  _root_.ContinuousCohomology.map ⟨resK K ι, continuous_resK K ι⟩
    (discreteTopHom (localPointRepHom E ι)) 1

/-- `K`-algebra structure on `ℂ` induced by a complex embedding `φ : K →+* ℂ`. -/
def archComplexAlg {K : IntermediateField ℚ ℂ} (φ : K →+* ℂ) : Algebra K ℂ :=
  φ.toAlgebra

/-- Complex conjugation as a `K`-algebra automorphism of `ℂ` at a real embedding
`hφ : ComplexEmbedding.IsReal φ`. -/
def archConjKAlgEquiv {K : IntermediateField ℚ ℂ} (φ : K →+* ℂ)
    (hφ : ComplexEmbedding.IsReal φ) :
    letI := archComplexAlg φ
    ℂ ≃ₐ[K] ℂ :=
  letI := archComplexAlg φ
  { RingEquiv.ofInvolutive (starRingEnd ℂ) Complex.conj_involutive with
    commutes' := fun x ↦ congrFun (congrArg DFunLike.coe hφ) x }

/-- Action of `Multiplicative (ZMod 2) ≅ Gal(ℂ / ℝ)` on `ℂ` by `K`-algebra automorphisms at a real
embedding `hφ : ComplexEmbedding.IsReal φ`. -/
def archGalAction {K : IntermediateField ℚ ℂ} (φ : K →+* ℂ)
    (hφ : ComplexEmbedding.IsReal φ) (g : Multiplicative (ZMod 2)) :
    letI := archComplexAlg φ
    ℂ ≃ₐ[K] ℂ :=
  letI := archComplexAlg φ
  if g.toAdd = 0 then AlgEquiv.refl else archConjKAlgEquiv φ hφ

theorem archGalAction_one {K : IntermediateField ℚ ℂ} (φ : K →+* ℂ)
    (hφ : ComplexEmbedding.IsReal φ) :
    archGalAction φ hφ 1 = AlgEquiv.refl := rfl

theorem archGalAction_mul {K : IntermediateField ℚ ℂ} (φ : K →+* ℂ)
    (hφ : ComplexEmbedding.IsReal φ) (g₁ g₂ : Multiplicative (ZMod 2)) :
    archGalAction φ hφ (g₁ * g₂) =
      (archGalAction φ hφ g₂).trans (archGalAction φ hφ g₁) := by
  letI := archComplexAlg φ
  rcases g₁ with ⟨a⟩
  rcases g₂ with ⟨b⟩
  fin_cases a <;> fin_cases b
  · rfl
  · ext z; rfl
  · ext z; rfl
  · change archGalAction φ hφ (Multiplicative.ofAdd (1 + 1 : ZMod 2)) = _
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    rw [h11]
    ext z
    exact (Complex.conj_conj z).symm

/-- Local archimedean geometric point module `E_φ(ℂ)` as a discrete
`Rep ℤ (Multiplicative (ZMod 2))` at a real embedding `φ : K →+* ℂ`. -/
def archPointRep {K : IntermediateField ℚ ℂ} (E : WeierstrassCurve K)
    (φ : K →+* ℂ) (hφ : ComplexEmbedding.IsReal φ) :
    Rep ℤ (Multiplicative (ZMod 2)) :=
  letI := archComplexAlg φ
  Rep.of {
    toFun := fun g ↦
      (Point.map (W' := E.toAffine) (archGalAction φ hφ g).toAlgHom).toIntLinearMap
    map_one' := LinearMap.ext fun P ↦ by
      rw [archGalAction_one]
      exact Point.map_id P
    map_mul' := fun g h ↦ LinearMap.ext fun P ↦ by
      rw [archGalAction_mul]
      exact (Point.map_map (W' := E.toAffine) (archGalAction φ hφ h).toAlgHom
        (archGalAction φ hφ g).toAlgHom P).symm }

/-- Complex conjugation restricted from `ℂ` to `qbar` (`bar ∈ GQ`). -/
def qbarConj : GQ :=
  galRes { RingEquiv.ofInvolutive (starRingEnd ℂ) Complex.conj_involutive with
    commutes' := fun q ↦ by simp }

theorem coe_qbarConj (x : qbar) : (qbarConj x : ℂ) = starRingEnd ℂ (x : ℂ) :=
  coe_galRes _ x

theorem qbarConj_mul_self : qbarConj * qbarConj = 1 := by
  ext x
  change (qbarConj (qbarConj x) : ℂ) = (x : ℂ)
  rw [coe_qbarConj, coe_qbarConj, Complex.conj_conj]

/-- Predicate that `σ : GQ` extends `φ : K →+* ℂ` along `inclQbar K : K →+* qbar`. -/
def ExtendsEmbedding {K : IntermediateField ℚ ℂ} (φ : K →+* ℂ) (σ : GQ) : Prop :=
  ∀ x : K, (σ (inclQbar K x) : ℂ) = φ x

theorem conj_mem_GK_of_extends_real {K : IntermediateField ℚ ℂ}
    {φ : K →+* ℂ} (hφ : ComplexEmbedding.IsReal φ)
    {σ : GQ} (hσ : ExtendsEmbedding φ σ) :
    σ⁻¹ * qbarConj * σ ∈ GK K := by
  rw [mem_GK]
  intro x hx
  let xK : K := ⟨(x : ℂ), hx⟩
  have hx_eq : inclQbar K xK = x := Subtype.ext rfl
  rw [← hx_eq]
  change σ⁻¹ (qbarConj (σ (inclQbar K xK))) = inclQbar K xK
  have hfix : qbarConj (σ (inclQbar K xK)) = σ (inclQbar K xK) := by
    apply Subtype.ext
    rw [coe_qbarConj, hσ xK]
    exact congrFun (congrArg DFunLike.coe hφ) xK
  rw [hfix]
  exact (inv_mul_cancel_left σ _).trans rfl

/-- Decomposition homomorphism `Multiplicative (ZMod 2) →ₜ* GK K` at a real embedding `(φ, σ)`. -/
def archResK {K : IntermediateField ℚ ℂ} (φ : K →+* ℂ)
    (hφ : ComplexEmbedding.IsReal φ) (σ : GQ) (hσ : ExtendsEmbedding φ σ) :
    Multiplicative (ZMod 2) →ₜ* GK K where
  toFun g := if g.toAdd = 0 then 1 else ⟨σ⁻¹ * qbarConj * σ, conj_mem_GK_of_extends_real hφ hσ⟩
  map_one' := rfl
  map_mul' g₁ g₂ := by
    rcases g₁ with ⟨a⟩
    rcases g₂ with ⟨b⟩
    fin_cases a <;> fin_cases b
    · simp
    · simp
    · simp
    · change (if (1 + 1 : ZMod 2) = 0 then (1 : GK K) else _) = _
      have h11 : (1 + 1 : ZMod 2) = 0 := rfl
      rw [h11, if_pos rfl]
      apply Subtype.ext
      change (1 : GQ) = (σ⁻¹ * qbarConj * σ) * (σ⁻¹ * qbarConj * σ)
      calc (1 : GQ)
          = σ⁻¹ * (qbarConj * qbarConj) * σ := by rw [qbarConj_mul_self, mul_one, inv_mul_cancel]
        _ = (σ⁻¹ * qbarConj * σ) * (σ⁻¹ * qbarConj * σ) := by group
  continuous_toFun := continuous_of_discreteTopology

/-- `K`-algebra homomorphism `qbar →ₐ[K] ℂ` induced by `σ : GQ` extending `φ : K →+* ℂ`. -/
def archEmbKAlgHom {K : IntermediateField ℚ ℂ} (φ : K →+* ℂ)
    (σ : GQ) (hσ : ExtendsEmbedding φ σ) :
    letI := archComplexAlg φ
    qbar →ₐ[K] ℂ :=
  letI := archComplexAlg φ
  { qbar.val.toRingHom.comp σ.toRingHom with
    commutes' := fun x ↦ hσ x }

/-- Equivariant morphism `Rep.res (archResK φ hφ σ hσ) (pointRep E) ⟶ archPointRep E φ hφ`. -/
def archPointRepHom {K : IntermediateField ℚ ℂ} (E : WeierstrassCurve K)
    (φ : K →+* ℂ) (hφ : ComplexEmbedding.IsReal φ)
    (σ : GQ) (hσ : ExtendsEmbedding φ σ) :
    Rep.res (archResK φ hφ σ hσ : Multiplicative (ZMod 2) →* GK K) (pointRep E) ⟶
      archPointRep E φ hφ :=
  letI := archComplexAlg φ
  Rep.ofHom
    { toLinearMap := (Point.map (W' := E.toAffine) (archEmbKAlgHom φ σ hσ)).toIntLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun P ↦ by
        change Point.map (W' := E.toAffine) (archEmbKAlgHom φ σ hσ)
            (Point.map (W' := E.toAffine) (GKEquiv K (archResK φ hφ σ hσ g)).toAlgHom P) =
          Point.map (W' := E.toAffine) (archGalAction φ hφ g).toAlgHom
            (Point.map (W' := E.toAffine) (archEmbKAlgHom φ σ hσ) P)
        rw [Point.map_map, Point.map_map]
        have hcomp : (archEmbKAlgHom φ σ hσ).comp
              (GKEquiv K (archResK φ hφ σ hσ g)).toAlgHom =
            (archGalAction φ hφ g).toAlgHom.comp (archEmbKAlgHom φ σ hσ) := by
          rcases g with ⟨a⟩
          fin_cases a
          · ext x; rfl
          · ext x
            change ((σ ((σ⁻¹ * qbarConj * σ) x) : qbar) : ℂ) = starRingEnd ℂ ((σ x : qbar) : ℂ)
            have hmul : σ ((σ⁻¹ * qbarConj * σ) x) = qbarConj (σ x) := by
              change (σ * (σ⁻¹ * qbarConj * σ)) x = qbarConj (σ x)
              have hg : σ * (σ⁻¹ * qbarConj * σ) = qbarConj * σ := by group
              rw [hg]; rfl
            rw [hmul, coe_qbarConj]
        rw [hcomp] }

/-- Continuous Galois-cohomology restriction map
`H¹_cts(GK K, E(qbar)) ⟶ H¹_cts(Gal(ℂ / ℝ), E_φ(ℂ))` at a real archimedean place `(φ, hφ, σ)`. -/
def archPointRestriction {K : IntermediateField ℚ ℂ} (E : WeierstrassCurve K)
    (φ : K →+* ℂ) (hφ : ComplexEmbedding.IsReal φ)
    (σ : GQ) (hσ : ExtendsEmbedding φ σ) :
    nativeH1 (pointRep E) ⟶ nativeH1 (archPointRep E φ hφ) :=
  _root_.ContinuousCohomology.map (archResK φ hφ σ hσ)
    (discreteTopHom (archPointRepHom E φ hφ σ hσ)) 1

/-- **Tate–Shafarevich Group `Ш(E / K)` Over a Number Field `K : IntermediateField ℚ ℂ`**:
Defined inside Mathlib's continuous first Galois cohomology `nativeH1 (pointRep E)`
(`= continuousCohomology 1 (discreteTopRep (pointRep E))`) as the joint kernel of all
non-archimedean localizations `localPointRestriction E ι` (for all rational primes `p` and all
pointed `p`-adic places `ι : qbar →+* Qpbar p`) and all real archimedean localizations
`archPointRestriction E φ hφ σ hσ`. -/
def numberFieldTateShafarevich {K : IntermediateField ℚ ℂ} [NumberField K]
    (E : WeierstrassCurve K) : AddSubgroup (nativeH1 (pointRep E)) where
  carrier := {c |
    (∀ (p : ℕ) [Fact p.Prime] (ι : qbar →+* Qpbar p), localPointRestriction E ι c = 0) ∧
    (∀ (φ : K →+* ℂ) (hφ : ComplexEmbedding.IsReal φ) (σ : GQ) (hσ : ExtendsEmbedding φ σ),
      archPointRestriction E φ hφ σ hσ c = 0)}
  zero_mem' := ⟨fun _ _ _ ↦ map_zero _, fun _ _ _ _ ↦ map_zero _⟩
  add_mem' {a b} ha hb :=
    ⟨fun p _ ι ↦ by rw [map_add, ha.1 p ι, hb.1 p ι, add_zero],
     fun φ hφ σ hσ ↦ by rw [map_add, ha.2 φ hφ σ hσ, hb.2 φ hφ σ hσ, add_zero]⟩
  neg_mem' {a} ha :=
    ⟨fun p _ ι ↦ by rw [map_neg, ha.1 p ι, neg_zero],
     fun φ hφ σ hσ ↦ by rw [map_neg, ha.2 φ hφ σ hσ, neg_zero]⟩

/-- The `p`-primary subgroup `Ш(E / K)[p^∞]` of the Tate–Shafarevich group `Ш(E / K)`. -/
def numberFieldShaPrimary {K : IntermediateField ℚ ℂ} [NumberField K]
    (E : WeierstrassCurve K) (p : ℕ) : AddSubgroup (numberFieldTateShafarevich E) where
  carrier := {c | ∃ k : ℕ, (p ^ k) • c = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {a b} := by
    rintro ⟨ka, hka⟩ ⟨kb, hkb⟩
    refine ⟨ka + kb, ?_⟩
    rw [pow_add, mul_nsmul, smul_add, hkb, smul_zero, add_zero, mul_comm, ← pow_add]
    rw [pow_add, mul_nsmul, hka, smul_zero]
  neg_mem' {a} := by
    rintro ⟨k, hk⟩
    exact ⟨k, by rw [nsmul_neg, hk, neg_zero]⟩

end CohomologicalTateShafarevich

/-! ## Section 4: Entire Number-Field Hasse–Weil `L`-Functions, Weak BSD, and `p`-Part Strong BSD -/

/-- Entire analytic continuation of Mathlib's number-field Hasse–Weil `L`-series `E.LSeries` from
the absolute convergence half-plane `{s ∈ ℂ | 3 / 2 < Re(s)}`. -/
def HasEntireNumberFieldHasseWeilL {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (L_an : ℂ → ℂ) : Prop :=
  Differentiable ℂ L_an ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L_an s = E.LSeries s

/-- **Weak Birch and Swinnerton-Dyer Conjecture Over a Number Field `K`**:
`E.LSeries` admits an entire analytic continuation `L_an` on `ℂ` whose order of vanishing at `s = 1`
equals the Mordell–Weil rank `r = rk_ℤ E(K)` of `E(K) / E(K)_tors`. -/
def NumberFieldWeakBsdFor {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) [E.IsElliptic] : Prop :=
  ∃ (L_an : ℂ → ℂ) (r : ℕ) (P : Fin r → E.toAffine.Point),
    HasEntireNumberFieldHasseWeilL E L_an ∧
      IsNumberFieldMordellWeilBasisModTorsion E P ∧
      analyticOrderAt L_an 1 = (r : ℕ∞)

/-- **Full Strong Birch and Swinnerton-Dyer Leading-Coefficient Formula Over a Number Field `K`**
(Tate 1966; Dokchitser–Dokchitser, *Ann. of Math.* **171** (2010), Conjecture 2.1):
Weak BSD holds with entire `L_an` and Mordell–Weil basis `P : Fin r → E(K)`, `Ш(E / K)` and
`E(K)_tors` are finite, and
`lim_{s → 1} (s - 1)⁻ʳ L_an(s) = Ω(E/K) · Reg(E/K) · #Ш(E/K) · Tam(E/K) / (√|Δ_K| · (#E(K)_tors)²)`. -/
def NumberFieldStrongBsdFor {K : IntermediateField ℚ ℂ} [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] : Prop :=
  ∃ (L_an : ℂ → ℂ) (r : ℕ) (P : Fin r → E.toAffine.Point),
    HasEntireNumberFieldHasseWeilL E L_an ∧
      IsNumberFieldMordellWeilBasisModTorsion E P ∧
      analyticOrderAt L_an 1 = (r : ℕ∞) ∧
      Finite (numberFieldTateShafarevich E) ∧
      Finite (numberFieldTorsionSubgroup E) ∧
      0 < numberFieldGlobalTamagawa E ∧
      Filter.Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ r) (𝓝[≠] 1)
        (𝓝 (((((numberFieldArchimedeanPeriod E * numberFieldBsdRegulator E P *
            (Nat.card (numberFieldTateShafarevich E) : ℝ) *
            (numberFieldGlobalTamagawa E : ℝ)) /
          (Real.sqrt |(NumberField.discr K : ℝ)| *
            ((numberFieldTorsionCard E : ℝ) ^ 2))) : ℝ) : ℂ)))

/-- **`p`-Part of the Strong Birch and Swinnerton-Dyer Conjecture Over a Number Field `K`**
(`BSD_p(E / K)`, Burns–Macias Castillo, *Mem. AMS* **297** (2024), §6.1 & Theorem 11.4):
Weak BSD holds with entire `L_an` and Mordell–Weil basis `P : Fin r → E(K)`, the normalized leading
Taylor quotient `q_an = lim_{s → 1} (s - 1)⁻ʳ L_an(s) · √|Δ_K| / (Ω(E/K) · Reg(E/K))` lies in
`ℚ_{>0}`, `Ш(E / K)[p^∞]` and `E(K)_tors` are finite, `0 < Tam(E / K)`, and the exact `p`-adic
valuation equality
`v_p(q_an) = v_p((#Ш(E / K)[p^∞] · Tam(E / K)) / (#E(K)_tors)²)` holds in `ℤ`. -/
def NumberFieldStrongBsdAtPrimeFor {K : IntermediateField ℚ ℂ} [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (L_an : ℂ → ℂ) (r : ℕ) (P : Fin r → E.toAffine.Point) (q_an : ℚ),
    0 < q_an ∧
      HasEntireNumberFieldHasseWeilL E L_an ∧
      IsNumberFieldMordellWeilBasisModTorsion E P ∧
      analyticOrderAt L_an 1 = (r : ℕ∞) ∧
      Finite (numberFieldShaPrimary E p) ∧
      Finite (numberFieldTorsionSubgroup E) ∧
      0 < numberFieldGlobalTamagawa E ∧
      Filter.Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ r) (𝓝[≠] 1)
        (𝓝 ((((((q_an : ℝ) * numberFieldArchimedeanPeriod E *
            numberFieldBsdRegulator E P) /
          Real.sqrt |(NumberField.discr K : ℝ)|) : ℝ) : ℂ))) ∧
      padicValRat p q_an =
        padicValRat p
          (((Nat.card (numberFieldShaPrimary E p) * numberFieldGlobalTamagawa E : ℕ) : ℚ) /
            ((numberFieldTorsionCard E ^ 2 : ℕ) : ℚ))

theorem NumberFieldStrongBsdAtPrimeFor.weakBsd
    {K : IntermediateField ℚ ℂ} [NumberField K] [DecidableEq K]
    {E : WeierstrassCurve K} [E.IsElliptic] {p : ℕ} [Fact p.Prime]
    (h : NumberFieldStrongBsdAtPrimeFor E p) :
    NumberFieldWeakBsdFor E := by
  rcases h with ⟨L_an, r, P, _, _, hL, hMW, hord, _⟩
  exact ⟨L_an, r, P, hL, hMW, hord⟩

end TruthMines.QuinticX011FivePartBsd

end

