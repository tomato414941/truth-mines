import TruthMines.Frontier
import TruthMines.SzpiroAndEffectiveShafarevich.SubexponentialAndPolynomialSzpiroShafarevich

/-!
# Named Questions and Frontier for Linear-Discriminant Uniform `abc`, Sub-Exponential Szpiro, and Polynomial Effective Shafarevich Bounds

This module registers the settled Diophantine and arithmetic-geometric theorems of
`TruthMines.SzpiroAndEffectiveShafarevich` (built on the reusable Dedekind ideal-counting and
Hensel–Serre discriminant infrastructure in `TruthMines.Core.DedekindIdealAndDiscriminantBounds`)
together with the open uniform linear Szpiro–Frey conjecture over bounded-degree number fields.

## Settled Questions

* `LinearDiscriminantFieldUniformSubexponentialAbc`:
  Degree-independent `|discr K|^{1 + ε}` field-uniform, class-number-free, regulator-free
  sub-exponential `abc` bound `[K : ℚ] * h_K(x) ≤ |discr K|^{1 + ε} * exp (C * (R_0 * log (log R_0) / log R_0))`
  across all number fields `[K : ℚ] ≤ d_max`.
* `SplitTwoTorsionSubexponentialSzpiroAndModel`:
  Unconditional sub-exponential Szpiro, `j`-height, and class-number-free `𝓞 K`-integral short
  Weierstrass model theorem across all `[K : ℚ] ≤ d_max` with linear discriminant factor
  `|discr K|^{1 + ε}` for elliptic curves whose `2`-torsion polynomial splits over `K`.
* `FreySplitTwoTorsionRatSubexponentialSzpiro`:
  Unconditional `ε`-free sub-exponential Szpiro, Frey–`j`-height, and `𝓞 ℚ`-integral short
  Weierstrass model bound `exp (C₀ * (R_E * log (log R_E) / log R_E))` for all split-`2`-torsion /
  Frey–Hellegouarch elliptic curves over `ℚ`, lowering the conductor exponent `1 / 3 + ε`
  (Stewart–Yu, *Duke Math. J.* 108, 2001; Pasten, `arXiv:2609.17390`, Sept 2026) to `o(1)`.
* `GeneralEllipticPolynomialSzpiroAndEffectiveShafarevich`:
  Unconditional, modularity-free, class-number-free polynomial Szpiro and Effective Shafarevich
  bound `C * |discr K|^{6 + ε} * (∏_{v ∈ S} N(v))^{5 + ε}` for general elliptic curves over
  arbitrary bounded-degree number fields `[K : ℚ] ≤ d_max` with good reduction outside `S`,
  improving Fuchs–von Känel–Wüstholz (*Acta Arithmetica* 148, 2011) and von Känel (*J. Théor.
  Nombres Bordeaux* 26, 2014).

## Open Next Question in the Vein

* `UniformNumberFieldLinearSzpiroConjecture`:
  The uniform linear Szpiro / Frey height conjecture across bounded-degree number fields
  `[K : ℚ] ≤ d_max` (Szpiro 1987; Hindry–Silverman 1988).
-/

set_option autoImplicit false

namespace TruthMines.SzpiroAndEffectiveShafarevich

open scoped Classical BigOperators NumberField
open NumberField
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Settled questions -/

/-- **Degree-Independent `|discr K|^{1 + ε}` Field-Uniform Sub-Exponential `abc` Theorem**:
For every degree bound `d_max : ℕ` and every `ε > 0`, there exists `C > 0` (depending only on
`d_max` and `ε`, independent of class number `h_K` and regulator `R_K`) such that for every
algebraic number field `K : Type` (`[Field K] [NumberField K]`) with `[K : ℚ] ≤ d_max` and every
`x ∈ K \ {0, 1}`, setting `R_0 = max (logarithmicRadical x) 16`,
`[K : ℚ] * absoluteLogHeight x ≤ |discr K|^{1 + ε} * exp (C * (R_0 * log (log R_0) / log R_0))`. -/
@[open_question, search_keys "uniform abc conjecture" "number field" "linear discriminant" "subexponential" "class number free"]
def LinearDiscriminantFieldUniformSubexponentialAbc : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ x : K, x ≠ 0 → x ≠ 1 →
          let R_0 : ℝ := max (logarithmicRadical x) 16
          (Module.finrank ℚ K : ℝ) * absoluteLogHeight x ≤
            |(NumberField.discr K : ℝ)| ^ (1 + ε) *
              Real.exp (C * (R_0 * Real.log (Real.log R_0) / Real.log R_0))

/-- Proof of `LinearDiscriminantFieldUniformSubexponentialAbc` from
`linear_discriminant_uniform_abc_bound`. -/
theorem linearDiscriminantFieldUniformSubexponentialAbc_proved :
    LinearDiscriminantFieldUniformSubexponentialAbc := fun d_max ε hε =>
  ⟨linearUniformAbcConst d_max ε, linearUniformAbcConst_pos d_max hε,
    fun _ _ _ hdeg _ hx0 hx1 => linear_discriminant_uniform_abc_bound d_max hε hdeg hx0 hx1⟩

/-- **Unconditional Sub-Exponential Szpiro, `j`-Height & `𝓞 K`-Integral Short Model Theorem
for Split `2`-Torsion Elliptic Curves Over Bounded-Degree Number Fields**:
For every `d_max : ℕ` and `ε > 0`, there exists `C > 0` (depending only on `d_max` and `ε`) such
that every elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`, `[K : ℚ] ≤ d_max`) whose
`2`-torsion polynomial splits over `K` admits an explicit isomorphic `𝓞 K`-integral short
Weierstrass model `W' = chg • W` (`W'.IsShortNF`, `W'.IsIntegral (𝓞 K)`) satisfying
`max (max (h_K(W.j)) (ellipticLogMinDiscr W)) (max (h_K(W'.a₄)) (h_K(W'.a₆))) ≤ |discr K|^{1 + ε} * exp (C * (R_E * log (log R_E) / log R_E))`,
where `R_E = max (ellipticLogRadConductor W) 16`. -/
@[open_question, search_keys "Szpiro conjecture" "Frey height conjecture" "two-torsion" "subexponential" "WeierstrassCurve"]
def SplitTwoTorsionSubexponentialSzpiroAndModel : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (W : WeierstrassCurve K) [W.IsElliptic],
          W.twoTorsionPolynomial.toPoly.Splits →
          let R_E : ℝ := max (ellipticLogRadConductor W) 16
          ∃ (chg : WeierstrassCurve.VariableChange K) (W' : WeierstrassCurve K),
            chg • W = W' ∧
            W'.IsShortNF ∧
            W'.IsIntegral (𝓞 K) ∧
            max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
              (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
                |(NumberField.discr K : ℝ)| ^ (1 + ε) *
                  Real.exp (C * (R_E * Real.log (Real.log R_E) / Real.log R_E))

/-- Proof of `SplitTwoTorsionSubexponentialSzpiroAndModel` from
`split_twoTorsion_elliptic_subexponential_szpiro_and_model`. -/
theorem splitTwoTorsionSubexponentialSzpiroAndModel_proved :
    SplitTwoTorsionSubexponentialSzpiroAndModel := fun d_max _ hε =>
  split_twoTorsion_elliptic_subexponential_szpiro_and_model.{0} d_max hε

/-- **Unconditional `ε`-Free Sub-Exponential Szpiro & Frey-Height Theorem Over `ℚ`**:
There exists an explicit universal constant `C₀ > 0` such that every elliptic curve
`W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) with `W.twoTorsionPolynomial.toPoly.Splits` (every
Frey–Hellegouarch / full rational `2`-torsion elliptic curve over `ℚ`) admits an isomorphic
`𝓞 ℚ`-integral short Weierstrass model `W' = chg • W` (`W'.IsShortNF`, `W'.IsIntegral (𝓞 ℚ)`)
satisfying
`max (max (h(W.j)) (ellipticLogMinDiscr W)) (max (h(W'.a₄)) (h(W'.a₆))) ≤ exp (C₀ * (R_E * log (log R_E) / log R_E))`
(`R_E = max (ellipticLogRadConductor W) 16`). -/
@[open_question, search_keys "Szpiro conjecture" "Frey elliptic curve" "Stewart Yu" "Pasten" "subexponential"]
def FreySplitTwoTorsionRatSubexponentialSzpiro : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      W.twoTorsionPolynomial.toPoly.Splits →
      let R_E : ℝ := max (ellipticLogRadConductor W) 16
      ∃ (chg : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℚ),
        chg • W = W' ∧
        W'.IsShortNF ∧
        W'.IsIntegral (𝓞 ℚ) ∧
        max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
          (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
            Real.exp (C₀ * (R_E * Real.log (Real.log R_E) / Real.log R_E))

/-- Proof of `FreySplitTwoTorsionRatSubexponentialSzpiro` from
`frey_split_twoTorsion_rat_subexponential_szpiro_and_model`. -/
theorem freySplitTwoTorsionRatSubexponentialSzpiro_proved :
    FreySplitTwoTorsionRatSubexponentialSzpiro :=
  frey_split_twoTorsion_rat_subexponential_szpiro_and_model

/-- **Unconditional Class-Number-Free Polynomial Szpiro & Effective Shafarevich Theorem for
General Elliptic Curves Over Bounded-Degree Number Fields**:
For every `d_max : ℕ` and `ε > 0`, there exists `C > 0` (depending only on `d_max` and `ε`,
independent of class number `h_K`, regulator `R_K`, and `|S|`) such that for every number field
`K : Type` (`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`), every elliptic curve
`W : WeierstrassCurve K` (`[W.IsElliptic]`), and every finite set `S : Finset (FinitePlace K)` with
`ellipticBadPlaces W ⊆ S`, there exists an explicit isomorphic `𝓞 K`-integral short Weierstrass
model `W' = chg • W` (`W'.IsShortNF`, `W'.IsIntegral (𝓞 K)`) satisfying
`max (max (h_K(W.j)) (ellipticLogMinDiscr W)) (max (h_K(W'.a₄)) (h_K(W'.a₆))) ≤ C * |discr K|^{6 + ε} * (∏ v ∈ S, N(v))^{5 + ε}`. -/
@[open_question, search_keys "effective Shafarevich theorem" "elliptic curves" "polynomial Szpiro bound" "von Kanel" "class number free"]
def GeneralEllipticPolynomialSzpiroAndEffectiveShafarevich : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (W : WeierstrassCurve K) [W.IsElliptic]
          (S : Finset (FinitePlace K)),
          ellipticBadPlaces W ⊆ S →
          ∃ (chg : WeierstrassCurve.VariableChange K) (W' : WeierstrassCurve K),
            chg • W = W' ∧
            W'.IsShortNF ∧
            W'.IsIntegral (𝓞 K) ∧
            max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
              (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
                C * |(NumberField.discr K : ℝ)| ^ (6 + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (5 + ε)

/-- Proof of `GeneralEllipticPolynomialSzpiroAndEffectiveShafarevich` from
`general_elliptic_polynomial_szpiro_and_effective_shafarevich`. -/
theorem generalEllipticPolynomialSzpiroAndEffectiveShafarevich_proved :
    GeneralEllipticPolynomialSzpiroAndEffectiveShafarevich := fun d_max _ hε =>
  general_elliptic_polynomial_szpiro_and_effective_shafarevich.{0} d_max hε

/-! ## Open next question -/

/-- **Uniform Linear Szpiro & Frey Height Conjecture Over Bounded-Degree Number Fields**:
Asks whether for every degree bound `d_max : ℕ` and every `ε > 0`, there exists `C > 0` such that
for every algebraic number field `K : Type` (`[Field K] [NumberField K]`, `[K : ℚ] ≤ d_max`) and
every elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`),
`max (absoluteLogHeight W.j) (ellipticLogMinDiscr W) ≤ (6 + ε) * (ellipticLogRadConductor W + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) + C`
(Szpiro 1987; Hindry–Silverman 1988). -/
@[open_question, search_keys "Szpiro conjecture" "uniform Szpiro conjecture" "Hindry Silverman" "Frey height conjecture" "number field"]
def UniformNumberFieldLinearSzpiroConjecture : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (W : WeierstrassCurve K) [W.IsElliptic],
          max (absoluteLogHeight W.j) (ellipticLogMinDiscr W) ≤
            (6 + ε) *
              (ellipticLogRadConductor W +
                Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) + C

end TruthMines.SzpiroAndEffectiveShafarevich
