module

public import TruthMines.Core.NumberTheory.Arith.Thesis.L
public import TruthMines.Core.NumberTheory.Arith.CFT.HeckeFinite
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Family-uniform log-free zero density for number-field Hecke twists

This module formulates a family-uniform log-free hybrid zero-density theorem
(`Claim.numberFieldHybridLogFreeDensity`) for entire degree-`d` Euler products
over an arbitrary number field `K` twisted by finite-order Hecke characters
`χ : CFT.Hecke K`, together with the resulting parametric `c > 4` global
`a ∈ [1 / 2, 1]` exceptional-row envelope (`Claim.degreeTwoRowEnvelope`) at
`d = 2` with explicit height dependence.

### `GL₁` Hecke ERH input established in `TruthMines.Core`

`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis` establishes the
critical-line theorem for all Dedekind zeta functions `ζ_H(s)` alongside global
class field theory (`classFieldTheory : CFT.Full`), from which cyclic Galois
Artin induction yields `L_K(s, ψ) ≠ 0` on `Re(s) > 1 / 2` (away from `s = 1`
when `ψ = 1`) for every finite-order Hecke character `ψ : CFT.Hecke K`.
In standard literature terms, the theorem uses GRH for finite-order Hecke
`L`-functions, supplied by this existing Core theorem. The `(d + ε)(1 - σ)` exponent uses this
`GL₁` Hecke zero-free input to shift off-diagonal character correlations
`L_K(z, χ₁ χ₂⁻¹)` across `Re(z) > 1 / 2` for `σ ≥ σ₀ > 3 / 4`. That is why the
bound is independent of twist-family cardinality (requiring no `GL_d` zero-free
input or Ramanujan hypothesis on the base family `F`) and reaches every row
slope `c > 4` at `d = 2`.

### Mathematical delta and relation to prior art

1. **Genuine number-field Hecke twists vs. rational Weil restriction**: At
   rational primes `p` that split in `K / ℚ` (e.g. `p 𝓞_K = 𝔭₁ 𝔭₂`), a
   finite-order Hecke character `χ` of `K` can assign different values
   `χ(𝔭₁)` and `χ(𝔭₂)` to the prime factors above `p`. Consequently, the Weil
   restriction `Ind_K^ℚ(F ⊗ χ)` is not in general a rational Dirichlet character twist of
   `Ind_K^ℚ(F)` and lies outside rational Dirichlet-twist density results
   (Lemke Oliver–Thorner, arXiv:1505.03122, Corollary 1.4;
   `TruthMines.Results.HybridDensity`).
2. **Unbounded archimedean shifts, ramified bad places, and family uniformity**:
   The archimedean `Gammaℝ` shifts `F.shift χ j` satisfy only
   `-1 / 2 + δ_arch ≤ Re(μ_j)` with no upper bound on `Re(μ_j)` or `|Im(μ_j)|`,
   and the output constant `C` is quantified outside `F : Family K d`,
   depending only on `(K, d, A_cond, A_bad, δ_arch, A_prime, σ₀, ε)` and
   independent of `F.baseLevel` and the qualitative `finiteOrder` growth
   parameters of `F.Λ χ`. At bad places `v ∈ F.badPlaces`, `χ`-dependent
   ramified local factors are permitted under `‖β_{v,i}(χ)‖ ≤ √(N v)`.
3. **Comparison with other number-field zero-density bounds**: Pascadi–Thorner
   (arXiv:2508.14888v3, Theorem 1.3) gives exponent `(1 - σ) / (3 - 2σ) + o(1)`
   on a base containing analytic conductor, height and family cardinality.
   Chen An (arXiv:2004.14410, Theorem 1.1) treats cuspidal families of arbitrary
   rank under Ramanujan and uniform archimedean bounds. The existing
   `TruthMines.Results.CuspidalDensity` estimate, specialized to character rows
   and a fixed rank-two auxiliary representation, already permits the clipped
   row slope `c = 11/2` with an additive exponent loss and polynomial height
   factor. The present improvement is the sharper log-free exponent, family
   uniformity, unbounded shifts and every `c > 4`, not the first crossing of six.
   See the package README for the exact comparisons and differing hypotheses.
4. **Parametric `c > 4` row envelope with height window (`Claim.degreeTwoRowEnvelope`)**:
   For any `c > 4`, instantiating `d = 2` at `σ₀ = 1 - 1 / c > 3 / 4` and
   `ε = c - 2 > 0` with `T asymp U H ^ [K : ℚ]` (accounting for the
   `(1 + |Im ρ|) ^ [K : ℚ]` growth of `analyticScale` at fixed shifts) and
   interpolating against a linear row-count bound `rows.card ≤ B_row * U` on
   `[1 / 2, 1 - 1 / c)` with bounded fiber multiplicity `≤ M_fiber` gives
   `(exc.card : ℝ) ≤ C * H ^ (Module.finrank ℚ K) * U ^ min 1 (c * (1 - a))`
   across all `a ∈ [1 / 2, 1]`. Any choice `c ∈ (4, 6)` satisfies
   `max_{a ∈ [1/2, 1]} (a + min(1, c(1 - a)) / 2 - 1 / 3) = 7 / 6 - 1 / c < 1`,
   improving the row-count exponent in Keiju Sono, arXiv:2612.41354v1,
   §5.3 and Table 2, under the stated model hypotheses. The explicit height
   window fits the fixed-polynomial height dependence in Kintali's Lemma 6
   and (16). The proposed cuspidal `GL₂` base-change modeling over `F = ℚ(√-3)`
   takes all ramified base places in `badPlaces`, includes the fixed conductor
   and discriminant in the scale constants, and uses the standard twist
   conductor, local parameters and Rankin–Selberg bounds as admissibility
   inputs. These identifications are explained on paper, not asserted in the
   formal claim. Neither a full-height row bound without that height factor
   nor the remaining GL₂ comparison and quasi-Riemann hypothesis is proved.
-/

@[expose] public section

namespace TruthMines.Results.HeckeTwistDensity

open Complex NumberField
open scoped ComplexConjugate Classical
open TruthMines.Core.NumberTheory.Arith

/-! ## Local unit filtration and idelic conductor norm -/

/-- The `m`-th local unit filtration subgroup `U_v^{(m)}` of `K_vˣ` at a finite
place `v`: `𝓞_vˣ` for `m = 0`, and `1 + ϖ_v^m 𝓞_v` for `m ≥ 1` (since
`‖ϖ_v‖ = v.step⁻¹` in `TruthMines.Core.NumberTheory.Arith.Place`). -/
def inHigherUnitGroup {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) (m : ℕ) (u : (Place.fin v).Completionˣ) : Prop :=
  if m = 0 then
    u ∈ (Place.fin v).subgroup
  else
    u ∈ (Place.fin v).subgroup ∧
      ‖(u : (Place.fin v).Completion) - 1‖ ≤ v.step ^ (-(m : ℤ))

/-- Triviality of an idele function `φ` on the `m`-th local unit filtration at `v`. -/
def TrivialOnLevel {K : Type*} [Field K] [NumberField K]
    (φ : Idele K → ℂ) (v : FinPlace K) (m : ℕ) : Prop :=
  ∀ u : (Place.fin v).Completionˣ, inHigherUnitGroup v m u →
    φ (Idele.single (Place.fin v) u) = 1

/-- Minimal local conductor exponent `f_v(φ) ∈ ℕ` at finite place `v`. -/
noncomputable def localConductorExp {K : Type*} [Field K] [NumberField K]
    (φ : Idele K → ℂ) (v : FinPlace K) : ℕ :=
  if h : ∃ m : ℕ, TrivialOnLevel φ v m then Nat.find h else 0

/-- Global finite conductor norm `N𝔣(φ) = ∏_v (N v)^{f_v(φ)}`. -/
noncomputable def conductorNorm {K : Type*} [Field K] [NumberField K]
    (φ : Idele K → ℂ) : ℝ :=
  ∏ᶠ v : FinPlace K, ((v.asIdeal.absNorm : ℝ) ^ localConductorExp φ v)

/-! ## Degree-`d` number-field families twisted by finite-order Hecke characters -/

/-- Complete homogeneous symmetric polynomial `h_k(α_0, ..., α_{d-1})`, equal to
the `z^k` Taylor coefficient of `∏ i : Fin d, (1 - α i * z)⁻¹`. -/
noncomputable def completeSym : {d : ℕ} → (Fin d → ℂ) → ℕ → ℂ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, α, k =>
    ∑ j ∈ Finset.range (k + 1), α 0 ^ j * completeSym (α ∘ Fin.succ) (k - j)

/-- Coefficient of `z^k` in the local inverse polynomial `∏ i : Fin d, (1 - α i * z)`. -/
noncomputable def invPolyCoeff {d : ℕ} (α : Fin d → ℂ) (k : ℕ) : ℂ :=
  (∏ i : Fin d, (1 - Polynomial.C (α i) * Polynomial.X)).coeff k

/-- Data of a degree-`d` Euler product family over a number field `K` twisted
by finite-order Hecke characters `χ : CFT.Hecke K`. -/
structure Family (K : Type*) [Field K] [NumberField K] (d : ℕ) where
  baseLevel : ℝ
  badPlaces : Finset (FinPlace K)
  satake : FinPlace K → Fin d → ℂ
  badSatake : CFT.Hecke K → FinPlace K → Fin d → ℂ
  twists : Set (CFT.Hecke K)
  conductor : CFT.Hecke K → ℝ
  shift : CFT.Hecke K → Fin (d * Module.finrank ℚ K) → ℂ
  root : CFT.Hecke K → ℂ
  Λ : CFT.Hecke K → ℂ → ℂ

/-- Ordinary `L`-function recovered from its entire completion `Λ` via the
real `Gammaℝ` factors in unitary normalization. -/
noncomputable def Family.L {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (F : Family K d) (χ : CFT.Hecke K) (s : ℂ) : ℂ :=
  F.Λ χ s * (F.conductor χ : ℂ) ^ (-s / 2) *
    ∏ j : Fin (d * Module.finrank ℚ K), (Gammaℝ (s + F.shift χ j))⁻¹

/-- Inverse local Euler factor of `F` twisted by `χ` at finite place `v`. -/
noncomputable def Family.eulerDen {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (F : Family K d) (χ : CFT.Hecke K) (v : FinPlace K) (s : ℂ) : ℂ :=
  if v ∈ F.badPlaces then
    ∏ i : Fin d, (1 - F.badSatake χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s))
  else
    ∏ i : Fin d, (1 - F.satake v i * (χ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s))

/-- Degree-normalized analytic conductor scale of `F.L χ` at `s`, incorporating
both finite conductor norm and unbounded real/imaginary archimedean shifts. -/
noncomputable def Family.analyticScale {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (F : Family K d) (χ : CFT.Hecke K) (s : ℂ) : ℝ :=
  F.baseLevel * conductorNorm (fun t => (χ t : ℂ)) *
    (∏ j : Fin (d * Module.finrank ℚ K),
      (1 + |s.im + (F.shift χ j).im| + |(F.shift χ j).re|)) ^ (1 / (d : ℝ))

/-- Prime-power second-moment density of the unramified Satake parameters and
their inverse-polynomial coefficients at `(v, k)`. -/
noncomputable def Family.primePowerMass {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (F : Family K d) (v : FinPlace K) (k : ℕ) : ℝ :=
  if v ∈ F.badPlaces then 0
  else
    (‖completeSym (F.satake v) k‖ ^ 2 + ‖invPolyCoeff (F.satake v) k‖ ^ 2) /
      ((v.asIdeal.absNorm : ℝ) ^ k)

/-- Rankin–Selberg logarithmic second-moment bound on prime-power ideals of `K`. -/
def Family.PrimePowerBound {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (F : Family K d) (A_prime : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ S : Finset (FinPlace K × ℕ),
    (∀ p ∈ S, 1 ≤ p.2 ∧ Real.log (((p.1.asIdeal.absNorm : ℝ) ^ p.2)) ≤ R) →
    (∑ p ∈ S, F.primePowerMass p.1 p.2 *
      Real.log (((p.1.asIdeal.absNorm : ℝ) ^ p.2))) ≤ A_prime * R

/-- Quantitative admissibility of a degree-`d` number-field twist family with
explicit structural parameters `(A_cond, A_bad, δ_arch, A_prime)` and no upper
bound on archimedean shift norms. -/
structure Family.UniformAdmissible {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (F : Family K d) (A_cond A_bad δ_arch A_prime : ℝ) : Prop where
  baseLevel_ge_one : 1 ≤ F.baseLevel
  badNorm_le : (∏ v ∈ F.badPlaces, (v.asIdeal.absNorm : ℝ)) ≤ A_bad
  satake_le : ∀ v ∉ F.badPlaces, ∀ i : Fin d,
    ‖F.satake v i‖ ≤ Real.sqrt (v.asIdeal.absNorm : ℝ)
  badSatake_le : ∀ χ ∈ F.twists, ∀ v ∈ F.badPlaces, ∀ i : Fin d,
    ‖F.badSatake χ v i‖ ≤ Real.sqrt (v.asIdeal.absNorm : ℝ)
  primePower : F.PrimePowerBound A_prime
  conductor_le : ∀ χ ∈ F.twists,
    0 < F.conductor χ ∧
      F.conductor χ ≤ A_cond * (F.baseLevel * conductorNorm (fun t => (χ t : ℂ))) ^ d
  arch_gap : ∀ χ ∈ F.twists, ∀ j : Fin (d * Module.finrank ℚ K),
    -1 / 2 + δ_arch ≤ (F.shift χ j).re
  entire : ∀ χ ∈ F.twists, Differentiable ℂ (F.Λ χ)
  finiteOrder : ∀ χ ∈ F.twists, ∃ (b : ℝ) (m : ℕ), 0 < b ∧
    ∀ s : ℂ, ‖F.Λ χ s‖ ≤ Real.exp (b * (1 + ‖s‖) ^ m)
  euler : ∀ χ ∈ F.twists, ∀ s : ℂ, 1 < s.re →
    HasProd (fun v : FinPlace K => (F.eulerDen χ v s)⁻¹) (F.L χ s)
  unit : ∀ χ ∈ F.twists, ‖F.root χ‖ = 1
  reflection : ∀ χ ∈ F.twists, ∀ s : ℂ,
    F.Λ χ s = F.root χ * conj (F.Λ χ (1 - conj s))

/-- **Main Theorem**: Family-uniform log-free hybrid zero-density estimate for
degree-`d` Euler products over an arbitrary number field `K` twisted by
finite-order Hecke characters, with unbounded archimedean shifts. -/
def Claim.numberFieldHybridLogFreeDensity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 1 ≤ d →
    ∀ A_cond A_bad δ_arch A_prime : ℝ,
      1 ≤ A_cond → 1 ≤ A_bad → 0 < δ_arch → δ_arch ≤ 1 / 2 → 1 ≤ A_prime →
      ∀ σ₀ ε : ℝ, 3 / 4 < σ₀ → 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ (F : Family K d), F.UniformAdmissible A_cond A_bad δ_arch A_prime →
            ∀ T σ : ℝ, 2 ≤ T → σ₀ ≤ σ → σ ≤ 1 →
              ∀ Z : Finset (CFT.Hecke K × ℂ),
                (∀ p ∈ Z, p.1 ∈ F.twists ∧
                  F.analyticScale p.1 p.2 ≤ T ∧ 1 + |p.2.im| ≤ T ∧
                  σ ≤ p.2.re ∧ p.2.re ≤ 1) →
                (∑ p ∈ Z, (analyticOrderNatAt (F.Λ p.1) p.2 : ℝ)) ≤
                  C * T ^ (((d : ℝ) + ε) * (1 - σ))

/-- **Parametric `c > 4` Degree-Two Exceptional-Row Envelope with Height Window**:
For every slope `c > 4`, every number field `K`, and every uniformly admissible
degree-`2` family `F : Family K 2` with a finite row family `rows : Finset ι`
indexed via `τ : ι → CFT.Hecke K` satisfying linear row count
`rows.card ≤ B_row * U` and bounded fiber multiplicity `≤ M_fiber`, the number
of exceptional rows admitting a zero `ρ` of `F.Λ (τ i)` in `a ≤ ρ.re ≤ 1` with
height `1 + |ρ.im| ≤ H` and `F.analyticScale (τ i) ρ ≤ B_scale * U * H ^ [K : ℚ]`
is bounded across the entire half-strip `a ∈ [1 / 2, 1]` by
`C * H ^ (Module.finrank ℚ K) * U ^ min 1 (c * (1 - a))`. -/
def Claim.degreeTwoRowEnvelope : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∀ A_cond A_bad δ_arch A_prime B_row B_scale M_fiber c : ℝ,
      1 ≤ A_cond → 1 ≤ A_bad → 0 < δ_arch → δ_arch ≤ 1 / 2 → 1 ≤ A_prime →
      1 ≤ B_row → 1 ≤ B_scale → 1 ≤ M_fiber → 4 < c →
      ∃ C : ℝ, 0 < C ∧
        ∀ (F : Family K 2), F.UniformAdmissible A_cond A_bad δ_arch A_prime →
          ∀ (ι : Type) [DecidableEq ι] (rows : Finset ι) (τ : ι → CFT.Hecke K)
            (U H a : ℝ),
            2 ≤ U → 1 ≤ H → 1 / 2 ≤ a → a ≤ 1 →
            (rows.card : ℝ) ≤ B_row * U →
            (∀ i ∈ rows, τ i ∈ F.twists) →
            (∀ χ : CFT.Hecke K,
              ((rows.filter fun i => τ i = χ).card : ℝ) ≤ M_fiber) →
            ∀ exc : Finset ι, exc ⊆ rows →
              (∀ i ∈ exc, ∃ ρ : ℂ,
                F.Λ (τ i) ρ = 0 ∧
                1 + |ρ.im| ≤ H ∧
                F.analyticScale (τ i) ρ ≤ B_scale * U * H ^ (Module.finrank ℚ K) ∧
                a ≤ ρ.re ∧ ρ.re ≤ 1) →
              (exc.card : ℝ) ≤
                C * H ^ (Module.finrank ℚ K) * U ^ min 1 (c * (1 - a))

end TruthMines.Results.HeckeTwistDensity
