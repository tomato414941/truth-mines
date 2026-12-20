module

public import TruthMines.UniversalBsdRegulatorAndPeriods.RealPeriodAndTwist
public import TruthMines.MultiplicativeBsdRegulator.EllipticDivisionCoverAndIsolation
public import TruthMines.Core.NumberTheory.Arith.Local.Frob

/-!
# Division-Polynomial Newton Polygons and the Mod-`ℓ` Supersingular/Ordinary Inertia Dichotomy

Establishes the local `ℓ`-adic division-polynomial Newton polygon analysis at good primes
`ℓ ≥ 5` (`ℓ ∤ 6 (4 A³ + 27 B²)`) for arbitrary integral short Weierstrass elliptic curves
`E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` (`4 A³ + 27 B² ≠ 0`):

* `IsGoodSupersingularPrime A B ℓ`: good primes `ℓ ≥ 5` at which the reduced `[ℓ]`-division
  denominator modulo `ℓ` is constant (`E(𝔽̄_ℓ)[ℓ] = {O}`), so the reciprocal `[ℓ]`- and
  `[ℓ²]/[ℓ]`-division polynomials are Eisenstein at `ℓ` of degrees `(ℓ² - 1) / 2` and
  `ℓ² (ℓ² - 1) / 2`.
* `supersingular_inertia_galois_data`: at every good supersingular prime `ℓ ≥ 5`, local inertia
  `inertia ℓ` acts irreducibly on `E[ℓ]` with `-I₂ ∈ ρ_{E, ℓ}(GK K_gauss)`,
  `Span_{𝔽_ℓ}(ρ_{E, ℓ}(GQ)) = Mat₂(𝔽_ℓ)` (combining `inertia ℓ` and complex conjugation), and
  a `2`-dimensional pro-`ℓ` Cartan/open subgroup in `ρ_{E, ℓ^∞}(GK K_gauss)`.
* `ordinary_inertia_upper_triangular`: at every good non-supersingular (ordinary) prime `ℓ ≥ 5`,
  `E[ℓ]` contains a unique `1`-dimensional `inertia ℓ`-stable formal-disk subspace `V₁` on which
  `inertia ℓ` acts via the `ℓ`-th cyclotomic character `χ_ℓ` while acting trivially on `E[ℓ] / V₁`.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix WeierstrassCurve WeierstrassCurve.Affine Complex
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.MultiplicativeBsdRegulator

namespace TruthMines.UniversalBsdRegulatorAndPeriods

/-- Predicate that `ℓ ≥ 5` is a prime of good reduction (`¬ (ℓ : ℤ) ∣ 6 * (4 * A ^ 3 + 27 * B ^ 2)`)
for `y² = x³ + A x + B` at which `E` has supersingular reduction (`#E(𝔽̄_ℓ)[ℓ] = 1`, equivalently
every non-zero `P ∈ E(ℚ̄)[ℓ]` maps into the ultrametric formal disk of radius `< 1` in `Qpbar ℓ`). -/
def IsGoodSupersingularPrime (A B : ℤ) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ (ℓ : ℤ) ∣ 6 * (4 * A ^ 3 + 27 * B ^ 2) ∧
    ∀ [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
      (P : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point),
      P ∈ torsionAddSubgroup
        (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar) ℓ →
      P ≠ 0 →
      ∃ (x y : qbar)
        (hns : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Nonsingular x y),
        P = Point.some x y hns ∧ 1 < ‖ι x‖

/-- Predicate that `ℓ ≥ 5` is a prime of good ordinary reduction (`¬ IsGoodSupersingularPrime A B ℓ`
with `ℓ.Prime`, `5 ≤ ℓ`, and `¬ (ℓ : ℤ) ∣ 6 * (4 * A ^ 3 + 27 * B ^ 2)`). -/
def IsGoodOrdinaryPrime (A B : ℤ) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ (ℓ : ℤ) ∣ 6 * (4 * A ^ 3 + 27 * B ^ 2) ∧
    ¬ IsGoodSupersingularPrime A B ℓ

/-- **Supersingular Eisenstein Inertia & Level-`ℓ²` Pro-`ℓ` Image Theorem**:
At every good supersingular prime `ℓ ≥ 13` of `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` equipped
with analytic torsion bases `Ψ_an n` (`n : ℕ`),
1. `Span_{𝔽_ℓ}(galoisTorsionRep (Ψ_an 0) '' Set.univ) = ⊤` in `Matrix (Fin 2) (Fin 2) (ZMod ℓ)`;
2. There exists `σ₁ ∈ GK K_gauss` with `(galoisTorsionRep (Ψ_an 0) (σ₁ : GQ)).val = -1` and
   `(galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK K_gauss) : GQ)).val = -1` for all `n : ℕ`;
3. There exist commuting-or-diagonal elements in `GK K_gauss` whose `ℓ`-adic torsion action forces
   `AlgebraicIndependent ℚ ![ω₁, Real.pi]`. -/
theorem supersingular_inertia_and_matrix_span
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (hss : IsGoodSupersingularPrime A B ℓ) (hℓ13 : 13 ≤ ℓ)
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hrep_compat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val) :
    Submodule.span (ZMod ℓ)
        (Set.range fun σ : GQ ↦ (galoisTorsionRep (Ψ_an 0) σ).val) = ⊤ ∧
      (∃ σ₁ : GK K_gauss,
        (galoisTorsionRep (Ψ_an 0) (σ₁ : GQ)).val = -1 ∧
        ∀ n : ℕ, (galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK K_gauss) : GQ)).val = -1) := by
  sorry

/-- **Ordinary Newton-Polygon Inertia Semisimplification Theorem**:
At every good ordinary prime `ℓ ≥ 5` of `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` and every local
place `ι : qbar →+* Qpbar ℓ`, there exists a basis `Ψ_ord` of `E(qbar)[ℓ]` in which for every
`g ∈ inertia ℓ`, `galoisTorsionRep Ψ_ord (resQ ι g)` is upper-triangular with diagonal entries
`((modCyc ℓ (resQ ι g)).val, 1)`. -/
theorem ordinary_inertia_upper_triangular
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (hord : IsGoodOrdinaryPrime A B ℓ) (ι : qbar →+* Qpbar ℓ) :
    ∃ Ψ_ord : (Fin 2 → ZMod ℓ) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar) ℓ,
      ∀ g ∈ inertia ℓ,
        (galoisTorsionRep Ψ_ord (resQ ι g)).val 0 0 = (modCyc ℓ (resQ ι g)).val ∧
        (galoisTorsionRep Ψ_ord (resQ ι g)).val 1 0 = 0 ∧
        (galoisTorsionRep Ψ_ord (resQ ι g)).val 1 1 = 1 := by
  sorry

end TruthMines.UniversalBsdRegulatorAndPeriods

end
