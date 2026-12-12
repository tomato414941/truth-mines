import TruthMines.Frontier
import TruthMines.VeroneseSubspaceSplittingAndUniformAbc.UniformAbcDiscriminantWeightAndSquareIndexExcess

/-!
# Named Questions and Frontier for Effective Bounded-Radical Uniform `abc` Discriminant Excess

This module registers the settled theorems and remaining open frontier question of
`TruthMines.VeroneseSubspaceSplittingAndUniformAbc` concerning the discriminant term
`(1 / [F : ℚ]) * log |discr F|` in degree-uniform number-field formulations of the `abc`
conjecture (Vojta 1987, *Diophantine Approximation and Value Distribution Theory*, LNM 1239;
Elkies 1991; Masser 2002, *"On abc and discriminants"*, *Proc. Amer. Math. Soc.* 130 (2002),
3141–3150; Győry 2008; Alpöge's December 7, 2026 `AbcInequalityFields.lean`,
`https://alpo.ge/statements_only.tar.gz`).

## Settled Questions

* `EffectiveBoundedRadicalUniformAbcDiscriminantExcess`:
  Unconditional, Faltings-free construction across all field degrees `d ≥ 2`, discriminant
  thresholds `D_min ≥ 3`, and additive targets `M : ℝ` of a degree-`d` algebraic number field `F`
  (`|discr F| ≥ D_min`) and `x ∈ F \ {0, 1}` whose extension-invariant ramified logarithmic radical
  is uniformly bounded by `masserRamifiedLogRadical x ≤ log (2 d (d - 1))` while
  `absoluteLogHeight x - log |discr F| / d` exceeds both
  `(1 / (20 d)) * log log |discr F|` and `M`.
* `UnitDiscriminantWeightRefutationUnderArbitraryRadicalPenalty`:
  Unconditional refutation at every degree `d ≥ 2` of `κ_disc ≤ 1` (including the unit boundary
  `κ_disc = 1`) under any arbitrary radical penalty function `Φ : ℝ → ℝ` on either
  `masserRamifiedLogRadical x` or `logarithmicRadical x`, unconditional refutation of
  `AlpogeSharpAbcInequalityAt d ε C` for all `ε ≤ 0` (including `ε = 0`), and unconditional strict
  inclusion `admissibleDiscriminantWeights d ⊆ Set.Ioi 1`. (Equality of the infimum
  `sInf (admissibleDiscriminantWeights d) = 1` is not claimed unconditionally; see
  `sInf_admissibleDiscriminantWeights_eq_one_of_fieldUniformLinearAbc` for its dependence on the
  open upper bound
  `TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.FieldUniformLinearAbcConjecture`.)

## Open Next Question in the Vein

* `BoundedRadicalSubpolynomialDiscriminantExcessQuestion`:
  Asks whether a family of degree-`d` number fields (`d ≥ 2`) with uniformly bounded ramified
  logarithmic radical `masserRamifiedLogRadical x ≤ B` can achieve subpolynomial power-of-`log`
  excess `c * (log |discr F|)^ν` (`0 < ν < 1`) over `(1 / d) * log |discr F|`, bridging the
  `(1 / (20 d)) * log log |discr F|` bounded-radical excess proved here toward Masser's
  unbounded-radical `(log |discr F|)^ν / log log |discr F|` regime (Masser 2002, Theorem, p. 3144).
  The open `(1 + ε)` degree-uniform linear `abc` upper bound itself is registered once in
  `TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.FieldUniformLinearAbcConjecture`.
-/

set_option autoImplicit false

namespace TruthMines.VeroneseSubspaceSplittingAndUniformAbc

open scoped Classical
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Settled questions -/

/-- **Effective Bounded-Radical `log log |discr F|` Excess Over Unit Discriminant Weight**:
For all field degrees `d ≥ 2`, all discriminant thresholds `D_min ≥ 3`, and all additive targets
`M : ℝ`, there exist a degree-`d` algebraic number field `F : Type` (`[Field F] [NumberField F]`)
and an element `x ∈ F \ {0, 1}` satisfying `D_min ≤ |(NumberField.discr F : ℝ)|`,
`logarithmicRadical x ≤ masserRamifiedLogRadical x`,
`masserRamifiedLogRadical x ≤ Real.log (2 * (d : ℝ) * ((d : ℝ) - 1))`,
`(1 / (20 * (d : ℝ))) * Real.log (Real.log |(NumberField.discr F : ℝ)|) ≤ absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)`,
and `M ≤ absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)`. -/
@[open_question, search_keys "Masser 2002" "On abc and discriminants" "uniform abc conjecture" "ramified radical" "square index discriminant"]
def EffectiveBoundedRadicalUniformAbcDiscriminantExcess : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {D_min : ℝ}, 3 ≤ D_min → ∀ (M : ℝ),
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (x : F),
      Module.finrank ℚ F = d ∧
      x ≠ 0 ∧ x ≠ 1 ∧
      D_min ≤ |(NumberField.discr F : ℝ)| ∧
      logarithmicRadical x ≤ masserRamifiedLogRadical x ∧
      masserRamifiedLogRadical x ≤ Real.log (2 * (d : ℝ) * ((d : ℝ) - 1)) ∧
      (1 / (20 * (d : ℝ))) * Real.log (Real.log |(NumberField.discr F : ℝ)|) ≤
        absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) ∧
      M ≤ absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)

/-- Proof of `EffectiveBoundedRadicalUniformAbcDiscriminantExcess` from
`exists_effective_bounded_radical_loglog_discriminant_excess`. -/
theorem effectiveBoundedRadicalUniformAbcDiscriminantExcess_proved :
    EffectiveBoundedRadicalUniformAbcDiscriminantExcess :=
  fun {_} hd {_} hD_min M => exists_effective_bounded_radical_loglog_discriminant_excess hd hD_min M

/-- **Unconditional Refutation of Unit Discriminant Weight Under Arbitrary Radical Penalties**:
For every degree `d ≥ 2`:
1. For any `κ_disc ≤ 1` (including `κ_disc = 1`) and any function `Φ : ℝ → ℝ`, neither
   `absoluteLogHeight x ≤ Φ (masserRamifiedLogRadical x) + κ_disc * (log |discr F| / d)` nor
   `absoluteLogHeight x ≤ Φ (logarithmicRadical x) + κ_disc * (log |discr F| / d)` holds across all
   degree-`d` number fields `F` and `x ∈ F \ {0, 1}`.
2. For all `ε ≤ 0` (including `ε = 0`) and `C : ℝ`, `¬ AlpogeSharpAbcInequalityAt d ε C`, and
   `admissibleDiscriminantWeights d ⊆ Set.Ioi 1`. -/
@[open_question, search_keys "number field abc" "unit discriminant weight" "nonlinear radical penalty" "AbcInequalityFields" "Vojta discriminant"]
def UnitDiscriminantWeightRefutationUnderArbitraryRadicalPenalty : Prop :=
  (∀ {d : ℕ}, 2 ≤ d → ∀ {κ_disc : ℝ}, κ_disc ≤ 1 → ∀ (Φ : ℝ → ℝ),
    ¬ (∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
        ∀ x : F, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤
            Φ (masserRamifiedLogRadical x) +
              κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)))) ∧
  (∀ {d : ℕ}, 2 ≤ d → ∀ {κ_disc : ℝ}, κ_disc ≤ 1 → ∀ (Φ : ℝ → ℝ),
    ¬ (∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
        ∀ x : F, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤
            Φ (logarithmicRadical x) +
              κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)))) ∧
  (∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, ε ≤ 0 → ∀ (C : ℝ),
    ¬ AlpogeSharpAbcInequalityAt d ε C) ∧
  (∀ {d : ℕ}, 2 ≤ d → admissibleDiscriminantWeights d ⊆ Set.Ioi 1)

/-- Proof of `UnitDiscriminantWeightRefutationUnderArbitraryRadicalPenalty`. -/
theorem unitDiscriminantWeightRefutationUnderArbitraryRadicalPenalty_proved :
    UnitDiscriminantWeightRefutationUnderArbitraryRadicalPenalty :=
  ⟨fun {_} hd {_} hκ Φ =>
    not_degree_uniform_abc_le_unit_discriminant_weight_any_ramified_radical_fn hd hκ Φ,
   fun {_} hd {_} hκ Φ =>
    not_degree_uniform_abc_le_unit_discriminant_weight_any_radical_fn hd hκ Φ,
   fun {_} hd {_} hε C =>
    not_alpogeSharpAbcInequalityAt_of_nonpos_eps hd hε C,
   fun {_} hd =>
    admissibleDiscriminantWeights_subset_Ioi_one hd⟩

/-! ## Open next question in the vein -/

/-- **Bounded-Radical Subpolynomial Power-of-`log |discr F|` Excess Question**:
At a fixed field degree `d ≥ 2`, does there exist an exponent `0 < ν < 1`, a fixed ramified-radical
ceiling `B : ℝ`, and a constant `c > 0` such that for arbitrarily large discriminant thresholds
`D_min : ℝ`, there exist a degree-`d` number field `F` with `|(NumberField.discr F : ℝ)| ≥ D_min`
and `x ∈ F \ {0, 1}` satisfying `masserRamifiedLogRadical x ≤ B` and
`c * (Real.log |(NumberField.discr F : ℝ)|) ^ ν ≤ absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)`? -/
@[open_question, search_keys "Masser 2002" "bounded radical abc" "number field discriminant excess" "uniform S-unit height"]
def BoundedRadicalSubpolynomialDiscriminantExcessQuestion : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∃ (ν B c : ℝ), 0 < ν ∧ ν < 1 ∧ 0 < c ∧
      ∀ D_min : ℝ,
        ∃ (F : Type) (_ : Field F) (_ : NumberField F) (x : F),
          Module.finrank ℚ F = d ∧
          x ≠ 0 ∧ x ≠ 1 ∧
          D_min ≤ |(NumberField.discr F : ℝ)| ∧
          masserRamifiedLogRadical x ≤ B ∧
          c * (Real.log |(NumberField.discr F : ℝ)|) ^ ν ≤
            absoluteLogHeight x - Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)

end TruthMines.VeroneseSubspaceSplittingAndUniformAbc
