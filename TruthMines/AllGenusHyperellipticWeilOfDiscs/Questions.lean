/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import TruthMines.Frontier
import TruthMines.AllGenusHyperellipticWeilOfDiscs.TwoSidedHyperellipticFormalDiscHeights

/-!
# Named Questions and Frontier for All-Genus Hyperelliptic `WeilOfDiscs`, Two-Sided Formal-Disc Heights, and Northcott Finiteness

This module registers the settled theorem and remaining open Effective Mordell–Vojta frontier
question of `TruthMines.AllGenusHyperellipticWeilOfDiscs`, resolving
`TruthMines.DivisorDiscWeilHyperelliptic.HigherGenusHyperellipticWeilOfDiscsBound` across all genera
`g ≥ 1` and all algebraic number fields `F`, establishing constructive non-vacuity and two-sided
Arakelov–Weil height equivalence for `FormalDivisorHeightLe g`, and proving Northcott finiteness of
`F`-rational points of bounded `FormalDivisorHeightLe g`.
-/

set_option autoImplicit false

namespace TruthMines.AllGenusHyperellipticWeilOfDiscs

open scoped BigOperators Classical LaurentSeries Matrix NumberField Polynomial
open Height Module NumberField
open TruthMines.DivisorDiscWeilHyperelliptic

/-! ## Settled questions -/

/-- **All-Genus Smooth Hyperelliptic `WeilOfDiscs`, Two-Sided Arakelov–Weil Formal-Disc Height
Equivalence, and Northcott Finiteness (`SharpMordellConjecture.lean`, `g ≥ 1`)**:
For every genus `g ≥ 1`, every algebraic number field `F`, and every coefficient tuple
`a : Fin (2 * g + 1) → F` with `Squarefree (hyperellipticPoly g a)`:
(1) `{h : ℝ | FormalHeightLe g (hyperellipticSubalgebra g a) h}` is both `Set.Nonempty` and
`BddBelow`;
(2) there exist curve constants `c₋, c₊ : ℝ` such that for every `F`-rational affine point
`(x₀, y₀) ∈ F × F` satisfying `hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)`, the
divisor formal-disc height set
`S = {h : ℝ | FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h}` is both
`Set.Nonempty` and `BddBelow`, with
`(1 / 2 : ℝ) * Height.logHeight₁ x₀ - c₋ ≤ sInf S ∧ sInf S ≤ ((Module.finrank ℚ F : ℝ) + 1 / 2) * Height.logHeight₁ x₀ + c₊`
(in particular settling `TruthMines.DivisorDiscWeilHyperelliptic.HigherGenusHyperellipticWeilOfDiscsBound`);
and
(3) for every height budget `H : ℝ`, the set of `F`-rational affine points `(x₀, y₀) ∈ F × F` on
`y^2 = hyperellipticPoly g a (x)` satisfying
`FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) H` is finite. -/
@[open_question, search_keys "higher genus WeilOfDiscs" "hyperelliptic formal disc height" "Northcott finiteness" "weighted Nullstellensatz" "SharpMordellConjecture" "Alpoge"]
def AllGenusHyperellipticTwoSidedWeilOfDiscsAndNorthcott : Prop :=
  TruthMines.DivisorDiscWeilHyperelliptic.HigherGenusHyperellipticWeilOfDiscsBound ∧
  (∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 1 ≤ g →
    ∀ (a : Fin (2 * g + 1) → F), Squarefree (hyperellipticPoly g a) →
      ({h : ℝ | FormalHeightLe g (hyperellipticSubalgebra g a) h}.Nonempty ∧
        BddBelow {h : ℝ | FormalHeightLe g (hyperellipticSubalgebra g a) h}) ∧
      (∃ (c_neg c_pos : ℝ),
        ∀ (x₀ y₀ : F) (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)),
          let S :=
            {h : ℝ | FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h}
          S.Nonempty ∧ BddBelow S ∧
            (1 / 2 : ℝ) * Height.logHeight₁ x₀ - c_neg ≤ sInf S ∧
            sInf S ≤ ((Module.finrank ℚ F : ℝ) + 1 / 2) * Height.logHeight₁ x₀ + c_pos) ∧
      (∀ H : ℝ,
        {p : F × F | ∃ hpt : p.2 ^ 2 = Polynomial.aeval p.1 (hyperellipticPoly g a),
          FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) H}.Finite))

/-- Unconditional formal proof of `AllGenusHyperellipticTwoSidedWeilOfDiscsAndNorthcott`. -/
theorem allGenusHyperellipticTwoSidedWeilOfDiscsAndNorthcott_proved :
    AllGenusHyperellipticTwoSidedWeilOfDiscsAndNorthcott :=
  ⟨higherGenusHyperellipticWeilOfDiscsBound_proved,
   fun _ _ _ _ hg a hsq =>
    ⟨⟨allGenus_hyperelliptic_formalHeightLe_nonempty hg a,
      allGenus_smooth_hyperelliptic_bddBelow_formalHeightLe hg a hsq⟩,
     allGenus_smooth_hyperelliptic_twoSided_formalDivisorHeight_sandwich hg a hsq,
     allGenus_smooth_hyperelliptic_finite_points_of_formalDivisorHeightLe_le hg a hsq⟩⟩

/-! ## Open frontier questions -/

/-- **Genus-Uniform Polynomial-in-Curve-Height Hyperelliptic Divisor Formal-Disc Conjecture
(`g ≥ 2`, Effective Mordell–Vojta Height Frontier)**:
While an ineffective curve-dependent bound `∃ H_curve : ℝ` on an individual fixed curve of genus
`g ≥ 2` follows non-effectively from Faltings' finiteness theorem combined with the pointwise upper
bound `allGenus_hyperelliptic_formalDivisorHeightLe_linear_upper_bound`, uniform polynomial bounds
in the curve's coefficient heights and base-field discriminant remain open. For every genus `g ≥ 2`,
do there exist genus-only constants `C₁ : ℝ` (`0 < C₁`) and `C₂ : ℕ` (independent of the number
field `F` and coefficient tuple `a`) such that for every algebraic number field `F`, every
`a : Fin (2 * g + 1) → F` with `Squarefree (hyperellipticPoly g a)`, and every `F`-rational affine
point `(x₀, y₀) ∈ F × F` satisfying `hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)`,
`FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) (C₁ * (Real.log |(NumberField.discr F : ℝ)| + (Module.finrank ℚ F : ℝ) + ∑ j : Fin (2 * g + 1), Height.logHeight₁ (a j)) ^ C₂)`? -/
@[open_question, search_keys "effective Mordell conjecture" "Vojta height conjecture" "higher genus hyperelliptic curve" "divisor formal disc height" "SharpMordellConjecture" "Alpoge"]
def PolynomialCurveHeightHyperellipticDivisorDiscConjecture : Prop :=
  ∀ g : ℕ, 2 ≤ g →
    ∃ (C₁ : ℝ) (C₂ : ℕ), 0 < C₁ ∧
      ∀ (F : Type) [Field F] [NumberField F]
        (a : Fin (2 * g + 1) → F), Squarefree (hyperellipticPoly g a) →
        ∀ (x₀ y₀ : F)
          (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)),
          FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt))
            (C₁ * (Real.log |(NumberField.discr F : ℝ)| + (Module.finrank ℚ F : ℝ) +
              ∑ j : Fin (2 * g + 1), Height.logHeight₁ (a j)) ^ C₂)

end TruthMines.AllGenusHyperellipticWeilOfDiscs
