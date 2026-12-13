import TruthMines.HigherDimErdosSzekeres.Dim5Gon9
import TruthMines.HigherDimErdosSzekeres.Dim4Gon8
import TruthMines.HigherDimErdosSzekeres.Dim4Gon9

/-!
# Higher-Dimensional Erdős–Szekeres and Convex Hole Lower Bounds

This module combines the 5-dimensional and 4-dimensional general-position witnesses to
establish unconditional kernel-verified lower bounds:

- `g^(5)(9) ≥ 13` and `h^(5)(9) ≥ 13` (`Dim5Gon9.lean`),
- `g^(4)(8) ≥ 13` and `h^(4)(8) ≥ 13` (`Dim4Gon8.lean`),
- `g^(4)(9) ≥ 15` and `h^(4)(9) ≥ 15` (`Dim4Gon9.lean`).

Combined with Scheucher's upper bounds (`arXiv:2105.08406`), the first four settle the exact
values `g^(5)(9) = h^(5)(9) = 13` and `g^(4)(8) = h^(4)(8) = 13`, while `g^(4)(9) ≥ 15` and
`h^(4)(9) ≥ 15` settle `FourDimNineGonLowerBound`.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimErdosSzekeres

/-- Combined 5-dimensional lower bounds: `g^(5)(9) ≥ 13` and `h^(5)(9) ≥ 13`. -/
theorem dim_5_9_gon_and_hole_lower_bounds :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 5 9 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 5 9 :=
  ⟨erdosSzekeresThreshold_5_9_ge, convexHoleThreshold_5_9_ge⟩

/-- Combined 4-dimensional lower bounds: `g^(4)(8) ≥ 13` and `h^(4)(8) ≥ 13`. -/
theorem dim_4_8_gon_and_hole_lower_bounds :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 8 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 4 8 :=
  ⟨erdosSzekeresThreshold_4_8_ge, convexHoleThreshold_4_8_ge⟩

/-- Combined 4-dimensional 9-gon lower bounds: `g^(4)(9) ≥ 15` and `h^(4)(9) ≥ 15`. -/
theorem dim_4_9_gon_and_hole_lower_bounds :
    ((15 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 9 ∧
    ((15 : ℕ) : ENat) ≤ convexHoleThreshold 4 9 :=
  ⟨erdosSzekeresThreshold_4_9_ge, convexHoleThreshold_4_9_ge⟩

/-- Combined flagship threshold summary for all higher-dimensional instances. -/
theorem higher_dim_erdos_szekeres_flagship_bounds :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 5 9 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 5 9 ∧
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 8 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 4 8 ∧
    ((15 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 9 ∧
    ((15 : ℕ) : ENat) ≤ convexHoleThreshold 4 9 :=
  ⟨erdosSzekeresThreshold_5_9_ge, convexHoleThreshold_5_9_ge,
    erdosSzekeresThreshold_4_8_ge, convexHoleThreshold_4_8_ge,
    erdosSzekeresThreshold_4_9_ge, convexHoleThreshold_4_9_ge⟩

end TruthMines.HigherDimErdosSzekeres
