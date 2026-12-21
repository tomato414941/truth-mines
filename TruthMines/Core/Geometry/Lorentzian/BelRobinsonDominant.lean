module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full Bel–Robinson dominant property

This draft specifies the four-dimensional Weyl case of Senovilla, *Super-energy tensors*,
Theorem 4.1, for the existing smooth Lorentzian metric and Bel–Robinson contraction.
The conclusion is a proposition under development, not a proved theorem.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {x : M}
local notation "V" => TangentSpace I x

namespace LorentzianMetric

/-- The closed causal cone selected by a timelike reference vector on the same tangent fibre.
The zero vector is included. -/
def FutureCausalAt (g : LorentzianMetric I M) (t v : V) : Prop :=
  g.form x v v ≤ 0 ∧ g.form x t v ≤ 0

/-- Move a closed-cone vector into the timelike interior along its unit reference observer. -/
theorem FutureCausalAt.timelike_perturbation (g : LorentzianMetric I M) {t v : V}
    (ht : g.form x t t = -1) (hv : g.FutureCausalAt t v)
    {ε : ℝ} (hε : 0 < ε) :
    g.form x (v + ε • t) (v + ε • t) < 0 ∧
      g.FutureCausalAt t (v + ε • t) := by
  have htime : g.form x (v + ε • t) (v + ε • t) =
      g.form x v v + 2 * ε * g.form x t v - ε ^ 2 := by
    simp [ht, smul_eq_mul, g.symmetric x v t]
    ring
  have hcross := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * ε) hv.2
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hgood : g.form x (v + ε • t) (v + ε • t) < 0 := by rw [htime]; linarith [hv.1]
  refine ⟨hgood, hgood.le, ?_⟩
  simp [ht, smul_eq_mul]
  linarith [hv.2]

end LorentzianMetric

namespace BelRobinson

variable [FiniteDimensional ℝ E]

/-- Unproved draft target: positivity on four independent vectors in the same closed future
causal cone, for the standard Bel–Robinson tensor of an algebraic Weyl tensor. -/
def dominant_property_statement (g : LorentzianMetric I M) : Prop :=
  Module.finrank ℝ E = 4 →
    ∀ (W : CovariantFour V) (t u v w z : V),
      IsWeylAt g W → g.form x t t = -1 →
      g.FutureCausalAt t u → g.FutureCausalAt t v →
      g.FutureCausalAt t w → g.FutureCausalAt t z →
      0 ≤ belRobinson g W u v w z

end BelRobinson

end TruthMines.Core.Geometry.Lorentzian
