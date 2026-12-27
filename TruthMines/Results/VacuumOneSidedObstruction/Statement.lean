module

public import TruthMines.Results.VacuumOneSidedObstruction.Statement.Clock

/-! # A barrier to bounding causal production by the positive critical root and energy -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Claim

/-- No C¹ future causal current of the full vacuum curvature jet of
positive order k and a finite symmetric slicing jet can both detect
the top curvature derivative and obey a one-sided production bound
even with arbitrary dependence on the current value.
At clock order one (r = 0), only the nonpositive root is tested. -/
def oneSidedObstruction : Prop :=
  ∀ k r : ℕ, 0 < k → ∀ J : Clock.Reading k r → Vec, ContDiff ℝ 1 J →
    Clock.detects J → ¬Clock.bounded J

end Claim

end TruthMines.Results.VacuumOneSidedObstruction
