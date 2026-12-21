module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisPoints

/-!
# Continuous cohomological descent for elliptic points

The integral coefficient module is the actual geometric point group
of a Weierstrass curve over a number field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open TruthMines.Core.NumberTheory.Transcendence

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- Continuous first Galois cohomology of the geometric point module. -/
abbrev PointH1 (W : WeierstrassCurve K) :=
  ContinuousCohomology.H1Continuous (pointRep W)

/-- Continuous inflation–restriction with the Weierstrass point module,
with injective inflation and exactness at the absolute cohomology. -/
theorem point_inflation_restriction (W : WeierstrassCurve K)
    (N : Subgroup (GK K)) [N.Normal] :
    Function.Injective (ContinuousCohomology.inflation (pointRep W) N) ∧
    Function.Exact (ContinuousCohomology.inflation (pointRep W) N)
      (ContinuousCohomology.restriction (pointRep W) N) :=
  ⟨ContinuousCohomology.inflation_injective _ _,
    ContinuousCohomology.inflation_restriction_exact _ _ (locallyConstant_pointOrbit W)⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic
