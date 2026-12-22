module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.ExteriorRing
import Mathlib.Tactic.Abel

/-!
# The differential on the exterior ring of smooth forms

The genuine exterior derivative acts on the native direct sum by raising the
degree. It is a square-zero derivation twisted by the degree parity.
-/

namespace TruthMines.Core.Geometry.Hodge

open scoped DirectSum ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

private def parityAt (k : ℕ) : SmoothForm E M k →+ SmoothExteriorRing E M :=
  (DirectSum.of (SmoothForm E M) k).comp
    (((-1 : ℝ) ^ k) • (LinearMap.id : SmoothForm E M k →ₗ[ℝ] SmoothForm E M k)).toAddMonoidHom

omit [FiniteDimensional ℝ E] in
private theorem of_cast_smoothForm {k l : ℕ} (h : k = l) (a : SmoothForm E M k) :
    DirectSum.of (SmoothForm E M) l (cast (congrArg (SmoothForm E M) h) a) =
      DirectSum.of (SmoothForm E M) k a := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] in
private theorem cast_smul_smoothForm {k l : ℕ} (h : k = l) (r : ℝ) (a : SmoothForm E M k) :
    cast (congrArg (SmoothForm E M) h) (r • a) =
      r • cast (congrArg (SmoothForm E M) h) a := by
  cases h
  rfl

/-- Parity multiplies each homogeneous degree by its Koszul sign. -/
public def smoothExteriorParity : SmoothExteriorRing E M →+* SmoothExteriorRing E M :=
  DirectSum.toSemiring (parityAt (E := E) (M := M))
    (by
      change DirectSum.of (SmoothForm E M) 0
        (((-1 : ℝ) ^ 0) • (GradedMonoid.GOne.one : SmoothForm E M 0)) = 1
      simp only [pow_zero, one_smul]
      exact (DirectSum.one_def (SmoothForm E M)).symm)
    (by
      intro k l a b
      change DirectSum.of (SmoothForm E M) (k + l) (((-1 : ℝ) ^ (k + l)) • a.wedge b) =
        DirectSum.of (SmoothForm E M) k (((-1 : ℝ) ^ k) • a) *
          DirectSum.of (SmoothForm E M) l (((-1 : ℝ) ^ l) • b)
      have h (r s : ℝ) : (r • a).wedge (s • b) = (r * s) • a.wedge b := by
        calc
          (r • a).wedge (s • b) = r • a.wedge (s • b) :=
            (SmoothForm.wedgeFixedRight (s • b)).map_smul r a
          _ = r • s • a.wedge b :=
            congrArg (r • ·) ((SmoothForm.wedgeFixedLeft a).map_smul s b)
          _ = (r * s) • a.wedge b := smul_smul r s _
      rw [smoothExterior_of_mul, h, pow_add])

/-- On a homogeneous form parity is the standard sign. -/
@[simp] public theorem smoothExteriorParity_of {k : ℕ} (a : SmoothForm E M k) :
    smoothExteriorParity (DirectSum.of (SmoothForm E M) k a) =
      DirectSum.of (SmoothForm E M) k (((-1 : ℝ) ^ k) • a) := by
  rw [smoothExteriorParity, DirectSum.toSemiring_of]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The exterior differential on the native direct sum shifts each form degree by one. -/
public def smoothExteriorDifferential : SmoothExteriorRing E M →+ SmoothExteriorRing E M :=
  DirectSum.toAddMonoid (fun k =>
    (DirectSum.of (SmoothForm E M) (k + 1)).comp
      (SmoothForm.exteriorDerivativeLinear (E := E) (M := M) k).toAddMonoidHom)

/-- This is the actual manifold derivative on homogeneous forms. -/
@[simp] public theorem smoothExteriorDifferential_of {k : ℕ} (a : SmoothForm E M k) :
    smoothExteriorDifferential (DirectSum.of (SmoothForm E M) k a) =
      DirectSum.of (SmoothForm E M) (k + 1) a.exteriorDerivative := by
  rw [smoothExteriorDifferential, DirectSum.toAddMonoid_of]
  rfl

/-- The genuine exterior derivative is a graded derivation on the exterior ring. -/
public theorem smoothExteriorDifferential_mul (x y : SmoothExteriorRing E M) :
    smoothExteriorDifferential (x * y) =
      smoothExteriorDifferential x * y + smoothExteriorParity x * smoothExteriorDifferential y := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro k a
    refine DirectSum.induction_on y ?_ ?_ ?_
    · simp
    · intro l b
      simp only [smoothExterior_of_mul, smoothExteriorDifferential_of, smoothExteriorParity_of,
        SmoothForm.exteriorDerivative_wedge, map_add]
      rw [of_cast_smoothForm (Nat.add_right_comm k 1 l),
        ← cast_smul_smoothForm (Nat.add_assoc k l 1).symm,
        of_cast_smoothForm (Nat.add_assoc k l 1).symm]
      have h : (((-1 : ℝ) ^ k) • a).wedge b.exteriorDerivative =
          ((-1 : ℝ) ^ k) • a.wedge b.exteriorDerivative :=
        (SmoothForm.wedgeFixedRight b.exteriorDerivative).map_smul _ a
      rw [h]
    · intro u v hu hv
      simp only [mul_add, map_add, hu, hv]
      abel
  · intro u v hu hv
    simp only [add_mul, map_add, hu, hv]
    abel

/-- The ordinary exterior differential squares to zero on the direct sum of all degrees. -/
public theorem smoothExteriorDifferential_sq (x : SmoothExteriorRing E M) :
    smoothExteriorDifferential (smoothExteriorDifferential x) = 0 := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro k a
    rw [smoothExteriorDifferential_of, smoothExteriorDifferential_of,
      show a.exteriorDerivative.exteriorDerivative = 0 from
        SmoothForm.ext a.exteriorDerivative_exteriorDerivative, map_zero]
  · intro u v hu hv
    simp only [map_add, hu, hv, add_zero]

end

end TruthMines.Core.Geometry.Hodge
