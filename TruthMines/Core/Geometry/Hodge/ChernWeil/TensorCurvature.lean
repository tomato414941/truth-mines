module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.ProjectorChern
public import TruthMines.Core.Geometry.Hodge.ChernWeil.TensorCurvatureRing

/-!
# The tensor-product projector curvature formula

The Kronecker product on genuine homogeneous form matrices realizes
the ordinary Kronecker product over the exterior ring. Applying the
Koszul product rule then gives the sum of the two factor curvatures.
-/

namespace TruthMines.Core.Geometry.Hodge.SmoothFormMatrix

open scoped Kronecker DirectSum ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  {ι κ ν μ : Type*}

/-- The Kronecker product of homogeneous form matrices uses the actual exterior wedge. -/
public def wedgeKronecker {k l : ℕ}
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix ν μ (SmoothForm E M l)) :
    Matrix (ι × ν) (κ × μ) (SmoothForm E M (k + l)) :=
  Matrix.kroneckerMap SmoothForm.wedge a b

@[simp] public theorem wedgeKronecker_apply {k l : ℕ}
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix ν μ (SmoothForm E M l))
    (i : ι × ν) (j : κ × μ) :
    wedgeKronecker a b i j = (a i.1 j.1).wedge (b i.2 j.2) := by
  simp [wedgeKronecker, Matrix.kroneckerMap_apply]

/-- Homogeneous inclusion turns the geometric Kronecker product into the native one. -/
public theorem ofHomogeneous_kronecker {k l : ℕ}
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix ν μ (SmoothForm E M l)) :
    ofHomogeneous (wedgeKronecker a b) = ofHomogeneous a ⊗ₖ ofHomogeneous b := by
  apply Matrix.ext
  intro i j
  simp only [ofHomogeneous_apply, wedgeKronecker_apply, Matrix.kroneckerMap_apply]
  exact (smoothExterior_of_mul (a i.1 j.1) (b i.2 j.2)).symm

omit [FiniteDimensional ℝ E] in
private theorem ofHomogeneous_injective {k : ℕ} :
    Function.Injective (fun x : Matrix ι κ (SmoothForm E M k) => ofHomogeneous x) := by
  intro a b h
  apply Matrix.ext
  intro i j
  apply DirectSum.of_injective (β := SmoothForm E M) k
  simpa only [ofHomogeneous_apply] using congrArg (fun x => x i j) h

omit [FiniteDimensional ℝ E] in
private theorem of_cast_degree {k l : ℕ} (h : k = l) (a : SmoothForm E M k) :
    DirectSum.of (SmoothForm E M) l (cast (congrArg (SmoothForm E M) h) a) =
      DirectSum.of (SmoothForm E M) k a := by
  cases h
  rfl

private theorem of_oneForms_anticommute (a b : SmoothForm E M 1) :
    DirectSum.of (SmoothForm E M) 1 a * DirectSum.of (SmoothForm E M) 1 b =
      -(DirectSum.of (SmoothForm E M) 1 b * DirectSum.of (SmoothForm E M) 1 a) := by
  rw [smoothExterior_of_mul, smoothExterior_of_mul, ← of_cast_degree (Nat.add_comm 1 1) (a.wedge b),
    SmoothForm.wedge_swap b a]
  rw [Nat.mul_one, pow_one, neg_one_smul ℝ (b.wedge a)]
  exact map_neg (DirectSum.of (SmoothForm E M) (1 + 1)) (b.wedge a)

/-- The Kronecker product of two matrices of idempotent zero-forms is idempotent. -/
public theorem wedgeKronecker_projector [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix ν ν (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) :
    wedge (wedgeKronecker p q) (wedgeKronecker p q) = wedgeKronecker p q := by
  apply ofHomogeneous_injective (k := 0)
  change ofHomogeneous (wedge (wedgeKronecker p q) (wedgeKronecker p q)) =
    ofHomogeneous (wedgeKronecker p q)
  rw [ofHomogeneous_wedge, ofHomogeneous_kronecker,
    kronecker_mul_of_commuting_middle _ _ _ _ (fun i j k l => by
      simpa only [ofHomogeneous_apply] using zeroForm_commute (q i j) (ofHomogeneous p k l)),
    ofHomogeneous_projector hp, ofHomogeneous_projector hq]

variable [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem exteriorDerivative_kronecker_zero
    (p : Matrix ι κ (SmoothForm E M 0)) (q : Matrix ν μ (SmoothForm E M 0)) :
    exteriorDerivative (wedgeKronecker p q) =
      wedgeKronecker (exteriorDerivative p) q + wedgeKronecker p (exteriorDerivative q) := by
  apply Matrix.ext
  intro i j
  simp only [exteriorDerivative_apply, wedgeKronecker_apply, Matrix.add_apply]
  have h := SmoothForm.exteriorDerivative_wedge (p i.1 j.1) (q i.2 j.2)
  have e (a : SmoothForm E M 1) (ha : 1 = 1) :
      cast (congrArg (SmoothForm E M) ha) a = a := by cases ha; rfl
  simpa only [e, pow_zero, one_smul] using h

/-- The tensor-product curvature identity for genuine smooth projectors. -/
public theorem projector_curvature_kronecker [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix ν ν (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) :
    ofHomogeneous (wedgeKronecker p q) * (ofHomogeneous (exteriorDerivative (wedgeKronecker p q))) ^ 2 =
      ((ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ 2) ⊗ₖ ofHomogeneous q) +
        (ofHomogeneous p ⊗ₖ (ofHomogeneous q * (ofHomogeneous (exteriorDerivative q)) ^ 2)) := by
  rw [exteriorDerivative_kronecker_zero, ofHomogeneous_add,
    ofHomogeneous_kronecker, ofHomogeneous_kronecker, ofHomogeneous_kronecker]
  exact kronecker_projector_curvature (ofHomogeneous p) (ofHomogeneous (exteriorDerivative p))
    (ofHomogeneous q) (ofHomogeneous (exteriorDerivative q))
    (ofHomogeneous_projector hp) (ofHomogeneous_projector hq)
    (ofHomogeneous_derivative_projector hp) (ofHomogeneous_derivative_projector hq)
    (fun i j z => by simpa only [ofHomogeneous_apply] using zeroForm_commute (p i j) z)
    (fun i j z => by simpa only [ofHomogeneous_apply] using zeroForm_commute (q i j) z)
    (fun i j k l => by
      simpa only [ofHomogeneous_apply, exteriorDerivative_apply] using
        of_oneForms_anticommute ((q i j).exteriorDerivative) ((p k l).exteriorDerivative))

end

end TruthMines.Core.Geometry.Hodge.SmoothFormMatrix
