module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.ProjectorChern
public import TruthMines.Core.Geometry.Hodge.ChernWeil.PolynomialTransgression
import TruthMines.Core.Geometry.Hodge.ChernWeil.ExteriorDifferential

/-!
# Homotopy invariance and block sums of projector Chern–Weil classes

A polynomial homotopy of smooth idempotents changes the normalized form
only by an exact form in the actual smooth de Rham complex. The proof
projects a primitive in the full native exterior ring onto the preceding
homogeneous degree; degree zero is treated by the zero image there.
-/

namespace TruthMines.Core.Geometry.Hodge

open scoped DirectSum ContDiff Manifold Polynomial
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private local instance exactClosedFormsAddCommGroup (k : ℕ) :
    AddCommGroup ↥(closedForms (E := E) (M := M) k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M k)
    (closedForms (E := E) (M := M) k)

private theorem deRhamClass_eq_of_exterior_exact {k : ℕ}
    (a b : ↥(closedForms (E := E) (M := M) k)) (x : SmoothExteriorRing E M)
    (h : DirectSum.of (SmoothForm E M) k a.val - DirectSum.of (SmoothForm E M) k b.val =
        smoothExteriorDifferential x) :
    deRhamClass a = deRhamClass b := by
  apply (deRhamClass_eq_iff _ _).mpr
  have hh := congrArg (DirectSum.component ℝ ℕ (SmoothForm E M) k) h
  rw [map_sub, smoothExteriorComponent_of, smoothExteriorComponent_of] at hh
  simp at hh
  cases k with
  | zero =>
      rw [smoothExteriorDifferential_component_zero] at hh
      have hs : a - b = 0 := Subtype.ext hh
      rw [hs]
      exact (exactForms 0).zero_mem
  | succ k =>
      rw [smoothExteriorDifferential_component_succ] at hh
      change a - b ∈ LinearMap.range (exteriorDerivativeToClosed k)
      refine LinearMap.mem_range.mpr ⟨DirectSum.component ℝ ℕ (SmoothForm E M) k x, ?_⟩
      exact Subtype.ext hh.symm

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem smoothExteriorParity_of_zero (a : SmoothForm E M 0) :
    smoothExteriorParity (DirectSum.of (SmoothForm E M) 0 a) =
      DirectSum.of (SmoothForm E M) 0 a := by
  rw [smoothExteriorParity_of, pow_zero, one_smul]

private theorem smoothExteriorDifferential_constant (z : ℂ) :
    smoothExteriorDifferential (smoothExteriorConstants (E := E) (M := M) z) = 0 := by
  rw [smoothExteriorConstants_apply, smoothExteriorDifferential_of,
    constantZeroForm_exteriorDerivative, map_zero]

namespace SmoothFormMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem map_smoothExteriorDifferentialLinear_ofHomogeneous (p : Matrix ι ι (SmoothForm E M 0)) :
    (ofHomogeneous p).map (smoothExteriorDifferentialLinear (E := E) (M := M)) =
      ofHomogeneous (exteriorDerivative p) := by
  ext1 i j
  simp only [Matrix.map_apply, ofHomogeneous_apply, smoothExteriorDifferentialLinear_apply,
    smoothExteriorDifferential_of, exteriorDerivative_apply]

set_option maxHeartbeats 500000 in
private theorem projectorTrace_polynomialPath
    (p₀ p₁ : Matrix ι ι (SmoothForm E M 0))
    (P : Matrix ι ι (Polynomial (SmoothExteriorRing E M))) (hp : P * P = P)
    (hcoeff : ∀ i j k, ∃ a : SmoothForm E M 0,
      DirectSum.of (SmoothForm E M) 0 a = (P i j).coeff k)
    (h₀ : ∀ i j, (P i j).eval 0 = ofHomogeneous p₀ i j)
    (h₁ : ∀ i j, (P i j).eval 1 = ofHomogeneous p₁ i j) (n : ℕ) :
    ∃ b : SmoothExteriorRing E M,
      Matrix.trace (ofHomogeneous p₁ * (ofHomogeneous (exteriorDerivative p₁)) ^ (2 * n)) -
      Matrix.trace (ofHomogeneous p₀ * (ofHomogeneous (exteriorDerivative p₀)) ^ (2 * n)) =
        smoothExteriorDifferential b := by
  let D : SmoothExteriorRing E M →ₗ[ℝ] SmoothExteriorRing E M := smoothExteriorDifferentialLinear
  have hD (x : SmoothExteriorRing E M) : D x = smoothExteriorDifferential x :=
    smoothExteriorDifferentialLinear_apply x
  have hDm (x y : SmoothExteriorRing E M) :
      D (x * y) = D x * y + smoothExteriorParity x * D y := by
    simpa only [hD] using smoothExteriorDifferential_mul x y
  have hDsq (x : SmoothExteriorRing E M) : D (D x) = 0 := by
    simpa only [hD] using smoothExteriorDifferential_sq x
  have hDpar (x : SmoothExteriorRing E M) :
      D (smoothExteriorParity x) = -(smoothExteriorParity (D x)) := by
    simpa only [hD] using smoothExteriorDifferential_parity x
  have hσ (i j : ι) (k : ℕ) : smoothExteriorParity ((P i j).coeff k) = (P i j).coeff k := by
    obtain ⟨a, ha⟩ := hcoeff i j k
    exact (congrArg smoothExteriorParity ha.symm).trans ((smoothExteriorParity_of_zero a).trans ha)
  have hc (i j : ι) (k : ℕ) (x : SmoothExteriorRing E M) : Commute ((P i j).coeff k) x := by
    obtain ⟨a, ha⟩ := hcoeff i j k
    rw [← ha]
    exact zeroForm_commute a x
  have hef := PolynomialCylinder.trace_endpoints_exact
    (R := SmoothExteriorRing E M) (ι := ι) smoothExteriorParity D
    smoothExteriorParity_involutive hDm hDsq hDpar P hp hσ hc
    (ofHomogeneous p₀) (ofHomogeneous p₁) h₀ h₁ n
  obtain ⟨b, hb⟩ := hef
  have hmatrix (p : Matrix ι ι (SmoothForm E M 0)) :
      (ofHomogeneous p).map D = ofHomogeneous (exteriorDerivative p) :=
    map_smoothExteriorDifferentialLinear_ofHomogeneous p
  simp only [hmatrix, hD] at hb
  exact ⟨b, hb⟩

/-- The normalized Chern–Weil classes of smooth projectors are invariant
under a polynomial path of smooth idempotents. The path lives in the
actual exterior ring and every coefficient is a smooth zero-form. -/
public theorem projectorChernClass_polynomialPath
    (p₀ p₁ : Matrix ι ι (SmoothForm E M 0))
    (hp₀ : wedge p₀ p₀ = p₀) (hp₁ : wedge p₁ p₁ = p₁)
    (P : Matrix ι ι (Polynomial (SmoothExteriorRing E M))) (hp : P * P = P)
    (hcoeff : ∀ i j k, ∃ a : SmoothForm E M 0,
      DirectSum.of (SmoothForm E M) 0 a = (P i j).coeff k)
    (h₀ : ∀ i j, (P i j).eval 0 = ofHomogeneous p₀ i j)
    (h₁ : ∀ i j, (P i j).eval 1 = ofHomogeneous p₁ i j) (n : ℕ) :
    projectorChernClass p₁ hp₁ n = projectorChernClass p₀ hp₀ n := by
  obtain ⟨b, hb⟩ := projectorTrace_polynomialPath p₀ p₁ P hp hcoeff h₀ h₁ n
  rw [projectorChernClass_eq, projectorChernClass_eq]
  apply deRhamClass_eq_of_exterior_exact _ _ (smoothExteriorConstants (chernNormalization n) * b)
  rw [of_projectorChernClosedForm, of_projectorChernClosedForm, ← mul_sub, hb]
  rw [smoothExteriorDifferential_mul, smoothExteriorDifferential_constant, zero_mul, zero_add]
  rw [smoothExteriorConstants_apply, smoothExteriorParity_of_zero]

end SmoothFormMatrix
end
end TruthMines.Core.Geometry.Hodge

namespace TruthMines.Core.Geometry.Hodge.SmoothFormMatrix

open scoped DirectSum ContDiff Manifold
open Matrix
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E] {ι κ : Type*}

private theorem ofHomogeneous_blockDiagonal {k : ℕ} (p : Matrix ι ι (SmoothForm E M k))
    (q : Matrix κ κ (SmoothForm E M k)) :
    ofHomogeneous (fromBlocks p 0 0 q) = fromBlocks (ofHomogeneous p) 0 0 (ofHomogeneous q) := by
  ext1 i j
  cases i <;> cases j <;> simp [ofHomogeneous_apply, Matrix.fromBlocks]

private theorem ofHomogeneous_zero {k : ℕ} :
    ofHomogeneous (0 : Matrix ι κ (SmoothForm E M k)) = 0 := by
  ext1 i j
  simp [ofHomogeneous_apply]

variable [IsManifold 𝓘(ℝ, E) ∞ M]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [DecidableEq ι] [DecidableEq κ] in
/-- The block sum of genuine smooth projectors is a smooth projector. -/
public theorem wedge_projector_blockDiagonal
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix κ κ (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) :
    wedge (fromBlocks p 0 0 q) (fromBlocks p 0 0 q) = fromBlocks p 0 0 q := by
  classical
  apply ofHomogeneous_injective
  change ofHomogeneous (wedge (fromBlocks p 0 0 q) (fromBlocks p 0 0 q)) =
    ofHomogeneous (fromBlocks p 0 0 q)
  rw [ofHomogeneous_wedge, ofHomogeneous_blockDiagonal, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ofHomogeneous_projector hp, ofHomogeneous_projector hq]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [FiniteDimensional ℝ E] in
private theorem exteriorDerivative_blockDiagonal
    {k : ℕ} (p : Matrix ι ι (SmoothForm E M k)) (q : Matrix κ κ (SmoothForm E M k)) :
    exteriorDerivative (fromBlocks p 0 0 q) =
      fromBlocks (exteriorDerivative p) 0 0 (exteriorDerivative q) := by
  have h : (0 : SmoothForm E M k).exteriorDerivative = 0 :=
    (SmoothForm.exteriorDerivativeLinear k).map_zero
  ext1 i j
  cases i <;> cases j <;> simp [exteriorDerivative_apply, Matrix.fromBlocks, h]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [DecidableEq ι] [DecidableEq κ] in
private theorem trace_block_sum
    (A : Matrix ι ι (SmoothExteriorRing E M)) (B : Matrix κ κ (SmoothExteriorRing E M)) :
    Matrix.trace (fromBlocks A 0 0 B) = Matrix.trace A + Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

private local instance sumClosedFormsAddCommGroup (k : ℕ) :
    AddCommGroup ↥(closedForms (E := E) (M := M) k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M k)
    (closedForms (E := E) (M := M) k)

omit [FiniteDimensional ℝ E] in
private theorem deRhamClass_add {k : ℕ} (a b : ↥(closedForms (E := E) (M := M) k)) :
    deRhamClass (a + b) = deRhamClass a + deRhamClass b :=
  (Submodule.mkQ (exactForms k)).map_add a b

/-- The Chern character is additive on the block sum of smooth projectors. -/
public theorem projectorChernClass_blockDiagonal
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix κ κ (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) (n : ℕ) :
    projectorChernClass (fromBlocks p 0 0 q) (wedge_projector_blockDiagonal hp hq) n =
      projectorChernClass p hp n + projectorChernClass q hq n := by
  let cp := projectorChernClosedForm p hp n
  let cq := projectorChernClosedForm q hq n
  let c := projectorChernClosedForm (fromBlocks p 0 0 q) (wedge_projector_blockDiagonal hp hq) n
  have h : c = cp + cq := by
    apply Subtype.ext
    apply DirectSum.of_injective (β := SmoothForm E M) (2 * n)
    change DirectSum.of (SmoothForm E M) (2 * n) c.val =
      DirectSum.of (SmoothForm E M) (2 * n) (cp.val + cq.val)
    rw [map_add]
    dsimp only [c, cp, cq]
    rw [of_projectorChernClosedForm, of_projectorChernClosedForm, of_projectorChernClosedForm,
      exteriorDerivative_blockDiagonal, ofHomogeneous_blockDiagonal, ofHomogeneous_blockDiagonal,
      fromBlocks_diagonal_pow, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_block_sum, mul_add]
  rw [projectorChernClass_eq, projectorChernClass_eq, projectorChernClass_eq]
  change deRhamClass c = deRhamClass cp + deRhamClass cq
  rw [h, deRhamClass_add]

/-- The zero projector represents the zero Chern character in every degree. -/
public theorem projectorChernClass_zero (h : wedge (0 : Matrix ι ι (SmoothForm E M 0)) 0 = 0) (n : ℕ) :
    projectorChernClass 0 h n = 0 := by
  have hz : projectorChernClosedForm 0 h n = 0 := by
    apply Subtype.ext
    apply DirectSum.of_injective (β := SmoothForm E M) (2 * n)
    change DirectSum.of (SmoothForm E M) (2 * n) (projectorChernClosedForm 0 h n).val = _
    rw [of_projectorChernClosedForm, ofHomogeneous_zero, zero_mul, Matrix.trace_zero, mul_zero]
    exact (map_zero (DirectSum.of (SmoothForm E M) (2 * n))).symm
  rw [projectorChernClass_eq, hz]
  exact (Submodule.mkQ (exactForms (2 * n))).map_zero

end
end TruthMines.Core.Geometry.Hodge.SmoothFormMatrix
