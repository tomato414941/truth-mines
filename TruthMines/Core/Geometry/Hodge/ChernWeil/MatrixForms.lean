module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRham
public import TruthMines.Core.Geometry.Hodge.ChernWeil.WedgeLeibniz
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Exterior algebra of matrix-valued smooth forms

Use genuine matrices of tangent forms, with the geometric wedge replacing
scalar product. Their multiplication, cyclic trace and exterior derivative
retain all the degrees needed in the Chern–Weil identities.
-/

namespace TruthMines.Core.Geometry.Hodge.SmoothFormMatrix

open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  {ι κ ν μ : Type*}

/-- Matrix multiplication with the geometric exterior wedge in each summand. -/
public def wedge {k l : ℕ} [Fintype κ]
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix κ ν (SmoothForm E M l)) :
    Matrix ι ν (SmoothForm E M (k + l)) :=
  Matrix.of (fun i j => ∑ h, (a i h).wedge (b h j))

/-- Each entry of a homogeneous matrix product is a sum of wedges. -/
@[simp] public theorem wedge_apply {k l : ℕ} [Fintype κ]
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix κ ν (SmoothForm E M l)) (i : ι) (j : ν) :
    wedge a b i j = ∑ h, (a i h).wedge (b h j) := by
  simp [wedge]

/-- Matrix wedge is additive in the right factor. -/
public theorem wedge_add_right {k l : ℕ} [Fintype κ]
    (a : Matrix ι κ (SmoothForm E M k)) (b c : Matrix κ ν (SmoothForm E M l)) :
    wedge a (b + c) = wedge a b + wedge a c := by
  apply Matrix.ext
  intro i j
  change (∑ h : κ, SmoothForm.wedgeFixedLeft (a i h) (b h j + c h j)) =
    (∑ h : κ, SmoothForm.wedgeFixedLeft (a i h) (b h j)) +
      ∑ h : κ, SmoothForm.wedgeFixedLeft (a i h) (c h j)
  simp_rw [map_add, Finset.sum_add_distrib]

/-- Matrix wedge is additive in the left factor. -/
public theorem wedge_add_left {k l : ℕ} [Fintype κ]
    (a b : Matrix ι κ (SmoothForm E M k)) (c : Matrix κ ν (SmoothForm E M l)) :
    wedge (a + b) c = wedge a c + wedge b c := by
  apply Matrix.ext
  intro i j
  change (∑ h : κ, SmoothForm.wedgeFixedRight (c h j) (a i h + b i h)) =
    (∑ h : κ, SmoothForm.wedgeFixedRight (c h j) (a i h)) +
      ∑ h : κ, SmoothForm.wedgeFixedRight (c h j) (b i h)
  simp_rw [map_add, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] in
private theorem cast_form_sum {k l : ℕ} (h : k = l) (s : Finset ι) (a : ι → SmoothForm E M k) :
    cast (congrArg (SmoothForm E M) h) (∑ i ∈ s, a i) =
      ∑ i ∈ s, cast (congrArg (SmoothForm E M) h) (a i) := by
  cases h
  rfl

private theorem wedge_sum_left {k l : ℕ} (s : Finset ι) (a : ι → SmoothForm E M k)
    (b : SmoothForm E M l) :
    (∑ i ∈ s, a i).wedge b = ∑ i ∈ s, (a i).wedge b :=
  _root_.map_sum (SmoothForm.wedgeFixedRight b) a s

private theorem wedge_sum_right {k l : ℕ} (a : SmoothForm E M k) (s : Finset ι)
    (b : ι → SmoothForm E M l) :
    a.wedge (∑ i ∈ s, b i) = ∑ i ∈ s, a.wedge (b i) :=
  _root_.map_sum (SmoothForm.wedgeFixedLeft a) b s

/-- The graded matrix wedge is associative with its canonical degree transport. -/
public theorem wedge_assoc {k l m : ℕ} [Fintype κ] [Fintype ν]
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix κ ν (SmoothForm E M l))
    (c : Matrix ν μ (SmoothForm E M m)) :
    (wedge (wedge a b) c).map (cast (congrArg (SmoothForm E M) (Nat.add_assoc k l m))) =
      wedge a (wedge b c) := by
  apply Matrix.ext
  intro i j
  change cast (congrArg (SmoothForm E M) (Nat.add_assoc k l m))
      (∑ h : ν, ((∑ t : κ, (a i t).wedge (b t h))).wedge (c h j)) =
    ∑ t : κ, (a i t).wedge (∑ h : ν, (b t h).wedge (c h j))
  rw [cast_form_sum (Nat.add_assoc k l m)]
  simp_rw [wedge_sum_left, cast_form_sum (Nat.add_assoc k l m),
    SmoothForm.wedge_assoc, wedge_sum_right]
  exact Finset.sum_comm

/-- The cyclic trace identity for rectangular matrices of homogeneous smooth forms. -/
public theorem trace_wedge_swap {k l : ℕ} [Fintype ι] [Fintype κ]
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix κ ι (SmoothForm E M l)) :
    cast (congrArg (SmoothForm E M) (Nat.add_comm l k)) (Matrix.trace (wedge b a)) =
      ((-1 : ℝ) ^ (k * l)) • Matrix.trace (wedge a b) := by
  classical
  change cast (congrArg (SmoothForm E M) (Nat.add_comm l k))
      (∑ j : κ, ∑ i : ι, (b j i).wedge (a i j)) =
    ((-1 : ℝ) ^ (k * l)) • ∑ i : ι, ∑ j : κ, (a i j).wedge (b j i)
  rw [cast_form_sum (Nat.add_comm l k)]
  simp_rw [cast_form_sum (Nat.add_comm l k), SmoothForm.wedge_swap]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual exterior derivative applied entrywise to a matrix of forms. -/
public def exteriorDerivative {k : ℕ} (a : Matrix ι κ (SmoothForm E M k)) :
    Matrix ι κ (SmoothForm E M (k + 1)) :=
  a.map SmoothForm.exteriorDerivative

omit [FiniteDimensional ℝ E] in
/-- Entrywise derivative is the derivative of each form entry. -/
@[simp] public theorem exteriorDerivative_apply {k : ℕ}
    (a : Matrix ι κ (SmoothForm E M k)) (i : ι) (j : κ) :
    exteriorDerivative a i j = (a i j).exteriorDerivative := by
  simp [exteriorDerivative]

omit [FiniteDimensional ℝ E] in
/-- Trace commutes with the exterior derivative. -/
public theorem trace_exteriorDerivative {k : ℕ} [Fintype ι] (a : Matrix ι ι (SmoothForm E M k)) :
    Matrix.trace (exteriorDerivative a) = (Matrix.trace a).exteriorDerivative := by
  change (∑ i : ι, (a i i).exteriorDerivative) = (∑ i : ι, a i i).exteriorDerivative
  exact (_root_.map_sum (SmoothForm.exteriorDerivativeLinear (E := E) (M := M) k)
    (fun i => a i i) Finset.univ).symm

/-- Matrix-valued exterior differentiation satisfies the geometric graded product rule. -/
public theorem exteriorDerivative_wedge {k l : ℕ} [Fintype κ]
    (a : Matrix ι κ (SmoothForm E M k)) (b : Matrix κ ν (SmoothForm E M l)) :
    exteriorDerivative (wedge a b) =
      (wedge (exteriorDerivative a) b).map
          (cast (congrArg (SmoothForm E M) (Nat.add_right_comm k 1 l))) +
      ((-1 : ℝ) ^ k) • (wedge a (exteriorDerivative b)).map
          (cast (congrArg (SmoothForm E M) (Nat.add_assoc k l 1).symm)) := by
  apply Matrix.ext
  intro i j
  change (SmoothForm.exteriorDerivativeLinear (k + l)) (∑ h : κ, (a i h).wedge (b h j)) =
    cast (congrArg (SmoothForm E M) (Nat.add_right_comm k 1 l))
        (∑ h : κ, (a i h).exteriorDerivative.wedge (b h j)) +
      ((-1 : ℝ) ^ k) • cast (congrArg (SmoothForm E M) (Nat.add_assoc k l 1).symm)
        (∑ h : κ, (a i h).wedge (b h j).exteriorDerivative)
  rw [map_sum, cast_form_sum (Nat.add_right_comm k 1 l), cast_form_sum (Nat.add_assoc k l 1).symm]
  simp_rw [SmoothForm.exteriorDerivativeLinear_apply, SmoothForm.exteriorDerivative_wedge,
    Finset.sum_add_distrib, Finset.smul_sum]

end

end TruthMines.Core.Geometry.Hodge.SmoothFormMatrix
