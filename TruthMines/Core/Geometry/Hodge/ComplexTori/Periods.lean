module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Geometry.Manifold.Instances.Quotient

section

/-!
# Riemann periods of principally marked complex tori

The quotient is the actual Mathlib additive quotient by a discrete full lattice.
The covering projection and the first-half complex basis are proved here.
The forward period normalization and converse construction are explicit unfinished
targets of this initial foundation interface. No Hodge-cohomology statement is made.

Reference: Birkenhake–Lange, *Complex Abelian Varieties*, Ch. 4, §2.
-/

open scoped BigOperators
open Complex

namespace TruthMines.Core.Geometry.Hodge

@[expose] public section
noncomputable section

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- An integral Riemann form on an actual lattice, in the convention
`E(v, i • v) > 0`. This encodes the standard alternating polarization
data, not the existence of an algebraic line bundle. -/
structure RiemannForm (L : Submodule ℤ V) where
  bilin : LinearMap.BilinForm ℝ V
  alternating : bilin.IsAlt
  compatible : ∀ u v : V, bilin (I • u) (I • v) = bilin u v
  positive : ∀ v : V, v ≠ 0 → 0 < bilin v (I • v)
  integral : ∀ u v : L, ∃ a : ℤ, (a : ℝ) = bilin u.val v.val

/-- A symplectic integral basis for the principal Riemann form. -/
structure PrincipalMarking {L : Submodule ℤ V} (R : RiemannForm L) (ι : Type*) [DecidableEq ι] where
  basis : Module.Basis (ι ⊕ ι) ℤ L
  aa : ∀ i j, R.bilin (basis (.inl i)).val (basis (.inl j)).val = 0
  bb : ∀ i j, R.bilin (basis (.inr i)).val (basis (.inr j)).val = 0
  ab : ∀ i j, R.bilin (basis (.inl i)).val (basis (.inr j)).val = if i = j then 1 else 0

abbrev PrincipalMarking.a {L : Submodule ℤ V} {R : RiemannForm L}
    (B : PrincipalMarking R ι) (i : ι) : V := (B.basis (.inl i)).val

abbrev PrincipalMarking.b {L : Submodule ℤ V} {R : RiemannForm L}
    (B : PrincipalMarking R ι) (i : ι) : V := (B.basis (.inr i)).val

/-- The genuine topological group quotient underlying a complex torus. -/
abbrev ComplexTorus (L : Submodule ℤ V) := V ⧸ L.toAddSubgroup

omit [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
/-- Projection to the actual torus quotient is a covering map. -/
theorem torus_projection_covering (L : Submodule ℤ V) [DiscreteTopology L] :
    IsCoveringMap (QuotientAddGroup.mk (s := L.toAddSubgroup)) :=
  (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isCoveringMap

/-- The canonical local chart construction along the quotient projection.
This supplies charts on the actual quotient, not a second torus type. -/
abbrev torusChartedSpace (L : Submodule ℤ V) [DiscreteTopology L] :
    ChartedSpace V (ComplexTorus L) :=
  (torus_projection_covering L).isLocalHomeomorph.chartedSpace Quotient.mk_surjective


private def rSpan {L : Submodule ℤ V} {R : RiemannForm L}
    (B : PrincipalMarking R ι) (c : ι → ℝ) : V := ∑ i, c i • B.a i

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem rSpan_isotropic {L : Submodule ℤ V} {R : RiemannForm L}
    (B : PrincipalMarking R ι) (c d : ι → ℝ) :
    R.bilin (rSpan B c) (rSpan B d) = 0 := by
  simp [rSpan, map_sum, LinearMap.sum_apply, B.aa]

omit [IsScalarTower ℝ ℂ V] in
private theorem rSpan_injective {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (B : PrincipalMarking R ι) (c : ι → ℝ) (h : rSpan B c = 0) :
    ∀ i, c i = 0 := by
  let b := B.basis.ofZLatticeBasis ℝ L
  have hsum : ∑ i : ι ⊕ ι, (Sum.elim c (fun _ => 0) i) • b i = 0 := by
    rw [Fintype.sum_sum_type]
    simpa [b,rSpan] using h
  have he := Fintype.linearIndependent_iff.1 b.linearIndependent (Sum.elim c (fun _ => 0)) hsum
  exact fun i => he (.inl i)

/-- The first half of a principal marking is linearly independent over the
complex numbers, not just over the reals. The argument uses positivity of
the Riemann form to make the real isotropic span transverse to its complex
translate. -/
theorem firstHalf_complexIndependent {L : Submodule ℤ V}
    [DiscreteTopology L] [IsZLattice ℝ L] {R : RiemannForm L}
    (B : PrincipalMarking R ι) : LinearIndependent ℂ B.a := by
  apply Fintype.linearIndependent_iff.2
  intro c hc
  let x := rSpan B (fun i => (c i).re)
  let y := rSpan B (fun i => (c i).im)
  have hsplit : ∑ i, c i • B.a i = x + I • y := by
    simp only [x,y,rSpan,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    conv_lhs => rw [← Complex.re_add_im (c i)]
    rw [add_smul, mul_comm _ I, mul_smul]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [hsplit] at hc
  have hxy : x = -(I • y) := eq_neg_iff_add_eq_zero.mpr hc
  have he : R.bilin y x = 0 := rSpan_isotropic B _ _
  rw [hxy,map_neg,neg_eq_zero] at he
  have hy : y=0 := by
    by_contra hne
    exact (ne_of_gt (R.positive _ hne)) he
  have hx : x=0 := by simpa only [hy,smul_zero,add_zero] using hc
  intro i
  apply Complex.ext
  · exact rSpan_injective B _ hx i
  · exact rSpan_injective B _ hy i


end


noncomputable section

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] [FiniteDimensional ℂ V]

/-- The complex basis provided by the first half of a principal symplectic
marking. -/
def firstHalf_complexBasis {L : Submodule ℤ V}
    [DiscreteTopology L] [IsZLattice ℝ L] {R : RiemannForm L}
    (B : PrincipalMarking R ι) : Module.Basis ι ℂ V := by
  refine basisOfLinearIndependentOfCardEqFinrank' B.a (firstHalf_complexIndependent B) ?_
  have h := Module.finrank_eq_card_basis (B.basis.ofZLatticeBasis ℝ L)
  have h' := Module.finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex,h,Fintype.card_sum] at h'
  omega


/-- The full period lattice in its normalized coordinates is generated by
the standard coordinate vectors and the columns of the period matrix. -/
def periodLattice (τ : Matrix ι ι ℂ) : Submodule ℤ (ι → ℂ) :=
  Submodule.span ℤ (Set.range (fun i : ι => Pi.single i (1 : ℂ)) ∪
    Set.range (fun j : ι => fun i : ι => τ i j))

def markedPeriodMatrix {L : Submodule ℤ V} {R : RiemannForm L}
    (B : PrincipalMarking R ι) (e : V ≃ₗ[ℂ] (ι → ℂ)) : Matrix ι ι ℂ :=
  fun i j => e (B.b j) i

/-- The target period data, including the map on the actual group quotients
induced by the complex-linear change of coordinates. -/
structure PeriodNormalForm {L : Submodule ℤ V} {R : RiemannForm L} (B : PrincipalMarking R ι) where
  coord : V ≃ₗ[ℂ] (ι → ℂ)
  first : ∀ i, coord (B.a i) = Pi.single i 1
  symmetric : (markedPeriodMatrix B coord).IsSymm
  positive_im : ((markedPeriodMatrix B coord).map Complex.im).PosDef
  torusEquiv : ComplexTorus L ≃+ ComplexTorus (periodLattice (markedPeriodMatrix B coord))
  torusContinuous : Continuous torusEquiv
  inverseContinuous : Continuous torusEquiv.symm
  torusLift : ∀ x, torusEquiv ((QuotientAddGroup.mk' L.toAddSubgroup) x) =
    (QuotientAddGroup.mk' (periodLattice (markedPeriodMatrix B coord)).toAddSubgroup) (coord x)

variable (ι V)

/-- Forward Riemann period theorem: the target of this development. -/
def RiemannPeriodForward : Prop :=
  ∀ (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
      (R : RiemannForm L) (B : PrincipalMarking R ι), Nonempty (PeriodNormalForm B)

variable {V}

/-- Converse Riemann period theorem: the target of this development. -/
def RiemannPeriodConverse : Prop :=
  ∀ (τ : Matrix ι ι ℂ), τ.IsSymm → (τ.map Complex.im).PosDef →
    ∃ d : DiscreteTopology (periodLattice τ),
      letI := d
      ∃ _ : IsZLattice ℝ (periodLattice τ),
      ∃ (R : RiemannForm (periodLattice τ)) (B : PrincipalMarking R ι),
        (∀ i, B.a i = Pi.single i 1) ∧ ∀ j i, B.b j i = τ i j

end
end
end TruthMines.Core.Geometry.Hodge
end
