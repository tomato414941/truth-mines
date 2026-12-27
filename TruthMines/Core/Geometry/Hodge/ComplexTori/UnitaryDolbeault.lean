module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.UnitaryLineBundle
public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultDifferential
public import TruthMines.Core.Geometry.Hodge.ComplexTori.DeRhamAveraging

/-!
# Smooth Dolbeault complex of a unitary character bundle

Forms are sections of the native vector bundle with character transition
on alternating covectors. In the quotient covering atlas the tangent
frame has identity transitions; only the line coordinate transforms.
The projected native exterior derivative is computed in that same flat
holomorphic frame.
-/

namespace TruthMines.Core.Geometry.Hodge.TorusUnitaryBundle

open TorusHodge TorusHodge.Spectral ContinuousAlternatingMap AppellHumbert
open scoped ContDiff Topology
open Set Filter

@[expose] public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] (χ : Character L)

/-- The genuine line-valued `(p,q)`-forms: the Mathlib-bundle sections whose local
coefficients are smooth and have the Hodge weight `(p,q)`. Smoothness checked in
the covering frame is equivalent to the native local trivialization test. -/
structure SmoothTypeForm (p q : ℕ) where
  coeff : Section L χ (F := Alt (p+q) E)
  smooth : ContDiff ℝ ∞ (coverLift L χ coeff)
  pure : ∀ x, K (coverLift L χ coeff x) = weight (p+q) p • coverLift L χ coeff x

/-- Project the actual exterior derivative onto the antiholomorphic
increment, using the existing Hodge-weight projection. -/
def dbarCover {k : ℕ} (p : ℕ) (f : E → Alt k E) (x : E) : Alt (k+1) E :=
  boundedWeight p (extDeriv f x)

/-- The operator on covering coefficients agrees with the Dolbeault expression
in every native holomorphic bundle trivialization. -/
theorem dbarCover_eq_local {k : ℕ} (p : ℕ)
    (a : Section L χ (F := Alt k E)) (i : ComplexTorus L) {x : E} (hx : x ∈ (chart L i).target) :
    dbarCover p (coverLift L χ a) x = dbarCover p (localCoefficient L χ a i) x := by
  have he : localCoefficient L χ a i =ᶠ[𝓝 x] coverLift L χ a := by
    filter_upwards [(chart L i).open_target.mem_nhds hx] with y hy
    exact localCoefficient_eq_coverLift L χ a i y hy
  simp only [dbarCover, extDeriv]
  rw [he.fderiv_eq]

/-- Translation-equivariance of the actual projected exterior derivative.
This is the bundle-valued counterpart of the periodic derivative. -/
theorem dbarCover_equivariant {k : ℕ} (p : ℕ) (f : E → Alt k E)
    (hf : ContDiff ℝ ∞ f) (h : IsEquivariant L χ f) :
    IsEquivariant L χ (dbarCover p f) := by
  intro v x
  have hd := hf.differentiable (by simp)
  have heq : f ∘ (fun y => y + (v : E)) = scalar L χ v • f := funext (h v)
  have HD := (hd (x + (v : E))).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (v : E))
  have HD' : HasFDerivAt (scalar L χ v • f) (fderiv ℝ f (x + (v : E))) x := by
    simpa only [id_eq, heq, ContinuousLinearMap.comp_id] using HD
  have hderiv : fderiv ℝ f (x + (v : E)) = scalar L χ v • fderiv ℝ f x := by
    rw [← HD'.fderiv, fderiv_const_smul (hd x)]
  unfold dbarCover extDeriv
  rw [hderiv, alternatizeUncurryFin_smul, map_smul]

/-- The native Dolbeault operator descends to smooth type forms in the
actual character bundle, increasing the antiholomorphic degree. -/
def differential (p q : ℕ) (a : SmoothTypeForm L χ p q) :
    SmoothTypeForm L χ p (q+1) := by
  let f := coverLift L χ a.coeff
  have he := dbarCover_equivariant L χ p f a.smooth
    (coverLift_equivariant L χ a.coeff)
  refine ⟨ofCover L χ (dbarCover p f), ?_, ?_⟩
  · rw [coverLift_ofCover L χ _ he]
    exact ((boundedWeight (E := E) (k := (p+q)+1) p).restrictScalars ℝ).contDiff.comp
      (TruthMines.Core.Geometry.Hodge.DeRham.extDeriv_contDiff a.smooth)
  · rw [coverLift_ofCover L χ _ he]
    intro x
    rw [dbarCover, boundedWeight_eq]
    exact (K_split (extDeriv f x)).2 p

/-- The descended differential uses precisely the covering-frame operator. -/
@[simp] theorem coverLift_differential (p q : ℕ) (a : SmoothTypeForm L χ p q) :
    coverLift L χ (differential L χ p q a).coeff =
      dbarCover p (coverLift L χ a.coeff) :=
  coverLift_ofCover L χ _ (dbarCover_equivariant L χ p _ a.smooth
    (coverLift_equivariant L χ a.coeff))

/-- The all-bidegree vanishing target (Kasuya, Proposition 2.4, in the unitary
model of Lemma 2.3). Closed sections vanish in antiholomorphic degree zero;
in positive degree they have smooth primitives of the preceding type.
The compact full-lattice and nontrivial-character case is proved in the shifted Fourier construction. -/
def UnitaryDolbeaultAcyclic : Prop :=
  ∀ p : ℕ,
    (∀ a : SmoothTypeForm L χ p 0,
      dbarCover p (coverLift L χ a.coeff) = 0 → a.coeff = 0) ∧
    ∀ (q : ℕ) (a : SmoothTypeForm L χ p (q+1)),
      dbarCover p (coverLift L χ a.coeff) = 0 →
        ∃ b : SmoothTypeForm L χ p q, dbarCover p (coverLift L χ b.coeff) = coverLift L χ a.coeff

end
end

end TruthMines.Core.Geometry.Hodge.TorusUnitaryBundle
