module

public import TruthMines.BlackHoleUniqueness.IntrinsicSignature
public import TruthMines.BlackHoleUniqueness.ChartVacuumCriterion

/-!
# Signed coordinate realization of the four-dimensional Einstein vacuum equation
The goal concerns genuine smooth Lorentzian metrics, their Levi-Civita connection,
and its Ricci tensor on every tangent fibre of the open coordinate manifold.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness.ManifoldConnection
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuum
open ManifoldCurvature ManifoldKilling.OpenModel
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- The geometric vacuum equation requires an actual smooth torsion-free metric connection
and vanishing of its bilinear Ricci tensor on every tangent fibre. -/
def IsIntrinsicVacuum (g : LorentzianMetric I₄ M) : Prop :=
  ∃ D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
    ∃ hg : g.toPseudoRiemannianMetric.Compatible D, ∃ ht : D.torsion = 0,
      D.ContMDiffCovariantDerivative ∞ ∧
      ∀ p : M, ricciTensor D (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht) ht p = 0

/-- For arbitrary smooth signed metric coefficients, the original coordinate vacuum
equation holds if and only if the Lorentzian metric they construct is intrinsically vacuum. -/
theorem coordinateVacuum_iff_intrinsicVacuum (U : TopologicalSpace.Opens Vec4) (h : Sym2Field4)
    (hs : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z i j) U)
    (hL : IsLorentzianMetric4 h U) :
    SatisfiesEinsteinVacuum4 h U ↔ IsIntrinsicVacuum (lorentzianOfComponents U h hs hL) := by
  let g := lorentzianOfComponents U h hs hL
  have hrep (x : U) (z : Vec4) (hz : z ∈ U) : metricInChart4 g.toPseudoRiemannianMetric (chartAt Vec4 x) z = h z :=
    ManifoldKilling.OpenModel.metricOfComponents_chart U h hs (fun z hz => (hL z hz).isSymm)
      (fun z hz => ne_of_lt (hL z hz).det_neg) x hz
  have criterion (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : U → Type _))
      (hg : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (p : U) :
      ricciTensor D (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht) ht p = 0 ↔
        ∀ i j, ricci4 h p.val i j = 0 :=
    ricci_zero_iff_coordinate_germ g.toPseudoRiemannianMetric D hg ht (chartAt Vec4 p)
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p) U.isOpen p.prop (hrep p)
  constructor
  · intro hv
    obtain ⟨D,hd,hg,ht,_⟩ := intrinsicChartLeviCivita4_holds g.toPseudoRiemannianMetric
    exact ⟨D,hg,ht,hd,fun p => (criterion D hg ht p).2 (hv.ricci_zero p p.prop)⟩
  · rintro ⟨D,hg,ht,_,hv⟩
    exact ⟨U.isOpen,hs,hL,fun z hz => (criterion D hg ht ⟨z,hz⟩).1 (hv ⟨z,hz⟩)⟩


/-- Local coordinate vacuum data and geometric Lorentzian vacuum metrics are equivalent.
No regularity, signature, Ricci vanishing, or representation of the supplied field is
assumed on either side; the representation is part of the geometric conclusion. -/
def SignedVacuumRealization4 : Prop :=
  ∀ (U : TopologicalSpace.Opens Vec4) (h : Sym2Field4),
    SatisfiesEinsteinVacuum4 h U ↔
    ∃ g : LorentzianMetric I₄ U,
      (∀ x : U, ∀ z ∈ U, metricInChart4 g.toPseudoRiemannianMetric (chartAt Vec4 x) z = h z) ∧
      IsIntrinsicVacuum g

end TruthMines.BlackHoleUniqueness.ManifoldVacuum
