module

public import TruthMines.BlackHoleUniqueness.Calculus4
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import Mathlib.Tactic.Ring

/-!
# Levi-Civita connection and the existing four-dimensional component interface

The entries are the original application's `christoffel4`, not a second
formula. The metric and derivative on the left are the existing intrinsic
objects on the Mathlib tangent bundle. No global coordinates, time orientation
or flatness are assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
namespace TruthMines.BlackHoleUniqueness.ManifoldConnection
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- Metric coefficients in an arbitrary actual chart. This total function
only carries a geometric meaning on the chart target. -/
def metricInChart4 (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) : Sym2Field4 := fun y i j =>
  let x := c.symm y
  g.form x (AtlasChart.field c (basisVec4 i) x) (AtlasChart.field c (basisVec4 j) x)

/-- True component of a geometric connection applied to two coordinate fields. -/
def connectionComponent4 (cov : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (c : OpenPartialHomeomorph M Vec4) (x : M) (k i j : Fin 4) : ℝ :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)
    (mfderiv I₄ I₄ c x
      (cov (AtlasChart.field c (basisVec4 j)) x (AtlasChart.field c (basisVec4 i) x)))) k

/-- A single smooth intrinsic connection, with the project coordinate formula in
every member of the maximal smooth atlas, on its source. This proposition
is the target, not an assumption imposing existence. -/
def intrinsicChartLeviCivita4 (M : Type*) [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold I₄ ∞ M] : Prop :=
  ∀ g : PseudoRiemannianMetric I₄ M,
    ∃ cov : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
      cov.ContMDiffCovariantDerivative ∞ ∧ g.Compatible cov ∧ cov.torsion = 0 ∧
      (∀ (c : OpenPartialHomeomorph M Vec4), c ∈ IsManifold.maximalAtlas I₄ ∞ M → ∀ x : M, x ∈ c.source → ∀ k i j : Fin 4,
        connectionComponent4 cov c x k i j = christoffel4 (metricInChart4 g c) (c x) k i j) ∧
      ∀ alt : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
        g.Compatible alt → alt.torsion = 0 → ∀ (p : M) (Y : PseudoRiemannianMetric.TangentField I₄ M),
          MDifferentiableAt I₄ ((𝓘(ℝ,Vec4)).prod 𝓘(ℝ,Vec4)) (fun q => TotalSpace.mk' Vec4 q (Y q)) p → ∀ X : TangentSpace I₄ p, alt Y p X = cov Y p X


theorem metricRate_inChart4 (g : PseudoRiemannianMetric I₄ M)
    (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source) (i j k : Fin 4) :
    g.metricRate (AtlasChart.field c (basisVec4 i)) (AtlasChart.field c (basisVec4 j))
      (AtlasChart.field c (basisVec4 k)) p =
        pderiv4 i (fun z => metricInChart4 g c z j k) (c p) := by
  exact AtlasChart.rate c hchart hp (fun q => g.form q
    (AtlasChart.field c (basisVec4 j) q) (AtlasChart.field c (basisVec4 k) q)) (basisVec4 i)

theorem metricInChart4_symm (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (z : Vec4) (j k : Fin 4) :
    metricInChart4 g c z j k = metricInChart4 g c z k j := g.symmetric _ _ _

/-- The true chart differential identifies the pulled coordinate fields with
a tangent basis, including its coordinates on arbitrary tangent vectors. -/
theorem exists_chartBasis4 (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source) :
    ∃ B : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p),
      (∀ a, B a = AtlasChart.field c (basisVec4 a) p) ∧ ∀ v k, B.equivFun v k =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c p)
          (mfderiv I₄ I₄ c p v)) k := by
  let x := c p
  let L := mfderiv I₄ I₄ c p
  have hL : L.IsInvertible :=
    AtlasChart.deriv_invertible c hchart hp
  obtain ⟨e, he⟩ := hL
  let C : TangentSpace I₄ p ≃L[ℝ] Vec4 := e.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map C.symm.toLinearEquiv
  let frame := fun n : Fin 4 => AtlasChart.field c (basisVec4 n)
  have push (n : Fin 4) : C (frame n p) = basisVec4 n := by
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) x (e.toContinuousLinearMap (frame n p)) = _
    rw [he]
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) x (mfderiv I₄ I₄ c p
      (AtlasChart.field c (basisVec4 n) p)) = _
    rw [AtlasChart.push_field c hchart _ hp]
    rfl
  have basis_eq (n : Fin 4) : B n = frame n p := by
    apply C.injective
    rw [push]
    change C (C.symm ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis n)) = basisVec4 n
    rw [C.apply_symm_apply]
    exact EuclideanSpace.basisFun_apply (Fin 4) ℝ n
  have repr_eq (v : TangentSpace I₄ p) (k : Fin 4) : B.equivFun v k = (C v) k := by
    rw [Module.Basis.equivFun_apply]
    change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr (C v) k = _
    rw [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  refine ⟨B,basis_eq,?_⟩
  intro v k
  rw [repr_eq]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (e.toContinuousLinearMap v)) k = _
  rw [he]

/-- In such a tangent basis the application metric is literally the intrinsic Gram matrix. -/
theorem metricInChart4_eq_gram (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) {p : M}
    (hp : p ∈ c.source) (B : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (basis_eq : ∀ a, B a = AtlasChart.field c (basisVec4 a) p) :
    metricInChart4 g c (c p) = ChartMetricGram.gram g p B := by
  let x := c p
  let frame := fun a : Fin 4 => AtlasChart.field c (basisVec4 a)
  have hsp : p ∈ c.source := hp
  have xm : c.symm x = p := c.left_inv hsp
  ext a b
  change (fun q => g.form q (frame a q) (frame b q)) (c.symm x) =
    g.form p (B a) (B b)
  simpa only [basis_eq] using congrArg (fun q => g.form q (frame a q) (frame b q)) xm

/-- Nondegeneracy on the manifold supplies the determinant condition at every chart point. -/
theorem metricInChart4_isUnit_det (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {z : Vec4} (hz : z ∈ c.target) : IsUnit (metricInChart4 g c z).det := by
  let e := c
  have hp : e.symm z ∈ c.source := e.map_target hz
  obtain ⟨B,hB,_⟩ := exists_chartBasis4 c hchart hp
  have he := metricInChart4_eq_gram g c hp B hB
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (ChartMetricGram.gram_unit g _ B)
  rw [←he] at hu
  have hz' : c (e.symm z) = z := e.right_inv hz
  rwa [hz'] at hu

/-- Every compatible torsion-free geometric connection has the application's
Christoffel coefficients on every smooth atlas chart, not only the selected chartAt charts. -/
theorem connectionComponent4_eq_christoffel4 (g : PseudoRiemannianMetric I₄ M)
    (cov : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hc : g.Compatible cov) (ht : cov.torsion = 0) (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M}
    (hp : p ∈ c.source) (k i j : Fin 4) :
    connectionComponent4 cov c p k i j = christoffel4 (metricInChart4 g c) (c p) k i j := by
  let x := c p
  let frame := fun a : Fin 4 => AtlasChart.field c (basisVec4 a)
  obtain ⟨B,basis_eq,repr_eq⟩ := exists_chartBasis4 c hchart hp
  have eqG := metricInChart4_eq_gram g c hp B basis_eq
  let v := cov (frame j) p (frame i p)
  have lower (a : Fin 4) : 2 * g.form p v (B a) =
      pderiv4 i (fun z => metricInChart4 g c z j a) x +
      pderiv4 j (fun z => metricInChart4 g c z i a) x -
      pderiv4 a (fun z => metricInChart4 g c z i j) x := by
    have h := AtlasChart.koszul c hchart g cov hc ht hp (basisVec4 i) (basisVec4 j) (basisVec4 a)
    rw [metricRate_inChart4 g c hchart hp,metricRate_inChart4 g c hchart hp,metricRate_inChart4 g c hchart hp] at h
    have hsym : (fun z => metricInChart4 g c z a i) = (fun z => metricInChart4 g c z i a) :=
      funext fun z => metricInChart4_symm g c z a i
    rw [hsym] at h
    rw [basis_eq]
    exact h
  have recover := congrFun (ChartMetricGram.raise_components g p B v) k
  rw [repr_eq] at recover
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (mfderiv I₄ I₄ c p v)) k = _
  rw [←recover]
  unfold christoffel4
  change (∑ a, (ChartMetricGram.gram g p B)⁻¹ k a * g.form p v (B a)) = (1/2:ℝ) * ∑ a,
    (metricInChart4 g c x)⁻¹ k a * (_ + _ - _)
  rw [eqG, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [←lower a]
  ring
/-- The chart and uniqueness clauses follow from geometric existence, without a
coordinate hypothesis. This equivalence does not supply that existence. -/
theorem intrinsicChartLeviCivita4_iff_exists :
    intrinsicChartLeviCivita4 M ↔ ∀ g : PseudoRiemannianMetric I₄ M, g.SmoothLeviCivitaExists := by
  constructor
  · intro h g
    obtain ⟨cov,hs,hc,ht,_,_⟩ := h g
    exact ⟨cov,hs,hc,ht⟩
  · intro h g
    obtain ⟨cov,hs,hc,ht⟩ := h g
    refine ⟨cov,hs,hc,ht,?_,?_⟩
    · intro c hchart p hp k i j
      exact connectionComponent4_eq_christoffel4 g cov hc ht c hchart hp k i j
    · intro alt ha ta p Y hY X
      exact g.compatible_torsionFree_unique alt cov ha hc ta ht p Y hY X


theorem smooth_metric_frame (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) (u v : Vec4) {p : M}
    (hp : p ∈ c.source) : ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞
      (fun q => g.form q (AtlasChart.field c u q) (AtlasChart.field c v q)) p := by
  have hf : ContMDiffAt I₄ ((𝓘(ℝ,Vec4)).prod 𝓘(ℝ,ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.form q (AtlasChart.field c u q) (AtlasChart.field c v q))) p :=
    (g.smooth_form p).clm_bundle_apply₂ (AtlasChart.field_smooth c hchart u hp) (AtlasChart.field_smooth c hchart v hp)
  exact (Bundle.contMDiffAt_section p).mp hf

theorem metricInChart4_contDiffAt (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) (j k : Fin 4)
    {z : Vec4} (hz : z ∈ c.target) :
    ContDiffAt ℝ ∞ (fun y => metricInChart4 g c y j k) z := by
  let e := c
  have hp : e.symm z ∈ c.source := e.map_target hz
  have hi : ContMDiffAt I₄ I₄ ∞ e.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas hchart hz
  exact ((smooth_metric_frame g c hchart (basisVec4 j) (basisVec4 k) hp).comp z hi).contDiffAt

theorem partial_metricInChart4_contDiffAt (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M) (i j k : Fin 4)
    {z : Vec4} (hz : z ∈ c.target) :
    ContDiffAt ℝ ∞ (pderiv4 i (fun y => metricInChart4 g c y j k)) z := by
  exact ((metricInChart4_contDiffAt g c hchart j k hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const


/-- The existing application theorem supplies smoothness of the actual
Christoffel symbols, using only intrinsic metric regularity and nondegeneracy. -/
theorem christoffel4_inChart_contDiffOn (g : PseudoRiemannianMetric I₄ M)
    (c : OpenPartialHomeomorph M Vec4) (hchart : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    (k i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 (metricInChart4 g c) z k i j) c.target := by
  exact contDiffOn_christoffel4 c.open_target
    (fun a b z hz => (metricInChart4_contDiffAt g c hchart a b hz).contDiffWithinAt)
    (fun z hz => isUnit_iff_ne_zero.mp (metricInChart4_isUnit_det g c hchart hz)) k i j

/-- A single actual connection realizes the original coefficients on every smooth
chart; neither the connection nor any compatibility law is hypothesized. The
separate smooth-connection statement additionally concerns arbitrary fields. -/
theorem exists_connection_with_chart_coefficients (g : PseudoRiemannianMetric I₄ M) :
    ∃ D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
      g.Compatible D ∧ D.torsion = 0 ∧ ∀ (c : OpenPartialHomeomorph M Vec4),
        c ∈ IsManifold.maximalAtlas I₄ ∞ M → ∀ p ∈ c.source, ∀ k i j : Fin 4,
        connectionComponent4 D c p k i j = christoffel4 (metricInChart4 g c) (c p) k i j := by
  obtain ⟨D,hg,ht⟩ := AtlasConnection.existsCompatibleTorsionFree g
  exact ⟨D,hg,ht,fun _ hc _ hp => connectionComponent4_eq_christoffel4 g D hg ht _ hc hp⟩

end TruthMines.BlackHoleUniqueness.ManifoldConnection
