module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.OpticalTest
import TruthMines.Results.VacuumSimilarityRigidity.CompactDivergence
import Mathlib.Tactic.Linarith

/-! # Geometric and coordinate rates in the cone chart -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

open Atlas
namespace Clock

variable {g : LorentzianMetric I₄ M} {m : Tensor}
  (A : Clock g m) {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  {p : M}

local notation "e" => coordinate A.e

theorem diff_normal (hp : p ∈ A.e.source) :
    MDifferentiableAt I₄ (I₄).tangent (T% A.N) p :=
  ((A.smooth p hp).contMDiffAt (A.e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)

theorem diff_axis (hp : p ∈ A.e.source) (i : Idx) :
    MDifferentiableAt I₄ (I₄).tangent (T% (e i)) p :=
  AtlasChart.field_mdifferentiable _ A.atlas _ hp

private theorem rate_chart (hp : p ∈ A.e.source) (i : Idx) (f : M → ℝ) (b : V → ℝ)
    (eq : ∀ x ∈ A.e.source, f x = b (A.e x)) :
    mfderiv I₄ 𝓘(ℝ,ℝ) f p (e i p) = dx i b (A.e p) := by
  have he : (fun y => f (A.e.symm y)) =ᶠ[𝓝 (A.e p)] b := by
    filter_upwards [A.e.open_target.mem_nhds (A.e.map_source hp)] with q hq
    rw [eq _ (A.e.map_target hq),A.e.right_inv hq]
  unfold coordinate
  rw [AtlasChart.rate _ A.atlas hp,he.fderiv_eq]
  rfl

private theorem dg (hp : p ∈ A.e.source) (i j k : Idx) :
    g.toPseudoRiemannianMetric.metricRate (e i) (e j) (e k) p =
      dx i (fun q => m q j k) (A.e p) :=
  A.rate_chart hp _ _ _ fun x hx => A.gram x hx _ _

include hc ht in
theorem symbols (hp : p ∈ A.e.source) (hd : (m (A.e p)).det ≠ 0) (i j k : Idx) :
    g.form p (D (e j) p (e i p)) (e k p) =
      ∑ l, m (A.e p) k l * Coordinate.christoffel dx m (A.e p) l i j := by
  have h : 2 * g.form p (D (e j) p (e i p)) (e k p) =
      g.toPseudoRiemannianMetric.metricRate (e i) (e j) (e k) p +
      g.toPseudoRiemannianMetric.metricRate (e j) (e k) (e i) p -
      g.toPseudoRiemannianMetric.metricRate (e k) (e i) (e j) p :=
    AtlasChart.koszul _ A.atlas _ D hc ht hp _ _ _
  have he : g.toPseudoRiemannianMetric.metricRate (e j) (e k) (e i) p =
      dx j (fun q => m q i k) (A.e p) := by
    refine A.rate_chart hp _ _ _ ?_
    intro x hx
    unfold PseudoRiemannianMetric.pairField
    rw [g.symmetric]
    exact A.gram _ hx _ _
  rw [A.dg hp,he,A.dg hp] at h
  rw [Coordinate.lower_christoffel dx hd]
  linarith only [h]

theorem lowered (hp : p ∈ A.e.source) (i : Idx) :
    g.form p (A.N p) (e i p) =
      ∑ l, m (A.e p) i l * normal (m (A.e p)) l := by
  rw [g.symmetric,A.components _ hp,map_sum]
  simp only [map_smul,smul_eq_mul,A.gram p hp,mul_comm]

include hc ht in
theorem normal_rate (hp : p ∈ A.e.source) (hd : (m (A.e p)).det ≠ 0) (i j : Idx) :
    g.form p (D A.N p (e i p)) (e j p) =
      dx i (fun q => ∑ l, m q j l * normal (m q) l) (A.e p) -
        ∑ l, Coordinate.christoffel dx m (A.e p) l i j *
          ∑ a, m (A.e p) l a * normal (m (A.e p)) a := by
  have h := hc p A.N (e j) (A.diff_normal hp) (A.diff_axis hp j) (e i p)
  unfold PseudoRiemannianMetric.pairField at h
  rw [A.rate_chart hp i _ (fun q => ∑ l, m q j l * normal (m q) l)
    (fun x hx => A.lowered hx _)] at h
  rw [h]
  symm
  apply sub_eq_of_eq_add
  congr 1
  rw [A.components _ hp,map_sum]
  simp only [map_smul,smul_eq_mul,A.symbols ht hc hp hd,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  have s : m (A.e p) a l = m (A.e p) l a := by
    rw [← A.gram _ hp,← A.gram _ hp,g.symmetric]
  rw [s]
  ring

include hc in
theorem unit_perp (hp : p ∈ A.e.source) (X : TangentSpace I₄ p) :
    g.form p (D A.N p X) (A.N p) = 0 := by
  have h : mvfderiv I₄ (g.toPseudoRiemannianMetric.pairField A.N A.N) p X =
      g.form p (D A.N p X) (A.N p) + g.form p (D A.N p X) (A.N p) :=
    hc p A.N A.N (A.diff_normal hp) (A.diff_normal hp) X
  have eq : g.toPseudoRiemannianMetric.pairField A.N A.N =ᶠ[𝓝 p] (fun _ => -1) :=
    (A.e.open_source.eventually_mem hp).mono fun _ hx => A.unit _ hx
  rw [same_deriv eq,mvfderiv_const,zero_apply] at h
  linarith only [h]

include hc in
private theorem spatial (hp : p ∈ A.e.source) {j : Idx} (hj : j ≠ 0)
    (X : TangentSpace I₄ p) :
    g.form p (D A.N p X) (e j p) = -g.form p (D (e j) p X) (A.N p) := by
  have h : mvfderiv I₄ (g.toPseudoRiemannianMetric.pairField A.N (e j)) p X =
      g.form p (D A.N p X) (e j p) + g.form p (D (e j) p X) (A.N p) :=
    hc p A.N (e j) (A.diff_normal hp) (A.diff_axis hp j) X
  have eq : g.toPseudoRiemannianMetric.pairField A.N (e j) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [A.e.open_source.mem_nhds hp] with x hx
    exact (A.lower x hx j).trans (by simp [hj])
  rw [same_deriv eq,mvfderiv_const,zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h.symm

include ht hc in
theorem spatial_symmetry (hp : p ∈ A.e.source) {i j : Idx} (hi : i ≠ 0) (hj : j ≠ 0) :
    g.form p (D A.N p (e i p)) (e j p) = g.form p (D A.N p (e j p)) (e i p) := by
  have h : VectorField.mlieBracket I₄ (e i) (e j) p = 0 :=
    AtlasChart.field_bracket _ A.atlas _ _ hp
  rw [← D.torsion_eq_zero_iff.mp ht (A.diff_axis hp i) (A.diff_axis hp j)] at h
  rw [A.spatial hc hp hj,A.spatial hc hp hi,sub_eq_zero.mp h]

end Clock

end TruthMines.Results.VacuumOpticalContinuation
