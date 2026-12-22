module

public import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Coordinate-frame naturality and finite-dimensional model-chart derivatives
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Core.Geometry.Lorentzian.ChartFrame
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
def constVector (v : E) : (p : E) → TangentSpace I₀ p := fun _ => v
def frameVector (c : M) (v : E) : (x : M) → TangentSpace I₀ x :=
  VectorField.mpullback I₀ I₀ (extChartAt I₀ c) (constVector v)

theorem constVector_mdifferentiable (v : E) (x : E) : MDiffAt (T% (constVector v)) x := by
  have co : ContDiffAt ℝ 1 (constVector v) x := contDiffAt_const
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr co).mdifferentiableAt one_ne_zero

theorem frameVector_mdifferentiable (c : M) (v : E) {x : M} (hx : x ∈ (chartAt E c).source) :
    MDiffAt (T% (frameVector c v)) x := by
  exact (constVector_mdifferentiable v _).mpullback_vectorField
    (contMDiffAt_extChartAt' (n := ∞) hx) (isInvertible_mfderiv_extChartAt (by simpa only [extChartAt_source] using hx)) (by simp)

theorem constVector_bracket (v w : E) : VectorField.mlieBracket I₀ (constVector v) (constVector w) = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  ext x
  change (fderivWithin ℝ (fun _ : E => w) Set.univ x) v - (fderivWithin ℝ (fun _ : E => v) Set.univ x) w = 0
  simp

theorem frameVector_bracket (c : M) (v w : E) {x : M} (hx : x ∈ (chartAt E c).source) :
    VectorField.mlieBracket I₀ (frameVector c v) (frameVector c w) x = 0 := by
  letI : IsManifold I₀ (minSmoothness ℝ 2) M := by simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₀ 2 M)
  have nat := VectorField.mpullback_mlieBracket (I := I₀) (I' := I₀)
    (constVector_mdifferentiable v _) (constVector_mdifferentiable w _)
    (contMDiffAt_extChartAt' (I := I₀) (n := ∞) hx) (by simp)
  unfold frameVector
  rw [← nat, constVector_bracket]
  change (mfderiv I₀ I₀ (extChartAt I₀ c) x).inverse 0 = 0
  exact map_zero _

theorem chart_push_frame (c : M) (v : E) {x : M} (hx : x ∈ (chartAt E c).source) :
    mfderiv I₀ I₀ (extChartAt I₀ c) x (frameVector c v x) = v := by
  let L := mfderiv I₀ I₀ (extChartAt I₀ c) x
  have hi : L.IsInvertible := isInvertible_mfderiv_extChartAt (by simpa only [extChartAt_source] using hx)
  obtain ⟨e,he⟩ := hi
  change L (L.inverse v) = v
  rw [←he,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

/-- Koszul in the actual chart frame. The three Lie-bracket terms vanish by
naturality of manifold pullback, not as assumptions about coordinate fields. -/
theorem chart_koszul (g : PseudoRiemannianMetric I₀ M)
    (cov : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)) (hc : g.Compatible cov)
    (ht : cov.torsion = 0) (c : M) {x : M} (hx : x ∈ (chartAt E c).source) (u v w : E) :
    2 * g.form x (cov (frameVector c v) x (frameVector c u x)) (frameVector c w x) =
     g.metricRate (frameVector c u) (frameVector c v) (frameVector c w) x +
     g.metricRate (frameVector c v) (frameVector c w) (frameVector c u) x -
     g.metricRate (frameVector c w) (frameVector c u) (frameVector c v) x := by
  simpa only [frameVector_bracket c _ _ hx,map_zero,zero_apply,sub_zero,add_zero] using
    g.koszul cov hc ht x _ _ _ (frameVector_mdifferentiable c u hx)
      (frameVector_mdifferentiable c v hx) (frameVector_mdifferentiable c w hx)

/-- The geometric derivative along the chart pullback equals the genuine
Fréchet derivative of the coordinate representation. Nondifferentiable maps
are handled on both sides using the standard Mathlib zero convention. -/
theorem scalar_rate (c : M) {p : M} (hp : p ∈ (chartAt E c).source) (f : M → ℝ) (v : E) :
    mfderiv I₀ 𝓘(ℝ,ℝ) f p (frameVector c v p) =
      fderiv ℝ (fun y => f ((extChartAt I₀ c).symm y)) ((extChartAt I₀ c) p) v := by
  let e := extChartAt I₀ c
  let F := fun y => f (e.symm y)
  have hpe : p ∈ e.source := by simpa only [e,extChartAt_source] using hp
  have htarget : e p ∈ e.target := e.map_source hpe
  have hE : MDifferentiableAt I₀ I₀ e p :=
    (contMDiffAt_extChartAt' (I := I₀) (n := 1) hp).mdifferentiableAt one_ne_zero
  have hInv : MDifferentiableAt I₀ I₀ e.symm (e p) :=
    ((contMDiffOn_extChartAt_symm (I := I₀) (n := 1) c _ htarget).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds htarget)).mdifferentiableAt one_ne_zero
  have eq : F ∘ e =ᶠ[𝓝 p] f := by
    filter_upwards [(chartAt E c).open_source.mem_nhds hp] with q hq
    exact congrArg f (e.left_inv (by simpa only [e,extChartAt_source] using hq))
  by_cases dF : DifferentiableAt ℝ F (e p)
  · have md : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) F (e p) := dF.mdifferentiableAt
    have hEq : (mvfderiv I₀ (F ∘ e) p) (frameVector c v p) =
        (mvfderiv I₀ f p) (frameVector c v p) := by
      unfold mvfderiv
      rw [eq.mfderiv_eq (I := I₀) (I' := 𝓘(ℝ,ℝ))]
      rfl
    change (mvfderiv I₀ f p) (frameVector c v p) = fderiv ℝ F (e p) v
    rw [←hEq, mvfderiv_comp p md hE, ContinuousLinearMap.comp_apply]
    change (mvfderiv I₀ F (e p)) (mfderiv I₀ I₀ (extChartAt I₀ c) p (frameVector c v p)) = _
    rw [chart_push_frame c v hp, mvfderiv_eq_fderiv]
    rfl
  · have nd : ¬ MDifferentiableAt I₀ 𝓘(ℝ,ℝ) f p := by
      intro df
      have df' : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) f (e.symm (e p)) := (e.left_inv hpe).symm ▸ df
      exact dF (df'.comp (e p) hInv).differentiableAt
    change mfderiv I₀ 𝓘(ℝ,ℝ) f p (frameVector c v p) = fderiv ℝ F (e p) v
    rw [mfderiv_zero_of_not_mdifferentiableAt nd, fderiv_zero_of_not_differentiableAt dF]
    rfl

end TruthMines.Core.Geometry.Lorentzian.ChartFrame
