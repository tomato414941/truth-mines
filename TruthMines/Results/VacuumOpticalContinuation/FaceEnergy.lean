module

public import TruthMines.Results.VacuumOpticalContinuation.SheetCost
public import TruthMines.Results.VacuumOpticalContinuation.Statement.Foliation
import Mathlib.Tactic.Linarith

/-! # An integrable energy density on a closed angular tile -/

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

open NullOptics
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)
  (r : Past g D)
local notation "J" => current g D hs ht r.observer
local notation "μ" => chartMeasure g.toPseudoRiemannianMetric r.chart

variable {r} {d : ℝ} (s : Sheet r d)

/-- Density with respect to angular Lebesgue measure and affine parameter. -/
def Sheet.flux (x : Angle) (t : ℝ) :=
  s.vol (0,x,t) * (r.h (s.pt (0,x,t)) * mvfderiv I₄ s.phase.a (s.pt (0,x,t)) (J (s.pt (0,x,t))))

theorem Sheet.flux_pos {x : Angle} (hx : x ∈ tile d) {t : ℝ} (ht' : t ∈ seg)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (hr : ∀ p, ricciTensor D hs ht p = 0) :
    0 ≤ s.flux hs ht x t := by
  have h := s.domain _ (s.inside (u := (x,t)) ⟨hx,ht'⟩)
  obtain ⟨w,hw,eq⟩ := s.phase.causal _ h
  unfold Sheet.flux
  exact mul_nonneg (s.vol_nonneg _) (mul_nonneg (r.h_range _ h).1.le
    ((eq _).symm ▸ outgoing hs ht hc hr r h w hw))

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

include hc hr in
theorem Sheet.flux_integral :
    ContinuousOn (fun u : Label => s.flux hs ht u.1 u.2) (face d) ∧
    (∫ u : Label in face d, s.flux hs ht u.1 u.2) ≤ ∫ p, baseCost hs ht r p ∂μ := by
  have hsub : MapsTo (fun u => s.pt (0,u)) (face d) r.domain :=
    fun _ hu => s.domain _ (s.inside hu)
  have hi := (compact_face d).image_of_continuousOn s.cont_center
  obtain ⟨a,ha,hb⟩ := positive_floor r hi (mapsTo_iff_image_subset.mp hsub)
  have h (u : Label) (hu : u ∈ face d) :
      s.flux hs ht u.1 u.2 = s.vol (0,u)*surfaceCost hs ht r s.phase a (s.pt (0,u)) := by
    have hp := hsub hu
    have hφ : r.φ (s.pt (0,u)) = 1 := s.late _ hu
    have h1 : sealedWeight r a (s.pt (0,u)) = r.h (s.pt (0,u)) := by
      rw [(sealedWeight_local r a hp).eq_of_nhds,Pi.mul_apply,Pi.mul_apply,
        Function.comp_apply,hφ,ramp_one ha (hb _ ⟨u,hu,rfl⟩),one_mul,one_mul]
    unfold surfaceCost
    rw [h1]
    rfl
  have cv : ContinuousOn (fun u => s.vol (0,u)) (face d) :=
    s.vol_cont.comp (f := fun u => (0,u)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hu => s.inside hu)
  have cs := (surfaceCost_cont hs ht hc r s.phase ha).comp s.cont_center hsub
  refine ⟨(cv.mul cs).congr h, ?_⟩
  rw [setIntegral_congr_fun (compact_face d).measurableSet h]
  exact s.cost_le hs ht hc hr ha

include hc hr in
theorem Sheet.flux_average (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ContinuousOn (fun x => total (fun t => ρ * s.flux hs ht x t)) (tile d) ∧
    (∫ x in tile d, total (fun t => ρ * s.flux hs ht x t)) ≤
      ρ*(∫ p, baseCost hs ht r p ∂μ) := by
  obtain ⟨c,b⟩ := s.flux_integral hs ht hc hr
  let F (u : Label) := ρ*s.flux hs ht u.1 u.2
  have cf : ContinuousOn F (face d) := continuousOn_const.mul c
  refine ⟨compact_average (tile_compact d) (isCompact_Icc : IsCompact seg) cf,?_⟩
  have i : IntegrableOn F (tile d ×ˢ seg) ((volume : Measure Angle).prod volume) :=
    cf.integrableOn_compact (compact_face d)
  refine le_trans (b := ∫ u in face d, F u) (le_of_eq (setIntegral_prod F i).symm) ?_
  unfold F
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left b hρ

end TruthMines.Results.VacuumOpticalContinuation
