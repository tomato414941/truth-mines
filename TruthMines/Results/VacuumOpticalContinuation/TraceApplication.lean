module

public import TruthMines.Results.VacuumOpticalContinuation.Equations
public import TruthMines.Results.VacuumOpticalContinuation.GeometricCost
public import TruthMines.Results.VacuumOpticalContinuation.Trace

/-! # From the spacetime current to a pointwise optical estimate -/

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

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]
variable {r} {d ℓ : ℝ} {s : Sheet r d} (a : Ruling s ℓ)

include hc hr in
theorem mark_estimate {ρ C p m : ℝ} (hρ : 0 ≤ ρ)
    (cap : ∀ u ∈ face d, 8*ℓ^4 ≤ ρ*(s.vol (0,u)*r.h (s.pt (0,u))))
    (ang : ∀ t ∈ seg, ∀ b : ℝ, 0 < b → 3*b ≤ d →
      ∀ x ∈ tile b, |third a.displacement t x| ≤ C*b^3)
    (hp : 0 < p) (hd : 3*p ≤ d) (hm : 0 ≤ m) (hc' : C*p^3 ≤ m)
    (hg : ρ*(∫ y, baseCost hs ht r y ∂μ) ≤ (p*m)^2)
    {t : ℝ} (ht' : t ∈ seg) :
    |a.vel t 0 - (a.displacement 1 0 - a.displacement 0 0)| ≤ 4156*m := by
  let K (t : ℝ) (x : Angle) := ρ*s.flux hs ht x t
  let G (x : Angle) := total (fun t => K t x)
  obtain ⟨ca,hb⟩ := s.flux_average hs ht hc hr ρ hρ
  have pos (x : Angle) (hx : x ∈ tile d) : 0 ≤ G x :=
    cum_nonneg fun _ th => mul_nonneg hρ (s.flux_pos hs ht hx th hc hr)
  have B : Beam a.displacement a.vel G d C := by
    refine ⟨ca,pos,fun _ hx _ h => a.value_deriv hc hx h,?_,ang⟩
    intro x hx v hv w hw
    have ck : ContinuousOn (fun t => K t x) seg :=
      continuousOn_const.mul ((s.flux_integral hs ht hc hr).1.comp
        (f := fun t => (x,t)) (continuous_const.prodMk continuous_id).continuousOn
        fun _ h => ⟨hx,h⟩)
    have cf := a.continuous_force hs hx
    have h1 : total (fun t => (a.force t x)^2) ≤ G x := by
      apply cum_mono (cf.pow 2) ck
      intro z hz
      have hu : (x,z) ∈ face d := ⟨hx,hz⟩
      exact ray_algebra hs ht hc hr a hu (cap _ hu) (a.jacobi hs ht (a.cover _ hu))
    have h2 := diff_power (fun _ h => a.vel_deriv hs hc hx h) cf hv hw
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (pos x hx), Real.sq_sqrt (abs_nonneg _), mul_comm]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  exact B.velocity ht' hp hd hm hc' (hb.trans hg)

end TruthMines.Results.VacuumOpticalContinuation
