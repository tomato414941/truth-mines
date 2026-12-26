module

public import TruthMines.Results.VacuumOpticalContinuation.Equations
public import TruthMines.Results.VacuumOpticalContinuation.GeometricCost
public import TruthMines.Results.VacuumOpticalContinuation.AngularTrace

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
    (cap : ∀ u ∈ face d, 64*ℓ^4 ≤ ρ*(s.vol (0,u)*r.h (s.pt (0,u))))
    (ang : ∀ t ∈ seg, ∀ b : ℝ, 0 < b → 3*b ≤ d →
      ∀ x ∈ tile b, |third a.lengthSq t x| ≤ C*b^3)
    (hp : 0 < p) (hd : 3*p ≤ d) (hm : 0 ≤ m) (hc' : 9*C*p^3 ≤ m)
    (hg : 90000000*(ρ*(∫ y, baseCost hs ht r y ∂μ)) ≤ (p*m)^2)
    {t : ℝ} (ht' : t ∈ seg) :
    |a.vel t 0 - affine (fun z => a.lengthSq z 0) t| ≤ 4156*m := by
  let K (t : ℝ) (x : Angle) := ρ*s.flux hs ht x t
  obtain ⟨ca,hb⟩ := s.flux_average hs ht hc hr ρ hρ
  refine transverse_trace (K := K) ?_ (fun _ hx _ h => a.length_deriv hc hx h)
    ca ang hp hd hm hc' ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans hg) ht'
  intro x hx
  have ck : ContinuousOn (fun t => K t x) seg :=
    continuousOn_const.mul ((s.flux_integral hs ht hc hr).1.comp
      (f := fun t => (x,t)) (continuous_const.prodMk continuous_id).continuousOn
      fun _ h => ⟨hx,h⟩)
  refine ⟨_,_,_,a.make_ray hs hc hx ck ?_⟩
  intro u hu
  have h : (x,u) ∈ face d := ⟨hx,hu⟩
  have hq := a.cover _ h
  exact ray_algebra hs ht hc hr a h (cap _ h) (a.jacobi hs ht hq) (a.perp_speed hc hq)

end TruthMines.Results.VacuumOpticalContinuation
