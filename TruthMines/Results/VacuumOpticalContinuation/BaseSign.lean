module

public import TruthMines.Results.VacuumOpticalContinuation.SignedWork
public import TruthMines.Results.VacuumOpticalContinuation.CompactBase
import Mathlib.Tactic.Linarith

/-! # Nonnegative supply at and below the critical power -/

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
  (r : Past g D) {p : M}
local notation "J" => current g D hs ht r.observer
local notation "T" => r.observer
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht

include hc hr in
theorem outgoing (hp : p ∈ r.domain) (x : TangentSpace I₄ p)
    (hx : g.FutureCausalAt (T p) x) : 0 ≤ g.form p x (J p) := by
  rw [g.symmetric,current_pair]
  have u := r.unit _ hp
  have f := observer_future u
  exact BelRobinson.dominant_property g dimension_four (W p) (T p) x _ _ _
    (loweredRiemann_isWeylAt g D hs ht hc p (hr p)) u hx f f f

private theorem fees {k u h t d f b : ℝ}
    (k0 : 0 ≤ k) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (t0 : 0 ≤ t) (price : 0 ≤ h*d + f) :
    0 ≤ k*u*h*d + (k*u*f + h*(k*t + u*b)) + |b| := by
  have h' := mul_nonneg (mul_nonneg k0 u0) price
  have h'' := mul_nonneg h0 (mul_nonneg k0 t0)
  have hb : h*u*(-b) ≤ |b| :=
    (mul_le_mul_of_nonneg_left (neg_le_abs b) (mul_nonneg h0 u0)).trans
      (mul_le_of_le_one_left (abs_nonneg b) ((mul_le_of_le_one_left u0 h1).trans u1))
  linarith only [h',h'',hb]

include hc hr in
theorem base_sign [T2Space M] {a : ℝ} (ha : 0 < a) (p : M) :
    0 ≤ expansion D (sealedWeight r a • J) p + baseCost hs ht r p := by
  have dj := current_smooth g D hs ht T r.smooth_T
  by_cases hp : p ∈ r.domain
  · have nh := r.domain_open.mem_nhds hp
    have ds := ((r.smooth_s p hp).contMDiffAt nh).mdifferentiableAt (by simp)
    have dh := ((r.smooth_h p hp).contMDiffAt nh).mdifferentiableAt (by simp)
    have dk := (r.smooth_φ p).mdifferentiableAt (by simp)
    have du := (((ramp_smooth a).contMDiff (r.s p)).mdifferentiableAt (by simp)).comp p ds
    have he := sealedWeight_local r a hp
    have dc := ((dk.mul du).mul dh).congr_of_eventuallyEq he
    rw [expansion_smul D dc ((dj p).mdifferentiableAt (by simp)),same_deriv he,he.eq_of_nhds,
      mvfderiv_mul (dk.mul du) dh,mvfderiv_mul dk du]
    simp only [Pi.mul_apply,Function.comp_apply,add_apply,smul_apply,smul_eq_mul,baseCost]
    obtain ⟨v,hv,hv'⟩ := r.outflow _ hp
    have ho : 0 ≤ mvfderiv I₄ r.s p (J p) := by
      rw [hv']
      exact outgoing hs ht hc hr r hp v hv
    obtain ⟨h0,h1⟩ := r.h_range _ hp
    obtain ⟨u0,u1⟩ := ramp_range a (r.s p)
    exact fees (r.φ_range _).1 u0 u1 h0.le h1 (ramp_deriv ds ha _ ho) (r.signed hs ht hc hr hp)
  · rw [expansion_vanishes D (sealedWeight_smooth r ha) dj
      (mt (@(sealedWeight_compact r ha).2 p) hp),zero_add]
    exact abs_nonneg _

end TruthMines.Results.VacuumOpticalContinuation
