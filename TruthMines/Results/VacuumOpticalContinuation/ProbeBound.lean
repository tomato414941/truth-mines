module

public import TruthMines.Results.VacuumOpticalContinuation.Balance
public import TruthMines.Results.VacuumOpticalContinuation.TraceApplication
import Mathlib.Tactic.Linarith

/-! # Uniform control of the normal rate from paired optical measurements -/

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

open TruthMines.Results.VacuumCharacteristicRigidity (Moves Rate)
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {r : Past g D} {d C ρ τ w : ℝ} {p : M} {Y X : TangentSpace I₄ p}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]
local notation "μ" => chartMeasure g.toPseudoRiemannianMetric r.chart

include hc hr in
theorem Probe.rate_bound (A : Probe r d C ρ p Y X) {a m : ℝ}
    (hρ : 0 ≤ ρ) (ha : 0 < a) (hd : 3*a ≤ d) (hm : 0 ≤ m)
    (hc' : C*a^3 ≤ m) (hρ' : ρ*(∫ y, baseCost hs ht r y ∂μ) ≤ (a*m)^2)
    (hm' : 4156*m ≤ 1) (hp : |g.form p Y X| ≤ 1) :
    |A.ruling.vel 1 0| ≤ 4 := by
  have h := mark_estimate hs ht hc hr A.ruling hρ A.volume A.angular ha hd hm hc' hρ' finish
  rw [A.end_displacement] at h
  have hf := A.far
  rw [abs_le] at h hf hp ⊢
  constructor <;> linarith only [h.1,h.2,hf.1,hf.2,hp.1,hp.2,hm']

private theorem scale_choice {m : ℝ} (hd : 0 < d) (C : ℝ) (hm : 0 < m) :
    ∃ a : ℝ, 0 < a ∧ 3*a ≤ d ∧ C*a^3 ≤ m := by
  have lim : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun a : ℝ => 3*a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3:ℝ))).mul
      lim
  have hl' : Tendsto (fun a : ℝ => C*a^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (lim.pow 3)
  have hi : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,h,h',h''⟩ := (hi.and
    ((hl.eventually (gt_mem_nhds hd)).and (hl'.eventually (gt_mem_nhds hm)))).exists
  exact ⟨a,h,le_of_lt h',le_of_lt h''⟩

include hc hr in
/-- The threshold on the geometric ratio is uniform over all frames and
both timelike and spacelike inputs. -/
theorem uniform_probes (r : Past g D) (hd : 0 < d) (C : ℝ) :
    ∀ᶠ ρ : ℝ in 𝓝 0, 0 ≤ ρ → ∀ (N : Fld) (p : M) (τ w : ℝ),
      MDifferentiableAt I₄ (I₄).tangent (T% N) p →
      ∀ Y X : TangentSpace I₄ p, |g.form p Y X| ≤ 1 →
        ∀ A B : Probe r d C ρ p Y X, Paired N τ w A B →
          |τ*g.form p (D N p Y) X| ≤ 4*w := by
  let m : ℝ := 1/4156
  have hm : 0 < m := by norm_num [m]
  obtain ⟨a,ha,hd',ha'⟩ := scale_choice hd C hm
  let B := ∫ y, baseCost hs ht r y ∂(chartMeasure g.toPseudoRiemannianMetric r.chart)
  have h : Tendsto (fun z : ℝ => z*B) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const B
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < (a*m)^2 by positivity))] with ρ hρ'
  intro hρ N p τ w hn Y X hp A B' hz
  obtain ⟨u,v,hu,hv,hc',hb⟩ := paired_rate ht hc hn hd hz
  have h1 := A.rate_bound hs ht hc hr hρ ha hd' hm.le ha' (le_of_lt hρ') (by norm_num [m]) hp
  have h2 := B'.rate_bound hs ht hc hr hρ ha hd' hm.le ha' (le_of_lt hρ') (by norm_num [m]) hp
  rw [hb]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_pos hv]
  linarith only [hc',mul_le_mul_of_nonneg_left h1 hu.le,mul_le_mul_of_nonneg_left h2 hv.le]

end TruthMines.Results.VacuumOpticalContinuation
