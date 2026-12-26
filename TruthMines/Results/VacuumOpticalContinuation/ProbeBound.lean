module

public import TruthMines.Results.VacuumOpticalContinuation.Interior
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
  {r : Past g D} {d C ρ τ L w : ℝ} {p : M} {X : TangentSpace I₄ p}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]
local notation "μ" => chartMeasure g.toPseudoRiemannianMetric r.chart

include hc hr in
theorem Probe.reading_error (A : Probe r d C ρ p X) {a m : ℝ}
    (hρ : 0 ≤ ρ) (ha : 0 < a) (hd : 3*a ≤ d) (hm : 0 ≤ m)
    (ha' : 9*C*a^3 ≤ m)
    (hρ' : 90000000*(ρ*(∫ y, baseCost hs ht r y ∂μ)) ≤ (a*m)^2) :
    |A.ruling.vel 1 0 - A.reading| ≤ 37404*m := by
  have hd' : 0 ≤ d := by linarith
  have h := interior_fit (f := fun t => A.ruling.lengthSq t 0)
    (F := fun t => A.ruling.vel t 0)
    (fun _ hh => A.ruling.length_deriv hc (tile_zero hd') hh)
    (fun _ hh => mark_estimate hs ht hc hr A.ruling hρ A.volume A.angular ha hd hm ha' hρ' hh)
    finish
  unfold reading
  linarith only [h]

private theorem scale_choice {m : ℝ} (hd : 0 < d) (C : ℝ) (hm : 0 < m) :
    ∃ a : ℝ, 0 < a ∧ 3*a ≤ d ∧ 9*C*a^3 ≤ m := by
  have lim : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun a : ℝ => 3*a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3:ℝ))).mul
      lim
  have hl' : Tendsto (fun a : ℝ => 9*C*a^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 9*C)).mul
      (lim.pow 3)
  have hi : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,h,h',h''⟩ := (hi.and
    ((hl.eventually (gt_mem_nhds hd)).and (hl'.eventually (gt_mem_nhds hm)))).exists
  exact ⟨a,h,le_of_lt h',le_of_lt h''⟩

include hc hr in
/-- For a given allowance, the threshold on the volume ratio is uniform over
all marks, both probes, all null directions and every spatial test vector. -/
theorem uniform_probes (r : Past g D) (hd : 0 < d) (C : ℝ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ ρ : ℝ in 𝓝 0, 0 ≤ ρ → ∀ (N : Fld) (p : M) (τ L w : ℝ),
      MDifferentiableAt I₄ (I₄).tangent (T% N) p → Tests r N d C ρ τ L w p →
      ∀ X : TangentSpace I₄ p, g.form p (N p) X = 0 → g.form p X X ≤ 1 →
        |τ*g.form p (D N p X) X| ≤ w + 37404*L*m := by
  obtain ⟨a,ha,hd',ha'⟩ := scale_choice hd C hm
  let B := ∫ y, baseCost hs ht r y ∂(chartMeasure g.toPseudoRiemannianMetric r.chart)
  have h : Tendsto (fun z : ℝ => 90000000*(z*B)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (90000000:ℝ))).mul
      ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const B)
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < (a*m)^2 by positivity))] with ρ hρ'
  intro hρ N p τ L w hn htst X hx hx'
  obtain ⟨_,A,B',hp⟩ := htst X hx hx'
  obtain ⟨u,v,hu,hul,hv,hvl,hread,hbalance⟩ := paired_rate ht hc hn hd hp
  have h1 := mul_le_mul_of_nonneg_left
    (A.reading_error hs ht hc hr hρ ha hd' hm.le ha' (le_of_lt hρ')) hu.le
  have h2 := mul_le_mul_of_nonneg_left
    (B'.reading_error hs ht hc hr hρ ha hd' hm.le ha' (le_of_lt hρ')) hv.le
  nth_rw 1 [← abs_of_pos hu] at h1
  rw [← abs_mul,abs_le] at h1
  nth_rw 1 [← abs_of_pos hv] at h2
  rw [← abs_mul,abs_le] at h2
  have hw := (abs_nonneg _).trans hread
  rw [abs_le] at hread ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,hread.1,hread.2,hbalance,
    hw,mul_le_mul_of_nonneg_right hul hm.le,mul_le_mul_of_nonneg_right hvl hm.le]

end TruthMines.Results.VacuumOpticalContinuation
