module

public import TruthMines.Results.VacuumOpticalContinuation.ClosedSlice
public import TruthMines.Results.VacuumOpticalContinuation.ProbeBound
public import TruthMines.Results.VacuumOpticalContinuation.Statement.OpticalTest
public import TruthMines.Results.VacuumOpticalContinuation.Deformation
import Mathlib.Tactic.Linarith

/-! # The late slice bound from the two probes -/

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
open TruthMines.VacuumShrinkingEndContinuation

variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0) [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {X : Type*} [TopologicalSpace X]
  {P : Presentation X} {S₀ : Set X} {R Λ : ℝ} {Φ : V → X}
  {d C L ε : ℝ} {ρ w : ℝ → ℝ}

include hc hr in
theorem eventual_bound {r : Past g D} {A : Clock g (form P Φ)}
    (hP : cauchy P S₀) (W : Window P S₀ R Λ Φ) (hR : 0 < R) (hΛ : 2 ≤ Λ)
    (hε : 0 < ε) (hw : Average w R (ε/48)) (h : Covered r A d C L ρ w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      t*windowDeformationMax4 (asDevelopment P hP) Φ (-t) ≤ 12*w t + ε/4 := by
  obtain ⟨hd,_,hL,hρ,hcvr⟩ := h
  let m := ε/(4*12*37404*(L+1))
  have hm : 0 < m := by unfold m; positivity
  have he : 12*(37404*L*m) ≤ ε/4 := by
    have h : m*(4*12*37404*(L+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [h,hm]
  have hh := hρ.eventually (uniform_probes hs ht hc hr r hd C hm)
  obtain ⟨O,ho,hsub,hg,hl,hv,hcont⟩ := W.adm hP
  filter_upwards [hh,hcvr,Ioo_mem_nhdsGT hR] with t h1 h2 h3
  refine le_trans (b := 12*(w t+37404*L*m)) ?_ (by linarith only [he])
  apply closed_bound hP h3.1 h3.2.le hsub hcont
  intro x hx
  obtain ⟨hx',test⟩ := h2.2 x hx
  have hp := A.e.map_target hx'
  have hq : A.e (A.e.symm (event (-t) x)) ∈ cone R := by
    rw [A.e.right_inv hx']
    exact event_mem h3.1 h3.2.le hx.le
  have hu : 0 < Λ := by linarith only [hΛ]
  have hn := (inv_pos.mpr hu).trans_le (W.clock _ hq).2.1
  have hpos := hw.2.1 _ ⟨h3.1,h3.2.le⟩
  have hd' := h1 h2.1 _ _ _ _ _ (A.diff_normal hp) test
  have h4 : 0 ≤ 37404*L*m := by positivity
  have bound := A.point_bound ht hc hp ho hg hl hv (hsub hq) (W.positive _ hq) hn
    h3.1 (add_nonneg hpos h4)
    (fun X hX hXX => (test X hX hXX).1.trans (le_add_of_nonneg_right h4)) hd'
  rwa [A.e.right_inv hx'] at bound

end TruthMines.Results.VacuumOpticalContinuation
