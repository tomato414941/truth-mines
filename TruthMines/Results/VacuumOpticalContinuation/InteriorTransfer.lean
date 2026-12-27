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
  {d C ε : ℝ} {ρ w : ℝ → ℝ}

include hc hr in
theorem eventual_bound {r : Past g D} {A : Clock g (form P Φ)}
    (hP : cauchy P S₀) (W : Window P S₀ R Λ Φ) (hR : 0 < R) (hΛ : 2 ≤ Λ)
    (hε : 0 < ε) (hw : Average w R (ε/64)) (h : Covered r A d C ρ w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      t*windowDeformationMax4 (asDevelopment P hP) Φ (-t) ≤ 16*w t + ε/4 := by
  obtain ⟨hd,_,hρ,hcvr⟩ := h
  have hh := hρ.eventually (uniform_probes hs ht hc hr r hd C)
  obtain ⟨O,ho,hsub,hg,hl,hv,hcont⟩ := W.adm hP
  filter_upwards [hh,hcvr,Ioo_mem_nhdsGT hR] with t h1 h2 h3
  refine le_trans (b := 4*(4*w t)) ?_ (by linarith only [hε])
  apply closed_bound hP h3.1 h3.2.le hsub hcont
  intro x hx
  obtain ⟨hx',E,hE,he,test⟩ := h2.2 x hx
  let p := A.e.symm (event (-t) x)
  have hp := A.e.map_target hx'
  have hq : A.e p ∈ cone R := by
    unfold p
    rw [A.e.right_inv hx']
    exact event_mem h3.1 h3.2.le hx.le
  have hu : 0 < Λ := by linarith only [hΛ]
  have hn := (inv_pos.mpr hu).trans_le (W.clock _ hq).2.1
  have hpos := hw.2.1 _ ⟨h3.1,h3.2.le⟩
  have hh' := h1 h2.1 A.N p t (w t) (A.diff_normal hp)
  have bound := A.point_bound ht hc hp ho hg hl hv (hsub hq) (W.positive _ hq) hn
    h3.1 (show 0 ≤ 4*w t by positivity) hE he (by
      intro i j hj
      obtain ⟨B₁,B₂,hb⟩ := test i j hj
      refine hh' _ _ ?_ B₁ B₂ hb
      rw [A.pair_entry hp,he, Matrix.diagonal_apply]
      split_ifs <;> norm_num)
  rwa [A.e.right_inv hx'] at bound

end TruthMines.Results.VacuumOpticalContinuation
