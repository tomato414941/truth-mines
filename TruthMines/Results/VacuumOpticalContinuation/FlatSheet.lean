module

public import TruthMines.Results.VacuumOpticalContinuation.PanelVolume
public import TruthMines.Results.VacuumOpticalContinuation.Stencil
public import TruthMines.Results.VacuumOpticalContinuation.Statement.Foliation
public import TruthMines.Results.VacuumOpticalContinuation.MovingPast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # A characteristic chart through every late mark -/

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
namespace Transit
open ConeExample AtlasConnection
open scoped RealInnerProductSpace
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0

structure Mark (q : V) (τ d : ℝ) : Prop where
  width_pos : 0 < d
  width_le : d ≤ 1
  pos : 0 < τ
  small : τ ≤ 1/8192
  clock : time q = -(τ*d)
  inner : ‖radial q‖ < τ*d

namespace Frame
variable (B : Frame) {q : V} {τ σ d : ℝ}

theorem phase_deriv (q x : V) :
    mvfderiv I₄ (fun y => η B.ray (y-q)) x = η B.ray := by
  have h : HasFDerivAt (fun y => η B.ray (y-q)) (η B.ray) x :=
    (η B.ray).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const q)
  rw [mvfderiv_eq_fderiv,h.fderiv]
  rfl

def phase (q : V) : CausalLevel Moving.past where
  a := fun y => η B.ray (y-q)
  smooth := by
    have h : ContDiff ℝ ∞ (fun y => η B.ray (y-q)) := by fun_prop
    exact h.contMDiff.contMDiffOn
  causal := by
    intro x hx
    refine ⟨B.ray,Moving.orientation hx ⟨B.null.le,show η T B.ray ≤ 0 by simp⟩,?_⟩
    rw [B.phase_deriv]
    exact fun _ => rfl

theorem coframe (q x : V) : mvfderiv I₄ (B.phase q).a x = η B.ray :=
  B.phase_deriv q x

theorem image (q : V) (hσ : 0 < σ) (z : Param) :
    (B.chartAt q hσ).symm (unpack.symm z) = B.point q σ z := by
  rw [B.unpack_at,B.linear_eval,point,back]
  change -(z.1) • T + (σ*(z.2.2-8*z.2.1.1-8*z.2.1.2)) • B.ray +
    ((σ*z.2.1.1) • B.v 2 + (σ*z.2.1.2) • B.v 3) + (q - σ • B.ray) = _
  module

variable (h : Mark q τ d) (hn : η (radial q) (B.v 1) = 0)

def panelSheet (h : Mark q τ d) (hn : η (radial q) (B.v 1) = 0) : Sheet Moving.past d where
  phase := B.phase q
  e := B.chartAt q (show 0 < τ/32 from div_pos h.pos (by norm_num))
  pack := unpack.symm
  width := τ
  pos := h.pos
  atlas := B.chart_smooth _ _
  mp := pack_volume
  covers z _ := mem_univ _
  domain := by
    intro z hz
    rw [B.image]
    exact (B.panel h.width_pos h.width_le h.pos h.small h.clock h.inner hn hz).1
  level := by
    intro z _
    rw [B.unpack_at]
    change η B.ray (B.linear (τ/32) (unpack.symm z) + (q - (τ/32) • B.ray) - q) = z.1
    rw [map_sub,map_add,map_sub,B.linear_phase,map_smul,B.null,smul_zero,
      sub_zero,add_sub_cancel_right]
    rfl
  late := by
    intro u hu
    rw [B.image]
    exact (B.panel h.width_pos h.width_le h.pos h.small h.clock h.inner hn
      (z := (0,u)) ⟨⟨le_rfl,h.pos.le⟩,hu⟩).2

theorem along (z : Param) : (B.panelSheet h hn).pt z = B.point q (τ/32) z :=
  B.image q _ z

theorem face_end : (B.panelSheet h hn).curve 0 1 = q := by
  rw [Sheet.curve,B.along]
  simp [point,back]

theorem travel (x : Angle) (t : ℝ) :
    TruthMines.Results.VacuumCharacteristicRigidity.Moves
      ((B.panelSheet h hn).curve x) t ((τ/32) • B.ray : V) := by
  have he : (B.panelSheet h hn).curve x =
      fun y => B.point q (τ/32) (0,x,0) + y • ((τ/32) • B.ray) := by
    ext1 y
    rw [Sheet.curve,B.along]
    simp only [point,back]
    module
  rw [he]
  have hd := ((hasDerivAt_id' t).smul_const ((τ/32) • B.ray)).const_add
    (B.point q (τ/32) (0,x,0))
  rw [one_smul] at hd
  exact hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_iff_hasFDerivAt.mp hd)

end Frame
end Transit

end TruthMines.Results.VacuumOpticalContinuation
