module

public import TruthMines.Results.VacuumOpticalContinuation.AxisCosts
public import TruthMines.Results.VacuumOpticalContinuation.Statement.OpticalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Long affine probes for spacetime displacements -/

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

def ratio (t : ℝ) := 128 * t

def fixed (v : V) : PseudoRiemannianMetric.TangentField I₄ V := fun _ => v

theorem field_constant (v : V) :
    ContMDiffOn I₄ (I₄).tangent ∞ (T% (fixed v)) univ := by
  intro x _
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_section]
  simp only [trivializationAt_model_space_apply,fixed]
  exact contMDiffAt_const

namespace Frame
variable (B : Frame) {q : V} {τ d : ℝ}

variable (h : Mark q τ d) (hn : η (radial q) (B.v 1) = 0)
  {X : V} (ho : η B.ray X = 0) (hu : η X X ≤ 1)

def family (h : Mark q τ d) (hn : η (radial q) (B.v 1) = 0)
    (ho : η B.ray X = 0) (hu : η X X ≤ 1) (i : Fin 4) :
    Ruling (B.panelSheet h hn) (τ/8) where
  O := univ
  U := fixed ((τ/32) • B.ray)
  Y := fixed (axes i)
  Z := fixed X
  op := isOpen_univ
  cover _ _ := mem_univ _
  smoothU := field_constant _
  smoothY := field_constant _
  smoothZ := field_constant _
  light := by
    intro x _
    change η ((τ/32) • B.ray) ((τ/32) • B.ray) = 0
    simp
  geodesic := by
    intro x _
    change ∂₀ (fun _ => ((τ/32) • B.ray : V)) x _ = 0
    rw [chosenFlat_model_eq_fderiv]
    simp
  commute := fun x _ => congrFun (ChartFrame.constVector_bracket ((τ/32) • B.ray) (axes i)) x
  parallel := by
    intro x _
    change ∂₀ (fun _ => (X : V)) x _ = 0
    rw [chosenFlat_model_eq_fderiv]
    simp
  normal := by
    intro u _
    change η ((τ/32) • B.ray) X = 0
    simp [ho]
  motion := fun x _ t _ => B.travel h hn x t
  size := fun _ _ => hu
  null := by
    intro u hu' p
    have hp : p ∈ U := (B.panelSheet h hn).domain (0,u) ⟨⟨le_rfl,h.pos.le⟩,hu'⟩
    let a := -η (Moving.O p) B.ray
    have ha := Moving.frequency hp B.null.le (show 0 ≤ time B.ray by simp)
    rw [B.ray_time] at ha
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
    have h2 : a ≤ 2 := ha.2.trans_eq (mul_one _)
    refine ⟨a⁻¹ • B.ray,(τ/32)*a,a,?_,?_,?_,ha0,mul_pos (div_pos h.pos (by norm_num)) ha0,?_,?_⟩
    · change η (a⁻¹ • B.ray) (a⁻¹ • B.ray) = _
      simp
    · change η (Moving.O p) (a⁻¹ • B.ray) = -1
      rw [map_smul,smul_eq_mul,← show -a = η (Moving.O p) B.ray from neg_neg _,
        mul_neg,inv_mul_cancel₀ ha0.ne']
    · intro Z
      change mvfderiv I₄ (B.phase q).a p Z = a * η (a⁻¹ • B.ray) Z
      rw [B.coframe,map_smul,smul_apply,smul_eq_mul,mul_inv_cancel_left₀ ha0.ne']
      rfl
    · exact scale_bound ha0 h2 (B.input_size hp i ha.1)
    · change (τ/32) • B.ray = ((τ/32)*a) • (a⁻¹ • B.ray)
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ ha0.ne',mul_one]

theorem cap (u : Label) (hu' : u ∈ face d) :
    8*(τ/8)^4 ≤ ratio τ * ((B.panelSheet h hn).vol (0,u) *
      Moving.past.h ((B.panelSheet h hn).pt (0,u))) := by
  have ht := h.pos
  have hp : (B.panelSheet h hn).pt (0,u) ∈ U :=
    (B.panelSheet h hn).domain (0,u) ⟨⟨le_rfl,ht.le⟩,hu'⟩
  have hd : (B.panelSheet h hn).vol (0,u) = (τ/32)^3 := B.density q _ _
  rw [hd]
  unfold ratio
  refine le_trans (b := 128*τ*((τ/32)^3*(1/2))) (by apply le_of_eq;ring)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Moving.bounds hp).2.2.2.1
      (by positivity)) (by positivity))

def probe (h : Mark q τ d) (hn : η (radial q) (B.v 1) = 0)
    (ho : η B.ray X = 0) (hu : η X X ≤ 1) (i : Fin 4) (hX : |η (axes i) X| ≤ 2) :
    Probe Moving.past d 0 (ratio τ) q (axes i) X where
  ℓ := τ/8
  sheet := B.panelSheet h hn
  ruling := B.family h hn ho hu i
  endpoint := B.face_end h hn
  input := rfl
  output := rfl
  far := hX
  volume := B.cap h hn
  angular := by
    intro _ _ a _ _ _ _
    change |η (axes i) X-3*η (axes i) X+3*η (axes i) X-η (axes i) X| ≤ 0*a^3
    rw [show η (axes i) X-3*η (axes i) X+3*η (axes i) X-η (axes i) X = 0 by ring,abs_zero,zero_mul]

end Frame
end Transit

end TruthMines.Results.VacuumOpticalContinuation
