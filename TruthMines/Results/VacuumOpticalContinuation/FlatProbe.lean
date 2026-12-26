module

public import TruthMines.Results.VacuumOpticalContinuation.FlatSheet
public import TruthMines.Results.VacuumOpticalContinuation.Statement.OpticalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Paired probes with zero three-section reading -/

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

def ratio (t : ℝ) := 64 * t

def fixed (v : V) : PseudoRiemannianMetric.TangentField I₄ V := fun _ => v

theorem field_constant (v : V) :
    ContMDiffOn I₄ (I₄).tangent ∞ (T% (fixed v)) univ := by
  intro x _
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_section]
  simp only [trivializationAt_model_space_apply,fixed]
  exact contMDiffAt_const

namespace Frame
variable (B : Frame) {q : V} {τ σ : ℝ}

variable (h : Mark q τ) (hn : η (radial q) (B.v 1) = 0)
  {X : V} (ho : η B.ray X = 0) (hu : η X X ≤ 1)

def family (h : Mark q τ) (hn : η (radial q) (B.v 1) = 0)
    (ho : η B.ray X = 0) (hu : η X X ≤ 1) :
    Ruling (B.panelSheet h hn) (τ/16) where
  O := univ
  U := fixed ((τ/32) • B.ray)
  Y := fixed X
  op := isOpen_univ
  cover _ _ := mem_univ _
  smoothU := field_constant _
  smoothY := field_constant _
  geodesic := by
    intro x _
    change ∂₀ (fun _ => ((τ/32) • B.ray : V)) x _ = 0
    rw [chosenFlat_model_eq_fderiv]
    simp
  commute := fun x _ => congrFun (ChartFrame.constVector_bracket ((τ/32) • B.ray) X) x
  normal := by
    intro x _
    change η ((τ/32) • B.ray) X = 0
    simp [ho]
  motion := fun x _ t _ => B.travel h hn x t
  size := fun _ _ => hu.trans (by norm_num)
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
    · rw [mul_pow]
      have hle : a^4 ≤ 16*a := by
        have h3 := pow_le_pow_left₀ ha0.le h2 3
        linarith only [mul_le_mul_of_nonneg_right h3 ha0.le,ha0]
      refine le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) (le_of_eq ?_)
      ring
    · change (τ/32) • B.ray = ((τ/32)*a) • (a⁻¹ • B.ray)
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ ha0.ne',mul_one]

theorem cap (u : Label) (hu' : u ∈ face 1) :
    64*(τ/16)^4 ≤ ratio τ * ((B.panelSheet h hn).vol (0,u) *
      Moving.past.h ((B.panelSheet h hn).pt (0,u))) := by
  have ht := h.pos
  have hp : (B.panelSheet h hn).pt (0,u) ∈ U :=
    (B.panelSheet h hn).domain (0,u) ⟨⟨le_rfl,ht.le⟩,hu'⟩
  have hd : (B.panelSheet h hn).vol (0,u) = (τ/32)^3 := B.density q _ _
  rw [hd]
  unfold ratio
  refine le_trans (b := 64*τ*((τ/32)^3*(1/2))) (by apply le_of_eq;ring)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Moving.bounds hp).2.2.2.1
      (by positivity)) (by positivity))

def probe (h : Mark q τ) (hn : η (radial q) (B.v 1) = 0)
    (ho : η B.ray X = 0) (hu : η X X ≤ 1) : Probe Moving.past 1 0 (ratio τ) q X where
  ℓ := τ/16
  sheet := B.panelSheet h hn
  ruling := B.family h hn ho hu
  endpoint := B.face_end h hn
  tangent := rfl
  volume := B.cap h hn
  angular := by
    intro _ _ a _ _ _ _
    change |η X X-3*η X X+3*η X X-η X X| ≤ 0*a^3
    rw [show η X X-3*η X X+3*η X X-η X X = 0 by ring,abs_zero,zero_mul]

theorem empty_reading : (B.probe h hn ho hu).reading = 0 := by
  change predict (fun _ => η X X) 1 = 0
  simp [predict]

end Frame
end Transit

end TruthMines.Results.VacuumOpticalContinuation
