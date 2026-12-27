module

public import TruthMines.Results.VacuumOneSidedObstruction.Mix
public import TruthMines.Results.VacuumOneSidedObstruction.Generators
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Three spatial turns in the normal frame -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

def turn (D K : Frame) (t : ℝ) : Frame :=
  fun a i => ident a i + Real.sin t * D a i + (Real.cos t - 1)*K a i

structure Plane (D K : Frame) : Prop where
  space : ∀ i, D 0 i = 0
  axis : ∀ a, D a 0 = 0 ∧ K a 0 = 0
  ortho : ∀ t, preserves (turn D K t)

def projX : Frame := ![0,X,0,![0,0,0,1]]
def projY : Frame := ![0,0,Y,![0,0,0,1]]
def projZ : Frame := ![0,X,Y,0]

local macro "checkRotation" : tactic => `(tactic| (
  constructor
  · intro i; rfl
  · intro a; fin_cases a <;> norm_num [Dx,Dy,Rz,projX,projY,projZ,X,Y]
  · intro t a b
    fin_cases a <;> fin_cases b <;>
      norm_num [turn,ident,Fin.sum_univ_four,eta,Dx,Dy,Rz,projX,projY,projZ,X,Y] <;>
      nlinarith only [Real.sin_sq_add_cos_sq t]))

theorem planeX : Plane Dx projX := by checkRotation
theorem planeY : Plane Dy projY := by checkRotation
theorem planeZ : Plane Rz projZ := by checkRotation

theorem turn_zero (D K : Frame) : turn D K 0 = ident := by ext; simp [turn]

theorem turn_axis {D K : Frame} (h : Plane D K) (a : I) (t : ℝ) :
    turn D K t a 0 = ident a 0 := by simp [turn,(h.axis a).1,(h.axis a).2]

theorem turn_rate (D K : Frame) {f : Vec → ℝ} {p : Vec} (hf : ContDiff ℝ ∞ f) (hz : f p = 0)
    (v : Vec) (a i : I) :
    fderiv ℝ (fun q => turn D K (f q) a i) p v = fderiv ℝ f p v * D a i := by
  have h := (hf.differentiable (by simp) p).hasFDerivAt
  have hh := ((hasFDerivAt_const (𝕜 := ℝ) (ident a i) p).fun_add (h.sin.mul_const (D a i))).fun_add
    ((h.cos.sub_const 1).mul_const (K a i))
  unfold turn
  rw [hh.fderiv]
  simp [hz,mul_comm]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
