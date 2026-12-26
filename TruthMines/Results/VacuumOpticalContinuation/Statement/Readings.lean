module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Three angular steps and three affine sections -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation
abbrev Angle := ℝ × ℝ

def tile (p : ℝ) : Set Angle := Icc 0 p ×ˢ Icc 0 p

abbrev seg : Set ℝ := Icc (0:ℝ) 1

def third (f : ℝ → Angle → ℝ) (t : ℝ) (x : Angle) : ℝ :=
  f t 0 - 3*f t x + 3*f t ((2:ℝ) • x) - f t ((3:ℝ) • x)

/-- Derivative of the quadratic interpolant from times 0, 1/4, 1/2. -/
def predict (f : ℝ → ℝ) (t : ℝ) :=
  4*(f (1/4)-f 0) + (4*t-1/2) * (4*(f (1/2)-f (1/4))-4*(f (1/4)-f 0))

end TruthMines.Results.VacuumOpticalContinuation
