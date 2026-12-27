module

public import TruthMines.Results.VacuumOneSidedObstruction.Regularity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Expanding vacuum waves on the positive-radius chart -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

/-- Coordinates are (retarded time, affine radius, x, y). -/
def domain := {p : Vec | 0 < p 1}
def center : Vec := ![0,1,0,0]
theorem center_mem : center ∈ domain := by norm_num [domain,center]
theorem open_domain : IsOpen domain := isOpen_lt continuous_const (continuous_apply _)

structure Profile where
  f : Vec → ℝ
  smooth : ContDiff ℝ ∞ f
  independent : dx 1 f = 0
  harmonic : dx 3 (dx 3 f) = -(dx 2 (dx 2 f))

def r (p : Vec) := p 1
def scale (w : Profile) (p : Vec) := r p * Real.exp (-w.f p)
def size (w : Profile) (p : Vec) := scale w p ^ 2
def b (w : Profile) := dx 0 w.f
def x (w : Profile) := dx 2 w.f
def y (w : Profile) := dx 3 w.f
def c (w : Profile) := dx 0 (b w)
def u (w : Profile) := dx 2 (b w)
def v (w : Profile) := dx 3 (b w)

def form (z d : ℝ) : Mat :=
  !![z,-1,0,0; -1,0,0,0; 0,0,d,0; 0,0,0,d]
def metric (w : Profile) (p : Vec) : Mat :=
  form (2*r p*b w p) (size w p)

theorem r_pos {p : Vec} (hp : p ∈ domain) : 0 < r p := hp

theorem scale_pos (w : Profile) {p : Vec} (hp : p ∈ domain) : 0 < scale w p :=
  mul_pos (r_pos hp) (Real.exp_pos _)

theorem size_pos (w : Profile) {p : Vec} (hp : p ∈ domain) : 0 < size w p :=
  pow_pos (scale_pos w hp) _

theorem coord_smooth (i : I) : ContDiff ℝ ∞ (fun p : Vec => p i) := contDiff_apply ℝ _ i

theorem partial_smooth {f : Vec → ℝ} (h : ContDiff ℝ ∞ f) (a : I) :
    ContDiff ℝ ∞ (dx a f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem r_smooth : ContDiff ℝ ∞ r := coord_smooth _
theorem b_smooth (w : Profile) : ContDiff ℝ ∞ (b w) := partial_smooth w.smooth _
theorem scale_smooth (w : Profile) : ContDiff ℝ ∞ (scale w) :=
  r_smooth.mul w.smooth.neg.exp
theorem size_smooth (w : Profile) : ContDiff ℝ ∞ (size w) := (scale_smooth w).pow _
theorem metric_smooth (w : Profile) (i j : I) :
    ContDiff ℝ ∞ (fun p => metric w p i j) := by
  have hz := ((contDiff_const (c := (2:ℝ))).mul r_smooth).mul (b_smooth w)
  fin_cases i <;> fin_cases j <;> first
    | exact hz
    | exact size_smooth w
    | exact contDiff_const

theorem metric_symm (w : Profile) (p : Vec) : (metric w p).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end RT

end TruthMines.Results.VacuumOneSidedObstruction
