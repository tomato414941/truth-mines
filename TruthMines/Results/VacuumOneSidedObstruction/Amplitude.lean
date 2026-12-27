module

public import TruthMines.Results.VacuumOneSidedObstruction.Center
public import TruthMines.Results.VacuumOneSidedObstruction.Expansion
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Expansion of exact curvature in the two harmonic modes -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

def realAmp (w : Profile) (d : Mode) (p : Vec) :=
  realPart d p + x w p * gx d p - y w p * gy d p
def imagAmp (w : Profile) (d : Mode) (p : Vec) :=
  imagPart d p + x w p * gy d p + y w p * gx d p

def shape (w : Profile) (d : Mode) : TensorField 4 :=
  fun p => (-r p) • (realAmp w d p • P + imagAmp w d p • Q)

theorem reg_shape (w : Profile) (d : Mode) : Reg domain (shape w d) := by
  have hx : ContDiff ℝ ∞ (x w) := partial_smooth w.smooth _
  have hy : ContDiff ℝ ∞ (y w) := partial_smooth w.smooth _
  have hp := gx_smooth d
  have hq := gy_smooth d
  intro s
  apply ContDiff.contDiffOn
  simp only [shape,realAmp,imagAmp,realPart,imagPart,Pi.smul_apply,smul_eq_mul,
    Pi.add_apply,r]
  fun_prop

theorem real_sample (m : ℕ) (d e : Mode) (p : Vec) :
    let w := sample m d e
    plusCoef (jet w p) (extra w p) =
      mono m p * realAmp w d p + mono (m+1) p * realAmp w e p := by
  dsimp only [plusCoef,jet,extra,realAmp]
  rw [sample_u,sample_v,combine_xx]
  unfold combine
  ring

theorem imag_sample (m : ℕ) (d e : Mode) (p : Vec) :
    let w := sample m d e
    crossCoef (jet w p) (extra w p) =
      mono m p * imagAmp w d p + mono (m+1) p * imagAmp w e p := by
  dsimp only [crossCoef,jet,extra,imagAmp]
  rw [sample_u,sample_v,combine_xy]
  unfold combine
  ring

theorem expansion_sample (m : ℕ) (d e : Mode) :
    let w := sample m d e
    Expansion (metric w) 0 m (shape w d) (shape w e) := by
  apply expand_base (reg_shape _ _) (reg_shape _ _)
  intro p hp
  rw [lowered _ hp, real_sample m d e p, imag_sample m d e p]
  ext s
  simp only [shape,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem real_center {w : Profile} (h : Centered w) (d : Mode) :
    realAmp w d center = d.a := by
  rw [realAmp,h.gx,h.gy]
  simp [realPart,center]
theorem imag_center {w : Profile} (h : Centered w) (d : Mode) :
    imagAmp w d center = 0 := by
  rw [imagAmp,h.gx,h.gy]
  simp [imagPart,center]

theorem shape_center {w : Profile} (h : Centered w) (d : Mode) :
    shape w d center = (-d.a) • P := by
  rw [shape,real_center h,imag_center h]
  simp [r,center]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
