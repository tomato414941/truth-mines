module

public import TruthMines.Results.VacuumOneSidedObstruction.Amplitude
public import TruthMines.Results.VacuumOneSidedObstruction.Evaluation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The first variation of each angular coefficient at the center -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

variable {w : Profile}

theorem ex_rate (p : Vec) (i : I) : Rate p i (fun q : Vec => q 2) (ex i) := by
  refine (co_rate p i 2).eq ?_
  fin_cases i <;> norm_num [ex]

theorem ey_rate (p : Vec) (i : I) : Rate p i (fun q : Vec => q 3) (ey i) := by
  refine (co_rate p i 3).eq ?_
  fin_cases i <;> norm_num [ey]

theorem vanishing_product {f g : Vec → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f center = 0) (l : g center = 0) (i : I) :
    Rate center i (fun q => f q * g q) 0 := by
  refine ((rate_of_smooth hf center i).mul (rate_of_smooth hg center i)).eq ?_
  simp [h,l]

theorem real_rate (h : Centered w) (d : Mode) (i : I) :
    Rate center i (realAmp w d) (d.h*ex i + d.l*ey i) := by
  have a := vanishing_product (partial_smooth w.smooth _) (gx_smooth d) h.gx (gx_center d) i
  have b := vanishing_product (partial_smooth w.smooth _) (gy_smooth d) h.gy (gy_center d) i
  let k := const_rate center i
  have z := ((k d.a).add ((k d.h).mul (ex_rate center i))).add
    ((k d.l).mul (ey_rate center i))
  refine ((z.add a).sub b).eq ?_
  ring

theorem imag_rate (h : Centered w) (d : Mode) (i : I) :
    Rate center i (imagAmp w d) (-(d.h*ey i) + d.l*ex i) := by
  have a := vanishing_product (partial_smooth w.smooth _) (gy_smooth d) h.gx (gy_center d) i
  have b := vanishing_product (partial_smooth w.smooth _) (gx_smooth d) h.gy (gx_center d) i
  let k := const_rate center i
  have z := ((k d.h).mul (ey_rate center i)).neg.add ((k d.l).mul (ex_rate center i))
  refine ((z.add a).add b).eq ?_
  ring

theorem shape_diff (h : Centered w) (d : Mode) (i : I) (s : Slots 4) :
    dx i (fun q => shape w d q s) center =
      (-dr i*d.a-(d.h*ex i+d.l*ey i)) * P s + (d.h*ey i-d.l*ex i) * Q s := by
  have a := (real_rate h d i).mul (const_rate center i (P s))
  have b := (imag_rate h d i).mul (const_rate center i (Q s))
  have hd := (r_rate center i).neg.mul (a.add b)
  refine hd.value.trans ?_
  rw [real_center h,imag_center h, show r center = 1 from rfl]
  ring

end RT

end TruthMines.Results.VacuumOneSidedObstruction
