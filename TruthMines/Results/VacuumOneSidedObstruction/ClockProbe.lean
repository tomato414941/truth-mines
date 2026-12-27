module

public import TruthMines.Results.VacuumOneSidedObstruction.ClockChange
public import TruthMines.Results.VacuumOneSidedObstruction.Spin
public import TruthMines.Results.VacuumOneSidedObstruction.Stationary
public import TruthMines.Results.VacuumOneSidedObstruction.ShapeRates
public import TruthMines.Results.VacuumOneSidedObstruction.Bending
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Expansion probes from genuine time functions -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

def pulse (a : ℝ) (p : Vec) := (-a/2)*(p 2 ^ 2+p 3 ^ 2)

theorem pulse_smooth (a : ℝ) : ContDiff ℝ ∞ (pulse a) :=
  contDiff_const.mul (((coord_smooth 2).pow 2).add ((coord_smooth 3).pow 2))

theorem pulse_dx (a : ℝ) (j : I) :
    dx j (pulse a) = fun q => -a * (q 2 * ex j + q 3 * ey j) := by
  ext p
  have h := (const_rate p j (-a/2)).mul
    (((ex_rate p j).pow 2).add ((ey_rate p j).pow 2))
  refine h.value.trans ?_
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem pulse_hessian (a : ℝ) (i j : I) (p : Vec) :
    dx i (dx j (pulse a)) p = -a * (ex i * ex j + ey i * ey j) := by
  rw [pulse_dx]
  have h := (const_rate p i (-a)).mul (((ex_rate p i).mul (const_rate p i (ex j))).add
    ((ey_rate p i).mul (const_rate p i (ey j))))
  refine h.value.trans ?_
  ring

theorem boost_probe {w : Profile} (h : Centered w) (a : ℝ) (ha : 0 ≤ a) :
    Possible (metric w) (reference w) center (a • pair Ax Ay) := by
  have hg := vacuum_restrict (is_vacuum w) (open_window w) (fun _ hp => hp.1)
  have he := reference_slicing w
  have hp := center_window h
  have hz : ∀ i, dx i (pulse a) center = 0 := by simp [pulse_dx,center]
  have hf := pulse_smooth a
  have ht := add_time hg he hp hf hz
  obtain ⟨V,hv,hq,hs,hm⟩ := adapt_local hg he hp (he.1.add hf.contDiffOn) ht
  have hd : Tilt (reference w)
      (mix (adapt (reference w) (clock + pulse a)) (reference w)) center (a • pair Ax Ay) := by
    have H : (fun j => act (reference w center) (a • ex) j • Ax +
        act (reference w center) (a • ey) j • Ay) = a • pair Ax Ay := by
      rw [ref_center h,act_smul,act_smul,basis_ex,basis_ey]
      ext j
      fin_cases j <;> simp [X,Y,pair]
    rw [← H]
    apply adapt_added hg he hp hf hz
    all_goals
      intro i
      simp [ref_center h,clock_unit h,pulse_hessian,Fin.sum_univ_four,basis,ex,ey]
  have hA : FrameDiff (adapt (reference w) (clock + pulse a)) center :=
    fun j i => (rate_local hv.1 hq (hm j i) 0).diff
  have ht' : Smooth (window w) (clock + pulse a) := he.1.add hf.contDiffOn
  have hdif (j : I) := (rate_local hg.1 hp (smooth_leg hg.1 he.2.1 ht' j) 0).diff
  have hclock : along (reference w) 0 (clock+pulse a) = along (reference w) 0 clock := by
    ext q
    have hsum := fderiv_add (clock_smooth.differentiable (by simp) q)
      (hf.differentiable (by simp) q)
    rw [along,hsum,add_apply,← show along (reference w) 0 clock q =
      fderiv ℝ clock q (reference w q 0) from rfl,directional (pulse a)]
    simp [pulse_dx,reference,legs,ex,ey,Fin.sum_univ_four]
  have hflat (i : I) : dx i (along (reference w) 0 (clock+pulse a)) center = 0 := by
    rw [hclock,ref_flat h]
  refine ⟨_,⟨clock+pulse a,⟨V,hv,hq,hs⟩,?_,?_,
    flat_mix hA (adapt_id ht) (adapt_zero_rate hdif ht) hdif ht hflat⟩,hd,
    tilt_nonpositive h ha hd⟩
  · norm_num [clock,pulse,center]
  · change along (mix (adapt (reference w) (clock+pulse a)) (reference w))
      0 (clock+pulse a) center = 1
    rw [along,hd.same]
    exact (congrFun hclock center).trans (clock_unit h)

end RT

end TruthMines.Results.VacuumOneSidedObstruction
