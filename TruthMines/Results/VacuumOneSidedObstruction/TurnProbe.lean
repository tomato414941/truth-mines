module

public import TruthMines.Results.VacuumOneSidedObstruction.Turns
public import TruthMines.Results.VacuumOneSidedObstruction.Spin
public import TruthMines.Results.VacuumOneSidedObstruction.Stationary
public import TruthMines.Results.VacuumOneSidedObstruction.ShapeRates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Leg rotations preserve the slicing and the one-sided condition -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

variable {w : Profile} {D K : Frame} {g : MetricField} {s f : Vec → ℝ}
  {U : Set Vec} {E : BasisField}

def rotate (D K : Frame) (f : Vec → ℝ) : BasisField := fun q => turn D K (f q)

theorem rotate_smooth (D K : Frame) (hf : ContDiff ℝ ∞ f) (a i : I) :
    ContDiff ℝ ∞ (fun q => rotate D K f q a i) :=
  (contDiff_const.add (hf.sin.mul contDiff_const)).add
    ((hf.cos.sub contDiff_const).mul contDiff_const)

theorem rotate_slicing (h : Plane D K) (he : slicing g U s E) (hf : ContDiff ℝ ∞ f) :
    slicing g U s (mix (rotate D K f) E) := by
  refine ⟨he.1,mix_smooth (fun a i => (rotate_smooth D K hf a i).contDiffOn) he.2.1,?_⟩
  intro q hq
  have hq' := he.2.2 q hq
  have ha (a : I) : along (mix (rotate D K f) E) a s q =
      ident a 0 * along E 0 s q := by
    rw [mix_along,Fin.sum_univ_four]
    simp only [rotate,turn_axis h,hq'.2.2 1 (by decide),hq'.2.2 2 (by decide),
      hq'.2.2 3 (by decide),mul_zero,add_zero]
  refine ⟨mix_ortho hq'.1 (h.ortho _),?_,?_⟩
  · simpa [ha,ident] using hq'.2.1
  · intro a hn
    simp [ha,ident,hn]

theorem turn_possible (h : Centered w) (hd : Plane D K) (hf : ContDiff ℝ ∞ f)
    (hz : f center = 0) :
    Possible (metric w) (reference w) center
      (fun a => along (reference w) a f center • D) := by
  let M := rotate D K f
  have hs : Clock.Slice (metric w) center clock (mix M (reference w)) :=
    ⟨window w,vacuum_restrict (is_vacuum w) (open_window w) (fun _ hp => hp.1),
      center_window h, rotate_slicing hd (reference_slicing w) hf⟩
  have hm : FrameDiff M center := fun a i =>
    (rotate_smooth D K hf a i).differentiable (by simp) _
  have he : M center = ident := by rw [show M center = turn D K (f center) from rfl,hz,turn_zero]
  have ht : Tilt (reference w) (mix M (reference w)) center
      (fun a => along (reference w) a f center • D) :=
    mix_tilt hm (ref_adm h).frame he (fun _ b c => turn_rate D K hf hz _ b c)
  have hv : Ready (metric w) (mix M (reference w)) center := by
    have hh := reference_slicing w
    have hq := center_window h
    have hdif (a : I) := (rate_local (open_window w) hq
      (smooth_leg (open_window w) hh.2.1 hh.1 a) 0).diff
    have ha (i : I) : dx i (fun q => M q 0 0) center = 0 := by
      have hx : (fun q => M q 0 0) = fun _ => (1:ℝ) :=
        funext fun _ => (turn_axis hd 0 _).trans (by simp [ident])
      rw [hx]
      exact (const_rate center i 1).value
    refine ⟨clock,hs,by norm_num [clock,center],?_,
      flat_mix hm he ha hdif (hh.2.2 _ hq).2 (ref_flat h)⟩
    rw [along,mix_at he]
    exact clock_unit h
  refine ⟨_,hv,ht,sheet_nonpositive (t := 1/2) (by norm_num) ?_⟩
  intro a b
  rw [ht.spin_eq (ref_adm h),spin_reference h]
  simp [hd.space]

theorem turn_x (h : Centered w) (hd : Plane D K) (a : ℝ) :
    Possible (metric w) (reference w) center (a • pair D 0) := by
  have ht := turn_possible h hd
    (show ContDiff ℝ ∞ (fun q : Vec => a * q 2) from contDiff_const.mul (coord_smooth _)) (by
      simp [center])
  convert ht using 1
  funext i
  have ha (j : I) : dx j (fun q => a * q 2) center = a * ex j :=
    ((const_rate center j a).mul (ex_rate center j)).value.trans (by simp)
  rw [at_leg,ref_center h]
  fin_cases i <;> simp [ha,Fin.sum_univ_four,basis,ex,ey,pair]

theorem turn_y (h : Centered w) (hd : Plane D K) (a : ℝ) :
    Possible (metric w) (reference w) center (a • pair 0 D) := by
  have ht := turn_possible h hd
    (show ContDiff ℝ ∞ (fun q : Vec => a * q 3) from contDiff_const.mul (coord_smooth _)) (by
      simp [center])
  convert ht using 1
  funext i
  have ha (j : I) : dx j (fun q => a * q 3) center = a * ey j :=
    ((const_rate center j a).mul (ey_rate center j)).value.trans (by simp)
  rw [at_leg,ref_center h]
  fin_cases i <;> simp [ha,Fin.sum_univ_four,basis,ex,ey,pair]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
