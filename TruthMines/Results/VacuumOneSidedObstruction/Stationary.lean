module

public import TruthMines.Results.VacuumOneSidedObstruction.Prepared
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Unit speed and stationary inverse lapse for adapted frames -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

variable {g : MetricField} {U : Set Vec} {p : Vec} {E M : BasisField}
  {s t : Vec → ℝ}

theorem flat_mix (hM : FrameDiff M p) (hm : M p = ident)
    (ha : ∀ i, dx i (fun q => M q 0 0) p = 0)
    (hd : ∀ a, DifferentiableAt ℝ (along E a t) p)
    (hn : timelikeAt E t p) (hf : ∀ i, dx i (along E 0 t) p = 0) (i : I) :
    dx i (along (mix M E) 0 t) p = 0 := by
  rw [show along (mix M E) 0 t = fun q => ∑ j, M q 0 j * along E j t q from
    funext fun q => mix_along _ _ _ _ _]
  have H (j : I) : Rate p i (fun q => M q 0 j * along E j t q) 0 := by
    have h1 : Rate p i (fun q => M q 0 j) (dx i (fun q => M q 0 j) p) :=
      ⟨hM _ _,rfl⟩
    have h2 : Rate p i (along E j t) (dx i (along E j t) p) := ⟨hd _,rfl⟩
    refine (h1.mul h2).eq ?_
    by_cases hj : j = 0
    · simp [hj,ha,hf]
    · simp [hn.2 j hj,hm,ident,Ne.symm hj]
  exact ((rate_sum (a := 0) H).eq (b := 0) (by simp)).value

theorem adapt_zero_rate (hd : ∀ a, DifferentiableAt ℝ (along E a t) p)
    (hn : timelikeAt E t p) (i : I) : dx i (fun q => adapt E t q 0 0) p = 0 := by
  obtain ⟨hl,hz,hx,hy,hs⟩ := hn.values
  have h (j : I) : Rate p i (along E j t) (dx i (along E j t) p) := ⟨hd _,rfl⟩
  have hr := ((h 0).sub (h 3)).inv hl.ne'
  have z : Rate p i (tiltZ E t) (dx i (tiltZ E t) p) := ⟨((h 3).mul hr).diff,rfl⟩
  have x : Rate p i (tiltX E t) (dx i (tiltX E t) p) := ⟨((h 1).neg.mul hr).diff,rfl⟩
  have y : Rate p i (tiltY E t) (dx i (tiltY E t) p) := ⟨((h 2).neg.mul hr).diff,rfl⟩
  have length : Rate p i (square E t) (2*dx i (tiltZ E t) p) := by
    refine ((((const_rate p i 1).add ((const_rate p i 2).mul z)).sub
      (x.pow 2)).sub (y.pow 2)).eq ?_
    norm_num [hx,hy]
  have hv := (length.sqrt (by simp [hs])).inv (by simp [hs])
  have hh := ((const_rate p i 1).add z).mul hv
  refine hh.value.trans ?_
  rw [hs,hz,Real.sqrt_one]
  ring

theorem ref_flat {w : Profile} (h : Centered w) (i : I) :
    dx i (along (reference w) 0 clock) center = 0 := by
  have hz : Rate center i (zeta w) 0 := by
    refine (((const_rate center i 2).mul (r_rate center i)).mul (b_rate w center i)).eq ?_
    simp [h.time,h.db_zero]
  have ha := (const_rate center i 1).add hz
  have hb := (ha.sqrt (center_window h).2.ne').inv (speed_pos w (center_window h)).ne'
  rw [show along (reference w) 0 clock = fun p => (1+zeta w p)*(speed w p)⁻¹ by
    ext p; simp [along_clock]]
  exact ((ha.mul hb).eq (b := 0) (by simp)).value

theorem ref_ready {w : Profile} (h : Centered w) :
    Ready (metric w) (reference w) center := by
  have hg := vacuum_restrict (is_vacuum w) (open_window w) (fun _ hp => hp.1)
  exact ⟨clock,⟨_,hg,center_window h,reference_slicing w⟩,by norm_num [clock,center],
    clock_unit h,ref_flat h⟩

end RT

end TruthMines.Results.VacuumOneSidedObstruction
