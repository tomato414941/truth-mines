module

public import TruthMines.Results.VacuumOneSidedObstruction.Production
import Mathlib.Tactic.Linarith

/-! # Conflict between transverse response and change of wavefront radius -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Wave

variable {k : ℕ} {J : Data k → Vec}

/-- The sign test holds for both signs of the radius variation. -/
theorem spread_zero (h : ContDiff ℝ 1 J)
    (ht : ∀ t : ℝ, Test J (high (V k) + t • spread k)) :
    response J (high (V k)) (move Ax (spread k)) 1 +
      response J (high (V k)) (move Ay (spread k)) 2 = 0 := by
  let q := fun t : ℝ => high (V k) + t • spread k
  let f := fun t => response J (q t) (move Ax (spread k)) 1 +
    response J (q t) (move Ay (spread k)) 2
  have hq : Continuous q := continuous_const.add (continuous_id.smul continuous_const)
  have hf : Continuous f :=
    (response_cont h hq _ _).add (response_cont h hq _ _)
  have he (t : ℝ) : t*f t ≤ 0 := by
    have hh := (ht t).dissipation
    rw [move_add,move_add,move_high,move_high,move_smul,move_smul,Ax_V,Ay_V,
      high_zero,zero_add,zero_add,response_smul,response_smul,← mul_add] at hh
    exact hh
  have hlo : 0 ≤ f 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (hf.continuousAt.continuousWithinAt (s := Iio 0))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact nonneg_of_mul_nonpos_right (he x) (show x < 0 from hx)
  have hhi : f 0 ≤ 0 := by
    apply le_of_tendsto_of_tendsto
      (hf.continuousAt.continuousWithinAt (s := Ioi 0)) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact nonpos_of_mul_nonpos_right (he x) (show x > 0 from hx)
  simpa only [f,q,zero_smul,add_zero] using le_antisymm hhi hlo

theorem impossible (hk : 0 < k) (h : ContDiff ℝ 1 J)
    (hu : ∀ a t : ℝ, Test J (a • high (V k) + t • high (U k)))
    (hz : ∀ a t : ℝ, Test J (a • high (V k) + t • high (Z k)))
    (hr : ∀ t : ℝ, Test J (high (V k) + t • spread k)) : False := by
  have hp (a : ℝ) : Test J (a • high (V k)) := by simpa using hu a 0
  have ha := polarization h (high (V k)) (high (W k)) (high (U k)) (high (Z k))
    (fun a => ⟨(at_axial a (hp a)).1,(at_axial a (hp a)).2.1⟩)
    (fun a t ht => on_U hk a t ht (hu a t))
    (fun a t ht => on_Z hk a t ht (hz a t))
  have hb : Test J (high (V k)) := by simpa using hp 1
  have hd := hb.detects (by rw [high_last]; exact axial_sample k)
  have hm := (at_axial 1 (hp 1)).2.2
  rw [one_smul] at hm
  have hn := spread_zero h hr
  rw [Ax_spread,Ay_spread,response_add,response_add,
    response_smul,response_smul,response_smul,response_smul,hb.dx,hb.dy] at hn
  have hj : 0 < (k:ℝ) * -(J (high (V k)) 3) :=
    mul_pos (by exact_mod_cast hk) (by linarith)
  linarith

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
