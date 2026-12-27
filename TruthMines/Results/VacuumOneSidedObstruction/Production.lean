module

public import TruthMines.Results.VacuumOneSidedObstruction.Packing
public import TruthMines.Results.VacuumOneSidedObstruction.Polarization
import Mathlib.Tactic.Linarith

/-! # Necessary responses of a current under observation and frame changes -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Wave

variable {k : ℕ} {J : Data k → Vec} {x : Data k}

/-- Conditions to be deduced by varying actual slicings at a fixed point. -/
structure Test (J : Data k → Vec) (q : Data k) : Prop where
  future : causal (J q)
  detects : q (Fin.last k) ≠ 0 → 0 < J q 0
  expand : 2*(J q 0 + J q 3) +
    response J q (move Ax q) 1 + response J q (move Ay q) 2 ≤ 0
  dx : response J q (move Dx q) 1 = J q 3
  dy : response J q (move Dy q) 2 = J q 3
  rz₁ : response J q (move Rz q) 1 = -J q 2
  rz₂ : response J q (move Rz q) 2 = J q 1

theorem future_flux (v : Vec) (h : causal v) : 0 ≤ v 0 + v 3 := by
  have he := h.2
  norm_num [Fin.sum_univ_three] at he
  by_contra! ha
  nlinarith [sq_nonneg (v 1),sq_nonneg (v 2),h.1,
    mul_neg_of_neg_of_pos ha (show 0 < v 0 - v 3 by linarith [h.1])]

theorem Test.dissipation (h : Test J x) :
    response J x (move Ax x) 1 + response J x (move Ay x) 2 ≤ 0 := by
  linarith only [h.expand,future_flux _ h.future]

theorem at_axial (a : ℝ) (h : Test J (a • high (V k))) :
    J (a • high (V k)) 1 = 0 ∧ J (a • high (V k)) 2 = 0 ∧
      J (a • high (V k)) 0 + J (a • high (V k)) 3 = 0 := by
  apply response_zero h.future
  have he := h.expand
  simp [move_smul,move_high,Ax_V,Ay_V,high_zero,response] at he
  linarith

theorem response_add (J : Data k → Vec) (q y z : Data k) (i : I) :
    response J q (y+z) i = response J q y i + response J q z i := by
  simp [response]

theorem response_smul (J : Data k → Vec) (q y : Data k) (t : ℝ) (i : I) :
    response J q (t • y) i = t * response J q y i := by
  simp [response]

theorem on_U (hk : 0 < k) (a t : ℝ) (ht : 0 < t)
    (h : Test J (a • high (V k) + t • high (U k))) :
    let p := a • high (V k) + t • high (U k)
    response J p (high (V k)) 1 ≤ response J p (high (W k)) 2 ∧
    2*a*response J p (high (W k)) 2 + 3*t*response J p (high (Z k)) 2 = J p 1 := by
  have hs := h.dissipation
  have hr := h.rz₂
  simp only [move_add,move_smul,move_high,Ax_V,Ay_V,Ax_U,Ay_U,Rz_V,Rz_U,high_neg,
    high_smul,high_zero,smul_zero,zero_add,response,
    map_neg,map_smul,map_add,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hs hr
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < t*(k:ℝ) by positivity)
    unfold response
    linarith only [hs]
  · unfold response
    linarith only [hr]

theorem on_Z (hk : 0 < k) (a t : ℝ) (ht : 0 < t)
    (h : Test J (a • high (V k) + t • high (Z k))) :
    let p := a • high (V k) + t • high (Z k)
    response J p (high (V k)) 2 ≤ -response J p (high (W k)) 1 ∧
    2*a*response J p (high (W k)) 1 - 3*t*response J p (high (U k)) 1 = -J p 2 := by
  have hs := h.dissipation
  have hr := h.rz₁
  simp only [move_add,move_smul,move_high,Ax_V,Ay_V,Ax_Z,Ay_Z,Rz_V,Rz_Z,high_neg,
    high_smul,high_zero,smul_zero,zero_add,response,
    map_neg,map_smul,map_add,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hs hr
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < t*(k:ℝ) by positivity)
    unfold response
    linarith only [hs]
  · unfold response
    linarith only [hr]

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
