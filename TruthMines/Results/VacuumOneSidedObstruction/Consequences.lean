module

public import TruthMines.Results.VacuumOneSidedObstruction.Probes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bounded production forces the incompatible rotation and expansion inequalities -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Wave

variable {k : ℕ} {g : MetricField} {E A : BasisField} {p : Vec} {D : I → Frame}
  {J : Data k → Vec}

theorem move_zero (q : Data k) : move 0 q = 0 := by
  funext j s
  simp [move,action]

private theorem effect_pair (q : Data k) (J : Data k → Vec) (S T : Frame) :
    effect J q (pair S T) =
      response J q (move S q) 1 + (∑ b, S b 1 * J q b) +
      (response J q (move T q) 2 + ∑ b, T b 2 * J q b) := by
  have hn (i : I) : response J q 0 i = 0 := by simp [response]
  rw [effect,Fin.sum_univ_four]
  simp [pair,move_zero,hn]

theorem Probes.test (h : Probes g E p) (hj : ContDiff ℝ 1 J)
    (hd : positive J) (hb : boundedAbove J) : Test J (record k g E p) := by
  let q := record k g E p
  have hx := line hj hb h.admitted h.turnx
  have hy := line hj hb h.admitted h.turny
  have hr := line hj hb h.admitted h.axisx
  have hs := line hj hb h.admitted h.axisy
  have hp := positive_ray hj hb h.admitted h.boosts
  have hn (v : Data k) (i : I) : response J v 0 i = 0 := by simp [response]
  rw [effect_pair] at hx hy hr hs hp
  have eqx : response J q (move Dx q) 1 = J q 3 := by
    norm_num [move_zero,hn,Fin.sum_univ_four,Dx,X] at hx ⊢
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hx)
  have eqy : response J q (move Dy q) 2 = J q 3 := by
    norm_num [move_zero,hn,Fin.sum_univ_four,Dy,Y] at hy ⊢
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hy)
  have hq := hd g E p h.admitted
  refine ⟨hq.1,hq.2,?_,eqx,eqy,?_,?_⟩
  · have ha : response J q (move Ax q) 1 + (J q 0 + J q 3) +
        (response J q (move Ay q) 2 + (J q 0 + J q 3)) ≤ 0 := by
      norm_num [Fin.sum_univ_four,Ax_rows,Ay_rows,X,Y] at hp ⊢
      exact hp
    change 2*(J q 0 + J q 3) + response J q (move Ax q) 1 + response J q (move Ay q) 2 ≤ 0
    linarith only [ha]
  · norm_num [move_zero,hn,Fin.sum_univ_four,Rz,X,Y] at hr ⊢
    exact eq_neg_of_add_eq_zero_left hr
  · norm_num [move_zero,hn,Fin.sum_univ_four,Rz,X,Y] at hs ⊢
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hs)

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
