module

public import TruthMines.Results.VacuumOneSidedObstruction.Prepared
import Mathlib.Tactic.Linarith

/-! # The five frame changes used at a point -/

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

def pair (S T : Frame) : I → Frame := ![0,S,T,0]

def Possible (g : MetricField) (E : BasisField) (p : Vec) (D : I → Frame) :=
  ∃ A, Ready g A p ∧ Tilt E A p D ∧ nonpositive g A p

/-- The two transverse null rotations are used only in expansion.
All four spatial rotations can run with either sign. -/
structure Probes (g : MetricField) (E : BasisField) (p : Vec) : Prop where
  admitted : Ready g E p
  boosts : ∀ t : ℝ, 0 ≤ t → Possible g E p (t • pair Ax Ay)
  turnx : ∀ t : ℝ, Possible g E p (t • pair Dx 0)
  turny : ∀ t : ℝ, Possible g E p (t • pair 0 Dy)
  axisx : ∀ t : ℝ, Possible g E p (t • pair Rz 0)
  axisy : ∀ t : ℝ, Possible g E p (t • pair 0 Rz)

theorem effect_smul (J : Data k → Vec) (q : Data k) (t : ℝ) (D : I → Frame) :
    effect J q (t • D) = t * effect J q D := by
  have lin (a : I) : move ((t • D) a) q = t • move (D a) q :=
    funext fun j => frame_smul _ _ _
  unfold effect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lin,response_smul,mul_add,Finset.mul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem rate_bounded (hj : ContDiff ℝ 1 J) (hb : boundedAbove J)
    (he : Ready g E p) :
    ∃ C : ℝ, ∀ D, Possible g E p D → effect J (record k g E p) D ≤ C := by
  obtain ⟨C,hC⟩ := hb g p (E p)
  refine ⟨C - measured g E p J,?_⟩
  rintro D ⟨A,ha,ht,hn⟩
  have hd := hC A ha ht.same hn
  rw [ht.difference he.admitted ha.admitted hj] at hd
  linarith

theorem positive_ray (hj : ContDiff ℝ 1 J) (hb : boundedAbove J)
    (he : Ready g E p) (h : ∀ t : ℝ, 0 ≤ t → Possible g E p (t • D)) :
    effect J (record k g E p) D ≤ 0 := by
  obtain ⟨C,hC⟩ := rate_bounded hj hb he
  by_contra! ha
  obtain ⟨t,ht⟩ := exists_gt (max 0 (C / effect J (record k g E p) D))
  have ht' := hC _ (h t ((le_max_left _ _).trans ht.le))
  rw [effect_smul] at ht'
  exact (not_lt_of_ge ht') ((div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt ht))

theorem line (hj : ContDiff ℝ 1 J) (hb : boundedAbove J)
    (he : Ready g E p) (h : ∀ t : ℝ, Possible g E p (t • D)) :
    effect J (record k g E p) D = 0 := by
  have hn := positive_ray (D := -D) hj hb he
    (fun t _ => by simpa using h (-t))
  have hp := positive_ray hj hb he (fun t _ => h t)
  have hq := effect_smul J (record k g E p) (-1) D
  rw [neg_one_smul,neg_one_mul] at hq
  linarith

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
