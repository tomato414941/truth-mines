module

public import TruthMines.Results.VacuumOneSidedObstruction.Statement.Data

/-! # Covariant input slots and infinitesimal frame changes -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

variable {r : ℕ}

def front (x : Vec) (V : ArrayR r) : ArrayR (r+1) :=
  fun s => x (s 0) * V (Fin.tail s)

def act (M : Frame) (v : Vec) : Vec :=
  fun i => ∑ j, M i j * v j

@[simp] theorem action_zero (M : Frame) : action (r := r) M 0 = 0 := by
  ext s
  simp [action]

theorem action_add (M : Frame) (X Y : ArrayR r) :
    action M (X+Y) = action M X + action M Y := by
  ext s
  simp [action,mul_add,Finset.sum_add_distrib]

theorem action_smul (M : Frame) (a : ℝ) (X : ArrayR r) :
    action M (a • X) = a • action M X := by
  ext s
  simp only [action,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def slotMap (M : Frame) (r : ℕ) : ArrayR r →ₗ[ℝ] ArrayR r where
  toFun := action M
  map_add' := action_add M
  map_smul' := action_smul M

theorem frame_smul (a : ℝ) (M : Frame) (X : ArrayR r) :
    action (a • M) X = a • action M X := by
  ext s
  simp [action,Finset.mul_sum,mul_assoc]

theorem front_action (M : Frame) (v : Vec) (X : ArrayR r) :
    action M (front v X) = front (act M v) X + front v (action M X) := by
  ext s
  simp only [action,front,act,Pi.add_apply]
  rw [Fin.sum_univ_succ]
  simp only [Finset.mul_sum,Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have ht : Fin.tail (Function.update s 0 i) = Fin.tail s := by
      funext j
      simp [Fin.tail]
    rw [ht,Function.update_self,mul_assoc]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have ht : Fin.tail (Function.update s j.succ i) =
        Function.update (Fin.tail s) j i := by
      funext a
      simp [Fin.tail,Function.update_apply]
    rw [ht,Function.update_of_ne (Fin.succ_ne_zero j).symm]
    exact mul_left_comm _ _ _

end TruthMines.Results.VacuumOneSidedObstruction
