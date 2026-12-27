module

public import TruthMines.Results.VacuumOneSidedObstruction.Generators

/-! # Tensor products with an alternating first pair -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Wave
variable {r : ℕ} (a : ℝ) (x y : Vec) (V W : ArrayR r) (M : Frame)

theorem action_sub : action M (V-W) = action M V - action M W :=
  (slotMap M r).map_sub _ _

theorem action_neg : action M (-V) = -action M V :=
  (slotMap M r).map_neg _

@[simp] theorem front_zero : front x (0 : ArrayR r) = 0 := by
  ext
  simp [front]

@[simp] theorem zero_front : front 0 V = 0 := by
  ext
  simp [front]

theorem front_add : front x (V + W) = front x V + front x W := by
  ext
  simp [front,mul_add]

theorem front_sub : front x (V - W) = front x V - front x W := by
  ext
  simp [front,mul_sub]

theorem front_neg : front x (-V) = -front x V := by
  ext
  simp [front]

theorem neg_front : front (-x) V = -front x V := by
  ext
  simp [front]

theorem front_smul : front x (a • V) = a • front x V := by
  ext
  simp [front,mul_left_comm]

def blade (x y : Vec) (V : ArrayR r) :=
  front x (front y V) - front y (front x V)

theorem blade_action : action M (blade x y V) =
    blade (act M x) y V + blade x (act M y) V + blade x y (action M V) := by
  simp only [blade,action_sub,front_action,front_add]
  abel

theorem blade_parallel (a : ℝ) :
    blade x (y-a • x) V = blade x y V := by
  ext s
  simp [blade,front]
  ring

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
