module

public import TruthMines.Results.VacuumOneSidedObstruction.Algebra

/-! # Evaluation of covariant products in an orthonormal frame -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

variable {r : ℕ} (E : Frame) (X Y : ArrayR r)

@[simp] theorem express_zero : express E (0 : ArrayR r) = 0 := by
  ext
  simp [express]

theorem express_add : express E (X+Y) = express E X + express E Y := by
  ext
  simp [express,mul_add,Finset.sum_add_distrib]

theorem express_sub : express E (X-Y) = express E X - express E Y := by
  ext
  simp [express,mul_sub,Finset.sum_sub_distrib]

theorem express_smul (a : ℝ) : express E (a • X) = a • express E X := by
  ext
  simp only [express,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def part (T : ArrayR (r+1)) (i : I) : ArrayR r := fun s => T (Fin.cons i s)

theorem express_split (T : ArrayR (r+1)) (s : Slots (r+1)) :
    express E T s = ∑ i : I, E (s 0) i * express E (part T i) (Fin.tail s) := by
  unfold express
  rw [← (Fin.consEquiv (n := r) fun _ => I).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [part,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,Fin.tail,mul_assoc]
  rfl

theorem express_front (v : Vec) : express E (front v X) = front (act E v) (express E X) := by
  ext s
  rw [express_split]
  have hp (i : I) : part (front v X) i = v i • X := by
    ext l
    simp [part,front]
  simp_rw [hp,express_smul]
  simp only [front,act,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]

theorem express_at (T : ArrayR (r+1)) (i : I) (s : Slots r) :
    express E T (Fin.cons i s) = ∑ j, E i j * express E (part T j) s := by
  rw [express_split]
  simp

end TruthMines.Results.VacuumOneSidedObstruction
