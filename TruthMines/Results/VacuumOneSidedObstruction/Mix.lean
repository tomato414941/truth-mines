module

public import TruthMines.Results.VacuumOneSidedObstruction.Along
public import TruthMines.Results.VacuumOneSidedObstruction.Observation
import Mathlib.Tactic.Ring

/-! # Pointwise Lorentz changes and their first derivatives -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

def ident : Frame := fun a b => if a = b then 1 else 0
def mix (M E : BasisField) : BasisField :=
  fun q a i => ∑ b, M q a b * E q b i

def preserves (F : Frame) :=
  ∀ a b, ∑ i, eta i * F a i * F b i = if a = b then eta a else 0

variable {p : Vec} {M E : BasisField} {g : MetricField} {t : Vec → ℝ} {U : Set Vec}

private theorem project_left (m : Mat) (x : I → ℝ) (F : Frame) (y : Vec) :
    innerAt m (fun i => ∑ a, x a * F a i) y =
      ∑ a, x a * innerAt m (F a) y := by
  simp only [innerAt,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun a i => ∑ j, x a * (m i j * F a i * y j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

private theorem project_right (m : Mat) (x : I → ℝ) (F : Frame) (y : Vec) :
    innerAt m y (fun i => ∑ a, x a * F a i) =
      ∑ a, x a * innerAt m y (F a) := by
  simp only [innerAt,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a i => ∑ j, x a * (m i j * y i * F a j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

theorem mix_ortho (h : orthonormal (g p) (E p)) (hm : preserves (M p)) :
    orthonormal (g p) (mix M E p) := by
  intro a b
  rw [← hm]
  unfold mix
  rw [project_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [project_right]
  unfold orthonormal at h
  simp only [h]
  simp [mul_ite,mul_comm,mul_left_comm]

theorem mix_at (hm : M p = ident) (E : BasisField) : mix M E p = E p := by
  ext a i
  simp [mix,hm,ident]

theorem mix_smooth (hm : ∀ a i, Smooth U fun q => M q a i)
    (he : ∀ a i, Smooth U fun q => E q a i) (a i : I) :
    Smooth U fun q => mix M E q a i :=
  ContDiffOn.sum fun j _ => (hm a j).mul (he j i)

theorem mix_along (M E : BasisField) (t : Vec → ℝ) (p : Vec) (a : I) :
    along (mix M E) a t p = ∑ b, M p a b * along E b t p := by
  have he : mix M E p a = ∑ b, M p a b • E p b := by
    ext i
    simp [mix,Finset.sum_apply]
  simp only [along,he,map_sum,map_smul,smul_eq_mul]

theorem mix_tilt {D : I → Frame} (hM : FrameDiff M p) (he : FrameDiff E p)
    (hm : M p = ident) (h : ∀ a b c, along E a (fun q => M q b c) p = D a b c) :
    Tilt E (mix M E) p D := by
  refine ⟨mix_at hm _,?_⟩
  intro a b i
  unfold frameRate mix
  rw [fderiv_fun_sum (A := fun c q => M q b c * E q c i)
    (fun c _ => (hM b c).mul (he c i)),sum_apply]
  have hv (c : I) : fderiv ℝ (fun q => M q b c * E q c i) p (E p a) =
      M p b c * fderiv ℝ (fun q => E q c i) p (E p a) + D a b c * E p c i := by
    rw [((hM b c).hasFDerivAt.fun_mul (he c i).hasFDerivAt).fderiv, ← h]
    simp [along,mul_comm]
  simp only [hv,Finset.sum_add_distrib]
  simp [hm,ident]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
