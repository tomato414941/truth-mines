module

public import TruthMines.Results.VacuumOneSidedObstruction.Regularity
public import TruthMines.Results.VacuumOneSidedObstruction.Algebra
import Mathlib.Tactic.Ring

/-! # Infinitesimal change of the measured tensor under a moving frame -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

variable {r : ℕ} {E A : BasisField} {p v : Vec} {M : Frame}

def frameRate (E : BasisField) (p v : Vec) : Frame :=
  fun a i => fderiv ℝ (fun q => E q a i) p v

def FrameDiff (E : BasisField) (p : Vec) :=
  ∀ a i, DifferentiableAt ℝ (fun q => E q a i) p

/-- Frame A differs from E at first order by M along v. -/
def Change (E A : BasisField) (p v : Vec) (M : Frame) :=
  ∀ a i, frameRate A p v a i = frameRate E p v a i + ∑ b, M a b * E p b i

def coeff (e : Frame) (s l : Slots r) := ∏ a, e (s a) (l a)

theorem coeff_diff (h : FrameDiff E p) (s l : Slots r) :
    DifferentiableAt ℝ (fun q => coeff (E q) s l) p :=
  (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i q => E q (s i) (l i))
    fun i _ => (h (s i) (l i)).hasFDerivAt).differentiableAt

theorem coeff_rate (h : FrameDiff E p) (s l : Slots r) (v : Vec) :
    fderiv ℝ (fun q => coeff (E q) s l) p v =
      ∑ i, (∏ j ∈ Finset.univ.erase i, E p (s j) (l j)) * frameRate E p v (s i) (l i) := by
  unfold coeff frameRate
  rw [fderiv_finsetProd (g := fun i q => E q (s i) (l i)) (fun _ _ => h _ _)]
  simp

private theorem insert_coeff (e : Frame) (s l : Slots r) (i : Fin r) (b : I) :
    (∏ j ∈ Finset.univ.erase i, e (s j) (l j)) * e b (l i) =
      coeff e (Function.update s i b) l := by
  unfold coeff
  rw [← Finset.prod_erase_mul _ (fun a => e (Function.update s i b a) (l a))
    (Finset.mem_univ i),Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem coeff_change (h : FrameDiff E p) (ha : FrameDiff A p) (he : A p = E p)
    (hm : Change E A p v M) (s l : Slots r) :
    fderiv ℝ (fun q => coeff (A q) s l) p v =
      fderiv ℝ (fun q => coeff (E q) s l) p v +
        ∑ i, ∑ b, M (s i) b * coeff (E p) (Function.update s i b) l := by
  rw [coeff_rate h,coeff_rate ha,he,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm,mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by rw [mul_left_comm,insert_coeff]

theorem express_rate {T : TensorField r} (ht : ∀ l, DifferentiableAt ℝ (fun q => T q l) p)
    (s : Slots r) (v : Vec) (F : BasisField) (hF : FrameDiff F p) :
    fderiv ℝ (fun q => express (F q) (T q) s) p v =
      ∑ l, (coeff (F p) s l * fderiv ℝ (fun q => T q l) p v +
        T p l * fderiv ℝ (fun q => coeff (F q) s l) p v) := by
  change fderiv ℝ (fun q => ∑ l, coeff (F q) s l * T q l) p v = _
  rw [fderiv_fun_sum (A := fun l q => coeff (F q) s l * T q l)
    (fun i _ => (coeff_diff hF s i).mul (ht i)),sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [((coeff_diff hF s l).hasFDerivAt.fun_mul (ht l).hasFDerivAt).fderiv]
  simp

theorem express_change {T : TensorField r} (ht : ∀ l, DifferentiableAt ℝ (fun q => T q l) p)
    (h : FrameDiff E p) (ha : FrameDiff A p) (he : A p = E p)
    (hm : Change E A p v M) (s : Slots r) :
    fderiv ℝ (fun q => express (A q) (T q) s) p v =
      fderiv ℝ (fun q => express (E q) (T q) s) p v +
        action M (express (E p) (T p)) s := by
  rw [express_rate ht s v A ha,express_rate ht s v E h,he]
  simp_rw [coeff_change h ha he hm, mul_add,← add_assoc]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [action,express,coeff,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end TruthMines.Results.VacuumOneSidedObstruction
