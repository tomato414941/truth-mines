module

public import TruthMines.Results.VacuumOneSidedObstruction.Observation
import Mathlib.Tactic.Ring

/-! # Divergence in an arbitrarily moving normal tetrad -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

variable {k : ℕ} {g : MetricField} {E A : BasisField} {p : Vec} {D : I → Frame}
  {J : Data k → Vec}

private theorem projection {m : Mat} {e : Frame} (h : orthonormal m e)
    (c : I) (v x : Vec) :
    eta c * innerAt m (e c) (fun i => v i + ∑ b, x b * e b i) =
      eta c * innerAt m (e c) v + x c := by
  have hi : innerAt m (e c) (fun i => v i + ∑ b, x b * e b i) =
      innerAt m (e c) v + ∑ b, x b * innerAt m (e c) (e b) := by
    simp only [innerAt,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (f := fun b i => ∑ j, x b * (m i j * e c i * e b j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hi]
  simp_rw [h c]
  by_cases hc : c = 0 <;> simp [eta,hc,add_comm]

theorem Tilt.spin_eq (h : Tilt E A p D) (he : Admissible g E p) (a b c : I) :
    spin g A p a b c = spin g E p a b c + D a b c := by
  unfold spin
  rw [h.same]
  have hr (i : I) : along A a (fun q => A q b i) p =
      along E a (fun q => E q b i) p + ∑ j, D a b j * E p j i := by
    unfold along
    rw [h.same]
    exact h.rates a b i
  simp_rw [hr]
  conv_lhs =>
    enter [2,3,i]
    rw [add_right_comm]
  exact projection he.metric c _ (D a b)

def measured (g : MetricField) (E : BasisField) (p : Vec) (J : Data k → Vec) :=
  divergence g E (fun q => J (record k g E q)) p

def effect (J : Data k → Vec) (x : Data k) (D : I → Frame) :=
  ∑ a, (response J x (Wave.move (D a) x) a + ∑ b, D a b a * J x b)

private theorem current_rate (h : Admissible g E p) (hj : ContDiff ℝ 1 J) (a : I) :
    along E a (fun q => J (record k g E q) a) p =
      response J (record k g E p) (fderiv ℝ (record k g E) p (E p a)) a := by
  have hc := ((hj.differentiable one_ne_zero) _).hasFDerivAt.comp p
    (h.smooth k).hasFDerivAt
  have hi := (ContinuousLinearMap.proj a : Vec →L[ℝ] ℝ).hasFDerivAt.comp p hc
  exact congrArg (fun f : Vec →L[ℝ] ℝ => f (E p a)) hi.fderiv

theorem Tilt.difference (h : Tilt E A p D) (he : Admissible g E p)
    (ha : Admissible g A p) (hj : ContDiff ℝ 1 J) :
    measured g A p J = measured g E p J + effect J (record k g E p) D := by
  unfold measured divergence effect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [current_rate ha hj,current_rate he hj,h.same,h.measure he ha,h.record_eq,Wave.response_add]
  simp only [h.record_eq,h.spin_eq he,add_mul,Finset.sum_add_distrib]
  ring

end TruthMines.Results.VacuumOneSidedObstruction
