module

public import TruthMines.Results.VacuumOpticalContinuation.Price
public import TruthMines.Results.VacuumOpticalContinuation.Alpha
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The part of the tidal tensor seen by a timelike connecting field -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)


namespace Polar

private theorem two_mixed (A B : STF) :
    (A.xy+B.xz)^2+(A.xz-B.xy)^2 ≤ STF.size A B + STF.flux A B 0 := by
  norm_num [STF.size,STF.gram,STF.val,STF.flux,Fin.sum_univ_three]
  linarith only [sq_nonneg A.xx,sq_nonneg A.xy,sq_nonneg A.xz,
    sq_nonneg B.xx,sq_nonneg B.xy,sq_nonneg B.xz,
    sq_nonneg (A.yy+B.yz),sq_nonneg (A.yz-B.xx-B.yy),
    sq_nonneg (A.yz-B.yy),sq_nonneg (-A.xx-A.yy-B.yz)]

variable {g : LorentzianMetric I₄ M} {p : M}
variable {T R : TangentSpace I₄ p} {b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)}
  {W : CovariantFour (TangentSpace I₄ p)} (hw : IsWeylAt g W)

open BelRobinson

include hw in
theorem mixed_squares (hb : Adapted g T b) (he : R = b 0+b 1) :
    W.eval R T R (b 2)^2 + W.eval R T R (b 3)^2 ≤ belRobinson g W R T T T := by
  obtain ⟨A,B,h⟩ := fields hw hb
  have c : belRobinson g W R T T T = STF.size A B + STF.flux A B 0 := by
    let L := (asFour g W).toLinearMap ![T,T,T,T] 0
    have h0 : L R = L (b 0) + L (b 1) := by rw [he,map_add]
    unfold L at h0
    simp only [CovariantFour.eval_slot0,asFour_eval] at h0
    rw [h0,← hb.1,lookup hb h,lookup hb h,energy]
    exact congrArg (fun x => STF.size A B + x) (momentum A B 0)
  have entry (j : Fin 4) : W.eval R T R (b j) =
      expand (pair A B) 1 0 0 j + expand (pair A B) 1 0 1 j := by
    let L := W.toLinearMap ![T,T,R,b j] 0
    let K := W.toLinearMap ![b 1,T,R,b j] 2
    have h0 : L R = L (b 0) + L (b 1) := by rw [he,map_add]
    have h2 : K R = K (b 0) + K (b 1) := by rw [he,map_add]
    unfold L at h0
    unfold K at h2
    simp only [CovariantFour.eval_slot0] at h0
    simp only [CovariantFour.eval_slot2] at h2
    rw [h0,h2,← hb.1,← h]
    unfold entries
    linarith only [hw.alternating_first (b 0) (b 0) R (b j)]
  rw [c,entry 2,entry 3]
  exact le_trans (by change (-A.xy + -B.xz)^2 + (-A.xz + - -B.xy)^2 ≤ _;exact le_of_eq (by ring))
    (two_mixed A B)

end Polar

end TruthMines.Results.VacuumOpticalContinuation
