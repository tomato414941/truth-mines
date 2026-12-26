module

public import TruthMines.Results.VacuumOpticalContinuation.OpticalFrame
import Mathlib.Tactic.Linarith

/-! # The fraction of optical curvature in a causal flux -/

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

variable {g : LorentzianMetric I₄ M} {p : M}
local notation "E" => TangentSpace I₄ p
variable {T R : TangentSpace I₄ p}

theorem null_share {W : CovariantFour E} (hw : IsWeylAt g W)
    (ht : g.form p T T = -1) (hr : g.form p R R = 0) (hu : g.form p T R = -1) :
    belRobinson g W R R R R ≤ 8 * belRobinson g W R T T T := by
  have ft := observer_future ht
  have fr : g.FutureCausalAt T R := ⟨hr.le,by linarith⟩
  have fl : g.FutureCausalAt T ((2:ℝ) • T - R) := by
    unfold LorentzianMetric.FutureCausalAt
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,g.symmetric p R T,hr,hu,ht]
    norm_num
  let Q := BelRobinson.asFour g W
  let l (i : Fin 4) (X Y Z : E) := Q.toLinearMap ![R,X,Y,Z] i
  have h1 : Q.eval R R T T ≤ 2*Q.eval R T T T := by
    let L := l 1 T T T
    have h0 : 0 ≤ L ((2:ℝ) • T-R) := by
      unfold L l
      rw [CovariantFour.eval_slot1]
      exact BelRobinson.dominant_property g dimension_four W T _ _ _ _ hw ht fr fl ft ft
    unfold L l at h0
    rw [map_sub,map_smul,smul_eq_mul,CovariantFour.eval_slot1,CovariantFour.eval_slot1] at h0
    exact sub_nonneg.mp h0
  have h2 : Q.eval R R R T ≤ 2*Q.eval R R T T := by
    let L := l 2 R T T
    have h0 : 0 ≤ L ((2:ℝ) • T-R) := by
      unfold L l
      rw [CovariantFour.eval_slot2]
      exact BelRobinson.dominant_property g dimension_four W T _ _ _ _ hw ht fr fr fl ft
    unfold L l at h0
    rw [map_sub,map_smul,smul_eq_mul,CovariantFour.eval_slot2,CovariantFour.eval_slot2] at h0
    exact sub_nonneg.mp h0
  have h3 : Q.eval R R R R ≤ 2*Q.eval R R R T := by
    let L := l 3 R R T
    have h0 : 0 ≤ L ((2:ℝ) • T-R) := by
      unfold L l
      rw [CovariantFour.eval_slot3]
      exact BelRobinson.dominant_property g dimension_four W T _ _ _ _ hw ht fr fr fr fl
    unfold L l at h0
    rw [map_sub,map_smul,smul_eq_mul,CovariantFour.eval_slot3,CovariantFour.eval_slot3] at h0
    exact sub_nonneg.mp h0
  change Q.eval R R R R ≤ 8*Q.eval R T T T
  linarith only [h1,h2,h3]

end TruthMines.Results.VacuumOpticalContinuation
