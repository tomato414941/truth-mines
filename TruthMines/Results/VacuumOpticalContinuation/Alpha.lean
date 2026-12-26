module

public import TruthMines.Results.VacuumOpticalContinuation.ScreenEnergy
public import TruthMines.Results.VacuumOpticalContinuation.NullShare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Null optical curvature dominated by the actual Bel–Robinson flux -/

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

variable {b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)}
variable {W : CovariantFour (TangentSpace I₄ p)} (hw : IsWeylAt g W)

private def row (W : CovariantFour E) (R X : E) : Module.Dual ℝ E :=
  W.toLinearMap ![R,X,R,X] 3

omit [IsManifold I₄ ∞ M] in
private theorem row_eq (W : CovariantFour E) (R X Y : E) :
    row W R X Y = W.eval R X R Y := CovariantFour.eval_slot3 _ _ _ _ _ _

include hw

private theorem row_vanish (R X : E) : row W R X R = 0 := by
  rw [row_eq,hw.exchange_pairs]
  have h := hw.alternating_first R R R X
  linarith only [h]

private theorem mixed_rows (hb : Adapted g T b) (he : R = b 0+b 1) :
    traceContraction (g.toPseudoRiemannianMetric.musical p).symm
      (fun U V => traceContraction (g.toPseudoRiemannianMetric.musical p).symm
        (fun X Y => W.eval R U R X * W.eval R V R Y)) =
    (W.eval R (b 2) R (b 2))^2 + (W.eval R (b 2) R (b 3))^2 +
      ((W.eval R (b 3) R (b 2))^2 + (W.eval R (b 3) R (b 3))^2) := by
  let L := (g.toPseudoRiemannianMetric.musical p).symm
  have h (X Y : E) :
      traceContraction L (fun U V => W.eval R X R U * W.eval R Y R V) =
        W.eval R X R (b 2) * W.eval R Y R (b 2) + W.eval R X R (b 3) * W.eval R Y R (b 3) := by
    simpa only [row_eq] using screen_contraction hb he (row W R X) (row W R Y)
      (row_vanish hw R X) (row_vanish hw R Y)
  have h' (Y : E) :
      traceContraction L (fun U V => W.eval R U R Y * W.eval R V R Y) =
        W.eval R (b 2) R Y ^ 2 + W.eval R (b 3) R Y ^ 2 := by
    rw [show (fun U V => W.eval R U R Y * W.eval R V R Y) =
        (fun U V => W.eval R Y R U * W.eval R Y R V) by
          funext U V; rw [hw.exchange_pairs R U, hw.exchange_pairs R V],
      h Y Y,hw.exchange_pairs R Y R (b 2), hw.exchange_pairs R Y R (b 3)]
    ring
  unfold L at h h'
  simp_rw [h]
  unfold traceContraction at h' ⊢
  simp only [Finset.sum_add_distrib]
  rw [h',h']
  ring

theorem null_square (hb : Adapted g T b) (he : R = b 0+b 1)
    (hn : g.form p R R = 0) :
    belRobinson g W R R R R =
      2*((W.eval R (b 2) R (b 2))^2 + (W.eval R (b 2) R (b 3))^2 +
      ((W.eval R (b 3) R (b 2))^2 + (W.eval R (b 3) R (b 3))^2)) := by
  unfold belRobinson
  simp only [hn,zero_div,zero_mul,sub_zero,add_zero,mixed_rows hw hb he,two_mul]

private theorem test_row (hb : Adapted g T b) (he : R = b 0+b 1)
    (U : E) {Y : E} (hy : g.form p R Y = 0) :
    W.eval R U R Y ^ 2 ≤
      (W.eval R U R (b 2) ^ 2 + W.eval R U R (b 3) ^ 2) * g.form p Y Y := by
  simpa only [row_eq] using screen_cs hb he (row W R U) (row_vanish hw R U) hy

theorem optical_curvature (ht : g.form p T T = -1) (hr : g.form p R R = 0)
    (hu : g.form p T R = -1) {X Y : E} (hx : g.form p R X = 0) (hy : g.form p R Y = 0) :
    W.eval R X R Y ^ 2 ≤ 4*belRobinson g W R T T T * g.form p X X * g.form p Y Y := by
  obtain ⟨b,hb,he⟩ := null_basis ht hr hu
  have hs := null_share hw ht hr hu
  rw [null_square hw hb he hr] at hs
  have h1 := test_row hw hb he Y hx
  rw [hw.exchange_pairs R Y R X,hw.exchange_pairs R Y R (b 2),
    hw.exchange_pairs R Y R (b 3)] at h1
  refine h1.trans ?_
  rw [mul_right_comm (4*belRobinson g W R T T T)]
  apply mul_le_mul_of_nonneg_right _ (perpendicular_nonneg hb he hx)
  have hk := mul_le_mul_of_nonneg_right hs (perpendicular_nonneg hb he hy)
  linarith only [test_row hw hb he (b 2) hy,test_row hw hb he (b 3) hy,hk]

end TruthMines.Results.VacuumOpticalContinuation
