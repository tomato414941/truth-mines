module

public import TruthMines.Results.VacuumOpticalContinuation.Beta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tidal curvature for variations not tangent to the light sheet -/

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
variable {T R : TangentSpace I₄ p} {b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)}
  {W : CovariantFour (TangentSpace I₄ p)} (hw : IsWeylAt g W)

include hw in
private theorem mixed_row (hb : Adapted g T b) (he : R = b 0+b 1)
    {Z : E} (hz : g.form p R Z = 0) :
    W.eval R T R Z ^ 2 ≤ belRobinson g W R T T T * g.form p Z Z := by
  let L := W.toLinearMap ![R,T,R,T] 3
  have hl : L R = 0 := by
    unfold L
    rw [CovariantFour.eval_slot3,hw.exchange_pairs]
    linarith only [hw.alternating_first R R R T]
  have hc := screen_cs hb he L hl hz
  unfold L at hc
  simp only [CovariantFour.eval_slot3] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (Polar.mixed_squares hw hb he)
    (perpendicular_nonneg hb he hz))

include hw in
/-- The transverse norm on the input is the squared length of its screen
part plus the squared change of phase at unit frequency. -/
theorem variation_bound (ht : g.form p T T = -1) (hr : g.form p R R = 0)
    (hu : g.form p T R = -1) (Y : E) {Z : E}
    (hz : g.form p R Z = 0) (hz' : g.form p Z Z ≤ 1) :
    W.eval R Y R Z ^ 2 ≤
      8*(g.form p Y Y + 2*g.form p R Y*g.form p T Y)*belRobinson g W R T T T := by
  let a := g.form p R Y
  let V' := Y + a • T
  have hp : g.form p R V' = 0 := by
    unfold V'
    rw [map_add,map_smul,smul_eq_mul,g.symmetric p R T,hu]
    unfold a
    ring
  obtain ⟨b,hb,he⟩ := null_basis ht hr hu
  have hv := perpendicular_nonneg hb he hp
  have hq := Polar.mixed_squares hw hb he
  have hq' : 0 ≤ belRobinson g W R T T T := le_trans (by positivity) hq
  let L := W.toLinearMap ![R,T,R,Z] 1
  have h0 : L V' = L Y + a * L T := by rw [show V' = Y+a • T from rfl,map_add,map_smul,smul_eq_mul]
  unfold L at h0
  simp only [CovariantFour.eval_slot1] at h0
  have hf := optical_curvature hw ht hr hu hp hz
  rw [h0] at hf
  have h1 := hf.trans (mul_le_of_le_one_right (by positivity) hz')
  have h2 := (mixed_row hw hb he hz).trans (mul_le_of_le_one_right hq' hz')
  have hi : g.form p V' V' + a^2 = g.form p Y Y + 2*a*g.form p T Y := by
    unfold V'
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,ht,g.symmetric p Y T]
    ring
  change _ ≤ 8*(g.form p Y Y+2*a*g.form p T Y)*_
  rw [← hi]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg a),
    sq_nonneg (W.eval R Y R Z+2*a*W.eval R T R Z),mul_nonneg (sq_nonneg a) hq']


end TruthMines.Results.VacuumOpticalContinuation
