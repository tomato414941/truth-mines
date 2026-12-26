module

public import TruthMines.Results.VacuumOpticalContinuation.WorkTable
public import TruthMines.Results.VacuumOpticalContinuation.Coframe
import Mathlib.Tactic.Ring

/-! # Compressing the three current rates to the spatial stress -/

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

variable {g : LorentzianMetric I₄ M} {p : M}
local notation "E" => TangentSpace I₄ p
variable {T : TangentSpace I₄ p} {b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)}
    {W : CovariantFour (TangentSpace I₄ p)} (hw : IsWeylAt g W) (hb : Adapted g T b)

open BelRobinson
variable {A B : STF} (h : entries W b = expand (pair A B))

include hb h in
theorem lookup (i j k l : Fin 4) :
    belRobinson g W (b i) (b j) (b k) (b l) = Q A B i j k l := by
  have he : (fun a => (g.toPseudoRiemannianMetric.musical p).symm (b.coord a)) =
      fun a => weight a • b a := funext (metric_raise_coord g b hb.2)
  have hq (x y) : g.form p (b x) (b y) = PolarizedMaxwell.gramEntry weight x y := hb.2 x y
  rw [eq_inFrame g W b,he,BelRobinson.inFrame,hq,hq,PolarizedMaxwell.signed_polynomial]
  unfold Q
  rw [← h]
  rfl

local notation "F" => rows (asFour g W) T

include hb h in
private theorem rate (i j : Fin 4) : F (b i) (b j) =
    Q A B i j 0 0 + Q A B i 0 j 0 + Q A B i 0 j 0 := by
  rw [rows_apply,asFour_eval,asFour_eval,asFour_eval,← hb.1,
    lookup hb h,lookup hb h,lookup hb h,exchange]

include hb h in
theorem motion (j : Fin 3) : F T (b j.succ) = 3 * STF.flux A B j := by
  rw [show F T (b j.succ) = F (b 0) (b j.succ) by rw [hb.1],rate hb h,left,right]
  ring

include hb h in
theorem traction (i j : Fin 3) :
    F (b i.succ) (b j.succ) = 3 * STF.stress A B i j := by
  rw [rate hb h,first_stress,second_stress]
  ring

include hb in
theorem frame_coord (X : E) (i : Fin 4) :
    b.coord i X = weight i * g.form p X (b i) := by
  have h' := (g.toPseudoRiemannianMetric.musical p).apply_symm_apply (b.coord i)
  rw [metric_raise_coord g b hb.2] at h'
  rw [← h']
  change g.form p (weight i • b i) X = _
  rw [map_smul,smul_apply,smul_eq_mul,g.symmetric p (b i)]

include hb in
theorem expand_vector (X : E) :
    X = (-g.form p X T) • T +
      ∑ j : Fin 3, g.form p X (b j.succ) • b j.succ := by
  have hc (i : Fin 4) : b.repr X i = weight i * g.form p X (b i) := frame_coord hb X i
  have e := b.sum_repr X
  rw [Fin.sum_univ_succ] at e
  simpa [hc,weight,hb.1] using e.symm

include hb in
theorem at_spatial (X : E) (hx : g.form p X T = 0) (Y : E) :
    F Y X = ∑ j : Fin 3, g.form p X (b j.succ) * F Y (b j.succ) := by
  have e := expand_vector hb X
  rw [hx,neg_zero,zero_smul,zero_add] at e
  exact (congrArg (F Y) e).trans (by simp only [map_sum,map_smul,smul_eq_mul])

end Polar

end TruthMines.Results.VacuumOpticalContinuation
