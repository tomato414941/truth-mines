module

public import TruthMines.Results.VacuumOpticalContinuation.OpticalFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contraction and Cauchy–Schwarz on the optical screen -/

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

private theorem rest_components (hb : Adapted g T b) (hr : R = b 0 + b 1)
    {Y : E} (hy : g.form p R Y = 0) :
    ∃ a u v : ℝ, Y = a • R + u • b 2 + v • b 3 ∧ g.form p Y Y = u^2+v^2 := by
  have ey := b.sum_repr Y
  rw [Fin.sum_univ_four] at ey
  have y0 : b.repr Y 0 = b.repr Y 1 := by
    have e := congrArg (g.form p R) ey
    rw [hy,hr] at e
    simp only [map_add,add_apply,map_smul,smul_eq_mul,hb.2] at e
    norm_num at e
    linarith only [e]
  rw [y0] at ey
  refine ⟨b.repr Y 1,b.repr Y 2,b.repr Y 3,?_,?_⟩
  · rw [hr,smul_add]
    exact ey.symm
  have e := congrArg (fun y => g.form p y y) ey
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hb.2] at e
  norm_num at e
  linarith only [e]

theorem perpendicular_nonneg (hb : Adapted g T b) (hr : R = b 0 + b 1)
    {Y : E} (hy : g.form p R Y = 0) : 0 ≤ g.form p Y Y := by
  obtain ⟨_,_,_,-,eq⟩ := rest_components hb hr hy
  rw [eq]
  positivity

theorem screen_cs (hb : Adapted g T b) (hr : R = b 0+b 1)
    (L : Module.Dual ℝ E) (hl : L R = 0) {Y : E} (hy : g.form p R Y = 0) :
    L Y ^ 2 ≤ ((L (b 2))^2+(L (b 3))^2)*g.form p Y Y := by
  obtain ⟨a,u,v,e,eq⟩ := rest_components hb hr hy
  rw [eq,e]
  simp only [map_add,map_smul,smul_eq_mul,hl,mul_zero,zero_add]
  linarith only [sq_nonneg (v*L (b 2)-u*L (b 3))]

theorem screen_inner (hb : Adapted g T b) (hr : R = b 0+b 1)
    {X Y : E} (hx : g.form p R X = 0) (hy : g.form p R Y = 0) :
    (g.form p X Y)^2 ≤ g.form p X X * g.form p Y Y := by
  obtain ⟨a,u,v,e,eq⟩ := rest_components hb hr hx
  have h := screen_cs hb hr (g.form p X).toLinearMap
    (show g.form p X R = 0 by rw [g.symmetric,hx]) hy
  have h0 : (g.form p X (b 2))^2 + (g.form p X (b 3))^2 = g.form p X X := by
    rw [eq,e,hr]
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hb.2]
    norm_num
  rw [← h0]
  exact h

theorem screen_contraction (hb : Adapted g T b) (hr : R = b 0+b 1)
    (L K : Module.Dual ℝ E) (hl : L R = 0) (hk : K R = 0) :
    traceContraction (g.toPseudoRiemannianMetric.musical p).symm
      (fun X Y => L X * K Y) = L (b 2)*K (b 2) + L (b 3)*K (b 3) := by
  let A : Module.Dual ℝ E →ₗ[ℝ] E := (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap
  have he (i : Fin 4) : A (b.coord i) = BelRobinson.weight i • b i :=
    BelRobinson.metric_raise_coord g b hb.2 i
  change traceContraction A _ = _
  rw [TraceContraction.trace_contraction_product b A L K]
  simp only [he,map_smul,smul_eq_mul,Fin.sum_univ_four, BelRobinson.weight]
  norm_num
  rw [hr,map_add] at hl hk
  rw [eq_neg_of_add_eq_zero_left hl,eq_neg_of_add_eq_zero_left hk]
  ring

end TruthMines.Results.VacuumOpticalContinuation
