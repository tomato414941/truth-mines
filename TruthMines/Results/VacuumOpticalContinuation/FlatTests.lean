module

public import TruthMines.Results.VacuumOpticalContinuation.FlatProbe
public import TruthMines.Results.VacuumOpticalContinuation.Statement.OpticalTest
public import TruthMines.Results.VacuumOpticalContinuation.FlatClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # All twelve long null tests at every late mark -/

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
namespace Transit
open ConeExample AtlasConnection
open scoped RealInnerProductSpace
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0

open TruthMines.Results.VacuumCharacteristicRigidity (Moves)

theorem mark {τ d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 < τ) (hu : τ ≤ 1/8192)
    {x : Atlas.Space} (hx : ‖x‖ < τ*d) : Mark (Atlas.event (-(τ*d)) x) τ d := by
  have hq : time (Atlas.event (-(τ*d)) x) = -(τ*d) := rfl
  refine ⟨hd,hd',ht,hu,hq,?_⟩
  have hs : ‖radial (Atlas.event (-(τ*d)) x)‖^2 = ‖x‖^2 := by
    rw [← radial_sq,sqR,hq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four,Fin.sum_univ_three]
    change ‖-(τ*d)‖^2 + ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2 - (-(τ*d))^2 =
      ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2
    rw [Real.norm_eq_abs,sq_abs]
    ring
  nlinarith only [mul_pos ht hd,hs,pow_lt_pow_left₀ hx (norm_nonneg x) (by decide : (2:ℕ) ≠ 0)]

private theorem cast_fixed {q y : V} (e : q = y) (X : TangentSpace I₄ q) :
    (e ▸ X : TangentSpace I₄ y) = X := by subst y;rfl

open Matrix

private theorem coordinate_frame (q : V) (i : Atlas.Idx) :
    clock.axis 1 q i = axes i := by
  change (∑ a : Atlas.Idx, (1 : Atlas.Mat) a i •
    coordinate (OpenPartialHomeomorph.refl V) a q) = _
  simp [Matrix.one_apply,at_basis]

theorem tested {q : V} {τ d : ℝ} (h : Mark q τ d) :
    Tests Moving.past clock d 0 (ratio τ) (τ*d) (32*d) q := by
  refine ⟨1,?_,?_,?_⟩
  · intro i
    rw [congrFun flat_matrix (clock.e q)]
    simp [Matrix.one_apply,Atlas.normal,space_lapse,space_shift]
  · rw [congrFun flat_matrix (clock.e q),transpose_one,one_mul,mul_one]
    rfl
  intro i j hj
  rw [coordinate_frame,coordinate_frame]
  let X : V := axes j
  have hx : η T X = 0 := by rw [show X = axes j from rfl,axis_gram];simp [Ne.symm hj]
  have hu : η X X ≤ 1 := by rw [show X = axes j from rfl,axis_gram];simp [hj]
  have hy : |η (axes i) X| ≤ 2 := by
    rw [show X = axes j from rfl,axis_gram]
    split_ifs <;> norm_num
  obtain ⟨n,ht,hr,hX,hn⟩ := choose_axis q X
  obtain ⟨A,ha⟩ := choose_frame ht hn
  obtain ⟨B,hb⟩ := choose_frame (n := -n) (by simp [ht]) (by simp [hn])
  have ha' : η (radial q) (A.v 1) = 0 := by rw [ha,hr]
  have hb' : η (radial q) (B.v 1) = 0 := by rw [hb,map_neg,hr,neg_zero]
  have ha'' : η A.ray X = 0 := by
    rw [Frame.ray,ha,map_add η,_root_.add_apply,hx,symm n X,hX,add_zero]
  have hb'' : η B.ray X = 0 := by
    rw [Frame.ray,hb,map_add η,_root_.add_apply,hx,symm (-n) X,map_neg,hX,neg_zero,add_zero]
  let x : V := axes i
  let γ (u : ℝ) := q + u • x
  have e : γ 0 = q := by simp [γ]
  have hd := h.width_pos
  refine ⟨A.probe h ha' ha'' hu i hy,B.probe h hb' hb'' hu i hy,γ,e,
    fun _ => 16*d,fun _ => 16*d,?_,differentiableAt_const _,differentiableAt_const _,
    by positivity,by positivity,by linarith,?_⟩
  · rw [cast_fixed e.symm]
    have hd' := ((hasDerivAt_id' (0:ℝ)).smul_const x).const_add q
    rw [one_smul] at hd'
    exact hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_iff_hasFDerivAt.mp hd')
  · apply Eventually.of_forall
    intro t
    change (τ*d) • T = (16*d) • ((τ/32) • A.ray) + (16*d) • ((τ/32) • B.ray)
    rw [Frame.ray,Frame.ray,ha,hb]
    module

end Transit

end TruthMines.Results.VacuumOpticalContinuation
