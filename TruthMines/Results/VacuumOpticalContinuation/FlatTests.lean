module

public import TruthMines.Results.VacuumOpticalContinuation.FlatProbe
public import TruthMines.Results.VacuumOpticalContinuation.Statement.OpticalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Every spatial test is active on the flat cone -/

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

theorem mark {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1/8192)
    {x : Atlas.Space} (hx : ‖x‖ < τ) : Mark (Atlas.event (-τ) x) τ := by
  have hq : time (Atlas.event (-τ) x) = -τ := rfl
  refine ⟨ht,hu,hq,?_⟩
  have hs : ‖radial (Atlas.event (-τ) x)‖^2 = ‖x‖^2 := by
    rw [← radial_sq,sqR,hq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four,Fin.sum_univ_three]
    change ‖-τ‖^2 + ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2 - (-τ)^2 =
      ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2
    rw [Real.norm_eq_abs,sq_abs]
    ring
  nlinarith only [ht,hs,pow_lt_pow_left₀ hx (norm_nonneg x) (by decide : (2:ℕ) ≠ 0)]

private theorem cast_fixed {q y : V} (e : q = y) (X : TangentSpace I₄ q) :
    (e ▸ X : TangentSpace I₄ y) = X := by subst y;rfl

theorem tested {q : V} {τ : ℝ} (h : Mark q τ) : Tests Moving.past observer 1 0 (ratio τ) τ 16 0 q := by
  intro X hx hu
  change η T X = 0 at hx
  change η X X ≤ 1 at hu
  constructor
  · change |τ*η (∂₀ observer q T) X| ≤ 0
    rw [parallel,zero_apply,map_zero,zero_apply,mul_zero,abs_zero]
  obtain ⟨n,ht,hr,hX,hn⟩ := choose_axis q X
  obtain ⟨A,ha⟩ := choose_frame ht hn
  obtain ⟨B,hb⟩ := choose_frame (n := -n) (by simp [ht]) (by simp [hn])
  have ha' : η (radial q) (A.v 1) = 0 := by rw [ha,hr]
  have hb' : η (radial q) (B.v 1) = 0 := by rw [hb,map_neg,hr,neg_zero]
  have ha'' : η A.ray X = 0 := by
    rw [Frame.ray,ha,map_add η,add_apply,hx,symm n X,hX,add_zero]
  have hb'' : η B.ray X = 0 := by
    rw [Frame.ray,hb,map_add η,add_apply,hx,symm (-n) X,map_neg,hX,neg_zero,add_zero]
  let x : V := X
  let γ (u : ℝ) := q + u • x
  have e : γ 0 = q := by simp [γ]
  refine ⟨A.probe h ha' ha'' hu,B.probe h hb' hb'' hu,γ,e,
    fun _ => 16,fun _ => 16,?_,differentiableAt_const _,differentiableAt_const _,
    by norm_num,le_rfl,by norm_num,le_rfl,?_,?_⟩
  · rw [cast_fixed e.symm]
    have hd := ((hasDerivAt_id' (0:ℝ)).smul_const x).const_add q
    rw [one_smul] at hd
    exact hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_iff_hasFDerivAt.mp hd)
  · apply Eventually.of_forall
    intro t
    change τ • T = (16:ℝ) • ((τ/32) • A.ray) + (16:ℝ) • ((τ/32) • B.ray)
    rw [Frame.ray,Frame.ray,ha,hb]
    module
  rw [A.empty_reading,B.empty_reading]
  norm_num

end Transit

end TruthMines.Results.VacuumOpticalContinuation
