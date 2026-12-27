module

public import TruthMines.Results.VacuumOpticalContinuation.FlatSheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Estimating the transverse input norm in the moving frame -/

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

theorem axis_gram (i j : Fin 4) :
    η (axes i) (axes j) = if i = j then (if i = 0 then -1 else 1) else 0 :=
  (frame 0).2 i j

private theorem axis_small (x : V) (hx : η x x ≤ 0) (ht : |time x| ≤ 5/4)
    (i : Fin 4) : |η x (axes i)| ≤ 2 := by
  by_cases h : i = 0
  · rw [h,symm,T_form,abs_neg]
    linarith
  have ht' : time (axes i) = 0 := by change axes i 0 = 0;simp [axis,Ne.symm h]
  rw [symm,form,ht',mul_zero,zero_mul,sub_zero,basis_single,
    EuclideanSpace.inner_single_left,map_one,one_mul,← Real.norm_eq_abs]
  apply le_trans (PiLp.norm_apply_le x i)
  rw [self] at hx
  have h0 := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at h0
  nlinarith only [hx,h0]

namespace Frame

theorem input_size (B : Frame) {x : V} (hx : x ∈ U) (i : Fin 4)
    {a : ℝ} (ha : 1/2 ≤ a) :
    η (axes i) (axes i) + 2*η (a⁻¹ • B.ray) (axes i)*η (Moving.O x) (axes i) ≤ 17 := by
  have h1 := axis_small B.ray B.null.le (by rw [B.ray_time];norm_num) i
  have h2 := axis_small (Moving.O x) ((Moving.unit x).trans_le (by norm_num)) (by
    obtain ⟨h,h',_⟩ := Moving.bounds hx
    rw [Moving.rest_time,abs_le]
    constructor <;> linarith only [h,h']) i
  have ha' : 0 < a := by linarith
  have h3 : |η (a⁻¹ • B.ray) (axes i)| ≤ 4 := by
    rw [map_smul,smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ha'),
      inv_mul_le_iff₀ ha']
    linarith only [h1,ha]
  have h4 := mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at h4
  have h5 : η (axes i) (axes i) ≤ 1 := by rw [axis_gram];split_ifs <;> norm_num
  linarith only [h4.2,h5]

theorem scale_bound {a τ k : ℝ} (ha : 0 < a) (ha' : a ≤ 2) (hk : k ≤ 17) :
    (τ/32*a)^4*k ≤ (τ/8)^4*a := by
  have h3 := pow_le_pow_left₀ ha.le ha' 3
  have h4 := mul_le_mul_of_nonneg_right h3 ha.le
  have h5 : a^4*k ≤ 256*a := by
    linarith only [mul_le_mul_of_nonneg_left hk (pow_nonneg ha.le 4),h4,ha]
  linarith only [mul_le_mul_of_nonneg_left h5 (show 0 ≤ τ^4 by positivity)]

end Frame
end Transit

end TruthMines.Results.VacuumOpticalContinuation
