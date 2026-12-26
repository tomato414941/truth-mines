module

public import TruthMines.Results.VacuumOpticalContinuation.Moving
public import TruthMines.Results.VacuumSimilarityRigidity.CollarControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Timelike orientation and normalization with the boosted observer -/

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

namespace Moving
local notation "Z" => axes 1

private theorem exponential {z : ℝ} (h : |z| ≤ 1/8) :
    7/8 ≤ Real.exp z ∧ Real.exp z ≤ 8/7 := by
  rw [abs_le] at h
  constructor
  · linarith only [h.1,Real.add_one_le_exp z]
  · have h0 : 7/8 ≤ Real.exp (-z) := by linarith only [h.2,Real.add_one_le_exp (-z)]
    rw [Real.exp_neg] at h0
    exact (le_inv_comm₀ (Real.exp_pos z) (by norm_num : (0:ℝ) < 7/8)).mpr h0 |>.trans
      (by norm_num)

theorem bounds {x : V} (hx : x ∈ U) :
    7/8 ≤ c x ∧ c x ≤ 8/7 ∧ |s x| ≤ 1/6 ∧ 1/2 ≤ weight x ∧ weight x ≤ 1 := by
  have h0 : (time x)^2 ≤ (1/16:ℝ)^2 := by
    rw [← neg_sq]
    exact pow_le_pow_left₀ (neg_pos.mpr hx.2.1).le (by linarith only [hx.1]) _
  have h1 := hx.2.2
  change (0:ℝ) < level x at h1
  unfold level sqR at h1
  have hx' : ‖x‖ ≤ 1/8 := by nlinarith only [h0,h1]
  have hr : |rapidity x| ≤ 1/8 := by
    rw [rapidity_coord,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x 1).trans hx'
  obtain ⟨ha,hb⟩ := exponential hr
  obtain ⟨hc,hd⟩ := exponential (show |-rapidity x| ≤ 1/8 by rwa [abs_neg])
  unfold c s weight
  rw [Real.cosh_eq,Real.sinh_eq,abs_le,Real.exp_le_one_iff]
  have hh := Real.add_one_le_exp (-(time x+1/16))
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [ha,hb,hc,hd,hx.1,hx.2.1,hh]

/-- The comparison applies to every causal vector, not just to the two
rays selected for the optical tests. -/
theorem frequency {x v : V} (hx : x ∈ U) (hn : η v v ≤ 0) (hf : 0 ≤ time v) :
    time v/2 ≤ -η (O x) v ∧ -η (O x) v ≤ 2*time v := by
  have h : |rapidity v| ≤ 2*time v := by
    rw [rapidity_coord,← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le v 1).trans ?_
    rw [self] at hn
    nlinarith only [hn,hf,sq_nonneg (time v)]
  obtain ⟨hc,hc',hs,_,_⟩ := bounds hx
  have ha := mul_le_mul hs h (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at ha
  change time v/2 ≤ -η (c x • T+s x • Z) v ∧ -η (c x • T+s x • Z) v ≤ 2*time v
  rw [map_add η,add_apply,map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    T_form,← show rapidity = η Z from rfl]
  constructor <;> linarith only [ha.1,ha.2,hf,mul_le_mul_of_nonneg_right hc hf,
    mul_le_mul_of_nonneg_right hc' hf]

end Moving
end Transit

end TruthMines.Results.VacuumOpticalContinuation
