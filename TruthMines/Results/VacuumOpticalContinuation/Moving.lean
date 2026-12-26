module

public import TruthMines.Results.VacuumOpticalContinuation.Transverse
public import TruthMines.Results.VacuumOpticalContinuation.Shear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A spatially varying observer and a nonconstant weight -/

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

def rapidity : V →L[ℝ] ℝ := η Z
def c (x : V) := Real.cosh (rapidity x)
def s (x : V) := Real.sinh (rapidity x)
def O : PseudoRiemannianMetric.TangentField I₄ V := fun x => c x • T + s x • Z
def space (x : V) : V := s x • T + c x • Z
def weight (x : V) := Real.exp (-(time x+1/16))

theorem Zt : time Z = 0 := by change axes 1 0 = 0; simp [axis]

theorem rapidity_coord (x : V) : rapidity x = x 1 := by
  change η Z x = _
  rw [form,Zt,basis_single,EuclideanSpace.inner_single_left,map_one,one_mul]
  ring

theorem xi (x : V) : c x ^ 2 - s x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _

theorem smooth : ContMDiff I₄ (I₄).tangent ∞ (T% O) := by
  intro x
  rw [contMDiffAt_section]
  simp only [trivializationAt_model_space_apply,O]
  have h : ContDiff ℝ ∞ (fun x => c x • T + s x • Z) :=
    (rapidity.contDiff.cosh.smul contDiff_const).add (rapidity.contDiff.sinh.smul contDiff_const)
  exact h.contMDiff x

theorem rate (x v : V) : ∂₀ O x v = (rapidity v) • space x := by
  rw [chosenFlat_model_eq_fderiv]
  have h := (rapidity.hasFDerivAt (x := x)).cosh.smul_const T
  have h' := (rapidity.hasFDerivAt (x := x)).sinh.smul_const Z
  change fderiv ℝ (fun x => Real.cosh (rapidity x) • T + Real.sinh (rapidity x) • Z) x v = _
  rw [(h.fun_add h').fderiv]
  change (s x * rapidity v) • T + (c x * rapidity v) • Z = rapidity v • (space x)
  unfold space
  module

theorem weight_smooth : ContDiff ℝ ∞ weight := by unfold weight;fun_prop

theorem d_weight (x v : V) : mvfderiv I₄ weight x v = -(weight x*time v) := by
  have h := (((time.hasFDerivAt (x := x)).add_const (1/16:ℝ)).fun_neg).exp
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ (fun y => Real.exp (-(time y+1/16))) x v = _
  rw [h.fderiv]
  change weight x * (-time v) = _
  ring

theorem ZT : η Z T = 0 := by rw [symm,T_form,Zt,neg_zero]

theorem ZZ : η Z Z = 1 := (frame 0).2 1 1

theorem unit (x : V) : η (O x) (O x) = -1 := by
  change η (c x • T + s x • Z) (c x • T + s x • Z) = _
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,T_form,Zt,ZT,ZZ,time_T]
  linarith only [xi x]

theorem normal (x : V) : η (O x) (space x) = 0 := by
  change η (c x • T + s x • Z) (s x • T + c x • Z) = _
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,T_form,Zt,ZT,ZZ,time_T]
  ring

theorem length (x : V) : η (space x) (space x) = 1 := by
  unfold space
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,T_form,Zt,ZT,ZZ,time_T]
  linarith only [xi x]

end Moving
end Transit

end TruthMines.Results.VacuumOpticalContinuation
