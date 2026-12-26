module

public import TruthMines.Results.VacuumOpticalContinuation.MovingFrame
public import TruthMines.Results.VacuumOpticalContinuation.Orientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A simultaneous sign and outflow witness in Minkowski space -/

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

theorem cost_formula {x : V} {b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x)}
    (hb : Adapted flat (O x) b) (h1 : b 1 = space x) (A B : STF) :
    power flat ∂₀ O weight x b A B =
      weight x * (c x*STF.size A B - 4*s x*STF.flux A B 0 + 3*c x*STF.stress A B 0 0) := by
  have h (v : V) (j : Fin 3) :
      flat.form x (∂₀ O x v) (b j.succ) =
        rapidity v * (if j = 0 then 1 else 0) := by
    rw [rate]
    change η (rapidity v • space x) (b j.succ) = _
    rw [map_smul,smul_apply,smul_eq_mul,(alignment hb h1 j).1]
  have ht (i : Fin 3) := (alignment hb h1 i).2.1
  have hv (i : Fin 3) := (alignment hb h1 i).2.2
  simp only [power,h,d_weight,ht,hv,rest_speed,rest_time,Fin.sum_univ_three]
  norm_num
  ring

theorem orientation {x : V} (hx : x ∈ U) {v : V} (hf : flat.FutureCausalAt (observer x) v) :
    flat.FutureCausalAt (O x) v := by
  have h : 0 ≤ time v := by
    have h' : η T v ≤ 0 := hf.2
    rwa [T_form,neg_nonpos] at h'
  have hh := (frequency (v := v) hx hf.1 h).1
  exact ⟨hf.1,show η (O x) v ≤ 0 by linarith only [hh,h]⟩

def past : Past flat ∂₀ where
  domain := U
  chart := region.chart
  observer := O
  h := weight
  s := region.s
  φ := cutoff
  chart_ok := region.chart_ok
  domain_open := U_open
  in_chart := region.in_chart
  smooth_T := smooth
  unit := fun x _ => unit x
  smooth_h := weight_smooth.contMDiff.contMDiffOn
  smooth_s := region.smooth_s
  smooth_φ := region.smooth_φ
  h_range := fun x hx => ⟨Real.exp_pos _,(bounds hx).2.2.2.2⟩
  s_pos := region.s_pos
  φ_range := region.φ_range
  base_compact := region.base_compact
  base_in_chart := region.base_in_chart
  truncate := region.truncate
  outflow := by
    intro p hp
    obtain ⟨_,w,_,hw,_,ho,_⟩ := region.control compatible _ hp
    exact ⟨w,orientation hp ho,hw⟩
  sign := by
    intro p hp
    obtain ⟨b,hb,h1⟩ := rest p
    obtain ⟨hc,_,hs,_⟩ := bounds hp
    refine ⟨b,hb,fun A B => ?_⟩
    rw [cost_formula hb h1]
    have hp' : 0 < c p := by linarith only [hc]
    exact mul_nonneg (Real.exp_pos _).le (STF.shear _ _ hp' (by linarith only [hc,hs]))

/-- There is a nonzero null vector of the power quadratic form at every
point, including where the observer acceleration is nonzero. -/
theorem critical (x : V) : ∃ b, Adapted flat (O x) b ∧
    ∃ A B : STF, 0 < STF.size A B ∧ power flat ∂₀ O weight x b A B = 0 := by
  obtain ⟨b,hb,h1⟩ := rest x
  refine ⟨b,hb,⟨2,0,0,-1,0⟩,⟨0,0,0,0,0⟩,?_⟩
  rw [cost_formula hb h1]
  norm_num [STF.stress,STF.size,STF.gram,STF.flux,STF.val,Fin.sum_univ_three]
  right
  ring

end Moving
end Transit

end TruthMines.Results.VacuumOpticalContinuation
