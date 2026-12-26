module

public import TruthMines.Results.VacuumOpticalContinuation.Transverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Affine null slice coordinates and their inverse -/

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

namespace Frame
variable (B : Frame) {q : V} {τ σ : ℝ}

theorem ray_T : η B.ray T = -1 := by rw [symm,T_form,B.ray_time]

theorem ray_two : η B.ray (B.v 2) = 0 := by
  rw [ray,map_add η,add_apply,B.orth 2 (by decide),B.gram]
  norm_num

theorem ray_three : η B.ray (B.v 3) = 0 := by
  rw [ray,map_add η,add_apply,B.orth 3 (by decide),B.gram]
  norm_num

def linear (σ : ℝ) : V →ₗ[ℝ] V where
  toFun x := -(x 0) • T + (σ*(x 1-8*x 2-8*x 3)) • B.ray +
    ((σ*x 2) • B.v 2 + (σ*x 3) • B.v 3)
  map_add' := by intros; simp only [PiLp.add_apply];module
  map_smul' := by intros; simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply];module

theorem linear_eval (σ : ℝ) (x : V) :
    B.linear σ x = -(x 0) • T + (σ*(x 1-8*x 2-8*x 3)) • B.ray +
      ((σ*x 2) • B.v 2 + (σ*x 3) • B.v 3) := rfl

theorem linear_phase (σ : ℝ) (x : V) : η B.ray (B.linear σ x) = x 0 := by
  rw [linear_eval]
  simp only [map_add,map_smul,smul_eq_mul,B.ray_T,B.null,B.ray_two,B.ray_three]
  ring

theorem mono (hσ : 0 < σ) : Function.Injective (B.linear σ) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have h0 := (B.linear_phase σ x).symm
  rw [hx,map_zero] at h0
  have h2 := congrArg (η (B.v 2)) hx
  have h3 := congrArg (η (B.v 3)) hx
  have ht := congrArg time hx
  rw [linear_eval] at h2 h3 ht
  simp only [map_add,map_smul,smul_eq_mul,map_zero,h0,neg_zero,zero_mul,zero_add,
    symm (B.v 2) B.ray,symm (B.v 3) B.ray,B.ray_two,B.ray_three,mul_zero,
    B.gram] at h2 h3
  norm_num [hσ.ne'] at h2 h3
  have h1 : x 1 = 0 := by
    simp [h0,h2,h3,hσ.ne'] at ht
    exact ht
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

def transform (hσ : 0 < σ) : V ≃L[ℝ] V :=
  (LinearEquiv.ofInjectiveEndo _ (B.mono hσ)).toContinuousLinearEquiv

def chartAt (q : V) (hσ : 0 < σ) : OpenPartialHomeomorph V V :=
  ((B.transform hσ).toHomeomorph.trans
    (Homeomorph.addRight (q - σ • B.ray))).symm.toOpenPartialHomeomorph

theorem unpack_at (q : V) (hσ : 0 < σ) (x : V) :
    (B.chartAt q hσ).symm x = B.linear σ x + (q - σ • B.ray) := rfl

theorem chart_smooth (q : V) (hσ : 0 < σ) :
    B.chartAt q hσ ∈ IsManifold.maximalAtlas I₄ ∞ V := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  refine ⟨?_,?_⟩
  · have h : ContDiff ℝ ∞ (fun x : V => (B.transform hσ).symm (x-(q - σ • B.ray))) := by
      fun_prop
    exact h.contMDiff.contMDiffOn
  · have h : ContDiff ℝ ∞ (fun y : V => B.transform hσ y + (q - σ • B.ray)) := by fun_prop
    exact h.contMDiff.contMDiffOn

theorem column (q : V) (hσ : 0 < σ) (x : V) (i : Fin 4) :
    AtlasChart.field (B.chartAt q hσ) (axes i) x = B.linear σ (axes i) := by
  have hp : x ∈ (B.chartAt q hσ).source := mem_univ x
  have h := AtlasChart.push_field _ (B.chart_smooth q hσ) (axes i) hp
  change mvfderiv I₄ (B.chartAt q hσ) x (AtlasChart.field _ (axes i) x) = axes i at h
  have he : HasFDerivAt (B.chartAt q hσ) (B.transform hσ).symm.toContinuousLinearMap x :=
    (B.transform hσ).symm.hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (q - σ • B.ray))
  rw [mvfderiv_eq_fderiv,he.fderiv] at h
  exact (B.transform hσ).symm_apply_eq.mp h

end Frame
end Transit

end TruthMines.Results.VacuumOpticalContinuation
