module

public import TruthMines.Results.VacuumOpticalContinuation.Transverse
public import TruthMines.Results.VacuumOpticalContinuation.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Inward slant of the optical panels near the lateral face -/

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

/-- Affine backward distance. The corners slant to the past fast enough
to leave room for both one-sided transverse intervals. -/
def back (σ : ℝ) (z : Param) := σ*(1-z.2.2+8*z.2.1.1+8*z.2.1.2)

def point (q : V) (σ : ℝ) (z : Param) :=
  q - z.1 • T - back σ z • B.ray +
    ((σ*z.2.1.1) • B.v 2 + (σ*z.2.1.2) • B.v 3)

theorem at_time (q : V) (σ : ℝ) (z : Param) :
    time (B.point q σ z) = time q - z.1 - back σ z := by
  simp [point,B.space_time 2 (by decide),B.space_time 3 (by decide)]

theorem radial_point (q : V) (σ : ℝ) (z : Param) :
    radial (B.point q σ z) = radial q - back σ z • B.v 1 +
      ((σ*z.2.1.1) • B.v 2 + (σ*z.2.1.2) • B.v 3) := by
  unfold radial
  rw [B.at_time]
  unfold point ray
  module

private theorem main_radius (hτ : 0 < τ) (hx : ‖radial q‖ < τ)
    (hn : η (radial q) (B.v 1) = 0) {u a : ℝ} (hu : 0 ≤ u)
    (ha : 0 ≤ a) (h1 : 8*a ≤ u) (h2 : 16*a ≤ τ) :
    ‖radial q - u • B.v 1‖ + a < τ + u := by
  have hs := B.space_time 1 (by decide)
  have hz : time (radial q - u • B.v 1) = 0 := by simp [radial_time,hs]
  have he : ‖radial q - u • B.v 1‖^2 = ‖radial q‖^2 + u^2 := by
    have h := self (radial q - u • B.v 1)
    rw [hz,map_sub η,sub_apply,map_sub,map_sub] at h
    simp only [map_smul,smul_apply,smul_eq_mul,symm (B.v 1) (radial q),hn,
      radial_self,radial_sq,B.gram] at h
    norm_num at h
    linarith only [h]
  have hh : 0 < τ+u-a := by linarith only [h1,hτ,ha]
  have hlt : ‖radial q - u • B.v 1‖^2 < (τ+u-a)^2 := by
    linarith only [he,pow_lt_pow_left₀ hx (norm_nonneg _) (by decide : (2:ℕ) ≠ 0),
      mul_le_mul_of_nonneg_right h1 hτ.le,mul_le_mul_of_nonneg_right h2 hu,sq_nonneg a,
      mul_nonneg hu hτ.le]
  exact lt_sub_iff_add_lt.mp (lt_of_pow_lt_pow_left₀ _ hh.le hlt)

theorem panel_radius {d : ℝ} (hτ : 0 < τ) (hd : 0 < d) (hd' : d ≤ 1)
    (hx : ‖radial q‖ < τ*d)
    (hn : η (radial q) (B.v 1) = 0) {z : Param} (hz : z ∈ slab τ d) :
    ‖radial (B.point q (τ/32) z)‖ < τ*d + back (τ/32) z ∧
      0 ≤ back (τ/32) z ∧ back (τ/32) z ≤ τ := by
  obtain ⟨⟨ha,hb⟩,ht⟩ := hz.2
  let σ := τ/32
  have hσ : 0 < σ := by unfold σ;positivity
  have h1 := mul_nonneg hσ.le ha.1
  have h2 := mul_nonneg hσ.le hb.1
  have ha' := mul_le_mul_of_nonneg_left ha.2 hσ.le
  have hb' := mul_le_mul_of_nonneg_left hb.2 hσ.le
  have ht' := mul_le_mul_of_nonneg_left ht.2 hσ.le
  have ht'' := mul_nonneg hσ.le ht.1
  have hlo : 8*(σ*z.2.1.1 + σ*z.2.1.2) ≤ back σ z := by
    unfold back
    linarith only [ht']
  have hu : 0 ≤ back σ z := by linarith only [hlo,h1,h2]
  have hs := mul_le_of_le_one_right hσ.le hd'
  have hv : back σ z ≤ τ := by
    unfold back
    linarith only [ht'',ha',hb',hs,show σ = τ/32 from rfl,hτ]
  refine ⟨?_,hu,hv⟩
  rw [B.radial_point]
  apply lt_of_le_of_lt (norm_add_le _ _)
  have hcap : 16*(σ*z.2.1.1 + σ*z.2.1.2) ≤ τ*d := by
    unfold σ at ha' hb' ⊢
    linarith only [ha',hb']
  have hv' := B.main_radius (mul_pos hτ hd) hx hn hu (add_nonneg h1 h2) hlo hcap
  have hxy : ‖(σ*z.2.1.1) • B.v 2 + (σ*z.2.1.2) • B.v 3‖ ≤ σ*z.2.1.1 + σ*z.2.1.2 := by
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,norm_smul,B.spatial_norm 2 (by decide),B.spatial_norm 3 (by decide),
      Real.norm_of_nonneg h1,Real.norm_of_nonneg h2,mul_one,mul_one]
  linarith only [hxy,hv',hu,hlo]

theorem panel {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hτ : 0 < τ) (hu : τ ≤ 1/8192) (hq : time q = -(τ*d))
    (hx : ‖radial q‖ < τ*d) (hn : η (radial q) (B.v 1) = 0)
    {z : Param} (hz : z ∈ slab τ d) :
    let y := B.point q (τ/32) z
    y ∈ U ∧ cutoff y = 1 := by
  intro y
  have hτ' := mul_pos hτ hd
  have hτ'' := mul_le_of_le_one_right hτ.le hd'
  have ht : time y = -(τ*d) - z.1 - back (τ/32) z := (B.at_time _ _ _).trans (by rw [hq])
  obtain ⟨hr,hb,he⟩ := B.panel_radius hτ hd hd' hx hn hz
  have ht' : -(3*τ) ≤ time y ∧ time y ≤ -(τ*d) := by
    constructor <;> linarith only [ht,hτ'',hz.1.1,hz.1.2,hb,he]
  have h : ‖radial y‖ < -time y := by
    change ‖radial y‖ < τ*d + back (τ/32) z at hr
    linarith only [hr,ht,hz.1.1]
  have h2 := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [neg_sq,← radial_sq] at h2
  refine ⟨⟨by linarith only [ht'.1,hu],by linarith only [ht'.2,hτ'],
    show 0 < level y from div_pos (sub_pos.mpr h2) (by norm_num)⟩,small_cutoff _ ?_⟩
  · have h3 : (time y)^2 ≤ (3/8192:ℝ)^2 := by
      rw [← neg_sq]
      exact pow_le_pow_left₀ (by linarith only [ht'.2,hτ']) (by linarith only [ht'.1,hu]) _
    unfold sqR at h2
    linarith only [h2,h3]

end Frame
end Transit

end TruthMines.Results.VacuumOpticalContinuation
