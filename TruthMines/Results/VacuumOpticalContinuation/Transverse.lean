module

public import TruthMines.Results.VacuumOpticalContinuation.OpticalFrame
public import TruthMines.Results.VacuumSimilarityRigidity.FlatConeZooms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Two transverse null directions at every interior mark -/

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

/-- Pick a unit spatial vector perpendicular both to the spatial displacement
of the mark and to the test vector. No lower bound on either norm is used. -/
theorem choose_axis (q X : V) :
    ∃ n : V, time n = 0 ∧ η (radial q) n = 0 ∧ η X n = 0 ∧ η n n = 1 := by
  let F : V →ₗ[ℝ] ℝ × ℝ × ℝ := time.toLinearMap.prod
    ((η (radial q)).toLinearMap.prod (η X).toLinearMap)
  have hk : F.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [V,Module.finrank_prod])
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have h : (time v,η (radial q) v,η X v) = (0,0,0) := hv
  simp only [Prod.mk.injEq] at h
  refine ⟨‖v‖⁻¹ • v,by simp [h.1],by simp [h.2.1],by simp [h.2.2],?_⟩
  rw [self,map_smul,h.1,smul_zero,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
  norm_num

/-- Adapted orthonormal spatial frame. Index 1 gives the chosen direction. -/
structure Frame where
  v : Fin 4 → V
  zero : v 0 = T
  gram : ∀ i j, η (v i) (v j) = if i = j then (if i = 0 then -1 else 1) else 0

theorem choose_frame {n : V} (ht : time n = 0) (hu : η n n = 1) :
    ∃ B : Frame, B.v 1 = n := by
  have h0 : η T T = -1 := by simp
  have h1 : η T (T+n) = -1 := by rw [map_add,h0,T_form,ht];ring
  have h2 : η (T+n) (T+n) = 0 := by
    rw [map_add η,add_apply,h1,map_add,symm n T,T_form,ht,hu]
    norm_num
  obtain ⟨b,f,e⟩ := null_basis (g := flat) (p := (0:V)) («T» := T) (R := T+n) h0 h2 h1
  refine ⟨⟨fun i => b i,f.1,f.2⟩,?_⟩
  have eq : T+n = (b 0 : V) + (b 1 : V) := e
  rw [f.1] at eq
  exact (add_left_cancel eq).symm

namespace Frame
variable (B : Frame)
def ray := T + B.v 1

theorem orth (i : Fin 4) (hi : i ≠ 0) : η T (B.v i) = 0 := by
  rw [← B.zero,B.gram]
  simp [hi.symm]

theorem space_time (i : Fin 4) (hi : i ≠ 0) : time (B.v i) = 0 := by
  have h := B.orth i hi
  rw [T_form] at h
  exact neg_eq_zero.mp h

theorem spatial_norm (i : Fin 4) (hi : i ≠ 0) : ‖B.v i‖ = 1 := by
  have h := B.gram i i
  rw [self,B.space_time i hi] at h
  simp [hi] at h
  exact h.resolve_right (by linarith only [norm_nonneg (B.v i)])

@[simp] theorem ray_time : time B.ray = 1 := by simp [ray,B.space_time 1 (by decide)]

@[simp] theorem null : η B.ray B.ray = 0 := by
  unfold ray
  rw [map_add η,add_apply,map_add,map_add,symm (B.v 1) T]
  rw [B.orth 1 (by decide),B.gram]
  norm_num

end Frame
end Transit

end TruthMines.Results.VacuumOpticalContinuation
