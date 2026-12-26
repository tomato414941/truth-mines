module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.OpticalTest
public import TruthMines.Results.VacuumOpticalContinuation.ClockTransfer
public import TruthMines.Results.VacuumSimilarityRigidity.FlatConeZooms
public import TruthMines.VacuumShrinkingEndContinuation.ModelChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # The flat chart as an actual maximal development window -/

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

open TruthMines.VacuumShrinkingEndContinuation

def model := Atlas.present minkowskiDevelopment4

theorem flat_matrix : Atlas.form model minkowskiWindowMap4 = minkowskiMetric4 := by
  funext q
  have he : Classical.choose (model.covers (minkowskiWindowMap4 q)) =
      OpenPartialHomeomorph.refl V :=
    mem_singleton_iff.mp (Classical.choose_spec (model.covers (minkowskiWindowMap4 q))).1
  have h (a i : Fin 4) : Atlas.dx i (fun y => minkowskiWindowMap4 y a) q =
      if a = i then 1 else 0 := by
    have f : HasFDerivAt (fun y => minkowskiWindowMap4 y a)
        (EuclideanSpace.proj a : V →L[ℝ] ℝ) q :=
      ((EuclideanSpace.proj a : V →L[ℝ] ℝ).hasFDerivAt).add_const ((mkSpacetimePt4 2 0) a)
    unfold Atlas.dx Coordinate.partialAlong
    rw [f.fderiv]
    change (EuclideanSpace.single i (1:ℝ) : V) a = _
    rw [← basis_single]
    exact axis i a
  ext i j
  unfold Atlas.form
  rw [he]
  change (∑ a, ∑ b, diagonalTimeMetric4 minkowskiScale4 (minkowskiWindowMap4 q) a b *
    Atlas.dx i (fun y => minkowskiWindowMap4 y a) q *
    Atlas.dx j (fun y => minkowskiWindowMap4 y b) q) = _
  simp [h,diagonalTimeMetric4,minkowskiScale4,minkowskiMetric4]

theorem space_shift (q : V) : Atlas.shift (minkowskiMetric4 q) = 0 := by
  have h : (fun i : Fin 3 => minkowskiMetric4 q 0 i.succ) = 0 := by
    ext i
    simp [minkowskiMetric4,Ne.symm (Fin.succ_ne_zero i)]
  rw [Atlas.shift,h,Matrix.mulVec_zero]
  rfl

theorem space_lapse (q : V) : Atlas.lapse (minkowskiMetric4 q) = 1 := by
  rw [Atlas.lapse,Atlas.lapseSq,space_shift]
  simp [minkowskiMetric4]

theorem at_basis (q : V) (i : Fin 4) : coordinate (OpenPartialHomeomorph.refl V) i q = axes i := by
  have he : OpenPartialHomeomorph.refl V ∈ IsManifold.maximalAtlas I₄ ∞ V :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas V (0:V))
  have h := AtlasChart.push_field _ he (EuclideanSpace.single i 1) (mem_univ q)
  change mfderiv I₄ I₄ id q (coordinate (OpenPartialHomeomorph.refl V) i q) = _ at h
  rw [mfderiv_id] at h
  rw [basis_single]
  exact h

def clock : Clock flat (Atlas.form model minkowskiWindowMap4) where
  e := OpenPartialHomeomorph.refl V
  N := observer
  atlas := IsManifold.subset_maximalAtlas (chart_mem_atlas V (0:V))
  smooth := region.smooth_T.contMDiffOn
  gram := by
    intro p _ i j
    rw [flat_matrix,at_basis,at_basis]
    exact (frame p).2 i j
  components := by
    intro p _
    rw [flat_matrix]
    simp [Atlas.normal,space_lapse,space_shift,at_basis,observer]
  unit := fun p _ => (T_form T).trans (by simp)
  lower := by
    intro p _ i
    rw [flat_matrix,at_basis,space_lapse]
    change η T (axes i) = _
    have eq : time (axes i) = if (0:Fin 4) = i then 1 else 0 := axis _ _
    rw [T_form,eq]
    by_cases h : i = 0 <;> simp [h,Ne.symm]

end Transit

end TruthMines.Results.VacuumOpticalContinuation
