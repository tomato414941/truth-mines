module

public import TruthMines.Core.LinearAlgebra.PlaneRotations.CircleDensity
public import TruthMines.Core.LinearAlgebra.PlaneRotations.Generation
public import TruthMines.Core.MeasureTheory.OrthogonalHaar
public import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense generation of the real special orthogonal group

An infinite-order circle element, placed in all coordinate planes,
generates a dense subgroup of SO(n) in every finite dimension. Both
the generated subgroup and its topological closure live in the genuine
native special orthogonal group.
-/

@[expose] public section

noncomputable section

open Matrix Metric Topology

namespace TruthMines.Core.LinearAlgebra.PlaneRotations

abbrev SO (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℝ

/-- The inclusion of the special orthogonal group into O(n). -/
def soInclusion (n : ℕ) : SO n →* TruthMines.Core.OrthogonalHaar.Orth n where
  toFun A := ⟨A.val, (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The actual SO(n) inherits the topological group structure of O(n). -/
instance instIsTopologicalGroupSO (n : ℕ) : IsTopologicalGroup (SO n) := by
  apply Topology.IsInducing.isTopologicalGroup (soInclusion n)
  apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
  exact Topology.IsInducing.subtypeVal

variable {n : ℕ}

/-- The standard circle embedded in an actual coordinate plane of SO(n). -/
def circlePlaneHom (i j : Fin n) (h : i ≠ j) : Circle →* SO n where
  toFun z := ⟨planeRotation i j (z : ℂ).re (z : ℂ).im, by
    apply planeRotation_mem_SO h
    have hc : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, z.norm_coe]
      norm_num
    simpa [Complex.normSq_apply, pow_two] using hc⟩
  map_one' := by
    apply Subtype.ext
    simpa using planeRotation_one_zero h
  map_mul' x y := by
    apply Subtype.ext
    change planeRotation i j ((x*y : Circle) : ℂ).re ((x*y : Circle) : ℂ).im =
      planeRotation i j (x : ℂ).re (x : ℂ).im *
        planeRotation i j (y : ℂ).re (y : ℂ).im
    simp only [Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    rw [planeRotation_mul h]
    congr 1; ring

theorem continuous_circlePlaneHom (i j : Fin n) (h : i ≠ j) :
    Continuous (circlePlaneHom i j h) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Circle ↦ planeRotation i j (z : ℂ).re (z : ℂ).im)
  apply continuous_pi
  intro r
  apply continuous_pi
  intro k
  simp only [planeRotation]
  split_ifs <;> fun_prop

/-- The coordinate plane circles together generate every element of SO(n). -/
theorem subgroup_eq_top_of_circlePlanes (H : Subgroup (SO n))
    (hH : ∀ i j : Fin n, ∀ h : i ≠ j, ∀ z : Circle, circlePlaneHom i j h z ∈ H) :
    H = ⊤ := by
  apply top_unique
  intro A _
  let S : Submonoid (Matrix (Fin n) (Fin n) ℝ) :=
    H.toSubmonoid.map (Matrix.specialOrthogonalGroup (Fin n) ℝ).subtype
  have hS (i j : Fin n) (h : i ≠ j) (c s : ℝ) (hcs : c^2+s^2=1) :
      planeRotation i j c s ∈ S := by
    let w : ℂ := ⟨c,s⟩
    have hs : Complex.normSq w = 1 := by simpa [w, Complex.normSq_apply, pow_two] using hcs
    rw [Complex.normSq_eq_norm_sq] at hs
    have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    let z : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    exact ⟨circlePlaneHom i j h z, hH i j h z, rfl⟩
  obtain ⟨B, hB, he⟩ := SO_le_of_planeRotations S hS A.val A.property
  have hBA : B = A := Subtype.ext he
  exact hBA ▸ hB

/-- Copies of one circle element in every coordinate plane. The inverse
need not be added separately, as the generated object is a subgroup. -/
def planeGenerators (z : Circle) : Set (SO n) :=
  {A | ∃ i j : Fin n, ∃ h : i ≠ j, A = circlePlaneHom i j h z}

def generatedPlaneGroup (z : Circle) : Subgroup (SO n) :=
  Subgroup.closure (planeGenerators z)

theorem generatedPlaneGroup_topologicalClosure (z : Circle)
    (hz : ∀ k : ℕ, 0 < k → z^k ≠ 1) :
    (generatedPlaneGroup (n := n) z).topologicalClosure = ⊤ := by
  apply subgroup_eq_top_of_circlePlanes
  intro i j h w
  let C : Set Circle := (circlePlaneHom i j h) ⁻¹'
    ((generatedPlaneGroup (n := n) z).topologicalClosure : Set (SO n))
  have hC : IsClosed C :=
    (Subgroup.isClosed_topologicalClosure _).preimage (continuous_circlePlaneHom i j h)
  have hgen : circlePlaneHom i j h z ∈ generatedPlaneGroup z :=
    Subgroup.subset_closure ⟨i,j,h,rfl⟩
  have hsub : Set.range (fun k : ℤ ↦ z^k) ⊆ C := by
    rintro _ ⟨k,rfl⟩
    apply Subgroup.le_topologicalClosure
    rw [map_zpow]
    exact Subgroup.zpow_mem _ hgen k
  exact (hC.closure_subset_iff.mpr hsub) ((denseRange_circle_zpow_of_infinite_order z hz) w)

/-- The same conclusion in the topology of the actual native group. -/
theorem dense_generatedPlaneGroup (z : Circle)
    (hz : ∀ k : ℕ, 0 < k → z^k ≠ 1) :
    Dense (generatedPlaneGroup (n := n) z : Set (SO n)) := by
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe,
    generatedPlaneGroup_topologicalClosure z hz, Subgroup.coe_top]

/-- Equality of a continuous observable on the dense generating words
extends to every rotation. -/
theorem continuous_eq_of_generatedPlaneGroup {X : Type*}
    [TopologicalSpace X] [T2Space X] (z : Circle)
    (hz : ∀ k : ℕ, 0 < k → z^k ≠ 1)
    (f : SO n → X) (hf : Continuous f) (x : X)
    (h : ∀ A ∈ generatedPlaneGroup z, f A = x) : ∀ A, f A = x := by
  have hc : IsClosed {A | f A = x} := isClosed_eq hf continuous_const
  exact fun A ↦ (hc.closure_subset_iff.mpr h) (dense_generatedPlaneGroup z hz A)

end TruthMines.Core.LinearAlgebra.PlaneRotations

end
