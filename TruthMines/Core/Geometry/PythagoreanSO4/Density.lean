module

public import TruthMines.Core.Geometry.PythagoreanSO4.CircleDensity
public import TruthMines.Core.Geometry.PythagoreanSO4.Generation
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dense generation of SO(4) by rational 3-4-5 rotations

Integer powers of the exact rational lattice rotation are dense in
each actual coordinate-plane circle. Givens factorization then gives
the complete special orthogonal group as the closure of the generated
matrix monoid (including the inverse generators).
-/

@[expose] public section

noncomputable section

open Matrix Metric Topology

namespace TruthMines.Core.Geometry.PythagoreanSO4

/-- The coordinate-plane circle as a monoid of real matrices. -/
def circlePlaneHom (i j : Fin 4) (h : i ≠ j) :
    Circle →* Matrix (Fin 4) (Fin 4) ℝ where
  toFun z := planeRotation i j (z : ℂ).re (z : ℂ).im
  map_one' := by simpa using planeRotation_one_zero h
  map_mul' x y := by
    simp only [Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    rw [planeRotation_mul h]
    congr 1; ring

theorem continuous_circlePlaneHom (i j : Fin 4) (h : i ≠ j) :
    Continuous (circlePlaneHom i j h) := by
  change Continuous (fun z : Circle ↦ planeRotation i j (z : ℂ).re (z : ℂ).im)
  apply continuous_pi
  intro r
  apply continuous_pi
  intro k
  simp only [planeRotation]
  split_ifs <;> fun_prop

/-- The exact rational 3-4-5 plane rotations and their inverses in every
ordered pair of distinct lattice coordinates. -/
def rationalPlaneGenerators : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {A | ∃ i j : Fin 4, i ≠ j ∧
    (A = planeRotation i j (3/5) (4/5) ∨ A = planeRotation i j (3/5) (-(4/5)))}

def rationalPlaneMonoid : Submonoid (Matrix (Fin 4) (Fin 4) ℝ) :=
  Submonoid.closure rationalPlaneGenerators

theorem rationalPlaneMonoid_le_SO4 :
    rationalPlaneMonoid ≤ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  apply Submonoid.closure_le.mpr
  rintro A ⟨i, j, hij, rfl | rfl⟩ <;>
    exact planeRotation_mem_SO hij (by norm_num)

private theorem circlePlane_pythagorean_mem {i j : Fin 4} (h : i ≠ j) :
    circlePlaneHom i j h pythagoreanCircle ∈ rationalPlaneMonoid := by
  apply Submonoid.subset_closure
  exact ⟨i, j, h, Or.inl (by simp [circlePlaneHom, pythagoreanCircle_re,
    pythagoreanCircle_im])⟩

private theorem circlePlane_pythagorean_inv_mem {i j : Fin 4} (h : i ≠ j) :
    circlePlaneHom i j h pythagoreanCircle⁻¹ ∈ rationalPlaneMonoid := by
  apply Submonoid.subset_closure
  exact ⟨i, j, h, Or.inr (by simp [circlePlaneHom, pythagoreanCircle_re,
    pythagoreanCircle_im])⟩

private theorem circlePlane_zpow_mem {i j : Fin 4} (h : i ≠ j) (n : ℤ) :
    circlePlaneHom i j h (pythagoreanCircle ^ n) ∈ rationalPlaneMonoid := by
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, map_pow]
    exact rationalPlaneMonoid.pow_mem (circlePlane_pythagorean_mem h) n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, map_pow]
    exact rationalPlaneMonoid.pow_mem (circlePlane_pythagorean_inv_mem h) (n+1)

/-- Every actual plane circle lies in the topological closure of the
generated rational matrices. -/
theorem circlePlane_mem_closure {i j : Fin 4} (h : i ≠ j) (z : Circle) :
    circlePlaneHom i j h z ∈ rationalPlaneMonoid.topologicalClosure := by
  let C : Set Circle :=
    (circlePlaneHom i j h) ⁻¹'
      (rationalPlaneMonoid.topologicalClosure : Set (Matrix (Fin 4) (Fin 4) ℝ))
  have hC : IsClosed C :=
    (Submonoid.isClosed_topologicalClosure rationalPlaneMonoid).preimage
      (continuous_circlePlaneHom i j h)
  have hsub : Set.range (fun n : ℤ ↦ pythagoreanCircle ^ n) ⊆ C := by
    rintro _ ⟨n, rfl⟩
    exact rationalPlaneMonoid.le_topologicalClosure (circlePlane_zpow_mem h n)
  exact (hC.closure_subset_iff.mpr hsub)
    (denseRange_pythagoreanCircle_zpow z)

/-- The full unit circle of ordinary real Givens coefficients lies in
the same closure, not just a coefficient-level approximation. -/
theorem planeRotation_mem_rationalClosure {i j : Fin 4} (h : i ≠ j) {c s : ℝ}
    (hcs : c^2+s^2=1) :
    planeRotation i j c s ∈ rationalPlaneMonoid.topologicalClosure := by
  let w : ℂ := ⟨c,s⟩
  have hs : Complex.normSq w = 1 := by simpa [w, Complex.normSq_apply, pow_two] using hcs
  rw [Complex.normSq_eq_norm_sq] at hs
  have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  let z : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
  exact circlePlane_mem_closure h z

theorem isClosed_specialOrthogonalGroup4 :
    IsClosed (Matrix.specialOrthogonalGroup (Fin 4) ℝ : Set (Matrix (Fin 4) (Fin 4) ℝ)) := by
  have hO : IsClosed {A : Matrix (Fin 4) (Fin 4) ℝ | A * Aᵀ = 1} :=
    isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const
  have hD : IsClosed {A : Matrix (Fin 4) (Fin 4) ℝ | A.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  convert hO.inter hD using 1
  ext A
  simp [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]

/-- The actual closure of the real matrices generated by the exact
rational Pythagorean plane rotations is the full native SO(4). -/
theorem rationalPlaneMonoid_topologicalClosure :
    rationalPlaneMonoid.topologicalClosure = Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  apply le_antisymm
  · exact Submonoid.topologicalClosure_minimal _ rationalPlaneMonoid_le_SO4
      isClosed_specialOrthogonalGroup4
  · exact SO4_le_of_planeRotations _ (fun i j h c s hcs ↦
      planeRotation_mem_rationalClosure h hcs)

/-- Density as a subset of the actual special orthogonal group with
its subspace topology. -/
theorem dense_rationalPlaneWords_SO4 :
    Dense {A : Matrix.specialOrthogonalGroup (Fin 4) ℝ |
      (A : Matrix (Fin 4) (Fin 4) ℝ) ∈ rationalPlaneMonoid} := by
  rw [IsInducing.subtypeVal.dense_iff]
  intro A
  have himage :
      (Subtype.val : Matrix.specialOrthogonalGroup (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ) ''
        {B | (B : Matrix (Fin 4) (Fin 4) ℝ) ∈ rationalPlaneMonoid} =
        (rationalPlaneMonoid : Set (Matrix (Fin 4) (Fin 4) ℝ)) := by
    ext B
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro hb
      exact ⟨⟨B, rationalPlaneMonoid_le_SO4 hb⟩, hb, rfl⟩
  change (A : Matrix (Fin 4) (Fin 4) ℝ) ∈ closure
    ((Subtype.val : Matrix.specialOrthogonalGroup (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ) ''
      {B | (B : Matrix (Fin 4) (Fin 4) ℝ) ∈ rationalPlaneMonoid})
  rw [himage, ← Submonoid.coe_topologicalClosure, rationalPlaneMonoid_topologicalClosure]
  exact A.property

/-- A continuous orbit observation on SO(4) that agrees on every
generated rational plane word agrees on all rotations. This is the
topological part of the rotational-invariance criterion; no dynamical
lattice estimate is assumed or asserted. -/
theorem continuous_eq_of_rationalPlaneWords {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : Matrix.specialOrthogonalGroup (Fin 4) ℝ → X) (hf : Continuous f) (x : X)
    (h : ∀ A : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      (A : Matrix (Fin 4) (Fin 4) ℝ) ∈ rationalPlaneMonoid → f A = x) :
    ∀ A, f A = x := by
  have hc : IsClosed {A | f A = x} := isClosed_eq hf continuous_const
  have hs : {A : Matrix.specialOrthogonalGroup (Fin 4) ℝ |
      (A : Matrix (Fin 4) (Fin 4) ℝ) ∈ rationalPlaneMonoid} ⊆ {A | f A = x} :=
    fun _ hA ↦ h _ hA
  exact fun A ↦ (hc.closure_subset_iff.mpr hs) (dense_rationalPlaneWords_SO4 A)

end TruthMines.Core.Geometry.PythagoreanSO4

end
