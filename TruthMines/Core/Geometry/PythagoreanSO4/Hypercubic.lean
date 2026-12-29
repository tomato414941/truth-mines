module

public import TruthMines.Core.Geometry.PythagoreanSO4.Density
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.NormNum

/-!
# One Pythagorean rotation and the orientation-preserving hypercube

The even permutation matrices are actual hypercubic rotations. They
act transitively on ordered pairs of distinct coordinate axes in four
dimensions. Conjugating the single rational rotation and its inverse
therefore supplies all coordinate-plane generators, and its generated
matrix words are dense in SO(4).
-/

@[expose] public section

noncomputable section

open Matrix Equiv

namespace TruthMines.Core.Geometry.PythagoreanSO4

/-- Every ordered distinct pair of axes is reached by an even
permutation. The two unused axes permit adjustment of the parity. -/
theorem exists_even_perm_pair {i j : Fin 4} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j ∧ σ.sign = 1 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  let k : Fin 4 := σ.symm j
  have hσ0 : σ 0 = i := by simp [σ]
  have hk : k ≠ 0 := by
    intro hk0
    have hh := congrArg σ hk0
    have hh' : j = i := by simpa [k, hσ0] using hh
    exact hij hh'.symm
  let p : Equiv.Perm (Fin 4) := (Equiv.swap 1 k).trans σ
  have hp0 : p 0 = i := by
    change σ (Equiv.swap (1 : Fin 4) k 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hk.symm]
    exact hσ0
  have hp1 : p 1 = j := by
    change σ (Equiv.swap (1 : Fin 4) k 1) = j
    simp [k]
  rcases Int.units_eq_one_or p.sign with hs | hs
  · exact ⟨p, hp0, hp1, hs⟩
  · let q : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans p
    have hq0 : q 0 = i := by
      change p (Equiv.swap (2 : Fin 4) 3 0) = i
      rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2)
        (by decide : (0 : Fin 4) ≠ 3)]
      exact hp0
    have hq1 : q 1 = j := by
      change p (Equiv.swap (2 : Fin 4) 3 1) = j
      rw [Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2)
        (by decide : (1 : Fin 4) ≠ 3)]
      exact hp1
    have hqs : q.sign = 1 := by
      change Equiv.Perm.sign ((Equiv.swap (2 : Fin 4) 3).trans p) = 1
      rw [Equiv.Perm.sign_trans, hs, Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
      norm_num
    exact ⟨q, hq0, hq1, hqs⟩

/-- Even permutation matrices are elements of the actual SO(4). -/
theorem even_permMatrix_mem_SO4 (σ : Equiv.Perm (Fin 4)) (hs : σ.sign = 1) :
    σ.permMatrix ℝ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  · rw [Matrix.det_permutation, hs]
    norm_num

/-- Simultaneous reindexing is literal conjugation by permutation
matrices, with the native convention for permutation matrices. -/
theorem reindex_eq_permMatrix_conj (σ : Equiv.Perm (Fin 4))
    (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.reindex σ σ M = (σ⁻¹).permMatrix ℝ * M * σ.permMatrix ℝ := by
  rw [Matrix.reindex_apply]
  change M.submatrix σ.symm σ.symm =
    (σ.symm.toPEquiv.toMatrix * M) * σ.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
  rfl

/-- Coordinate reindexing sends each actual plane rotation to the
rotation in the reindexed plane. -/
theorem reindex_planeRotation (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) (c s : ℝ) :
    Matrix.reindex σ σ (planeRotation i j c s) =
      planeRotation (σ i) (σ j) c s := by
  ext r k
  simp [Matrix.reindex_apply, planeRotation, Equiv.symm_apply_eq, σ.symm.injective.eq_iff]

/-- The single 3-4-5 plane rotation, its inverse, and all even
coordinate-permutation matrices. All are lattice rotations, with
the rational plane rotation preserving the mesh-five sublattice. -/
def hypercubicPythagoreanGenerators : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {A | A = pythagoreanRotation ∨ A = planeRotation 0 1 (3/5) (-(4/5)) ∨
    ∃ σ : Equiv.Perm (Fin 4), σ.sign = 1 ∧ A = σ.permMatrix ℝ}

def hypercubicPythagoreanMonoid : Submonoid (Matrix (Fin 4) (Fin 4) ℝ) :=
  Submonoid.closure hypercubicPythagoreanGenerators

private theorem base_plane_conjugate_mem {s : ℝ}
    (hbase : planeRotation 0 1 (3/5) s ∈ hypercubicPythagoreanMonoid)
    {i j : Fin 4} (hij : i ≠ j) :
    planeRotation i j (3/5) s ∈ hypercubicPythagoreanMonoid := by
  obtain ⟨σ, hσ0, hσ1, hs⟩ := exists_even_perm_pair hij
  have hσ : σ.permMatrix ℝ ∈ hypercubicPythagoreanMonoid :=
    Submonoid.subset_closure (Or.inr (Or.inr ⟨σ, hs, rfl⟩))
  have hσinv : (σ⁻¹).permMatrix ℝ ∈ hypercubicPythagoreanMonoid :=
    Submonoid.subset_closure (Or.inr (Or.inr ⟨σ⁻¹, by simpa using hs, rfl⟩))
  have he : Matrix.reindex σ σ (planeRotation 0 1 (3/5) s) =
      planeRotation i j (3/5) s := by
    simpa [hσ0, hσ1] using reindex_planeRotation σ 0 1 (3/5) s
  rw [← he, reindex_eq_permMatrix_conj]
  exact hypercubicPythagoreanMonoid.mul_mem
    (hypercubicPythagoreanMonoid.mul_mem hσinv hbase) hσ

theorem rationalPlaneMonoid_le_hypercubic :
    rationalPlaneMonoid ≤ hypercubicPythagoreanMonoid := by
  apply Submonoid.closure_le.mpr
  rintro A ⟨i, j, hij, rfl | rfl⟩
  · apply base_plane_conjugate_mem _ hij
    exact Submonoid.subset_closure (Or.inl rfl)
  · apply base_plane_conjugate_mem _ hij
    exact Submonoid.subset_closure (Or.inr (Or.inl rfl))

theorem hypercubicPythagoreanMonoid_le_SO4 :
    hypercubicPythagoreanMonoid ≤ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  apply Submonoid.closure_le.mpr
  rintro A (rfl | rfl | ⟨σ, hσ, rfl⟩)
  · exact pythagoreanRotation_mem_SO
  · exact planeRotation_mem_SO (by decide) (by norm_num)
  · exact even_permMatrix_mem_SO4 σ hσ

/-- A single exact rational plane rotation, its inverse and genuine
orientation-preserving hypercubic rotations generate a dense group
of real 4-by-4 rotations. No lattice measure identification is used. -/
theorem hypercubicPythagoreanMonoid_topologicalClosure :
    hypercubicPythagoreanMonoid.topologicalClosure =
      Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  apply le_antisymm
  · exact Submonoid.topologicalClosure_minimal _ hypercubicPythagoreanMonoid_le_SO4
      isClosed_specialOrthogonalGroup4
  · rw [← rationalPlaneMonoid_topologicalClosure]
    exact Submonoid.topologicalClosure_mono rationalPlaneMonoid_le_hypercubic

/-- Density in the native special orthogonal group, starting from
just the one rational plane rotation and hypercubic coordinate rotations. -/
theorem dense_hypercubicPythagoreanWords_SO4 :
    Dense {A : Matrix.specialOrthogonalGroup (Fin 4) ℝ |
      (A : Matrix (Fin 4) (Fin 4) ℝ) ∈ hypercubicPythagoreanMonoid} :=
  dense_rationalPlaneWords_SO4.mono (fun _ h ↦ rationalPlaneMonoid_le_hypercubic h)

/-- Continuous observations fixed on the hypercubic/Pythagorean
rotation words are fixed on the whole SO(4). -/
theorem continuous_eq_of_hypercubicPythagoreanWords {X : Type*}
    [TopologicalSpace X] [T2Space X]
    (f : Matrix.specialOrthogonalGroup (Fin 4) ℝ → X) (hf : Continuous f) (x : X)
    (h : ∀ A : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      (A : Matrix (Fin 4) (Fin 4) ℝ) ∈ hypercubicPythagoreanMonoid → f A = x) :
    ∀ A, f A = x :=
  continuous_eq_of_rationalPlaneWords f hf x
    (fun A hA ↦ h A (rationalPlaneMonoid_le_hypercubic hA))

end TruthMines.Core.Geometry.PythagoreanSO4

end
