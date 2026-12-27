-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RationalQuarticClasses4
public import TruthMines.Core.LinearAlgebra.Matrix.CyclicMatrixForm
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # A genuine cyclic vector for every separable quartic matrix

Over an algebraic closure, distinct characteristic roots give four
linearly independent eigenvectors.  The existing scalar-extension
reflection of actual matrix conjugacy descends the result to the original
field, including finite residue fields. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Module
open scoped Classical Matrix BigOperators Polynomial
open TruthMines.Core.LinearAlgebra.CyclicModules
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem diagonal_conj_of_roots4 {F : Type*} [Field F]
    (A : Matrix (Fin 4) (Fin 4) F) (r : Fin 4 → F) (hr : Function.Injective r)
    (hroots : ∀ i, A.charpoly.IsRoot (r i)) :
    IsConj (Matrix.diagonal r) A := by
  let T : Module.End F (Fin 4 → F) := A.toLin'
  have hval (i : Fin 4) : Module.End.HasEigenvalue T (r i) := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly T _).mpr
    rwa [show T.charpoly = A.charpoly from LinearMap.charpoly_toLin' A]
  choose v hv using fun i => (hval i).exists_hasEigenvector
  have hli := T.eigenvectors_linearIndependent' r hr v hv
  let P : Matrix (Fin 4) (Fin 4) F := fun i j => v j i
  have hP : IsUnit P := Matrix.linearIndependent_col_iff_isUnit.mp hli
  obtain ⟨g,hg⟩ := hP
  refine ⟨g,?_⟩
  change g.val*Matrix.diagonal r = A*g.val
  rw [hg]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  have hh := congrFun (hv j).apply_eq_smul i
  change (A *ᵥ v j) i = r j*v j i at hh
  rw [Matrix.mulVec, dotProduct] at hh
  change v j i*r j = ∑ k, A i k*v j k
  rw [hh,mul_comm]

/-- Equal separable characteristic polynomials give true matrix conjugacy
over the actual coefficient field (no infinitude assumption). -/
theorem isConj_of_charpoly_eq_separable4 {F : Type*} [Field F]
    (A B : Matrix (Fin 4) (Fin 4) F) (hA : A.charpoly.Separable) (hAB : A.charpoly = B.charpoly) :
    IsConj A B := by
  let E := AlgebraicClosure F
  let φ : F →+* E := algebraMap F E
  let A' := A.map φ
  let B' := B.map φ
  let p := A'.charpoly
  have hp : p.Separable := by rw [show p = A.charpoly.map φ from Matrix.charpoly_map A φ]; exact hA.map
  have hpp : B'.charpoly = p := by
    rw [show B'.charpoly = B.charpoly.map φ from Matrix.charpoly_map B φ,
      show p = A.charpoly.map φ from Matrix.charpoly_map A φ,hAB]
  have hs : p.Splits := IsAlgClosed.splits p
  let S : Finset E := p.roots.toFinset
  have hS : S.card = 4 := by
    rw [show S.card = p.roots.toFinset.card from rfl,Multiset.toFinset_card_of_nodup (nodup_roots hp),
      ← hs.natDegree_eq_card_roots]
    change A'.charpoly.natDegree = 4
    simp [Matrix.charpoly_natDegree_eq_dim]
  let e : {x : E // x ∈ S} ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hS)
  let r : Fin 4 → E := fun i => (e.symm i).val
  have hr : Function.Injective r := fun i j h => e.symm.injective (Subtype.ext h)
  have hroots (i : Fin 4) : p.IsRoot (r i) := by
    apply (Polynomial.mem_roots (show p ≠ 0 from A'.charpoly_monic.ne_zero)).mp
    exact Multiset.mem_toFinset.mp (e.symm i).property
  exact (isConj_map_iff φ A B).mp
    ((diagonal_conj_of_roots4 A' r hr hroots).symm.trans
      (diagonal_conj_of_roots4 B' r hr (fun i => by rw [hpp]; exact hroots i)))

/-- Ordinary cyclic frame starting at an arbitrary vector. -/
def vectorKrylovFrame4 {R : Type*} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) (v : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => ((A ^ j.val) *ᵥ v) i

theorem vectorKrylovFrame4_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin 4) (Fin 4) R) (v : Fin 4 → R) :
    (vectorKrylovFrame4 A v).map f =
      vectorKrylovFrame4 (A.map f) (fun i => f (v i)) := by
  ext i j
  change f (((A ^ j.val) *ᵥ v) i) = (((A.map f)^j.val) *ᵥ (fun i => f (v i))) i
  rw [← Matrix.map_pow]
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]

theorem vectorKrylovFrame4_single_zero {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    vectorKrylovFrame4 A (Pi.single 0 1) = krylovFrame4 A := by
  ext i j
  change ((A^j.val) *ᵥ (Pi.single 0 1)) i = (A^j.val) i 0
  simp

/-- Separability of the actual characteristic polynomial yields a
genuine cyclic vector even over a finite field. -/
theorem exists_vectorKrylovFrame4_det_ne_zero {F : Type*} [Field F]
    (A : Matrix (Fin 4) (Fin 4) F) (hA : A.charpoly.Separable) :
    ∃ v : Fin 4 → F, (vectorKrylovFrame4 A v).det ≠ 0 := by
  let C := companionMatrix4 (quarticCompanionCoeff4 (matrixQuarticCoeff4 A) A.det)
  have hC : A.charpoly = C.charpoly := by
    rw [matrix_charpoly_eq_steinberg4,show C.charpoly =
      steinbergCharPoly 4 (matrixQuarticCoeff4 A) A.det from quarticCompanion_charpoly4 _ _]
  obtain ⟨g,hg⟩ := (isConj_of_charpoly_eq_separable4 A C hA hC).symm
  have h : g.val*C = A*g.val := hg
  let v := g.val *ᵥ (Pi.single 0 1)
  refine ⟨v,?_⟩
  have hpow (j : ℕ) : A^j*g.val = g.val*C^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' A,Matrix.mul_assoc,ih,← Matrix.mul_assoc,← h,Matrix.mul_assoc,pow_succ']
  have hV : vectorKrylovFrame4 A v = g.val*vectorKrylovFrame4 C (Pi.single 0 1) := by
    ext i j
    change ((A^j.val) *ᵥ (g.val *ᵥ (Pi.single 0 1))) i =
      (g.val *ᵥ ((C^j.val) *ᵥ (Pi.single 0 1))) i
    rw [Matrix.mulVec_mulVec,hpow,← Matrix.mulVec_mulVec]
  rw [hV,vectorKrylovFrame4_single_zero,krylovFrame4_companion,Matrix.mul_one]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

end TruthMines.Results.GL4BeyondEndoscopy
