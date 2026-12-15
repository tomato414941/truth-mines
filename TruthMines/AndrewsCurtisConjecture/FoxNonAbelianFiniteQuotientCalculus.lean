import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import TruthMines.AndrewsCurtisConjecture.FoxStabilizedNielsenInvariance

/-!
# Non-Abelian Finite-Quotient Permutation-Representation Fox Differential Calculus

Elevates Fox's non-abelian free-differential calculus (`FoxFreeDifferentialCalculus`) beyond the
abelianization barrier `ℤ[F_r] →+* ℤ[ℤ^r]` by projecting the `r × r` non-abelian Fox Jacobian
`foxJacobian P ∈ M_r(ℤ[F_r])` through arbitrary finite permutation representations
`ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)` into `(r · d) × (r · d)` integer matrices
`foxRepMatrix ρ P : Matrix (Fin r × Fin d) (Fin r × Fin d) ℤ` with scalar integer determinant
`foxRepDet ρ P : ℤ`:

1. **Permutation-Matrix Representation & Block-Flattening Ring Homomorphism**:
   - `permMatHom d : Equiv.Perm (Fin d) →* Matrix (Fin d) (Fin d) ℤ` maps `σ` to the `d × d`
     permutation matrix `(permMat σ) a b = if σ b = a then 1 else 0`.
   - `foxRepRingHom ρ : FreeGroupRing r →+* Matrix (Fin d) (Fin d) ℤ` lifts `ρ` across the
     non-commutative integral group ring `ℤ[F_r]`.
   - `foxMatrixRepHom ρ : Matrix (Fin r) (Fin r) (FreeGroupRing r) →+* Matrix (Fin r × Fin d) (Fin r × Fin d) ℤ`
     composes entrywise evaluation with `flattenBlockRingHom r d`.

2. **Universal Trivial-Orbit Law via Birman's Non-Abelian Chain Rule (`natAbs_foxRepDet_applyAut_trivial`)**:
   - Applying `foxMatrixRepHom ρ` directly to Birman's non-abelian left-inverse identity
     `foxJacobian_inv_mul_applyAut φ` yields an integer left inverse of
     `foxRepMatrix ρ (applyAut φ (trivialPresentation r))`, proving
     `(foxRepDet ρ (applyAut φ (trivialPresentation r))).natAbs = 1` for **every** rank `r`,
     degree `d`, homomorphism `ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)` (with no kernel
     restriction needed), and free-group automorphism `φ : MulAut (FreeGroup (Fin r))`.

3. **Unconditional `s`-Stabilized Two-Sided Nielsen Invariance (`natAbs_foxRepDet_twoSidedNielsenEquiv`,
   `foxRepDet_stabilizeIter`)**:
   - Every elementary two-sided Nielsen move (`invert`, `mulRight`, `mulLeft`, `permSlots`) acts on
     `foxJacobian P` by left multiplication by an invertible matrix over `ℤ[F_r]` itself, so
     `(foxRepDet ρ P).natAbs` is invariant under `TwoSidedNielsenEquiv` for **every** `ρ` (even when
     `ρ(P_i) ≠ 1`, enabling detection of relators in the second derived subgroup `[[F_r, F_r], [F_r, F_r]]`
     invisible to all abelianized Fox invariants).
   - Extending `ρ` across `s`-fold generator stabilization via `extendPermRepIter s ρ` (mapping
     stabilized generators `x_{r+k} ↦ 1`) preserves the integer determinant identically:
     `foxRepDet (extendPermRepIter s ρ) (stabilizeIter s P) = foxRepDet ρ P`.

4. **Full `s`-Stabilized `ACEquiv` Invariance on Finite Non-Abelian Quotients
   (`natAbs_foxRepDet_acEquiv_of_relators_trivial`)**:
   - Whenever `∀ i, ρ (P i) = 1` (so `ρ` factors through the presented group `⟨x_1, …, x_r | P⟩`),
     the non-abelian `AC3` conjugation defect `(1 - fgOf (g * P i * g⁻¹)) * foxDeriv k g` maps to `0`
     under `foxRepRingHom ρ`, making `(foxRepDet ρ P).natAbs` invariant under **all three**
     Andrews–Curtis moves (`AC1`, `AC2`, and `AC3`, i.e. full `ACEquiv`) and arbitrary `s`-fold
     stabilization.

5. **`O(N^3)` Unimodular Integer Transvection Determinant Certifier (`det_eq_of_rowOps_upperTriangular`)**:
   - Certifies `N × N` integer determinants via decidable unimodular row-transvection reductions to
     upper-triangular form without `N!` Leibniz permutation expansion.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: Permutation Matrices, Group-Ring Lift, and Block Flattening -/

/-- The `d × d` integer permutation matrix associated to `σ : Equiv.Perm (Fin d)`, with `(a, b)`
entry `1` when `σ b = a` and `0` otherwise. -/
def permMat {d : ℕ} (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℤ :=
  fun a b => if σ b = a then 1 else 0

@[simp]
lemma permMat_one (d : ℕ) : permMat (1 : Equiv.Perm (Fin d)) = 1 := by
  ext a b
  simp [permMat, Matrix.one_apply, eq_comm]

lemma permMat_mul {d : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    permMat (σ * τ) = permMat σ * permMat τ := by
  refine Matrix.ext fun a c => ?_
  simp only [permMat, Equiv.Perm.coe_mul, Function.comp_apply, Matrix.mul_apply]
  have hEq : ∀ b : Fin d,
      (if σ b = a then (1 : ℤ) else 0) * (if τ c = b then 1 else 0) =
        if b = τ c then (if σ (τ c) = a then 1 else 0) else 0 := by
    intro b
    by_cases hb : b = τ c
    · subst hb; simp
    · have hb' : τ c ≠ b := Ne.symm hb
      simp [hb, hb']
  simp only [hEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : σ (τ c) = a <;> simp [h]

/-- Monoid homomorphism `Equiv.Perm (Fin d) →* Matrix (Fin d) (Fin d) ℤ`. -/
def permMatHom (d : ℕ) : Equiv.Perm (Fin d) →* Matrix (Fin d) (Fin d) ℤ where
  toFun := permMat
  map_one' := permMat_one d
  map_mul' := permMat_mul

/-- Non-commutative group-ring representation `ℤ[F_r] →+* Matrix (Fin d) (Fin d) ℤ` induced by
`ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)`. -/
noncomputable def foxRepRingHom {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) :
    FreeGroupRing r →+* Matrix (Fin d) (Fin d) ℤ :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom (Matrix (Fin d) (Fin d) ℤ))
    ((permMatHom d).comp ρ) (fun n g => by
      change (n : Matrix (Fin d) (Fin d) ℤ) * permMat (ρ g) =
        permMat (ρ g) * (n : Matrix (Fin d) (Fin d) ℤ)
      refine Matrix.ext fun a b => ?_
      simp [Matrix.mul_apply, Matrix.intCast_apply, mul_comm])

@[simp]
lemma foxRepRingHom_fgOf {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (g : FreeGroup (Fin r)) :
    foxRepRingHom ρ (fgOf g) = permMat (ρ g) := by
  change MonoidAlgebra.liftNCRingHom _ _ _ (MonoidAlgebra.single g (1 : ℤ)) = _
  rw [MonoidAlgebra.liftNCRingHom_single]
  simp [permMatHom]

/-- Block-flattening ring homomorphism `M_r(M_d(ℤ)) →+* M_{r × d}(ℤ)`. -/
def flattenBlockRingHom (r d : ℕ) :
    Matrix (Fin r) (Fin r) (Matrix (Fin d) (Fin d) ℤ) →+*
      Matrix (Fin r × Fin d) (Fin r × Fin d) ℤ where
  toFun M p q := M p.1 q.1 p.2 q.2
  map_zero' := by ext p q; rfl
  map_one' := by
    refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply]
    · simp [hij]
  map_add' A B := by ext p q; rfl
  map_mul' A B := by
    refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
    change (∑ k : Fin r, A i k * B k j) a b =
      ∑ x : Fin r × Fin d, A i x.1 a x.2 * B x.1 j x.2 b
    rw [Fintype.sum_prod_type]
    simp only [Matrix.sum_apply, Matrix.mul_apply]
  
/-- Combined matrix ring homomorphism `M_r(ℤ[F_r]) →+* M_{r × d}(ℤ)` induced by `ρ`. -/
noncomputable def foxMatrixRepHom {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) :
    Matrix (Fin r) (Fin r) (FreeGroupRing r) →+*
      Matrix (Fin r × Fin d) (Fin r × Fin d) ℤ :=
  (flattenBlockRingHom r d).comp (foxRepRingHom ρ).mapMatrix

/-- The `(r × d) × (r × d)` integer Fox representation matrix of `P : BalancedPresentation r`
under `ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)`. -/
noncomputable def foxRepMatrix {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (P : BalancedPresentation r) : Matrix (Fin r × Fin d) (Fin r × Fin d) ℤ :=
  foxMatrixRepHom ρ (foxJacobian P)

/-- The scalar integer Fox representation determinant `det (foxRepMatrix ρ P) ∈ ℤ`. -/
noncomputable def foxRepDet {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (P : BalancedPresentation r) : ℤ :=
  (foxRepMatrix ρ P).det

@[simp]
lemma foxRepMatrix_trivialPresentation {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) :
    foxRepMatrix ρ (trivialPresentation r) = 1 := by
  simp [foxRepMatrix]

@[simp]
lemma foxRepDet_trivialPresentation {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) :
    foxRepDet ρ (trivialPresentation r) = 1 := by
  simp [foxRepDet]

private lemma natAbs_det_eq_one_of_left_inv {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℤ} (h : A * B = 1) :
    B.det.natAbs = 1 := by
  have hDet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hDet with ⟨_, hB⟩ | ⟨_, hB⟩ <;> simp [hB]

private lemma natAbs_det_eq_of_left_unit {α : Type*} [Fintype α] [DecidableEq α]
    {U V M : Matrix α α ℤ} (hUV : U * V = 1) :
    (U * M).det.natAbs = M.det.natAbs := by
  have hU : U.det.natAbs = 1 := by
    have hDet : U.det * V.det = 1 := by rw [← Matrix.det_mul, hUV, Matrix.det_one]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hDet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  rw [Matrix.det_mul, Int.natAbs_mul, hU, one_mul]

/-- **Universal Trivial-Orbit Law for Non-Abelian Representation Fox Determinants**:
For every rank `r`, degree `d`, permutation representation `ρ : F_r →* Perm (Fin d)` (with no
kernel assumption), and free-group automorphism `φ : MulAut (FreeGroup (Fin r))`,
`(foxRepDet ρ (applyAut φ (trivialPresentation r))).natAbs = 1`. -/
theorem natAbs_foxRepDet_applyAut_trivial {r d : ℕ}
    (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) (φ : MulAut (FreeGroup (Fin r))) :
    (foxRepDet ρ (applyAut φ (trivialPresentation r))).natAbs = 1 := by
  have hInv := congrArg (foxMatrixRepHom ρ) (foxJacobian_inv_mul_applyAut φ)
  rw [map_mul, map_one] at hInv
  exact natAbs_det_eq_one_of_left_inv hInv

/-! ### Section 2: Unconditional Two-Sided Nielsen Invariance & `s`-Stabilization Isometricity -/

private def rowScaleMat {R : Type*} [Semiring R] {r : ℕ} (i : Fin r) (u : R) :
    Matrix (Fin r) (Fin r) R :=
  fun a b => if a = b then (if a = i then u else 1) else 0

private lemma rowScaleMat_mul_rowScaleMat {R : Type*} [Semiring R] {r : ℕ}
    (i : Fin r) {u v : R} (huv : u * v = 1) :
    rowScaleMat i u * rowScaleMat i v = (1 : Matrix (Fin r) (Fin r) R) := by
  ext a b
  simp only [rowScaleMat, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      by_cases hai : a = i
      · subst hai; simp [huv]
      · simp [hai]
    · simp [hab]
  · intro k _ hka
    simp [Ne.symm hka]
  · intro hAbs; exact absurd (Finset.mem_univ a) hAbs

private lemma rowScaleMat_mul_apply {R : Type*} [Semiring R] {r : ℕ}
    (i : Fin r) (u : R) (M : Matrix (Fin r) (Fin r) R) (a b : Fin r) :
    (rowScaleMat i u * M) a b = if a = i then u * M i b else M a b := by
  simp only [rowScaleMat, Matrix.mul_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hai : a = i
    · subst hai; simp
    · simp [hai]
  · intro k _ hka
    simp [Ne.symm hka]
  · intro hAbs; exact absurd (Finset.mem_univ a) hAbs

private def rowAddMat {R : Type*} [Ring R] {r : ℕ} (i j : Fin r) (u : R) :
    Matrix (Fin r) (Fin r) R :=
  1 + Matrix.single i j u

private lemma rowAddMat_mul_apply {R : Type*} [Ring R] {r : ℕ} (i j : Fin r) (u : R)
    (M : Matrix (Fin r) (Fin r) R) (a b : Fin r) :
    (rowAddMat i j u * M) a b = if a = i then M i b + u * M j b else M a b := by
  dsimp only [rowAddMat]
  rw [add_mul, one_mul, Matrix.add_apply]
  have hSingle : (Matrix.single i j u * M) a b = if a = i then u * M j b else 0 := by
    simp only [Matrix.mul_apply, Matrix.single]
    rw [Finset.sum_eq_single j]
    · by_cases hai : a = i
      · subst hai; simp
      · have hia : i ≠ a := Ne.symm hai
        simp [hai, hia]
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro hAbs; exact absurd (Finset.mem_univ j) hAbs
  rw [hSingle]
  by_cases hai : a = i
  · subst hai; simp
  · simp [hai]

private lemma rowAddMat_mul_neg {R : Type*} [Ring R] {r : ℕ} {i j : Fin r}
    (hij : i ≠ j) (u : R) :
    rowAddMat i j u * rowAddMat i j (-u) = (1 : Matrix (Fin r) (Fin r) R) := by
  refine Matrix.ext fun a b => ?_
  rw [rowAddMat_mul_apply]
  by_cases hai : a = i
  · subst hai
    by_cases hbj : b = j
    · subst hbj
      simp [rowAddMat, Matrix.single, hij]
    · have hjb : j ≠ b := Ne.symm hbj
      simp [rowAddMat, Matrix.single, Matrix.one_apply, hij, hjb]
  · simp [hai, rowAddMat, Matrix.single, Ne.symm hai]

private def slotPermMat (R : Type*) [Semiring R] {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    Matrix (Fin r) (Fin r) R :=
  fun a b => if b = σ a then 1 else 0

private lemma slotPermMat_mul_inv (R : Type*) [Semiring R] {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    slotPermMat R σ * slotPermMat R σ⁻¹ = 1 := by
  refine Matrix.ext fun a b => ?_
  simp only [slotPermMat, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ a)]
  · simp [eq_comm]
  · intro k _ hk
    simp [hk]
  · intro hAbs; exact absurd (Finset.mem_univ _) hAbs

/-- Every elementary two-sided Nielsen move multiplies `foxJacobian P` on the left by an
explicitly right-invertible matrix in `Matrix (Fin r) (Fin r) (FreeGroupRing r)`. -/
theorem foxJacobian_twoSidedNielsenStep {r : ℕ} {P Q : BalancedPresentation r}
    (hs : TwoSidedNielsenStep P Q) :
    ∃ U V : Matrix (Fin r) (Fin r) (FreeGroupRing r),
      U * V = 1 ∧ foxJacobian Q = U * foxJacobian P := by
  cases hs with
  | invert i =>
    refine ⟨rowScaleMat i (-fgOf (P i)⁻¹), rowScaleMat i (-fgOf (P i)), ?_, ?_⟩
    · refine rowScaleMat_mul_rowScaleMat i ?_
      rw [neg_mul_neg, fgOf_inv_mul]
    · refine Matrix.ext fun a b => ?_
      rw [rowScaleMat_mul_apply]
      by_cases hai : a = i
      · subst hai
        simp [foxJacobian, updateRelator, foxDeriv_inv, neg_mul]
      · simp [foxJacobian, updateRelator, hai]
  | mulRight i j hij =>
    refine ⟨rowAddMat i j (fgOf (P i)), rowAddMat i j (-fgOf (P i)),
      rowAddMat_mul_neg hij _, ?_⟩
    refine Matrix.ext fun a b => ?_
    rw [rowAddMat_mul_apply]
    by_cases hai : a = i
    · subst hai
      simp [foxJacobian, updateRelator, foxDeriv_mul]
    · simp [foxJacobian, updateRelator, hai]
  | mulLeft i j hij =>
    let U := rowAddMat i j (1 : FreeGroupRing r) * rowScaleMat i (fgOf (P j))
    let V := rowScaleMat i (fgOf (P j)⁻¹) * rowAddMat i j (-1 : FreeGroupRing r)
    refine ⟨U, V, ?_, ?_⟩
    · dsimp only [U, V]
      calc
        rowAddMat i j 1 * rowScaleMat i (fgOf (P j)) *
            (rowScaleMat i (fgOf (P j)⁻¹) * rowAddMat i j (-1))
          = rowAddMat i j 1 * (rowScaleMat i (fgOf (P j)) * rowScaleMat i (fgOf (P j)⁻¹)) *
              rowAddMat i j (-1) := by simp only [mul_assoc]
        _ = rowAddMat i j 1 * 1 * rowAddMat i j (-1) := by
              rw [rowScaleMat_mul_rowScaleMat i (fgOf_mul_inv (P j))]
        _ = 1 := by rw [mul_one]; exact rowAddMat_mul_neg hij 1
    · refine Matrix.ext fun a b => ?_
      dsimp only [U]
      rw [mul_assoc, rowAddMat_mul_apply]
      by_cases hai : a = i
      · subst hai
        rw [rowScaleMat_mul_apply, rowScaleMat_mul_apply]
        have hja : j ≠ a := hij.symm
        simp [hja, foxJacobian, updateRelator, foxDeriv_mul, add_comm]
      · simp only [hai, ↓reduceIte]
        rw [rowScaleMat_mul_apply]
        simp [foxJacobian, updateRelator, hai]
  | permSlots σ =>
    refine ⟨slotPermMat (FreeGroupRing r) σ, slotPermMat (FreeGroupRing r) σ⁻¹,
      slotPermMat_mul_inv _ σ, ?_⟩
    refine Matrix.ext fun a b => ?_
    simp only [slotPermMat, Matrix.mul_apply, foxJacobian]
    rw [Finset.sum_eq_single (σ a)]
    · simp
    · intro k _ hk; simp [hk]
    · intro hAbs; exact absurd (Finset.mem_univ _) hAbs

/-- **Unconditional Two-Sided Nielsen Invariance of `|(foxRepDet ρ P)|`**:
Holds for **every** homomorphism `ρ : F_r →* Perm (Fin d)` without requiring `ρ(P_i) = 1`. -/
theorem natAbs_foxRepDet_twoSidedNielsenEquiv {r d : ℕ}
    (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    {P Q : BalancedPresentation r} (h : TwoSidedNielsenEquiv P Q) :
    (foxRepDet ρ P).natAbs = (foxRepDet ρ Q).natAbs := by
  induction h with
  | refl _ => rfl
  | @step A B C hs _ ih =>
    obtain ⟨U, V, hUV, hJ⟩ := foxJacobian_twoSidedNielsenStep hs
    have hUV' : foxMatrixRepHom ρ U * foxMatrixRepHom ρ V = 1 := by
      rw [← map_mul, hUV, map_one]
    have hStep : (foxRepDet ρ B).natAbs = (foxRepDet ρ A).natAbs := by
      unfold foxRepDet foxRepMatrix
      rw [hJ, map_mul]
      exact natAbs_det_eq_of_left_unit hUV'
    exact hStep.symm.trans ih

/-- Canonical extension of `ρ : F_r →* Perm (Fin d)` across a stabilized generator (`x_{r+1} ↦ 1`). -/
noncomputable def extendPermRep {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) :
    FreeGroup (Fin (r + 1)) →* Equiv.Perm (Fin d) :=
  FreeGroup.lift (Fin.lastCases 1 (fun i => ρ (FreeGroup.of i)))

/-- Iterated extension of `ρ` across `s`-fold generator stabilization `F_{r+s} →* Perm (Fin d)`. -/
noncomputable def extendPermRepIter {r d : ℕ} :
    (s : ℕ) → (FreeGroup (Fin r) →* Equiv.Perm (Fin d)) →
      (FreeGroup (Fin (r + s)) →* Equiv.Perm (Fin d))
  | 0, ρ => ρ
  | s + 1, ρ => extendPermRep (extendPermRepIter s ρ)

lemma extendPermRep_comp_embedStabilize {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) :
    (extendPermRep ρ).comp (embedStabilize r) = ρ := by
  ext i
  simp [extendPermRep, embedStabilize]

lemma foxRepRingHom_extendPermRep_mapFreeGroupRing {r d : ℕ}
    (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) (x : FreeGroupRing r) :
    foxRepRingHom (extendPermRep ρ) (mapFreeGroupRing (embedStabilize r) x) =
      foxRepRingHom ρ x := by
  have hHom : (foxRepRingHom (extendPermRep ρ)).comp (mapFreeGroupRing (embedStabilize r)) =
      foxRepRingHom ρ := by
    apply MonoidAlgebra.ringHom_ext
    · intro n
      change foxRepRingHom (extendPermRep ρ)
        (mapFreeGroupRing (embedStabilize r) (MonoidAlgebra.single 1 n)) =
        foxRepRingHom ρ (MonoidAlgebra.single 1 n)
      have hMap : mapFreeGroupRing (embedStabilize r) (MonoidAlgebra.single 1 n) =
          MonoidAlgebra.single 1 n := by
        simp [mapFreeGroupRing]
      rw [hMap]
      change MonoidAlgebra.liftNCRingHom _ _ _ (MonoidAlgebra.single 1 n) =
        MonoidAlgebra.liftNCRingHom _ _ _ (MonoidAlgebra.single 1 n)
      simp [MonoidAlgebra.liftNCRingHom_single]
    · intro g
      change foxRepRingHom (extendPermRep ρ) (mapFreeGroupRing (embedStabilize r) (fgOf g)) =
        foxRepRingHom ρ (fgOf g)
      rw [mapFreeGroupRing_fgOf, foxRepRingHom_fgOf, foxRepRingHom_fgOf]
      have hEval := DFunLike.congr_fun (extendPermRep_comp_embedStabilize ρ) g
      simpa using congrArg permMat hEval
  exact DFunLike.congr_fun hHom x

/-- Equivalence splitting `Fin (r + 1) × Fin d` into `(Fin r × Fin d) ⊕ Fin d`. -/
private def splitStabIdx (r d : ℕ) : (Fin r × Fin d) ⊕ Fin d ≃ Fin (r + 1) × Fin d where
  toFun
    | Sum.inl (i, a) => (i.castSucc, a)
    | Sum.inr a => (Fin.last r, a)
  invFun p :=
    Fin.lastCases (Sum.inr p.2) (fun i => Sum.inl (i, p.2)) p.1
  left_inv
    | Sum.inl (i, a) => by simp
    | Sum.inr a => by simp
  right_inv := fun ⟨k, a⟩ => by
    cases k using Fin.lastCases <;> simp

/-- **Exact One-Step Stabilization Preservation of `foxRepDet`**:
`foxRepDet (extendPermRep ρ) (stabilizePresentation P) = foxRepDet ρ P`. -/
theorem foxRepDet_stabilizePresentation {r d : ℕ}
    (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) (P : BalancedPresentation r) :
    foxRepDet (extendPermRep ρ) (stabilizePresentation P) = foxRepDet ρ P := by
  unfold foxRepDet
  rw [← Matrix.det_reindex_self (splitStabIdx r d).symm
    (foxRepMatrix (extendPermRep ρ) (stabilizePresentation P))]
  let B : Matrix (Fin r × Fin d) (Fin d) ℤ := fun p b =>
    foxRepMatrix (extendPermRep ρ) (stabilizePresentation P) (p.1.castSucc, p.2) (Fin.last r, b)
  have hBlock :
      Matrix.reindex (splitStabIdx r d).symm (splitStabIdx r d).symm
          (foxRepMatrix (extendPermRep ρ) (stabilizePresentation P)) =
        Matrix.fromBlocks (foxRepMatrix ρ P) B 0 1 := by
    refine Matrix.ext fun x y => ?_
    rcases x with ⟨i, a⟩ | a <;> rcases y with ⟨j, b⟩ | b
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁]
      change foxRepRingHom (extendPermRep ρ)
          (foxDeriv j.castSucc (stabilizePresentation P i.castSucc)) a b =
        foxRepRingHom ρ (foxDeriv j (P i)) a b
      have hSlot : stabilizePresentation P i.castSucc = embedStabilize r (P i) := by
        simp [stabilizePresentation]
      rw [hSlot, foxDeriv_hom (embedStabilize r) (P i) j.castSucc, map_sum]
      have hTerm : ∀ k : Fin r,
          foxRepRingHom (extendPermRep ρ)
            (mapFreeGroupRing (embedStabilize r) (foxDeriv k (P i)) *
              foxDeriv j.castSucc (embedStabilize r (FreeGroup.of k))) =
            if k = j then foxRepRingHom ρ (foxDeriv k (P i)) else 0 := by
        intro k
        have hOf : embedStabilize r (FreeGroup.of k) = FreeGroup.of k.castSucc := by
          simp [embedStabilize]
        rw [hOf, foxDeriv_of]
        by_cases hkj : k = j
        · subst hkj
          simp [foxRepRingHom_extendPermRep_mapFreeGroupRing]
        · have hkj' : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_inj.mp h)
          simp [hkj, hkj']
      simp [hTerm]
    · rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      change foxRepRingHom (extendPermRep ρ)
        (foxDeriv j.castSucc (stabilizePresentation P (Fin.last r))) a b = 0
      have hSlot : stabilizePresentation P (Fin.last r) = FreeGroup.of (Fin.last r) := by
        simp [stabilizePresentation]
      have hNe : Fin.last r ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      rw [hSlot]
      simp [foxDeriv_of, hNe]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂]
      change foxRepRingHom (extendPermRep ρ)
        (foxDeriv (Fin.last r) (stabilizePresentation P (Fin.last r))) a b =
        (1 : Matrix (Fin d) (Fin d) ℤ) a b
      have hSlot : stabilizePresentation P (Fin.last r) = FreeGroup.of (Fin.last r) := by
        simp [stabilizePresentation]
      rw [hSlot]
      simp [foxDeriv_of]
  rw [hBlock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- **Exact `s`-Stabilization Preservation of `foxRepDet`**:
`foxRepDet (extendPermRepIter s ρ) (stabilizeIter s P) = foxRepDet ρ P` for all `r d s : ℕ`. -/
theorem foxRepDet_stabilizeIter {r d : ℕ} (s : ℕ)
    (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) (P : BalancedPresentation r) :
    foxRepDet (extendPermRepIter s ρ) (stabilizeIter s P) = foxRepDet ρ P := by
  induction s with
  | zero => rfl
  | succ k ih =>
    change foxRepDet (extendPermRep (extendPermRepIter k ρ))
      (stabilizePresentation (stabilizeIter k P)) = _
    rw [foxRepDet_stabilizePresentation, ih]

/-! ### Section 3: Full `ACEquiv` (Including `AC3`) Invariance on Finite Non-Abelian Quotients -/

lemma relators_trivial_extendPermRep {r d : ℕ} {ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)}
    {P : BalancedPresentation r} (hTriv : ∀ i : Fin r, ρ (P i) = 1) :
    ∀ k : Fin (r + 1), extendPermRep ρ (stabilizePresentation P k) = 1 := by
  intro k
  cases k using Fin.lastCases
  · simp [stabilizePresentation, extendPermRep]
  · rename_i i
    have hComp := DFunLike.congr_fun (extendPermRep_comp_embedStabilize ρ) (P i)
    simpa [stabilizePresentation, hTriv i] using hComp

lemma relators_trivial_extendPermRepIter {r d : ℕ} (s : ℕ)
    {ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)} {P : BalancedPresentation r}
    (hTriv : ∀ i : Fin r, ρ (P i) = 1) :
    ∀ k : Fin (r + s), extendPermRepIter s ρ (stabilizeIter s P k) = 1 := by
  induction s with
  | zero => exact hTriv
  | succ m ih => exact relators_trivial_extendPermRep ih

lemma relators_trivial_acStep {r d : ℕ} {ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)}
    {P Q : BalancedPresentation r} (hTriv : ∀ i : Fin r, ρ (P i) = 1) (hs : ACStep P Q) :
    ∀ i : Fin r, ρ (Q i) = 1 := by
  cases hs with
  | invert idx =>
    intro k
    by_cases hk : k = idx
    · subst hk; simp [updateRelator, hTriv]
    · simp [updateRelator, hk, hTriv]
  | mulRight idx jdx _ =>
    intro k
    by_cases hk : k = idx
    · subst hk; simp [updateRelator, hTriv]
    · simp [updateRelator, hk, hTriv]
  | conjGen idx gen sgn =>
    intro k
    by_cases hk : k = idx
    · subst hk
      rw [updateRelator_same, map_mul, map_mul, map_inv, hTriv k, mul_one, mul_inv_cancel]
    · simp [updateRelator, hk, hTriv]

theorem natAbs_foxRepDet_acStep_of_relators_trivial {r d : ℕ}
    {ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)} {P Q : BalancedPresentation r}
    (hTriv : ∀ i : Fin r, ρ (P i) = 1) (hs : ACStep P Q) :
    (foxRepDet ρ P).natAbs = (foxRepDet ρ Q).natAbs := by
  cases hs with
  | invert idx =>
    exact natAbs_foxRepDet_twoSidedNielsenEquiv ρ (.step (.invert P idx) (.refl _))
  | mulRight idx jdx hne =>
    exact natAbs_foxRepDet_twoSidedNielsenEquiv ρ (.step (.mulRight P idx jdx hne) (.refl _))
  | conjGen idx gen sgn =>
    let g := signedGen gen sgn
    let U := rowScaleMat idx (fgOf g)
    let V := rowScaleMat idx (fgOf g⁻¹)
    have hUV : foxMatrixRepHom ρ U * foxMatrixRepHom ρ V = 1 := by
      rw [← map_mul, rowScaleMat_mul_rowScaleMat idx (fgOf_mul_inv g), map_one]
    have hJac :
        (foxRepRingHom ρ).mapMatrix (foxJacobian (updateRelator P idx (g * P idx * g⁻¹))) =
          (foxRepRingHom ρ).mapMatrix (U * foxJacobian P) := by
      refine Matrix.ext fun a b => ?_
      change foxRepRingHom ρ (foxJacobian (updateRelator P idx (g * P idx * g⁻¹)) a b) =
        foxRepRingHom ρ ((U * foxJacobian P) a b)
      dsimp only [U]
      rw [rowScaleMat_mul_apply]
      by_cases ha : a = idx
      · subst ha
        simp only [↓reduceIte, foxJacobian, updateRelator_same, foxDeriv_conj, map_add, map_mul,
          map_sub, map_one, foxRepRingHom_fgOf]
        have hConjOne : ρ g * ρ (P a) * ρ g⁻¹ = 1 := by
          rw [hTriv a, mul_one, map_inv, mul_inv_cancel]
        rw [hConjOne, permMat_one, sub_self, zero_mul, add_zero]
      · simp only [ha, ↓reduceIte]
        dsimp only [foxJacobian]
        rw [updateRelator_other P _ ha]
    have hMat :
        foxRepMatrix ρ (updateRelator P idx (g * P idx * g⁻¹)) =
          foxMatrixRepHom ρ U * foxRepMatrix ρ P := by
      calc
        foxRepMatrix ρ (updateRelator P idx (g * P idx * g⁻¹))
          = flattenBlockRingHom r d
              ((foxRepRingHom ρ).mapMatrix (foxJacobian (updateRelator P idx (g * P idx * g⁻¹)))) := rfl
        _ = flattenBlockRingHom r d ((foxRepRingHom ρ).mapMatrix (U * foxJacobian P)) := by
              rw [hJac]
        _ = foxMatrixRepHom ρ U * foxRepMatrix ρ P := by
              change foxMatrixRepHom ρ (U * foxJacobian P) = _
              rw [map_mul]; rfl
    unfold foxRepDet
    rw [hMat]
    exact (natAbs_det_eq_of_left_unit hUV).symm

/-- **Full `ACEquiv` Invariance of `|(foxRepDet ρ P)|` on Finite Non-Abelian Quotients**:
Whenever `∀ i, ρ (P i) = 1`, `(foxRepDet ρ P).natAbs` is invariant under all three Andrews–Curtis
moves (`AC1`, `AC2`, and `AC3`, i.e. full `ACEquiv`). -/
theorem natAbs_foxRepDet_acEquiv_of_relators_trivial {r d : ℕ}
    {ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)} {P Q : BalancedPresentation r}
    (hTriv : ∀ i : Fin r, ρ (P i) = 1) (hAC : ACEquiv P Q) :
    (foxRepDet ρ P).natAbs = (foxRepDet ρ Q).natAbs := by
  induction hAC with
  | refl _ => rfl
  | @step A B C hs _ ih =>
    exact (natAbs_foxRepDet_acStep_of_relators_trivial hTriv hs).trans
      (ih (relators_trivial_acStep hTriv hs))

/-- **Master `s`-Stabilized Full `ACEquiv` Non-Abelian Quotient Obstruction Criterion**:
If `∀ i, ρ (P i) = 1` and `(foxRepDet ρ P).natAbs ≠ 1`, then for **every** `s : ℕ` and **every**
`φ : MulAut (FreeGroup (Fin (r + s)))`, `stabilizeIter s P` is **never** `ACEquiv` to
`applyAut φ (trivialPresentation (r + s))`! -/
theorem not_acEquiv_stabilizeIter_applyAut_trivial_of_foxRepDet_ne_one {r d : ℕ}
    {ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)} {P : BalancedPresentation r}
    (hTriv : ∀ i : Fin r, ρ (P i) = 1) (hNe : (foxRepDet ρ P).natAbs ≠ 1)
    (s : ℕ) (φ : MulAut (FreeGroup (Fin (r + s)))) :
    ¬ ACEquiv (stabilizeIter s P) (applyAut φ (trivialPresentation (r + s))) := by
  intro hAC
  have hInv := natAbs_foxRepDet_acEquiv_of_relators_trivial
    (relators_trivial_extendPermRepIter s hTriv) hAC
  rw [foxRepDet_stabilizeIter, natAbs_foxRepDet_applyAut_trivial] at hInv
  exact hNe hInv

/-- **Universal Non-Abelian Fox Fundamental-Identity Vanishing Theorem**:
Whenever `∀ i, ρ (P i) = 1` and some generator `j₀ : Fin r` moves some point `b₀ : Fin d`
(`ρ (FreeGroup.of j₀) b₀ ≠ b₀`), Fox's non-abelian Fundamental Identity constructs an explicit
non-zero integer kernel vector `w` (`w (j₀, b₀) = -1`) annihilated by `foxRepMatrix ρ P`, forcing
`foxRepDet ρ P = 0` in arbitrary rank `r` and degree `d`. -/
theorem foxRepDet_eq_zero_of_nontrivial_quotient {r d : ℕ}
    {ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)} {P : BalancedPresentation r}
    (hTriv : ∀ i : Fin r, ρ (P i) = 1)
    {j₀ : Fin r} {b₀ : Fin d} (hMove : ρ (FreeGroup.of j₀) b₀ ≠ b₀) :
    foxRepDet ρ P = 0 := by
  let w : Fin r × Fin d → ℤ := fun p =>
    permMat (ρ (FreeGroup.of p.1)) p.2 b₀ - (1 : Matrix (Fin d) (Fin d) ℤ) p.2 b₀
  have hw0 : w (j₀, b₀) = -1 := by
    dsimp only [w, permMat]
    simp [hMove]
  have hKer : (foxRepMatrix ρ P).mulVec w = 0 := by
    funext ⟨i, c⟩
    change (∑ x : Fin r × Fin d,
        foxRepRingHom ρ (foxDeriv x.1 (P i)) c x.2 * w x) = 0
    rw [Fintype.sum_prod_type]
    have hRow :
        (∑ j : Fin r, ∑ a : Fin d,
          foxRepRingHom ρ (foxDeriv j (P i)) c a *
            (permMat (ρ (FreeGroup.of j)) a b₀ - (1 : Matrix (Fin d) (Fin d) ℤ) a b₀)) =
        (foxRepRingHom ρ (∑ j : Fin r, foxDeriv j (P i) * (fgOf (FreeGroup.of j) - 1))) c b₀ := by
      rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_sub, map_one, foxRepRingHom_fgOf, Matrix.mul_apply]
      rfl
    rw [hRow, fox_fundamental_identity (P i), map_sub, map_one, foxRepRingHom_fgOf,
      hTriv i, permMat_one, sub_self, Matrix.zero_apply]
  have hAdj :
      ((foxRepMatrix ρ P).adjugate.mulVec ((foxRepMatrix ρ P).mulVec w)) (j₀, b₀) = 0 := by
    rw [hKer, Matrix.mulVec_zero]; rfl
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hAdj
  change foxRepDet ρ P * w (j₀, b₀) = 0 at hAdj
  rw [hw0] at hAdj
  omega

/-- **Corollary: Arbitrary-Rank `s`-Stabilized Full `ACEquiv` Non-Abelian Quotient Obstruction**:
Any balanced presentation `P` admitting a non-trivial finite permutation quotient (`∀ i, ρ(P i) = 1`
with `ρ(x_{j₀})(b₀) ≠ b₀`) has `foxRepDet ρ P = 0 ≠ ±1`, hence is never `s`-stabilized `ACEquiv`
to any `Aut(F_{r+s})` image of `trivialPresentation (r + s)` — even when `P` presents a perfect
group (`H₁ = 0`, `|augHom r (foxDetAb P)| = 1`) invisible to abelianized homology invariants. -/
theorem not_acEquiv_stabilizeIter_applyAut_trivial_of_nontrivial_quotient {r d : ℕ}
    {ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)} {P : BalancedPresentation r}
    (hTriv : ∀ i : Fin r, ρ (P i) = 1)
    {j₀ : Fin r} {b₀ : Fin d} (hMove : ρ (FreeGroup.of j₀) b₀ ≠ b₀)
    (s : ℕ) (φ : MulAut (FreeGroup (Fin (r + s)))) :
    ¬ ACEquiv (stabilizeIter s P) (applyAut φ (trivialPresentation (r + s))) := by
  refine not_acEquiv_stabilizeIter_applyAut_trivial_of_foxRepDet_ne_one hTriv ?_ s φ
  rw [foxRepDet_eq_zero_of_nontrivial_quotient hTriv hMove]
  decide

/-! ### Section 4: `O(N^3)` Unimodular Integer Row-Transvection Determinant Verifier -/

/-- Applies a single elementary integer row addition `row_i += c * row_j` to `M`. -/
def applyIntRowOp {N : ℕ} (op : Fin N × Fin N × ℤ) (M : Matrix (Fin N) (Fin N) ℤ) :
    Matrix (Fin N) (Fin N) ℤ :=
  fun a b => if a = op.1 then M op.1 b + op.2.2 * M op.2.1 b else M a b

/-- Folds a sequence of elementary integer row additions over `M`. -/
def applyIntRowOps {N : ℕ} (ops : List (Fin N × Fin N × ℤ)) (M : Matrix (Fin N) (Fin N) ℤ) :
    Matrix (Fin N) (Fin N) ℤ :=
  ops.foldl (fun acc op => applyIntRowOp op acc) M

lemma applyIntRowOp_eq_transvection_mul {N : ℕ} (op : Fin N × Fin N × ℤ)
    (M : Matrix (Fin N) (Fin N) ℤ) :
    applyIntRowOp op M = Matrix.transvection op.1 op.2.1 op.2.2 * M := by
  refine Matrix.ext fun a b => ?_
  dsimp only [applyIntRowOp, Matrix.transvection]
  rw [add_mul, one_mul, Matrix.add_apply]
  have hSingle : (Matrix.single op.1 op.2.1 op.2.2 * M) a b =
      if a = op.1 then op.2.2 * M op.2.1 b else 0 := by
    simp only [Matrix.mul_apply, Matrix.single]
    rw [Finset.sum_eq_single op.2.1]
    · by_cases ha : a = op.1
      · simp [ha]
      · have ha' : op.1 ≠ a := Ne.symm ha
        simp [ha, ha']
    · intro k _ hk; simp [Ne.symm hk]
    · intro hAbs; exact absurd (Finset.mem_univ _) hAbs
  rw [hSingle]
  by_cases ha : a = op.1
  · simp [ha]
  · simp [ha]

lemma det_applyIntRowOps {N : ℕ} :
    ∀ (ops : List (Fin N × Fin N × ℤ)) (M : Matrix (Fin N) (Fin N) ℤ),
      (∀ op ∈ ops, op.1 ≠ op.2.1) →
      (applyIntRowOps ops M).det = M.det
  | [], M, _ => rfl
  | op :: tl, M, hValid => by
    change (applyIntRowOps tl (applyIntRowOp op M)).det = M.det
    have hHead : op.1 ≠ op.2.1 := hValid op (List.mem_cons_self ..)
    have hTail : ∀ x ∈ tl, x.1 ≠ x.2.1 := fun x hx => hValid x (List.mem_cons_of_mem _ hx)
    rw [det_applyIntRowOps tl (applyIntRowOp op M) hTail, applyIntRowOp_eq_transvection_mul,
      Matrix.det_mul, Matrix.det_transvection_of_ne op.1 op.2.1 hHead op.2.2, one_mul]

/-- Fast `O(N^3)` decidable integer determinant certificate via unimodular row reduction to
upper-triangular form. -/
theorem det_eq_of_rowOps_upperTriangular {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (ops : List (Fin N × Fin N × ℤ)) (target : ℤ)
    (hValid : ∀ op ∈ ops, op.1 ≠ op.2.1)
    (hUpper : ∀ a b : Fin N, b < a → applyIntRowOps ops M a b = 0)
    (hDiag : (∏ i : Fin N, applyIntRowOps ops M i i) = target) :
    M.det = target := by
  rw [← det_applyIntRowOps ops M hValid]
  have hTri : (applyIntRowOps ops M).IsUpperTriangular := fun a b hba => hUpper a b hba
  rw [Matrix.det_of_isUpperTriangular hTri, hDiag]

/-- Reindexes `foxRepMatrix ρ P` onto `Fin (r * d)` preserving the integer determinant. -/
noncomputable def foxRepMatrixFlat {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (P : BalancedPresentation r) : Matrix (Fin (r * d)) (Fin (r * d)) ℤ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (foxRepMatrix ρ P)

lemma det_foxRepMatrixFlat {r d : ℕ} (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    (P : BalancedPresentation r) :
    (foxRepMatrixFlat ρ P).det = foxRepDet ρ P :=
  Matrix.det_reindex_self finProdFinEquiv (foxRepMatrix ρ P)

end TruthMines.AndrewsCurtisConjecture
