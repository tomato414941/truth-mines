module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Finite Abelian Group Fourier Diagonalization, Circulant Matrices, and Rank-1 Shift Identities

Reusable pure-kernel foundations for finite abelian group determinants, circulant matrices,
and character-theoretic Fourier analysis over arbitrary commutative rings:

* `groupConv`, `groupConvOne`, `groupConvMatrix`, `circulantMatrix`: convolution and group-matrix
  algebra on any finite `AddCommGroup G` over any `CommRing R`, including `AddEquiv` determinant
  invariance (`det_groupConvMatrix_comp_addEquiv`),
* `mul_det_add_const_of_row_sum` & `det_add_const_of_row_sum_eq_card`: universal rank-1 constant-shift
  determinant identity `s * det(M + c • J) = (s + |G| * c) * det M` for any matrix with constant
  row sum `s`,
* `exists_charZero_primitiveRoot_pos`, `prod_one_sub_pow_isPrimitiveRoot`,
  `sum_zmod_pow_isPrimitiveRoot`: general `N > 0` cyclotomic primitive-root existence, norm
  product `∏_{j=1}^{N-1} (1 - ω^j) = N`, and 1D character orthogonality,
* `OrthogonalCharacterPairing G R`: abstract orthogonal character pairing closed under cyclic
  primitive roots (`ofZModPrimitiveRoot`), binary products (`prod`), and finite indexed products
  (`pi`), yielding Fourier evaluation, convolution-to-product, inversion, Parseval, and the
  **fraction-free Dedekind–Frobenius determinant theorem** `pow_card_mul_det_groupConvMatrix`
  together with `NoZeroDivisors` and integer-retraction corollaries.
-/

@[expose] public section

namespace TruthMines.Core

open scoped BigOperators
open Finset Matrix Polynomial

/-! ## Group Convolution, Group Matrices, and `AddEquiv` Determinant Invariance -/

/-- Convolution `(u * v)(t) = ∑ x : G, u x * v (t - x)` on a finite additive abelian group. -/
def groupConv {G R : Type*} [AddCommGroup G] [Fintype G] [CommRing R] (u v : G → R) (t : G) : R :=
  ∑ x : G, u x * v (t - x)

/-- Convolution identity `1₀(g) = if g = 0 then 1 else 0`. -/
def groupConvOne {G R : Type*} [Zero G] [DecidableEq G] [Zero R] [One R] (g : G) : R :=
  if g = 0 then 1 else 0

/-- The `|G| × |G|` group matrix `M_G(v)_{g, h} = v (g - h)`. -/
def groupConvMatrix {G R : Type*} [AddGroup G] (v : G → R) : Matrix G G R :=
  Matrix.of fun g h => v (g - h)

/-- Circulant matrix on `ZMod N` induced by `v : ZMod N → R`. -/
abbrev circulantMatrix {N : ℕ} {R : Type*} (v : ZMod N → R) : Matrix (ZMod N) (ZMod N) R :=
  groupConvMatrix v

@[simp]
theorem groupConvMatrix_apply {G R : Type*} [AddGroup G] (v : G → R) (g h : G) :
    groupConvMatrix v g h = v (g - h) := rfl

theorem groupConv_comm {G R : Type*} [AddCommGroup G] [Fintype G] [CommRing R]
    (u v : G → R) : groupConv u v = groupConv v u := by
  funext t
  unfold groupConv
  refine Fintype.sum_equiv (Equiv.subLeft t)
    (fun x => u x * v (t - x)) (fun y => v y * u (t - y)) fun x => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

theorem groupConvMatrix_mul {G R : Type*} [AddCommGroup G] [Fintype G] [CommRing R]
    (u v : G → R) :
    groupConvMatrix u * groupConvMatrix v = groupConvMatrix (groupConv u v) := by
  ext g h
  simp only [Matrix.mul_apply, groupConvMatrix_apply, groupConv]
  refine Fintype.sum_equiv (Equiv.subLeft g)
    (fun k => u (g - k) * v (k - h)) (fun x => u x * v (g - h - x)) fun k => ?_
  simp only [Equiv.subLeft_apply]
  congr 2
  abel

theorem groupConvMatrix_row_sum {G R : Type*} [AddGroup G] [Fintype G] [CommRing R]
    (v : G → R) (g : G) :
    ∑ h : G, groupConvMatrix v g h = ∑ x : G, v x := by
  unfold groupConvMatrix
  refine Fintype.sum_equiv (Equiv.subLeft g) (fun h => v (g - h)) v (fun _ => rfl)

theorem groupConvMatrix_col_sum {G R : Type*} [AddGroup G] [Fintype G] [CommRing R]
    (v : G → R) (h : G) :
    ∑ g : G, groupConvMatrix v g h = ∑ x : G, v x := by
  unfold groupConvMatrix
  refine Fintype.sum_equiv (Equiv.subRight h) (fun g => v (g - h)) v (fun _ => rfl)

theorem groupConvMatrix_reindex_addEquiv {G H R : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (v : H → R) :
    groupConvMatrix (v ∘ e) = Matrix.reindex e.toEquiv.symm e.toEquiv.symm (groupConvMatrix v) := by
  ext g h
  simp [groupConvMatrix, Function.comp_apply, map_sub]

theorem det_groupConvMatrix_comp_addEquiv {G H R : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup H] [Fintype H] [DecidableEq H] [CommRing R]
    (e : G ≃+ H) (v : H → R) :
    (groupConvMatrix (v ∘ e)).det = (groupConvMatrix v).det := by
  rw [groupConvMatrix_reindex_addEquiv, Matrix.det_reindex_self]

/-! ## Rank-1 Constant-Shift Determinant Identity for Constant-Row-Sum Matrices -/

section ConstantRowSumShift

private def zeroComplEquiv (G : Type*) [Zero G] [DecidableEq G] :
    Unit ⊕ {g : G // g ≠ 0} ≃ G where
  toFun
    | Sum.inl () => 0
    | Sum.inr g => g.1
  invFun g := if h : g = 0 then Sum.inl () else Sum.inr ⟨g, h⟩
  left_inv
    | Sum.inl () => by simp
    | Sum.inr ⟨g, hg⟩ => by simp [hg]
  right_inv g := by by_cases h : g = 0 <;> simp [h]

/-- Adding a uniform constant `c` to every entry of a `|G| × |G|` matrix `M` with constant row
sum `s` scales its determinant according to `s * det(M + c • J) = (s + |G| * c) * det M`. -/
theorem mul_det_add_const_of_row_sum {G R : Type*} [Zero G] [Fintype G] [DecidableEq G]
    [CommRing R] (M : Matrix G G R) (s c : R)
    (hrow : ∀ g : G, ∑ h : G, M g h = s) :
    s * (Matrix.of (fun g h : G => M g h + c)).det =
      (s + (Fintype.card G : R) * c) * M.det := by
  let e := zeroComplEquiv G
  let P : Matrix G G R := Matrix.of fun g h =>
    if h = 0 then 1 else if g = h then 1 else 0
  let Q : Matrix G G R := Matrix.of fun g x =>
    if g = 0 then (if x = 0 then 1 else 0)
    else (if x = g then 1 else if x = 0 then -1 else 0)
  have hP_det : P.det = 1 := by
    rw [← Matrix.det_reindex_self e.symm P]
    have hblk : Matrix.reindex e.symm e.symm P =
        Matrix.fromBlocks (1 : Matrix Unit Unit R) (0 : Matrix Unit {g : G // g ≠ 0} R)
          (Matrix.of fun (_ : {g : G // g ≠ 0}) (_ : Unit) => (1 : R))
          (1 : Matrix {g : G // g ≠ 0} {g : G // g ≠ 0} R) := by
      ext i j
      cases i with
      | inl u =>
        cases u; cases j with
        | inl v => cases v; simp [P, e, zeroComplEquiv]
        | inr h =>
          have h0h : (0 : G) ≠ h.1 := Ne.symm h.2
          simp [P, e, zeroComplEquiv, h.2, h0h]
      | inr g =>
        cases j with
        | inl v => cases v; simp [P, e, zeroComplEquiv]
        | inr h =>
          by_cases hgh : g.1 = h.1
          · have hsub : g = h := Subtype.ext hgh
            subst hsub; simp [P, e, zeroComplEquiv, g.2]
          · have hsub : g ≠ h := fun heq => hgh (congrArg Subtype.val heq)
            simp [P, e, zeroComplEquiv, h.2, hgh, Matrix.one_apply_ne hsub]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hQ_det : Q.det = 1 := by
    rw [← Matrix.det_reindex_self e.symm Q]
    have hblk : Matrix.reindex e.symm e.symm Q =
        Matrix.fromBlocks (1 : Matrix Unit Unit R) (0 : Matrix Unit {g : G // g ≠ 0} R)
          (Matrix.of fun (_ : {g : G // g ≠ 0}) (_ : Unit) => (-1 : R))
          (1 : Matrix {g : G // g ≠ 0} {g : G // g ≠ 0} R) := by
      ext i j
      cases i with
      | inl u =>
        cases u; cases j with
        | inl v => cases v; simp [Q, e, zeroComplEquiv]
        | inr h => simp [Q, e, zeroComplEquiv, h.2]
      | inr g =>
        cases j with
        | inl v =>
          cases v
          have h0g : (0 : G) ≠ g.1 := Ne.symm g.2
          simp [Q, e, zeroComplEquiv, g.2, h0g]
        | inr h =>
          by_cases hgh : g.1 = h.1
          · have hsub : g = h := Subtype.ext hgh
            subst hsub; simp [Q, e, zeroComplEquiv, g.2]
          · have hsub : g ≠ h := fun heq => hgh (congrArg Subtype.val heq)
            simp [Q, e, zeroComplEquiv, g.2, h.2, Ne.symm hgh, Matrix.one_apply_ne hsub]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let A : Matrix G G R := Matrix.of fun g h => M g h + c
  have hrowA : ∀ g : G, ∑ h : G, A g h = s + (Fintype.card G : R) * c := by
    intro g
    simp only [A, Matrix.of_apply, Finset.sum_add_distrib, hrow g, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  let B : Matrix G G R := Q * M * P
  let C : Matrix G G R := Q * A * P
  have hB_eq : ∀ i j : G, B i j =
      if j = 0 then (if i = 0 then s else 0)
      else (if i = 0 then M 0 j else M i j - M 0 j) := by
    intro i j
    have hMP (x : G) : (M * P) x j = if j = 0 then s else M x j := by
      rw [Matrix.mul_apply]
      by_cases hj : j = 0
      · subst hj
        have : ∀ h : G, M x h * P h 0 = M x h := fun h => by simp [P]
        simp_rw [this]
        simpa using hrow x
      · have : ∀ h : G, M x h * P h j = (if h = j then M x j else 0) := by
          intro h
          by_cases hhj : h = j
          · subst hhj; simp [P, hj]
          · simp [P, hj, hhj]
        simp_rw [this]
        simp [hj]
    dsimp only [B]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hMP]
    by_cases hi : i = 0
    · subst hi
      have : ∀ x : G, Q 0 x * (if j = 0 then s else M x j) =
          (if x = 0 then (if j = 0 then s else M 0 j) else 0) := by
        intro x
        by_cases hx : x = 0
        · subst hx; simp [Q]
        · simp [Q, hx]
      simp_rw [this]
      simp
    · have : ∀ x : G, Q i x * (if j = 0 then s else M x j) =
          (if x = i then (if j = 0 then s else M i j)
           else if x = 0 then -(if j = 0 then s else M 0 j) else 0) := by
        intro x
        by_cases hxi : x = i
        · subst hxi; simp [Q, hi]
        · by_cases hx0 : x = 0
          · subst hx0; simp [Q, hi, Ne.symm hi]; split_ifs <;> ring
          · simp [Q, hi, hxi, hx0]
      simp_rw [this]
      have sum_split :
          (∑ x : G, (if x = i then (if j = 0 then s else M i j)
            else if x = 0 then -(if j = 0 then s else M 0 j) else 0)) =
            (if j = 0 then s else M i j) + -(if j = 0 then s else M 0 j) := by
        rw [← Finset.add_sum_erase (Finset.univ) (fun x : G =>
            if x = i then (if j = 0 then s else M i j)
            else if x = 0 then -(if j = 0 then s else M 0 j) else 0) (Finset.mem_univ i)]
        have hi0 : (i : G) ≠ 0 := hi
        simp only [↓reduceIte]
        have herase :
            (∑ x ∈ Finset.univ.erase i,
              if x = i then (if j = 0 then s else M i j)
              else if x = 0 then -(if j = 0 then s else M 0 j) else 0) =
              -(if j = 0 then s else M 0 j) := by
          rw [Finset.sum_eq_single 0]
          · have h0i : (0 : G) ≠ i := Ne.symm hi0
            simp [h0i]
          · intro x hx hx0
            have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
            simp [hxi, hx0]
          · intro h0mem
            exfalso
            exact h0mem (Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ 0⟩)
        rw [herase]
      rw [sum_split]
      by_cases hj : j = 0
      · subst hj; simp [hi]
      · simp [hi, hj, sub_eq_add_neg]
  have hC_eq : ∀ i j : G, C i j =
      if j = 0 then (if i = 0 then s + (Fintype.card G : R) * c else 0)
      else (if i = 0 then M 0 j + c else M i j - M 0 j) := by
    intro i j
    have hAP (x : G) : (A * P) x j = if j = 0 then s + (Fintype.card G : R) * c else A x j := by
      rw [Matrix.mul_apply]
      by_cases hj : j = 0
      · subst hj
        have : ∀ h : G, A x h * P h 0 = A x h := fun h => by simp [P]
        simp_rw [this]
        simpa using hrowA x
      · have : ∀ h : G, A x h * P h j = (if h = j then A x j else 0) := by
          intro h
          by_cases hhj : h = j
          · subst hhj; simp [P, hj]
          · simp [P, hj, hhj]
        simp_rw [this]
        simp [hj]
    dsimp only [C]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hAP]
    by_cases hi : i = 0
    · subst hi
      have : ∀ x : G, Q 0 x *
          (if j = 0 then s + (Fintype.card G : R) * c else A x j) =
          (if x = 0 then (if j = 0 then s + (Fintype.card G : R) * c else A 0 j) else 0) := by
        intro x
        by_cases hx : x = 0
        · subst hx; simp [Q]
        · simp [Q, hx]
      simp_rw [this]
      simp [A]
    · have : ∀ x : G, Q i x *
          (if j = 0 then s + (Fintype.card G : R) * c else A x j) =
          (if x = i then (if j = 0 then s + (Fintype.card G : R) * c else A i j)
           else if x = 0 then -(if j = 0 then s + (Fintype.card G : R) * c else A 0 j) else 0) := by
        intro x
        by_cases hxi : x = i
        · subst hxi; simp [Q, hi]
        · by_cases hx0 : x = 0
          · subst hx0; simp [Q, hi, Ne.symm hi]; split_ifs <;> ring
          · simp [Q, hi, hxi, hx0]
      simp_rw [this]
      have sum_split :
          (∑ x : G, (if x = i then (if j = 0 then s + (Fintype.card G : R) * c else A i j)
            else if x = 0 then -(if j = 0 then s + (Fintype.card G : R) * c else A 0 j) else 0)) =
            (if j = 0 then s + (Fintype.card G : R) * c else A i j) +
              -(if j = 0 then s + (Fintype.card G : R) * c else A 0 j) := by
        rw [← Finset.add_sum_erase (Finset.univ) (fun x : G =>
            if x = i then (if j = 0 then s + (Fintype.card G : R) * c else A i j)
            else if x = 0 then -(if j = 0 then s + (Fintype.card G : R) * c else A 0 j) else 0)
            (Finset.mem_univ i)]
        have hi0 : (i : G) ≠ 0 := hi
        simp only [↓reduceIte]
        have herase :
            (∑ x ∈ Finset.univ.erase i,
              if x = i then (if j = 0 then s + (Fintype.card G : R) * c else A i j)
              else if x = 0 then -(if j = 0 then s + (Fintype.card G : R) * c else A 0 j) else 0) =
              -(if j = 0 then s + (Fintype.card G : R) * c else A 0 j) := by
          rw [Finset.sum_eq_single 0]
          · have h0i : (0 : G) ≠ i := Ne.symm hi0
            simp [h0i]
          · intro x hx hx0
            have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
            simp [hxi, hx0]
          · intro h0mem
            exfalso
            exact h0mem (Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ 0⟩)
        rw [herase]
      rw [sum_split]
      by_cases hj : j = 0
      · subst hj; simp [hi]
      · simp [hi, hj, A, sub_eq_add_neg]
  let D : Matrix {g : G // g ≠ 0} {g : G // g ≠ 0} R :=
    Matrix.of fun g h => M g.1 h.1 - M 0 h.1
  have hB_det : B.det = s * D.det := by
    rw [← Matrix.det_reindex_self e.symm B]
    have hblk : Matrix.reindex e.symm e.symm B =
        Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => s)
          (Matrix.of fun (_ : Unit) (h : {g : G // g ≠ 0}) => M 0 h.1)
          (0 : Matrix {g : G // g ≠ 0} Unit R) D := by
      ext i j
      cases i with
      | inl u =>
        cases u; cases j with
        | inl v => cases v; simp [e, zeroComplEquiv, hB_eq 0 0]
        | inr h => simp [e, zeroComplEquiv, hB_eq 0 h.1, h.2]
      | inr g =>
        cases j with
        | inl v => cases v; simp [e, zeroComplEquiv, hB_eq g.1 0, g.2]
        | inr h => simp [e, zeroComplEquiv, hB_eq g.1 h.1, g.2, h.2, D]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁]
    simp [Matrix.det_unique]
  have hC_det : C.det = (s + (Fintype.card G : R) * c) * D.det := by
    rw [← Matrix.det_reindex_self e.symm C]
    have hblk : Matrix.reindex e.symm e.symm C =
        Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => s + (Fintype.card G : R) * c)
          (Matrix.of fun (_ : Unit) (h : {g : G // g ≠ 0}) => M 0 h.1 + c)
          (0 : Matrix {g : G // g ≠ 0} Unit R) D := by
      ext i j
      cases i with
      | inl u =>
        cases u; cases j with
        | inl v => cases v; simp [e, zeroComplEquiv, hC_eq 0 0]
        | inr h => simp [e, zeroComplEquiv, hC_eq 0 h.1, h.2]
      | inr g =>
        cases j with
        | inl v => cases v; simp [e, zeroComplEquiv, hC_eq g.1 0, g.2]
        | inr h => simp [e, zeroComplEquiv, hC_eq g.1 h.1, g.2, h.2, D]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁]
    simp [Matrix.det_unique]
  have hB_eq_M : B.det = M.det := by
    dsimp [B]
    rw [Matrix.det_mul, Matrix.det_mul, hQ_det, hP_det, one_mul, mul_one]
  have hC_eq_A : C.det = A.det := by
    dsimp [C]
    rw [Matrix.det_mul, Matrix.det_mul, hQ_det, hP_det, one_mul, mul_one]
  calc
    s * A.det = s * C.det := by rw [hC_eq_A]
    _ = s * ((s + (Fintype.card G : R) * c) * D.det) := by rw [hC_det]
    _ = (s + (Fintype.card G : R) * c) * (s * D.det) := by ring
    _ = (s + (Fintype.card G : R) * c) * M.det := by rw [← hB_det, hB_eq_M]

/-- When a matrix `M : Matrix G G R` has constant row sum `|G|`, adding `c` to every entry scales
its determinant by `(1 + c)` (provided `(|G| : R)` is non-zero-divisor, e.g. `ℤ`). -/
theorem det_add_const_of_row_sum_eq_card {G : Type*} [Zero G] [Fintype G] [Nonempty G]
    [DecidableEq G] (M : Matrix G G ℤ) (c : ℤ)
    (hrow : ∀ g : G, ∑ h : G, M g h = (Fintype.card G : ℤ)) :
    (Matrix.of (fun g h : G => M g h + c)).det = (1 + c) * M.det := by
  have hmul := mul_det_add_const_of_row_sum M (Fintype.card G : ℤ) c hrow
  have hcard_ne : (Fintype.card G : ℤ) ≠ 0 := by positivity
  have hmul' : (Fintype.card G : ℤ) * (Matrix.of (fun g h : G => M g h + c)).det =
      (Fintype.card G : ℤ) * ((1 + c) * M.det) := by
    rw [hmul]; ring
  exact mul_left_cancel₀ hcard_ne hmul'

end ConstantRowSumShift

/-! ## General Cyclotomic Primitive-Root Identities (`N > 0`) -/

/-- Existence of a characteristic-zero field extension of `ℚ` containing a primitive `N`-th root
of unity for any `N > 0`. -/
theorem exists_charZero_primitiveRoot_pos (N : ℕ) (hN : 0 < N) :
    ∃ ω : (Polynomial.cyclotomic N ℚ).SplittingField, IsPrimitiveRoot ω N := by
  have : NeZero N := ⟨hN.ne'⟩
  have hdeg_ne : (Polynomial.cyclotomic N ℚ).degree ≠ 0 :=
    (Polynomial.degree_cyclotomic_pos N ℚ hN).ne'
  obtain ⟨ω, hω⟩ := Polynomial.Splits.exists_eval_eq_zero
    (Polynomial.SplittingField.splits (Polynomial.cyclotomic N ℚ))
    (by rwa [Polynomial.degree_map])
  rw [Polynomial.eval_map, ← Polynomial.eval_map, ← Polynomial.IsRoot.def,
    Polynomial.map_cyclotomic, Polynomial.isRoot_cyclotomic_iff] at hω
  exact ⟨ω, hω⟩

/-- For any `N > 0` and any primitive `N`-th root of unity `ω` in a field `K`,
`∏_{j ∈ (range N).erase 0} (1 - ω^j) = N`. -/
theorem prod_one_sub_pow_isPrimitiveRoot {K : Type*} [Field K] {N : ℕ} (hN : 0 < N)
    {ω : K} (hω : IsPrimitiveRoot ω N) :
    (∏ j ∈ (Finset.range N).erase 0, (1 - ω ^ j)) = (N : K) := by
  classical
  let P₁ : K[X] := X ^ N - 1
  let P₂ : K[X] := ∏ c ∈ Finset.range N, (X - C (ω ^ c))
  have hmon₁ : P₁.Monic := by
    simpa [P₁] using Polynomial.monic_X_pow_sub_C (1 : K) hN.ne'
  have hdeg₁ : P₁.natDegree = N := by
    simpa [P₁] using Polynomial.natDegree_X_pow_sub_C (n := N) (r := (1 : K))
  have hmon₂ : P₂.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C (ω ^ c)
  have hdeg₂ : P₂.natDegree = N := by
    dsimp only [P₂]
    rw [Polynomial.natDegree_prod_of_monic (h := fun c _ => Polynomial.monic_X_sub_C (ω ^ c))]
    have hterm : ∀ c ∈ Finset.range N, (X - C (ω ^ c)).natDegree = 1 :=
      fun c _ => Polynomial.natDegree_X_sub_C (ω ^ c)
    rw [Finset.sum_congr rfl hterm]
    simp
  have hP_eq : P₁ = P₂ := by
    by_contra hne
    have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (P₁ - P₂).natDegree < N := by
      refine (Polynomial.natDegree_lt_iff_degree_lt hsub_ne).mpr ?_
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.coeff_sub, sub_eq_zero]
      rcases lt_or_eq_of_le hm with hgt | rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · have hc1 : P₁.coeff N = P₁.leadingCoeff := by rw [← hdeg₁]; rfl
        have hc2 : P₂.coeff N = P₂.leadingCoeff := by rw [← hdeg₂]; rfl
        rw [hc1, hc2, hmon₁.leadingCoeff, hmon₂.leadingCoeff]
    let S : Finset K := (Finset.range N).image (fun c => ω ^ c)
    have hS_card : S.card = N := by
      dsimp only [S]
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range N
      · intro a ha b hb hab
        exact hω.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    have hS_roots : S.val ≤ (P₁ - P₂).roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro z hz
      have hz_mem : z ∈ S := hz
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
      rcases Finset.mem_image.mp hz_mem with ⟨c, hc, rfl⟩
      have hev₁ : P₁.eval (ω ^ c) = 0 := by
        simp only [P₁, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        rw [← pow_mul, mul_comm c N, pow_mul, hω.pow_eq_one, one_pow, sub_self]
      have hev₂ : P₂.eval (ω ^ c) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hc (by simp)
      rw [hev₁, hev₂]
    have hcard_le : S.card ≤ (P₁ - P₂).natDegree :=
      le_trans (Multiset.card_le_card hS_roots) (Polynomial.card_roots' _)
    omega
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  have hP₂_split : P₂ = (X - 1) * ∏ c ∈ (Finset.range N).erase 0, (X - C (ω ^ c)) := by
    dsimp only [P₂]
    rw [← Finset.mul_prod_erase _ _ h0_mem]
    simp
  have hP₁_split : P₁ = (X - 1) * (∑ j ∈ Finset.range N, X ^ j) := by
    dsimp only [P₁]
    rw [mul_comm, geom_sum_mul]
  have hXm1_ne : (X - 1 : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hquot : (∏ c ∈ (Finset.range N).erase 0, (X - C (ω ^ c))) =
      ∑ j ∈ Finset.range N, X ^ j := by
    apply mul_left_cancel₀ hXm1_ne
    rw [← hP₂_split, ← hP₁_split, hP_eq]
  have heval := congrArg (Polynomial.eval (1 : K)) hquot
  rw [Polynomial.eval_prod, Polynomial.eval_finsetSum] at heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
    one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at heval
  exact heval

/-- 1D character orthogonality on `ZMod N` for any `N > 0` and primitive `N`-th root `ω`. -/
theorem sum_zmod_pow_isPrimitiveRoot {K : Type*} [Field K] {N : ℕ} [NeZero N]
    {ω : K} (hω : IsPrimitiveRoot ω N) (δ : ZMod N) :
    (∑ x : ZMod N, ω ^ (δ * x).val) = if δ = 0 then (N : K) else 0 := by
  have hpow_mod : ∀ n : ℕ, ω ^ (n % N) = ω ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  by_cases hδ : δ = 0
  · subst hδ
    simp [ZMod.card]
  · simp only [hδ, ↓reduceIte]
    let ξ : K := ω ^ δ.val
    have hξ_ne : ξ - 1 ≠ 0 := by
      intro h0
      have h1 : ω ^ δ.val = 1 := sub_eq_zero.mp h0
      have hdvd : N ∣ δ.val := (hω.pow_eq_one_iff_dvd δ.val).mp h1
      have hpos : 0 < δ.val := Nat.pos_of_ne_zero fun hz => hδ ((ZMod.val_eq_zero δ).mp hz)
      have := Nat.le_of_dvd hpos hdvd
      have := ZMod.val_lt δ
      omega
    have hξ_pow : ξ ^ N = 1 := by
      dsimp only [ξ]
      rw [← pow_mul, mul_comm δ.val N, pow_mul, hω.pow_eq_one, one_pow]
    have hbij : (∑ x : ZMod N, ω ^ (δ * x).val) = ∑ j ∈ Finset.range N, ξ ^ j := by
      refine Finset.sum_bij (fun (x : ZMod N) _ => x.val) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro x₁ _ x₂ _ h; exact ZMod.val_injective N h
      · intro j hj
        exact ⟨(j : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
      · intro x _
        dsimp only [ξ]
        rw [ZMod.val_mul, hpow_mod, pow_mul]
    rw [hbij]
    apply mul_right_cancel₀ hξ_ne
    rw [geom_sum_mul, hξ_pow, sub_self, zero_mul]

/-! ## General `OrthogonalCharacterPairing`, Fourier Inversion, and Dedekind–Frobenius -/

/-- A symmetric/bicharacter orthogonal pairing `χ : G → G → R` on a finite additive abelian
group `G` with values in a commutative ring `R`, closed under products and finite pi types. -/
structure OrthogonalCharacterPairing (G R : Type*)
    [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing R] where
  chi : G → G → R
  chi_zero_left : ∀ ψ : G, chi 0 ψ = 1
  chi_zero_right : ∀ g : G, chi g 0 = 1
  chi_add_left : ∀ g₁ g₂ ψ : G, chi (g₁ + g₂) ψ = chi g₁ ψ * chi g₂ ψ
  chi_add_right : ∀ g ψ₁ ψ₂ : G, chi g (ψ₁ + ψ₂) = chi g ψ₁ * chi g ψ₂
  orth : ∀ δ : G, (∑ g : G, chi g δ) = if δ = 0 then (Fintype.card G : R) else 0
  orth_left : ∀ g : G, (∑ ψ : G, chi g ψ) = if g = 0 then (Fintype.card G : R) else 0

namespace OrthogonalCharacterPairing

section Basic

variable {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing R]
variable (P : OrthogonalCharacterPairing G R)

@[simp]
theorem chi_neg_mul_chi_left (g ψ : G) : P.chi (-g) ψ * P.chi g ψ = 1 := by
  rw [← P.chi_add_left, neg_add_cancel, P.chi_zero_left]

@[simp]
theorem chi_mul_chi_neg_left (g ψ : G) : P.chi g ψ * P.chi (-g) ψ = 1 := by
  rw [← P.chi_add_left, add_neg_cancel, P.chi_zero_left]

@[simp]
theorem chi_neg_mul_chi_right (g ψ : G) : P.chi g (-ψ) * P.chi g ψ = 1 := by
  rw [← P.chi_add_right, neg_add_cancel, P.chi_zero_right]

@[simp]
theorem chi_mul_chi_neg_right (g ψ : G) : P.chi g ψ * P.chi g (-ψ) = 1 := by
  rw [← P.chi_add_right, add_neg_cancel, P.chi_zero_right]

theorem chi_neg_eq_chi_neg (g ψ : G) : P.chi (-g) ψ = P.chi g (-ψ) := by
  calc
    P.chi (-g) ψ = P.chi (-g) ψ * (P.chi g ψ * P.chi g (-ψ)) := by
      rw [P.chi_mul_chi_neg_right, mul_one]
    _ = (P.chi (-g) ψ * P.chi g ψ) * P.chi g (-ψ) := by ring
    _ = P.chi g (-ψ) := by rw [P.chi_neg_mul_chi_left, one_mul]

theorem chi_sub_left (g₁ g₂ ψ : G) : P.chi (g₁ - g₂) ψ = P.chi g₁ ψ * P.chi (-g₂) ψ := by
  rw [sub_eq_add_neg, P.chi_add_left]

theorem chi_sub_right (g ψ₁ ψ₂ : G) : P.chi g (ψ₁ - ψ₂) = P.chi g ψ₁ * P.chi g (-ψ₂) := by
  rw [sub_eq_add_neg, P.chi_add_right]

theorem orth_sub_right (ψ χ : G) :
    (∑ g : G, P.chi (-g) ψ * P.chi g χ) = if ψ = χ then (Fintype.card G : R) else 0 := by
  have hstep : ∀ g : G, P.chi (-g) ψ * P.chi g χ = P.chi g (χ - ψ) := by
    intro g
    rw [P.chi_neg_eq_chi_neg, P.chi_sub_right, mul_comm]
  simp_rw [hstep, P.orth (χ - ψ)]
  by_cases h : ψ = χ
  · subst h; simp
  · have hne : χ - ψ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hne]

theorem orth_sub_left (g h : G) :
    (∑ ψ : G, P.chi g ψ * P.chi (-h) ψ) = if g = h then (Fintype.card G : R) else 0 := by
  have hstep : ∀ ψ : G, P.chi g ψ * P.chi (-h) ψ = P.chi (g - h) ψ := by
    intro ψ
    rw [P.chi_sub_left]
  simp_rw [hstep, P.orth_left (g - h)]
  by_cases heq : g = h
  · subst heq; simp
  · have hne : g - h ≠ 0 := sub_ne_zero.mpr heq
    simp [heq, hne]

/-! ### Fourier Evaluation, Convolution, Inversion, and Parseval -/

/-- The Fourier evaluation `v̂(ψ) = ∑ g : G, v g * P.chi g ψ`. -/
def fourierEval (v : G → R) (ψ : G) : R :=
  ∑ g : G, v g * P.chi g ψ

@[simp]
theorem fourierEval_zero_right (v : G → R) :
    P.fourierEval v 0 = ∑ g : G, v g := by
  simp [fourierEval, P.chi_zero_right]

@[simp]
theorem fourierEval_one (ψ : G) :
    P.fourierEval (groupConvOne (G := G) (R := R)) ψ = 1 := by
  simp [fourierEval, groupConvOne, P.chi_zero_left]

@[simp]
theorem fourierEval_add (u v : G → R) (ψ : G) :
    P.fourierEval (fun g => u g + v g) ψ = P.fourierEval u ψ + P.fourierEval v ψ := by
  simp [fourierEval, add_mul, Finset.sum_add_distrib]

@[simp]
theorem fourierEval_smul (c : R) (v : G → R) (ψ : G) :
    P.fourierEval (fun g => c * v g) ψ = c * P.fourierEval v ψ := by
  simp [fourierEval, mul_assoc, Finset.mul_sum]

theorem fourierEval_conv (u v : G → R) (ψ : G) :
    P.fourierEval (groupConv u v) ψ = P.fourierEval u ψ * P.fourierEval v ψ := by
  unfold fourierEval groupConv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ x : G, (∑ t : G, u x * v (t - x) * P.chi t ψ) =
      u x * P.chi x ψ * ∑ y : G, v y * P.chi y ψ := by
    intro x
    refine (Fintype.sum_equiv (Equiv.subRight x)
      (fun t => u x * v (t - x) * P.chi t ψ)
      (fun y => u x * P.chi x ψ * (v y * P.chi y ψ)) ?_).trans ?_
    · intro t
      simp only [Equiv.subRight_apply]
      have hchi : P.chi t ψ = P.chi x ψ * P.chi (t - x) ψ := by
        rw [← P.chi_add_left, add_sub_cancel]
      rw [hchi]
      ring
    · rw [← Finset.mul_sum]
  simp_rw [hterm]

/-- Fourier inversion on any finite abelian group over any `CommRing R`. -/
theorem fourier_inversion (v : G → R) (g : G) :
    (Fintype.card G : R) * v g = ∑ ψ : G, P.fourierEval v ψ * P.chi (-g) ψ := by
  unfold fourierEval
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ x : G, (∑ ψ : G, v x * P.chi x ψ * P.chi (-g) ψ) =
      if x = g then (Fintype.card G : R) * v g else 0 := by
    intro x
    have hmul : ∀ ψ : G, v x * P.chi x ψ * P.chi (-g) ψ = v x * (P.chi x ψ * P.chi (-g) ψ) :=
      fun ψ => by ring
    simp_rw [hmul, ← Finset.mul_sum, P.orth_sub_left x g]
    by_cases hxg : x = g
    · subst hxg; simp [mul_comm]
    · simp [hxg]
  simp_rw [hterm]
  simp

/-- Parseval / Plancherel autocorrelation identity over any `CommRing R`. -/
theorem parseval_sum_mul (u v : G → R) :
    (Fintype.card G : R) * ∑ g : G, u g * v (-g) =
      ∑ ψ : G, P.fourierEval u ψ * P.fourierEval v ψ := by
  unfold fourierEval
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ x : G, (∑ ψ : G, ∑ y : G, u x * P.chi x ψ * (v y * P.chi y ψ)) =
      (Fintype.card G : R) * (u x * v (-x)) := by
    intro x
    rw [Finset.sum_comm]
    have hinner : ∀ y : G, (∑ ψ : G, u x * P.chi x ψ * (v y * P.chi y ψ)) =
        if y = -x then (Fintype.card G : R) * (u x * v (-x)) else 0 := by
      intro y
      have hmul : ∀ ψ : G, u x * P.chi x ψ * (v y * P.chi y ψ) =
          u x * v y * P.chi (x + y) ψ := by
        intro ψ
        rw [P.chi_add_left]
        ring
      simp_rw [hmul, ← Finset.mul_sum, P.orth_left (x + y)]
      by_cases hy : y = -x
      · subst hy; simp [mul_comm]
      · have hne : x + y ≠ 0 := by
          intro h0
          exact hy (eq_neg_of_add_eq_zero_right h0)
        simp [hy, hne]
    simp_rw [hinner]
    simp
  simp_rw [hstep]

/-! ### Character Matrices and Fraction-Free Dedekind–Frobenius Diagonalization -/

/-- Character matrix `F_{h, ψ} = P.chi h ψ`. -/
def charMatrix : Matrix G G R :=
  Matrix.of fun h ψ => P.chi h ψ

/-- Conjugate character matrix `F^*_{ψ, g} = P.chi (-g) ψ`. -/
def conjCharMatrix : Matrix G G R :=
  Matrix.of fun ψ g => P.chi (-g) ψ

theorem conjCharMatrix_mul_charMatrix :
    P.conjCharMatrix * P.charMatrix = (Fintype.card G : R) • (1 : Matrix G G R) := by
  ext ψ χ
  simp only [Matrix.mul_apply, conjCharMatrix, charMatrix, Matrix.of_apply, P.orth_sub_right ψ χ]
  by_cases h : ψ = χ
  · subst h; simp
  · simp [h]

theorem groupConvMatrix_mul_charMatrix (v : G → R) :
    groupConvMatrix v * P.charMatrix =
      P.charMatrix * Matrix.diagonal (fun ψ => P.fourierEval v (-ψ)) := by
  ext g ψ
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, groupConvMatrix_apply, charMatrix, Matrix.of_apply]
  have hsum : (∑ h : G, v (g - h) * P.chi h ψ) =
      ∑ u : G, v u * P.chi (g - u) ψ := by
    refine Fintype.sum_equiv (Equiv.subLeft g)
      (fun h => v (g - h) * P.chi h ψ) (fun u => v u * P.chi (g - u) ψ) ?_
    intro h
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [hsum]
  have hfactor : ∀ u : G, v u * P.chi (g - u) ψ =
      P.chi g ψ * (v u * P.chi u (-ψ)) := by
    intro u
    rw [P.chi_sub_left, P.chi_neg_eq_chi_neg]
    ring
  simp_rw [hfactor, ← Finset.mul_sum]
  rfl

theorem conjCharMatrix_mul_groupConvMatrix_mul_charMatrix (v : G → R) :
    P.conjCharMatrix * groupConvMatrix v * P.charMatrix =
      Matrix.diagonal (fun ψ => (Fintype.card G : R) * P.fourierEval v (-ψ)) := by
  calc
    P.conjCharMatrix * groupConvMatrix v * P.charMatrix
        = P.conjCharMatrix * (groupConvMatrix v * P.charMatrix) := Matrix.mul_assoc _ _ _
    _ = P.conjCharMatrix * (P.charMatrix * Matrix.diagonal (fun ψ => P.fourierEval v (-ψ))) := by
        rw [P.groupConvMatrix_mul_charMatrix]
    _ = (P.conjCharMatrix * P.charMatrix) * Matrix.diagonal (fun ψ => P.fourierEval v (-ψ)) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = ((Fintype.card G : R) • (1 : Matrix G G R)) *
          Matrix.diagonal (fun ψ => P.fourierEval v (-ψ)) := by
        rw [P.conjCharMatrix_mul_charMatrix]
    _ = Matrix.diagonal (fun ψ => (Fintype.card G : R) * P.fourierEval v (-ψ)) := by
        ext ψ χ
        rw [Matrix.mul_diagonal]
        by_cases h : ψ = χ
        · subst h; simp
        · simp [h, Matrix.diagonal]

/-- **Fraction-Free Dedekind–Frobenius Determinant Theorem** over any `CommRing R`:
`|G|^{|G|} * det(M_G(v)) = |G|^{|G|} * ∏ ψ, v̂(ψ)`. -/
theorem pow_card_mul_det_groupConvMatrix (v : G → R) :
    (Fintype.card G : R) ^ Fintype.card G * (groupConvMatrix v).det =
      (Fintype.card G : R) ^ Fintype.card G * ∏ ψ : G, P.fourierEval v ψ := by
  have hFull := congrArg Matrix.det (P.conjCharMatrix_mul_groupConvMatrix_mul_charMatrix v)
  have hdet_lhs :
      (P.conjCharMatrix * groupConvMatrix v * P.charMatrix).det =
        (Fintype.card G : R) ^ Fintype.card G * (groupConvMatrix v).det := by
    calc
      (P.conjCharMatrix * groupConvMatrix v * P.charMatrix).det
          = P.conjCharMatrix.det * (groupConvMatrix v).det * P.charMatrix.det := by
            rw [Matrix.det_mul, Matrix.det_mul]
      _ = (P.conjCharMatrix.det * P.charMatrix.det) * (groupConvMatrix v).det := by ring
      _ = (P.conjCharMatrix * P.charMatrix).det * (groupConvMatrix v).det := by
            rw [Matrix.det_mul]
      _ = ((Fintype.card G : R) • (1 : Matrix G G R)).det * (groupConvMatrix v).det := by
            rw [P.conjCharMatrix_mul_charMatrix]
      _ = (Fintype.card G : R) ^ Fintype.card G * (groupConvMatrix v).det := by
            rw [Matrix.det_smul, Fintype.card_eq_nat_card]
            simp
  have hdet_rhs :
      (Matrix.diagonal (fun ψ => (Fintype.card G : R) * P.fourierEval v (-ψ))).det =
        (Fintype.card G : R) ^ Fintype.card G * ∏ ψ : G, P.fourierEval v ψ := by
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    exact Equiv.prod_comp (Equiv.neg G) (fun ψ => P.fourierEval v ψ)
  rw [← hdet_lhs, hFull, hdet_rhs]

/-- Dedekind–Frobenius determinant formula over a domain `R` where `(|G| : R) ≠ 0`. -/
theorem det_groupConvMatrix_eq_prod_fourier [NoZeroDivisors R]
    (hcard : (Fintype.card G : R) ≠ 0) (v : G → R) :
    (groupConvMatrix v).det = ∏ ψ : G, P.fourierEval v ψ := by
  have hpow : (Fintype.card G : R) ^ Fintype.card G ≠ 0 := pow_ne_zero _ hcard
  exact mul_left_cancel₀ hpow (P.pow_card_mul_det_groupConvMatrix v)

/-- Integer-retraction Dedekind–Frobenius determinant formula for rings `R` with an additive
retraction `π : R →+ ℤ` (such as `Cyc9.c0`) satisfying `π (|G|^{|G|} * x) = |G|^{|G|} * π x`
and `π (d : R) = d`. -/
theorem det_groupConvMatrix_eq_of_retraction [Nonempty G]
    (π : R →+ ℤ)
    (hπ_int : ∀ z : ℤ, π (z : R) = z)
    (hπ_pow_mul : ∀ x : R,
      π ((Fintype.card G : R) ^ Fintype.card G * x) =
        (Fintype.card G : ℤ) ^ Fintype.card G * π x)
    (v : G → ℤ) :
    (groupConvMatrix v).det =
      π (∏ ψ : G, P.fourierEval (fun g => (v g : R)) ψ) := by
  have hmap : ((groupConvMatrix v).det : R) =
      (groupConvMatrix (fun g => (v g : R))).det := by
    change (Int.castRingHom R) (groupConvMatrix v).det = _
    rw [RingHom.map_det]
    rfl
  have heq := P.pow_card_mul_det_groupConvMatrix (fun g => (v g : R))
  rw [← hmap] at heq
  have hretract := congrArg π heq
  rw [hπ_pow_mul, hπ_pow_mul, hπ_int] at hretract
  have hcard_ne : (Fintype.card G : ℤ) ^ Fintype.card G ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))
  exact mul_left_cancel₀ hcard_ne hretract

end Basic

/-! ### Constructors: `ZMod N`, Binary Products, and Finite Indexed Products -/

/-- Orthogonal character pairing on `ZMod N` from any primitive `N`-th root of unity `ω`
in a field `K`. -/
def ofZModPrimitiveRoot {K : Type*} [Field K] {N : ℕ} [NeZero N]
    {ω : K} (hω : IsPrimitiveRoot ω N) :
    OrthogonalCharacterPairing (ZMod N) K where
  chi x y := ω ^ (x * y).val
  chi_zero_left y := by simp
  chi_zero_right x := by simp
  chi_add_left x₁ x₂ y := by
    have hpow : ∀ n : ℕ, ω ^ (n % N) = ω ^ n := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
    rw [add_mul, ZMod.val_add, hpow, pow_add]
  chi_add_right x y₁ y₂ := by
    have hpow : ∀ n : ℕ, ω ^ (n % N) = ω ^ n := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
    rw [mul_add, ZMod.val_add, hpow, pow_add]
  orth δ := by
    have hsum : (∑ x : ZMod N, ω ^ (x * δ).val) = ∑ x : ZMod N, ω ^ (δ * x).val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm]
    rw [hsum, sum_zmod_pow_isPrimitiveRoot hω δ, ZMod.card]
  orth_left g := by
    rw [sum_zmod_pow_isPrimitiveRoot hω g, ZMod.card]

/-- Binary product of orthogonal character pairings on `G₁ × G₂`. -/
def prod {G₁ G₂ R : Type*}
    [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    [CommRing R]
    (P₁ : OrthogonalCharacterPairing G₁ R)
    (P₂ : OrthogonalCharacterPairing G₂ R) :
    OrthogonalCharacterPairing (G₁ × G₂) R where
  chi g ψ := P₁.chi g.1 ψ.1 * P₂.chi g.2 ψ.2
  chi_zero_left ψ := by simp [P₁.chi_zero_left, P₂.chi_zero_left]
  chi_zero_right g := by simp [P₁.chi_zero_right, P₂.chi_zero_right]
  chi_add_left g₁ g₂ ψ := by
    simp only [Prod.fst_add, Prod.snd_add, P₁.chi_add_left, P₂.chi_add_left]
    ring
  chi_add_right g ψ₁ ψ₂ := by
    simp only [Prod.fst_add, Prod.snd_add, P₁.chi_add_right, P₂.chi_add_right]
    ring
  orth δ := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ g₁ : G₁, (∑ g₂ : G₂, P₁.chi g₁ δ.1 * P₂.chi g₂ δ.2) =
        P₁.chi g₁ δ.1 * (if δ.2 = 0 then (Fintype.card G₂ : R) else 0) := by
      intro g₁
      rw [← Finset.mul_sum, P₂.orth δ.2]
    simp_rw [h1, ← Finset.sum_mul, P₁.orth δ.1]
    by_cases h10 : δ.1 = 0 <;> by_cases h20 : δ.2 = 0 <;>
      simp [Prod.ext_iff, h10, h20, Fintype.card_prod, Nat.cast_mul]
  orth_left g := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ ψ₁ : G₁, (∑ ψ₂ : G₂, P₁.chi g.1 ψ₁ * P₂.chi g.2 ψ₂) =
        P₁.chi g.1 ψ₁ * (if g.2 = 0 then (Fintype.card G₂ : R) else 0) := by
      intro ψ₁
      rw [← Finset.mul_sum, P₂.orth_left g.2]
    simp_rw [h1, ← Finset.sum_mul, P₁.orth_left g.1]
    by_cases h10 : g.1 = 0 <;> by_cases h20 : g.2 = 0 <;>
      simp [Prod.ext_iff, h10, h20, Fintype.card_prod, Nat.cast_mul]

/-- Finite indexed product of orthogonal character pairings on `∀ i : ι, G i`
(including elementary abelian `p`-groups `Fin n → ZMod p`). -/
def pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    {R : Type*} [CommRing R]
    (P : ∀ i, OrthogonalCharacterPairing (G i) R) :
    OrthogonalCharacterPairing (∀ i, G i) R where
  chi g ψ := ∏ i : ι, (P i).chi (g i) (ψ i)
  chi_zero_left ψ := by simp [fun i => (P i).chi_zero_left (ψ i)]
  chi_zero_right g := by simp [fun i => (P i).chi_zero_right (g i)]
  chi_add_left g₁ g₂ ψ := by
    simp only [Pi.add_apply, (P _).chi_add_left, Finset.prod_mul_distrib]
  chi_add_right g ψ₁ ψ₂ := by
    simp only [Pi.add_apply, (P _).chi_add_right, Finset.prod_mul_distrib]
  orth δ := by
    rw [← Fintype.prod_sum (fun i x => (P i).chi x (δ i))]
    have hterm : ∀ i : ι, (∑ x : G i, (P i).chi x (δ i)) =
        if δ i = 0 then (Fintype.card (G i) : R) else 0 := fun i => (P i).orth (δ i)
    simp_rw [hterm]
    by_cases hδ : δ = 0
    · subst hδ
      simp [Fintype.card_pi, Nat.cast_prod]
    · have hex : ∃ i : ι, δ i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hδ (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hprod0 : (∏ i : ι, if δ i = 0 then (Fintype.card (G i) : R) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp [hδ, hprod0]
  orth_left g := by
    rw [← Fintype.prod_sum (fun i x => (P i).chi (g i) x)]
    have hterm : ∀ i : ι, (∑ x : G i, (P i).chi (g i) x) =
        if g i = 0 then (Fintype.card (G i) : R) else 0 := fun i => (P i).orth_left (g i)
    simp_rw [hterm]
    by_cases hg : g = 0
    · subst hg
      simp [Fintype.card_pi, Nat.cast_prod]
    · have hex : ∃ i : ι, g i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hg (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hprod0 : (∏ i : ι, if g i = 0 then (Fintype.card (G i) : R) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp [hg, hprod0]

/-! ### Quotient Pullback Spectral Lemma -/

/-- If `π : G →+ Q` is a surjective homomorphism with constant fiber cardinality `k`
and character `ψ : G` factors through `π` as `P.chi g ψ = P_Q.chi (π g) φ`, then
the Fourier transform of the pullback `F ∘ π` at `ψ` equals `k * P_Q.fourierEval F φ`. -/
theorem fourierEval_comp_surjective
    {G Q R : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    [CommRing R]
    (P : OrthogonalCharacterPairing G R)
    (P_Q : OrthogonalCharacterPairing Q R)
    (π : G →+ Q) (k : ℕ)
    (hfiber : ∀ q : Q, (Finset.univ.filter fun g : G => π g = q).card = k)
    (ψ : G) (φ : Q)
    (hchi : ∀ g : G, P.chi g ψ = P_Q.chi (π g) φ)
    (F : Q → R) :
    P.fourierEval (fun g => F (π g)) ψ = (k : R) * P_Q.fourierEval F φ := by
  unfold fourierEval
  simp_rw [hchi]
  have hpart : (∑ g : G, F (π g) * P_Q.chi (π g) φ) =
      ∑ q : Q, ∑ g ∈ Finset.univ.filter (fun g : G => π g = q), F (π g) * P_Q.chi (π g) φ := by
    rw [← Finset.sum_fiberwise Finset.univ π (fun g => F (π g) * P_Q.chi (π g) φ)]
  rw [hpart]
  have hfib : ∀ q : Q,
      (∑ g ∈ Finset.univ.filter (fun g : G => π g = q), F (π g) * P_Q.chi (π g) φ) =
        (k : R) * (F q * P_Q.chi q φ) := by
    intro q
    have hcongr :
        (∑ g ∈ Finset.univ.filter (fun g : G => π g = q), F (π g) * P_Q.chi (π g) φ) =
          ∑ _g ∈ Finset.univ.filter (fun g : G => π g = q), F q * P_Q.chi q φ := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have hpg : π g = q := (Finset.mem_filter.mp hg).2
      rw [hpg]
    rw [hcongr, Finset.sum_const, hfiber q, nsmul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum]

end OrthogonalCharacterPairing

end TruthMines.Core

