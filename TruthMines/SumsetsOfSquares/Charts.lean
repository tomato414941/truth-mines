module

public import TruthMines.SumsetsOfSquares.Defs
public import TruthMines.Core.NumberTheory.SurfaceSieve.ShearedJacobian
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.RationalJacobianBound
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective spanning-tree charts and uniform Vojta Jacobian bound

On projective ratios `z = (u₁/v₃, u₂/v₃, u₃/v₃, v₀/v₃, v₁/v₃, v₂/v₃) ∈ K⁶`, we form the
eight signed homogeneous coordinates
`q(z) = (0, z₀, z₁, z₂, -z₃, -z₄, -z₅, -1)`.
An anchored spanning-tree chart `c = (r₀, p) ∈ TreeChart` picks an anchor vertex
`r₀ + 1 ∈ {1, …, 7}` together with a parent among the previously visited vertices for each
remaining vertex in `{1, …, 7} \ {r₀ + 1}`, yielding six rational linear-quotient coordinates
`f_c(z)_m = (q_{rem_m}(z) - q_{parent(c, m)}(z)) / q_{r₀ + 1}(z)`.

Factoring `f_c` into a projective coordinate inversion followed by an upper-unitriangular
difference map computes its logarithmic Jacobian determinant in closed form:
`det(dlog f_c(z)) = ± (q_{r₀ + 1}(z) * ∏_m (q_{rem_m}(z) - q_{parent(c, m)}(z)))⁻¹`.
Applying `rationalJacobianBound_of_jointRadical LinearForms.jointRadicalBound` with `ε = 1/6`
produces a single nonzero polynomial `P₀ ∈ ℚ[X₀, …, X₅]` and threshold `B₀` outside which
every coprime `4 × 4` square grid satisfies the adelic Jacobian bound `≤ (1/6) log max(u₃, v₃)`.
-/

@[expose] public noncomputable section

open Filter Finset MvPolynomial Module NumberField
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
  TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Vojta.Unbounded
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical

namespace TruthMines.SumsetsOfSquares

/-- The eight signed homogeneous coordinates `(0, z₀, z₁, z₂, -z₃, -z₄, -z₅, -1)`. -/
def qCoord {K : Type*} [Ring K] (z : Fin 6 → K) : Fin 8 → K
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => z 0
  | ⟨2, _⟩ => z 1
  | ⟨3, _⟩ => z 2
  | ⟨4, _⟩ => -z 3
  | ⟨5, _⟩ => -z 4
  | ⟨6, _⟩ => -z 5
  | ⟨7, _⟩ => -1

/-- Sign `+1` on row indices `0, 1, 2` and `-1` on column indices `3, 4, 5`. -/
def σSign (j : Fin 6) : ℤ :=
  if j.val < 3 then 1 else -1

/-- Anchor vertex `r₀ + 1 ∈ {1, …, 7}` in `Fin 8`. -/
def ancVertex (r₀ : Fin 7) : Fin 8 :=
  r₀.succ

/-- The `m`-th non-anchor nonzero vertex in `{1, …, 7} \ {r₀ + 1}`. -/
def remVertex (r₀ : Fin 7) (m : Fin 6) : Fin 8 :=
  (r₀.succAbove m).succ

/-- Ordering of all eight vertices placing `0` first, `ancVertex r₀` second, and
`remVertex r₀ 0, …, remVertex r₀ 5` thereafter. -/
def visited (r₀ : Fin 7) (idx : Fin 8) : Fin 8 :=
  if idx.val = 0 then 0
  else if h1 : idx.val = 1 then ancVertex r₀
  else remVertex r₀ ⟨idx.val - 2, by omega⟩

/-- Finite family of anchored spanning-tree charts on eight homogeneous vertices. -/
abbrev TreeChart : Type :=
  Fin 7 × ((m : Fin 6) → Fin (m.val + 2))

/-- Index of the chosen parent of step `m` inside `visited c.1`. -/
def parentIdx (c : TreeChart) (m : Fin 6) : Fin 8 :=
  ⟨(c.2 m).val, by omega⟩

/-- Chosen parent vertex in `Fin 8` for step `m` of chart `c`. -/
def parentVertex (c : TreeChart) (m : Fin 6) : Fin 8 :=
  visited c.1 (parentIdx c m)

/-- The `m`-th rational coordinate `(q_{rem_m}(z) - q_{parent}(z)) / q_{anc}(z)` of chart `c`. -/
def treeCoord {K : Type*} [Field K] (c : TreeChart) (z : Fin 6 → K) (m : Fin 6) : K :=
  (qCoord z (remVertex c.1 m) - qCoord z (parentVertex c m)) / qCoord z (ancVertex c.1)

/-- Auxiliary projective-inversion coordinates `q_{rem_m}(z) / q_{anc}(z)`. -/
private def invCoord {K : Type*} [Field K] (r₀ : Fin 7) (z : Fin 6 → K) (m : Fin 6) : K :=
  qCoord z (remVertex r₀ m) / qCoord z (ancVertex r₀)

def anchorFun (r : Fin 6) : Fin 6 → Fin 6 :=
  Fin.lastCases r (fun k : Fin 5 => r.succAbove k)

lemma anchorFun_injective (r : Fin 6) : Function.Injective (anchorFun r) := by
  revert r
  decide

/-- Row permutation placing `r.succAbove 0, …, r.succAbove 4` before `r`. -/
def anchorPerm (r : Fin 6) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (anchorFun r) (Finite.injective_iff_bijective.mp (anchorFun_injective r))

/-- Exact `±1` Jacobian sign associated with anchor `r₀ : Fin 7`. -/
def anchorSign (r₀ : Fin 7) : ℤ :=
  if h : r₀.val < 6 then
    -(Equiv.Perm.sign (anchorPerm ⟨r₀.val, h⟩) : ℤ)
  else
    1

/-- Closed-form logarithmic Jacobian of spanning-tree chart `c` at `z : Fin 6 → K`. -/
def treeJac {K : Type*} [Field K] (c : TreeChart) (z : Fin 6 → K) : K :=
  (anchorSign c.1 : K) *
    (qCoord z (ancVertex c.1) *
      ∏ m : Fin 6, (qCoord z (remVertex c.1 m) - qCoord z (parentVertex c m)))⁻¹

lemma anchorSign_abs (r₀ : Fin 7) : |anchorSign r₀| = 1 := by
  revert r₀
  decide

lemma visited_injective (r₀ : Fin 7) : Function.Injective (visited r₀) := by
  revert r₀
  decide

lemma remVertex_ne_parentVertex (c : TreeChart) (m : Fin 6) :
    remVertex c.1 m ≠ parentVertex c m := by
  have hrem : remVertex c.1 m = visited c.1 ⟨m.val + 2, by omega⟩ := by
    simp [visited]
  rw [hrem, parentVertex]
  intro heq
  have hidx := visited_injective c.1 heq
  have hlt := (c.2 m).isLt
  have hval : m.val + 2 = (c.2 m).val := congrArg Fin.val hidx
  omega

lemma ancVertex_ne_zero (r₀ : Fin 7) : ancVertex r₀ ≠ 0 :=
  Fin.succ_ne_zero r₀

lemma map_qCoord {K L : Type*} [Ring K] [Ring L] (φ : K →+* L) (z : Fin 6 → K) (k : Fin 8) :
    φ (qCoord z k) = qCoord (φ ∘ z) k := by
  fin_cases k <;> simp [qCoord]

lemma map_treeCoord {K L : Type*} [Field K] [Field L] (φ : K →+* L) (c : TreeChart)
    (z : Fin 6 → K) (m : Fin 6) :
    φ (treeCoord c z m) = treeCoord c (φ ∘ z) m := by
  simp [treeCoord, map_qCoord]

lemma map_treeJac {K L : Type*} [Field K] [Field L] (φ : K →+* L) (c : TreeChart)
    (z : Fin 6 → K) :
    φ (treeJac c z) = treeJac c (φ ∘ z) := by
  simp [treeJac, map_qCoord]

lemma qCoord_ratioVec {x : Fin 7 → ℕ} (hx6 : x 6 ≠ 0) (k : Fin 8) :
    qCoord (ratioVec x) k = (signedVertex x k : ℚ) / (x 6 : ℚ) := by
  have hx6q : (x 6 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx6
  fin_cases k <;> simp [qCoord, ratioVec, signedVertex, rowVal, colVal, neg_div, div_self hx6q]

lemma signedVertex_injective {x : Fin 7 → ℕ} (hx : NormGrid4 x) :
    Function.Injective (signedVertex x) := by
  have hu1 : 0 < x 0 := hx.pos 0
  have hu2 : x 0 < x 1 := hx.row_lt 1 2 (by decide)
  have hu3 : x 1 < x 2 := hx.row_lt 2 3 (by decide)
  have hv0 : 0 < x 3 := hx.pos 3
  have hv1 : x 3 < x 4 := hx.col_lt 0 1 (by decide)
  have hv2 : x 4 < x 5 := hx.col_lt 1 2 (by decide)
  have hv3 : x 5 < x 6 := hx.col_lt 2 3 (by decide)
  intro k₁ k₂ heq
  fin_cases k₁ <;> fin_cases k₂ <;> simp_all [signedVertex, rowVal, colVal] <;> omega

lemma NormGrid4.signedVertex_anc_ne_zero {x : Fin 7 → ℕ} (hx : NormGrid4 x) (r₀ : Fin 7) :
    signedVertex x (ancVertex r₀) ≠ 0 := by
  have h0 : signedVertex x 0 = 0 := by simp [signedVertex, rowVal]
  rw [← h0]
  exact fun h => ancVertex_ne_zero r₀ (signedVertex_injective hx h)

lemma NormGrid4.signedVertex_diff_ne_zero {x : Fin 7 → ℕ} (hx : NormGrid4 x) (c : TreeChart)
    (m : Fin 6) :
    signedVertex x (remVertex c.1 m) - signedVertex x (parentVertex c m) ≠ 0 :=
  sub_ne_zero.mpr fun h => remVertex_ne_parentVertex c m (signedVertex_injective hx h)

lemma NormGrid4.treeCoord_eq {x : Fin 7 → ℕ} (hx : NormGrid4 x) (c : TreeChart) (m : Fin 6) :
    treeCoord c (ratioVec x) m =
      ((signedVertex x (remVertex c.1 m) - signedVertex x (parentVertex c m) : ℤ) : ℚ) /
        (signedVertex x (ancVertex c.1) : ℚ) := by
  have hx6 : x 6 ≠ 0 := (hx.pos 6).ne'
  have hx6q : (x 6 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx6
  simp only [treeCoord, qCoord_ratioVec hx6, Int.cast_sub]
  rw [← sub_div, div_div_div_cancel_right₀ hx6q]

lemma NormGrid4.treeJac_eq {x : Fin 7 → ℕ} (hx : NormGrid4 x) (c : TreeChart) :
    treeJac c (ratioVec x) =
      (anchorSign c.1 : ℚ) * (x 6 : ℚ) ^ 7 /
        ((signedVertex x (ancVertex c.1) : ℚ) *
          ∏ m : Fin 6,
            ((signedVertex x (remVertex c.1 m) - signedVertex x (parentVertex c m) : ℤ) : ℚ)) := by
  have hx6 : x 6 ≠ 0 := (hx.pos 6).ne'
  have hx6q : (x 6 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx6
  simp only [treeJac, qCoord_ratioVec hx6, Int.cast_sub]
  simp_rw [← sub_div, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  have hpow : (x 6 : ℚ) * (x 6 : ℚ) ^ 6 = (x 6 : ℚ) ^ 7 := by ring
  rw [div_mul_div_comm, hpow, inv_div, mul_div_assoc']

lemma NormGrid4.treeCoord_ne_zero {x : Fin 7 → ℕ} (hx : NormGrid4 x) (c : TreeChart)
    (m : Fin 6) :
    treeCoord c (ratioVec x) m ≠ 0 := by
  rw [hx.treeCoord_eq c m]
  exact div_ne_zero (Int.cast_ne_zero.mpr (hx.signedVertex_diff_ne_zero c m))
    (Int.cast_ne_zero.mpr (hx.signedVertex_anc_ne_zero c.1))

private lemma NormGrid4.treeJac_ne_zero {x : Fin 7 → ℕ} (hx : NormGrid4 x) (c : TreeChart) :
    treeJac c (ratioVec x) ≠ 0 := by
  rw [hx.treeJac_eq c]
  have hsign : (anchorSign c.1 : ℚ) ≠ 0 := by
    have habs := anchorSign_abs c.1
    intro h0
    have : anchorSign c.1 = 0 := Int.cast_eq_zero.mp h0
    rw [this, abs_zero] at habs
    norm_num at habs
  refine div_ne_zero (mul_ne_zero hsign (pow_ne_zero 7 (Nat.cast_ne_zero.mpr (hx.pos 6).ne'))) ?_
  refine mul_ne_zero (Int.cast_ne_zero.mpr (hx.signedVertex_anc_ne_zero c.1)) ?_
  exact prod_ne_zero_iff.mpr fun m _ => Int.cast_ne_zero.mpr (hx.signedVertex_diff_ne_zero c m)

/-! ## Exact Kähler differential Jacobian determinant of `treeCoord` -/

private lemma D_div_rat {K : Type*} [Field K] [CharZero K] {u v : K} (hv : v ≠ 0) :
    KaehlerDifferential.D ℚ K (u / v) =
      v⁻¹ • KaehlerDifferential.D ℚ K u - (u / v ^ 2) • KaehlerDifferential.D ℚ K v := by
  have hmul : (u / v) * v = u := div_mul_cancel₀ u hv
  have hderiv := congrArg (KaehlerDifferential.D ℚ K) hmul
  rw [Derivation.leibniz] at hderiv
  have hscaled := congrArg (fun ω : Ω[K⁄ℚ] => v⁻¹ • ω) hderiv
  simp only [smul_add, smul_smul] at hscaled
  have h1 : v⁻¹ * (u / v) = u / v ^ 2 := by
    rw [sq]
    field_simp [hv]
  have h2 : v⁻¹ * v = 1 := inv_mul_cancel₀ hv
  rw [h1, h2, one_smul] at hscaled
  exact eq_sub_of_add_eq' hscaled

private lemma D_intCast_mul {K : Type*} [Field K] [CharZero K] (n : ℤ) (y : K) :
    KaehlerDifferential.D ℚ K ((n : K) * y) = (n : K) • KaehlerDifferential.D ℚ K y := by
  have hconst : KaehlerDifferential.D ℚ K (n : K) = 0 := by
    have : (n : K) = algebraMap ℚ K (n : ℚ) := by simp
    rw [this]
    exact (KaehlerDifferential.D ℚ K).map_algebraMap (n : ℚ)
  rw [Derivation.leibniz, hconst, smul_zero, add_zero]

private lemma det_smul_cols {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (b : Basis (Fin 6) K M) (s : Fin 6 → K) (v : Fin 6 → M) :
    b.det (fun m => s m • v m) = (∏ m : Fin 6, s m) * b.det v := by
  have hmat : b.toMatrix (fun m => s m • v m) = b.toMatrix v * Matrix.diagonal s := by
    ext i m
    simp [Basis.toMatrix_apply, Matrix.mul_diagonal, mul_comm]
  rw [Basis.det_apply, Basis.det_apply, hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

private lemma det_linear_comb {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (b : Basis (Fin 6) K M) (ω v : Fin 6 → M) (U : Matrix (Fin 6) (Fin 6) K)
    (hv : ∀ m, v m = ∑ k : Fin 6, U k m • ω k) :
    b.det v = b.det ω * U.det := by
  have hmat : b.toMatrix v = b.toMatrix ω * U := by
    ext i m
    simp only [Basis.toMatrix_apply, hv m, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_comm]
  rw [Basis.det_apply, Basis.det_apply, hmat, Matrix.det_mul]

private lemma qCoord_succ {K : Type*} [Field K] (z : Fin 6 → K) (j : Fin 6) :
    qCoord z j.castSucc.succ = (σSign j : K) * z j := by
  fin_cases j <;> simp [qCoord, σSign]

private lemma prod_σSign_succAbove (r : Fin 6) :
    (∏ k : Fin 5, σSign (r.succAbove k)) * σSign r = -1 := by
  revert r
  decide

private lemma anchorPerm_castSucc (r : Fin 6) (k : Fin 5) :
    anchorPerm r k.castSucc = r.succAbove k := by
  revert r k
  decide

private lemma anchorPerm_last (r : Fin 6) :
    anchorPerm r (Fin.last 5) = r := by
  revert r
  decide

private lemma remVertex_castSucc (r : Fin 6) (l : Fin 5) :
    remVertex r.castSucc l.castSucc = (r.succAbove l).castSucc.succ := by
  revert r l
  decide

private lemma remVertex_last (r : Fin 6) :
    remVertex r.castSucc (Fin.last 5) = 7 := by
  revert r
  decide

private lemma det_invCoord {K : Type*} [Field K] [CharZero K] (z : Fin 6 → K)
    (hb : IsTranscendenceBasis ℚ z) (r₀ : Fin 7) (hanc : qCoord z (ancVertex r₀) ≠ 0) :
    (kaehlerBasis hb).det (fun m => KaehlerDifferential.D ℚ K (invCoord r₀ z m)) =
      (anchorSign r₀ : K) * (qCoord z (ancVertex r₀))⁻¹ ^ 7 := by
  let b := kaehlerBasis hb
  by_cases hr6 : r₀.val < 6
  · let r : Fin 6 := ⟨r₀.val, hr6⟩
    have hr_eq : r₀ = r.castSucc := Fin.ext rfl
    rw [hr_eq] at hanc ⊢
    let q_anc := qCoord z (ancVertex r.castSucc)
    have hq_anc_eq : q_anc = (σSign r : K) * z r := qCoord_succ z r
    have hD_anc : KaehlerDifferential.D ℚ K q_anc = (σSign r : K) • b r := by
      rw [hq_anc_eq, D_intCast_mul, show b r = kaehlerBasis hb r from rfl, kaehlerBasis_apply]
    let M := b.toMatrix (fun m => KaehlerDifferential.D ℚ K (invCoord r.castSucc z m))
    let π := anchorPerm r
    let N := M.submatrix π id
    have hπ_cast (k : Fin 5) : π k.castSucc = r.succAbove k := anchorPerm_castSucc r k
    have hπ_last : π (Fin.last 5) = r := anchorPerm_last r
    have hrem_cast (l : Fin 5) := remVertex_castSucc r l
    have hrem_last := remVertex_last r
    have hcol_cast (l : Fin 5) :
        KaehlerDifferential.D ℚ K (invCoord r.castSucc z l.castSucc) =
          (q_anc⁻¹ * (σSign (r.succAbove l) : K)) • b (r.succAbove l) -
            ((qCoord z (r.succAbove l).castSucc.succ / q_anc ^ 2) * (σSign r : K)) • b r := by
      change KaehlerDifferential.D ℚ K (qCoord z (remVertex r.castSucc l.castSucc) / q_anc) = _
      rw [hrem_cast, D_div_rat hanc, hD_anc, qCoord_succ z (r.succAbove l), D_intCast_mul,
        ← kaehlerBasis_apply hb (r.succAbove l), smul_smul, smul_smul, ← qCoord_succ z (r.succAbove l)]
    have hcol_last :
        KaehlerDifferential.D ℚ K (invCoord r.castSucc z (Fin.last 5)) =
          ((1 / q_anc ^ 2) * (σSign r : K)) • b r := by
      change KaehlerDifferential.D ℚ K (qCoord z (remVertex r.castSucc (Fin.last 5)) / q_anc) = _
      have hD_neg_one : KaehlerDifferential.D ℚ K (-1 : K) = 0 := by
        rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
      rw [hrem_last, show qCoord z 7 = (-1 : K) from rfl, D_div_rat hanc, hD_neg_one, smul_zero,
        zero_sub, hD_anc, smul_smul, neg_div, neg_mul, neg_smul, neg_neg]
    have hN_lower : N.IsLowerTriangular := by
      intro i m him
      have him' : i < m := him
      have hi5 : i.val < 5 := lt_of_lt_of_le him' (Nat.lt_succ_iff.mp m.isLt)
      let k : Fin 5 := ⟨i.val, hi5⟩
      have hi_eq : i = k.castSucc := Fin.ext rfl
      have hπi : π i = r.succAbove k := by rw [hi_eq, hπ_cast]
      have hne_r : r.succAbove k ≠ r := Fin.succAbove_ne r k
      change b.coord (π i) (KaehlerDifferential.D ℚ K (invCoord r.castSucc z m)) = 0
      rw [hπi]
      revert him'
      refine Fin.lastCases ?_ (fun l : Fin 5 => ?_) m
      · intro _
        rw [hcol_last, map_smul, Basis.coord_apply, Basis.repr_self,
          Finsupp.single_eq_of_ne hne_r, smul_eq_mul, mul_zero]
      · intro him'
        have hkl : k ≠ l := fun h => him'.ne (by subst h; exact hi_eq)
        have hne_kl : r.succAbove k ≠ r.succAbove l :=
          fun h => hkl (Fin.succAbove_right_injective h)
        simp only [hcol_cast l, map_sub, map_smul, Basis.coord_apply, Basis.repr_self,
          Finsupp.single_eq_of_ne hne_kl, Finsupp.single_eq_of_ne hne_r, smul_eq_mul, mul_zero,
          sub_zero]
    have hN_diag_cast (k : Fin 5) :
        N k.castSucc k.castSucc = q_anc⁻¹ * (σSign (r.succAbove k) : K) := by
      have hne_r : r.succAbove k ≠ r := Fin.succAbove_ne r k
      change b.coord (π k.castSucc) (KaehlerDifferential.D ℚ K (invCoord r.castSucc z k.castSucc)) = _
      simp only [hπ_cast, hcol_cast k, map_sub, map_smul, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_r, smul_eq_mul, mul_one, mul_zero,
        sub_zero]
    have hN_diag_last :
        N (Fin.last 5) (Fin.last 5) = (1 / q_anc ^ 2) * (σSign r : K) := by
      change b.coord (π (Fin.last 5)) (KaehlerDifferential.D ℚ K (invCoord r.castSucc z (Fin.last 5))) = _
      rw [hπ_last, hcol_last, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
      simp
    have hN_det : N.det = (-1 : K) * q_anc⁻¹ ^ 7 := by
      rw [Matrix.det_of_isLowerTriangular N hN_lower, Fin.prod_univ_castSucc, hN_diag_last]
      simp_rw [hN_diag_cast, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      have hsignK : (∏ k : Fin 5, (σSign (r.succAbove k) : K)) * (σSign r : K) = -1 := by
        exact_mod_cast prod_σSign_succAbove r
      calc
        (q_anc⁻¹ ^ 5 * ∏ x : Fin 5, (σSign (r.succAbove x) : K)) *
            (1 / q_anc ^ 2 * (σSign r : K)) =
          ((∏ x : Fin 5, (σSign (r.succAbove x) : K)) * (σSign r : K)) *
            (q_anc⁻¹ ^ 5 * (1 / q_anc ^ 2)) := by ring
        _ = (-1 : K) * q_anc⁻¹ ^ 7 := by
          rw [hsignK]
          field_simp [hanc]
    have hperm : N.det = (Equiv.Perm.sign π : K) * M.det := by
      simpa [N] using Matrix.det_permute π M
    have hsign_sq : ((Equiv.Perm.sign π : ℤ) : K) * ((Equiv.Perm.sign π : ℤ) : K) = 1 := by
      have : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      exact_mod_cast this
    have hM_det : M.det = -((Equiv.Perm.sign π : ℤ) : K) * q_anc⁻¹ ^ 7 := by
      have h1 : ((Equiv.Perm.sign π : ℤ) : K) * N.det = M.det := by
        have hp : N.det = ((Equiv.Perm.sign π : ℤ) : K) * M.det := by simpa using hperm
        rw [hp, ← mul_assoc, hsign_sq, one_mul]
      rw [← h1, hN_det]
      ring
    rw [Basis.det_apply]
    simpa [M, q_anc, anchorSign, hr6, r, π] using hM_det
  · have hr6_eq : r₀ = 6 := by
      ext
      omega
    subst hr6_eq
    have hrem6 (m : Fin 6) : remVertex 6 m = m.castSucc.succ := by
      revert m
      decide
    have hanc6 : qCoord z (ancVertex 6) = -1 := rfl
    have hcol6 (m : Fin 6) :
        KaehlerDifferential.D ℚ K (invCoord 6 z m) = (-(σSign m : K)) • b m := by
      change KaehlerDifferential.D ℚ K (qCoord z (remVertex 6 m) / qCoord z (ancVertex 6)) = _
      rw [hrem6 m, hanc6, qCoord_succ z m, div_neg, div_one,
        show -((σSign m : K) * z m) = ((-σSign m : ℤ) : K) * z m by push_cast; ring,
        D_intCast_mul, kaehlerBasis_apply]
      push_cast
      rfl
    have hmat : b.toMatrix (fun m => KaehlerDifferential.D ℚ K (invCoord 6 z m)) =
        Matrix.diagonal (fun m => -(σSign m : K)) := by
      ext i m
      rw [Basis.toMatrix_apply, hcol6 m, map_smul, Basis.repr_self, Finsupp.smul_apply,
        smul_eq_mul, Matrix.diagonal_apply]
      by_cases h : i = m
      · subst h
        simp
      · simp [h, Finsupp.single_eq_of_ne h]
    have hprod6 : (∏ m : Fin 6, -(σSign m : K)) = -1 := by
      have : (∏ m : Fin 6, -σSign m) = -1 := by decide
      exact_mod_cast this
    rw [Basis.det_apply, hmat, Matrix.det_diagonal, hprod6, hanc6]
    norm_num [anchorSign]

/-- Exact logarithmic Jacobian determinant identity for every spanning-tree chart `c`. -/
private theorem treeJac_eq_det {K : Type*} [Field K] [CharZero K] (c : TreeChart) (z : Fin 6 → K)
    (hb : IsTranscendenceBasis ℚ z)
    (hanc : qCoord z (ancVertex c.1) ≠ 0)
    (hcoord : ∀ m : Fin 6, treeCoord c z m ≠ 0) :
    treeJac c z = (kaehlerBasis hb).det (fun m => dlog ℚ (treeCoord c z m)) := by
  let b := kaehlerBasis hb
  let ω : Fin 6 → Ω[K⁄ℚ] := fun k => KaehlerDifferential.D ℚ K (invCoord c.1 z k)
  let U : Matrix (Fin 6) (Fin 6) K := fun k m =>
    if k = m then 1
    else if 2 ≤ (c.2 m).val ∧ k.val = (c.2 m).val - 2 then -1
    else 0
  have hU_upper : U.IsUpperTriangular := by
    intro k m hmk
    have hmk' : m < k := hmk
    have hlt := (c.2 m).isLt
    have hne : k ≠ m := hmk'.ne'
    have hnot : ¬ (2 ≤ (c.2 m).val ∧ k.val = (c.2 m).val - 2) := by
      have : m.val < k.val := hmk'
      omega
    simp [U, hne, hnot]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    exact prod_eq_one fun m _ => by simp [U]
  have hcomb (m : Fin 6) :
      KaehlerDifferential.D ℚ K (treeCoord c z m) = ∑ k : Fin 6, U k m • ω k := by
    have hsplit : treeCoord c z m =
        invCoord c.1 z m - qCoord z (parentVertex c m) / qCoord z (ancVertex c.1) := by
      simp [treeCoord, invCoord, sub_div]
    rw [hsplit, map_sub]
    by_cases hp2 : 2 ≤ (c.2 m).val
    · have hlt := (c.2 m).isLt
      let p : Fin 6 := ⟨(c.2 m).val - 2, by omega⟩
      have hp_val : p.val = (c.2 m).val - 2 := rfl
      have hpm : p ≠ m := by
        intro h
        have : p.val = m.val := congrArg Fin.val h
        omega
      have hpar : parentVertex c m = remVertex c.1 p := by
        have h0 : (c.2 m).val ≠ 0 := by omega
        have h1 : (c.2 m).val ≠ 1 := by omega
        simp [parentVertex, parentIdx, visited, h0, h1, p]
      have hsum : ∑ k : Fin 6, U k m • ω k = ω m - ω p := by
        rw [← add_sum_erase _ _ (mem_univ m), ← add_sum_erase _ _ (mem_erase.mpr ⟨hpm, mem_univ p⟩)]
        have hUm : U m m = 1 := by simp [U]
        have hUp : U p m = -1 := by simp [U, hpm, hp2, p]
        have hU0 : ∀ k ∈ (univ.erase m).erase p, U k m • ω k = 0 := by
          intro k hk
          have hkp : k ≠ p := (mem_erase.mp hk).1
          have hkm : k ≠ m := (mem_erase.mp (mem_erase.mp hk).2).1
          have hval : k.val ≠ (c.2 m).val - 2 := fun hv => hkp (Fin.ext hv)
          simp [U, hkm, hval]
        rw [sum_eq_zero hU0, add_zero, hUm, hUp, one_smul, neg_one_smul, sub_eq_add_neg]
      rw [hsum, hpar]
      rfl
    · have hpar0 : KaehlerDifferential.D ℚ K
          (qCoord z (parentVertex c m) / qCoord z (ancVertex c.1)) = 0 := by
        have h01 : (c.2 m).val = 0 ∨ (c.2 m).val = 1 := by omega
        rcases h01 with h0 | h1
        · have hpv : parentVertex c m = 0 := by simp [parentVertex, parentIdx, visited, h0]
          rw [hpv, show qCoord z 0 = 0 from rfl, zero_div, map_zero]
        · have hpv : parentVertex c m = ancVertex c.1 := by
            simp [parentVertex, parentIdx, visited, h1]
          rw [hpv, div_self hanc, Derivation.map_one_eq_zero]
      have hsum : ∑ k : Fin 6, U k m • ω k = ω m := by
        rw [← add_sum_erase _ _ (mem_univ m)]
        have hUm : U m m = 1 := by simp [U]
        have hU0 : ∀ k ∈ univ.erase m, U k m • ω k = 0 := by
          intro k hk
          have hkm : k ≠ m := (mem_erase.mp hk).1
          simp [U, hkm, hp2]
        rw [sum_eq_zero hU0, add_zero, hUm, one_smul]
      rw [hpar0, sub_zero, hsum]
  symm
  change b.det (fun m => (treeCoord c z m)⁻¹ • KaehlerDifferential.D ℚ K (treeCoord c z m)) = _
  rw [det_smul_cols, det_linear_comb b ω _ U hcomb, hU_det, mul_one, det_invCoord z hb c.1 hanc]
  have hprod_inv :
      ∏ m : Fin 6, (treeCoord c z m)⁻¹ =
        qCoord z (ancVertex c.1) ^ 6 *
          (∏ m : Fin 6, (qCoord z (remVertex c.1 m) - qCoord z (parentVertex c m)))⁻¹ := by
    have hnum (m : Fin 6) : qCoord z (remVertex c.1 m) - qCoord z (parentVertex c m) ≠ 0 := by
      intro h0
      apply hcoord m
      simp [treeCoord, h0]
    calc
      ∏ m : Fin 6, (treeCoord c z m)⁻¹ =
          ∏ m : Fin 6,
            (qCoord z (ancVertex c.1) *
              (qCoord z (remVertex c.1 m) - qCoord z (parentVertex c m))⁻¹) := by
        refine prod_congr rfl fun m _ => ?_
        simp [treeCoord, div_eq_mul_inv, mul_comm]
      _ = qCoord z (ancVertex c.1) ^ 6 *
            (∏ m : Fin 6, (qCoord z (remVertex c.1 m) - qCoord z (parentVertex c m)))⁻¹ := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_inv_distrib]
  rw [hprod_inv]
  unfold treeJac
  rw [mul_inv]
  have hcancel : qCoord z (ancVertex c.1) ^ 6 * (qCoord z (ancVertex c.1))⁻¹ ^ 7 =
      (qCoord z (ancVertex c.1))⁻¹ := by
    field_simp [hanc]
  calc
    qCoord z (ancVertex c.1) ^ 6 *
        (∏ m : Fin 6, (qCoord z (remVertex c.1 m) - qCoord z (parentVertex c m)))⁻¹ *
        ((anchorSign c.1 : K) * (qCoord z (ancVertex c.1))⁻¹ ^ 7) =
      (anchorSign c.1 : K) *
        ((qCoord z (ancVertex c.1) ^ 6 * (qCoord z (ancVertex c.1))⁻¹ ^ 7) *
          (∏ m : Fin 6, (qCoord z (remVertex c.1 m) - qCoord z (parentVertex c m)))⁻¹) := by
      ring
    _ = (anchorSign c.1 : K) *
        ((qCoord z (ancVertex c.1))⁻¹ *
          (∏ m : Fin 6, (qCoord z (remVertex c.1 m) - qCoord z (parentVertex c m)))⁻¹) := by
      rw [hcancel]

/-! ## Ultraproduct specialization and uniform Vojta bound on `NormGrid4` -/

private lemma eval_mk_rat {κ : Type} (u : Ultrafilter κ) (z : κ → Fin 6 → ℚ)
    (p : MvPolynomial (Fin 6) ℚ) :
    aeval (fun j => Ultrafield.mk (u := u) (fun i => z i j)) p =
      Ultrafield.mk (u := u) (fun i => aeval (z i) p) := by
  let e : MvPolynomial (Fin 6) ℚ →ₐ[ℚ] (κ → ℚ) := AlgHom.pi (fun i => aeval (z i))
  let q : (κ → ℚ) →ₐ[ℚ] Ultrafield u (fun _ => ℚ) := Ultrafield.mk.toRatAlgHom
  have he : aeval (fun j => Ultrafield.mk (u := u) (fun i => z i j)) = q.comp e := by
    ext j
    rw [aeval_X, AlgHom.comp_apply]
    have h : e (X j) = fun i => z i j := funext fun i => aeval_X _ _
    rw [h]
    rfl
  rw [he]
  rfl

private abbrev upLim {κ : Type} (u : Ultrafilter κ) : (κ → ℚ) →+* Ultrafield u (fun _ => ℚ) :=
  Ultrafield.mk

private lemma countable_adjoin_fin6 {L : Type} [Field L] [Algebra ℚ L]
    (z : Fin 6 → L) :
    Countable (IntermediateField.adjoin ℚ (Set.range z)) :=
  Cardinal.mk_le_aleph0_iff.mp
    ((IntermediateField.cardinalMk_adjoin_le ℚ (Set.range z)).trans
      (max_le (max_le Cardinal.mk_le_aleph0 (Set.finite_range z).countable.le_aleph0) le_rfl))

private lemma generate_top_fin6 {L : Type*} [Field L] [CharZero L] (z : Fin 6 → L) :
    let E := IntermediateField.adjoin ℚ (Set.range z)
    let w : Fin 6 → E := fun j => ⟨z j, IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)⟩
    IntermediateField.adjoin ℚ (Set.range w) = ⊤ := by
  intro E w
  apply IntermediateField.map_injective E.val
  rw [IntermediateField.adjoin_map, ← Set.range_comp]
  change E = IntermediateField.map E.val ⊤
  ext x
  rw [IntermediateField.mem_map]
  exact ⟨fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩, fun ⟨y, _, e⟩ => e ▸ y.property⟩

private lemma up_qCoord {κ : Type} (u : Ultrafilter κ) (z : κ → Fin 6 → ℚ) (k : Fin 8) :
    upLim u (fun i => qCoord (z i) k) =
      qCoord (fun j => upLim u (fun i => z i j)) k := by
  fin_cases k
  · exact map_zero (upLim u)
  · rfl
  · rfl
  · rfl
  · exact map_neg (upLim u) (fun i => z i 3)
  · exact map_neg (upLim u) (fun i => z i 4)
  · exact map_neg (upLim u) (fun i => z i 5)
  · change upLim u (-(1 : κ → ℚ)) = -1
    rw [map_neg, map_one]

private lemma up_treeCoord {κ : Type} (u : Ultrafilter κ) (z : κ → Fin 6 → ℚ)
    (c : TreeChart) (m : Fin 6) :
    upLim u (fun i => treeCoord c (z i) m) =
      treeCoord c (fun j => upLim u (fun i => z i j)) m := by
  have hsub :
      upLim u (fun i => qCoord (z i) (remVertex c.1 m) - qCoord (z i) (parentVertex c m)) =
        qCoord (fun j => upLim u (fun i => z i j)) (remVertex c.1 m) -
          qCoord (fun j => upLim u (fun i => z i j)) (parentVertex c m) := by
    rw [← Pi.sub_def, map_sub, up_qCoord, up_qCoord]
  have hinv :
      upLim u (fun i => (qCoord (z i) (ancVertex c.1))⁻¹) =
        (qCoord (fun j => upLim u (fun i => z i j)) (ancVertex c.1))⁻¹ := by
    rw [TruthMines.Core.NumberTheory.SurfaceSieve.through_inv, up_qCoord]
  simp only [treeCoord, div_eq_mul_inv]
  rw [← Pi.mul_def, map_mul, hsub, hinv]

private lemma up_treeJac {κ : Type} (u : Ultrafilter κ) (z : κ → Fin 6 → ℚ)
    (c : TreeChart) :
    upLim u (fun i => treeJac c (z i)) =
      treeJac c (fun j => upLim u (fun i => z i j)) := by
  have hprod :
      upLim u
          (fun i => ∏ m : Fin 6, (qCoord (z i) (remVertex c.1 m) - qCoord (z i) (parentVertex c m))) =
        ∏ m : Fin 6,
          (qCoord (fun j => upLim u (fun i => z i j)) (remVertex c.1 m) -
            qCoord (fun j => upLim u (fun i => z i j)) (parentVertex c m)) := by
    have hfn :
        (fun i => ∏ m : Fin 6, (qCoord (z i) (remVertex c.1 m) - qCoord (z i) (parentVertex c m))) =
          ∏ m : Fin 6, fun i => (qCoord (z i) (remVertex c.1 m) - qCoord (z i) (parentVertex c m)) := by
      funext i
      simp [Finset.prod_apply]
    rw [hfn, map_prod]
    refine prod_congr rfl fun m _ => ?_
    rw [← Pi.sub_def, map_sub, up_qCoord, up_qCoord]
  have hden :
      upLim u
          (fun i =>
            (qCoord (z i) (ancVertex c.1) *
              ∏ m : Fin 6, (qCoord (z i) (remVertex c.1 m) - qCoord (z i) (parentVertex c m)))⁻¹) =
        (qCoord (fun j => upLim u (fun i => z i j)) (ancVertex c.1) *
          ∏ m : Fin 6,
            (qCoord (fun j => upLim u (fun i => z i j)) (remVertex c.1 m) -
              qCoord (fun j => upLim u (fun i => z i j)) (parentVertex c m)))⁻¹ := by
    rw [TruthMines.Core.NumberTheory.SurfaceSieve.through_inv, ← Pi.mul_def, map_mul, up_qCoord,
      hprod]
  simp only [treeJac]
  rw [← Pi.mul_def, map_mul, hden]
  have hc : upLim u (fun _ => (anchorSign c.1 : ℚ)) = (anchorSign c.1 : Ultrafield u (fun _ => ℚ)) :=
    map_intCast (upLim u) (anchorSign c.1)
  rw [hc]

/-- Uniform Vojta bound with `ε = 1/6` on `NormGrid4` tuples outside one nonzero hypersurface. -/
theorem normGrid4_vojta_bound :
    ∃ (B₀ : ℕ) (P₀ : MvPolynomial (Fin 6) ℚ), P₀ ≠ 0 ∧
      ∀ x : Fin 7 → ℕ, NormGrid4 x → B₀ ≤ max (x 2) (x 6) →
        MvPolynomial.aeval (ratioVec x) P₀ ≠ 0 →
        ∀ sel : Place ℚ → TreeChart,
          (∑ᶠ v : Place ℚ, v.weight *
            (Real.log (v.abv (treeJac (sel v) (ratioVec x))) -
              ArithmeticJacobian.penalty v (treeCoord (sel v) (ratioVec x)))) ≤
            (1 / 6 : ℝ) * Real.log (max (x 2) (x 6) : ℝ) := by
  by_contra hn
  push Not at hn
  let ρ := {p : MvPolynomial (Fin 6) ℚ // p ≠ 0}
  let ι := ℕ × Finset ρ
  let u : Ultrafilter ι := Ultrafilter.of atTop
  have hge (a : ι) : ∀ᶠ i in u, a ≤ i :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  let g (i : ι) : MvPolynomial (Fin 6) ℚ := ∏ p ∈ i.2, p.val
  have hg_ne (i : ι) : g i ≠ 0 := prod_ne_zero_iff.mpr fun p _ => p.property
  choose x hx hB hne sel hbad using fun i : ι => hn (max i.1 2) (g i) (hg_ne i)
  let B (i : ι) : ℕ := max (x i 2) (x i 6)
  let H (i : ι) : ℝ := Real.log (B i : ℝ)
  have hB_tendsto : Tendsto (fun i : ι => (B i : ℝ)) u atTop := by
    refine tendsto_atTop.2 fun y => ?_
    obtain ⟨n, hn_y⟩ := exists_nat_ge y
    filter_upwards [hge (n, ∅)] with i hi
    have h1 : n ≤ B i := hi.1.trans ((le_max_left i.1 2).trans (hB i))
    exact hn_y.trans (by exact_mod_cast h1)
  have hlim : Tendsto H u atTop := Real.tendsto_log_atTop.comp hB_tendsto
  let z_lim : Fin 6 → Ultrafield u (fun _ => ℚ) :=
    fun j => Ultrafield.mk (fun i => ratioVec (x i) j)
  have ha : AlgebraicIndependent ℚ z_lim := by
    refine algebraicIndependent_iff.mpr fun p hzero => ?_
    by_contra hnz
    rw [eval_mk_rat, Ultrafield.mk_eq_zero] at hzero
    let r : ρ := ⟨p, hnz⟩
    obtain ⟨i, hi, hpi⟩ := ((hge (0, {r})).and hzero).exists
    apply hne i
    rw [show g i = ∏ q ∈ i.2, q.val from rfl, map_prod]
    exact prod_eq_zero (hi.2 (mem_singleton_self r)) hpi
  let E := IntermediateField.adjoin ℚ (Set.range z_lim)
  have : Countable E := countable_adjoin_fin6 z_lim
  let z : Fin 6 → E := fun j =>
    ⟨z_lim j, IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)⟩
  let φ : E →+* Ultrafield u (fun _ => ℚ) := E.val.toRingHom
  have hz : AlgebraicIndependent ℚ z := AlgebraicIndependent.of_comp E.val ha
  have htop : IntermediateField.adjoin ℚ (Set.range z) = ⊤ := generate_top_fin6 z_lim
  have hb : IsTranscendenceBasis ℚ z := by
    refine IntermediateField.tb_iff.mpr ⟨hz, ?_⟩
    rw [htop]
    exact top_unique (IntermediateField.le_acl _)
  have hcheap : ∀ a : E, ∃ C, ∀ᶠ i in u, height ((φ a).rep i) ≤ C * H i := by
    let S : Subfield (Ultrafield u (fun _ => ℚ)) := Ultrafield.bddHeight hlim
    let T : IntermediateField ℚ (Ultrafield u (fun _ => ℚ)) :=
      S.toIntermediateField (fun q => by simp)
    have hnat_mem (k : Fin 7) : upLim u (fun i => (x i k : ℚ)) ∈ S := by
      refine Ultrafield.mk_mem_bddHeight.mpr ⟨1, .of_forall fun i => ?_⟩
      have hB1 : 1 ≤ B i := le_trans (by decide : 1 ≤ 2) ((le_max_right i.1 2).trans (hB i))
      have hle : ((x i k : ℤ)).natAbs ≤ (B i) ^ 1 := by
        rw [pow_one, Int.natAbs_natCast]
        exact (hx i).le_max k
      simpa [H, one_mul] using
        TruthMines.Core.NumberTheory.SurfaceSieve.int_height (z := (x i k : ℤ)) (X := B i) (d := 1) hB1 hle
    have hE_le : E ≤ T := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨j, rfl⟩
      change z_lim j ∈ S
      have heq : z_lim j =
          upLim u (fun i => (x i j.castSucc : ℚ)) /
            upLim u (fun i => (x i 6 : ℚ)) := by
        change upLim u (fun i => (x i j.castSucc : ℚ) / (x i 6 : ℚ)) = _
        simp only [div_eq_mul_inv]
        rw [← Pi.mul_def, map_mul, TruthMines.Core.NumberTheory.SurfaceSieve.through_inv]
      rw [heq]
      exact S.div_mem (hnat_mem j.castSucc) (hnat_mem 6)
    exact fun a => Ultrafield.mem_bddHeight.mp (show a.val ∈ S from hE_le a.property)
  have he_coord (c : TreeChart) (m : Fin 6) :
      upLim u (fun i => treeCoord c (ratioVec (x i)) m) = φ (treeCoord c z m) := by
    rw [up_treeCoord, map_treeCoord]
    rfl
  have he_jac (c : TreeChart) :
      upLim u (fun i => treeJac c (ratioVec (x i))) = φ (treeJac c z) := by
    rw [up_treeJac, map_treeJac]
    rfl
  have hanc0 (r₀ : Fin 7) : qCoord z (ancVertex r₀) ≠ 0 := by
    intro hh
    have hne_mk : upLim u
        (fun i => qCoord (ratioVec (x i)) (ancVertex r₀)) ≠ 0 := by
      refine Ultrafield.mk_ne_zero.mpr (.of_forall fun i => ?_)
      rw [qCoord_ratioVec ((hx i).pos 6).ne']
      exact div_ne_zero (Int.cast_ne_zero.mpr ((hx i).signedVertex_anc_ne_zero r₀))
        (Nat.cast_ne_zero.mpr ((hx i).pos 6).ne')
    apply hne_mk
    rw [up_qCoord]
    have hφ : φ (qCoord z (ancVertex r₀)) = qCoord z_lim (ancVertex r₀) := by
      rw [map_qCoord]
      rfl
    rw [← hφ, hh, map_zero]
  have hf0 (c : TreeChart) (m : Fin 6) : treeCoord c z m ≠ 0 := by
    intro hh
    have hne_mk : upLim u (fun i => treeCoord c (ratioVec (x i)) m) ≠ 0 :=
      Ultrafield.mk_ne_zero.mpr (.of_forall fun i => (hx i).treeCoord_ne_zero c m)
    exact hne_mk ((he_coord c m).trans (by rw [hh, map_zero]))
  have hj0 (c : TreeChart) : treeJac c z ≠ 0 := by
    intro hh
    have hne_mk : upLim u (fun i => treeJac c (ratioVec (x i))) ≠ 0 :=
      Ultrafield.mk_ne_zero.mpr (.of_forall fun i => (hx i).treeJac_ne_zero c)
    exact hne_mk ((he_jac c).trans (by rw [hh, map_zero]))
  have hfield_cost : NegligibleFieldCost u H (fun _ => ℚ) :=
    ⟨fun _ => 1, fun _ => zero_lt_one, fun _ => hlim.eventually (eventually_ge_atTop _)⟩
  have hvojta := rationalJacobianBound_of_jointRadical LinearForms.jointRadicalBound
    hlim hfield_cost φ hcheap z hz htop (kaehlerBasis hb)
    (fun c => treeCoord c z) hf0 (fun c => treeJac c z)
    (fun c => treeJac_eq_det c z hb (hanc0 c.1) (hf0 c)) hj0
    (by norm_num : (0 : ℝ) < 1 / 6)
  have hrep_coord : ∀ᶠ i in u, ∀ c m,
      treeCoord c (ratioVec (x i)) m = (φ (treeCoord c z m)).rep i :=
    eventually_all.mpr fun c => eventually_all.mpr fun m => Ultrafield.mk_eq_iff.mp (he_coord c m)
  have hrep_jac : ∀ᶠ i in u, ∀ c,
      treeJac c (ratioVec (x i)) = (φ (treeJac c z)).rep i :=
    eventually_all.mpr fun c => Ultrafield.mk_eq_iff.mp (he_jac c)
  obtain ⟨i, hvi, hci, hji⟩ := (hvojta.and (hrep_coord.and hrep_jac)).exists
  apply not_le_of_gt (hbad i)
  specialize hvi (sel i)
  have hfn_eq (c : TreeChart) :
      treeCoord c (ratioVec (x i)) = fun m => (φ (treeCoord c z m)).rep i :=
    funext (hci c)
  simpa only [hci, hji, hfn_eq, H, B, Nat.cast_max] using hvi

end TruthMines.SumsetsOfSquares

end
