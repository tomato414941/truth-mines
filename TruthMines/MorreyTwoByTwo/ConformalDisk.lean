import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.MorreyTwoByTwo.Basic

/-!
# Conformal Decomposition, Unit-Disk Minorant, and Non-Commuting $C_3$ Separation

This module formalizes the conformal/anti-conformal decomposition of $2 \times 2$ real matrices,
the closed-form unit-disk variational minorant `diskMinorant` (following the conformal unit-disk
envelope analyzed by Šverák and Agazzi–Guerra–Pasqualotto), its boundary dominance identity on
`‖row₀ A‖ = 1`, a self-contained algebraic proof of its global rank-one convexity across all of
`ℝ^{2×2}` (`isRankOneConvex_diskMinorant`), and our exact `-1 / 18` separation theorem on the
non-commuting $C_3$-symmetric four-atom zero-mean zero-determinant configuration `μ_{C₃}`.
-/

namespace TruthMines.MorreyTwoByTwo

/-- First row `(A 0 0, A 0 1)` of `A : Mat2`. -/
def row0 (A : Mat2) : Vec2 :=
  fun j => A 0 j

/-- Second row `(A 1 0, A 1 1)` of `A : Mat2`. -/
def row1 (A : Mat2) : Vec2 :=
  fun j => A 1 j

/-- Standard `+90°` planar rotation `J(x, y) = (-y, x)`, satisfying `det(u, v) = J u · v`. -/
def rot90 (v : Vec2) : Vec2 :=
  fun j => if j = 0 then -v 1 else v 0

/-- Conformal component `a_+(A) = (1/2) (row₁ A + J (row₀ A))`. -/
noncomputable def confPlus (A : Mat2) : Vec2 :=
  fun j => (row1 A j + rot90 (row0 A) j) / 2

/-- Anti-conformal component `a_-(A) = (1/2) (row₁ A - J (row₀ A))`. -/
noncomputable def confMinus (A : Mat2) : Vec2 :=
  fun j => (row1 A j - rot90 (row0 A) j) / 2

/-- Squared Euclidean norm `v₀² + v₁²` on `Vec2`. -/
def normSq2 (v : Vec2) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2

/-- Euclidean norm `√(v₀² + v₁²)` on `Vec2`. -/
noncomputable def norm2 (v : Vec2) : ℝ :=
  Real.sqrt (normSq2 v)

theorem normSq2_nonneg (v : Vec2) : 0 ≤ normSq2 v := by
  unfold normSq2
  positivity

theorem norm2_nonneg (v : Vec2) : 0 ≤ norm2 v :=
  Real.sqrt_nonneg _

theorem norm2_sq (v : Vec2) : norm2 v ^ 2 = normSq2 v :=
  Real.sq_sqrt (normSq2_nonneg v)

theorem norm2_le_iff_normSq2_le {v : Vec2} {r : ℝ} (hr : 0 ≤ r) :
    norm2 v ≤ r ↔ normSq2 v ≤ r ^ 2 := by
  unfold norm2
  rw [Real.sqrt_le_left hr]

theorem norm2_neg (v : Vec2) : norm2 (fun j => -v j) = norm2 v := by
  unfold norm2 normSq2
  ring_nf

theorem norm2_add_le (u v : Vec2) :
    norm2 (fun j => u j + v j) ≤ norm2 u + norm2 v := by
  have hsum_nonneg : 0 ≤ norm2 u + norm2 v := add_nonneg (norm2_nonneg u) (norm2_nonneg v)
  rw [norm2_le_iff_normSq2_le hsum_nonneg]
  have hcs : u 0 * v 0 + u 1 * v 1 ≤ norm2 u * norm2 v := by
    by_cases hpos : u 0 * v 0 + u 1 * v 1 ≤ 0
    · exact hpos.trans (mul_nonneg (norm2_nonneg u) (norm2_nonneg v))
    · have hsq : (u 0 * v 0 + u 1 * v 1) ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
        rw [mul_pow, norm2_sq, norm2_sq]
        unfold normSq2
        have hlag : (u 0 * v 1 - u 1 * v 0) ^ 2 ≥ 0 := sq_nonneg _
        nlinarith
      nlinarith [mul_nonneg (norm2_nonneg u) (norm2_nonneg v)]
  calc normSq2 (fun j => u j + v j)
      = normSq2 u + normSq2 v + 2 * (u 0 * v 0 + u 1 * v 1) := by
          unfold normSq2; ring
    _ = norm2 u ^ 2 + norm2 v ^ 2 + 2 * (u 0 * v 0 + u 1 * v 1) := by
          rw [norm2_sq, norm2_sq]
    _ ≤ norm2 u ^ 2 + norm2 v ^ 2 + 2 * (norm2 u * norm2 v) := by linarith
    _ = (norm2 u + norm2 v) ^ 2 := by ring

theorem norm2_sub_le (u v : Vec2) :
    norm2 (fun j => u j - v j) ≤ norm2 u + norm2 v := by
  have heq : (fun j => u j - v j) = (fun j => u j + (-v j)) := by ext j; ring
  rw [heq]
  exact (norm2_add_le u (fun j => -v j)).trans (by rw [norm2_neg])

theorem norm2_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Vec2) :
    norm2 (fun j => c * v j) = c * norm2 v := by
  have hsq : normSq2 (fun j => c * v j) = c ^ 2 * normSq2 v := by
    unfold normSq2; ring
  unfold norm2
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Conformal determinant identity: `det A = ‖a_+(A)‖² - ‖a_-(A)‖²`. -/
theorem det_eq_confPlus_sq_sub_confMinus_sq (A : Mat2) :
    A.det = norm2 (confPlus A) ^ 2 - norm2 (confMinus A) ^ 2 := by
  rw [norm2_sq, norm2_sq, det_mat2]
  unfold normSq2 confPlus confMinus row0 row1 rot90
  simp only [↓reduceIte, Fin.isValue, one_ne_zero]
  ring

theorem norm2_confPlus_eq_confMinus_of_isRankOne {M : Mat2} (hM : IsRankOne M) :
    norm2 (confPlus M) = norm2 (confMinus M) := by
  have hdet : M.det = 0 := (isRankOne_iff_det_eq_zero M).mp hM
  rw [det_eq_confPlus_sq_sub_confMinus_sq] at hdet
  have hsq : norm2 (confPlus M) ^ 2 = norm2 (confMinus M) ^ 2 := sub_eq_zero.mp hdet
  have hp := norm2_nonneg (confPlus M)
  have hm := norm2_nonneg (confMinus M)
  nlinarith

/-- Exact row-0 squared norm decomposition in terms of `confPlus` and `confMinus`. -/
theorem normSq2_row0_eq (A : Mat2) :
    normSq2 (row0 A) = normSq2 (fun j => confPlus A j - confMinus A j) := by
  unfold normSq2 confPlus confMinus row0 row1 rot90
  simp only [↓reduceIte, Fin.isValue, one_ne_zero]
  ring

/-- Triangle-inequality sandwich `‖a_+(A)‖ - ‖a_-(A)‖ ≤ ‖row₀ A‖ ≤ ‖a_+(A)‖ + ‖a_-(A)‖`. -/
theorem norm2_row0_le_add (A : Mat2) :
    norm2 (row0 A) ≤ norm2 (confPlus A) + norm2 (confMinus A) := by
  have heq : norm2 (row0 A) = norm2 (fun j => confPlus A j - confMinus A j) := by
    unfold norm2
    rw [normSq2_row0_eq]
  rw [heq]
  exact norm2_sub_le (confPlus A) (confMinus A)

theorem sub_le_norm2_row0 (A : Mat2) :
    norm2 (confPlus A) - norm2 (confMinus A) ≤ norm2 (row0 A) := by
  have h1 : norm2 (confPlus A) ≤
      norm2 (fun j => confPlus A j - confMinus A j) + norm2 (confMinus A) := by
    have hsum : confPlus A = fun j => (confPlus A j - confMinus A j) + confMinus A j := by
      ext j; ring
    conv_lhs => rw [hsum]
    exact norm2_add_le _ _
  have heq : norm2 (fun j => confPlus A j - confMinus A j) = norm2 (row0 A) := by
    unfold norm2
    rw [normSq2_row0_eq]
  linarith

/-- Convex outer envelope `F(A) = 2 ‖a_+(A)‖ - 1 = ‖row₁ A + J (row₀ A)‖ - 1`. -/
noncomputable def diskBoundaryConvex (A : Mat2) : ℝ :=
  2 * norm2 (confPlus A) - 1

/-- Unit-disk variational minorant `L(A)`: equals `max (det A) (2 ‖a_+(A)‖ - 1)` inside the
first-row unit disk `‖row₀ A‖ ≤ 1`, and `2 ‖a_+(A)‖ - 1` outside. -/
noncomputable def diskMinorant (A : Mat2) : ℝ :=
  if norm2 (row0 A) ≤ 1 then max A.det (diskBoundaryConvex A) else diskBoundaryConvex A

theorem diskBoundaryConvex_le_diskMinorant (A : Mat2) :
    diskBoundaryConvex A ≤ diskMinorant A := by
  unfold diskMinorant
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- Algebraic factorization `det A - F(A) = (1 - ‖a_+‖ - ‖a_-‖)(1 - ‖a_+‖ + ‖a_-‖)`. -/
theorem det_sub_diskBoundaryConvex (A : Mat2) :
    A.det - diskBoundaryConvex A =
      (1 - norm2 (confPlus A) - norm2 (confMinus A)) *
        (1 - norm2 (confPlus A) + norm2 (confMinus A)) := by
  rw [det_eq_confPlus_sq_sub_confMinus_sq]
  unfold diskBoundaryConvex
  ring

/-- Crucial boundary dominance: whenever `‖row₀ A‖ = 1`, `det A ≤ F(A)`, so `diskMinorant` has no
downward jump or concave kink across the unit circle `‖row₀ A‖ = 1`. -/
theorem det_le_diskBoundaryConvex_of_norm2_row0_eq_one {A : Mat2}
    (h1 : norm2 (row0 A) = 1) :
    A.det ≤ diskBoundaryConvex A := by
  have hsum : 1 ≤ norm2 (confPlus A) + norm2 (confMinus A) := by
    rw [← h1]; exact norm2_row0_le_add A
  have hdiff : norm2 (confPlus A) - norm2 (confMinus A) ≤ 1 := by
    rw [← h1]; exact sub_le_norm2_row0 A
  have hfac := det_sub_diskBoundaryConvex A
  have h_le : (1 - norm2 (confPlus A) - norm2 (confMinus A)) *
      (1 - norm2 (confPlus A) + norm2 (confMinus A)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

theorem diskMinorant_eq_diskBoundaryConvex_of_norm2_row0_eq_one {A : Mat2}
    (h1 : norm2 (row0 A) = 1) :
    diskMinorant A = diskBoundaryConvex A := by
  unfold diskMinorant
  rw [ite_eq_left_iff.mpr fun h => absurd (le_of_eq h1) h]
  exact max_eq_right (det_le_diskBoundaryConvex_of_norm2_row0_eq_one h1)

/-- `diskBoundaryConvex` is globally convex (and hence rank-one convex) on `ℝ^{2×2}`. -/
theorem convex_segment_diskBoundaryConvex (A B : Mat2) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    diskBoundaryConvex (t • A + (1 - t) • B) ≤
      t * diskBoundaryConvex A + (1 - t) * diskBoundaryConvex B := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hlin : confPlus (t • A + (1 - t) • B) =
      fun j => t * confPlus A j + (1 - t) * confPlus B j := by
    ext j
    unfold confPlus row0 row1 rot90
    fin_cases j <;> simp [Matrix.add_apply, Matrix.smul_apply] <;> ring
  have hnorm : norm2 (confPlus (t • A + (1 - t) • B)) ≤
      t * norm2 (confPlus A) + (1 - t) * norm2 (confPlus B) := by
    rw [hlin]
    calc norm2 (fun j => t * confPlus A j + (1 - t) * confPlus B j)
        ≤ norm2 (fun j => t * confPlus A j) + norm2 (fun j => (1 - t) * confPlus B j) :=
            norm2_add_le _ _
      _ = t * norm2 (confPlus A) + (1 - t) * norm2 (confPlus B) := by
            rw [norm2_smul_nonneg ht0, norm2_smul_nonneg h1t]
  unfold diskBoundaryConvex
  linarith

theorem isRankOneConvex_diskBoundaryConvex : IsRankOneConvex diskBoundaryConvex := by
  intro A B t _ ht0 ht1
  exact convex_segment_diskBoundaryConvex A B ht0 ht1

/-- Exact $O(2)$-invariant conformal piecewise characterization of `diskMinorant` on `ℝ^{2×2}`:
`diskMinorant A = if ‖a_+(A)‖ + ‖a_-(A)‖ ≤ 1 then det A else 2 ‖a_+(A)‖ - 1`. -/
theorem diskMinorant_eq_ite_conformal_sum (A : Mat2) :
    diskMinorant A =
      if norm2 (confPlus A) + norm2 (confMinus A) ≤ 1 then A.det else diskBoundaryConvex A := by
  have hfac := det_sub_diskBoundaryConvex A
  have h_add := norm2_row0_le_add A
  have h_sub := sub_le_norm2_row0 A
  have h_pm := norm2_nonneg (confMinus A)
  unfold diskMinorant
  split_ifs with hrow hsum hsum2
  · have hge : diskBoundaryConvex A ≤ A.det := by
      have hprod : 0 ≤ (1 - norm2 (confPlus A) - norm2 (confMinus A)) *
          (1 - norm2 (confPlus A) + norm2 (confMinus A)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    exact max_eq_left hge
  · have hle : A.det ≤ diskBoundaryConvex A := by
      have hdiff1 : norm2 (confPlus A) - norm2 (confMinus A) ≤ 1 := h_sub.trans hrow
      have hprod : (1 - norm2 (confPlus A) - norm2 (confMinus A)) *
          (1 - norm2 (confPlus A) + norm2 (confMinus A)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    exact max_eq_right hle
  · exact absurd (h_add.trans hsum2) hrow
  · rfl

theorem det_le_diskMinorant_of_sub_le_one {X : Mat2}
    (hsub : norm2 (confPlus X) - norm2 (confMinus X) ≤ 1) :
    X.det ≤ diskMinorant X := by
  rw [diskMinorant_eq_ite_conformal_sum]
  split_ifs with hsum
  · exact le_rfl
  · have hfac := det_sub_diskBoundaryConvex X
    have hprod : (1 - norm2 (confPlus X) - norm2 (confMinus X)) *
        (1 - norm2 (confPlus X) + norm2 (confMinus X)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith

theorem sub_le_add_of_isRankOne_sub {X C : Mat2} (hXC : IsRankOne (X - C)) :
    norm2 (confPlus X) - norm2 (confMinus X) ≤
      norm2 (confPlus C) + norm2 (confMinus C) := by
  have heq_norm := norm2_confPlus_eq_confMinus_of_isRankOne hXC
  have h1 : norm2 (confPlus X) ≤ norm2 (confPlus C) + norm2 (confPlus (X - C)) := by
    have hsum : confPlus X = fun j => confPlus C j + confPlus (X - C) j := by
      ext j
      unfold confPlus row0 row1 rot90
      fin_cases j <;> simp [Matrix.sub_apply] <;> ring
    conv_lhs => rw [hsum]
    exact norm2_add_le _ _
  have h2 : norm2 (confMinus (X - C)) ≤ norm2 (confMinus X) + norm2 (confMinus C) := by
    have hdiff : confMinus (X - C) = fun j => confMinus X j - confMinus C j := by
      ext j
      unfold confMinus row0 row1 rot90
      fin_cases j <;> simp [Matrix.sub_apply] <;> ring
    rw [hdiff]
    exact norm2_sub_le _ _
  linarith

/-- **`diskMinorant` is globally rank-one convex on all of `ℝ^{2×2}`.** -/
theorem isRankOneConvex_diskMinorant : IsRankOneConvex diskMinorant := by
  intro A B t hAB ht0 ht1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  set C : Mat2 := t • A + (1 - t) • B
  by_cases hC : norm2 (confPlus C) + norm2 (confMinus C) ≤ 1
  · have hLC : diskMinorant C = C.det := by
      rw [diskMinorant_eq_ite_conformal_sum, ite_eq_left_iff.mpr fun h => absurd hC h]
    have hAC_rk : IsRankOne (A - C) := by
      have hAC_eq : A - C = (1 - t) • (A - B) := by
        ext i j; simp [C, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
      rw [hAC_eq]
      exact isRankOne_smul (1 - t) hAB
    have hBC_rk : IsRankOne (B - C) := by
      have hBC_eq : B - C = (-t) • (A - B) := by
        ext i j; simp [C, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
      rw [hBC_eq]
      exact isRankOne_smul (-t) hAB
    have hLA : A.det ≤ diskMinorant A :=
      det_le_diskMinorant_of_sub_le_one ((sub_le_add_of_isRankOne_sub hAC_rk).trans hC)
    have hLB : B.det ≤ diskMinorant B :=
      det_le_diskMinorant_of_sub_le_one ((sub_le_add_of_isRankOne_sub hBC_rk).trans hC)
    rw [hLC]
    calc C.det
        = t * A.det + (1 - t) * B.det := det_segment_of_isRankOne hAB t
      _ ≤ t * diskMinorant A + (1 - t) * diskMinorant B :=
          add_le_add (mul_le_mul_of_nonneg_left hLA ht0) (mul_le_mul_of_nonneg_left hLB h1t)
  · have hLC : diskMinorant C = diskBoundaryConvex C := by
      rw [diskMinorant_eq_ite_conformal_sum, ite_eq_right_iff.mpr fun h => absurd h hC]
    rw [hLC]
    calc diskBoundaryConvex C
        ≤ t * diskBoundaryConvex A + (1 - t) * diskBoundaryConvex B :=
            convex_segment_diskBoundaryConvex A B ht0 ht1
      _ ≤ t * diskMinorant A + (1 - t) * diskMinorant B :=
            add_le_add
              (mul_le_mul_of_nonneg_left (diskBoundaryConvex_le_diskMinorant A) ht0)
              (mul_le_mul_of_nonneg_left (diskBoundaryConvex_le_diskMinorant B) h1t)

/-!
## Exact `-1 / 18` Separation of the Non-Commuting $C_3$-Symmetric Configuration `μ_{C₃}`
-/

/-- Identity `2 × 2` matrix `I₂`. -/
def matId2 : Mat2 :=
  Matrix.of fun i j => if i = j then 1 else 0

/-- Atom `0` of `μ_{C₃}`: `-I₂`. -/
def c3Atom0 : Mat2 :=
  -matId2

/-- Spoke matrix `I₂ + √2 · [[c, s], [s, -c]]` for any `(c, s)` on the unit circle `c² + s² = 1`. -/
noncomputable def c3Spoke (c s : ℝ) : Mat2 :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 1 + Real.sqrt 2 * c else Real.sqrt 2 * s
    else
      if j = 0 then Real.sqrt 2 * s else 1 - Real.sqrt 2 * c

/-- Shifted-and-scaled unit-disk separator `Φ(A) = L((2/3)(A - I₂)) - L(-(2/3) I₂)`. -/
noncomputable def c3DiskSeparator (A : Mat2) : ℝ :=
  diskMinorant ((2 / 3 : ℝ) • (A - matId2)) - diskMinorant ((2 / 3 : ℝ) • (-matId2))

theorem isRankOneConvex_c3DiskSeparator : IsRankOneConvex c3DiskSeparator := by
  have hscale : ∀ X : Mat2, ((2 / 3 : ℝ) • X) = ((2 / 3 : ℝ) • matId2) * X * matId2 := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matId2, Matrix.mul_apply, Matrix.smul_apply]
  have hmain : IsRankOneConvex (fun A : Mat2 => diskMinorant ((2 / 3 : ℝ) • (A - matId2))) := by
    have hmul := isRankOneConvex_diskMinorant.comp_mul_left_right ((2 / 3 : ℝ) • matId2) matId2
    have heq : (fun A : Mat2 => diskMinorant ((2 / 3 : ℝ) • A)) =
        (fun A : Mat2 => diskMinorant (((2 / 3 : ℝ) • matId2) * A * matId2)) := by
      ext A; rw [hscale]
    rw [← heq] at hmul
    exact hmul.translate matId2
  have hconst := isRankOneConvex_const (-diskMinorant ((2 / 3 : ℝ) • (-matId2)))
  have hcomb := hmain.add hconst
  convert hcomb using 1
  ext A
  unfold c3DiskSeparator
  ring

theorem diskMinorant_neg_two_thirds_id :
    diskMinorant ((2 / 3 : ℝ) • (-matId2)) = 4 / 9 := by
  rw [diskMinorant_eq_ite_conformal_sum]
  have hp : norm2 (confPlus ((2 / 3 : ℝ) • (-matId2))) = 2 / 3 := by
    have hsq : normSq2 (confPlus ((2 / 3 : ℝ) • (-matId2))) = (2 / 3 : ℝ) ^ 2 := by
      unfold normSq2 confPlus row0 row1 rot90 matId2
      simp [Matrix.smul_apply]
    unfold norm2
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hm : norm2 (confMinus ((2 / 3 : ℝ) • (-matId2))) = 0 := by
    have hsq : normSq2 (confMinus ((2 / 3 : ℝ) • (-matId2))) = 0 := by
      unfold normSq2 confMinus row0 row1 rot90 matId2
      simp [Matrix.smul_apply]
    unfold norm2
    rw [hsq, Real.sqrt_zero]
  have hcond : norm2 (confPlus ((2 / 3 : ℝ) • (-matId2))) +
      norm2 (confMinus ((2 / 3 : ℝ) • (-matId2))) ≤ 1 := by
    rw [hp, hm]; norm_num
  rw [ite_eq_left_iff.mpr fun h => absurd hcond h, det_mat2]
  simp [matId2, Matrix.smul_apply]
  norm_num

theorem diskMinorant_c3Atom0_shifted :
    diskMinorant ((2 / 3 : ℝ) • (c3Atom0 - matId2)) = 5 / 3 := by
  rw [diskMinorant_eq_ite_conformal_sum]
  have hp : norm2 (confPlus ((2 / 3 : ℝ) • (c3Atom0 - matId2))) = 4 / 3 := by
    have hsq : normSq2 (confPlus ((2 / 3 : ℝ) • (c3Atom0 - matId2))) = (4 / 3 : ℝ) ^ 2 := by
      unfold normSq2 confPlus row0 row1 rot90 c3Atom0 matId2
      simp [Matrix.smul_apply]
      norm_num
    unfold norm2
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hm : norm2 (confMinus ((2 / 3 : ℝ) • (c3Atom0 - matId2))) = 0 := by
    have hsq : normSq2 (confMinus ((2 / 3 : ℝ) • (c3Atom0 - matId2))) = 0 := by
      unfold normSq2 confMinus row0 row1 rot90 c3Atom0 matId2
      simp [Matrix.smul_apply]
    unfold norm2
    rw [hsq, Real.sqrt_zero]
  have hcond : ¬ (norm2 (confPlus ((2 / 3 : ℝ) • (c3Atom0 - matId2))) +
      norm2 (confMinus ((2 / 3 : ℝ) • (c3Atom0 - matId2))) ≤ 1) := by
    rw [hp, hm]; norm_num
  rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
  unfold diskBoundaryConvex
  rw [hp]
  norm_num

theorem diskMinorant_c3Spoke_shifted {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    diskMinorant ((2 / 3 : ℝ) • (c3Spoke c s - matId2)) = -8 / 9 := by
  rw [diskMinorant_eq_ite_conformal_sum]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : norm2 (confPlus ((2 / 3 : ℝ) • (c3Spoke c s - matId2))) = 0 := by
    have hsq : normSq2 (confPlus ((2 / 3 : ℝ) • (c3Spoke c s - matId2))) = 0 := by
      unfold normSq2 confPlus row0 row1 rot90 c3Spoke matId2
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, ↓reduceIte, Fin.isValue,
        one_ne_zero, zero_ne_one, smul_eq_mul]
      ring
    unfold norm2
    rw [hsq, Real.sqrt_zero]
  have hm_sq : normSq2 (confMinus ((2 / 3 : ℝ) • (c3Spoke c s - matId2))) = 8 / 9 := by
    unfold normSq2 confMinus row0 row1 rot90 c3Spoke matId2
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, ↓reduceIte, Fin.isValue,
      one_ne_zero, zero_ne_one, smul_eq_mul]
    calc ((2 / 3 * (Real.sqrt 2 * s - 0) - -(2 / 3 * (Real.sqrt 2 * s - 0))) / 2) ^ 2 +
            ((2 / 3 * (1 - Real.sqrt 2 * c - 1) - 2 / 3 * (1 + Real.sqrt 2 * c - 1)) / 2) ^ 2
        = (4 / 9) * Real.sqrt 2 ^ 2 * (c ^ 2 + s ^ 2) := by ring
      _ = 8 / 9 := by rw [hs2, hcs]; ring
  have hm_le : norm2 (confMinus ((2 / 3 : ℝ) • (c3Spoke c s - matId2))) ≤ 1 := by
    rw [norm2_le_iff_normSq2_le (by norm_num), hm_sq]
    norm_num
  have hcond : norm2 (confPlus ((2 / 3 : ℝ) • (c3Spoke c s - matId2))) +
      norm2 (confMinus ((2 / 3 : ℝ) • (c3Spoke c s - matId2))) ≤ 1 := by
    rw [hp, zero_add]
    exact hm_le
  rw [ite_eq_left_iff.mpr fun h => absurd hcond h, det_mat2]
  unfold c3Spoke matId2
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, ↓reduceIte, Fin.isValue,
    one_ne_zero, zero_ne_one, smul_eq_mul]
  calc 2 / 3 * (1 + Real.sqrt 2 * c - 1) * (2 / 3 * (1 - Real.sqrt 2 * c - 1)) -
          2 / 3 * (Real.sqrt 2 * s - 0) * (2 / 3 * (Real.sqrt 2 * s - 0))
      = -(4 / 9) * Real.sqrt 2 ^ 2 * (c ^ 2 + s ^ 2) := by ring
    _ = -8 / 9 := by rw [hs2, hcs]; ring

/-- **Exact `-1 / 18` separation theorem**: for ANY three unit vectors `(c_k, s_k)` on `S¹`
(in particular the non-commuting $C_3$ eigenframes at `0°, 120°, 240°`), the translated unit-disk
quasiconvex separator `c3DiskSeparator` evaluates to `-1 / 18 < 0` on
`μ = (1/2) δ_{-I₂} + (1/6) ∑_{k=0}^2 δ_{c3Spoke(c_k, s_k)}`. -/
theorem c3NonCommuting_expectation_eq_neg_one_div_eighteen
    {c₁ s₁ c₂ s₂ c₃ s₃ : ℝ}
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (h₃ : c₃ ^ 2 + s₃ ^ 2 = 1) :
    (1 / 2 : ℝ) * c3DiskSeparator c3Atom0 +
      (1 / 6 : ℝ) * c3DiskSeparator (c3Spoke c₁ s₁) +
      (1 / 6 : ℝ) * c3DiskSeparator (c3Spoke c₂ s₂) +
      (1 / 6 : ℝ) * c3DiskSeparator (c3Spoke c₃ s₃) = -1 / 18 := by
  unfold c3DiskSeparator
  rw [diskMinorant_neg_two_thirds_id,
      diskMinorant_c3Atom0_shifted,
      diskMinorant_c3Spoke_shifted h₁,
      diskMinorant_c3Spoke_shifted h₂,
      diskMinorant_c3Spoke_shifted h₃]
  norm_num

end TruthMines.MorreyTwoByTwo
