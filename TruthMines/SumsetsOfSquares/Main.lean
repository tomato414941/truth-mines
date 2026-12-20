module

public import TruthMines.SumsetsOfSquares.Additive
public import TruthMines.SumsetsOfSquares.LocalGlobal
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial growth of sumsets of squares (Ben Green's Open Problem 60)

Combining the adelic local-global height contradiction on `NormGrid4` (`normGrid4_vanishing`)
with finite-box polynomial absorption yields a single nonzero multivariate polynomial
`P_all ∈ MvPolynomial (Fin 6) ℚ` vanishing on the projective ratio vector of every `4 × 4`
grid of squares `(u, v)` with `0 < v 0`.

Partitioning the interior rows and columns of any `(3S + 2) × (3S + 2)` square grid
(where `S = 6 · deg(P_all) + 1`) into six disjoint blocks of size `S` forces `P_all` to vanish
identically on a `6`-dimensional Cartesian product `∏_{i < 6} U_i ⊆ ℚ⁶` with `#(U_i) = S`,
contradicting the Schwartz–Zippel bound. Together with `green_60_of_no_square_grid`, this
resolves Ben Green's Open Problem 60 unconditionally.
-/

@[expose] public section

open Finset MvPolynomial
open scoped Pointwise Classical NNRat

namespace TruthMines.SumsetsOfSquares

/-- One nonzero polynomial in `ℚ[X₀, …, X₅]` vanishes on `ratioVec` of every `4 × 4` square
grid `(u, v)` satisfying `0 < v 0`. -/
private lemma exists_vanishing_poly_grid4 :
    ∃ P : MvPolynomial (Fin 6) ℚ, P ≠ 0 ∧
      ∀ u v : Fin 4 → ℕ, IsSquareGrid 4 u v → 0 < v 0 →
        aeval (ratioVec ![u 1 - u 0, u 2 - u 0, u 3 - u 0,
          v 0 + u 0, v 1 + u 0, v 2 + u 0, v 3 + u 0]) P = 0 := by
  obtain ⟨B, P₀, hP₀, hvan⟩ := normGrid4_vanishing
  let smallBox : Finset (Fin 7 → ℕ) := Fintype.piFinset (fun _ : Fin 7 => range B)
  let P : MvPolynomial (Fin 6) ℚ :=
    P₀ * ∏ x ∈ smallBox, (X (0 : Fin 6) - C (ratioVec x 0))
  have hlin_ne (q : ℚ) : (X (0 : Fin 6) - C q : MvPolynomial (Fin 6) ℚ) ≠ 0 := by
    intro h0
    have hev := congrArg (eval (fun _ : Fin 6 => q + 1)) h0
    simp at hev
  have hP_ne : P ≠ 0 :=
    mul_ne_zero hP₀ (prod_ne_zero_iff.mpr fun x _ => hlin_ne (ratioVec x 0))
  refine ⟨P, hP_ne, fun u v hgrid hv0 => ?_⟩
  obtain ⟨x, hx, hrat⟩ := normGrid4_of_squareGrid4 hgrid hv0
  rw [← hrat]
  by_cases hlarge : B ≤ max (x 2) (x 6)
  · dsimp only [P]
    rw [map_mul, hvan x hx hlarge, zero_mul]
  · push Not at hlarge
    have hx_mem : x ∈ smallBox :=
      Fintype.mem_piFinset.mpr fun k => mem_range.mpr ((hx.le_max k).trans_lt hlarge)
    have hprod0 : aeval (ratioVec x)
        (∏ y ∈ smallBox, (X (0 : Fin 6) - C (ratioVec y 0))) = 0 := by
      rw [map_prod]
      refine prod_eq_zero hx_mem ?_
      simp
    dsimp only [P]
    rw [map_mul, hprod0, mul_zero]

/-- There exists `M ≥ 2` such that no `M × M` grid of squares exists in `ℕ`. -/
private lemma exists_no_square_grid :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ a b : Fin M → ℕ, ¬ IsSquareGrid M a b := by
  obtain ⟨P, hP, hvan⟩ := exists_vanishing_poly_grid4
  let Δ := P.totalDegree
  let S := 6 * Δ + 1
  let M := 3 * S + 2
  have hS_pos : 0 < S := by omega
  refine ⟨M, by omega, fun a b hgrid => ?_⟩
  obtain ⟨ha, hb, hsq⟩ := hgrid
  let i0 : Fin M := ⟨0, by omega⟩
  let j_top : Fin M := ⟨3 * S + 1, by omega⟩
  let a₀ := a i0
  let D := b j_top + a₀
  have hb1_pos : 0 < b ⟨1, by omega⟩ :=
    (Nat.zero_le (b i0)).trans_lt (hb (show i0 < ⟨1, by omega⟩ by simp [i0]))
  have hD_pos : 0 < D := by
    have hle : b ⟨1, by omega⟩ ≤ b j_top :=
      hb.monotone (show (⟨1, by omega⟩ : Fin M) ≤ j_top by simp [j_top, Fin.le_def])
    omega
  have hDq_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hblk_lt (blk : Fin 3) (t : Fin S) : blk.val * S + 1 + t.val < M := by
    have hmul : blk.val * S ≤ 2 * S := Nat.mul_le_mul_right S (by omega)
    dsimp [M]
    omega
  let blockIdx (blk : Fin 3) (t : Fin S) : Fin M :=
    ⟨blk.val * S + 1 + t.val, hblk_lt blk t⟩
  let valAt (i : Fin 6) (t : Fin S) : ℚ :=
    if h : i.val < 3 then
      (((a (blockIdx ⟨i.val, h⟩ t) - a₀ : ℕ) : ℚ) / (D : ℚ))
    else
      (((b (blockIdx ⟨i.val - 3, by omega⟩ t) + a₀ : ℕ) : ℚ) / (D : ℚ))
  have hvalAt_inj (i : Fin 6) : Function.Injective (valAt i) := by
    intro t₁ t₂ heq
    by_cases h : i.val < 3
    · simp only [valAt, h, ↓reduceDIte, div_left_inj' hDq_ne, Nat.cast_inj] at heq
      have hge1 : a₀ ≤ a (blockIdx ⟨i.val, h⟩ t₁) :=
        ha.monotone (show i0 ≤ blockIdx ⟨i.val, h⟩ t₁ by simp [i0, blockIdx])
      have hge2 : a₀ ≤ a (blockIdx ⟨i.val, h⟩ t₂) :=
        ha.monotone (show i0 ≤ blockIdx ⟨i.val, h⟩ t₂ by simp [i0, blockIdx])
      have ha_eq : a (blockIdx ⟨i.val, h⟩ t₁) = a (blockIdx ⟨i.val, h⟩ t₂) := by omega
      have hidx_eq := congrArg Fin.val (ha.injective ha_eq)
      dsimp [blockIdx] at hidx_eq
      exact Fin.ext (by omega)
    · simp only [valAt, h, ↓reduceDIte, div_left_inj' hDq_ne, Nat.cast_inj] at heq
      have hb_eq : b (blockIdx ⟨i.val - 3, by omega⟩ t₁) =
          b (blockIdx ⟨i.val - 3, by omega⟩ t₂) := by omega
      have hidx_eq := congrArg Fin.val (hb.injective hb_eq)
      dsimp [blockIdx] at hidx_eq
      exact Fin.ext (by omega)
  let U (i : Fin 6) : Finset ℚ := univ.image (valAt i)
  have hU_card (i : Fin 6) : (U i).card = S := by
    rw [card_image_of_injective _ (hvalAt_inj i), card_univ, Fintype.card_fin]
  have hall_zero : ∀ y ∈ Fintype.piFinset U, eval y P = 0 := by
    intro y hy
    have hmem (i : Fin 6) : ∃ t : Fin S, valAt i t = y i := by
      obtain ⟨t, _, ht⟩ := mem_image.mp (Fintype.mem_piFinset.mp hy i)
      exact ⟨t, ht⟩
    choose τ hτ using hmem
    let uSub : Fin 4 → ℕ :=
      ![a i0, a (blockIdx 0 (τ 0)), a (blockIdx 1 (τ 1)), a (blockIdx 2 (τ 2))]
    let vSub : Fin 4 → ℕ :=
      ![b (blockIdx 0 (τ 3)), b (blockIdx 1 (τ 4)), b (blockIdx 2 (τ 5)), b j_top]
    have hu_mono : StrictMono uSub := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp_all [uSub]
      all_goals
        apply ha
        simp only [i0, blockIdx, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
          zero_mul, one_mul]
        omega
    have hv_mono : StrictMono vSub := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp_all [vSub]
      all_goals
        apply hb
        simp only [j_top, blockIdx, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
          zero_mul, one_mul]
        omega
    have hsub_sq : ∀ p q : Fin 4, IsSquare (uSub p + vSub q) := by
      intro p q
      fin_cases p <;> fin_cases q <;> simp [uSub, vSub, hsq]
    have hv0_pos : 0 < vSub 0 := by
      have hle : b ⟨1, by omega⟩ ≤ b (blockIdx 0 (τ 3)) :=
        hb.monotone (show (⟨1, by omega⟩ : Fin M) ≤ blockIdx 0 (τ 3) by
          simp [blockIdx, Fin.le_def])
      exact hb1_pos.trans_le hle
    have hzero := hvan uSub vSub ⟨hu_mono, hv_mono, hsub_sq⟩ hv0_pos
    have hy_eq : ratioVec ![uSub 1 - uSub 0, uSub 2 - uSub 0, uSub 3 - uSub 0,
        vSub 0 + uSub 0, vSub 1 + uSub 0, vSub 2 + uSub 0, vSub 3 + uSub 0] = y := by
      funext i
      rw [← hτ i]
      fin_cases i <;> simp [ratioVec, valAt, uSub, vSub, a₀, D]
    rw [hy_eq, aeval_eq_eval] at hzero
    exact hzero
  have hfilt : (Fintype.piFinset U).filter (fun y => eval y P = 0) = Fintype.piFinset U :=
    filter_eq_self.mpr hall_zero
  have hsz := schwartz_zippel_sum_degreeOf hP U
  rw [hfilt, Fintype.card_piFinset] at hsz
  have hprod_pos : (0 : ℚ≥0) < ∏ i : Fin 6, ((U i).card : ℚ≥0) :=
    prod_pos fun i _ => by rw [hU_card i]; exact Nat.cast_pos.mpr hS_pos
  have hlhs : ((∏ i : Fin 6, (U i).card : ℕ) : ℚ≥0) /
      ∏ i : Fin 6, ((U i).card : ℚ≥0) = 1 := by
    rw [Nat.cast_prod, div_self hprod_pos.ne']
  rw [hlhs] at hsz
  have hrhs : ∑ i : Fin 6, (P.degreeOf i : ℚ≥0) / ((U i).card : ℚ≥0) < 1 := by
    calc
      ∑ i : Fin 6, (P.degreeOf i : ℚ≥0) / ((U i).card : ℚ≥0)
        ≤ ∑ _i : Fin 6, (Δ : ℚ≥0) / (S : ℚ≥0) := by
          refine sum_le_sum fun i _ => ?_
          rw [hU_card i]
          have hdeg : P.degreeOf i ≤ Δ := degreeOf_le_totalDegree P i
          gcongr
      _ = (6 * (Δ : ℚ≥0)) / ((6 * Δ + 1 : ℕ) : ℚ≥0) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]
          rfl
      _ < 1 := by
          rw [div_lt_one (by exact_mod_cast hS_pos)]
          exact_mod_cast (Nat.lt_succ_self (6 * Δ))
  exact (hsz.trans_lt hrhs).false

/-- **Ben Green's Open Problem 60** (Sumsets of Squares): there exists an absolute constant
`c > 0` such that every finite set `A ⊆ ℕ` of squares with `|A| ≥ 2` satisfies
`|A + A| ≥ |A|^(1 + c)`. -/
theorem sumsets_of_squares :
    ∃ c > (0 : ℝ), ∀ (A : Finset ℕ), (∀ a ∈ A, IsSquare a) → 2 ≤ A.card →
      ((A + A).card : ℝ) ≥ (A.card : ℝ) ^ (1 + c) := by
  obtain ⟨M, hM, hno⟩ := exists_no_square_grid
  exact green_60_of_no_square_grid hM hno

end TruthMines.SumsetsOfSquares

end
