module

public import TruthMines.Core.Combinatorics.CrossingPieces.Defs
public import TruthMines.Core.Combinatorics.CrossingPieces.EightSquare
public import TruthMines.FourCellRectangleContent.RectangleContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing-Piece Lower Bounds and Refutation of Ideal Crossing Pieces

This module connects the four-cell rectangle-content framework (`RectangleContent.lean`) directly to
the crossing-equality piece family formalization in `TruthMines.Core.Combinatorics.CrossingPieces`
(ported under Apache-2.0 from `anthropics/formal-math/eth`), proving unconditionally:

1. **`crossingPieces_simultaneous_half_floor`**: Every integer decomposition
   `∑ i ∈ I, A i = d • cross` (`d ≠ 0`) with row and column communication budgets `crow i`, `ccol i`
   (`FactorsLe`) contains a **single piece** `i ∈ I` that simultaneously satisfies
   `2 ^ lam ≤ #I * 2 ^ crow i` and `2 ^ lam ≤ #I * 2 ^ ccol i`.
2. **Refutation of Majdoddin's "Ideal Crossing Pieces"**
   (`arXiv:2610.41622v1`, Remark 2.9, §2.5 Table 3, §4.6 Table 8, and §5 Open Problem 1):
   * `no_subhalf_min_crossing_decomposition`: Whenever `#I * 2 ^ m < 2 ^ lam`, no decomposition
     `∑ i ∈ I, A i = d • cross` (`d ≠ 0`) can satisfy `min (crow i) (ccol i) ≤ m` for every `i ∈ I`.
     In particular, no subexponential family of pure row/column pieces `{(2λ, 0), (0, 2λ)}` exists.
   * `family_is_not_ideal_crossing`: Directly on `CrossingPieces.Family.Is`, no one-parameter
     family with per-piece smaller communication `min(c_i^row, c_i^col) ≤ x * lam + c * log_2(2λ)`
     exists for arbitrarily large `lam` when `x < 1` (ruling out `{(2λ, xλ), (xλ, 2λ)}` for every
     `0 ≤ x < 1`, including `x = 0`).
3. **Two-Sided Rate Window for `CrossingPieces.Family.Is`**:
   * `family_is_rho_ge_half`: Every `ρ : ℝ` admitting valid `(ρ, c)` crossing-piece families for
     arbitrarily large `lam` satisfies `1 / 2 ≤ ρ`.
   * `crossingPieces_rate_window`: Pairs the universal lower bound `1 / 2 ≤ ρ` with unconditional
     non-vacuity `(Eight.eightFamily lam).Is (11 / 12) 8` (`1 ≤ lam`) from `EightSquare.lean`.
-/

@[expose] public section

namespace TruthMines.FourCellRectangleContent

open Finset Matrix
open TruthMines.Core.Combinatorics.CrossingPieces

/-! ## Realizing `cross` and four-string pieces on the pure-crossing four-cell configuration -/

/-- The pure-crossing four-cell configuration `d = 1, a = 1, v1 = v2 = h1 = h2 = 0`
(`r_1 = 2, r_2 = 2, rectContent = 1`). -/
def pureCrossingConfig : FourCellConfig := ⟨1, 1, 0, 0, 0, 0⟩

private def diagEdge : FourCellEdge pureCrossingConfig := .diag ⟨0, by decide⟩
private def antiEdge : FourCellEdge pureCrossingConfig := .anti ⟨0, by decide⟩

private theorem card_bits (lam : ℕ) : Fintype.card (Bits lam) = 2 ^ lam := by
  simp [Bits]

private def liftFourPiece {lam : ℕ} (A : Four lam) :
    (pureCrossingConfig.toMultigraph (Bits lam)).CellTensor (fun _ => Unit) ℚ :=
  fun cfg =>
    (A ((cfg cell00).leftVal ⟨diagEdge, rfl⟩)
       ((cfg cell01).leftVal ⟨antiEdge, rfl⟩)
       ((cfg cell10).rightVal ⟨antiEdge, rfl⟩)
       ((cfg cell11).rightVal ⟨diagEdge, rfl⟩) : ℚ)

private theorem liftFourPiece_cross (lam : ℕ) :
    liftFourPiece (cross (n := lam)) =
      (pureCrossingConfig.toMultigraph (Bits lam)).graphTensor (fun _ => Unit) ℚ := by
  funext cfg
  have hiff :
      ((cfg cell00).leftVal ⟨diagEdge, rfl⟩ = (cfg cell11).rightVal ⟨diagEdge, rfl⟩ ∧
       (cfg cell01).leftVal ⟨antiEdge, rfl⟩ = (cfg cell10).rightVal ⟨antiEdge, rfl⟩) ↔
      (∀ e : FourCellEdge pureCrossingConfig,
        (cfg ((pureCrossingConfig.toMultigraph (Bits lam)).u e)).leftVal ⟨e, rfl⟩ =
        (cfg ((pureCrossingConfig.toMultigraph (Bits lam)).v e)).rightVal ⟨e, rfl⟩) := by
    constructor
    · rintro ⟨hd, ha⟩ e
      cases e with
      | diag i =>
          have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
          subst hi; exact hd
      | anti i =>
          have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
          subst hi; exact ha
      | vert1 i => exact Fin.elim0 i
      | vert2 i => exact Fin.elim0 i
      | horiz1 i => exact Fin.elim0 i
      | horiz2 i => exact Fin.elim0 i
    · intro hall
      exact ⟨hall diagEdge, hall antiEdge⟩
  dsimp only [liftFourPiece, cross, CellMultigraph.graphTensor]
  by_cases hQ : ∀ e : FourCellEdge pureCrossingConfig,
      (cfg ((pureCrossingConfig.toMultigraph (Bits lam)).u e)).leftVal ⟨e, rfl⟩ =
      (cfg ((pureCrossingConfig.toMultigraph (Bits lam)).v e)).rightVal ⟨e, rfl⟩
  · have hP := hiff.2 hQ
    rw [ite_eq_left_iff.2 (fun hn => False.elim (hn hP)),
        ite_eq_left_iff.2 (fun hn => False.elim (hn hQ))]
    norm_num
  · have hP : ¬ ((cfg cell00).leftVal ⟨diagEdge, rfl⟩ = (cfg cell11).rightVal ⟨diagEdge, rfl⟩ ∧
        (cfg cell01).leftVal ⟨antiEdge, rfl⟩ = (cfg cell10).rightVal ⟨antiEdge, rfl⟩) :=
      fun hp => hQ (hiff.1 hp)
    rw [ite_eq_right_iff.2 (fun hp => False.elim (hP hp)),
        ite_eq_right_iff.2 (fun hq => False.elim (hQ hq))]
    norm_num

private theorem factorsLe_of_factorsThrough {X X' : Type*} {F : X → X' → ℤ} {c : ℕ} {b : ℤ}
    (h : FactorsThrough F c b) : FactorsLe F c b := by
  rcases h with ⟨f, f', h1, h2, h3⟩
  exact ⟨f, f', h1, fun z θ => le_of_lt (h2 z θ), fun z' θ => le_of_lt (h3 z' θ)⟩

private theorem merge1Matrix_rank_le_of_factorsLe {lam c : ℕ} {b : ℤ} {A : Four lam}
    (hrow : FactorsLe (rowwise A) c b) :
    (pureCrossingConfig.merge1Matrix (fun _ => Unit) (liftFourPiece A)).rank ≤ 2 ^ c := by
  classical
  rcases hrow with ⟨f, f', hff', _, _⟩
  let G := pureCrossingConfig.toMultigraph (Bits lam)
  let u : Bits c → LeftSide G (fun _ => Unit) merge1Idx → ℚ := fun θ L =>
    (f ((L ⟨cell00, rfl⟩).leftVal ⟨diagEdge, rfl⟩,
        (L ⟨cell01, rfl⟩).leftVal ⟨antiEdge, rfl⟩) θ : ℚ)
  let v : Bits c → RightSide G (fun _ => Unit) merge1Idx → ℚ := fun θ R =>
    (f' ((R ⟨cell10, rfl⟩).rightVal ⟨antiEdge, rfl⟩,
         (R ⟨cell11, rfl⟩).rightVal ⟨diagEdge, rfl⟩) θ : ℚ)
  have hM : ∀ L R,
      (pureCrossingConfig.merge1Matrix (fun _ => Unit) (liftFourPiece A)) L R =
        ∑ θ : Bits c, u θ L * v θ R := by
    intro L R
    simp only [FourCellConfig.merge1Matrix, CellMultigraph.mergeMatrix, Matrix.of_apply]
    change (A ((L ⟨cell00, rfl⟩).leftVal ⟨diagEdge, rfl⟩)
              ((L ⟨cell01, rfl⟩).leftVal ⟨antiEdge, rfl⟩)
              ((R ⟨cell10, rfl⟩).rightVal ⟨antiEdge, rfl⟩)
              ((R ⟨cell11, rfl⟩).rightVal ⟨diagEdge, rfl⟩) : ℚ) = _
    have hrow_eq := hff'
      ((L ⟨cell00, rfl⟩).leftVal ⟨diagEdge, rfl⟩, (L ⟨cell01, rfl⟩).leftVal ⟨antiEdge, rfl⟩)
      ((R ⟨cell10, rfl⟩).rightVal ⟨antiEdge, rfl⟩, (R ⟨cell11, rfl⟩).rightVal ⟨diagEdge, rfl⟩)
    dsimp only [rowwise] at hrow_eq
    rw [hrow_eq]
    push_cast
    rfl
  have hRank : HasRankLe (pureCrossingConfig.merge1Matrix (fun _ => Unit) (liftFourPiece A))
      (2 ^ c) :=
    HasRankLe.of_equiv (Fintype.equivFinOfCardEq (card_bits c)) u v hM
  exact (hasRankLe_iff_matrix_rank_le _ (2 ^ c)).1 hRank

private theorem merge2Matrix_rank_le_of_factorsLe {lam c : ℕ} {b : ℤ} {A : Four lam}
    (hcol : FactorsLe (colwise A) c b) :
    (pureCrossingConfig.merge2Matrix (fun _ => Unit) (liftFourPiece A)).rank ≤ 2 ^ c := by
  classical
  rcases hcol with ⟨f, f', hff', _, _⟩
  let G := pureCrossingConfig.toMultigraph (Bits lam)
  let u : Bits c → LeftSide G (fun _ => Unit) merge2Idx → ℚ := fun θ L =>
    (f ((L ⟨cell00, rfl⟩).leftVal ⟨diagEdge, rfl⟩,
        (L ⟨cell10, rfl⟩).rightVal ⟨antiEdge, rfl⟩) θ : ℚ)
  let v : Bits c → RightSide G (fun _ => Unit) merge2Idx → ℚ := fun θ R =>
    (f' ((R ⟨cell01, rfl⟩).leftVal ⟨antiEdge, rfl⟩,
         (R ⟨cell11, rfl⟩).rightVal ⟨diagEdge, rfl⟩) θ : ℚ)
  have hM : ∀ L R,
      (pureCrossingConfig.merge2Matrix (fun _ => Unit) (liftFourPiece A)) L R =
        ∑ θ : Bits c, u θ L * v θ R := by
    intro L R
    simp only [FourCellConfig.merge2Matrix, CellMultigraph.mergeMatrix, Matrix.of_apply]
    change (A ((L ⟨cell00, rfl⟩).leftVal ⟨diagEdge, rfl⟩)
              ((R ⟨cell01, rfl⟩).leftVal ⟨antiEdge, rfl⟩)
              ((L ⟨cell10, rfl⟩).rightVal ⟨antiEdge, rfl⟩)
              ((R ⟨cell11, rfl⟩).rightVal ⟨diagEdge, rfl⟩) : ℚ) = _
    have hcol_eq := hff'
      ((L ⟨cell00, rfl⟩).leftVal ⟨diagEdge, rfl⟩, (L ⟨cell10, rfl⟩).rightVal ⟨antiEdge, rfl⟩)
      ((R ⟨cell01, rfl⟩).leftVal ⟨antiEdge, rfl⟩, (R ⟨cell11, rfl⟩).rightVal ⟨diagEdge, rfl⟩)
    dsimp only [colwise] at hcol_eq
    rw [hcol_eq]
    push_cast
    rfl
  have hRank : HasRankLe (pureCrossingConfig.merge2Matrix (fun _ => Unit) (liftFourPiece A))
      (2 ^ c) :=
    HasRankLe.of_equiv (Fintype.equivFinOfCardEq (card_bits c)) u v hM
  exact (hasRankLe_iff_matrix_rank_le _ (2 ^ c)).1 hRank

/-! ## Simultaneous Single-Piece Floor and Refutation of Ideal Crossing Pieces -/

/-- **Simultaneous Single-Piece `λ`-Bit Floor for Crossing-Equality Decompositions**:
For every integer decomposition `∑ i ∈ I, A i = d • cross` (`d ≠ 0`) whose pieces factor across the
row and column cuts through `crow i` and `ccol i` bits (`FactorsLe`), there exists a **single piece**
`i ∈ I` that simultaneously satisfies
`2 ^ lam ≤ #I * 2 ^ crow i` and `2 ^ lam ≤ #I * 2 ^ ccol i`. -/
theorem crossingPieces_simultaneous_half_floor
    {lam : ℕ} {ι : Type*} (I : Finset ι) (A : ι → Four lam)
    (crow ccol : ι → ℕ) {d b : ℤ} (hd : d ≠ 0)
    (hsum : ∀ x y u v, ∑ i ∈ I, A i x y u v = d * cross x y u v)
    (hrow : ∀ i ∈ I, FactorsLe (rowwise (A i)) (crow i) b)
    (hcol : ∀ i ∈ I, FactorsLe (colwise (A i)) (ccol i) b) :
    ∃ i ∈ I, 2 ^ lam ≤ #I * 2 ^ crow i ∧ 2 ^ lam ≤ #I * 2 ^ ccol i := by
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 hd
  have hsum_lift : ∀ cfg,
      ∑ i ∈ I, liftFourPiece (A i) cfg =
        (d : ℚ) * (pureCrossingConfig.toMultigraph (Bits lam)).graphTensor (fun _ => Unit) ℚ cfg := by
    intro cfg
    rw [← liftFourPiece_cross lam]
    unfold liftFourPiece
    exact_mod_cast hsum
      ((cfg cell00).leftVal ⟨diagEdge, rfl⟩)
      ((cfg cell01).leftVal ⟨antiEdge, rfl⟩)
      ((cfg cell10).rightVal ⟨antiEdge, rfl⟩)
      ((cfg cell11).rightVal ⟨diagEdge, rfl⟩)
  obtain ⟨i, hi, h1, h2⟩ :=
    fourCell_midpoint_simultaneous_bound pureCrossingConfig I (fun i => liftFourPiece (A i))
      hdQ hsum_lift
  have hexp1 : (Fintype.card (Bits lam)) ^
      (pureCrossingConfig.r1 - pureCrossingConfig.rectContent) = 2 ^ lam := by
    change (Fintype.card (Bits lam)) ^ 1 = 2 ^ lam
    rw [pow_one, card_bits]
  have hexp2 : (Fintype.card (Bits lam)) ^
      (pureCrossingConfig.r2 - pureCrossingConfig.rectContent) = 2 ^ lam := by
    change (Fintype.card (Bits lam)) ^ 1 = 2 ^ lam
    rw [pow_one, card_bits]
  rw [hexp1] at h1
  rw [hexp2] at h2
  exact ⟨i, hi,
    h1.trans (Nat.mul_le_mul_left #I (merge1Matrix_rank_le_of_factorsLe (hrow i hi))),
    h2.trans (Nat.mul_le_mul_left #I (merge2Matrix_rank_le_of_factorsLe (hcol i hi)))⟩

/-- **Finite-`λ` Refutation of Ideal and Generalized Sub-`λ` Crossing Pieces**
(refuting Majdoddin, `arXiv:2610.41622v1`, Remark 2.9, §2.5 Table 3, §4.6 Table 8, and §5 Item 1):
Whenever `#I * 2 ^ m < 2 ^ lam` (for instance `m = 0` and `#I < 2 ^ lam`, corresponding to pure
`{(2λ, 0), (0, 2λ)}` pieces), there is **no** integer decomposition `∑ i ∈ I, A i = d • cross`
(`d ≠ 0`) in which every piece satisfies `min (crow i) (ccol i) ≤ m`. -/
theorem no_subhalf_min_crossing_decomposition
    {lam m : ℕ} {ι : Type*} (I : Finset ι) (A : ι → Four lam)
    (crow ccol : ι → ℕ) {d b : ℤ} (hd : d ≠ 0)
    (hsmall : #I * 2 ^ m < 2 ^ lam)
    (hsum : ∀ x y u v, ∑ i ∈ I, A i x y u v = d * cross x y u v)
    (hrow : ∀ i ∈ I, FactorsLe (rowwise (A i)) (crow i) b)
    (hcol : ∀ i ∈ I, FactorsLe (colwise (A i)) (ccol i) b)
    (hmin : ∀ i ∈ I, min (crow i) (ccol i) ≤ m) : False := by
  obtain ⟨i, hi, h1, h2⟩ :=
    crossingPieces_simultaneous_half_floor I A crow ccol hd hsum hrow hcol
  have hm := hmin i hi
  rcases min_cases (crow i) (ccol i) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq] at hm
    have hle : 2 ^ lam ≤ #I * 2 ^ m :=
      h1.trans (Nat.mul_le_mul_left #I (Nat.pow_le_pow_right (by decide) hm))
    exact Nat.not_lt.2 hle hsmall
  · rw [heq] at hm
    have hle : 2 ^ lam ≤ #I * 2 ^ m :=
      h2.trans (Nat.mul_le_mul_left #I (Nat.pow_le_pow_right (by decide) hm))
    exact Nat.not_lt.2 hle hsmall

/-! ## Logarithmic and Asymptotic Consequences on `CrossingPieces.Family.Is` -/

private theorem logb_two_self : Real.logb 2 2 = 1 := by
  unfold Real.logb
  exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

private theorem logb_two_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y := by
  unfold Real.logb
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

private theorem lam_le_budget_add_logb {lam r k c : ℕ} (hlam : 1 ≤ lam)
    (hpow : 2 ^ lam ≤ k * 2 ^ r) (hk : k ≤ (2 * lam) ^ c) :
    (lam : ℝ) ≤ (r : ℝ) + (c : ℝ) * Real.logb 2 (2 * (lam : ℝ)) := by
  have h2lam_pos : (0 : ℝ) < 2 * (lam : ℝ) := by positivity
  have hpowR : (2 : ℝ) ^ lam ≤ ((2 * (lam : ℝ)) ^ c) * (2 : ℝ) ^ r := by
    have h1 : (2 : ℝ) ^ lam ≤ (k : ℝ) * (2 : ℝ) ^ r := by exact_mod_cast hpow
    have h2 : (k : ℝ) ≤ (2 * (lam : ℝ)) ^ c := by exact_mod_cast hk
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hlog := logb_two_mono (by positivity) hpowR
  have hL : Real.logb 2 ((2 : ℝ) ^ lam) = (lam : ℝ) := by
    rw [Real.logb_pow, logb_two_self, mul_one]
  have hR : Real.logb 2 (((2 * (lam : ℝ)) ^ c) * (2 : ℝ) ^ r) =
      (c : ℝ) * Real.logb 2 (2 * (lam : ℝ)) + (r : ℝ) := by
    rw [Real.logb_mul (pow_pos h2lam_pos c).ne' (by positivity),
      Real.logb_pow, Real.logb_pow, logb_two_self, mul_one]
  linarith

private theorem sq_succ_add_le_two_pow (m : ℕ) :
    (m + 1) * (m + 1) + 2 * m + 4 ≤ 2 ^ (m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hexp : m + 1 + 3 = (m + 3) + 1 := by omega
      rw [hexp, pow_succ]
      nlinarith

private theorem logb_two_mul_le_sqrt_add_three {lam : ℕ} (hlam : 1 ≤ lam) :
    Real.logb 2 (2 * (lam : ℝ)) ≤ (Nat.sqrt (2 * lam) : ℝ) + 3 := by
  let s := Nat.sqrt (2 * lam)
  have hlt : 2 * lam < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * lam)
  have hpow_nat : 2 * lam ≤ 2 ^ (s + 3) := by
    have hstep := sq_succ_add_le_two_pow s
    omega
  have hpowR : 2 * (lam : ℝ) ≤ (2 : ℝ) ^ (s + 3) := by exact_mod_cast hpow_nat
  have h2lam_pos : (0 : ℝ) < 2 * (lam : ℝ) := by positivity
  have hlog := logb_two_mono h2lam_pos hpowR
  have hR : Real.logb 2 ((2 : ℝ) ^ (s + 3)) = (s : ℝ) + 3 := by
    rw [Real.logb_pow, logb_two_self, mul_one]
    push_cast; ring
  linarith

private theorem linear_coeff_le_of_unbounded_logb {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ N : ℕ, ∃ lam ≥ N, 1 ≤ lam ∧
      a * (lam : ℝ) ≤ b * (lam : ℝ) + K * Real.logb 2 (2 * (lam : ℝ))) :
    a ≤ b := by
  by_contra hlt
  have ht : 0 < a - b := sub_pos.2 (lt_of_not_ge hlt)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (K + 1) / (a - b))
  have htm : 2 * (K + 1) < (m : ℝ) * (a - b) := (div_lt_iff₀ ht).1 hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hnum : (0 : ℝ) < 2 * (K + 1) / (a - b) := by positivity
    exact lt_trans hnum hm
  obtain ⟨N, hN⟩ := exists_nat_gt (K * ((m : ℝ) ^ 2 + 6 * (m : ℝ)))
  obtain ⟨lam, hlamN, hlam1, hineq⟩ := h N
  have hlog : Real.logb 2 (2 * (lam : ℝ)) ≤ (Nat.sqrt (2 * lam) : ℝ) + 3 :=
    logb_two_mul_le_sqrt_add_three hlam1
  have hs_sq : ((Nat.sqrt (2 * lam) : ℝ)) ^ 2 ≤ 2 * (lam : ℝ) := by
    have hnat : Nat.sqrt (2 * lam) * Nat.sqrt (2 * lam) ≤ 2 * lam := Nat.sqrt_le (2 * lam)
    have hcast : (Nat.sqrt (2 * lam) : ℝ) * (Nat.sqrt (2 * lam) : ℝ) ≤ (2 : ℝ) * (lam : ℝ) := by
      exact_mod_cast hnat
    nlinarith
  have hamgm : 2 * (m : ℝ) * (Nat.sqrt (2 * lam) : ℝ) ≤ 2 * (lam : ℝ) + (m : ℝ) ^ 2 := by
    have hsq : 0 ≤ ((Nat.sqrt (2 * lam) : ℝ) - (m : ℝ)) ^ 2 :=
      sq_nonneg ((Nat.sqrt (2 * lam) : ℝ) - (m : ℝ))
    nlinarith
  have hKlog : (a - b) * (lam : ℝ) ≤ K * ((Nat.sqrt (2 * lam) : ℝ) + 3) := by
    have hmul : K * Real.logb 2 (2 * (lam : ℝ)) ≤ K * ((Nat.sqrt (2 * lam) : ℝ) + 3) :=
      mul_le_mul_of_nonneg_left hlog hK
    linarith
  have hscaled : 2 * (m : ℝ) * ((a - b) * (lam : ℝ)) ≤
      2 * K * (lam : ℝ) + K * ((m : ℝ) ^ 2 + 6 * (m : ℝ)) := by
    have h1 : 2 * (m : ℝ) * ((a - b) * (lam : ℝ)) ≤
        2 * (m : ℝ) * (K * ((Nat.sqrt (2 * lam) : ℝ) + 3)) :=
      mul_le_mul_of_nonneg_left hKlog (by positivity)
    have h2 : K * (2 * (m : ℝ) * (Nat.sqrt (2 * lam) : ℝ) + 6 * (m : ℝ)) ≤
        K * (2 * (lam : ℝ) + (m : ℝ) ^ 2 + 6 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have hN_le : (N : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlamN
  have hlam1R : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam1
  nlinarith

/-- **Finite-`λ` Single-Piece Bounds on `CrossingPieces.Family.Is`**:
For every `lam ≥ 1` and every valid `(ρ, c)` crossing-piece family `P : Family lam` (`P.Is ρ c`),
there exists a single piece `i ∈ P.I` satisfying both `2 ^ lam ≤ #P.I * 2 ^ P.crow i` and
`2 ^ lam ≤ #P.I * 2 ^ P.ccol i`, and consequently
`2 * (lam : ℝ) ≤ 4 * ρ * (lam : ℝ) + 3 * (c : ℝ) * Real.logb 2 (2 * (lam : ℝ))`. -/
theorem family_is_two_mul_lam_le {lam c : ℕ} {ρ : ℝ} {P : Family lam}
    (hlam : 1 ≤ lam) (hP : P.Is ρ c) :
    (∃ i ∈ P.I, 2 ^ lam ≤ #P.I * 2 ^ P.crow i ∧ 2 ^ lam ≤ #P.I * 2 ^ P.ccol i) ∧
      2 * (lam : ℝ) ≤ 4 * ρ * (lam : ℝ) + 3 * (c : ℝ) * Real.logb 2 (2 * (lam : ℝ)) := by
  have hd : P.d ≠ 0 := by
    have := hP.d_pos
    omega
  have hsim := crossingPieces_simultaneous_half_floor P.I P.A P.crow P.ccol hd hP.sum_eq
    (fun i hi => factorsLe_of_factorsThrough (hP.row i hi))
    (fun i hi => factorsLe_of_factorsThrough (hP.col i hi))
  refine ⟨hsim, ?_⟩
  rcases hsim with ⟨i, hi, h1, h2⟩
  have hrow_log := lam_le_budget_add_logb hlam h1 hP.card_I
  have hcol_log := lam_le_budget_add_logb hlam h2 hP.card_I
  have hcap := hP.caps i hi
  push_cast at hcap
  linarith

/-- **Refutation of Generalized Ideal Crossing Pieces on `CrossingPieces.Family.Is`**
(Majdoddin, `arXiv:2610.41622v1`, Remark 2.9, §2.5 Table 3, §4.6 Table 8, and §5 Open Problem 1):
No parameter `x < 1` admits valid `(ρ, c)` crossing-piece families `P : Family lam` for arbitrarily
large `lam` in which every piece satisfies
`min(P.crow i, P.ccol i) ≤ x * lam + c * log_2(2 * lam)`. -/
theorem family_is_not_ideal_crossing {ρ x : ℝ} {c : ℕ} (hx : x < 1)
    (hex : ∀ N : ℕ, ∃ lam ≥ N, ∃ P : Family lam, P.Is ρ c ∧
      ∀ i ∈ P.I, ((min (P.crow i) (P.ccol i) : ℕ) : ℝ) ≤
        x * (lam : ℝ) + (c : ℝ) * Real.logb 2 (2 * (lam : ℝ))) :
    False := by
  have h1le : (1 : ℝ) ≤ x := by
    refine linear_coeff_le_of_unbounded_logb (K := 2 * (c : ℝ)) (by positivity) ?_
    intro N
    obtain ⟨lam, hlamN, P, hP, hmin⟩ := hex (max N 1)
    have hlam_ge_N : N ≤ lam := (le_max_left N 1).trans hlamN
    have hlam1 : 1 ≤ lam := (le_max_right N 1).trans hlamN
    obtain ⟨⟨i, hi, h1, h2⟩, _⟩ := family_is_two_mul_lam_le hlam1 hP
    have hmin_i := hmin i hi
    have hmin_lb : (lam : ℝ) ≤
        ((min (P.crow i) (P.ccol i) : ℕ) : ℝ) + (c : ℝ) * Real.logb 2 (2 * (lam : ℝ)) := by
      rcases min_cases (P.crow i) (P.ccol i) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact lam_le_budget_add_logb hlam1 h1 hP.card_I
      · rw [heq]; exact lam_le_budget_add_logb hlam1 h2 hP.card_I
    exact ⟨lam, hlam_ge_N, hlam1, by linarith⟩
  linarith

/-- **Universal Communication-Rate Lower Bound `1 / 2 ≤ ρ` on `CrossingPieces.Family.Is`**:
If there exists `c : ℕ` such that valid `(ρ, c)` crossing-piece families exist for arbitrarily large
string lengths `lam`, then `1 / 2 ≤ ρ`. -/
theorem family_is_rho_ge_half {ρ : ℝ}
    (hex : ∃ c : ℕ, ∀ N : ℕ, ∃ lam ≥ N, ∃ P : Family lam, P.Is ρ c) :
    1 / 2 ≤ ρ := by
  rcases hex with ⟨c, hc⟩
  have h2le4 : (2 : ℝ) ≤ 4 * ρ := by
    refine linear_coeff_le_of_unbounded_logb (K := 3 * (c : ℝ)) (by positivity) ?_
    intro N
    obtain ⟨lam, hlamN, P, hP⟩ := hc (max N 1)
    have hlam_ge_N : N ≤ lam := (le_max_left N 1).trans hlamN
    have hlam1 : 1 ≤ lam := (le_max_right N 1).trans hlamN
    obtain ⟨_, hbound⟩ := family_is_two_mul_lam_le hlam1 hP
    exact ⟨lam, hlam_ge_N, hlam1, by linarith⟩
  linarith

/-- **Two-Sided Non-Vacuous Rate Window for `CrossingPieces.Family.Is`**:
Combines the universal rectangle-content lower bound `1 / 2 ≤ ρ` for every realizable asymptotic
rate `ρ` with the unconditional Degen-Graves eight-square realization at `ρ = 11 / 12` (`c = 8`)
for all `1 ≤ lam`. -/
theorem crossingPieces_rate_window :
    (∀ ρ : ℝ, (∃ c : ℕ, ∀ N : ℕ, ∃ lam ≥ N, ∃ P : Family lam, P.Is ρ c) → 1 / 2 ≤ ρ) ∧
    (∀ lam : ℕ, 1 ≤ lam → (Eight.eightFamily lam).Is (11 / 12) 8) :=
  ⟨fun _ => family_is_rho_ge_half,
   fun _ hlam => Eight.eightFamily_is hlam (le_refl 8)⟩

end TruthMines.FourCellRectangleContent
