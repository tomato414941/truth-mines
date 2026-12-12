import TruthMines.GromovFillingAreaConjecture.MultiBinRiemannianSeparationAndSymplecticDual

/-!
# All-`q` Multi-Bin Diagonal-SDP Invariance at `n = 2` and General-`(n, q)` Cell Legality

Resolves the arbitrary bin-subdivision regime `q ≥ 1` (`b = n * q → ∞`) for Elliott's multi-bin
diagonal-SDP signed-coarea relaxation (`hexagon:2611.01488v1`):

1. **General-`(n, q)` Cell-to-Legality Bridge (`cell_mem_legal_bounds_of_area_pos`)**:
   For every `n ≥ 2`, `q ≥ 1`, lag `1 ≤ d < n`, and bin pair `(a, bp)` in `Finset.range (n * q)`
   with `doubledParallelogramCellArea (n * q) (q * d) a bp > 0`, `(a, bp)` satisfies all four
   Lipschitz and reflected wraparound inequalities of `IsLegalMultiPairWord n (n * q) q`.
2. **Exact `n = 2` All-`q` Parallelogram Area Identity (`twoPair_sum_doubledParallelogramCellArea`)**:
   For every `q ≥ 1`,
   `∑ a ∈ Finset.range (2 * q), ∑ bp ∈ Finset.range (2 * q), doubledParallelogramCellArea (2 * q) q a bp = 4 * q ^ 2`.
3. **Sharp `q`-Invariance at `n = 2` (`twoPairMultiBin_le_half_all_q`,
   `twoPairMultiBin_half_attained_all_q`)**:
   For every `q ≥ 1`, any `n = 2` multi-bin table `tbl` with uniform diagonal-SDP half-trace budget
   `B > 0` across all legal `2`-pair words satisfies
   `multiPairMultiBinBoundaryAction 2 (2 * q) q tbl / B ≤ 1 / 2`, and `1 / 2` is attained for every
   `q ≥ 1` by the constant unit table. Thus arbitrary bin subdivision `q → ∞` yields zero gain over
   Ivanov–Katz's `1 / 2` (`(1 / 2) π²`) at `n = 2`.
-/

set_option autoImplicit false

namespace TruthMines.GromovFillingAreaConjecture

open scoped BigOperators

/-- General `n`-pair Lipschitz legality of a bin word `r : Fin n → ℕ` in `{0, ..., b - 1}` with
step bound `q` (`b = n * q`). -/
def IsLegalMultiPairWord (n b q : ℕ) (r : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, r i < b) ∧
  ∀ i j : Fin n, i.val < j.val →
    r i ≤ r j + q * (j.val - i.val) ∧
    r j ≤ r i + q * (j.val - i.val) ∧
    r j + r i + 1 ≤ b + q * (n - (j.val - i.val)) ∧
    b ≤ r j + r i + 1 + q * (n - (j.val - i.val))

/-- Skew-symmetric `n × n` matrix induced by an `n`-pair multi-bin weight table `tbl` on word `r`. -/
def multiPairMultiBinMatrix {n : ℕ} (tbl : ℕ → ℕ → ℕ → ℝ) (r : Fin n → ℕ) (i j : Fin n) : ℝ :=
  if i.val < j.val then tbl (j.val - i.val) (r i) (r j)
  else if j.val < i.val then -tbl (i.val - j.val) (r j) (r i)
  else 0

theorem isSkewSymmetric_multiPairMultiBinMatrix {n : ℕ} (tbl : ℕ → ℕ → ℕ → ℝ) (r : Fin n → ℕ) :
    IsSkewSymmetricMatrix (multiPairMultiBinMatrix tbl r) := by
  intro i j
  unfold multiPairMultiBinMatrix
  by_cases hij : i.val < j.val
  · have hji : ¬ j.val < i.val := by omega
    simp only [hij, hji, ↓reduceIte]
  · by_cases hji : j.val < i.val
    · simp only [hij, hji, ↓reduceIte, neg_neg]
    · simp only [hij, hji, ↓reduceIte, neg_zero]

/-- Diagonal-SDP half-trace budget `≤ B` for an `n`-pair multi-bin table `tbl` on word `r`. -/
def HasMultiPairSdpBudget {n : ℕ} (tbl : ℕ → ℕ → ℕ → ℝ) (B : ℝ) (r : Fin n → ℕ) : Prop :=
  ∃ D : Fin n → ℝ,
    IsHermitianDiagDominant D (multiPairMultiBinMatrix tbl r) ∧
    (∑ i : Fin n, D i) / 2 ≤ B

/-- Normalized `n`-pair multi-bin boundary action (coefficient of `π²` when `b = n * q`,
matching Elliott §1, eq. (1) with factor `1 / (2 * b ^ 2)`). -/
noncomputable def multiPairMultiBinBoundaryAction (n b q : ℕ) (tbl : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  (1 / (2 * (b : ℝ) ^ 2)) *
    ∑ d ∈ Finset.range n,
      if 1 ≤ d then
        ((n - d : ℕ) : ℝ) *
          ∑ a ∈ Finset.range b, ∑ bp ∈ Finset.range b,
            (doubledParallelogramCellArea b (q * d) a bp : ℝ) * tbl d a bp
      else 0

/-- **General-`(n, q)` Cell-to-Legality Bridge**:
Whenever a bin cell `[a, a + 1] × [bp, bp + 1]` has positive intersection area with the lag-`d`
boundary parallelogram (`doubledParallelogramCellArea (n * q) (q * d) a bp > 0`), the integer pair
`(a, bp)` satisfies all four Lipschitz and reflected wraparound inequalities of
`IsLegalMultiPairWord n (n * q) q`. -/
theorem cell_mem_legal_bounds_of_area_pos {n q d a bp : ℕ}
    (hdn : d < n)
    (hpos : 0 < doubledParallelogramCellArea (n * q) (q * d) a bp) :
    a ≤ bp + q * d ∧
    bp ≤ a + q * d ∧
    bp + a + 1 ≤ n * q + q * (n - d) ∧
    n * q ≤ bp + a + 1 + q * (n - d) := by
  have hL_le : q * d ≤ n * q := by
    calc q * d ≤ q * n := Nat.mul_le_mul_left q (le_of_lt hdn)
      _ = n * q := Nat.mul_comm q n
  have hmul : n * q + q * (n - d) = 2 * (n * q) - q * d := by
    have h1 : q * n = q * d + q * (n - d) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hdn)]
    have h2 : n * q = q * n := Nat.mul_comm n q
    omega
  unfold doubledParallelogramCellArea cornerInParallelogram at hpos
  have hsum : 3 ≤
      (if a ≤ bp + q * d ∧ bp ≤ a + q * d ∧ q * d ≤ a + bp ∧ a + bp ≤ 2 * (n * q) - q * d then 1 else 0) +
      (if a + 1 ≤ bp + q * d ∧ bp ≤ a + 1 + q * d ∧ q * d ≤ a + 1 + bp ∧ a + 1 + bp ≤ 2 * (n * q) - q * d then 1 else 0) +
      (if a ≤ bp + 1 + q * d ∧ bp + 1 ≤ a + q * d ∧ q * d ≤ a + (bp + 1) ∧ a + (bp + 1) ≤ 2 * (n * q) - q * d then 1 else 0) +
      (if a + 1 ≤ bp + 1 + q * d ∧ bp + 1 ≤ a + 1 + q * d ∧ q * d ≤ a + 1 + (bp + 1) ∧ a + 1 + (bp + 1) ≤ 2 * (n * q) - q * d then 1 else 0) := by
    omega
  have hcore : a ≤ bp + q * d ∧ bp ≤ a + q * d ∧ bp + a + 1 ≤ 2 * (n * q) - q * d ∧ q * d ≤ bp + a + 1 := by
    split_ifs at hsum with c00 c10 c01 c11 <;> omega
  rw [hmul]
  omega

/-- Every cell `(a, bp)` in `[0, 2q)²` with `doubledParallelogramCellArea (2 * q) q a bp > 0`
yields a legal `2`-pair word `![a, bp]`. -/
theorem twoPair_isLegal_of_area_pos {q a bp : ℕ}
    (ha : a < 2 * q) (hbp : bp < 2 * q)
    (hpos : 0 < doubledParallelogramCellArea (2 * q) q a bp) :
    IsLegalMultiPairWord 2 (2 * q) q ![a, bp] := by
  have hb := cell_mem_legal_bounds_of_area_pos (n := 2) (q := q) (d := 1) (a := a) (bp := bp)
    (by omega) (by simpa [Nat.mul_one] using hpos)
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hbp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rcases hb with ⟨h1, h2, h3, h4⟩
    omega

/-- Any `2`-pair table entry on a legal word `![a, bp]` is bounded in absolute value by the
uniform diagonal-SDP half-trace budget `B`. -/
theorem abs_twoPair_tbl_le_budget {a bp : ℕ} {tbl : ℕ → ℕ → ℕ → ℝ} {B : ℝ}
    (hB : HasMultiPairSdpBudget tbl B ![a, bp]) :
    |tbl 1 a bp| ≤ B := by
  rcases hB with ⟨D, hDW, hsum⟩
  let v : Fin 2 → ℝ × ℝ := ![ (1, 0), (0, 1) ]
  have hv : IsUnitDiskTuple v := by
    intro i
    fin_cases i <;> simp [v, planarNormSq]
  have hbound := abs_skewDetForm_le_trace_half (isSkewSymmetric_multiPairMultiBinMatrix tbl ![a, bp]) hDW hv
  have hdet : skewDetForm (multiPairMultiBinMatrix tbl ![a, bp]) v = tbl 1 a bp := by
    unfold skewDetForm multiPairMultiBinMatrix planarDet
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  rw [hdet] at hbound
  exact le_trans hbound hsum

private lemma doubledParallelogramCellArea_twoPair_lt_lt {q a bp : ℕ}
    (ha : a < q) (hbp : bp < q) :
    doubledParallelogramCellArea (2 * q) q a bp =
      if q ≤ a + bp then 2 else if a + bp + 1 = q then 1 else 0 := by
  unfold doubledParallelogramCellArea cornerInParallelogram
  split_ifs <;> omega

private lemma doubledParallelogramCellArea_twoPair_lt_ge {q a bp : ℕ}
    (ha : a < q) (hbp1 : q ≤ bp) (_hbp2 : bp < 2 * q) :
    doubledParallelogramCellArea (2 * q) q a bp =
      if bp + 1 ≤ a + q then 2 else if bp = a + q then 1 else 0 := by
  unfold doubledParallelogramCellArea cornerInParallelogram
  split_ifs <;> omega

private lemma doubledParallelogramCellArea_twoPair_ge_lt {q a bp : ℕ}
    (ha1 : q ≤ a) (ha2 : a < 2 * q) (hbp : bp < q) :
    doubledParallelogramCellArea (2 * q) q a bp =
      if a + 1 ≤ bp + q then 2 else if a = bp + q then 1 else 0 := by
  unfold doubledParallelogramCellArea cornerInParallelogram
  split_ifs <;> omega

private lemma doubledParallelogramCellArea_twoPair_ge_ge {q a bp : ℕ}
    (ha1 : q ≤ a) (ha2 : a < 2 * q) (hbp1 : q ≤ bp) (_hbp2 : bp < 2 * q) :
    doubledParallelogramCellArea (2 * q) q a bp =
      if a + bp + 2 ≤ 3 * q then 2 else if a + bp + 1 = 3 * q then 1 else 0 := by
  unfold doubledParallelogramCellArea cornerInParallelogram
  split_ifs <;> omega

private lemma sum_row_quadrant00 (q a : ℕ) (ha : a < q) :
    ∑ bp ∈ Finset.range q, doubledParallelogramCellArea (2 * q) q a bp = 2 * a + 1 := by
  have hcongr : ∑ bp ∈ Finset.range q, doubledParallelogramCellArea (2 * q) q a bp =
      ∑ bp ∈ Finset.range q,
        (if q ≤ a + bp then (2 : ℕ) else if a + bp + 1 = q then 1 else 0) :=
    Finset.sum_congr rfl (fun bp hbp =>
      doubledParallelogramCellArea_twoPair_lt_lt ha (Finset.mem_range.mp hbp))
  rw [hcongr, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le q a)]
  have hIco : ∑ bp ∈ Finset.Ico (q - a) q,
      (if q ≤ a + bp then (2 : ℕ) else if a + bp + 1 = q then 1 else 0) = 2 * a := by
    have h2 : ∑ bp ∈ Finset.Ico (q - a) q,
        (if q ≤ a + bp then (2 : ℕ) else if a + bp + 1 = q then 1 else 0) =
        ∑ _bp ∈ Finset.Ico (q - a) q, (2 : ℕ) := by
      refine Finset.sum_congr rfl (fun bp hbp => ?_)
      have hge : q ≤ a + bp := by have := (Finset.mem_Ico.mp hbp).1; omega
      simp [hge]
    rw [h2, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    omega
  have hpred : q - a = (q - a - 1) + 1 := by omega
  have hrange : ∑ bp ∈ Finset.range (q - a),
      (if q ≤ a + bp then (2 : ℕ) else if a + bp + 1 = q then 1 else 0) = 1 := by
    rw [hpred, Finset.sum_range_succ]
    have hzero : ∑ bp ∈ Finset.range (q - a - 1),
        (if q ≤ a + bp then (2 : ℕ) else if a + bp + 1 = q then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun bp hbp => ?_)
      have hlt := Finset.mem_range.mp hbp
      have h1 : ¬ q ≤ a + bp := by omega
      have h2 : a + bp + 1 ≠ q := by omega
      simp [h1, h2]
    have hlast : (if q ≤ a + (q - a - 1) then (2 : ℕ)
        else if a + (q - a - 1) + 1 = q then 1 else 0) = 1 := by
      have h1 : ¬ q ≤ a + (q - a - 1) := by omega
      have h2 : a + (q - a - 1) + 1 = q := by omega
      simp [h1, h2]
    rw [hzero, hlast]
  omega

private lemma sum_row_quadrant01 (q a : ℕ) (ha : a < q) :
    ∑ bp ∈ Finset.range q, doubledParallelogramCellArea (2 * q) q a (q + bp) = 2 * a + 1 := by
  have hcongr : ∑ bp ∈ Finset.range q, doubledParallelogramCellArea (2 * q) q a (q + bp) =
      ∑ bp ∈ Finset.range q, (if bp + 1 ≤ a then (2 : ℕ) else if bp = a then 1 else 0) := by
    refine Finset.sum_congr rfl (fun bp hbp => ?_)
    have hbp' := Finset.mem_range.mp hbp
    rw [doubledParallelogramCellArea_twoPair_lt_ge ha (by omega) (by omega)]
    split_ifs <;> omega
  rw [hcongr, ← Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt ha)]
  have hrange : ∑ bp ∈ Finset.range a,
      (if bp + 1 ≤ a then (2 : ℕ) else if bp = a then 1 else 0) = 2 * a := by
    have h2 : ∑ bp ∈ Finset.range a,
        (if bp + 1 ≤ a then (2 : ℕ) else if bp = a then 1 else 0) =
        ∑ _bp ∈ Finset.range a, (2 : ℕ) := by
      refine Finset.sum_congr rfl (fun bp hbp => ?_)
      have hlt : bp + 1 ≤ a := Finset.mem_range.mp hbp
      simp [hlt]
    rw [h2, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have hIco : ∑ bp ∈ Finset.Ico a q,
      (if bp + 1 ≤ a then (2 : ℕ) else if bp = a then 1 else 0) = 1 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot ha]
    have hrest : ∑ bp ∈ Finset.Ico (a + 1) q,
        (if bp + 1 ≤ a then (2 : ℕ) else if bp = a then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun bp hbp => ?_)
      have h1 := (Finset.mem_Ico.mp hbp).1
      have hlt : ¬ bp + 1 ≤ a := by omega
      have hne : bp ≠ a := by omega
      simp [hlt, hne]
    have hhead : (if a + 1 ≤ a then (2 : ℕ) else if a = a then 1 else 0) = 1 := by simp
    rw [hhead, hrest]
  rw [hrange, hIco]

private lemma sum_row_quadrant10 (q a : ℕ) (ha : a < q) :
    ∑ bp ∈ Finset.range q, doubledParallelogramCellArea (2 * q) q (q + a) bp =
      2 * (q - 1 - a) + 1 := by
  have hcongr : ∑ bp ∈ Finset.range q, doubledParallelogramCellArea (2 * q) q (q + a) bp =
      ∑ bp ∈ Finset.range q, (if a + 1 ≤ bp then (2 : ℕ) else if a = bp then 1 else 0) := by
    refine Finset.sum_congr rfl (fun bp hbp => ?_)
    have hbp' := Finset.mem_range.mp hbp
    rw [doubledParallelogramCellArea_twoPair_ge_lt (by omega) (by omega) hbp']
    split_ifs <;> omega
  rw [hcongr, ← Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt ha)]
  have hrange : ∑ bp ∈ Finset.range a,
      (if a + 1 ≤ bp then (2 : ℕ) else if a = bp then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun bp hbp => ?_)
    have hlt := Finset.mem_range.mp hbp
    have h1 : ¬ a + 1 ≤ bp := by omega
    have h2 : a ≠ bp := by omega
    simp [h1, h2]
  have hIco : ∑ bp ∈ Finset.Ico a q,
      (if a + 1 ≤ bp then (2 : ℕ) else if a = bp then 1 else 0) = 2 * (q - 1 - a) + 1 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot ha]
    have hrest : ∑ bp ∈ Finset.Ico (a + 1) q,
        (if a + 1 ≤ bp then (2 : ℕ) else if a = bp then 1 else 0) = 2 * (q - 1 - a) := by
      have h2 : ∑ bp ∈ Finset.Ico (a + 1) q,
          (if a + 1 ≤ bp then (2 : ℕ) else if a = bp then 1 else 0) =
          ∑ _bp ∈ Finset.Ico (a + 1) q, (2 : ℕ) := by
        refine Finset.sum_congr rfl (fun bp hbp => ?_)
        have h1 := (Finset.mem_Ico.mp hbp).1
        simp [h1]
      rw [h2, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      omega
    have hhead : (if a + 1 ≤ a then (2 : ℕ) else if a = a then 1 else 0) = 1 := by simp
    rw [hhead, hrest]
    omega
  omega

private lemma sum_row_quadrant11 (q a : ℕ) (ha : a < q) :
    ∑ bp ∈ Finset.range q, doubledParallelogramCellArea (2 * q) q (q + a) (q + bp) =
      2 * (q - 1 - a) + 1 := by
  have hcongr : ∑ bp ∈ Finset.range q, doubledParallelogramCellArea (2 * q) q (q + a) (q + bp) =
      ∑ bp ∈ Finset.range q,
        (if a + bp + 2 ≤ q then (2 : ℕ) else if a + bp + 1 = q then 1 else 0) := by
    refine Finset.sum_congr rfl (fun bp hbp => ?_)
    have hbp' := Finset.mem_range.mp hbp
    rw [doubledParallelogramCellArea_twoPair_ge_ge (by omega) (by omega) (by omega) (by omega)]
    split_ifs <;> omega
  rw [hcongr, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le q a)]
  have hIco : ∑ bp ∈ Finset.Ico (q - a) q,
      (if a + bp + 2 ≤ q then (2 : ℕ) else if a + bp + 1 = q then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun bp hbp => ?_)
    have h1 := (Finset.mem_Ico.mp hbp).1
    have hlt1 : ¬ a + bp + 2 ≤ q := by omega
    have hne : a + bp + 1 ≠ q := by omega
    simp [hlt1, hne]
  have hpred : q - a = (q - a - 1) + 1 := by omega
  have hrange : ∑ bp ∈ Finset.range (q - a),
      (if a + bp + 2 ≤ q then (2 : ℕ) else if a + bp + 1 = q then 1 else 0) =
      2 * (q - 1 - a) + 1 := by
    rw [hpred, Finset.sum_range_succ]
    have h2 : ∑ bp ∈ Finset.range (q - a - 1),
        (if a + bp + 2 ≤ q then (2 : ℕ) else if a + bp + 1 = q then 1 else 0) =
        2 * (q - 1 - a) := by
      have hconst : ∑ bp ∈ Finset.range (q - a - 1),
          (if a + bp + 2 ≤ q then (2 : ℕ) else if a + bp + 1 = q then 1 else 0) =
          ∑ _bp ∈ Finset.range (q - a - 1), (2 : ℕ) := by
        refine Finset.sum_congr rfl (fun bp hbp => ?_)
        have hlt := Finset.mem_range.mp hbp
        have hle : a + bp + 2 ≤ q := by omega
        simp [hle]
      rw [hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    have hlast : (if a + (q - a - 1) + 2 ≤ q then (2 : ℕ)
        else if a + (q - a - 1) + 1 = q then 1 else 0) = 1 := by
      have h1 : ¬ a + (q - a - 1) + 2 ≤ q := by omega
      have h2' : a + (q - a - 1) + 1 = q := by omega
      simp [h1, h2']
    rw [h2, hlast]
  omega

private lemma sum_odd_range (q : ℕ) :
    ∑ a ∈ Finset.range q, (2 * a + 1) = q ^ 2 := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **Exact `n = 2` All-`q` Parallelogram Area Identity**:
For every bin subdivision `q : ℕ` (`b = 2 * q`), the doubled parallelogram cell area over
`[0, 2q)²` equals `4 * q ^ 2` exactly. -/
theorem twoPair_sum_doubledParallelogramCellArea (q : ℕ) :
    ∑ a ∈ Finset.range (2 * q), ∑ bp ∈ Finset.range (2 * q),
      doubledParallelogramCellArea (2 * q) q a bp = 4 * q ^ 2 := by
  have h2q : 2 * q = q + q := by ring
  rw [h2q]
  simp_rw [Finset.sum_range_add, Finset.sum_add_distrib]
  have q00 : ∑ a ∈ Finset.range q, ∑ bp ∈ Finset.range q,
      doubledParallelogramCellArea (q + q) q a bp = q ^ 2 := by
    rw [← h2q]
    rw [Finset.sum_congr rfl (fun a ha => sum_row_quadrant00 q a (Finset.mem_range.mp ha))]
    exact sum_odd_range q
  have q01 : ∑ a ∈ Finset.range q, ∑ bp ∈ Finset.range q,
      doubledParallelogramCellArea (q + q) q a (q + bp) = q ^ 2 := by
    rw [← h2q]
    rw [Finset.sum_congr rfl (fun a ha => sum_row_quadrant01 q a (Finset.mem_range.mp ha))]
    exact sum_odd_range q
  have q10 : ∑ a ∈ Finset.range q, ∑ bp ∈ Finset.range q,
      doubledParallelogramCellArea (q + q) q (q + a) bp = q ^ 2 := by
    rw [← h2q]
    rw [Finset.sum_congr rfl (fun a ha => sum_row_quadrant10 q a (Finset.mem_range.mp ha))]
    rw [Finset.sum_range_reflect (fun a => 2 * a + 1) q]
    exact sum_odd_range q
  have q11 : ∑ a ∈ Finset.range q, ∑ bp ∈ Finset.range q,
      doubledParallelogramCellArea (q + q) q (q + a) (q + bp) = q ^ 2 := by
    rw [← h2q]
    rw [Finset.sum_congr rfl (fun a ha => sum_row_quadrant11 q a (Finset.mem_range.mp ha))]
    rw [Finset.sum_range_reflect (fun a => 2 * a + 1) q]
    exact sum_odd_range q
  rw [q00, q01, q10, q11]
  ring

/-- **Sharp All-`q` Diagonal-SDP Ceiling at `n = 2`**:
For **every** bin subdivision `q ≥ 1` (`b = 2 * q → ∞`), every `2`-pair multi-bin table `tbl`
with uniform diagonal-SDP half-trace budget `B > 0` across all legal words satisfies
`multiPairMultiBinBoundaryAction 2 (2 * q) q tbl / B ≤ 1 / 2`. Thus arbitrary bin refinement
at `n = 2` yields zero gain over Ivanov–Katz's `1 / 2` (`(1 / 2) π²`). -/
theorem twoPairMultiBin_le_half_all_q {q : ℕ} (hq : 1 ≤ q)
    (tbl : ℕ → ℕ → ℕ → ℝ) {B : ℝ} (hB_pos : 0 < B)
    (hbudget : ∀ r : Fin 2 → ℕ, IsLegalMultiPairWord 2 (2 * q) q r →
      HasMultiPairSdpBudget tbl B r) :
    multiPairMultiBinBoundaryAction 2 (2 * q) q tbl / B ≤ 1 / 2 := by
  have hact : multiPairMultiBinBoundaryAction 2 (2 * q) q tbl =
      (1 / (2 * ((2 * q : ℕ) : ℝ) ^ 2)) *
        ∑ a ∈ Finset.range (2 * q), ∑ bp ∈ Finset.range (2 * q),
          (doubledParallelogramCellArea (2 * q) q a bp : ℝ) * tbl 1 a bp := by
    unfold multiPairMultiBinBoundaryAction
    simp [Finset.sum_range_succ]
  have hcell_le : ∀ a ∈ Finset.range (2 * q), ∀ bp ∈ Finset.range (2 * q),
      (doubledParallelogramCellArea (2 * q) q a bp : ℝ) * tbl 1 a bp ≤
        (doubledParallelogramCellArea (2 * q) q a bp : ℝ) * B := by
    intro a ha bp hbp
    by_cases hzero : doubledParallelogramCellArea (2 * q) q a bp = 0
    · simp [hzero]
    · have hpos : 0 < doubledParallelogramCellArea (2 * q) q a bp := Nat.pos_of_ne_zero hzero
      have hleg := twoPair_isLegal_of_area_pos (Finset.mem_range.mp ha) (Finset.mem_range.mp hbp) hpos
      have hleB : tbl 1 a bp ≤ B := (abs_le.mp (abs_twoPair_tbl_le_budget (hbudget _ hleg))).2
      exact mul_le_mul_of_nonneg_left hleB (Nat.cast_nonneg _)
  have hsum_le : ∑ a ∈ Finset.range (2 * q), ∑ bp ∈ Finset.range (2 * q),
      (doubledParallelogramCellArea (2 * q) q a bp : ℝ) * tbl 1 a bp ≤
      (4 * (q : ℝ) ^ 2) * B := by
    calc ∑ a ∈ Finset.range (2 * q), ∑ bp ∈ Finset.range (2 * q),
          (doubledParallelogramCellArea (2 * q) q a bp : ℝ) * tbl 1 a bp
        ≤ ∑ a ∈ Finset.range (2 * q), ∑ bp ∈ Finset.range (2 * q),
            (doubledParallelogramCellArea (2 * q) q a bp : ℝ) * B :=
          Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun bp hbp => hcell_le a ha bp hbp))
      _ = (∑ a ∈ Finset.range (2 * q), ∑ bp ∈ Finset.range (2 * q),
            (doubledParallelogramCellArea (2 * q) q a bp : ℝ)) * B := by
          simp_rw [← Finset.sum_mul]
      _ = (4 * (q : ℝ) ^ 2) * B := by
          have harea : (∑ a ∈ Finset.range (2 * q), ∑ bp ∈ Finset.range (2 * q),
              (doubledParallelogramCellArea (2 * q) q a bp : ℝ)) = 4 * (q : ℝ) ^ 2 := by
            exact_mod_cast twoPair_sum_doubledParallelogramCellArea q
          rw [harea]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [hact, div_le_iff₀ hB_pos]
  calc (1 / (2 * ((2 * q : ℕ) : ℝ) ^ 2)) *
        ∑ a ∈ Finset.range (2 * q), ∑ bp ∈ Finset.range (2 * q),
          (doubledParallelogramCellArea (2 * q) q a bp : ℝ) * tbl 1 a bp
      ≤ (1 / (2 * ((2 * q : ℕ) : ℝ) ^ 2)) * ((4 * (q : ℝ) ^ 2) * B) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (1 / 2 : ℝ) * B := by
        push_cast
        field_simp
        ring

/-- **Exact Attainment of `1 / 2` for Every `q ≥ 1` at `n = 2`**:
The constant unit table `tbl _ _ _ = 1` with half-trace budget `B = 1` satisfies
`HasMultiPairSdpBudget` on every `2`-pair word and attains `1 / 2` for all `q ≥ 1`. -/
theorem twoPairMultiBin_half_attained_all_q {q : ℕ} (hq : 1 ≤ q) :
    (∀ r : Fin 2 → ℕ, HasMultiPairSdpBudget (fun _ _ _ => (1 : ℝ)) 1 r) ∧
    multiPairMultiBinBoundaryAction 2 (2 * q) q (fun _ _ _ => (1 : ℝ)) / 1 = 1 / 2 := by
  refine ⟨fun r => ⟨![1, 1], ?_, by simp⟩, ?_⟩
  · intro x y
    unfold bilinearPairing multiPairMultiBinMatrix
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h00 : ¬ (0 : Fin 2).val < (0 : Fin 2).val := by simp
    have h01 : (0 : Fin 2).val < (1 : Fin 2).val := by simp
    have h10 : ¬ (1 : Fin 2).val < (0 : Fin 2).val := by simp
    have h11 : ¬ (1 : Fin 2).val < (1 : Fin 2).val := by simp
    simp only [h00, h01, h10, h11, ↓reduceIte]
    nlinarith [sq_nonneg (x 0 - y 1), sq_nonneg (x 1 + y 0)]
  · unfold multiPairMultiBinBoundaryAction
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      ↓reduceIte, le_refl, Nat.reduceSub, Nat.cast_one, one_mul, mul_one, div_one]
    have harea : (∑ a ∈ Finset.range (2 * q), ∑ bp ∈ Finset.range (2 * q),
        (doubledParallelogramCellArea (2 * q) q a bp : ℝ)) = 4 * (q : ℝ) ^ 2 := by
      exact_mod_cast twoPair_sum_doubledParallelogramCellArea q
    rw [harea]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    push_cast
    field_simp
    ring

end TruthMines.GromovFillingAreaConjecture
