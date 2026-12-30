module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.Riesz

/-!
# Finite Riesz-weighted Dirichlet polynomials

The compactly supported Riesz cutoff and its difference at two lengths are
combined with the same upper index for all finite coefficient sums. The
existing Mellin inversion theorem then gives the corresponding finite sum
for any Dirichlet series with the stated right-half-plane convergence.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Analytic.RieszPolynomial

open Complex Finset MeasureTheory Filter
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped Nat

def cutoff (k : ℕ) (Y : ℝ) (n : ℕ) : ℝ := max (1 - (n : ℝ) / Y) 0 ^ k

def band (k : ℕ) (X Y : ℝ) (n : ℕ) : ℝ := cutoff k Y n - cutoff k X n

theorem cutoff_nonneg (k : ℕ) (Y : ℝ) (n : ℕ) : 0 ≤ cutoff k Y n :=
  pow_nonneg (le_max_right _ _) _

theorem cutoff_le_one (k : ℕ) {Y : ℝ} (hY : 0 ≤ Y) (n : ℕ) : cutoff k Y n ≤ 1 :=
  pow_le_one₀ (le_max_right _ _) (max_le (sub_le_self _ (by positivity)) zero_le_one)

theorem cutoff_vanish {k : ℕ} (hk : 1 ≤ k) {Y : ℝ} (hY : 0 < Y) {n : ℕ}
    (hn : Y ≤ n) : cutoff k Y n = 0 := by
  rw [cutoff, max_eq_right (sub_nonpos.mpr ((one_le_div hY).mpr hn)), zero_pow (by omega)]

theorem band_nonneg (k : ℕ) {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (n : ℕ) :
    0 ≤ band k X Y n := by
  rw [band, sub_nonneg, cutoff, cutoff]
  gcongr

theorem band_le_one (k : ℕ) (X : ℝ) {Y : ℝ} (hY : 0 ≤ Y) (n : ℕ) : band k X Y n ≤ 1 :=
  (sub_le_self _ (cutoff_nonneg k X n)).trans (cutoff_le_one _ hY n)

def poly (a : ℕ → ℂ) (N : ℕ) (w : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-s) * w n

theorem poly_band (a : ℕ → ℂ) (N k : ℕ) (X Y : ℝ) (s : ℂ) :
    poly a N (band k X Y) s = poly a N (cutoff k Y) s - poly a N (cutoff k X) s := by
  simp only [poly, band, ofReal_sub, mul_sub, sum_sub_distrib]

theorem shift_series {a : ℕ → ℂ} {s w f : ℂ} (h : LSeriesHasSum a (s + w) f) :
    LSeriesHasSum (fun n => a n * (n : ℂ) ^ (-s)) w f := by
  have he (n : ℕ) :
      LSeries.term (fun m => a m * (m : ℂ) ^ (-s)) w n = LSeries.term a (s + w) n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg]
    rw [neg_add, cpow_add _ _ (by exact_mod_cast hn : (n : ℂ) ≠ 0)]
    ring
  change HasSum (LSeries.term (fun n => a n * (n : ℂ) ^ (-s)) w) _
  rw [funext he]
  exact h

def smoothIntegrand (F : ℂ → ℂ) (k : ℕ) (s : ℂ) (Y : ℝ) (z : ℂ) : ℂ :=
  (Y : ℂ) ^ z * F (s + z) * rieszMellinKernel k z

theorem smooth_right {a : ℕ → ℂ} {F : ℂ → ℂ} (ha : a 0 = 0)
    (hf : ∀ z : ℂ, 1 < z.re → LSeriesHasSum a z (F z))
    {N k : ℕ} (hk : 2 ≤ k) {Y : ℝ} (hY : 0 < Y) (hN : Y ≤ N) {s : ℂ} (hs : 0 ≤ s.re) :
    Integrable (fun t : ℝ => smoothIntegrand F k s Y (2 + (t : ℂ) * I)) ∧
    verticalIntegral (smoothIntegrand F k s Y) 2 = poly a N (cutoff k Y) s := by
  have hz : a 0 * ((0 : ℕ) : ℂ) ^ (-s) = 0 := by rw [ha, zero_mul]
  have hsum := shift_series (s := s) (w := 2) (hf _ (by simp; linarith))
  obtain ⟨hi, hr⟩ := hasSum_rieszMellinKernel (a := fun n => a n * (n : ℂ) ^ (-s))
    hz hsum.summable k hk hY
  have hL (t : ℝ) : LSeries (fun n => a n * (n : ℂ) ^ (-s)) (2 + (t : ℂ) * I) =
      F (s + (2 + (t : ℂ) * I)) :=
    (shift_series (s := s) (w := 2 + (t : ℂ) * I) (hf _ (by simp; linarith))).tsum_eq
  simp_rw [hL] at hi
  refine ⟨hi, ?_⟩
  have hp : HasSum (fun n => a n * (n : ℂ) ^ (-s) * (cutoff k Y n : ℂ))
      (poly a N (cutoff k Y) s) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn'
    · simp [ha]
    have hnN : N < n := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨by omega, h⟩)
    rw [cutoff_vanish (by omega : 1 ≤ k) hY (hN.trans (by exact_mod_cast hnN.le)), ofReal_zero,
      mul_zero]
  have he := hr.unique hp
  unfold verticalIntegral at he ⊢
  unfold smoothIntegrand
  norm_num at he ⊢
  simp_rw [hL] at he
  exact he

end TruthMines.Core.NumberTheory.Analytic.RieszPolynomial
