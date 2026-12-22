module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.SliceLaplacian
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The determinant of the covariant Laplacian and the size in direction `0`

The determinant of the covariant Laplacian on a box with extent `a` in direction `0` is a product of
the factors `(z ^ a - 1) ^ 2 / z ^ a`, where the numbers `z` only depend on the slice and are bounded
away from `1` in terms of the two short extents.  Doubling `a` therefore squares the determinant up
to a factor that is exponentially close to `1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open Matrix Filter Topology TruthMines.Core.MeasureTheory.GaugeTheory
open scoped Kronecker

section Kronecker

variable {I J : Type*} [Fintype I] [Fintype J]

theorem kronecker_one_mulVec [DecidableEq J] (A : Matrix I I ℝ) (g : I × J → ℝ) (s : I) (j : J) :
    ((A ⊗ₖ (1 : Matrix J J ℝ)) *ᵥ g) (s, j) = (A *ᵥ fun s' => g (s', j)) s := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp

theorem one_kronecker_mulVec [DecidableEq I] (M : Matrix J J ℝ) (g : I × J → ℝ) (s : I) (j : J) :
    (((1 : Matrix I I ℝ) ⊗ₖ M) *ᵥ g) (s, j) = (M *ᵥ fun j' => g (s, j')) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single s (fun s' _ h => by simp [Ne.symm h]) (by simp)]
  simp

theorem cycleLaplacian_mulVec {a : ℕ} [NeZero a] (v : ZMod a → ℝ) (s : ZMod a) :
    (cycleLaplacian a *ᵥ v) s = 2 * v s - v (s + 1) - v (s - 1) := by
  have h1 : (cycleShift ℝ a *ᵥ v) s = v (s + 1) := by
    simp [cycleShift, Matrix.mulVec, dotProduct]
  have h2 : ((cycleShift ℝ a)ᵀ *ᵥ v) s = v (s - 1) := by
    have h : ∀ s' : ZMod a, (cycleShift ℝ a)ᵀ s s' = if s' = s - 1 then 1 else 0 := fun s' => by
      change (if s = s' + 1 then (1 : ℝ) else 0) = _
      simp only [eq_sub_iff_add_eq, eq_comm]
    simp only [Matrix.mulVec, dotProduct, h]
    simp
  rw [cycleLaplacian, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.sub_apply, h1, h2]
  rfl

end Kronecker

section Decomposition

variable {L : Fin 4 → ℕ}

theorem transportBack_lin (μ : Fin 4) (f : Site4D L → Fin 3 → ℝ) :
    transportBack μ (transportLin μ f) = f := by
  funext x c
  change seamSign ((shiftPerm μ).symm x) μ c * (seamSign ((shiftPerm μ).symm x) μ c *
    f (shiftPerm μ ((shiftPerm μ).symm x)) c) = f x c
  rw [Equiv.apply_symm_apply, ← mul_assoc, seamSign_mul_self, one_mul]

theorem covLaplacian_expand (f : Site4D L → Fin 3 → ℝ) (x : Site4D L) (c : Fin 3) :
    covLaplacian L f x c = ∑ μ, (2 * f x c - seamSign x μ c * f (shiftSite x μ) c -
      seamSign ((shiftPerm μ).symm x) μ c * f ((shiftPerm μ).symm x) c) := by
  rw [covLaplacian_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [covDiff_apply, map_sub, transportBack_lin]
  change f x c - seamSign x μ c * f (shiftSite x μ) c -
    (seamSign ((shiftPerm μ).symm x) μ c * f ((shiftPerm μ).symm x) c - f x c) = _
  ring

/-- Adjoint fields as functions of the time and of the coordinates on the slice. -/
def sliceField (L : Fin 4 → ℕ) : (Site4D L → Fin 3 → ℝ) ≃ₗ[ℝ]
    (ZMod (L 0) × (SliceSite (sliceExtents L) × Fin 3) → ℝ) where
  toFun f q := f ((siteEquiv L).symm (q.1, q.2.1)) q.2.2
  invFun g x c := g ((siteEquiv L x).1, ((siteEquiv L x).2, c))
  left_inv f := by
    funext x c
    exact congrArg (fun y => f y c) ((siteEquiv L).symm_apply_apply x)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftSite_siteEquiv_symm_zero (s : ZMod (L 0)) (w : SliceSite (sliceExtents L)) :
    shiftSite ((siteEquiv L).symm (s, w)) 0 = (siteEquiv L).symm (s + 1, w) := by
  rw [Equiv.eq_symm_apply, siteEquiv_shift_zero]
  rfl

theorem shiftSite_siteEquiv_symm_succ (s : ZMod (L 0)) (w : SliceSite (sliceExtents L))
    (j : Fin 3) :
    shiftSite ((siteEquiv L).symm (s, w)) j.succ = (siteEquiv L).symm (s, sliceShift w j) := by
  rw [Equiv.eq_symm_apply, siteEquiv_shift_succ]
  rfl

theorem shiftPerm_symm_siteEquiv_zero (s : ZMod (L 0)) (w : SliceSite (sliceExtents L)) :
    (shiftPerm 0).symm ((siteEquiv L).symm (s, w)) = (siteEquiv L).symm (s - 1, w) := by
  rw [Equiv.symm_apply_eq]
  change _ = shiftSite _ 0
  rw [shiftSite_siteEquiv_symm_zero, sub_add_cancel]

theorem shiftPerm_symm_siteEquiv_succ (s : ZMod (L 0)) (w : SliceSite (sliceExtents L))
    (j : Fin 3) : (shiftPerm j.succ).symm ((siteEquiv L).symm (s, w)) =
      (siteEquiv L).symm (s, (slicePerm j).symm w) := by
  rw [Equiv.symm_apply_eq]
  change _ = shiftSite _ j.succ
  rw [shiftSite_siteEquiv_symm_succ]
  congr 2
  exact ((slicePerm j).apply_symm_apply w).symm

theorem seamSign_zero (x : Site4D L) (c : Fin 3) : seamSign x 0 c = 1 := by
  unfold seamSign
  split_ifs
  · fin_cases c <;> rfl
  · rfl

variable [∀ μ, NeZero (L μ)]

/-- The covariant Laplacian is the Laplacian of a cycle plus the slice Laplacian. -/
theorem sliceField_covLaplacian (f : Site4D L → Fin 3 → ℝ) :
    sliceField L (covLaplacian L f) =
      (cycleLaplacian (L 0) ⊗ₖ (1 : Matrix (SliceSite (sliceExtents L) × Fin 3) _ ℝ) +
        (1 : Matrix (ZMod (L 0)) (ZMod (L 0)) ℝ) ⊗ₖ sliceMatrix (sliceExtents L)) *ᵥ
          sliceField L f := by
  funext ⟨s, w, c⟩
  rw [Matrix.add_mulVec, Pi.add_apply, kronecker_one_mulVec, one_kronecker_mulVec,
    cycleLaplacian_mulVec, sliceMatrix_mulVec]
  change covLaplacian L f ((siteEquiv L).symm (s, w)) c =
    2 * f ((siteEquiv L).symm (s, w)) c - f ((siteEquiv L).symm (s + 1, w)) c -
      f ((siteEquiv L).symm (s - 1, w)) c +
        ∑ j, (2 * f ((siteEquiv L).symm (s, w)) c -
          sliceSign j c w * f ((siteEquiv L).symm (s, sliceShift w j)) c -
            sliceSign j c ((slicePerm j).symm w) *
              f ((siteEquiv L).symm (s, (slicePerm j).symm w)) c)
  rw [covLaplacian_expand, Fin.sum_univ_succ, seamSign_zero, seamSign_zero, one_mul, one_mul,
    shiftSite_siteEquiv_symm_zero, shiftPerm_symm_siteEquiv_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shiftSite_siteEquiv_symm_succ, shiftPerm_symm_siteEquiv_succ]
  rfl

theorem det_covLaplacian_eq : LinearMap.det (covLaplacian L) =
    ∏ j, (cycleLaplacian (L 0) + (sliceMatrix_isHermitian (S := sliceExtents L)).eigenvalues j •
      (1 : Matrix (ZMod (L 0)) (ZMod (L 0)) ℝ)).det := by
  rw [← det_cycleLaplacian_kronecker, ← LinearMap.det_toLin',
    ← LinearMap.det_conj (covLaplacian L) (sliceField L)]
  congr 1
  refine LinearMap.ext fun g => ?_
  rw [Matrix.toLin'_apply]
  change sliceField L (covLaplacian L ((sliceField L).symm g)) = _
  rw [sliceField_covLaplacian, LinearEquiv.apply_symm_apply]

end Decomposition

/-- The larger solution of `z + z⁻¹ = 2 + d`. -/
theorem exists_cycle_root {d δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ d) :
    ∃ z : ℝ, 1 + √δ ≤ z ∧ z + z⁻¹ = 2 + d := by
  have hd0 : 0 ≤ d := hδ.trans hd
  have h1 : √(d + d ^ 2 / 4) ^ 2 = d + d ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have h2 : √δ ≤ √(d + d ^ 2 / 4) := Real.sqrt_le_sqrt (hd.trans (by nlinarith [sq_nonneg d]))
  refine ⟨1 + d / 2 + √(d + d ^ 2 / 4), by linarith, ?_⟩
  have h3 : (1 + d / 2 + √(d + d ^ 2 / 4))⁻¹ = 1 + d / 2 - √(d + d ^ 2 / 4) := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination -h1
  rw [h3]
  ring

/-- The determinant as a product of cycle factors.  The numbers `z` depend on the slice only. -/
theorem exists_det_covLaplacian (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] :
    ∃ z : SliceSite S × Fin 3 → ℝ, (∀ j, 1 + √(4 / ((S 1 : ℝ) ^ 2 + (S 2 : ℝ) ^ 2)) ≤ z j) ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)], sliceExtents L = S →
        LinearMap.det (covLaplacian L) = ∏ j, cycleFactor (L 0) (z j) := by
  choose z hz1 hz2 using fun j => exists_cycle_root (δ := 4 / ((S 1 : ℝ) ^ 2 + (S 2 : ℝ) ^ 2))
    (by positivity) (le_eigenvalues_sliceMatrix (S := S) j)
  refine ⟨z, hz1, ?_⟩
  rintro L _ rfl
  rw [det_covLaplacian_eq]
  refine Finset.prod_congr rfl fun j _ => det_cycleLaplacian_add ?_ (hz2 j)
  exact (lt_of_lt_of_le (by positivity) (hz1 j)).ne'

/-- Doubling the length of a cycle squares its factor, up to an exponentially small correction. -/
theorem cycleFactor_two_mul_le {r z : ℝ} (hr : 1 < r) (hz : r ≤ z) {n : ℕ} (hn : 0 < n) :
    cycleFactor (2 * n) z ≤ Real.exp (4 / (r ^ n - 1)) * cycleFactor n z ^ 2 := by
  have h1 : 1 < r ^ n := one_lt_pow₀ hr hn.ne'
  have h2 : r ^ n ≤ z ^ n := pow_le_pow_left₀ (by linarith) hz n
  have hw : 1 < z ^ n := h1.trans_le h2
  have h3 : cycleFactor (2 * n) z = (((z ^ n) ^ 2 - 1) ^ 2) / (z ^ n) ^ 2 := by
    rw [cycleFactor, mul_comm 2 n, pow_mul]
  rw [h3, cycleFactor]
  generalize z ^ n = w at h2 hw
  have hw1 : 0 < w - 1 := by linarith
  have h4 : w + 1 ≤ (w - 1) * Real.exp (2 / (r ^ n - 1)) := by
    have h5 := Real.add_one_le_exp (2 / (r ^ n - 1))
    have h6 : 2 / (w - 1) ≤ 2 / (r ^ n - 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    calc w + 1 = (w - 1) * (2 / (w - 1) + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hw1.le
  have h7 : (w + 1) ^ 2 ≤ (w - 1) ^ 2 * Real.exp (4 / (r ^ n - 1)) := by
    have h8 : Real.exp (4 / (r ^ n - 1)) = Real.exp (2 / (r ^ n - 1)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h8, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h4 2
  have h9 : Real.exp (4 / (r ^ n - 1)) * ((w - 1) ^ 2 / w) ^ 2 =
      ((w - 1) ^ 2 * ((w - 1) ^ 2 * Real.exp (4 / (r ^ n - 1)))) / w ^ 2 := by
    rw [div_pow]; ring
  rw [h9]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg w)
  calc (w ^ 2 - 1) ^ 2 = (w - 1) ^ 2 * (w + 1) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (sq_nonneg _)

theorem exists_prod_cycleFactor_le {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, 0 < n ∧ Even n ∧ ∀ {J : Type} [Fintype J] (z : J → ℝ), Fintype.card J = N * n →
      (∀ j, r ≤ z j) →
        ∏ j, cycleFactor (2 * n) (z j) ≤ (1 + ε) * (∏ j, cycleFactor n (z j)) ^ 2 := by
  have hlog : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  let δ := min (1 / 2) (Real.log (1 + ε) / (8 * N + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hr).eventually_lt_const hδ)
  let n := 2 * (M + 1)
  have hn : 0 < n := by omega
  refine ⟨n, hn, even_two_mul _, fun {J} _ z hJ hz => ?_⟩
  have hrn : 0 < r ^ n := pow_pos (by linarith) n
  have h1 : (n : ℝ) < δ * r ^ n := by
    have h := hM n (by omega)
    rwa [pow_one, div_lt_iff₀ hrn] at h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : r ^ n / 2 ≤ r ^ n - 1 := by
    have h3 : δ * r ^ n ≤ 1 / 2 * r ^ n := mul_le_mul_of_nonneg_right (min_le_left _ _) hrn.le
    linarith
  have h4 : 4 / (r ^ n - 1) * (N * n) ≤ Real.log (1 + ε) := by
    have h5 : δ * (8 * N + 1) ≤ Real.log (1 + ε) :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    calc 4 / (r ^ n - 1) * (N * n) ≤ 4 / (r ^ n / 2) * (N * (δ * r ^ n)) := by gcongr
      _ = δ * (8 * N) := by field_simp; ring
      _ ≤ δ * (8 * N + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ ≤ _ := h5
  calc ∏ j, cycleFactor (2 * n) (z j)
      ≤ ∏ j, (Real.exp (4 / (r ^ n - 1)) * cycleFactor n (z j) ^ 2) := by
        refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => cycleFactor_two_mul_le hr (hz j) hn
        have : 0 < z j := by linarith [hz j]
        unfold cycleFactor
        positivity
    _ = Real.exp (4 / (r ^ n - 1) * (N * n)) * (∏ j, cycleFactor n (z j)) ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hJ, ← Real.exp_nat_mul,
          Finset.prod_pow]
        congr 2
        push_cast
        ring
    _ ≤ (1 + ε) * (∏ j, cycleFactor n (z j)) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← Real.exp_log (show 0 < 1 + ε by linarith)]
        exact Real.exp_le_exp.mpr h4

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
