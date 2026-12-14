import TruthMines.TwinPrimeActiveTubeBounds.SimplexPolynomials
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Pure-Kernel `k = 2` Sharpening of Polymath8b Corollary 6.4

Certifies completely inside the Lean 4 kernel via a degree-`10` symmetric polynomial dual weight on
`R_2` and degree-`18` homogeneous barycentric Bernstein positivity that
$$M_2 \;\le\; \frac{693}{500} \;=\; 1.386 \;<\; 2 \log 2 \;\approx\; 1.38629436,$$
strictly sharpening Polymath8b Corollary 6.4 (`arXiv:1407.4897`) at `k = 2`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
open TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.MaynardMultiBodySieve

/-- Pure-kernel FTC proof that `693 / 500 < 2 * Real.log 2` (`1.386 < 1.38629436...`), using
`log 2 = ∫_0^{1/3} 2 / (1 - u^2) du`. -/
theorem rational_693_div_500_lt_two_log_two :
    ((693 : ℝ) / 500) < 2 * Real.log 2 := by
  let H : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u)
  let f : ℝ → ℝ := fun u => (2 : ℝ) / (1 - u ^ 2)
  let p : ℝ → ℝ := fun u => 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8)
  have hthird : (0 : ℝ) ≤ (1 : ℝ) / 3 := by norm_num
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) ((1 : ℝ) / 3), HasDerivAt H (f u) u := by
    intro u hu
    rw [Set.uIcc_of_le hthird] at hu
    have h1 : 0 < 1 + u := by linarith [hu.1]
    have h2 : 0 < 1 - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹) u := by
      convert ((hasDerivAt_id' u).const_add 1).log h1.ne' using 1; ring
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - u)⁻¹) u := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id' u).const_sub 1
      convert hsub.log h2.ne' using 1; field_simp [h2.ne']
    convert hd1.sub hd2 using 1
    dsimp [f]
    have hprod : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
    rw [hprod]
    field_simp [h1.ne', h2.ne']; ring
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) ((1 : ℝ) / 3)) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_pow 2))
      (fun u hu => by nlinarith [hu.1, hu.2])
  have hp_cont : Continuous p := by dsimp [p]; continuity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hf_cont.intervalIntegrable_of_Icc hthird)
  have hH_val : H ((1 : ℝ) / 3) - H 0 = Real.log 2 := by
    dsimp [H]
    rw [add_zero, sub_zero, sub_self, sub_zero,
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [hH_val] at hftc
  have hmono : (∫ u in (0 : ℝ)..((1 : ℝ) / 3), p u) ≤ ∫ u in (0 : ℝ)..((1 : ℝ) / 3), f u := by
    refine intervalIntegral.integral_mono_on hthird
      (hp_cont.intervalIntegrable (μ := volume) 0 ((1 : ℝ) / 3))
      (hf_cont.intervalIntegrable_of_Icc hthird) (fun u hu => ?_)
    dsimp [p, f]
    have hden_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    rw [le_div_iff₀ hden_pos]
    have hident : 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8) * (1 - u ^ 2) =
        2 - 2 * u ^ 10 := by ring
    have hu10 : 0 ≤ u ^ 10 := pow_nonneg hu.1 10
    linarith
  let P : ℝ → ℝ := fun u =>
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9)
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (p u) u := by
    intro u
    have d1 := hasDerivAt_id' u
    have d3 := (hasDerivAt_pow 3 u).div_const (3 : ℝ)
    have d5 := (hasDerivAt_pow 5 u).div_const (5 : ℝ)
    have d7 := (hasDerivAt_pow 7 u).div_const (7 : ℝ)
    have d9 := (hasDerivAt_pow 9 u).div_const (9 : ℝ)
    convert ((((d1.add d3).add d5).add d7).add d9).const_mul 2 using 1
    dsimp [p]; ring
  have hP_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hP_deriv u)
    (hp_cont.intervalIntegrable (μ := volume) 0 ((1 : ℝ) / 3))
  have hP_num : ((693 : ℝ) / 500) < 2 * (P ((1 : ℝ) / 3) - P 0) := by
    dsimp [P]; norm_num
  linarith

/-- Iterative 2D barycentric degree elevation on `R_2`. -/
def elevateTwoIter : Nat → PolyTwo → PolyTwo
  | 0, P => P
  | n + 1, P => elevateTwoIter n (elevateTwo P)

lemma evalBaryPlane_elevateTwoIter_on_simplex (n D : Nat) (P : PolyTwo)
    (hv : validBaryPlane D 0 P = true) (x y : ℝ) :
    evalBaryPlane x y (1 - x - y) (D + n) 0 (elevateTwoIter n P) =
      evalBaryPlane x y (1 - x - y) D 0 P := by
  induction n generalizing D P with
  | zero => simp [elevateTwoIter]
  | succ n ih =>
    rcases evalBaryPlane_elevateTwo x y (1 - x - y) D P hv with ⟨hev, hv'⟩
    have hsum1 : (1 - x - y) + y + x = 1 := by ring
    rw [hsum1, one_mul] at hev
    rw [elevateTwoIter, Nat.add_succ, ← Nat.succ_add, ih (D + 1) (elevateTwo P) hv', hev]

/-- Exact degree-`10` symmetric dual certificate polynomial on `R_2`. -/
def certK2Poly : PolyTwo :=
  [[10000000, -12908613, 27960710, -63785287, 126520992, -204708715, 252821444, -225153116, 134566039, -47944262, 7630833], [-12908613, 52220, -595857, 3399194, -11149267, 22480876, -28811032, 23474931, -10931329, 2191392], [27960710, -595857, 5342949, -25032778, 65881431, -99016698, 84326248, -40855979, 8650231], [-63785287, 3399194, -25032778, 98459274, -212353499, 239756115, -124623975, 27060187], [126520992, -11149267, 65881431, -212353499, 367655595, -301150271, 75212420], [-204708715, 22480876, -99016698, 239756115, -301150271, 151289711], [252821444, -28811032, 84326248, -124623975, 75212420], [-225153116, 23474931, -40855979, 27060187], [134566039, -10931329, 8650231], [-47944262, 2191392], [7630833]]

/-- Dual weight profile `G(t_0, t_1)` on `R_2` evaluated from `certK2Poly`. -/
noncomputable def certK2Profile (t : Fin 2 → ℝ) : ℝ :=
  evalStdTwo (t 0) (t 1) certK2Poly

private def certK2FiberRow : PolyOne :=
  fiberZeroTwoRow 27720 0 certK2Poly

private def certK2MaynardVal : PolyTwo :=
  addTwo [certK2FiberRow] (swapXYTwo [certK2FiberRow])

private def certK2ExcessStd : PolyTwo :=
  addTwo certK2Poly [[-200000]]

private def certK2GapStd : PolyTwo :=
  addTwo (scaleTwo 960498 certK2Poly) (scaleTwo (-25) certK2MaynardVal)

private lemma certK2_swapXY : swapXYTwo certK2Poly = certK2Poly := rfl
private lemma certK2_div : dividesIndices 27720 0 certK2Poly.length = true := rfl
private lemma certK2Excess_deg : degBoundPlane 10 0 0 certK2ExcessStd = true := rfl
private lemma certK2Excess_nonneg :
    allNonnegTwo (elevateTwoIter 2 (stdToBaryTwo 10 certK2ExcessStd)) = true := rfl
private lemma certK2Gap_deg : degBoundPlane 11 0 0 certK2GapStd = true := rfl
private lemma certK2Gap_nonneg :
    allNonnegTwo (elevateTwoIter 7 (stdToBaryTwo 11 certK2GapStd)) = true := rfl

lemma certK2Profile_pos_on_standardSimplex {t : Fin 2 → ℝ} (ht : t ∈ standardSimplex 2) :
    0 < certK2Profile t := by
  have hstd := evalBaryPlane_stdToBaryTwo 10 certK2ExcessStd certK2Excess_deg (t 0) (t 1)
  have helev := evalBaryPlane_elevateTwoIter_on_simplex 2 10 (stdToBaryTwo 10 certK2ExcessStd)
    hstd.2 (t 0) (t 1)
  have hnonneg := evalBaryPlane_nonneg_on_standardSimplex 12 certK2Excess_nonneg ht
  change 0 ≤ evalBaryPlane (t 0) (t 1) (1 - t 0 - t 1) (10 + 2) 0
    (elevateTwoIter 2 (stdToBaryTwo 10 certK2ExcessStd)) at hnonneg
  rw [helev, hstd.1] at hnonneg
  unfold certK2ExcessStd at hnonneg
  rw [evalStdTwo_addTwo] at hnonneg
  have hconst : evalStdTwo (t 0) (t 1) [[-200000]] = -200000 := by
    simp [evalStdTwo, evalStdOne]
  rw [hconst] at hnonneg
  unfold certK2Profile
  linarith

/-- Closed-form 1D marginal fiber bound on `R_1` for `certK2Profile`. -/
noncomputable def certK2MarginalBound (s : Fin 1 → ℝ) : ℝ :=
  evalStdOne (s 0) certK2FiberRow / 27720

lemma certK2_marginalFiber_eq (i : Fin 2) (s : Fin 1 → ℝ) :
    marginalFiberIntegral 1 i certK2Profile s = certK2MarginalBound s := by
  unfold certK2MarginalBound certK2FiberRow
  rw [evalStdOne_fiberZeroTwoRow 27720 0 certK2Poly (s 0) certK2_div]
  push_cast
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  unfold marginalFiberIntegral certK2Profile
  have hsum : 1 - ∑ j : Fin 1, s j = 1 - s 0 := by
    rw [Fin.sum_univ_one]
  rw [hsum]
  refine intervalIntegral.integral_congr (fun w _ => ?_)
  rw [← evalStdTwo_eq_evalIdxTwo]
  fin_cases i <;> dsimp only
  · rfl
  · change evalStdTwo (s 0) w certK2Poly = evalStdTwo w (s 0) certK2Poly
    rw [← evalStdTwo_swapXYTwo (s 0) w certK2Poly, certK2_swapXY]

lemma certK2Profile_dual_bound {t : Fin 2 → ℝ} (ht : t ∈ standardSimplex 2) :
    ∑ i : Fin 2, certK2MarginalBound (deletedCoord i t) / certK2Profile t ≤
      (693 : ℝ) / 500 := by
  have hG_pos : 0 < certK2Profile t := certK2Profile_pos_on_standardSimplex ht
  rw [← Finset.sum_div, div_le_iff₀ hG_pos]
  have hMay : evalStdTwo (t 0) (t 1) certK2MaynardVal =
      (27720 : ℝ) * ∑ i : Fin 2, certK2MarginalBound (deletedCoord i t) := by
    unfold certK2MaynardVal certK2MarginalBound
    rw [evalStdTwo_addTwo, evalStdTwo_swapXYTwo, Fin.sum_univ_two]
    have hd0 : deletedCoord (0 : Fin 2) t 0 = t 1 := rfl
    have hd1 : deletedCoord (1 : Fin 2) t 0 = t 0 := rfl
    rw [hd0, hd1]
    simp only [evalStdTwo, mul_zero, add_zero]
    ring
  have hstd := evalBaryPlane_stdToBaryTwo 11 certK2GapStd certK2Gap_deg (t 0) (t 1)
  have helev := evalBaryPlane_elevateTwoIter_on_simplex 7 11 (stdToBaryTwo 11 certK2GapStd)
    hstd.2 (t 0) (t 1)
  have hnonneg := evalBaryPlane_nonneg_on_standardSimplex 18 certK2Gap_nonneg ht
  change 0 ≤ evalBaryPlane (t 0) (t 1) (1 - t 0 - t 1) (11 + 7) 0
    (elevateTwoIter 7 (stdToBaryTwo 11 certK2GapStd)) at hnonneg
  rw [helev, hstd.1] at hnonneg
  unfold certK2GapStd at hnonneg
  rw [evalStdTwo_addTwo, evalStdTwo_scaleTwo, evalStdTwo_scaleTwo, hMay] at hnonneg
  change (0 : ℝ) ≤ ((960498 : Int) : ℝ) * certK2Profile t +
    ((-25 : Int) : ℝ) * ((27720 : ℝ) * ∑ i : Fin 2, certK2MarginalBound (deletedCoord i t))
      at hnonneg
  push_cast at hnonneg
  linarith

/-- **Pure-Kernel Standard-Simplex Upper Bound `M_2 ≤ 693 / 500 = 1.386`**:
Certifies via `standardMaynardConstant_le_of_dualWeights` and the degree-`10` symmetric dual
profile `certK2Profile` on `R_2` that `standardMaynardConstant 1 ≤ 693 / 500`. -/
theorem standardMaynardConstant_one_le_693_div_500 :
    standardMaynardConstant 1 ≤ (693 : ℝ) / 500 := by
  refine standardMaynardConstant_le_of_dualWeights
    (fun _ => certK2Profile) (fun _ => certK2MarginalBound)
    (fun _ => (continuous_evalStdTwo certK2Poly).continuousOn)
    (fun _ _ ht => certK2Profile_pos_on_standardSimplex ht)
    (fun _ => (((continuous_evalStdOne certK2FiberRow).comp (continuous_apply 0)).div_const
      27720).continuousOn)
    (fun i s _ => (certK2_marginalFiber_eq i s).le)
    (fun _ ht => certK2Profile_dual_bound ht)

/-- **Strict Pure-Kernel Sharpening of Polymath8b Corollary 6.4 at `k = 2`**:
`M_2 ≤ 693 / 500 < 2 log 2`. -/
theorem standardMaynardConstant_one_lt_polymath_bound :
    standardMaynardConstant 1 ≤ (693 : ℝ) / 500 ∧
      ((693 : ℝ) / 500) < 2 * Real.log 2 :=
  ⟨standardMaynardConstant_one_le_693_div_500, rational_693_div_500_lt_two_log_two⟩

end TruthMines.MaynardMultiBodySieve
