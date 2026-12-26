/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.HiddenChain
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The exact dyadic comparison underlying the algebraic tail. The
sum of independent fixed-rate stationary spin layers has covariance
`∑ 4^{-(k+1)} (1-2^{-(k+1)})^m`. Comparing each dyadic
interval with the beta integral gives both sides without asymptotic
approximations or numerical certificates. -/

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden

open MeasureTheory Finset Filter
open scoped BigOperators Topology Interval

noncomputable section

def dyadicWeight (k : ℕ) : ℝ := (1/2:ℝ)^(k+1)

def layerRate (k : ℕ) : ℝ := 1-dyadicWeight k

theorem dyadicWeight_pos (k : ℕ) : 0<dyadicWeight k := by unfold dyadicWeight; positivity

theorem dyadicWeight_le_half (k : ℕ) : dyadicWeight k≤1/2 := by
  rw [dyadicWeight,pow_succ]
  nlinarith [pow_le_one₀ (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)≤1 by norm_num) (n:=k)]

theorem dyadicWeight_succ (k : ℕ) : dyadicWeight (k+1)=dyadicWeight k/2 := by
  rw [dyadicWeight,dyadicWeight,pow_succ]
  ring

theorem layerRate_nonneg (k : ℕ) : 0≤layerRate k := by unfold layerRate; linarith [dyadicWeight_le_half k]

theorem layerRate_lt_one (k : ℕ) : layerRate k<1 := by unfold layerRate; linarith [dyadicWeight_pos k]

theorem summable_dyadicWeight : Summable dyadicWeight := by
  unfold dyadicWeight
  simp_rw [pow_succ]
  exact (summable_geometric_of_norm_lt_one (x:= (1/2:ℝ)) (by norm_num)).mul_right _

theorem tsum_dyadicWeight : ∑' k,dyadicWeight k=1 := by
  unfold dyadicWeight
  simp_rw [pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one]
  · norm_num
  · norm_num

theorem tendsto_dyadicWeight : Tendsto dyadicWeight atTop (𝓝 0) :=
  summable_dyadicWeight.tendsto_atTop_zero

def tailTerm (m k : ℕ) : ℝ := (dyadicWeight k)^2*(layerRate k)^m

theorem tailTerm_nonneg (m k : ℕ) : 0≤tailTerm m k :=
  mul_nonneg (sq_nonneg _) (pow_nonneg (layerRate_nonneg k) _)

theorem summable_tailTerm (m : ℕ) : Summable (tailTerm m) := by
  apply Summable.of_nonneg_of_le (tailTerm_nonneg m) _ summable_dyadicWeight
  intro k
  unfold tailTerm
  have ha := (dyadicWeight_pos k).le
  have hb : dyadicWeight k≤1 := (dyadicWeight_le_half k).trans (by norm_num)
  have hc := pow_le_one₀ (layerRate_nonneg k) (layerRate_lt_one k).le (n:=m)
  calc
    _ ≤ (dyadicWeight k)^2 := mul_le_of_le_one_right (sq_nonneg _) hc
    _ ≤ _ := by nlinarith

private def betaPrimitive (m : ℕ) (x : ℝ) : ℝ :=
  (1-x)^(m+1)/((m:ℝ)+1) - (1-x)^(m+2)/((m:ℝ)+2)

private theorem betaIntegral_eq (m : ℕ) (a b : ℝ) :
    (∫ x in a..b,x*(1-x)^m)=betaPrimitive m a-betaPrimitive m b := by
  have hd (x : ℝ) : HasDerivAt (fun x=>-betaPrimitive m x) (x*(1-x)^m) x := by
    unfold betaPrimitive
    have h := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
    convert (((h.pow (m+1)).div_const ((m:ℝ)+1)).sub
      ((h.pow (m+2)).div_const ((m:ℝ)+2))).neg using 1
    · rfl
    · simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel,
        show m+2-1=m+1 by omega]
      have h1 : (m:ℝ)+1≠0 := by positivity
      have h2 : (m:ℝ)+2≠0 := by positivity
      simp only [Pi.sub_apply,id_eq,zero_sub]
      rw [pow_succ' (1-x) m]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x=>-betaPrimitive m x)
    (fun x _=>hd x) ((continuous_id.mul ((continuous_const.sub continuous_id).pow _)).intervalIntegrable _ _)]
  ring

private theorem lower_dyadicIntegral (m k : ℕ) :
    (3/8:ℝ)*tailTerm m k ≤
      betaPrimitive m (dyadicWeight (k+1))-betaPrimitive m (dyadicWeight k) := by
  let a := dyadicWeight k
  have ha := dyadicWeight_pos k
  have hle : a/2≤a := by linarith
  rw [dyadicWeight_succ,← betaIntegral_eq]
  have hcmp : ∀ x∈Set.Icc (a/2) a, x*(1-a)^m≤x*(1-x)^m := by
    intro x hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [dyadicWeight_le_half k]) (by linarith [hx.2]) _) (by linarith [hx.1])
  have hi := intervalIntegral.integral_mono_on hle
    ((continuous_id.mul continuous_const).intervalIntegrable (μ:=volume) (a/2) a)
    ((continuous_id.mul ((continuous_const.sub continuous_id).pow m)).intervalIntegrable (μ:=volume) (a/2) a)
    hcmp
  have hin : (∫ x in a/2..a,x*(1-a)^m)=(3/8:ℝ)*a^2*(1-a)^m := by
    rw [intervalIntegral.integral_mul_const,integral_id]
    ring
  change (∫ x in a/2..a,x*(1-a)^m)≤(∫ x in a/2..a,x*(1-x)^m) at hi
  rw [hin] at hi
  simpa [tailTerm,layerRate,a,mul_assoc] using hi

private theorem upper_dyadicIntegral (m k : ℕ) :
    betaPrimitive m (dyadicWeight k)-betaPrimitive m (2*dyadicWeight k) ≤
      (3/2:ℝ)*tailTerm m k := by
  let a := dyadicWeight k
  have ha := dyadicWeight_pos k
  have hle : a≤2*a := by linarith
  rw [← betaIntegral_eq]
  have hcmp : ∀ x∈Set.Icc a (2*a), x*(1-x)^m≤x*(1-a)^m := by
    intro x hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hx.2,dyadicWeight_le_half k]) (by linarith [hx.1]) _) (by linarith [hx.1])
  have hi := intervalIntegral.integral_mono_on hle
    ((continuous_id.mul ((continuous_const.sub continuous_id).pow m)).intervalIntegrable (μ:=volume) a (2*a))
    ((continuous_id.mul continuous_const).intervalIntegrable (μ:=volume) a (2*a)) hcmp
  have hin : (∫ x in a..2*a,x*(1-a)^m)=(3/2:ℝ)*a^2*(1-a)^m := by
    rw [intervalIntegral.integral_mul_const,integral_id]
    ring
  change (∫ x in a..2*a,x*(1-x)^m)≤(∫ x in a..2*a,x*(1-a)^m) at hi
  rw [hin] at hi
  simpa [tailTerm,layerRate,a,mul_assoc] using hi

private theorem betaPrimitive_zero (m : ℕ) :
    betaPrimitive m 0=1/(((m:ℝ)+1)*((m:ℝ)+2)) := by
  unfold betaPrimitive
  simp only [sub_zero,one_pow]
  field_simp
  ring

private theorem betaPrimitive_one (m : ℕ) : betaPrimitive m 1=0 := by
  unfold betaPrimitive
  simp

private theorem continuous_betaPrimitive (m : ℕ) : Continuous (betaPrimitive m) :=
  (((continuous_const.sub continuous_id).pow _).div_const _).sub
    (((continuous_const.sub continuous_id).pow _).div_const _)

private theorem betaPrimitive_half_nonneg (m : ℕ) : 0≤betaPrimitive m (dyadicWeight 0) := by
  rw [← sub_zero (betaPrimitive m (dyadicWeight 0)),← betaPrimitive_one m,← betaIntegral_eq]
  rw [betaPrimitive_one]
  apply intervalIntegral.integral_nonneg (by norm_num [dyadicWeight])
  intro x hx
  exact mul_nonneg (by linarith [hx.1,dyadicWeight_pos 0]) (pow_nonneg (by linarith [hx.2]) _)

theorem dyadicTail_upper (m : ℕ) :
    (∑' k,tailTerm m k)≤(8/3:ℝ)/(((m:ℝ)+1)*((m:ℝ)+2)) := by
  have h (n : ℕ) : (3/8:ℝ)*∑ k∈range n,tailTerm m k ≤
      betaPrimitive m (dyadicWeight n)-betaPrimitive m (dyadicWeight 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add]
      linarith [lower_dyadicIntegral m n]
  have hlim : Tendsto (fun n=>betaPrimitive m (dyadicWeight n)-betaPrimitive m (dyadicWeight 0))
      atTop (𝓝 (betaPrimitive m 0-betaPrimitive m (dyadicWeight 0))) :=
    (((continuous_betaPrimitive m).continuousAt.tendsto.comp tendsto_dyadicWeight).sub_const _)
  have hh := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.mul (summable_tailTerm m).hasSum.tendsto_sum_nat)) hlim
    (Filter.Eventually.of_forall h)
  rw [betaPrimitive_zero] at hh
  have hd : 0<((m:ℝ)+1)*((m:ℝ)+2) := by positivity
  apply (le_div_iff₀ hd).mpr
  have hu := mul_le_mul_of_nonneg_right
    (show (3/8:ℝ)*(∑' k,tailTerm m k)≤1/(((m:ℝ)+1)*((m:ℝ)+2)) by
      linarith [betaPrimitive_half_nonneg m]) hd.le
  rw [one_div,inv_mul_cancel₀ (ne_of_gt hd)] at hu
  nlinarith

theorem dyadicTail_lower (m : ℕ) :
    (2/3:ℝ)/(((m:ℝ)+1)*((m:ℝ)+2))≤∑' k,tailTerm m k := by
  have h (n : ℕ) : betaPrimitive m (2*dyadicWeight n) ≤
      (3/2:ℝ)*∑ k∈range n,tailTerm m k := by
    induction n with
    | zero => norm_num [dyadicWeight,betaPrimitive_one]
    | succ n ih =>
      rw [sum_range_succ,mul_add,dyadicWeight_succ]
      have h := upper_dyadicIntegral m n
      ring_nf at ih h ⊢
      linarith
  have hlim : Tendsto (fun n=>betaPrimitive m (2*dyadicWeight n)) atTop (𝓝 (betaPrimitive m 0)) := by
    apply (continuous_betaPrimitive m).continuousAt.tendsto.comp
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_dyadicWeight
  have hh := le_of_tendsto_of_tendsto hlim
    (tendsto_const_nhds.mul (summable_tailTerm m).hasSum.tendsto_sum_nat)
    (Filter.Eventually.of_forall h)
  rw [betaPrimitive_zero,one_div] at hh
  rw [div_eq_mul_inv (2/3:ℝ)]
  linarith [hh]

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
