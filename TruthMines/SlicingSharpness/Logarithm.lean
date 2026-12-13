module

public import TruthMines.SlicingSharpness.PlanLower

/-!
# Converting the number of radii into a logarithmic factor
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {S T a q B : ℝ} {N : ℕ}

private lemma log_estimate (ha : 0 < a) (hu : a < 1)
    (hS : 0 < S) (hST : S ≤ T) (hT : T ≤ 1) :
    S ^ a * log (1/S) ^ (1-a) ≤ T ^ a * ((1-a)/a - log T) ^ (1-a) := by
  let b := a/(1-a)
  have hb : 0 < b := div_pos ha (by linarith)
  have ht := hS.trans_le hST
  have hr : 1 ≤ T/S := (one_le_div hS).mpr hST
  have hp := Real.one_le_rpow hr hb.le
  have hl := Real.log_le_self (by positivity : 0 ≤ (T/S)^b)
  rw [Real.log_rpow (by positivity),Real.log_div ht.ne' hS.ne',
    ← le_div_iff₀' hb,div_eq_mul_inv,show b⁻¹ = (1-a)/a by unfold b; rw [inv_div]] at hl
  have h : log (1/S) ≤ (T/S)^b * ((1-a)/a - log T) := by
    rw [one_div,log_inv]
    linarith [mul_le_mul_of_nonpos_right hp (log_nonpos ht.le hT)]
  have he := Real.rpow_le_rpow (Real.log_nonneg ((one_le_div hS).mpr (hST.trans hT))) h
    (by linarith : 0 ≤ 1-a)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ S^a)).trans_eq ?_
  have hnn : 0 ≤ (1-a)/a - log T := sub_nonneg.mpr
    ((log_nonpos ht.le hT).trans (div_nonneg (by linarith) ha.le))
  rw [Real.mul_rpow (by positivity) hnn,← Real.rpow_mul (by positivity),
    show b * (1-a) = a by unfold b; exact div_mul_cancel₀ _ (by linarith),
    Real.div_rpow ht.le hS.le]
  field_simp

lemma level_decay (m : ℕ) (hq : 1 < q) (B : ℝ) :
    Tendsto (fun N : ℕ => B * (N:ℝ) * level m q N) atTop (𝓝 0) := by
  have ht := tendsto_self_mul_const_pow_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (by linarith : 1-q < 0))
  have he (N : ℕ) : B * (N:ℝ) * level m q N =
      B * fraction m^(m+1) * (N * ((2:ℝ)^(1-q))^N) := by
    rw [level,radius,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (N:ℝ) (1-q),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simpa only [he,mul_zero] using ht.const_mul (B * fraction m^(m+1))

def logSlope (m : ℕ) (q B a : ℝ) :=
  (1-a)/a + |log B| + |((m:ℝ)+1) * log (fraction m)| + |(1-q)*log 2|

lemma logSlope_pos (m : ℕ) (q B : ℝ) (ha : 0 < a) (hu : a < 1) :
    0 < logSlope m q B a := by
  have : 0 < 1-a := by linarith
  unfold logSlope
  positivity

private lemma level_log (m : ℕ) (q : ℝ) (hB : 0 < B) (ha : 0 < a) (hu : a < 1)
    (hN : 0 < N) :
    (1-a)/a - log (B * (N:ℝ) * level m q N) ≤ logSlope m q B a * N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hf := fraction_pos m
  have hr := radius_pos' N
  rw [Real.log_mul (by positivity) (level_pos ..).ne',Real.log_mul hB.ne' (by positivity),
    level,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_rpow (radius_pos' _),radius,Real.log_pow,Nat.cast_succ,logSlope]
  have hw : 0 ≤ (1-a)/a + |log B| + |((m:ℝ)+1) * log (fraction m)| :=
    add_nonneg (add_nonneg (div_nonneg (by linarith) ha.le) (abs_nonneg _)) (abs_nonneg _)
  linarith [Real.log_nonneg hn,le_mul_of_one_le_right hw hn,neg_le_abs (log B),
    neg_le_abs (((m:ℝ)+1)*log (fraction m)),mul_le_mul_of_nonneg_right
      (neg_le_abs ((1-q)*log 2)) (by positivity : 0 ≤ (N:ℝ))]

theorem loss_bound (m : ℕ) (q : ℝ) (hB : 0 < B) (ha : 0 < a) (hu : a < 1)
    (hN : 0 < N) (hS : 0 < S) (hs : S ≤ B*N*level m q N)
    (ht : B*N*level m q N ≤ 1) :
    S ^ a * log (1/S) ^ (1-a) ≤
      B ^ a * logSlope m q B a ^ (1-a) * N * level m q N ^ a := by
  have hl := level_log m q hB ha hu hN
  have hm := logSlope_pos m q B ha hu
  have hh : 0 ≤ (1-a)/a - log (B*N*level m q N) :=
    sub_nonneg.mpr ((Real.log_nonpos (hS.le.trans hs) ht).trans (div_nonneg (by linarith) ha.le))
  have hv := level_pos m q N
  refine (log_estimate ha hu hS hs ht).trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh hl (sub_pos.mpr hu).le)
      (by positivity : 0 ≤ (B*N*level m q N)^a)).trans_eq ?_)
  rw [Real.mul_rpow (by positivity) hv.le,Real.mul_rpow hB.le (by positivity),
    Real.mul_rpow hm.le (by positivity)]
  have he : (N:ℝ)^a * (N:ℝ)^(1-a) = N := by
    rw [← Real.rpow_add (by positivity),add_sub_cancel,Real.rpow_one]
  conv_rhs => rw [← he]
  ring

end TruthMines.SlicingSharpness
