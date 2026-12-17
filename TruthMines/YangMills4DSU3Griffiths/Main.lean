module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import TruthMines.YangMills4DSU3Griffiths.TraceReduction

/-!
# Disproof of Non-Abelian Griffiths' First and Second Inequalities and Mandatory Sign Reversal in 4D `SU(3)` Lattice Yang–Mills Theory

Proves the unconditional main theorem `su3_4d_griffiths_disproof_and_sign_reversal` on 4D periodic
hypercubic tori `(ℤ / M ℤ)⁴` for all lattice sizes `M ≥ 63`:

1. `witnessLoop M` is a non-self-intersecting 62-link simple closed lattice loop whose fundamental
   real trace observable `wilsonLoopReal (witnessLoop M)` is invariant under all local `SU(3)` gauge
   transformations.
2. **Disproof of Non-Abelian Griffiths' First and Second Inequalities**: there exists `β₀ > 0` such
   that for every inverse coupling `β ∈ (0, β₀)`,
   - `⟨(1 / 3) Re Tr(U_γ)⟩_{3, M, β} < 0` (Griffiths' first inequality fails),
   - `(d / dβ) ⟨(1 / 3) Re Tr(U_γ)⟩_{3, M, β} < 0` (coupling monotonicity fails), and
   - there exists an elementary plaquette `Q : Plaquette4D M` with
     `Cov_{3, M, β}((1 / 3) Re Tr(U_γ), (1 / 3) Re Tr(U_Q)) < 0` (Griffiths' second inequality fails).
3. **Weak-Coupling Continuum-Direction Limit**:
   `lim_{β → +∞} ⟨(1 / 3) Re Tr(U_γ)⟩_{3, M, β} = 1`.
4. **Mandatory Finite-Coupling Zero-Crossing**: there exists `β_* > 0` such that
   `⟨(1 / 3) Re Tr(U_γ)⟩_{3, M, β_*} = 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DSU3Griffiths

open MeasureTheory Finset Filter Topology
open scoped BigOperators

/-! ## Section 1: Elementary Taylor Remainder Bound for `Real.exp` and Strong-Coupling Asymptotics -/

/-- Degree-`n` Taylor polynomial `∑_{k = 0}^n x^k / k!` of `Real.exp`. -/
noncomputable def taylorExp (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), x ^ k / (Nat.factorial k : ℝ)

private theorem taylorExp_zero_arg : ∀ n : ℕ, taylorExp n 0 = 1
  | 0 => by simp [taylorExp]
  | n + 1 => by
    unfold taylorExp
    rw [Finset.sum_range_succ]
    change taylorExp n 0 + 0 ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) = 1
    rw [taylorExp_zero_arg n, zero_pow (Nat.succ_ne_zero n), zero_div, add_zero]

private theorem hasDerivAt_taylorExp_succ :
    ∀ (n : ℕ) (x : ℝ), HasDerivAt (taylorExp (n + 1)) (taylorExp n x) x
  | 0, x => by
    have hfun : taylorExp 1 = fun t : ℝ => 1 + t := by
      funext t
      unfold taylorExp
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    have hval : taylorExp 0 x = 1 := by
      unfold taylorExp; simp
    rw [hfun, hval]
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  | n + 1, x => by
    have hfun : taylorExp (n + 2) =
        fun t : ℝ => taylorExp (n + 1) t + t ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) := by
      funext t
      unfold taylorExp
      rw [Finset.sum_range_succ _ (n + 2)]
    have hval : taylorExp (n + 1) x =
        taylorExp n x + x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
      unfold taylorExp
      rw [Finset.sum_range_succ _ (n + 1)]
    rw [hfun, hval]
    refine (hasDerivAt_taylorExp_succ n x).add ?_
    have hk_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have hpow : HasDerivAt (fun t : ℝ => t ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * x ^ (n + 1)) x := by
      simpa using hasDerivAt_pow (n + 2) x
    have hdiv := hpow.div_const (Nat.factorial (n + 2) : ℝ)
    convert hdiv using 1
    rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
    have hkp1 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    field_simp [hk_ne, hkp1]

private theorem abs_sub_le_of_deriv_bound {g : ℝ → ℝ} {g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg0 : g 0 = 0)
    (x : ℝ) {M_bound : ℝ}
    (hbound' : ∀ c : ℝ, |c| ≤ |x| → |g' c| ≤ M_bound) :
    |g x| ≤ |x| * M_bound := by
  let h : ℝ → ℝ := fun s => g (s * x)
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt h (g' (s * x) * x) (Set.Icc (0 : ℝ) 1) s := by
    intro s _
    have hs_mul : HasDerivAt (fun t : ℝ => t * x) x s := by
      simpa using (hasDerivAt_id s).mul_const x
    exact ((hg (s * x)).comp s hs_mul).hasDerivWithinAt
  have hh_bound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖g' (s * x) * x‖ ≤ |x| * M_bound := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    have hs_abs : |s * x| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (abs_nonneg x) (le_of_lt hs.2)
    exact mul_le_mul_of_nonneg_left (hbound' (s * x) hs_abs) (abs_nonneg x)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment_01' hh_deriv hh_bound
  simpa [h, one_mul, zero_mul, hg0, Real.norm_eq_abs] using hseg

/-- Elementary Lagrange-remainder exponential bound `|e^x - ∑_{k=0}^n x^k / k!| ≤ |x|^{n+1} e^{|x|}`. -/
theorem abs_exp_sub_taylorExp_le :
    ∀ (n : ℕ) (x : ℝ),
      |Real.exp x - taylorExp n x| ≤ |x| ^ (n + 1) * Real.exp |x|
  | 0, x => by
    have hg : ∀ t : ℝ, HasDerivAt (fun s => Real.exp s - taylorExp 0 s) (Real.exp t) t := by
      intro t
      have hf0 : (fun s => Real.exp s - taylorExp 0 s) = fun s => Real.exp s - 1 := by
        funext s; simp [taylorExp]
      rw [hf0]
      simpa using (Real.hasDerivAt_exp t).sub_const (1 : ℝ)
    have h0 : Real.exp 0 - taylorExp 0 0 = 0 := by rw [Real.exp_zero, taylorExp_zero_arg, sub_self]
    have hb : ∀ c : ℝ, |c| ≤ |x| → |Real.exp c| ≤ Real.exp |x| := by
      intro c hc
      rw [abs_of_pos (Real.exp_pos c)]
      exact Real.exp_le_exp.mpr ((le_abs_self c).trans hc)
    simpa [pow_one] using abs_sub_le_of_deriv_bound hg h0 x hb
  | n + 1, x => by
    have hg : ∀ t : ℝ, HasDerivAt (fun s => Real.exp s - taylorExp (n + 1) s)
        (Real.exp t - taylorExp n t) t :=
      fun t => (Real.hasDerivAt_exp t).sub (hasDerivAt_taylorExp_succ n t)
    have h0 : Real.exp 0 - taylorExp (n + 1) 0 = 0 := by
      rw [Real.exp_zero, taylorExp_zero_arg, sub_self]
    have hb : ∀ c : ℝ, |c| ≤ |x| →
        |Real.exp c - taylorExp n c| ≤ |x| ^ (n + 1) * Real.exp |x| := by
      intro c hc
      calc
        |Real.exp c - taylorExp n c| ≤ |c| ^ (n + 1) * Real.exp |c| :=
            abs_exp_sub_taylorExp_le n c
        _ ≤ |x| ^ (n + 1) * Real.exp |x| :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg c) hc (n + 1))
              (Real.exp_le_exp.mpr hc) (le_of_lt (Real.exp_pos |c|))
              (pow_nonneg (abs_nonneg x) _)
    have hres := abs_sub_le_of_deriv_bound hg h0 x hb
    calc
      |Real.exp x - taylorExp (n + 1) x| ≤ |x| * (|x| ^ (n + 1) * Real.exp |x|) := hres
      _ = |x| ^ (n + 2) * Real.exp |x| := by rw [← mul_assoc, ← pow_succ']

/-! ## Section 2: Unconditional Strong-Coupling Disproof of Griffiths' First and Second Inequalities -/

/-- For all `M ≥ 63`, there exists an explicit threshold `β₀ > 0` such that on `(0, β₀)`:
1. `wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) < 0` (Griffiths I fails),
2. `deriv (fun b => wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β < 0`, and
3. `∃ Q : Plaquette4D M, wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M)) (fun U => plaquetteRealTrace U Q) < 0`
   (Griffiths II fails). -/
theorem strong_coupling_griffiths_disproof {M : ℕ} [NeZero M] (hM : 63 ≤ M) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, 0 < β → β < β₀ →
        wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) < 0 ∧
        deriv (fun b : ℝ => wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β < 0 ∧
        ∃ Q : Plaquette4D M,
          wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U Q) < 0 := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  set f : GaugeConfig3 M → ℝ := wilsonLoopReal (witnessLoop M)
  set H : GaugeConfig3 M → ℝ := totalPlaquetteRealTrace
  have hf_cont : Continuous f := continuous_wilsonLoopReal (witnessLoop M)
  have hH_cont : Continuous H := continuous_totalPlaquetteRealTrace
  obtain ⟨K, hK_def⟩ : ∃ x : ℝ, x = (Fintype.card (Plaquette4D M) : ℝ) + 1 := ⟨_, rfl⟩
  have hK_pos : 0 < K := by rw [hK_def]; positivity
  have hH_le_K : ∀ U : GaugeConfig3 M, |H U| ≤ K := fun U => by
    have h1 := abs_totalPlaquetteRealTrace_le_card U
    rw [hK_def]; dsimp [H] at h1 ⊢; linarith
  obtain ⟨c₀, hc₀_def⟩ : ∃ x : ℝ, x = 1 / (9 * (18 : ℝ) ^ 56) := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by rw [hc₀_def]; positivity
  obtain ⟨C_err1, hCerr1_def⟩ : ∃ x : ℝ, x = K ^ 57 * Real.exp K := ⟨_, rfl⟩
  have hCerr1_pos : 0 < C_err1 := by
    rw [hCerr1_def]; exact mul_pos (pow_pos hK_pos 57) (Real.exp_pos K)
  obtain ⟨C_err2, hCerr2_def⟩ : ∃ x : ℝ, x = (c₀ + C_err1) * K * Real.exp K := ⟨_, rfl⟩
  have hCerr2_pos : 0 < C_err2 := by
    rw [hCerr2_def]
    exact mul_pos (mul_pos (add_pos hc₀_pos hCerr1_pos) hK_pos) (Real.exp_pos K)
  set β₀ : ℝ := min 1 (min (c₀ / (2 * C_err1)) (14 * c₀ * Real.exp (-K) / C_err2))
  have hβ₀_pos : 0 < β₀ := by
    dsimp [β₀]
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · exact div_pos hc₀_pos (mul_pos (by norm_num) hCerr1_pos)
    · exact div_pos (mul_pos (mul_pos (by norm_num) hc₀_pos) (Real.exp_pos (-K))) hCerr2_pos
  refine ⟨β₀, hβ₀_pos, fun β hβ_pos hβ_lt => ?_⟩
  have hβ_le_one : β ≤ 1 := le_of_lt (lt_of_lt_of_le hβ_lt (min_le_left _ _))
  have hβ_lt_c1 : β < c₀ / (2 * C_err1) :=
    lt_of_lt_of_le hβ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_lt_c2 : β < 14 * c₀ * Real.exp (-K) / C_err2 :=
    lt_of_lt_of_le hβ_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hCerr1_β : C_err1 * β < c₀ / 2 := by
    have h1 : β * (2 * C_err1) < c₀ := (lt_div_iff₀ (mul_pos (by norm_num) hCerr1_pos)).mp hβ_lt_c1
    linarith
  have hCerr2_β : C_err2 * β < 14 * c₀ * Real.exp (-K) := by
    have h1 : β * C_err2 < 14 * c₀ * Real.exp (-K) := (lt_div_iff₀ hCerr2_pos).mp hβ_lt_c2
    linarith
  -- Helper continuity & integrability
  have hexp_cont : Continuous (fun U : GaugeConfig3 M => Real.exp (β * H U)) :=
    Real.continuous_exp.comp (continuous_const.mul hH_cont)
  have htay_cont : ∀ n : ℕ, Continuous (fun U : GaugeConfig3 M => taylorExp n (β * H U)) := by
    intro n
    unfold taylorExp
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul hH_cont).pow k).div_const _
  have hint_c : ∀ {g : GaugeConfig3 M → ℝ}, Continuous g → Integrable g (configHaar3 M) :=
    fun hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Pointwise bounds on `|β * H U|` and `Real.exp (β * H U)` for `0 < β ≤ 1`
  have hβH_abs : ∀ U : GaugeConfig3 M, |β * H U| ≤ β * K := fun U => by
    rw [abs_mul, abs_of_pos hβ_pos]
    exact mul_le_mul_of_nonneg_left (hH_le_K U) (le_of_lt hβ_pos)
  have hβK_le_K : β * K ≤ K := by nlinarith
  have hexp_abs_le : ∀ U : GaugeConfig3 M, Real.exp |β * H U| ≤ Real.exp K := fun U =>
    Real.exp_le_exp.mpr ((hβH_abs U).trans hβK_le_K)
  -- Step 1: Evaluate `∫ f * taylorExp 56 (β * H)`
  have hItay56 : (∫ U : GaugeConfig3 M, f U * taylorExp 56 (β * H U) ∂(configHaar3 M)) =
      -c₀ * β ^ 56 := by
    have hpt : (fun U : GaugeConfig3 M => f U * taylorExp 56 (β * H U)) =
        fun U => ∑ k ∈ Finset.range 57,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ k) := by
      funext U; unfold taylorExp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]; ring
    have hsum_int := integral_finsetSum (μ := configHaar3 M) (Finset.range 57)
      (f := fun (k : ℕ) (U : GaugeConfig3 M) =>
        (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ k))
      (fun k _ => hint_c (continuous_const.mul (hf_cont.mul (hH_cont.pow k))))
    rw [hpt, hsum_int, Finset.sum_range_succ _ 56]
    have hlow : (∑ k ∈ Finset.range 56,
        ∫ U : GaugeConfig3 M,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ k) ∂(configHaar3 M)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [integral_const_mul,
        integral_wilsonLoopReal_mul_pow_eq_zero_of_lt hM (Finset.mem_range.mp hk), mul_zero]
    rw [hlow, zero_add, integral_const_mul, integral_wilsonLoopReal_mul_pow_fifty_six hM]
    have hfac_ne : (Nat.factorial 56 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 56)
    rw [hc₀_def]
    field_simp [hfac_ne]
  -- Step 2: Remainder bound for `N(β) = ∫ f * exp(β * H)`
  obtain ⟨N, hN_def⟩ :
      ∃ x : ℝ, x = ∫ U : GaugeConfig3 M, f U * Real.exp (β * H U) ∂(configHaar3 M) := ⟨_, rfl⟩
  have hN_rem : |N - (-c₀ * β ^ 56)| ≤ C_err1 * β ^ 57 := by
    rw [← hItay56]
    have hsub : N - (∫ U : GaugeConfig3 M, f U * taylorExp 56 (β * H U) ∂(configHaar3 M)) =
        ∫ U : GaugeConfig3 M,
          f U * (Real.exp (β * H U) - taylorExp 56 (β * H U)) ∂(configHaar3 M) := by
      rw [hN_def]
      have h1 := integral_sub (μ := configHaar3 M)
        (f := fun U : GaugeConfig3 M => f U * Real.exp (β * H U))
        (g := fun U : GaugeConfig3 M => f U * taylorExp 56 (β * H U))
        (hint_c (hf_cont.mul hexp_cont)) (hint_c (hf_cont.mul (htay_cont 56)))
      rw [← h1]
      congr 1; funext U; ring
    rw [hsub]
    calc
      |∫ U : GaugeConfig3 M,
          f U * (Real.exp (β * H U) - taylorExp 56 (β * H U)) ∂(configHaar3 M)|
          ≤ ∫ U : GaugeConfig3 M,
              |f U * (Real.exp (β * H U) - taylorExp 56 (β * H U))| ∂(configHaar3 M) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _U : GaugeConfig3 M, (C_err1 * β ^ 57) ∂(configHaar3 M) := by
            refine integral_mono
              (hint_c (hf_cont.mul (hexp_cont.sub (htay_cont 56))).abs)
              (integrable_const _) fun U => ?_
            rw [abs_mul]
            have hf1 : |f U| ≤ 1 := abs_wilsonLoopReal_le_one (witnessLoop M) U
            have hremU : |Real.exp (β * H U) - taylorExp 56 (β * H U)| ≤ C_err1 * β ^ 57 := by
              calc
                |Real.exp (β * H U) - taylorExp 56 (β * H U)|
                    ≤ |β * H U| ^ 57 * Real.exp |β * H U| := abs_exp_sub_taylorExp_le 56 _
                _ ≤ (β * K) ^ 57 * Real.exp K :=
                    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hβH_abs U) 57)
                      (hexp_abs_le U) (le_of_lt (Real.exp_pos _))
                      (pow_nonneg (by positivity) 57)
                _ = C_err1 * β ^ 57 := by rw [hCerr1_def, mul_pow]; ring
            calc
              |f U| * |Real.exp (β * H U) - taylorExp 56 (β * H U)|
                  ≤ 1 * (C_err1 * β ^ 57) :=
                    mul_le_mul hf1 hremU (abs_nonneg _) zero_le_one
              _ = C_err1 * β ^ 57 := one_mul _
      _ = C_err1 * β ^ 57 := by simp [Measure.real, measure_univ]
  have hβ56_pos : 0 < β ^ 56 := pow_pos hβ_pos 56
  have hN_neg : N < 0 := by
    have hupper : N ≤ -c₀ * β ^ 56 + C_err1 * β ^ 57 := by
      have h1 := (abs_le.mp hN_rem).2
      linarith
    have hfactor : -c₀ * β ^ 56 + C_err1 * β ^ 57 = (-c₀ + C_err1 * β) * β ^ 56 := by
      rw [pow_succ]; ring
    rw [hfactor] at hupper
    have hcoef_neg : -c₀ + C_err1 * β < 0 := by linarith
    have hprod_neg : (-c₀ + C_err1 * β) * β ^ 56 < 0 :=
      mul_neg_of_neg_of_pos hcoef_neg hβ56_pos
    linarith
  have hN_abs_le : |N| ≤ (c₀ + C_err1) * β ^ 56 := by
    have h1 := abs_add_le (N - (-c₀ * β ^ 56)) (-c₀ * β ^ 56)
    rw [sub_add_cancel] at h1
    have h2 : |-c₀ * β ^ 56| = c₀ * β ^ 56 := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos hc₀_pos, abs_of_pos hβ56_pos]
    have h3 : C_err1 * β ^ 57 ≤ C_err1 * β ^ 56 := by
      rw [pow_succ]
      nlinarith [mul_pos hCerr1_pos hβ56_pos]
    linarith
  -- Deduce Griffiths I Disproof: `wilsonExpectation3 M β f < 0`
  obtain ⟨Zs, hZs_def⟩ :
      ∃ x : ℝ, x = ∫ U : GaugeConfig3 M, Real.exp (β * H U) ∂(configHaar3 M) := ⟨_, rfl⟩
  have hZs_pos : 0 < Zs := by rw [hZs_def]; exact shiftedPartition3_pos M β
  have hGI : wilsonExpectation3 M β f < 0 := by
    rw [wilsonExpectation3_eq_shifted M β f, ← hN_def, ← hZs_def]
    exact div_neg_of_neg_of_pos hN_neg hZs_pos
  -- Step 3: Evaluate `N₁(β) = ∫ f * H * exp(β * H)` via degree-55 Taylor polynomial
  have hItay55 : (∫ U : GaugeConfig3 M, f U * H U * taylorExp 55 (β * H U) ∂(configHaar3 M)) =
      -56 * c₀ * β ^ 55 := by
    have hpt : (fun U : GaugeConfig3 M => f U * H U * taylorExp 55 (β * H U)) =
        fun U => ∑ k ∈ Finset.range 56,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ (k + 1)) := by
      funext U; unfold taylorExp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, pow_succ]; ring
    have hsum_int := integral_finsetSum (μ := configHaar3 M) (Finset.range 56)
      (f := fun (k : ℕ) (U : GaugeConfig3 M) =>
        (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ (k + 1)))
      (fun k _ => hint_c (continuous_const.mul (hf_cont.mul (hH_cont.pow (k + 1)))))
    rw [hpt, hsum_int, Finset.sum_range_succ _ 55]
    have hlow : (∑ k ∈ Finset.range 55,
        ∫ U : GaugeConfig3 M,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ (k + 1)) ∂(configHaar3 M)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : k + 1 < 56 := by have := Finset.mem_range.mp hk; omega
      rw [integral_const_mul, integral_wilsonLoopReal_mul_pow_eq_zero_of_lt hM hk1, mul_zero]
    rw [hlow, zero_add, integral_const_mul, integral_wilsonLoopReal_mul_pow_fifty_six hM]
    have hfac56 : (Nat.factorial 56 : ℝ) = 56 * (Nat.factorial 55 : ℝ) := by
      rw [Nat.factorial_succ 55, Nat.cast_mul]; norm_num
    have hfac55_ne : (Nat.factorial 55 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 55)
    rw [hfac56, hc₀_def]
    field_simp [hfac55_ne]
  obtain ⟨N₁, hN₁_def⟩ :
      ∃ x : ℝ, x = ∫ U : GaugeConfig3 M, f U * H U * Real.exp (β * H U) ∂(configHaar3 M) :=
    ⟨_, rfl⟩
  have hN₁_upper : N₁ ≤ -28 * c₀ * β ^ 55 := by
    have hsub : N₁ - (∫ U : GaugeConfig3 M, f U * H U * taylorExp 55 (β * H U) ∂(configHaar3 M)) =
        ∫ U : GaugeConfig3 M,
          f U * H U * (Real.exp (β * H U) - taylorExp 55 (β * H U)) ∂(configHaar3 M) := by
      rw [hN₁_def]
      have h1 := integral_sub (μ := configHaar3 M)
        (f := fun U : GaugeConfig3 M => f U * H U * Real.exp (β * H U))
        (g := fun U : GaugeConfig3 M => f U * H U * taylorExp 55 (β * H U))
        (hint_c ((hf_cont.mul hH_cont).mul hexp_cont))
        (hint_c ((hf_cont.mul hH_cont).mul (htay_cont 55)))
      rw [← h1]
      congr 1; funext U; ring
    have hrem : N₁ - (-56 * c₀ * β ^ 55) ≤ C_err1 * β ^ 56 := by
      rw [← hItay55, hsub]
      refine le_trans (le_abs_self _) ?_
      calc
        |∫ U : GaugeConfig3 M,
            f U * H U * (Real.exp (β * H U) - taylorExp 55 (β * H U)) ∂(configHaar3 M)|
            ≤ ∫ U : GaugeConfig3 M,
                |f U * H U * (Real.exp (β * H U) - taylorExp 55 (β * H U))| ∂(configHaar3 M) :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _U : GaugeConfig3 M, (C_err1 * β ^ 56) ∂(configHaar3 M) := by
              refine integral_mono
                (hint_c (((hf_cont.mul hH_cont).mul (hexp_cont.sub (htay_cont 55)))).abs)
                (integrable_const _) fun U => ?_
              rw [abs_mul, abs_mul]
              have hf1 : |f U| ≤ 1 := abs_wilsonLoopReal_le_one (witnessLoop M) U
              have hfH : |f U| * |H U| ≤ K := by
                have := mul_le_mul hf1 (hH_le_K U) (abs_nonneg _) zero_le_one
                linarith
              have hremU : |Real.exp (β * H U) - taylorExp 55 (β * H U)| ≤
                  K ^ 56 * Real.exp K * β ^ 56 := by
                calc
                  |Real.exp (β * H U) - taylorExp 55 (β * H U)|
                      ≤ |β * H U| ^ 56 * Real.exp |β * H U| := abs_exp_sub_taylorExp_le 55 _
                  _ ≤ (β * K) ^ 56 * Real.exp K :=
                      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hβH_abs U) 56)
                        (hexp_abs_le U) (le_of_lt (Real.exp_pos _))
                        (pow_nonneg (by positivity) 56)
                  _ = K ^ 56 * Real.exp K * β ^ 56 := by rw [mul_pow]; ring
              calc
                |f U| * |H U| * |Real.exp (β * H U) - taylorExp 55 (β * H U)|
                    ≤ K * (K ^ 56 * Real.exp K * β ^ 56) :=
                      mul_le_mul hfH hremU (abs_nonneg _) (le_of_lt hK_pos)
                _ = C_err1 * β ^ 56 := by rw [hCerr1_def, pow_succ' K 56]; ring
        _ = C_err1 * β ^ 56 := by simp [Measure.real, measure_univ]
    have hβ55_pos : 0 < β ^ 55 := pow_pos hβ_pos 55
    have h1 : -56 * c₀ * β ^ 55 + C_err1 * β ^ 56 = (-56 * c₀ + C_err1 * β) * β ^ 55 := by
      rw [pow_succ]; ring
    have h2 : (-56 * c₀ + C_err1 * β) * β ^ 55 ≤ (-28 * c₀) * β ^ 55 := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hβ55_pos)
      linarith
    linarith
  -- Step 4: Bounds on `Zs` and `H₁ = ∫ H * exp(β * H)`
  have hZs_ge : Real.exp (-K) ≤ Zs := by
    rw [hZs_def]
    have hc_int : (∫ _U : GaugeConfig3 M, Real.exp (-K) ∂(configHaar3 M)) = Real.exp (-K) := by
      simp [Measure.real, measure_univ]
    rw [← hc_int]
    refine integral_mono (integrable_const _) (hint_c hexp_cont) fun U => ?_
    apply Real.exp_le_exp.mpr
    have h1 := neg_abs_le (β * H U)
    have h2 := (hβH_abs U).trans hβK_le_K
    linarith
  obtain ⟨H₁, hH₁_def⟩ :
      ∃ x : ℝ, x = ∫ U : GaugeConfig3 M, H U * Real.exp (β * H U) ∂(configHaar3 M) := ⟨_, rfl⟩
  have hH₁_abs : |H₁| ≤ K * Real.exp K := by
    rw [hH₁_def]
    calc
      |∫ U : GaugeConfig3 M, H U * Real.exp (β * H U) ∂(configHaar3 M)|
          ≤ ∫ U : GaugeConfig3 M, |H U * Real.exp (β * H U)| ∂(configHaar3 M) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _U : GaugeConfig3 M, (K * Real.exp K) ∂(configHaar3 M) := by
          refine integral_mono (hint_c (hH_cont.mul hexp_cont).abs) (integrable_const _) fun U => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hH_le_K U)
            (Real.exp_le_exp.mpr ((le_abs_self _).trans ((hβH_abs U).trans hβK_le_K)))
            (le_of_lt (Real.exp_pos _)) (le_of_lt hK_pos)
      _ = K * Real.exp K := by simp [Measure.real, measure_univ]
  -- Deduce `Cov(f, H) < 0`
  have hcov_neg : wilsonCovariance3 M β f H < 0 := by
    rw [wilsonCovariance3_eq_expectation_mul_sub M β hf_cont hH_cont,
      wilsonExpectation3_eq_shifted M β (fun U => f U * H U),
      wilsonExpectation3_eq_shifted M β f,
      wilsonExpectation3_eq_shifted M β H,
      ← hN₁_def, ← hN_def, ← hH₁_def, ← hZs_def]
    have hZs_ne : Zs ≠ 0 := ne_of_gt hZs_pos
    have hquot_eq : N₁ / Zs - (N / Zs) * (H₁ / Zs) = (N₁ * Zs - N * H₁) / Zs ^ 2 := by
      field_simp [hZs_ne]
    rw [hquot_eq]
    apply div_neg_of_neg_of_pos _ (pow_pos hZs_pos 2)
    have hβ55_pos : 0 < β ^ 55 := pow_pos hβ_pos 55
    have hN₁_neg : N₁ < 0 := by
      have : -28 * c₀ * β ^ 55 < 0 := mul_neg_of_neg_of_pos (by linarith) hβ55_pos
      linarith
    have hterm1 : N₁ * Zs ≤ -28 * c₀ * Real.exp (-K) * β ^ 55 := by
      calc
        N₁ * Zs ≤ N₁ * Real.exp (-K) :=
            mul_le_mul_of_nonpos_left hZs_ge (le_of_lt hN₁_neg)
        _ ≤ (-28 * c₀ * β ^ 55) * Real.exp (-K) :=
            mul_le_mul_of_nonneg_right hN₁_upper (le_of_lt (Real.exp_pos _))
        _ = -28 * c₀ * Real.exp (-K) * β ^ 55 := by ring
    have hterm2 : |N * H₁| ≤ C_err2 * β ^ 56 := by
      rw [abs_mul]
      calc
        |N| * |H₁| ≤ ((c₀ + C_err1) * β ^ 56) * (K * Real.exp K) :=
            mul_le_mul hN_abs_le hH₁_abs (abs_nonneg _) (by positivity)
        _ = C_err2 * β ^ 56 := by rw [hCerr2_def]; ring
    have hterm2' : -(N * H₁) ≤ (C_err2 * β) * β ^ 55 := by
      have h1 : -(N * H₁) ≤ |N * H₁| := neg_le_abs (N * H₁)
      have h2 : C_err2 * β ^ 56 = (C_err2 * β) * β ^ 55 := by rw [pow_succ]; ring
      linarith
    have hstrict : (C_err2 * β) * β ^ 55 < (14 * c₀ * Real.exp (-K)) * β ^ 55 :=
      mul_lt_mul_of_pos_right hCerr2_β hβ55_pos
    have hexp_pos : 0 < 14 * c₀ * Real.exp (-K) * β ^ 55 :=
      mul_pos (mul_pos (mul_pos (by norm_num) hc₀_pos) (Real.exp_pos _)) hβ55_pos
    linarith
  -- Connect `Cov(f, H)` to `deriv` and pairwise plaquette covariances via `hasDerivAt_wilsonExpectation3`
  have hsum_cov : (∑ Q : Plaquette4D M,
      wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q)) =
      wilsonCovariance3 M β f H := by
    symm
    exact wilsonCovariance3_finset_sum_right M β hf_cont Finset.univ
      (fun Q U => plaquetteRealTrace U Q) (fun Q _ => continuous_plaquetteRealTrace Q)
  have hderiv := hasDerivAt_wilsonExpectation3 M hf_cont β
  have hderiv_neg : deriv (fun b : ℝ => wilsonExpectation3 M b f) β < 0 := by
    rw [hderiv.deriv, hsum_cov]
    exact hcov_neg
  have hex_Q : ∃ Q : Plaquette4D M,
      wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q) < 0 := by
    by_contra hnone
    simp only [not_exists, not_lt] at hnone
    have hnn : 0 ≤ ∑ Q : Plaquette4D M,
        wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q) :=
      Finset.sum_nonneg fun Q _ => hnone Q
    rw [hsum_cov] at hnn
    linarith
  exact ⟨hGI, hderiv_neg, hex_Q⟩

/-! ## Section 3: Zero-Action Comb Gauge Flatness, Weak-Coupling Limit `+1`, and Sign Reversal -/

private theorem five_sq_zero (a b c d e : ℝ)
    (h : 1 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 = 1) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have ha : a ^ 2 ≤ 0 := by linarith [sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e]
  have hb : b ^ 2 ≤ 0 := by linarith [sq_nonneg a, sq_nonneg c, sq_nonneg d, sq_nonneg e]
  have hc : c ^ 2 ≤ 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg e]
  have hd : d ^ 2 ≤ 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg e]
  have he : e ^ 2 ≤ 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem su3_eq_one_of_re_trace_eq_three {g : SU3} (htr : g.1.trace.re = 3) :
    g = 1 := by
  have hU : g.1 ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hrow : ∀ i : Fin 3,
      ((g.1 i 0).re ^ 2 + (g.1 i 0).im ^ 2) +
      ((g.1 i 1).re ^ 2 + (g.1 i 1).im ^ 2) +
      ((g.1 i 2).re ^ 2 + (g.1 i 2).im ^ 2) = 1 := by
    intro i
    have hmul : (g.1 * star g.1) i i = (1 : Matrix (Fin 3) (Fin 3) ℂ) i i :=
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) i
    have hre := congrArg Complex.re hmul
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Fin.sum_univ_three,
      Matrix.star_apply, RCLike.star_def, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at hre
    linarith
  have hle_one_of_sq {u : ℝ} (hu : u ^ 2 ≤ 1) : u ≤ 1 := by nlinarith
  have h00_le : (g.1 0 0).re ≤ 1 := hle_one_of_sq (by
    linarith [hrow 0, sq_nonneg (g.1 0 0).im, sq_nonneg (g.1 0 1).re, sq_nonneg (g.1 0 1).im,
      sq_nonneg (g.1 0 2).re, sq_nonneg (g.1 0 2).im])
  have h11_le : (g.1 1 1).re ≤ 1 := hle_one_of_sq (by
    linarith [hrow 1, sq_nonneg (g.1 1 0).re, sq_nonneg (g.1 1 0).im, sq_nonneg (g.1 1 1).im,
      sq_nonneg (g.1 1 2).re, sq_nonneg (g.1 1 2).im])
  have h22_le : (g.1 2 2).re ≤ 1 := hle_one_of_sq (by
    linarith [hrow 2, sq_nonneg (g.1 2 0).re, sq_nonneg (g.1 2 0).im, sq_nonneg (g.1 2 1).re,
      sq_nonneg (g.1 2 1).im, sq_nonneg (g.1 2 2).im])
  have htr_expand : (g.1 0 0).re + (g.1 1 1).re + (g.1 2 2).re = 3 := by
    unfold Matrix.trace Matrix.diag at htr
    simp only [Fin.sum_univ_three, Complex.add_re] at htr
    linarith
  have h00_re : (g.1 0 0).re = 1 := by linarith
  have h11_re : (g.1 1 1).re = 1 := by linarith
  have h22_re : (g.1 2 2).re = 1 := by linarith
  obtain ⟨h00_im, h01_re, h01_im, h02_re, h02_im⟩ :=
    five_sq_zero (g.1 0 0).im (g.1 0 1).re (g.1 0 1).im (g.1 0 2).re (g.1 0 2).im (by
      have hr := hrow 0; rw [h00_re] at hr; linarith)
  obtain ⟨h11_im, h10_re, h10_im, h12_re, h12_im⟩ :=
    five_sq_zero (g.1 1 1).im (g.1 1 0).re (g.1 1 0).im (g.1 1 2).re (g.1 1 2).im (by
      have hr := hrow 1; rw [h11_re] at hr; linarith)
  obtain ⟨h22_im, h20_re, h20_im, h21_re, h21_im⟩ :=
    five_sq_zero (g.1 2 2).im (g.1 2 0).re (g.1 2 0).im (g.1 2 1).re (g.1 2 1).im (by
      have hr := hrow 2; rw [h22_re] at hr; linarith)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp; apply Complex.ext <;> simp [*])

private theorem flat_comm_of_unitWilsonAction3_eq_zero {M : ℕ} [NeZero M]
    {U : GaugeConfig3 M} (hS : unitWilsonAction3 U = 0)
    (x : Site4D M) (μ ν : Fin 4) :
    U (x, μ) * U (shiftSite x μ, ν) = U (x, ν) * U (shiftSite x ν, μ) := by
  have hall_plaq : ∀ p : Plaquette4D M, plaquetteHolonomy U p = 1 := by
    unfold unitWilsonAction3 at hS
    have hpt0 : ∀ p ∈ (Finset.univ : Finset (Plaquette4D M)),
        1 - plaquetteRealTrace U p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        sub_nonneg.mpr (plaquetteRealTrace_le_one U p)).mp hS
    intro p
    have hu1 : plaquetteRealTrace U p = 1 := by linarith [hpt0 p (Finset.mem_univ p)]
    unfold plaquetteRealTrace at hu1
    exact su3_eq_one_of_re_trace_eq_three (by linarith)
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · have hp := hall_plaq ⟨(x, μ, ν), hlt⟩
    unfold plaquetteHolonomy at hp
    dsimp at hp
    calc
      U (x, μ) * U (shiftSite x μ, ν)
          = (U (x, μ) * U (shiftSite x μ, ν) *
              (U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹) *
              (U (x, ν) * U (shiftSite x ν, μ)) := by group
      _ = U (x, ν) * U (shiftSite x ν, μ) := by rw [hp, one_mul]
  · rfl
  · have hp := hall_plaq ⟨(x, ν, μ), hgt⟩
    unfold plaquetteHolonomy at hp
    dsimp at hp
    symm
    calc
      U (x, ν) * U (shiftSite x ν, μ)
          = (U (x, ν) * U (shiftSite x ν, μ) *
              (U (shiftSite x μ, ν))⁻¹ * (U (x, μ))⁻¹) *
              (U (x, μ) * U (shiftSite x μ, ν)) := by group
      _ = U (x, μ) * U (shiftSite x μ, ν) := by rw [hp, one_mul]

/-- Iterated forward shift `y + n • e_μ` on `Site4D M`. -/
def iterShift {M : ℕ} (y : Site4D M) (μ : Fin 4) : ℕ → Site4D M
  | 0 => y
  | n + 1 => shiftSite (iterShift y μ n) μ

private theorem iterShift_eq_update {M : ℕ} (y : Site4D M) (μ : Fin 4) :
    ∀ n : ℕ, iterShift y μ n = Function.update y μ (y μ + (n : ZMod M))
  | 0 => by simp [iterShift]
  | n + 1 => by
    rw [iterShift, iterShift_eq_update y μ n]
    unfold shiftSite
    rw [Function.update_self, Function.update_idem]
    congr 1
    push_cast
    ring

private theorem iterShift_shiftSite_comm {M : ℕ} (y : Site4D M) (μ ν : Fin 4) :
    ∀ n : ℕ, iterShift (shiftSite y ν) μ n = shiftSite (iterShift y μ n) ν
  | 0 => rfl
  | n + 1 => by
    simp only [iterShift, iterShift_shiftSite_comm y μ ν n, shiftSite_comm]

/-- Parallel transport along axis `μ` for `n` steps starting from site `y`. -/
def transportAxis {M : ℕ} (U : GaugeConfig3 M) (μ : Fin 4) : ℕ → Site4D M → SU3
  | 0, _ => 1
  | n + 1, y => transportAxis U μ n y * U (iterShift y μ n, μ)

private theorem transportAxis_comm_step {M : ℕ} {U : GaugeConfig3 M}
    (hflat : ∀ (x : Site4D M) (α β : Fin 4),
      U (x, α) * U (shiftSite x α, β) = U (x, β) * U (shiftSite x β, α))
    (μ ν : Fin 4) :
    ∀ (n : ℕ) (y : Site4D M),
      U (y, ν) * transportAxis U μ n (shiftSite y ν) =
        transportAxis U μ n y * U (iterShift y μ n, ν)
  | 0, y => by simp [transportAxis, iterShift]
  | n + 1, y => by
    simp only [transportAxis, ← mul_assoc, iterShift_shiftSite_comm,
      transportAxis_comm_step hflat μ ν n y]
    rw [mul_assoc, ← hflat (iterShift y μ n) μ ν, ← mul_assoc]
    rfl

/-- Base point `0` of the 4-axis coordinate comb. -/
def combBase0 (M : ℕ) (_x : Site4D M) : Site4D M := 0

/-- First corner `(x_0, 0, 0, 0)` of the 4-axis coordinate comb. -/
def combBase1 {M : ℕ} (x : Site4D M) : Site4D M :=
  fun d => if d = 0 then x 0 else 0

/-- Second corner `(x_0, x_1, 0, 0)` of the 4-axis coordinate comb. -/
def combBase2 {M : ℕ} (x : Site4D M) : Site4D M :=
  fun d => if d = 0 then x 0 else if d = 1 then x 1 else 0

/-- Third corner `(x_0, x_1, x_2, 0)` of the 4-axis coordinate comb. -/
def combBase3 {M : ℕ} (x : Site4D M) : Site4D M :=
  fun d => if d = 0 then x 0 else if d = 1 then x 1 else if d = 2 then x 2 else 0

private theorem iterShift_combBases {M : ℕ} [NeZero M] (x : Site4D M) :
    iterShift (combBase0 M x) 0 (x 0).val = combBase1 x ∧
    iterShift (combBase1 x) 1 (x 1).val = combBase2 x ∧
    iterShift (combBase2 x) 2 (x 2).val = combBase3 x ∧
    iterShift (combBase3 x) 3 (x 3).val = x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [iterShift_eq_update]; funext d; fin_cases d <;>
      simp [combBase0, combBase1, combBase2, combBase3, Function.update])

/-- Coordinate-comb parallel-transport gauge transformation from `0 : Site4D M` to `x`. -/
def combGauge {M : ℕ} (U : GaugeConfig3 M) (x : Site4D M) : SU3 :=
  transportAxis U 0 (x 0).val (combBase0 M x) *
    transportAxis U 1 (x 1).val (combBase1 x) *
    transportAxis U 2 (x 2).val (combBase2 x) *
    transportAxis U 3 (x 3).val (combBase3 x)

private theorem combGauge_shiftSite_of_flat {M : ℕ} [NeZero M] {U : GaugeConfig3 M}
    (hflat : ∀ (x : Site4D M) (α β : Fin 4),
      U (x, α) * U (shiftSite x α, β) = U (x, β) * U (shiftSite x β, α))
    (x : Site4D M) (μ : Fin 4) (hbound : (x μ).val + 1 < M) :
    combGauge U (shiftSite x μ) = combGauge U x * U (x, μ) := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := iterShift_combBases x
  have hval_succ : ((shiftSite x μ) μ).val = (x μ).val + 1 := by
    simp only [shiftSite, Function.update_self]
    have hcast : x μ + 1 = (((x μ).val + 1 : ℕ) : ZMod M) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast_of_lt hbound]
  rcases μ with ⟨mv, hmv⟩
  match mv with
  | 0 =>
    change combGauge U (shiftSite x 0) = combGauge U x * U (x, 0)
    change (x 0).val + 1 < M at hbound
    change (shiftSite x 0 0).val = (x 0).val + 1 at hval_succ
    have hb0 : combBase0 M (shiftSite x 0) = combBase0 M x := rfl
    have hb1 : combBase1 (shiftSite x 0) = shiftSite (combBase1 x) 0 := by
      funext d; fin_cases d <;> simp [combBase1, shiftSite]
    have hb2 : combBase2 (shiftSite x 0) = shiftSite (combBase2 x) 0 := by
      funext d; fin_cases d <;> simp [combBase2, shiftSite]
    have hb3 : combBase3 (shiftSite x 0) = shiftSite (combBase3 x) 0 := by
      funext d; fin_cases d <;> simp [combBase3, shiftSite]
    have hv1 : (shiftSite x 0 1).val = (x 1).val := rfl
    have hv2 : (shiftSite x 0 2).val = (x 2).val := rfl
    have hv3 : (shiftSite x 0 3).val = (x 3).val := rfl
    unfold combGauge
    rw [hval_succ, hv1, hv2, hv3, hb0, hb1, hb2, hb3]
    dsimp [transportAxis]
    rw [hi0]
    calc
      (transportAxis U 0 (x 0).val (combBase0 M x) * U (combBase1 x, 0)) *
          transportAxis U 1 (x 1).val (shiftSite (combBase1 x) 0) *
          transportAxis U 2 (x 2).val (shiftSite (combBase2 x) 0) *
          transportAxis U 3 (x 3).val (shiftSite (combBase3 x) 0)
        = transportAxis U 0 (x 0).val (combBase0 M x) *
            (U (combBase1 x, 0) * transportAxis U 1 (x 1).val (shiftSite (combBase1 x) 0)) *
            transportAxis U 2 (x 2).val (shiftSite (combBase2 x) 0) *
            transportAxis U 3 (x 3).val (shiftSite (combBase3 x) 0) := by group
      _ = transportAxis U 0 (x 0).val (combBase0 M x) *
            transportAxis U 1 (x 1).val (combBase1 x) *
            (U (combBase2 x, 0) * transportAxis U 2 (x 2).val (shiftSite (combBase2 x) 0)) *
            transportAxis U 3 (x 3).val (shiftSite (combBase3 x) 0) := by
            rw [transportAxis_comm_step hflat 1 0 (x 1).val (combBase1 x), hi1]; group
      _ = transportAxis U 0 (x 0).val (combBase0 M x) *
            transportAxis U 1 (x 1).val (combBase1 x) *
            transportAxis U 2 (x 2).val (combBase2 x) *
            (U (combBase3 x, 0) * transportAxis U 3 (x 3).val (shiftSite (combBase3 x) 0)) := by
            rw [transportAxis_comm_step hflat 2 0 (x 2).val (combBase2 x), hi2]; group
      _ = transportAxis U 0 (x 0).val (combBase0 M x) *
            transportAxis U 1 (x 1).val (combBase1 x) *
            transportAxis U 2 (x 2).val (combBase2 x) *
            transportAxis U 3 (x 3).val (combBase3 x) * U (x, 0) := by
            rw [transportAxis_comm_step hflat 3 0 (x 3).val (combBase3 x), hi3]; group
  | 1 =>
    change combGauge U (shiftSite x 1) = combGauge U x * U (x, 1)
    change (shiftSite x 1 1).val = (x 1).val + 1 at hval_succ
    have hb0 : combBase0 M (shiftSite x 1) = combBase0 M x := rfl
    have hb1 : combBase1 (shiftSite x 1) = combBase1 x := by
      funext d; fin_cases d <;> simp [combBase1, shiftSite]
    have hb2 : combBase2 (shiftSite x 1) = shiftSite (combBase2 x) 1 := by
      funext d; fin_cases d <;> simp [combBase2, shiftSite]
    have hb3 : combBase3 (shiftSite x 1) = shiftSite (combBase3 x) 1 := by
      funext d; fin_cases d <;> simp [combBase3, shiftSite]
    have hv0 : (shiftSite x 1 0).val = (x 0).val := rfl
    have hv2 : (shiftSite x 1 2).val = (x 2).val := rfl
    have hv3 : (shiftSite x 1 3).val = (x 3).val := rfl
    unfold combGauge
    rw [hv0, hval_succ, hv2, hv3, hb0, hb1, hb2, hb3]
    dsimp [transportAxis]
    rw [hi1]
    calc
      transportAxis U 0 (x 0).val (combBase0 M x) *
          (transportAxis U 1 (x 1).val (combBase1 x) * U (combBase2 x, 1)) *
          transportAxis U 2 (x 2).val (shiftSite (combBase2 x) 1) *
          transportAxis U 3 (x 3).val (shiftSite (combBase3 x) 1)
        = transportAxis U 0 (x 0).val (combBase0 M x) *
            transportAxis U 1 (x 1).val (combBase1 x) *
            (U (combBase2 x, 1) * transportAxis U 2 (x 2).val (shiftSite (combBase2 x) 1)) *
            transportAxis U 3 (x 3).val (shiftSite (combBase3 x) 1) := by group
      _ = transportAxis U 0 (x 0).val (combBase0 M x) *
            transportAxis U 1 (x 1).val (combBase1 x) *
            transportAxis U 2 (x 2).val (combBase2 x) *
            (U (combBase3 x, 1) * transportAxis U 3 (x 3).val (shiftSite (combBase3 x) 1)) := by
            rw [transportAxis_comm_step hflat 2 1 (x 2).val (combBase2 x), hi2]; group
      _ = transportAxis U 0 (x 0).val (combBase0 M x) *
            transportAxis U 1 (x 1).val (combBase1 x) *
            transportAxis U 2 (x 2).val (combBase2 x) *
            transportAxis U 3 (x 3).val (combBase3 x) * U (x, 1) := by
            rw [transportAxis_comm_step hflat 3 1 (x 3).val (combBase3 x), hi3]; group
  | 2 =>
    change combGauge U (shiftSite x 2) = combGauge U x * U (x, 2)
    change (shiftSite x 2 2).val = (x 2).val + 1 at hval_succ
    have hb0 : combBase0 M (shiftSite x 2) = combBase0 M x := rfl
    have hb1 : combBase1 (shiftSite x 2) = combBase1 x := by
      funext d; fin_cases d <;> simp [combBase1, shiftSite]
    have hb2 : combBase2 (shiftSite x 2) = combBase2 x := by
      funext d; fin_cases d <;> simp [combBase2, shiftSite]
    have hb3 : combBase3 (shiftSite x 2) = shiftSite (combBase3 x) 2 := by
      funext d; fin_cases d <;> simp [combBase3, shiftSite]
    have hv0 : (shiftSite x 2 0).val = (x 0).val := rfl
    have hv1 : (shiftSite x 2 1).val = (x 1).val := rfl
    have hv3 : (shiftSite x 2 3).val = (x 3).val := rfl
    unfold combGauge
    rw [hv0, hv1, hval_succ, hv3, hb0, hb1, hb2, hb3]
    dsimp [transportAxis]
    rw [hi2]
    calc
      transportAxis U 0 (x 0).val (combBase0 M x) *
          transportAxis U 1 (x 1).val (combBase1 x) *
          (transportAxis U 2 (x 2).val (combBase2 x) * U (combBase3 x, 2)) *
          transportAxis U 3 (x 3).val (shiftSite (combBase3 x) 2)
        = transportAxis U 0 (x 0).val (combBase0 M x) *
            transportAxis U 1 (x 1).val (combBase1 x) *
            transportAxis U 2 (x 2).val (combBase2 x) *
            (U (combBase3 x, 2) * transportAxis U 3 (x 3).val (shiftSite (combBase3 x) 2)) := by group
      _ = transportAxis U 0 (x 0).val (combBase0 M x) *
            transportAxis U 1 (x 1).val (combBase1 x) *
            transportAxis U 2 (x 2).val (combBase2 x) *
            transportAxis U 3 (x 3).val (combBase3 x) * U (x, 2) := by
            rw [transportAxis_comm_step hflat 3 2 (x 3).val (combBase3 x), hi3]; group
  | 3 =>
    change combGauge U (shiftSite x 3) = combGauge U x * U (x, 3)
    change (shiftSite x 3 3).val = (x 3).val + 1 at hval_succ
    have hb0 : combBase0 M (shiftSite x 3) = combBase0 M x := rfl
    have hb1 : combBase1 (shiftSite x 3) = combBase1 x := by
      funext d; fin_cases d <;> simp [combBase1, shiftSite]
    have hb2 : combBase2 (shiftSite x 3) = combBase2 x := by
      funext d; fin_cases d <;> simp [combBase2, shiftSite]
    have hb3 : combBase3 (shiftSite x 3) = combBase3 x := by
      funext d; fin_cases d <;> simp [combBase3, shiftSite]
    have hv0 : (shiftSite x 3 0).val = (x 0).val := rfl
    have hv1 : (shiftSite x 3 1).val = (x 1).val := rfl
    have hv2 : (shiftSite x 3 2).val = (x 2).val := rfl
    unfold combGauge
    rw [hv0, hv1, hv2, hval_succ, hb0, hb1, hb2, hb3]
    dsimp [transportAxis]
    rw [hi3]
    group
  | _ + 4 => omega

/-- On any zero-action configuration (`unitWilsonAction3 U = 0`) with `M ≥ 8`, the contractible
box loop `witnessLoop M` has trivial holonomy trace `wilsonLoopReal (witnessLoop M) U = 1`. -/
theorem wilsonLoopReal_witnessLoop_eq_one_of_zero_action {M : ℕ} [NeZero M] (hM : 8 ≤ M)
    {U : GaugeConfig3 M} (hS : unitWilsonAction3 U = 0) :
    wilsonLoopReal (witnessLoop M) U = 1 := by
  have hclosed : IsClosedLoop (witnessLoop M) := (isSimpleClosedLoop_witnessLoop hM).1
  rw [← wilsonLoopReal_gaugeTransform3 hclosed (combGauge U) U]
  have hflat := flat_comm_of_unitWilsonAction3_eq_zero hS
  have hlink1 : ∀ {ea : BoxAddr}, isValidLinkAddr ea = true →
      gaugeTransform3 (combGauge U) U (embedBoxLink M ea) = 1 := by
    intro ea hea
    rcases isValidLinkAddr_bounds hea with ⟨h0, h1, h2, h3, hs, hcs⟩
    let e := embedBoxLink M ea
    have hbound : (e.1 e.2).val + 1 < M := by
      dsimp [e, embedBoxLink, embedBoxSite]
      have hs4 : ea.s = 0 ∨ ea.s = 1 ∨ ea.s = 2 ∨ ea.s = 3 := by omega
      rcases hs4 with hse | hse | hse | hse <;>
      · rw [hse] at hcs ⊢
        simp only [boxMaxNat, BoxAddr.coord] at hcs ⊢
        rw [ZMod.val_natCast_of_lt (by omega)]
        omega
    unfold gaugeTransform3
    change combGauge U e.1 * U e * (combGauge U (shiftSite e.1 e.2))⁻¹ = 1
    rw [combGauge_shiftSite_of_flat hflat e.1 e.2 hbound]
    group
  have hval_loop : ∀ st ∈ witnessLoopBoxIds, isValidLinkAddr st.1 = true := by
    have hc := cert_witnessLoopBox_simple
    unfold checkSimpleClosedBoxLoop at hc
    cases hγ : witnessLoopBoxIds with
    | nil => rw [hγ] at hc; cases hc
    | cons st0 tl =>
      rw [hγ] at hc
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      exact hc.1.1.1
  have hhol1 : loopHolonomy (gaugeTransform3 (combGauge U) U) (witnessLoop M) = 1 := by
    unfold loopHolonomy witnessLoop
    rw [List.map_map]
    have hones : ∀ st ∈ witnessLoopBoxIds,
        stepHolonomy (gaugeTransform3 (combGauge U) U) (embedBoxStep M st) = 1 := by
      intro st hst
      rcases st with ⟨ea, b⟩
      have h1 := hlink1 (hval_loop (ea, b) hst)
      cases b <;> simp [stepHolonomy, embedBoxStep, h1]
    have hprod1 : ∀ (sts : List BoxStep),
        (∀ st ∈ sts, stepHolonomy (gaugeTransform3 (combGauge U) U) (embedBoxStep M st) = 1) →
        (sts.map (stepHolonomy (gaugeTransform3 (combGauge U) U) ∘ embedBoxStep M)).prod = 1 := by
      intro sts; induction sts with
      | nil => simp
      | cons hd tl ih =>
        intro hall
        simp [hall hd List.mem_cons_self, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    exact hprod1 witnessLoopBoxIds hones
  unfold wilsonLoopReal
  rw [hhol1]
  have htr3 : ((1 : SU3).1.trace).re = 3 := by
    change ((1 : Matrix (Fin 3) (Fin 3) ℂ).trace).re = 3
    simp [Matrix.trace]
  rw [htr3]
  norm_num

/-- **Weak-Coupling Limit Theorem (`β → +∞`)**:
For all `M ≥ 8`, `lim_{β → +∞} ⟨(1 / 3) Re Tr(U_γ)⟩_{3, M, β} = 1`. -/
theorem tendsto_wilsonExpectation3_witnessLoop_atTop {M : ℕ} [NeZero M] (hM : 8 ≤ M) :
    Tendsto (fun β : ℝ => wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)))
      atTop (𝓝 1) := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  set f : GaugeConfig3 M → ℝ := wilsonLoopReal (witnessLoop M)
  have hf_cont : Continuous f := continuous_wilsonLoopReal (witnessLoop M)
  rw [Metric.tendsto_atTop]
  intro ε hε_pos
  have h1_sub_nn : ∀ U : GaugeConfig3 M, 0 ≤ 1 - f U := fun U => by
    have := (le_abs_self (f U)).trans (abs_wilsonLoopReal_le_one (witnessLoop M) U)
    linarith
  have h1_sub_le2 : ∀ U : GaugeConfig3 M, 1 - f U ≤ 2 := fun U => by
    have := (neg_le_abs (f U)).trans (abs_wilsonLoopReal_le_one (witnessLoop M) U)
    linarith
  have hexp_diff : ∀ β : ℝ,
      1 - wilsonExpectation3 M β f = wilsonExpectation3 M β (fun U => 1 - f U) := by
    intro β
    have hpt : (fun U : GaugeConfig3 M => 1 - f U) = fun U => (1 : ℝ) + (-1 : ℝ) * f U := by
      funext U; ring
    have hadd := wilsonExpectation3_add M β
      (F := fun _ : GaugeConfig3 M => (1 : ℝ))
      (G := fun U : GaugeConfig3 M => (-1 : ℝ) * f U)
      continuous_const (continuous_const.mul hf_cont)
    rw [hpt, hadd, wilsonExpectation3_const, wilsonExpectation3_const_mul]
    ring
  have hexp_diff_nn : ∀ β : ℝ, 0 ≤ 1 - wilsonExpectation3 M β f := by
    intro β
    rw [hexp_diff β]
    unfold wilsonExpectation3
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (h1_sub_nn U) (le_of_lt (boltzmannWeight3_pos β U)))
      (le_of_lt (partitionFunction3_pos M β))
  let B : Set (GaugeConfig3 M) := { U | ε / 2 ≤ 1 - f U }
  have hB_closed : IsClosed B := isClosed_le continuous_const (continuous_const.sub hf_cont)
  have hB_compact : IsCompact B := hB_closed.isCompact
  by_cases hB_ne : B.Nonempty
  · obtain ⟨U_min, hU_min_mem, hU_min_le⟩ :=
      hB_compact.exists_isMinOn hB_ne continuous_unitWilsonAction3.continuousOn
    set δ : ℝ := unitWilsonAction3 U_min
    have hδ_pos : 0 < δ := by
      have hnn : 0 ≤ δ := unitWilsonAction3_nonneg U_min
      have hne0 : δ ≠ 0 := by
        intro h0
        have hf1 := wilsonLoopReal_witnessLoop_eq_one_of_zero_action hM h0
        have hmem : ε / 2 ≤ 1 - f U_min := hU_min_mem
        dsimp [f] at hf1 hmem
        linarith
      exact lt_of_le_of_ne hnn hne0.symm
    have hB_ge_δ : ∀ U ∈ B, δ ≤ unitWilsonAction3 U := fun U hU => hU_min_le hU
    -- Open vacuum neighborhood `V = { U | unitWilsonAction3 U < δ / 2 }`
    let V : Set (GaugeConfig3 M) := { U | unitWilsonAction3 U < δ / 2 }
    have hV_open : IsOpen V := isOpen_lt continuous_unitWilsonAction3 continuous_const
    have hvac_action : unitWilsonAction3 (1 : GaugeConfig3 M) = 0 := by
      unfold unitWilsonAction3
      refine Finset.sum_eq_zero fun p _ => ?_
      have hhol1 : plaquetteHolonomy (1 : GaugeConfig3 M) p = 1 := by
        unfold plaquetteHolonomy; simp
      unfold plaquetteRealTrace
      rw [hhol1]
      have htr3 : ((1 : SU3).1.trace).re = 3 := by
        change ((1 : Matrix (Fin 3) (Fin 3) ℂ).trace).re = 3
        simp [Matrix.trace]
      rw [htr3]; norm_num
    have hV_ne : V.Nonempty := ⟨1, by show unitWilsonAction3 1 < δ / 2; rw [hvac_action]; linarith⟩
    have hV_meas_ne : (configHaar3 M) V ≠ 0 := hV_open.measure_ne_zero (configHaar3 M) hV_ne
    set p₀ : ℝ := (configHaar3 M).real V
    have hp₀_pos : 0 < p₀ := by
      dsimp [p₀, Measure.real]
      exact ENNReal.toReal_pos hV_meas_ne (measure_ne_top _ _)
    -- Lower bound on `partitionFunction3 M β` for `β ≥ 0`
    have hZ_lower : ∀ β : ℝ, 0 ≤ β →
        p₀ * Real.exp (-(β * (δ / 2))) ≤ partitionFunction3 M β := by
      intro β hβ_nn
      unfold partitionFunction3
      have hsub_ind : ∀ U : GaugeConfig3 M,
          V.indicator (fun _ => Real.exp (-(β * (δ / 2)))) U ≤ boltzmannWeight3 β U := by
        intro U
        by_cases hU : U ∈ V
        · rw [Set.indicator_of_mem hU]
          unfold boltzmannWeight3 wilsonAction3
          apply Real.exp_le_exp.mpr
          have hlt : unitWilsonAction3 U < δ / 2 := hU
          nlinarith
        · rw [Set.indicator_of_notMem hU]
          exact le_of_lt (boltzmannWeight3_pos β U)
      have hint_ind : Integrable (V.indicator (fun _ => Real.exp (-(β * (δ / 2)))))
          (configHaar3 M) :=
        (integrable_const _).indicator hV_open.measurableSet
      have hint_bw : Integrable (boltzmannWeight3 β) (configHaar3 M) :=
        (continuous_boltzmannWeight3 β).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc
        p₀ * Real.exp (-(β * (δ / 2)))
            = ∫ U : GaugeConfig3 M,
                V.indicator (fun _ => Real.exp (-(β * (δ / 2)))) U ∂(configHaar3 M) := by
              rw [integral_indicator hV_open.measurableSet, setIntegral_const, smul_eq_mul]
        _ ≤ ∫ U : GaugeConfig3 M, boltzmannWeight3 β U ∂(configHaar3 M) :=
              integral_mono hint_ind hint_bw hsub_ind
    -- Upper bound on `∫ (1 - f U) * boltzmannWeight3 β U` for `β ≥ 0`
    have hnum_upper : ∀ β : ℝ, 0 ≤ β →
        (∫ U : GaugeConfig3 M, (1 - f U) * boltzmannWeight3 β U ∂(configHaar3 M)) ≤
          (ε / 2) * partitionFunction3 M β + 2 * Real.exp (-(β * δ)) := by
      intro β hβ_nn
      have hpt_le : ∀ U : GaugeConfig3 M,
          (1 - f U) * boltzmannWeight3 β U ≤
            (ε / 2) * boltzmannWeight3 β U + 2 * Real.exp (-(β * δ)) := by
        intro U
        by_cases hUB : U ∈ B
        · have hSδ : δ ≤ unitWilsonAction3 U := hB_ge_δ U hUB
          have hbw_le : boltzmannWeight3 β U ≤ Real.exp (-(β * δ)) := by
            unfold boltzmannWeight3 wilsonAction3
            apply Real.exp_le_exp.mpr; nlinarith
          have h1 : (1 - f U) * boltzmannWeight3 β U ≤ 2 * Real.exp (-(β * δ)) :=
            mul_le_mul (h1_sub_le2 U) hbw_le (le_of_lt (boltzmannWeight3_pos β U)) (by norm_num)
          have h2 : 0 ≤ (ε / 2) * boltzmannWeight3 β U :=
            mul_nonneg (by linarith) (le_of_lt (boltzmannWeight3_pos β U))
          linarith
        · have hlt : 1 - f U < ε / 2 := not_le.mp hUB
          have h1 : (1 - f U) * boltzmannWeight3 β U ≤ (ε / 2) * boltzmannWeight3 β U :=
            mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt (boltzmannWeight3_pos β U))
          have h2 : 0 ≤ 2 * Real.exp (-(β * δ)) := by positivity
          linarith
      have hint1 : Integrable (fun U => (1 - f U) * boltzmannWeight3 β U) (configHaar3 M) :=
        ((continuous_const.sub hf_cont).mul (continuous_boltzmannWeight3 β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun U => (ε / 2) * boltzmannWeight3 β U + 2 * Real.exp (-(β * δ)))
          (configHaar3 M) :=
        ((continuous_const.mul (continuous_boltzmannWeight3 β)).add continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc
        (∫ U : GaugeConfig3 M, (1 - f U) * boltzmannWeight3 β U ∂(configHaar3 M))
            ≤ ∫ U : GaugeConfig3 M,
                ((ε / 2) * boltzmannWeight3 β U + 2 * Real.exp (-(β * δ))) ∂(configHaar3 M) :=
              integral_mono hint1 hint2 hpt_le
        _ = (ε / 2) * partitionFunction3 M β + 2 * Real.exp (-(β * δ)) := by
              have hadd := integral_add
                (μ := configHaar3 M)
                (f := fun U : GaugeConfig3 M => (ε / 2) * boltzmannWeight3 β U)
                (g := fun _ : GaugeConfig3 M => 2 * Real.exp (-(β * δ)))
                ((continuous_const.mul (continuous_boltzmannWeight3 β)).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const _)
              rw [hadd, integral_const_mul]
              simp [partitionFunction3, Measure.real, measure_univ]
    -- Choose threshold `β_thresh ≥ 0` so `(2 / p₀) * Real.exp (-(β * (δ / 2))) < ε / 2`
    set β_thresh : ℝ := max 1 ((2 / δ) * (Real.log (4 / (p₀ * ε)) + 1))
    refine ⟨β_thresh, fun β hβ_ge => ?_⟩
    have hβ_nn : 0 ≤ β := le_trans (le_trans zero_le_one (le_max_left _ _)) hβ_ge
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (hexp_diff_nn β), hexp_diff β]
    unfold wilsonExpectation3
    have hZ_pos : 0 < partitionFunction3 M β := partitionFunction3_pos M β
    have hquot_le :
        (∫ U : GaugeConfig3 M, (1 - f U) * boltzmannWeight3 β U ∂(configHaar3 M)) /
          partitionFunction3 M β ≤
        ε / 2 + (2 / p₀) * Real.exp (-(β * (δ / 2))) := by
      have h1 := (div_le_div_iff_of_pos_right hZ_pos).mpr (hnum_upper β hβ_nn)
      rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hZ_pos)] at h1
      have hlow_pos : 0 < p₀ * Real.exp (-(β * (δ / 2))) :=
        mul_pos hp₀_pos (Real.exp_pos _)
      have h2 : 2 * Real.exp (-(β * δ)) / partitionFunction3 M β ≤
          2 * Real.exp (-(β * δ)) / (p₀ * Real.exp (-(β * (δ / 2)))) :=
        div_le_div_of_nonneg_left (by positivity) hlow_pos (hZ_lower β hβ_nn)
      have h3 : 2 * Real.exp (-(β * δ)) / (p₀ * Real.exp (-(β * (δ / 2)))) =
          (2 / p₀) * Real.exp (-(β * (δ / 2))) := by
        have hexp_split : Real.exp (-(β * δ)) =
            Real.exp (-(β * (δ / 2))) * Real.exp (-(β * (δ / 2))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split]
        have he_ne : Real.exp (-(β * (δ / 2))) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have hp_ne : p₀ ≠ 0 := ne_of_gt hp₀_pos
        field_simp [he_ne, hp_ne]
      linarith
    have htail_lt : (2 / p₀) * Real.exp (-(β * (δ / 2))) < ε / 2 := by
      have hβ_log : (2 / δ) * (Real.log (4 / (p₀ * ε)) + 1) ≤ β :=
        le_trans (le_max_right _ _) hβ_ge
      have hmul_δ : Real.log (4 / (p₀ * ε)) + 1 ≤ β * (δ / 2) := by
        have h1 := mul_le_mul_of_nonneg_right hβ_log (by linarith : 0 ≤ δ / 2)
        have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
        have hsimp : (2 / δ) * (Real.log (4 / (p₀ * ε)) + 1) * (δ / 2) =
            Real.log (4 / (p₀ * ε)) + 1 := by field_simp [hδ_ne]
        linarith
      have hneg_lt : -(β * (δ / 2)) < -Real.log (4 / (p₀ * ε)) := by linarith
      have hexp_lt : Real.exp (-(β * (δ / 2))) < (p₀ * ε) / 4 := by
        have hpos_arg : 0 < 4 / (p₀ * ε) := div_pos (by norm_num) (mul_pos hp₀_pos hε_pos)
        calc
          Real.exp (-(β * (δ / 2))) < Real.exp (-Real.log (4 / (p₀ * ε))) :=
              Real.exp_lt_exp.mpr hneg_lt
          _ = (Real.exp (Real.log (4 / (p₀ * ε))))⁻¹ := Real.exp_neg _
          _ = (4 / (p₀ * ε))⁻¹ := by rw [Real.exp_log hpos_arg]
          _ = (p₀ * ε) / 4 := by field_simp [ne_of_gt hp₀_pos, ne_of_gt hε_pos]
      have h1 := mul_lt_mul_of_pos_left hexp_lt (div_pos (by norm_num : (0 : ℝ) < 2) hp₀_pos)
      have heq : (2 / p₀) * ((p₀ * ε) / 4) = ε / 2 := by
        field_simp [ne_of_gt hp₀_pos]; ring
      rwa [heq] at h1
    linarith
  · -- `B` is empty: `1 - f U < ε / 2` everywhere
    refine ⟨0, fun β _ => ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (hexp_diff_nn β), hexp_diff β]
    unfold wilsonExpectation3
    have hZ_pos : 0 < partitionFunction3 M β := partitionFunction3_pos M β
    have hle : (∫ U : GaugeConfig3 M, (1 - f U) * boltzmannWeight3 β U ∂(configHaar3 M)) ≤
        (ε / 2) * partitionFunction3 M β := by
      unfold partitionFunction3
      rw [← integral_const_mul]
      refine integral_mono
        (((continuous_const.sub hf_cont).mul (continuous_boltzmannWeight3 β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul (continuous_boltzmannWeight3 β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => ?_
      have hnotB : U ∉ B := fun hU => hB_ne ⟨U, hU⟩
      have hlt : 1 - f U < ε / 2 := not_le.mp hnotB
      exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt (boltzmannWeight3_pos β U))
    have hdiv_le : (∫ U : GaugeConfig3 M, (1 - f U) * boltzmannWeight3 β U ∂(configHaar3 M)) /
        partitionFunction3 M β ≤ ε / 2 := by
      have h1 := (div_le_div_iff_of_pos_right hZ_pos).mpr hle
      rwa [mul_div_cancel_right₀ _ (ne_of_gt hZ_pos)] at h1
    linarith

/-! ## Section 4: Unconditional Main Theorem — 4D `SU(3)` Griffiths I & II Disproof and Sign Reversal -/

/-- **Main Theorem (`su3_4d_griffiths_disproof_and_sign_reversal`)**:
On every 4D periodic hypercubic lattice `(ℤ / M ℤ)⁴` of linear extent `M ≥ 63`, the 62-link witness
loop `γ = witnessLoop M` in 4D `SU(3)` Wilson lattice Yang–Mills theory satisfies:

1. `γ` is a non-self-intersecting simple closed lattice loop whose fundamental real Wilson loop
   observable `u(U_γ) = (1 / 3) Re Tr(U_γ)` is invariant under all local `SU(3)` gauge
   transformations;
2. **Disproof of Non-Abelian Griffiths' First and Second Inequalities**: there exists `β₀ > 0` such
   that for all `β ∈ (0, β₀)`,
   - `⟨u(U_γ)⟩_{3, M, β} < 0` (violating Griffiths' first inequality),
   - `(d / dβ) ⟨u(U_γ)⟩_{3, M, β} < 0` (violating coupling monotonicity), and
   - there exists an elementary plaquette `Q : Plaquette4D M` with
     `Cov_{3, M, β}(u(U_γ), u(U_Q)) < 0` (violating Griffiths' second inequality);
3. **Weak-Coupling Limit**: `lim_{β → +∞} ⟨u(U_γ)⟩_{3, M, β} = 1`;
4. **Mandatory Finite-Coupling Zero-Crossing**: there exists `β_* > 0` such that
   `⟨u(U_γ)⟩_{3, M, β_*} = 0`. -/
theorem su3_4d_griffiths_disproof_and_sign_reversal {M : ℕ} [NeZero M] (hM : 63 ≤ M) :
    IsSimpleClosedLoop (witnessLoop M) ∧
    (∀ (g : Site4D M → SU3) (U : GaugeConfig3 M),
      wilsonLoopReal (witnessLoop M) (gaugeTransform3 g U) =
        wilsonLoopReal (witnessLoop M) U) ∧
    (∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, 0 < β → β < β₀ →
        wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) < 0 ∧
        deriv (fun b : ℝ => wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β < 0 ∧
        ∃ Q : Plaquette4D M,
          wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U Q) < 0) ∧
    Tendsto (fun β : ℝ => wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)))
      atTop (𝓝 1) ∧
    (∃ β_star : ℝ, 0 < β_star ∧
      wilsonExpectation3 M β_star (wilsonLoopReal (witnessLoop M)) = 0) := by
  have hM8 : 8 ≤ M := by omega
  have hsimple : IsSimpleClosedLoop (witnessLoop M) := isSimpleClosedLoop_witnessLoop hM8
  have hgauge : ∀ (g : Site4D M → SU3) (U : GaugeConfig3 M),
      wilsonLoopReal (witnessLoop M) (gaugeTransform3 g U) =
        wilsonLoopReal (witnessLoop M) U :=
    fun g U => wilsonLoopReal_gaugeTransform3 hsimple.1 g U
  obtain ⟨β₀, hβ₀_pos, hstrong⟩ := strong_coupling_griffiths_disproof hM
  have htend : Tendsto
      (fun β : ℝ => wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M))) atTop (𝓝 1) :=
    tendsto_wilsonExpectation3_witnessLoop_atTop hM8
  -- Intermediate Value Theorem between `β₁ = β₀ / 2` (`W_M(β₁) < 0`) and large `β₂ > β₁` (`W_M(β₂) > 0`)
  have hex_zero : ∃ β_star : ℝ, 0 < β_star ∧
      wilsonExpectation3 M β_star (wilsonLoopReal (witnessLoop M)) = 0 := by
    set W : ℝ → ℝ := fun β => wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M))
    have hW_cont : Continuous W :=
      Differentiable.continuous fun β =>
        (hasDerivAt_wilsonExpectation3 M (continuous_wilsonLoopReal (witnessLoop M)) β).differentiableAt
    let β₁ : ℝ := β₀ / 2
    have hβ₁_pos : 0 < β₁ := by dsimp [β₁]; linarith
    have hW₁_neg : W β₁ < 0 := (hstrong β₁ hβ₁_pos (by dsimp [β₁]; linarith)).1
    obtain ⟨B_top, hB_top⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
    let β₂ : ℝ := max β₁ B_top + 1
    have hβ₁_le_β₂ : β₁ ≤ β₂ := by dsimp [β₂]; linarith [le_max_left β₁ B_top]
    have hW₂_pos : 0 < W β₂ := by
      have hd := hB_top β₂ (by dsimp [β₂]; linarith [le_max_right β₁ B_top])
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (W β₁) (W β₂) := ⟨le_of_lt hW₁_neg, le_of_lt hW₂_pos⟩
    obtain ⟨β_star, hβ_star_mem, hW_zero⟩ :=
      intermediate_value_Icc hβ₁_le_β₂ hW_cont.continuousOn h0_mem
    exact ⟨β_star, lt_of_lt_of_le hβ₁_pos hβ_star_mem.1, hW_zero⟩
  exact ⟨hsimple, hgauge, ⟨β₀, hβ₀_pos, hstrong⟩, htend, hex_zero⟩

end TruthMines.YangMills4DSU3Griffiths
