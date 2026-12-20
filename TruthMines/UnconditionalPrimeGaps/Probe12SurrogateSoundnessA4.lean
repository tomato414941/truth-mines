import Lean
import TruthMines.UnconditionalPrimeGaps.Probe12SurrogateSoundnessA3

/-!
# Soundness Part A: Chebyshev Coefficient Bound & Factorial-Pre-Multiplied `BSMonomFastCtx`
-/

set_option autoImplicit false
set_option linter.auxLemma false

namespace TruthMines.UnconditionalPrimeGaps

partial def zetaTopLets (e0 : Lean.Expr) : Lean.Expr :=
  match e0.consumeMData with
  | .letE _ _ v b _ => zetaTopLets (b.instantiate1 v)
  | .app f a =>
      let f' := zetaTopLets f
      match f'.consumeMData with
      | .lam _ _ b _ => zetaTopLets (b.instantiate1 a)
      | _ => .app f' a
  | e => e

private partial def unpackProdLeaves (e0 : Lean.Expr) : Array Lean.Expr :=
  let e := e0.consumeMData
  let args := e.getAppArgs
  if e.isAppOfArity ``Prod.mk 4 then
    #[args[2]!] ++ unpackProdLeaves args[3]!
  else if e.isAppOfArity ``BSMonomFastCtx.mk 8 then
    args
  else
    #[e]

open MeasureTheory Set

noncomputable section

attribute [local irreducible] bsMixSeed bsNextSalt bsAccumPacked bsFastPow2 bsP2_44 bsP2_64 bsP2_88 bsP2_89 bsP2_112 bsP2_208

/-! ## Section 4D: Chebyshev Coefficient Bound & Factorial-Pre-Multiplied `BSMonomFastCtx` -/

/-! ### Chebyshev Orthogonality Coefficient Bound (`|c_k| ≤ 2 * sup_{[-1, 1]} |P|`) -/

lemma chebT_cos (m : ℕ) (θ : ℝ) : chebT m (Real.cos θ) = Real.cos ((m : ℝ) * θ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases m with _ | _ | m'
      · simp [chebT]
      · simp [chebT]
      · have hrec : chebT (m' + 2) (Real.cos θ) =
            2 * Real.cos θ * chebT (m' + 1) (Real.cos θ) - chebT m' (Real.cos θ) := rfl
        rw [hrec, ih (m' + 1) (by omega), ih m' (by omega)]
        have hadd := Real.cos_add (((m' + 1 : ℕ) : ℝ) * θ) θ
        have hsub := Real.cos_sub (((m' + 1 : ℕ) : ℝ) * θ) θ
        have hp1 : (((m' + 1 : ℕ) : ℝ) * θ) + θ = (((m' + 2 : ℕ) : ℝ) * θ) := by push_cast; ring
        have hm1 : (((m' + 1 : ℕ) : ℝ) * θ) - θ = ((m' : ℝ) * θ) := by push_cast; ring
        rw [hp1] at hadd; rw [hm1] at hsub
        linarith

private lemma integral_cos_nat_mul_pi {n : ℕ} (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => Real.sin ((n : ℝ) * t) / (n : ℝ))
        (Real.cos ((n : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
    have h2 := (Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ h1
    have h3 := h2.div_const (n : ℝ)
    have hsimp : (Real.cos ((n : ℝ) * θ) * (n : ℝ)) / (n : ℝ) = Real.cos ((n : ℝ) * θ) :=
      mul_div_cancel_right₀ _ hnR
    rwa [hsimp] at h3
  have hint : IntervalIntegrable (fun θ : ℝ => Real.cos ((n : ℝ) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin_pi : Real.sin ((n : ℝ) * Real.pi) = 0 := by
    have : ((n : ℝ) * Real.pi) = ((n : ℤ) : ℝ) * Real.pi := by simp
    rw [this]; exact Real.sin_int_mul_pi n
  simp [hsin_pi]

private lemma cos_nat_mul_cos_nat (m k : ℕ) (θ : ℝ) :
    Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      (Real.cos (((m + k : ℕ) : ℝ) * θ) + Real.cos (((natDist m k : ℕ) : ℝ) * θ)) / 2 := by
  have hadd := Real.cos_add ((m : ℝ) * θ) ((k : ℝ) * θ)
  have hsub := Real.cos_sub ((m : ℝ) * θ) ((k : ℝ) * θ)
  have hp : (m : ℝ) * θ + (k : ℝ) * θ = ((m + k : ℕ) : ℝ) * θ := by push_cast; ring
  have hd : Real.cos ((m : ℝ) * θ - (k : ℝ) * θ) = Real.cos (((natDist m k : ℕ) : ℝ) * θ) := by
    by_cases hle : k ≤ m
    · have hnd : natDist m k = m - k := by unfold natDist; omega
      rw [hnd, Nat.cast_sub hle]; congr 1; ring
    · have hlt : m < k := by omega
      have hnd : natDist m k = k - m := by unfold natDist; omega
      rw [hnd, Nat.cast_sub hlt.le]
      have : ((k : ℝ) - (m : ℝ)) * θ = -((m : ℝ) * θ - (k : ℝ) * θ) := by ring
      rw [this, Real.cos_neg]
  rw [hp] at hadd; rw [hd] at hsub
  linarith

private lemma integral_chebT_cos_mul (m k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, chebT m (Real.cos θ) * Real.cos ((k : ℝ) * θ) =
      if m = k then (if k = 0 then Real.pi else Real.pi / 2) else 0 := by
  have hrew : (fun θ : ℝ => chebT m (Real.cos θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ : ℝ =>
        (1 / 2 : ℝ) * Real.cos (((m + k : ℕ) : ℝ) * θ) +
        (1 / 2 : ℝ) * Real.cos (((natDist m k : ℕ) : ℝ) * θ) := by
    ext θ; rw [chebT_cos, cos_nat_mul_cos_nat]; ring
  rw [hrew]
  have hi1 : IntervalIntegrable (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos (((m + k : ℕ) : ℝ) * θ))
      volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos (((natDist m k : ℕ) : ℝ) * θ))
      volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  by_cases hmk : m = k
  · subst hmk
    have hd0 : natDist m m = 0 := by unfold natDist; simp
    rw [hd0]
    by_cases hm0 : m = 0
    · subst hm0
      simp [intervalIntegral.integral_const]; ring
    · simp only [↓reduceIte, hm0]
      rw [integral_cos_nat_mul_pi (by omega : m + m ≠ 0)]
      simp [intervalIntegral.integral_const]; ring
  · simp only [hmk, ↓reduceIte]
    have hne_sum : m + k ≠ 0 := by omega
    have hne_dist : natDist m k ≠ 0 := by unfold natDist; omega
    rw [integral_cos_nat_mul_pi hne_sum, integral_cos_nat_mul_pi hne_dist]; ring

theorem abs_getD_le_two_mul_sup_evalChebZ (zs : List ℤ) {M : ℝ} (hM : 0 ≤ M)
    (hsup : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → |evalChebZ zs z| ≤ M) (k : ℕ) :
    |(zs.getD k 0 : ℝ)| ≤ 2 * M := by
  set L := max zs.length (k + 1)
  have hI_val : (∫ θ in (0 : ℝ)..Real.pi, evalChebZ zs (Real.cos θ) * Real.cos ((k : ℝ) * θ)) =
      (if k = 0 then Real.pi else Real.pi / 2) * (zs.getD k 0 : ℝ) := by
    have hrew : (fun θ : ℝ => evalChebZ zs (Real.cos θ) * Real.cos ((k : ℝ) * θ)) =
        fun θ : ℝ => ∑ m ∈ Finset.range L,
          ((zs.getD m 0 : ℝ) * (chebT m (Real.cos θ) * Real.cos ((k : ℝ) * θ))) := by
      ext θ
      rw [evalChebZ_sum_range L zs (Real.cos θ) (Nat.le_max_left _ _), Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
    rw [hrew, intervalIntegral.integral_finset_sum]
    · trans ∑ m ∈ Finset.range L,
          (zs.getD m 0 : ℝ) * (if m = k then (if k = 0 then Real.pi else Real.pi / 2) else 0)
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_chebT_cos_mul]
      · have hk_mem : k ∈ Finset.range L := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro m _ hmk; simp [hmk]
        · intro hnot; exact absurd hk_mem hnot
    · intro m _
      exact (continuous_const.mul ((continuous_chebT m).comp Real.continuous_cos |>.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hI_bound : |∫ θ in (0 : ℝ)..Real.pi, evalChebZ zs (Real.cos θ) * Real.cos ((k : ℝ) * θ)| ≤
      Real.pi * M := by
    have hcont : Continuous (fun θ : ℝ => evalChebZ zs (Real.cos θ) * Real.cos ((k : ℝ) * θ)) :=
      ((continuous_evalChebAux 0 zs).comp Real.continuous_cos).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    calc |∫ θ in (0 : ℝ)..Real.pi, evalChebZ zs (Real.cos θ) * Real.cos ((k : ℝ) * θ)|
        ≤ ∫ θ in (0 : ℝ)..Real.pi, |evalChebZ zs (Real.cos θ) * Real.cos ((k : ℝ) * θ)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..Real.pi, M := by
          refine intervalIntegral.integral_mono_on Real.pi_pos.le
            (hcont.abs.intervalIntegrable _ _) intervalIntegrable_const (fun θ _ => ?_)
          rw [abs_mul]
          calc |evalChebZ zs (Real.cos θ)| * |Real.cos ((k : ℝ) * θ)|
              ≤ M * 1 := mul_le_mul
                  (hsup (Real.cos θ) (Real.neg_one_le_cos θ) (Real.cos_le_one θ))
                  (Real.abs_cos_le_one _) (abs_nonneg _) hM
            _ = M := mul_one M
      _ = Real.pi * M := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hI_val, abs_mul] at hI_bound
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hwt : Real.pi / 2 ≤ |if k = 0 then Real.pi else Real.pi / 2| := by
    split_ifs <;> rw [abs_of_pos (by positivity)] <;> linarith
  have hmul : (Real.pi / 2) * |(zs.getD k 0 : ℝ)| ≤ Real.pi * M :=
    (mul_le_mul_of_nonneg_right hwt (abs_nonneg _)).trans hI_bound
  nlinarith

private lemma chebL1Nat_take_le_of_coeff_bound (zs : List ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hcoeff : ∀ k : ℕ, |(zs.getD k 0 : ℝ)| ≤ C) (n : ℕ) :
    (chebL1Nat (zs.take n) : ℝ) ≤ (n : ℝ) * C := by
  have haux : ∀ (m : ℕ) (xs : List ℤ),
      (∀ k : ℕ, |(xs.getD k 0 : ℝ)| ≤ C) →
      (chebL1Nat (xs.take m) : ℝ) ≤ (m : ℝ) * C := by
    intro m; induction m with
    | zero => intro xs _; simp [chebL1Nat]
    | succ m' ih =>
        intro xs hxs
        cases xs with
        | nil => simp [chebL1Nat]; positivity
        | cons x xt =>
            simp only [List.take, chebL1Nat, Nat.cast_add, Nat.cast_one]
            have hx0 : |(x : ℝ)| ≤ C := hxs 0
            have hna : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by
              rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
            rw [hna, add_mul, one_mul, add_comm ((m' : ℝ) * C) C]
            exact add_le_add hx0 (ih xt (fun k => hxs (k + 1)))
  exact haux n zs hcoeff

theorem bsL1_take_le_of_tubeZ {S : ℕ} {t : List BSInt × Nat} {g : ℝ → ℝ}
    (hg : InBSTubeZ S t g) {B : ℝ} (hB : 0 ≤ B)
    (hsup : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → |g z| ≤ B) (n : ℕ) :
    (bsL1 (t.1.take n) : ℝ) ≤ 2 * (n : ℝ) * ((2 : ℝ) ^ S * B + (t.2 : ℝ)) := by
  set M : ℝ := (2 : ℝ) ^ S * B + (t.2 : ℝ)
  have hM0 : 0 ≤ M := by positivity
  have hpoly_sup : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → |evalChebZ (t.1.map toIntBS) z| ≤ M := by
    intro z hz1 hz2
    have hpt := hg.2 z hz1 hz2
    have hgz := hsup z hz1 hz2
    have hscaled : |((2 : ℝ)⁻¹ ^ S) * evalChebZ (t.1.map toIntBS) z| ≤
        B + (t.2 : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
      have : ((2 : ℝ)⁻¹ ^ S) * evalChebZ (t.1.map toIntBS) z =
          g z - (g z - ((2 : ℝ)⁻¹ ^ S) * evalChebZ (t.1.map toIntBS) z) := by ring
      conv_lhs => rw [this]
      exact (abs_sub _ _).trans (add_le_add hgz hpt)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S)] at hscaled
    have hmul := mul_le_mul_of_nonneg_left hscaled (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S)
    have hcancel : ((2 : ℝ) ^ S) * ((2 : ℝ)⁻¹ ^ S) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have hlhs : ((2 : ℝ) ^ S) * (((2 : ℝ)⁻¹ ^ S) * |evalChebZ (t.1.map toIntBS) z|) =
        |evalChebZ (t.1.map toIntBS) z| := by
      rw [← mul_assoc, hcancel, one_mul]
    have hrhs : ((2 : ℝ) ^ S) * (B + (t.2 : ℝ) * ((2 : ℝ)⁻¹ ^ S)) = M := by
      dsimp [M]; calc ((2 : ℝ) ^ S) * (B + (t.2 : ℝ) * ((2 : ℝ)⁻¹ ^ S))
          = (2 : ℝ) ^ S * B + (t.2 : ℝ) * (((2 : ℝ) ^ S) * ((2 : ℝ)⁻¹ ^ S)) := by ring
        _ = (2 : ℝ) ^ S * B + (t.2 : ℝ) := by rw [hcancel, mul_one]
    rwa [hlhs, hrhs] at hmul
  rw [bsL1_eq, List.map_take]
  have h1 := chebL1Nat_take_le_of_coeff_bound (t.1.map toIntBS) (by positivity : 0 ≤ 2 * M)
    (abs_getD_le_two_mul_sup_evalChebZ (t.1.map toIntBS) hM0 hpoly_sup) n
  linarith

/-! ### Beta Integral, `T_r(2u - 1)` Monomial Basis & `2^{2 mMax} u^m` Chebyshev Basis -/

lemma beta_integral_unit (b : ℕ) :
    ∀ (a : ℕ) (w : ℝ),
      (((a + b + 1).factorial : ℝ)) * (∫ s in (0 : ℝ)..w, s ^ a * (w - s) ^ b) =
        ((a.factorial * b.factorial : ℕ) : ℝ) * w ^ (a + b + 1) := by
  induction b with
  | zero =>
      intro a w
      simp only [Nat.add_zero, pow_zero, mul_one, Nat.factorial_zero, integral_pow,
        zero_pow (Nat.succ_ne_zero a), sub_zero]
      rw [Nat.factorial_succ]
      push_cast
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      field_simp [ha1]
  | succ b ih_b =>
      intro a w
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) w,
          HasDerivAt (fun t : ℝ => t ^ (a + 1) * (w - t) ^ (b + 1))
            (((a + 1 : ℕ) : ℝ) * (s ^ a * (w - s) ^ (b + 1)) -
             ((b + 1 : ℕ) : ℝ) * (s ^ (a + 1) * (w - s) ^ b)) s := by
        intro s _
        have h1 : HasDerivAt (fun t : ℝ => t ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * s ^ a) s := by
          simpa [Nat.add_sub_cancel] using hasDerivAt_pow (a + 1) s
        have h2_in : HasDerivAt (fun t : ℝ => w - t) (0 - 1) s :=
          (hasDerivAt_const s w).sub (hasDerivAt_id s)
        have h2_raw := (hasDerivAt_pow (b + 1) (w - s)).comp s h2_in
        have h2 : HasDerivAt (fun t : ℝ => (w - t) ^ (b + 1))
            (((b + 1 : ℕ) : ℝ) * (w - s) ^ ((b + 1) - 1) * (0 - 1)) s := h2_raw
        simp only [Nat.add_sub_cancel] at h2
        convert h1.mul h2 using 1
        ring
      have hi1 : IntervalIntegrable
          (fun s : ℝ => ((a + 1 : ℕ) : ℝ) * (s ^ a * (w - s) ^ (b + 1))) volume 0 w :=
        (continuous_const.mul ((continuous_pow a).mul
          ((continuous_const.sub continuous_id).pow (b + 1)))).intervalIntegrable 0 w
      have hi2 : IntervalIntegrable
          (fun s : ℝ => ((b + 1 : ℕ) : ℝ) * (s ^ (a + 1) * (w - s) ^ b)) volume 0 w :=
        (continuous_const.mul ((continuous_pow (a + 1)).mul
          ((continuous_const.sub continuous_id).pow b))).intervalIntegrable 0 w
      have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.sub hi2)
      rw [sub_self, zero_pow (Nat.succ_ne_zero b), mul_zero,
        zero_pow (Nat.succ_ne_zero a), zero_mul, sub_zero] at hibp
      rw [intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hibp
      have hrel : ((a + 1 : ℕ) : ℝ) * (∫ s in (0 : ℝ)..w, s ^ a * (w - s) ^ (b + 1)) =
          ((b + 1 : ℕ) : ℝ) * (∫ s in (0 : ℝ)..w, s ^ (a + 1) * (w - s) ^ b) := by linarith
      have ih := ih_b (a + 1) w
      have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
      rw [hidx] at ih
      have hmul : ((a + 1 : ℕ) : ℝ) *
          ((((a + (b + 1) + 1).factorial : ℝ)) *
            (∫ s in (0 : ℝ)..w, s ^ a * (w - s) ^ (b + 1))) =
          ((a + 1 : ℕ) : ℝ) *
            (((a.factorial * (b + 1).factorial : ℕ) : ℝ) * w ^ (a + (b + 1) + 1)) := by
        calc ((a + 1 : ℕ) : ℝ) *
              ((((a + (b + 1) + 1).factorial : ℝ)) *
                (∫ s in (0 : ℝ)..w, s ^ a * (w - s) ^ (b + 1)))
            = (((a + (b + 1) + 1).factorial : ℝ)) *
                (((a + 1 : ℕ) : ℝ) * (∫ s in (0 : ℝ)..w, s ^ a * (w - s) ^ (b + 1))) := by ring
          _ = (((a + (b + 1) + 1).factorial : ℝ)) *
                (((b + 1 : ℕ) : ℝ) * (∫ s in (0 : ℝ)..w, s ^ (a + 1) * (w - s) ^ b)) := by rw [hrel]
          _ = ((b + 1 : ℕ) : ℝ) *
                ((((a + (b + 1) + 1).factorial : ℝ)) *
                  (∫ s in (0 : ℝ)..w, s ^ (a + 1) * (w - s) ^ b)) := by ring
          _ = ((b + 1 : ℕ) : ℝ) *
                ((((a + 1).factorial * b.factorial : ℕ) : ℝ) * w ^ (a + (b + 1) + 1)) := by rw [ih]
          _ = ((a + 1 : ℕ) : ℝ) *
                (((a.factorial * (b + 1).factorial : ℕ) : ℝ) * w ^ (a + (b + 1) + 1)) := by
              rw [Nat.factorial_succ a, Nat.factorial_succ b]; push_cast; ring
      exact mul_left_cancel₀ (by positivity : ((a + 1 : ℕ) : ℝ) ≠ 0) hmul

/-- Magnitudes `m_{r, a}` of `T_r(2u - 1) = ∑_{a=0}^r (-1)^{r + a} m_{r, a} u^a`. -/
def t2mMag : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | 1, 0 => 1
  | 1, 1 => 2
  | 1, _ + 2 => 0
  | r + 2, 0 => 2 * t2mMag (r + 1) 0 - t2mMag r 0
  | r + 2, a + 1 => 4 * t2mMag (r + 1) a + 2 * t2mMag (r + 1) (a + 1) - t2mMag r (a + 1)

lemma t2mMag_mono : ∀ (r a : ℕ), t2mMag r a ≤ t2mMag (r + 1) a := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      rcases r with _ | r0
      · intro a; rcases a with _ | _ | a' <;> simp [t2mMag]
      · intro a
        have hm0 := ih r0 (by omega) a
        cases a with
        | zero =>
            dsimp [t2mMag]; omega
        | succ a' =>
            dsimp [t2mMag]; omega

lemma t2mMag_eq_zero_of_gt : ∀ (r a : ℕ), r < a → t2mMag r a = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      rcases r with _ | _ | r'
      · intro a ha; cases a with | zero => omega | succ _ => rfl
      · intro a ha; rcases a with _ | _ | _ <;> first | omega | rfl
      · intro a ha
        cases a with
        | zero => omega
        | succ a' =>
            dsimp [t2mMag]
            rw [ih (r' + 1) (by omega) a' (by omega),
                ih (r' + 1) (by omega) (a' + 1) (by omega),
                ih r' (by omega) (a' + 1) (by omega)]

lemma t2mMag_diag_pos : ∀ r : ℕ, 0 < t2mMag r r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      rcases r with _ | _ | r'
      · simp [t2mMag]
      · simp [t2mMag]
      · dsimp [t2mMag]
        rw [t2mMag_eq_zero_of_gt (r' + 1) (r' + 2) (by omega),
            t2mMag_eq_zero_of_gt r' (r' + 2) (by omega)]
        have := ih (r' + 1) (by omega)
        omega

lemma sum_t2mMag_le : ∀ r : ℕ, ∑ a ∈ Finset.range (r + 1), t2mMag r a ≤ 6 ^ r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      rcases r with _ | _ | r'
      · simp [t2mMag]
      · simp [Finset.sum_range_succ, t2mMag]
      · have hstep : ∀ a : ℕ, t2mMag (r' + 2) a ≤
            4 * (if a = 0 then 0 else t2mMag (r' + 1) (a - 1)) + 2 * t2mMag (r' + 1) a := by
          intro a; cases a <;> dsimp [t2mMag] <;> omega
        calc ∑ a ∈ Finset.range (r' + 3), t2mMag (r' + 2) a
            ≤ ∑ a ∈ Finset.range (r' + 3),
                (4 * (if a = 0 then 0 else t2mMag (r' + 1) (a - 1)) + 2 * t2mMag (r' + 1) a) :=
              Finset.sum_le_sum fun a _ => hstep a
          _ = 4 * (∑ a ∈ Finset.range (r' + 2), t2mMag (r' + 1) a) +
              2 * (∑ a ∈ Finset.range (r' + 2), t2mMag (r' + 1) a) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              congr 1
              · rw [Finset.sum_range_succ']; simp
              · rw [Finset.sum_range_succ, t2mMag_eq_zero_of_gt (r' + 1) (r' + 2) (by omega), add_zero]
          _ = 6 * ∑ a ∈ Finset.range (r' + 2), t2mMag (r' + 1) a := by ring
          _ ≤ 6 * 6 ^ (r' + 1) := Nat.mul_le_mul_left 6 (ih (r' + 1) (by omega))
          _ = 6 ^ (r' + 2) := (pow_succ' 6 (r' + 1)).symm

lemma eval_t2mMag_chebT :
    ∀ (r : ℕ) (u : ℝ),
      ∑ a ∈ Finset.range (r + 1),
        ((-1 : ℝ) ^ (r + a)) * (t2mMag r a : ℝ) * u ^ a = chebT r (2 * u - 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      rcases r with _ | _ | r'
      · intro u; simp [t2mMag, chebT]
      · intro u; simp [Finset.sum_range_succ, t2mMag, chebT]; ring
      · intro u
        have hrec : chebT (r' + 2) (2 * u - 1) =
            2 * (2 * u - 1) * chebT (r' + 1) (2 * u - 1) - chebT r' (2 * u - 1) := rfl
        rw [hrec, ← ih (r' + 1) (by omega) u, ← ih r' (by omega) u]
        have hpt : ∀ a : ℕ, (t2mMag (r' + 2) a : ℝ) =
            4 * (if a = 0 then 0 else (t2mMag (r' + 1) (a - 1) : ℝ)) +
            2 * (t2mMag (r' + 1) a : ℝ) - (t2mMag r' a : ℝ) := by
          intro a
          have hm := t2mMag_mono r' a
          cases a with
          | zero =>
              dsimp [t2mMag]
              rw [Nat.cast_sub (by omega), Nat.cast_mul]; simp
          | succ a' =>
              dsimp [t2mMag]
              rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hterm : ∀ a : ℕ,
            ((-1 : ℝ) ^ (r' + 2 + a)) * (t2mMag (r' + 2) a : ℝ) * u ^ a =
            (4 * u) * (if a = 0 then 0 else ((-1 : ℝ) ^ (r' + 1 + (a - 1))) * (t2mMag (r' + 1) (a - 1) : ℝ) * u ^ (a - 1)) -
            2 * (((-1 : ℝ) ^ (r' + 1 + a)) * (t2mMag (r' + 1) a : ℝ) * u ^ a) -
            (((-1 : ℝ) ^ (r' + a)) * (t2mMag r' a : ℝ) * u ^ a) := by
          intro a
          rw [hpt a]
          cases a with
          | zero =>
              have hneg2 : (-1 : ℝ) ^ (r' + 2 + 0) = (-1 : ℝ) ^ (r' + 0) := by
                have : r' + 2 + 0 = (r' + 0) + 2 := by omega
                rw [this, pow_add]; norm_num
              have hneg1 : (-1 : ℝ) ^ (r' + 1 + 0) = -((-1 : ℝ) ^ (r' + 0)) := by
                have : r' + 1 + 0 = (r' + 0) + 1 := by omega
                rw [this, pow_succ]; ring
              rw [hneg2, hneg1]; simp; ring
          | succ a' =>
              have hneg2 : (-1 : ℝ) ^ (r' + 2 + (a' + 1)) = (-1 : ℝ) ^ (r' + (a' + 1)) := by
                have : r' + 2 + (a' + 1) = (r' + (a' + 1)) + 2 := by omega
                rw [this, pow_add]; norm_num
              have hneg1 : (-1 : ℝ) ^ (r' + 1 + (a' + 1)) = -((-1 : ℝ) ^ (r' + (a' + 1))) := by
                have : r' + 1 + (a' + 1) = (r' + (a' + 1)) + 1 := by omega
                rw [this, pow_succ]; ring
              have hneg0 : (-1 : ℝ) ^ (r' + 1 + a') = (-1 : ℝ) ^ (r' + (a' + 1)) := by
                have : r' + 1 + a' = r' + (a' + 1) := by omega
                rw [this]
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              rw [hneg2, hneg1, hneg0, pow_succ u a']
              ring
        calc ∑ a ∈ Finset.range (r' + 3),
              ((-1 : ℝ) ^ (r' + 2 + a)) * (t2mMag (r' + 2) a : ℝ) * u ^ a
            = ∑ a ∈ Finset.range (r' + 3),
                ((4 * u) * (if a = 0 then 0 else ((-1 : ℝ) ^ (r' + 1 + (a - 1))) * (t2mMag (r' + 1) (a - 1) : ℝ) * u ^ (a - 1)) -
                 2 * (((-1 : ℝ) ^ (r' + 1 + a)) * (t2mMag (r' + 1) a : ℝ) * u ^ a) -
                 (((-1 : ℝ) ^ (r' + a)) * (t2mMag r' a : ℝ) * u ^ a)) :=
              Finset.sum_congr rfl fun a _ => hterm a
          _ = (4 * u) * (∑ a ∈ Finset.range (r' + 2), ((-1 : ℝ) ^ (r' + 1 + a)) * (t2mMag (r' + 1) a : ℝ) * u ^ a) -
              2 * (∑ a ∈ Finset.range (r' + 2), ((-1 : ℝ) ^ (r' + 1 + a)) * (t2mMag (r' + 1) a : ℝ) * u ^ a) -
              (∑ a ∈ Finset.range (r' + 1), ((-1 : ℝ) ^ (r' + a)) * (t2mMag r' a : ℝ) * u ^ a) := by
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              congr 1
              · congr 1
                · congr 1
                  rw [Finset.sum_range_succ']; simp
                · congr 1
                  rw [Finset.sum_range_succ, t2mMag_eq_zero_of_gt (r' + 1) (r' + 2) (by omega)]; simp
              · rw [Finset.sum_range_succ, Finset.sum_range_succ,
                    t2mMag_eq_zero_of_gt r' (r' + 1) (by omega),
                    t2mMag_eq_zero_of_gt r' (r' + 2) (by omega)]; simp
          _ = _ := by ring

/-- Signed factorial-multiplied column `a ↦ (-1)^{r + a} * a! * m_{r, a}` (`0 ≤ a ≤ r`). -/
def t2mFactColZ (r : ℕ) : List ℤ :=
  (List.range (r + 1)).map (fun a =>
    (if r % 2 == a % 2 then 1 else -1) * ((a.factorial * t2mMag r a : ℕ) : ℤ))

lemma getD_t2mFactColZ (r a : ℕ) :
    ((t2mFactColZ r).getD a 0 : ℝ) =
      ((-1 : ℝ) ^ (r + a)) * (a.factorial : ℝ) * (t2mMag r a : ℝ) := by
  unfold t2mFactColZ
  by_cases ha : a < r + 1
  · rw [List.getD_eq_getElem _ _ (by simp [ha])]; simp
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
    · have hev : Even (r + a) := by rw [Nat.even_iff]; omega
      simp [hr, ha2, Even.neg_one_pow hev]
    · have hod : Odd (r + a) := by rw [Nat.odd_iff]; omega
      simp [hr, ha2, Odd.neg_one_pow hod]
    · have hod : Odd (r + a) := by rw [Nat.odd_iff]; omega
      simp [hr, ha2, Odd.neg_one_pow hod]
    · have hev : Even (r + a) := by rw [Nat.even_iff]; omega
      simp [hr, ha2, Even.neg_one_pow hev]
  · have hge : r < a := by omega
    have hlen : ((List.range (r + 1)).map (fun a =>
        (if r % 2 == a % 2 then (1 : ℤ) else -1) * ((a.factorial * t2mMag r a : ℕ) : ℤ))).length ≤ a := by
      simp; omega
    have hout : ∀ (xs : List ℤ) (idx : ℕ), xs.length ≤ idx → xs.getD idx 0 = 0 := by
      intro xs; induction xs with
      | nil => intro idx _; cases idx <;> rfl
      | cons _ xt ih => intro idx h; cases idx with | zero => simp at h | succ j => exact ih j (by simp at h; omega)
    rw [hout _ a hlen, t2mMag_eq_zero_of_gt r a hge]; simp

private lemma bsNormNatList_eq (ns : List Nat) : bsNormNatList ns = ns := by
  induction ns with
  | nil => rfl
  | cons n tl ih =>
      change bsConsStrict n (bsNormNatList tl) = n :: tl
      rw [bsConsStrict_eq, ih]

private lemma bsT2MonStepMag_eq (r : ℕ) :
    ∀ (fuel off : ℕ) (l1 l2 : List ℕ) (prev4 : ℕ),
      l1 = (List.range (r + 2 - off)).map (t2mMag (r + 1) <| off + ·) →
      l2 = (List.range (r + 1 - off)).map (t2mMag r <| off + ·) →
      prev4 = (if off = 0 then 0 else 4 * t2mMag (r + 1) (off - 1)) →
      off ≤ r + 2 →
      r + 3 - off ≤ fuel →
      bsT2MonStepMag fuel l1 l2 prev4 =
        (List.range (r + 3 - off)).map (t2mMag (r + 2) <| off + ·) := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel' ih =>
      intro off l1 l2 prev4 hl1 hl2 hp4 hoff hfuel
      by_cases hend : off = r + 2
      · subst hend
        have h1 : r + 2 - (r + 2) = 0 := Nat.sub_self _
        have h2 : r + 1 - (r + 2) = 0 := by omega
        have h3 : r + 3 - (r + 2) = 1 := by omega
        rw [h1] at hl1; rw [h2] at hl2; rw [h3]
        simp only [List.range_zero, List.map_nil] at hl1 hl2
        subst hl1; subst hl2
        have hp_pos : prev4 ≠ 0 := by
          rw [hp4]
          have hne : r + 2 ≠ 0 := by omega
          have hsub : r + 2 - 1 = r + 1 := by omega
          simp only [hne, ↓reduceIte, hsub]
          have := t2mMag_diag_pos (r + 1); omega
        have hbf : Nat.beq prev4 0 = false :=
          Bool.eq_false_iff.mpr (fun hc => hp_pos (Nat.beq_eq.mp hc))
        dsimp [bsT2MonStepMag]
        rw [hbf]; dsimp only [Bool.false_eq_true, ↓reduceIte, List.range_one, List.map_singleton,
          Nat.add_zero]
        rw [hp4]
        have hne : r + 2 ≠ 0 := by omega
        have hsub : r + 2 - 1 = r + 1 := by omega
        rw [if_neg hne, hsub]
        have ht2 : t2mMag (r + 2) (r + 2) =
            4 * t2mMag (r + 1) (r + 1) + 2 * t2mMag (r + 1) (r + 2) - t2mMag r (r + 2) := rfl
        rw [ht2, t2mMag_eq_zero_of_gt (r + 1) (r + 2) (by omega),
            t2mMag_eq_zero_of_gt r (r + 2) (by omega)]
        congr 1
      · by_cases hmid : off = r + 1
        · subst hmid
          have h1 : r + 2 - (r + 1) = 1 := by omega
          have h2 : r + 1 - (r + 1) = 0 := Nat.sub_self _
          have h3 : r + 3 - (r + 1) = 2 := by omega
          rw [h1] at hl1; rw [h2] at hl2
          simp only [List.range_one, List.map_singleton, Nat.add_zero,
            List.range_zero, List.map_nil] at hl1 hl2
          subst hl1; subst hl2
          change (prev4 + 2 * t2mMag (r + 1) (r + 1)) ::
            bsT2MonStepMag fuel' [] [] (4 * t2mMag (r + 1) (r + 1)) = _
          rw [ih (r + 2) [] [] (4 * t2mMag (r + 1) (r + 1))
            (by simp) (by simp)
            (by have hne : r + 2 ≠ 0 := by omega
                have hsub : r + 2 - 1 = r + 1 := by omega
                simp [hne, hsub])
            le_rfl (by omega)]
          have h3a : r + 3 - (r + 2) = 1 := by omega
          rw [h3, h3a]
          simp only [List.range_succ, List.map_append, List.map_singleton, Nat.add_zero]
          congr 1
          rw [hp4]; dsimp [t2mMag]
          rw [t2mMag_eq_zero_of_gt r (r + 1) (by omega)]; simp
        · have hoff_le : off ≤ r := by omega
          have h1 : r + 2 - off = 1 + (r + 2 - (off + 1)) := by omega
          have h2 : r + 1 - off = 1 + (r + 1 - (off + 1)) := by omega
          have h3 : r + 3 - off = 1 + (r + 3 - (off + 1)) := by omega
          have hcons_range : ∀ (n : ℕ) (f : ℕ → ℕ),
              (List.range (1 + n)).map f = f 0 :: (List.range n).map (fun j => f (1 + j)) := by
            intro n f; rw [Nat.add_comm 1 n, List.range_succ_eq_map, List.map_cons, List.map_map]
            refine congrArg (f 0 :: ·) (List.map_congr_left fun j _ => ?_)
            dsimp only [Function.comp]; rw [Nat.succ_eq_add_one, Nat.add_comm]
          rw [h1, hcons_range] at hl1
          rw [h2, hcons_range] at hl2
          set csTail := (List.range (r + 2 - (off + 1))).map (fun j => t2mMag (r + 1) (off + (1 + j)))
          set psTail := (List.range (r + 1 - (off + 1))).map (fun j => t2mMag r (off + (1 + j)))
          subst hl1; subst hl2
          simp only [Nat.add_zero]
          change (prev4 + 2 * t2mMag (r + 1) off - t2mMag r off) ::
            bsT2MonStepMag fuel' csTail psTail (4 * t2mMag (r + 1) off) = _
          have hcs_eq : csTail = (List.range (r + 2 - (off + 1))).map (t2mMag (r + 1) <| (off + 1) + ·) :=
            List.map_congr_left fun j _ => by congr 1; omega
          have hps_eq : psTail = (List.range (r + 1 - (off + 1))).map (t2mMag r <| (off + 1) + ·) :=
            List.map_congr_left fun j _ => by congr 1; omega
          rw [ih (off + 1) csTail psTail (4 * t2mMag (r + 1) off) hcs_eq hps_eq
            (by simp) (by omega) (by omega)]
          rw [h3, hcons_range]
          simp only [Nat.add_zero]
          refine congrArg₂ List.cons ?_ (List.map_congr_left fun j _ => by congr 1; omega)
          rw [hp4]
          cases off with
          | zero => simp [t2mMag]
          | succ o' => simp [t2mMag]

private lemma bsBuildFactsAux_succ (fuel k cur : ℕ) (acc : List ℕ) :
    bsBuildFactsAux (fuel + 1) k cur acc =
      bsBuildFactsAux fuel (k + 1) (cur * (k + 1)) (cur :: acc) := by
  unfold bsBuildFactsAux
  dsimp only [Nat.rec]
  rw [bsForceNatOpt_eq]
  rfl

private lemma bsBuildFactsAux_spec (fuel : ℕ) :
    ∀ (k : ℕ) (acc : List ℕ),
      acc = ((List.range k).map Nat.factorial).reverse →
      bsBuildFactsAux fuel k k.factorial acc = (List.range (k + fuel)).map Nat.factorial := by
  induction fuel with
  | zero =>
      intro k acc hacc
      change bsRevPlain acc [] = _
      rw [bsRevPlain_eq, List.append_nil, hacc, List.reverse_reverse, Nat.add_zero]
  | succ fuel ih =>
      intro k acc hacc
      rw [bsBuildFactsAux_succ]
      have hfact : k.factorial * (k + 1) = (k + 1).factorial := by
        rw [Nat.factorial_succ, mul_comm]
      rw [hfact]
      have hacc' : k.factorial :: acc = ((List.range (k + 1)).map Nat.factorial).reverse := by
        rw [hacc, List.range_succ, List.map_append, List.map_singleton, List.reverse_append]; rfl
      rw [ih (k + 1) (k.factorial :: acc) hacc']
      congr 2; omega

private lemma bsPackT2MFactCol_spec (r : ℕ) :
    ∀ (rem off : ℕ) (mags fs revP revN : List ℕ) (sP sN : ℕ),
      off + rem = r + 1 →
      mags = (List.range rem).map (fun j => t2mMag r (off + j)) →
      fs = (List.range rem).map (fun j => (off + j).factorial) ++
        (List.range (fs.length - rem)).map (fun j => (off + rem + j).factorial) →
      sListSumNat revP = sP →
      sListSumNat revN = sN →
      revP.length = off →
      revN.length = off →
      (∀ i < off, ((revP.reverse.getD i 0 : ℤ) - (revN.reverse.getD i 0 : ℤ)) =
        (t2mFactColZ r).getD i 0) →
      let (outP, outN, outSP, outSN) := bsPackT2MFactCol (r % 2) mags fs (off % 2) revP revN sP sN
      sListSumNat outP = outSP ∧
      sListSumNat outN = outSN ∧
      outP.length = r + 1 ∧
      outN.length = r + 1 ∧
      outSP + outSN = sP + sN + ∑ j ∈ Finset.range rem, t2mMag r (off + j) * (off + j).factorial ∧
      ∀ i : ℕ, ((outP.reverse.getD i 0 : ℤ) - (outN.reverse.getD i 0 : ℤ)) =
        (t2mFactColZ r).getD i 0 := by
  intro rem
  induction rem with
  | zero =>
      intro off mags fs revP revN sP sN htot hmags _ hsP hsN hlenP hlenN hdiff
      simp only [Nat.add_zero] at htot
      subst htot; simp only [List.range_zero, List.map_nil] at hmags; subst hmags
      dsimp [bsPackT2MFactCol]
      refine ⟨hsP, hsN, hlenP, hlenN, by simp, fun i => ?_⟩
      by_cases hi : i < r + 1
      · exact hdiff i hi
      · have hout_n : ∀ (xs : List ℕ), xs.length = r + 1 → xs.getD i 0 = 0 := by
          intro xs hl
          have : ∀ (ys : List ℕ) (idx : ℕ), ys.length ≤ idx → ys.getD idx 0 = 0 := by
            intro ys; induction ys with
            | nil => intro idx _; cases idx <;> rfl
            | cons _ yt ih => intro idx h; cases idx with | zero => simp at h | succ j => exact ih j (by simp at h; omega)
          exact this xs i (by omega)
        have hout_z : (t2mFactColZ r).getD i 0 = 0 := by
          unfold t2mFactColZ
          have : ∀ (ys : List ℤ) (idx : ℕ), ys.length ≤ idx → ys.getD idx 0 = 0 := by
            intro ys; induction ys with
            | nil => intro idx _; cases idx <;> rfl
            | cons _ yt ih => intro idx h; cases idx with | zero => simp at h | succ j => exact ih j (by simp at h; omega)
          exact this _ i (by simp; omega)
        rw [hout_n _ (by simp [hlenP]), hout_n _ (by simp [hlenN]), hout_z]; simp
  | succ rem' ih =>
      intro off mags fs revP revN sP sN htot hmags hfs hsP hsN hlenP hlenN hdiff
      have hcons_r : ∀ {α : Type} (n : ℕ) (f : ℕ → α),
          (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun j => f (1 + j)) := by
        intro α n f; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg (f 0 :: ·) (List.map_congr_left fun j _ => ?_)
        dsimp only [Function.comp]; rw [Nat.succ_eq_add_one, Nat.add_comm]
      rw [hcons_r] at hmags
      rw [hcons_r, List.cons_append] at hfs
      simp only [Nat.add_zero] at hmags hfs
      set mags' := (List.range rem').map (fun j => t2mMag r (off + (1 + j)))
      set fs' := (List.range rem').map (fun j => (off + (1 + j)).factorial) ++
        (List.range (fs.length - (rem' + 1))).map (fun j => (off + (rem' + 1) + j).factorial)
      have hfs_len_sub : fs'.length - rem' = fs.length - (rem' + 1) := by
        have : fs.length = 1 + fs'.length := by rw [hfs]; simp; omega
        omega
      subst hmags; rw [hfs]
      set vf := t2mMag r off * off.factorial
      have hmod_next : 1 - (off % 2) = (off + 1) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one off with h | h <;> omega
      have hmags'_eq : mags' = (List.range rem').map (fun j => t2mMag r ((off + 1) + j)) :=
        List.map_congr_left fun j _ => by congr 1; omega
      have hfs'_eq : fs' = (List.range rem').map (fun j => ((off + 1) + j).factorial) ++
          (List.range (fs'.length - rem')).map (fun j => ((off + 1) + rem' + j).factorial) := by
        rw [hfs_len_sub]
        exact congrArg₂ List.append
          (List.map_congr_left fun j _ => by congr 1; omega)
          (List.map_congr_left fun j _ => by congr 1; omega)
      have ht2m_off : (t2mFactColZ r).getD off 0 =
          (if r % 2 == off % 2 then 1 else -1) * (vf : ℤ) := by
        unfold t2mFactColZ
        rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [vf, mul_comm]
      have hpack_cons : bsPackT2MFactCol (r % 2) (t2mMag r off :: mags') (off.factorial :: fs')
          (off % 2) revP revN sP sN =
          match Nat.beq (r % 2) (off % 2) with
          | true => bsPackT2MFactCol (r % 2) mags' fs' (1 - off % 2) (vf :: revP) (0 :: revN) (sP + vf) sN
          | false => bsPackT2MFactCol (r % 2) mags' fs' (1 - off % 2) (0 :: revP) (vf :: revN) sP (sN + vf) := rfl
      by_cases hpar : Nat.beq (r % 2) (off % 2) = true
      · have hstep_def : bsPackT2MFactCol (r % 2) (t2mMag r off :: mags') (off.factorial :: fs')
            (off % 2) revP revN sP sN =
            bsPackT2MFactCol (r % 2) mags' fs' ((off + 1) % 2)
              (vf :: revP) (0 :: revN) (sP + vf) sN := by
          rw [hpack_cons, hpar, hmod_next]
        suffices hgoal :
            let (outP, outN, outSP, outSN) :=
              bsPackT2MFactCol (r % 2) (t2mMag r off :: mags') (off.factorial :: fs')
                (off % 2) revP revN sP sN
            sListSumNat outP = outSP ∧ sListSumNat outN = outSN ∧
            outP.length = r + 1 ∧ outN.length = r + 1 ∧
            outSP + outSN = sP + sN + ∑ j ∈ Finset.range (rem' + 1), t2mMag r (off + j) * (off + j).factorial ∧
            ∀ i : ℕ, ((outP.reverse.getD i 0 : ℤ) - (outN.reverse.getD i 0 : ℤ)) =
              (t2mFactColZ r).getD i 0 from hgoal
        rw [hstep_def]
        rcases ih (off + 1) mags' fs' (vf :: revP) (0 :: revN) (sP + vf) sN
          (by omega) hmags'_eq hfs'_eq
          (by simp [sListSumNat, hsP]; omega) (by simp [sListSumNat, hsN])
          (by simp [hlenP]) (by simp [hlenN])
          (fun i hi => by
            rw [List.reverse_cons, List.reverse_cons]
            by_cases hi_lt : i < off
            · rw [List.getD_append _ _ _ i (by simp [hlenP]; omega),
                  List.getD_append _ _ _ i (by simp [hlenN]; omega)]
              exact hdiff i hi_lt
            · have hi_eq : i = off := by omega
              subst i
              rw [List.getD_append_right _ _ _ off (by simp [hlenP]),
                  List.getD_append_right _ _ _ off (by simp [hlenN])]
              have hpeq : (r % 2 == off % 2) = true := by simpa [Nat.beq_eq] using hpar
              rw [ht2m_off, hpeq]
              simp [hlenP, hlenN, List.getD]) with
          ⟨o1, o2, o3, o4, o5, o6⟩
        refine ⟨o1, o2, o3, o4, ?_, o6⟩
        rw [o5, Finset.sum_range_succ']; simp [vf]
        have : ∑ x ∈ Finset.range rem', t2mMag r (off + 1 + x) * (off + 1 + x).factorial =
            ∑ x ∈ Finset.range rem', t2mMag r (off + (x + 1)) * (off + (x + 1)).factorial :=
          Finset.sum_congr rfl fun x _ => by congr 2 <;> omega
        rw [this]; omega
      · have hparf : Nat.beq (r % 2) (off % 2) = false := Bool.eq_false_iff.mpr hpar
        have hstep_def : bsPackT2MFactCol (r % 2) (t2mMag r off :: mags') (off.factorial :: fs')
            (off % 2) revP revN sP sN =
            bsPackT2MFactCol (r % 2) mags' fs' ((off + 1) % 2)
              (0 :: revP) (vf :: revN) sP (sN + vf) := by
          rw [hpack_cons, hparf, hmod_next]
        suffices hgoal :
            let (outP, outN, outSP, outSN) :=
              bsPackT2MFactCol (r % 2) (t2mMag r off :: mags') (off.factorial :: fs')
                (off % 2) revP revN sP sN
            sListSumNat outP = outSP ∧ sListSumNat outN = outSN ∧
            outP.length = r + 1 ∧ outN.length = r + 1 ∧
            outSP + outSN = sP + sN + ∑ j ∈ Finset.range (rem' + 1), t2mMag r (off + j) * (off + j).factorial ∧
            ∀ i : ℕ, ((outP.reverse.getD i 0 : ℤ) - (outN.reverse.getD i 0 : ℤ)) =
              (t2mFactColZ r).getD i 0 from hgoal
        rw [hstep_def]
        rcases ih (off + 1) mags' fs' (0 :: revP) (vf :: revN) sP (sN + vf)
          (by omega) hmags'_eq hfs'_eq
          (by simp [sListSumNat, hsP]) (by simp [sListSumNat, hsN]; omega)
          (by simp [hlenP]) (by simp [hlenN])
          (fun i hi => by
            rw [List.reverse_cons, List.reverse_cons]
            by_cases hi_lt : i < off
            · rw [List.getD_append _ _ _ i (by simp [hlenP]; omega),
                  List.getD_append _ _ _ i (by simp [hlenN]; omega)]
              exact hdiff i hi_lt
            · have hi_eq : i = off := by omega
              subst i
              rw [List.getD_append_right _ _ _ off (by simp [hlenP]),
                  List.getD_append_right _ _ _ off (by simp [hlenN])]
              have hpeq : (r % 2 == off % 2) = false := by
                apply Bool.eq_false_iff.mpr; intro hc; apply hpar; simpa [Nat.beq_eq] using hc
              rw [ht2m_off, hpeq]
              simp [hlenP, hlenN, List.getD]) with
          ⟨o1, o2, o3, o4, o5, o6⟩
        refine ⟨o1, o2, o3, o4, ?_, o6⟩
        rw [o5, Finset.sum_range_succ']; simp [vf]
        have : ∑ x ∈ Finset.range rem', t2mMag r (off + 1 + x) * (off + 1 + x).factorial =
            ∑ x ∈ Finset.range rem', t2mMag r (off + (x + 1)) * (off + (x + 1)).factorial :=
          Finset.sum_congr rfl fun x _ => by congr 2 <;> omega
        rw [this]; omega

private def buildT2MFactColsLoop (limC : ℕ) (facts : List ℕ) (fuel0 r0 : ℕ)
    (mPrev0 mCur0 : List ℕ) (acc0 : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) :=
  @Nat.rec (fun _ => ℕ → List ℕ → List ℕ → List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat))
    (fun _ _ _ acc => bsRevPlain acc [])
    (fun _ ih r mPrev mCur acc =>
      let magsRaw :=
        if Nat.beq r 0 then [1]
        else if Nat.beq r 1 then [1, 2]
        else bsT2MonStepMag (r + 2) mCur mPrev 0
      let mags := bsNormNatList magsRaw
      match bsPackT2MFactCol (r % 2) mags facts 0 [] [] 0 0 with
      | (revP, revN, sP, sN) =>
          let pPRaw := bsPack1DPure limC revP 0
          let pNRaw := bsPack1DPure limC revN 0
          let d := bsPickDeltaMod4 pPRaw pNRaw
          let ge2 := Nat.ble 2 r
          ih (r + 1)
            (if ge2 then mCur else mPrev) (if ge2 then mags else mCur)
            ((pPRaw + d, pNRaw + d, sP + d, sN + d) :: acc))
    fuel0 r0 mPrev0 mCur0 acc0

private lemma bsBuildT2MFactColsAux_eq_loop (limC : ℕ) (facts : List ℕ) (fuel : ℕ) :
    ∀ (r : ℕ) (mPrev mCur : List ℕ) (acc : List (Nat × Nat × Nat × Nat)),
      bsBuildT2MFactColsAux limC facts fuel r mPrev mCur acc =
        buildT2MFactColsLoop limC facts fuel r mPrev mCur acc := by
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel ih =>
      intro r mPrev mCur acc
      unfold bsBuildT2MFactColsAux buildT2MFactColsLoop
      dsimp only [Nat.rec]
      have hmod : Nat.mod r 2 = r % 2 := rfl
      have hadd2 : Nat.add r 2 = r + 2 := rfl
      have hadd1 : Nat.add r 1 = r + 1 := rfl
      rw [hmod, hadd2, hadd1]
      rcases bsPackT2MFactCol (r % 2) _ facts 0 [] [] 0 0 with ⟨revP, revN, sP, sN⟩
      dsimp only [bsPrepackTube1DFast.match_1]
      rw [bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq]
      dsimp only
      simp only [Nat.add_eq]
      exact ih (r + 1) _ _ _

private lemma bsBuildT2MFactColsAux_spec (limC nIn : ℕ) :
    let facts := (List.range nIn).map Nat.factorial
    let colCap := 6 ^ (nIn - 1) * (nIn - 1).factorial + 3
    ∀ (fuel r : ℕ) (mPrev mCur : List ℕ) (acc : List (Nat × Nat × Nat × Nat)),
      r + fuel = nIn →
      acc.length = r →
      (2 ≤ r → mPrev = (List.range (r - 1)).map (t2mMag (r - 2)) ∧
               mCur  = (List.range r).map (t2mMag (r - 1))) →
      (r < 2 → mPrev = [1] ∧ mCur = [1, 2]) →
      (∀ k < r,
        let q := acc.reverse.getD k (0, 0, 0, 0)
        PackedVecSum limC (t2mFactColZ k) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        q.2.2.1 ≤ colCap ∧ q.2.2.2 ≤ colCap) →
      let out := bsBuildT2MFactColsAux limC facts fuel r mPrev mCur acc
      out.length = nIn ∧
      ∀ k < nIn,
        let q := out.getD k (0, 0, 0, 0)
        PackedVecSum limC (t2mFactColZ k) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        q.2.2.1 ≤ colCap ∧ q.2.2.2 ≤ colCap := by
  intro facts colCap fuel
  simp only [bsBuildT2MFactColsAux_eq_loop]
  induction fuel with
  | zero =>
      intro r mPrev mCur acc htot hacc_len _ _ hacc
      simp only [Nat.add_zero] at htot; subst htot
      have hz0 : buildT2MFactColsLoop limC facts 0 r mPrev mCur acc = bsRevPlain acc [] := rfl
      rw [hz0, bsRevPlain_eq, List.append_nil]
      exact ⟨by rw [List.length_reverse]; exact hacc_len, hacc⟩
  | succ fuel' ih =>
      intro r mPrev mCur acc htot hacc_len hge2 hlt2 hacc
      have hr_lt : r < nIn := by omega
      set magsRaw :=
        if Nat.beq r 0 then [1]
        else if Nat.beq r 1 then [1, 2]
        else bsT2MonStepMag (r + 2) mCur mPrev 0
      have hmags_eq : bsNormNatList magsRaw = (List.range (r + 1)).map (t2mMag r) := by
        rw [bsNormNatList_eq]
        rcases r with _ | _ | r2
        · simp [magsRaw, t2mMag]
        · simp [magsRaw, List.range_succ, t2mMag]
        · rcases hge2 (by omega) with ⟨hmp, hmc⟩
          simp only [Nat.add_sub_cancel] at hmp
          have hmc' : mCur = (List.range (r2 + 2)).map (t2mMag (r2 + 1)) := by
            have : r2 + 1 + 1 - 1 = r2 + 1 := by omega
            simpa [this] using hmc
          dsimp [magsRaw]
          simpa using bsT2MonStepMag_eq r2 (r2 + 4) 0 mCur mPrev 0
            (by simpa using hmc') (by simpa using hmp) (by simp) (by omega) (by omega)
      set mags := bsNormNatList magsRaw
      have hfacts_split : facts = (List.range (r + 1)).map (fun j => (0 + j).factorial) ++
          (List.range (facts.length - (r + 1))).map (fun j => (0 + (r + 1) + j).factorial) := by
        dsimp [facts]
        have hn : nIn = (r + 1) + (nIn - (r + 1)) := by omega
        conv_lhs => rw [hn, range_add_map]
        simp
      rcases hpk : bsPackT2MFactCol (r % 2) mags facts 0 [] [] 0 0 with ⟨revP, revN, sP, sN⟩
      have hpk_spec := bsPackT2MFactCol_spec r (r + 1) 0 mags facts [] [] 0 0
        (by omega) (by simpa using hmags_eq) hfacts_split rfl rfl rfl rfl (fun _ h => by omega)
      rw [hpk] at hpk_spec
      rcases hpk_spec with ⟨hsP, hsN, _, _, hsum_tot, hdiff⟩
      have hpv_raw : PackedVecSum limC (t2mFactColZ r)
          (bsPack1DPure limC revP 0) (bsPack1DPure limC revN 0) sP sN :=
        ⟨revP.reverse, revN.reverse, bsPack1DPure_zero_eq limC revP,
          bsPack1DPure_zero_eq limC revN,
          by rw [sListSumNat_reverse, hsP], by rw [sListSumNat_reverse, hsN], hdiff⟩
      set d := bsPickDeltaMod4 (bsPack1DPure limC revP 0) (bsPack1DPure limC revN 0)
      have hd_le : d ≤ 3 := bsPickDeltaMod4_le _ _
      have hpv_salted := hpv_raw.addSalt0 d
      have hsum_le_cap : sP + sN ≤ 6 ^ (nIn - 1) * (nIn - 1).factorial := by
        rw [hsum_tot, Nat.zero_add]
        calc ∑ j ∈ Finset.range (r + 1), t2mMag r (0 + j) * (0 + j).factorial
            ≤ ∑ j ∈ Finset.range (r + 1), t2mMag r j * (nIn - 1).factorial := by
              refine Finset.sum_le_sum fun j hj => ?_
              simp only [Nat.zero_add]
              have hj_le : j ≤ nIn - 1 := by have := Finset.mem_range.mp hj; omega
              exact Nat.mul_le_mul_left _ (Nat.factorial_le hj_le)
          _ = (∑ j ∈ Finset.range (r + 1), t2mMag r j) * (nIn - 1).factorial :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 6 ^ r * (nIn - 1).factorial := Nat.mul_le_mul_right _ (sum_t2mMag_le r)
          _ ≤ 6 ^ (nIn - 1) * (nIn - 1).factorial :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hsP_cap : sP + d ≤ colCap := by dsimp [colCap]; omega
      have hsN_cap : sN + d ≤ colCap := by dsimp [colCap]; omega
      set pP := bsPack1DPure limC revP 0 + d
      set pN := bsPack1DPure limC revN 0 + d
      set ge2 := Nat.ble 2 r
      dsimp only [buildT2MFactColsLoop]
      change (match bsPackT2MFactCol (r % 2) mags facts 0 [] [] 0 0 with
        | (revP, revN, sP, sN) =>
            let pPRaw := bsPack1DPure limC revP 0
            let pNRaw := bsPack1DPure limC revN 0
            let d := bsPickDeltaMod4 pPRaw pNRaw
            buildT2MFactColsLoop limC facts fuel' (r + 1)
              (if ge2 then mCur else mPrev) (if ge2 then mags else mCur)
              ((pPRaw + d, pNRaw + d, sP + d, sN + d) :: acc)).length = nIn ∧ _
      rw [hpk]
      exact ih (r + 1) (if ge2 then mCur else mPrev) (if ge2 then mags else mCur)
        ((pP, pN, sP + d, sN + d) :: acc) (by omega) (by simp [hacc_len]) (by
        intro hr1_ge2
        by_cases hr2 : 2 ≤ r
        · have hbt : ge2 = true := Nat.ble_eq.mpr hr2
          rw [hbt]; simp only [↓reduceIte]
          rcases hge2 hr2 with ⟨_, hmc⟩
          have h1 : r + 1 - 1 = r := by omega
          have h2 : r + 1 - 2 = r - 1 := by omega
          rw [h1, h2]
          exact ⟨hmc, hmags_eq⟩
        · have hr_eq1 : r = 1 := by omega
          subst hr_eq1
          rcases hlt2 (by omega) with ⟨hmp, hmc⟩
          have hbf : ge2 = false := rfl
          rw [hbf]; simp [hmp, hmc, List.range_succ, t2mMag]) (by
        intro hr1_lt2
        have hr0 : r = 0 := by omega
        subst hr0
        have hbf : ge2 = false := rfl
        rw [hbf]; exact hlt2 (by omega)) (by
        intro k hk
        rw [List.reverse_cons]
        by_cases hk_lt : k < r
        · rw [List.getD_append _ _ _ k (by simp [hacc_len]; omega)]
          exact hacc k hk_lt
        · have hk_eq : k = r := by omega
          subst k
          rw [List.getD_append_right _ _ _ r (by simp [hacc_len])]
          have hsub0 : r - acc.reverse.length = 0 := by simp [hacc_len]
          rw [hsub0]
          exact ⟨hpv_salted, hsP_cap, hsN_cap⟩)

/-! ### `m2tUnitNat` & `bsBuildM2TRowsGMPAux` -/

def m2tUnitNat : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => vecAddNat ((m2tUnitNat m).map (2 * ·)) (mul2ZNat (m2tUnitNat m))

lemma sListSumNat_m2tUnitNat (m : ℕ) : sListSumNat (m2tUnitNat m) = 2 ^ (2 * m) := by
  induction m with
  | zero => simp [m2tUnitNat, sListSumNat]
  | succ m ih =>
      dsimp [m2tUnitNat]
      rw [sListSumNat_vecAddNat, sListSumNat_map_mul, sListSumNat_mul2ZNat, ih]
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, pow_add]; ring

lemma evalChebZ_m2tUnitNat (m : ℕ) (z : ℝ) :
    evalChebZ ((m2tUnitNat m).map Int.ofNat) z =
      ((2 : ℝ) ^ (2 * m)) * (((z + 1) / 2) ^ m) := by
  induction m with
  | zero => simp [m2tUnitNat, evalChebZ, evalChebAux, chebT]
  | succ m ih =>
      have hvec_add : ∀ (a b : List ℕ),
          (vecAddNat a b).map Int.ofNat = chebAddZ (a.map Int.ofNat) (b.map Int.ofNat) := by
        intro a; induction a with
        | nil => intro b; rfl
        | cons x xt iha => intro b; cases b with | nil => rfl | cons y yt => simp [vecAddNat, chebAddZ, iha]
      have hmap2 : ∀ (a : List ℕ),
          (a.map (2 * ·)).map Int.ofNat = chebScaleZ 2 (a.map Int.ofNat) := by
        intro a; induction a with | nil => rfl | cons x xt iha => simp [chebScaleZ, iha]
      have hmul2 : ∀ (a : List ℕ) (i : ℕ),
          ((mul2ZNat a).map Int.ofNat).getD i 0 = (mul2Z1DZ (a.map Int.ofNat)).getD i 0 := by
        have hopt : ∀ (o : Option ℕ), (o.map Int.ofNat).getD 0 = (o.getD 0 : ℤ) :=
          fun o => by cases o <;> rfl
        intro a i
        rw [getD_map_ofNat, getD_mul2ZNat, getD_mul2Z1DZ]
        rcases i with _ | _ | j <;> simp [hopt]
      dsimp [m2tUnitNat]
      rw [hvec_add, evalChebZ_chebAddZ, hmap2, evalChebZ_chebScaleZ,
          evalChebZ_congr_getD (hmul2 (m2tUnitNat m)), evalChebZ_mul2Z1DZ, ih]
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, pow_add, pow_succ]
      push_cast; ring

def m2tRowZ (mMax m : ℕ) : List ℤ :=
  ((m2tUnitNat m).map (fun x => 2 ^ (2 * (mMax - m)) * x)).map Int.ofNat

lemma evalChebZ_m2tRowZ {mMax m : ℕ} (hm : m ≤ mMax) (z : ℝ) :
    evalChebZ (m2tRowZ mMax m) z = ((2 : ℝ) ^ (2 * mMax)) * (((z + 1) / 2) ^ m) := by
  have hsc : m2tRowZ mMax m =
      chebScaleZ ((2 ^ (2 * (mMax - m)) : ℕ) : ℤ) ((m2tUnitNat m).map Int.ofNat) := by
    unfold m2tRowZ
    induction (m2tUnitNat m) with
    | nil => rfl
    | cons x xt ih =>
        dsimp only [List.map, chebScaleZ]
        rw [ih]
        push_cast; rfl
  rw [hsc, evalChebZ_chebScaleZ, evalChebZ_m2tUnitNat]
  push_cast
  rw [← mul_assoc, ← pow_add]
  congr 2; omega

private def buildM2TRowsLoop (limM bmPlus2 mMax rowL1 : Nat) (fuel0 m0 vPrev0 : Nat)
    (acc0 : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  @Nat.rec (fun _ => Nat → Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat))
    (fun _ _ acc => bsRevPlain acc [])
    (fun _ ih m vPrev acc =>
      let c0 := vPrev % limM
      let vCur := bmPlus2 * vPrev + vPrev / limM + c0 * limM
      let shPow := bsFastPow2 (2 * (mMax - m))
      let rowSalt := 2 * m + 1
      ih (m + 1) vCur ((vCur * shPow + rowSalt, rowSalt, rowL1 + rowSalt) :: acc))
    fuel0 m0 vPrev0 acc0

private lemma bsBuildM2TRowsGMPAux_eq_loop (limM bmPlus2 mMax rowL1 : Nat) (fuel : Nat) :
    ∀ (m vPrev : Nat) (acc : List (Nat × Nat × Nat)),
      bsBuildM2TRowsGMPAux limM bmPlus2 mMax rowL1 fuel m vPrev acc =
        buildM2TRowsLoop limM bmPlus2 mMax rowL1 fuel m vPrev acc := by
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
      intro m vPrev acc
      unfold bsBuildM2TRowsGMPAux buildM2TRowsLoop
      dsimp only [Nat.rec]
      have hmod : Nat.mod vPrev limM = vPrev % limM := rfl
      have hdiv : Nat.div vPrev limM = vPrev / limM := rfl
      rw [hmod, hdiv]
      simp only [bsForceNatOpt_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      exact ih (m + 1) _ _

private lemma bsBuildM2TRowsGMPAux_spec (limM mMax : ℕ) (hlim : 2 ^ (2 * mMax) < limM) :
    let rowL1 := 2 ^ (2 * mMax)
    ∀ (fuel idx vPrev : ℕ) (acc : List (Nat × Nat × Nat)),
      idx + fuel = mMax →
      acc.length = idx →
      vPrev = packNat limM (m2tUnitNat idx) →
      (∀ j < idx,
        let r := acc.reverse.getD j (0, 0, 0)
        r.2.1 = 2 * (j + 1) + 1 ∧
        r.2.2 = rowL1 + (2 * (j + 1) + 1) ∧
        PackedVecSum limM (m2tRowZ mMax (j + 1)) r.1 r.2.1 r.2.2 r.2.1) →
      let out := bsBuildM2TRowsGMPAux limM (limM + 2) mMax rowL1 fuel (idx + 1) vPrev acc
      out.length = mMax ∧
      ∀ j < mMax,
        let r := out.getD j (0, 0, 0)
        r.2.1 = 2 * (j + 1) + 1 ∧
        r.2.2 = rowL1 + (2 * (j + 1) + 1) ∧
        PackedVecSum limM (m2tRowZ mMax (j + 1)) r.1 r.2.1 r.2.2 r.2.1 := by
  intro rowL1 fuel
  simp only [bsBuildM2TRowsGMPAux_eq_loop]
  induction fuel with
  | zero =>
      intro idx vPrev acc htot hlen _ hacc
      simp only [Nat.add_zero] at htot; subst htot
      have hz0 : buildM2TRowsLoop limM (limM + 2) idx rowL1 0 (idx + 1) vPrev acc = bsRevPlain acc [] := rfl
      rw [hz0, bsRevPlain_eq, List.append_nil]
      exact ⟨by rw [List.length_reverse]; exact hlen, hacc⟩
  | succ fuel' ih =>
      intro idx vPrev acc htot hlen hvPrev hacc
      have hidx_lt : idx < mMax := by omega
      have hsum_prev : sListSumNat (m2tUnitNat idx) < limM := by
        rw [sListSumNat_m2tUnitNat]
        exact (Nat.pow_le_pow_right (by norm_num) (by omega : 2 * idx ≤ 2 * mMax)).trans_lt hlim
      set vCur := (limM + 2) * vPrev + vPrev / limM + (vPrev % limM) * limM
      have hvCur_pack : vCur = packNat limM (m2tUnitNat (idx + 1)) := by
        dsimp [m2tUnitNat]
        rw [packNat_vecAddNat, packNat_map_mul, packNat_mul2ZNat hsum_prev, ← hvPrev]
        unfold bsMul2ZPacked
        have hmod : Nat.mod vPrev limM = vPrev % limM := rfl
        have hdiv : Nat.div vPrev limM = vPrev / limM := rfl
        dsimp [vCur]
        rw [hmod, hdiv]
        try simp only [Nat.add_eq, Nat.mul_eq]
        ring
      set shPow := bsFastPow2 (2 * (mMax - (idx + 1)))
      have hsh_eq : shPow = 2 ^ (2 * (mMax - (idx + 1))) := bsFastPow2_eq _
      set dsScaled := (m2tUnitNat (idx + 1)).map (shPow * ·)
      have hpack_sc : vCur * shPow = packNat limM dsScaled := by
        dsimp [dsScaled]; rw [packNat_map_mul, ← hvCur_pack, mul_comm]
      have hsum_sc : sListSumNat dsScaled = rowL1 := by
        dsimp [dsScaled, rowL1]
        rw [sListSumNat_map_mul, sListSumNat_m2tUnitNat, hsh_eq, ← pow_add]
        congr 1; omega
      set rowSalt := 2 * (idx + 1) + 1
      have hrow_pv0 : PackedVecSum limM (m2tRowZ mMax (idx + 1)) (vCur * shPow) 0 rowL1 0 := by
        refine ⟨dsScaled, [], hpack_sc, rfl, by rw [hsum_sc], le_rfl, fun i => ?_⟩
        have h0 : ([] : List ℕ).getD i 0 = 0 := by cases i <;> rfl
        rw [h0, Int.ofNat_zero, sub_zero]
        unfold m2tRowZ
        rw [← hsh_eq, getD_map_ofNat]
      have hrow_pv := hrow_pv0.addSalt0 rowSalt
      simp only [Nat.zero_add] at hrow_pv
      dsimp only [buildM2TRowsLoop]
      refine ih (idx + 1) vCur ((vCur * shPow + rowSalt, rowSalt, rowL1 + rowSalt) :: acc)
        (by omega) (by simp [hlen]) hvCur_pack ?_
      intro j hj
      rw [List.reverse_cons]
      by_cases hj_lt : j < idx
      · rw [List.getD_append _ _ _ j (by simp [hlen]; omega)]
        exact hacc j hj_lt
      · have hj_eq : j = idx := by omega
        subst j
        rw [List.getD_append_right _ _ _ idx (by simp [hlen])]
        have hsub0 : idx - acc.reverse.length = 0 := by simp [hlen]
        rw [hsub0]
        exact ⟨rfl, rfl, hrow_pv⟩

private def buildDensLoop (fuel0 m0 factM0 : Nat) (acc0 : List Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → Nat → List Nat → List Nat)
    (fun _ _ acc => bsRevPlain acc [])
    (fun _ ih m factM acc => ih (m + 1) (factM * (m + 1)) ((125 * factM) :: acc))
    fuel0 m0 factM0 acc0

private lemma bsBuildDensAux_eq_loop (fuel : Nat) :
    ∀ (m factM : Nat) (acc : List Nat),
      bsBuildDensAux fuel m factM acc = buildDensLoop fuel m factM acc := by
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
      intro m factM acc
      unfold bsBuildDensAux
      have hs : buildDensLoop (fuel + 1) m factM acc =
          buildDensLoop fuel (m + 1) (factM * (m + 1)) ((125 * factM) :: acc) := rfl
      rw [hs]
      dsimp only [Nat.rec]
      rw [bsForceNatOpt_eq, bsForceNatOpt_eq]
      dsimp only [bsNormPairList.match_1]
      simp only [Nat.mul_eq, Nat.add_eq]
      exact ih (m + 1) (factM * (m + 1)) ((125 * factM) :: acc)

private lemma bsBuildDensAux_spec (fuel : ℕ) :
    ∀ (m : ℕ) (acc : List ℕ),
      acc = ((List.range (m - 1)).map (fun j => 125 * (j + 1).factorial)).reverse →
      1 ≤ m →
      bsBuildDensAux fuel m m.factorial acc =
        (List.range (m - 1 + fuel)).map (fun j => 125 * (j + 1).factorial) := by
  induction fuel with
  | zero =>
      intro m acc hacc _
      rw [bsBuildDensAux_eq_loop]
      have hz0 : buildDensLoop 0 m m.factorial acc = bsRevPlain acc [] := rfl
      rw [hz0, bsRevPlain_eq, List.append_nil, hacc, List.reverse_reverse, Nat.add_zero]
  | succ fuel ih =>
      intro m acc hacc hm1
      rw [bsBuildDensAux_eq_loop]
      have hs : buildDensLoop (fuel + 1) m m.factorial acc =
          buildDensLoop fuel (m + 1) (m.factorial * (m + 1)) ((125 * m.factorial) :: acc) := rfl
      rw [hs, ← bsBuildDensAux_eq_loop]
      have hfact : m.factorial * (m + 1) = (m + 1).factorial := by
        rw [Nat.factorial_succ, mul_comm]
      rw [hfact]
      have hsub : (m + 1) - 1 = (m - 1) + 1 := by omega
      have hacc' : (125 * m.factorial) :: acc =
          ((List.range ((m + 1) - 1)).map (fun j => 125 * (j + 1).factorial)).reverse := by
        rw [hsub, List.range_succ, List.map_append, List.map_singleton, List.reverse_append, hacc]
        have : m - 1 + 1 = m := by omega
        rw [this]; rfl
      rw [ih (m + 1) ((125 * m.factorial) :: acc) hacc' (by omega)]
      congr 2; omega

/-! ### `ValidMonomCtx`, `exists_bsMkMonomFastCtxOpt`, `ValidMonomPM` & `bsApplyMonomSumFast` -/

def ValidMonomCtx (ctx : BSMonomFastCtx) : Prop :=
  let mMax := 2 * ctx.nIn - 1
  let colCap := 6 ^ (ctx.nIn - 1) * (ctx.nIn - 1).factorial + 3
  let sJCap := 2 ^ 120 * colCap + ctx.nIn * 1073741789 + 3
  let sCPCap := 40 * (2 * sJCap * sJCap + 1073741789)
  let qmCap := (132 * 40 * (2 ^ 240) * (6 ^ (2 * ctx.nIn - 2)) * (2 ^ 64)) / 125 + 1
  let sMPCap := mMax * (qmCap * (2 ^ (2 * mMax) + (2 * mMax + 1)) + 1073741789)
  0 < ctx.nIn ∧
  ValidSplit ctx.limC ctx.splitC ∧
  ValidSplit ctx.limM ctx.splitM ∧
  sJCap < ctx.limC ∧
  sCPCap < ctx.limC ∧
  sMPCap < ctx.limM ∧
  ctx.t2mFactCols.length = ctx.nIn ∧
  (∀ r < ctx.nIn,
    let q := ctx.t2mFactCols.getD r (0, 0, 0, 0)
    PackedVecSum ctx.limC (t2mFactColZ r) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
    q.2.2.1 ≤ colCap ∧ q.2.2.2 ≤ colCap) ∧
  ctx.dens = (List.range mMax).map (fun j => 125 * (j + 1).factorial) ∧
  ctx.m2tRows.length = mMax ∧
  ∀ j < mMax,
    let r := ctx.m2tRows.getD j (0, 0, 0)
    r.2.1 = 2 * (j + 1) + 1 ∧
    r.2.2 = 2 ^ (2 * mMax) + (2 * (j + 1) + 1) ∧
    PackedVecSum ctx.limM (m2tRowZ mMax (j + 1)) r.1 r.2.1 r.2.2 r.2.1

theorem exists_bsMkMonomFastCtxOpt {nIn bC bM : ℕ}
    [hSC : HasValidSalt (bsFastPow2 bC) 192] [hSM : HasValidSalt (bsFastPow2 bM) 192]
    (hnIn : 0 < nIn)
    (hCapC1 : 2 ^ 120 * (6 ^ (nIn - 1) * (nIn - 1).factorial + 3) + nIn * 1073741789 + 3 < 2 ^ bC)
    (hCapC2 : 40 * (2 * (2 ^ 120 * (6 ^ (nIn - 1) * (nIn - 1).factorial + 3) + nIn * 1073741789 + 3) ^ 2 + 1073741789) < 2 ^ bC)
    (hCapM : (2 * nIn - 1) * (((132 * 40 * (2 ^ 240) * (6 ^ (2 * nIn - 2)) * (2 ^ 64)) / 125 + 1) *
              (2 ^ (2 * (2 * nIn - 1)) + (2 * (2 * nIn - 1) + 1)) + 1073741789) < 2 ^ bM) :
    ∃ ctx : BSMonomFastCtx, bsMkMonomFastCtxOpt nIn bC bM = some ctx ∧ ValidMonomCtx ctx := by
  rw [bsMkMonomFastCtxOpt.eq_1]
  rw [bsForceNatOpt_eq, fOptBind_some, bsForceNatOpt_eq, fOptBind_some]
  rcases @exists_bsMkSplitPowOpt (bsFastPow2 bC) hSC with ⟨splitC, hspC_eq, hspC_val⟩
  rcases @exists_bsMkSplitPowOpt (bsFastPow2 bM) hSM with ⟨splitM, hspM_eq, hspM_val⟩
  rw [hspC_eq, fOptBind_some, hspM_eq, fOptBind_some]
  dsimp only []
  rw [bsForceNatOpt_eq, fOptBind_some]
  let limC := bsFastPow2 bC
  let limM := bsFastPow2 bM
  have hlimC : limC = 2 ^ bC := bsFastPow2_eq bC
  have hlimM : limM = 2 ^ bM := bsFastPow2_eq bM
  have hfacts : bsBuildFactsAux nIn 0 1 [] = (List.range nIn).map Nat.factorial := by
    simpa using bsBuildFactsAux_spec nIn 0 [] rfl
  have ht2m : (bsBuildT2MFactColsAux limC (bsBuildFactsAux nIn 0 1 []) nIn 0 [1] [1, 2] []).length = nIn ∧
      ∀ r < nIn,
        let q := (bsBuildT2MFactColsAux limC (bsBuildFactsAux nIn 0 1 []) nIn 0 [1] [1, 2] []).getD r (0, 0, 0, 0)
        PackedVecSum limC (t2mFactColZ r) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        q.2.2.1 ≤ 6 ^ (nIn - 1) * (nIn - 1).factorial + 3 ∧
        q.2.2.2 ≤ 6 ^ (nIn - 1) * (nIn - 1).factorial + 3 := by
    rw [hfacts]
    exact bsBuildT2MFactColsAux_spec limC nIn nIn 0 [1] [1, 2] []
      (Nat.zero_add nIn) rfl (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩)
      (fun _ h => absurd h (Nat.not_lt_zero _))
  let mMax := 2 * nIn - 1
  have hmMax_def : Nat.sub (Nat.mul 2 nIn) 1 = mMax := rfl
  have hmMax_pos : 0 < mMax :=
    Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (Nat.mul_le_mul_left 2 hnIn))
  have hrowL1 : bsFastPow2 (Nat.mul 2 (Nat.sub (Nat.mul 2 nIn) 1)) = 2 ^ (2 * mMax) :=
    bsFastPow2_eq (2 * mMax)
  have hrowL1_lt : 2 ^ (2 * mMax) < limM := by
    rw [hlimM]
    have h1 : 2 ^ (2 * mMax) ≤ 1 * (1 * (2 ^ (2 * mMax) + (2 * mMax + 1)) + 1073741789) := by
      simp only [Nat.one_mul]; exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
    calc 2 ^ (2 * mMax)
        ≤ 1 * (1 * (2 ^ (2 * mMax) + (2 * mMax + 1)) + 1073741789) := h1
      _ ≤ mMax * (((132 * 40 * (2 ^ 240) * (6 ^ (2 * nIn - 2)) * (2 ^ 64)) / 125 + 1) *
            (2 ^ (2 * mMax) + (2 * mMax + 1)) + 1073741789) :=
          Nat.mul_le_mul hmMax_pos
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)) _)
      _ < 2 ^ bM := hCapM
  have hm2t : (bsBuildM2TRowsGMPAux limM (Nat.add limM 2) (Nat.sub (Nat.mul 2 nIn) 1)
        (bsFastPow2 (Nat.mul 2 (Nat.sub (Nat.mul 2 nIn) 1))) (Nat.sub (Nat.mul 2 nIn) 1) 1 1 []).length = mMax ∧
      ∀ j < mMax,
        let r := (bsBuildM2TRowsGMPAux limM (Nat.add limM 2) (Nat.sub (Nat.mul 2 nIn) 1)
          (bsFastPow2 (Nat.mul 2 (Nat.sub (Nat.mul 2 nIn) 1))) (Nat.sub (Nat.mul 2 nIn) 1) 1 1 []).getD j (0, 0, 0)
        r.2.1 = 2 * (j + 1) + 1 ∧
        r.2.2 = 2 ^ (2 * mMax) + (2 * (j + 1) + 1) ∧
        PackedVecSum limM (m2tRowZ mMax (j + 1)) r.1 r.2.1 r.2.2 r.2.1 := by
    rw [hrowL1, hmMax_def]
    have hadd2 : Nat.add limM 2 = limM + 2 := rfl
    rw [hadd2]
    exact bsBuildM2TRowsGMPAux_spec limM mMax hrowL1_lt mMax 0 1 []
      (Nat.zero_add mMax) rfl (by simp [m2tUnitNat, packNat])
      (fun _ h => absurd h (Nat.not_lt_zero _))
  have hdens : bsBuildDensAux (Nat.sub (Nat.mul 2 nIn) 1) 1 1 [] =
      (List.range mMax).map (fun j => 125 * (j + 1).factorial) := by
    rw [hmMax_def]; simpa using bsBuildDensAux_spec mMax 1 [] rfl le_rfl
  cases hc_sp : bsBuildT2MFactColsAux limC (bsBuildFactsAux nIn 0 1 []) nIn 0 [1] [1, 2] [] with
  | nil =>
      rw [hc_sp] at ht2m
      have h0 : 0 = nIn := ht2m.1
      exact absurd (h0 ▸ hnIn) (Nat.lt_irrefl 0)
  | cons c0 cs =>
      cases hr_sp : bsBuildM2TRowsGMPAux limM (Nat.add limM 2) (Nat.sub (Nat.mul 2 nIn) 1)
          (bsFastPow2 (Nat.mul 2 (Nat.sub (Nat.mul 2 nIn) 1))) (Nat.sub (Nat.mul 2 nIn) 1) 1 1 [] with
      | nil =>
          rw [hr_sp] at hm2t
          have h0 : 0 = mMax := hm2t.1
          exact absurd (h0 ▸ hmMax_pos) (Nat.lt_irrefl 0)
      | cons r0 rs =>
          cases hd_sp : bsBuildDensAux (Nat.sub (Nat.mul 2 nIn) 1) 1 1 [] with
          | nil =>
              have hlen0 : mMax = 0 := by
                have := congrArg List.length hdens; rw [hd_sp] at this; simpa using this.symm
              exact absurd (hlen0 ▸ hmMax_pos) (Nat.lt_irrefl 0)
          | cons d0 ds =>
              dsimp only [bsMkMonomFastCtxOpt.match_1]
              refine ⟨_, rfl, ?_⟩
              dsimp only [ValidMonomCtx]
              rw [← hc_sp, ← hr_sp, ← hd_sp]
              refine ⟨hnIn, hspC_val, hspM_val, ?_, ?_, ?_, ht2m.1, ht2m.2, hdens, hm2t.1, hm2t.2⟩
              · rw [bsFastPow2_eq]; exact hCapC1
              · rw [bsFastPow2_eq]
                have hsq : ∀ u : ℕ, 2 * u * u = 2 * u ^ 2 := fun u => by ring
                rw [hsq]
                exact hCapC2
              · rw [bsFastPow2_eq]; exact hCapM

/-- Pre-multiplied 1D kernel invariant for `BSMonomPM` wrt `ctx : BSMonomFastCtx` and `J : ℝ → ℝ`. -/
def ValidMonomPM (ctx : BSMonomFastCtx) (pm : BSMonomPM) (J : ℝ → ℝ) : Prop :=
  let colCap := 6 ^ (ctx.nIn - 1) * (ctx.nIn - 1).factorial + 3
  let sJCap := 2 ^ 120 * colCap + ctx.nIn * 1073741789 + 3
  ∃ j88 : List ℤ,
    j88.length ≤ ctx.nIn ∧
    chebL1Nat j88 ≤ 2 ^ 120 ∧
    InChebTube 88 α49 j88 pm.eJ J ∧
    (∫ u in (0 : ℝ)..α49, |J u|) ≤ (pm.l1J : ℝ) * ((2 : ℝ)⁻¹ ^ 88) ∧
    pm.okJ = true ∧
    pm.sJP ≤ sJCap ∧
    pm.sJN ≤ sJCap ∧
    PackedVecSum ctx.limC (linCombVecZ j88 ((List.range ctx.nIn).map t2mFactColZ))
      pm.jP pm.jN pm.sJP pm.sJN

theorem exists_bsMkMonomPMFastOpt {ctx : BSMonomFastCtx} (hctx : ValidMonomCtx ctx)
    {tJ : List BSInt × Nat} {J : ℝ → ℝ}
    (hJ : InBSTube1D 88 α49 tJ J)
    (hl1 : bsL1 (tJ.1.take ctx.nIn) ≤ 2 ^ 120) :
    ∃ pm : BSMonomPM, bsMkMonomPMFastOpt ctx tJ = some pm ∧ ValidMonomPM ctx pm J := by
  rcases ctx with ⟨nIn, limC, limM, splitC, splitM, t2mFactCols, dens, m2tRows⟩
  rcases hctx with ⟨hnIn, hspC, hspM, hsJ_lt, hsCP_lt, hsMP_lt, ht2m_len, ht2m_cols, hdens, hm2t_len, hm2t_rows⟩
  dsimp only [ValidMonomCtx] at ht2m_len ht2m_cols hsJ_lt hl1 ⊢
  unfold bsMkMonomPMFastOpt
  dsimp only [bsMkMonomPMFastOpt.match_1]
  have htr : InBSTube1D 88 α49 (bsTubeTrunc nIn tJ) J := by
    have hz := (hJ.toZ α49_pos).trunc nIn
    refine hz.to1D α49_pos hJ.1 fun x _ => ?_
    have : α49 * (2 * (x / α49) - 1 + 1) / 2 = x := by field_simp [α49_pos.ne']; ring
    rw [this]
  rcases hEqTr : bsTubeTrunc nIn tJ with ⟨j88BS, eJRaw⟩
  rw [hEqTr] at htr
  have hj88_map : j88BS.map toIntBS = (tJ.1.map toIntBS).take nIn := by
    have h1 : j88BS = (bsTubeTrunc nIn tJ).1 := by rw [hEqTr]
    rw [h1]; unfold bsTubeTrunc
    simp only [fOptBind_bsForceTube1DOpt_fst_map, bsNormList_map_toIntBS, bsListTake_eq, List.map_take]
  have hj88_len : (j88BS.map toIntBS).length ≤ nIn := by
    rw [hj88_map]; exact List.length_take_le nIn _
  have hj88_l1 : bsL1 j88BS ≤ 2 ^ 120 := by
    rw [bsL1_eq, hj88_map, ← List.map_take, ← bsL1_eq]; exact hl1
  set colCap := 6 ^ (nIn - 1) * (nIn - 1).factorial + 3
  set vCols := (List.range nIn).map t2mFactColZ
  have hv_len : t2mFactCols.length = vCols.length := by simp [vCols, ht2m_len]
  have hAcc := bsAccumPacked_spec limC colCap j88BS t2mFactCols vCols hv_len
    (fun k hk => by
      have hk' : k < nIn := by rwa [← ht2m_len]
      have hgv : vCols.getD k [] = t2mFactColZ k := by
        rw [List.getD_eq_getElem _ _ (by simp [vCols, hk'])]; simp [vCols]
      rw [hgv]; exact ht2m_cols k hk')
  rcases hEqAcc : bsAccumPacked j88BS t2mFactCols 0 0 0 0 with ⟨pPRaw, pNRaw, sPRaw, sNRaw⟩
  rw [hEqAcc] at hAcc
  rcases hAcc with ⟨hPV, hsP_le, hsN_le⟩
  have hjBS_len : j88BS.length ≤ nIn := by rw [← List.length_map toIntBS]; exact hj88_len
  have hsP_cap : sPRaw ≤ 2 ^ 120 * colCap + nIn * 1073741789 + 3 := by
    calc sPRaw ≤ bsL1 j88BS * colCap + j88BS.length * 1073741789 + 3 := hsP_le
      _ ≤ 2 ^ 120 * colCap + nIn * 1073741789 + 3 :=
          Nat.add_le_add_right
            (Nat.add_le_add (Nat.mul_le_mul_right _ hj88_l1) (Nat.mul_le_mul_right _ hjBS_len)) 3
  have hsN_cap : sNRaw ≤ 2 ^ 120 * colCap + nIn * 1073741789 + 3 := by
    calc sNRaw ≤ bsL1 j88BS * colCap + j88BS.length * 1073741789 + 3 := hsN_le
      _ ≤ 2 ^ 120 * colCap + nIn * 1073741789 + 3 :=
          Nat.add_le_add_right
            (Nat.add_le_add (Nat.mul_le_mul_right _ hj88_l1) (Nat.mul_le_mul_right _ hjBS_len)) 3
  have hok_true : (Nat.blt sPRaw limC && Nat.blt sNRaw limC) = true := by
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt hsP_cap hsJ_lt)),
           Nat.ble_eq.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt hsN_cap hsJ_lt))⟩
  dsimp only [bsForceTube1DOpt.match_3, bsSaltColsMod4.match_1, bsForceNatOpt_eq, fOptBind_some]
  rw [hok_true]
  dsimp only [bsNormList.match_1, bsForceNatOpt_eq, fOptBind_some]
  refine ⟨_, rfl, ⟨j88BS.map toIntBS, hj88_len, ?_, htr, ?_, rfl, hsP_cap, hsN_cap, hPV⟩⟩
  · rwa [← bsL1_eq]
  · simp only [Nat.mul_eq, Nat.add_eq]
    set l1JF := bsCeilDiv (132 * (bsL1 j88BS + eJRaw)) 125
    calc (∫ u in (0 : ℝ)..α49, |J u|)
        ≤ ∫ _ in (0 : ℝ)..α49, (((bsL1 j88BS + eJRaw : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
          refine intervalIntegral.integral_mono_on α49_pos.le
            (htr.1.abs.intervalIntegrable 0 α49) intervalIntegrable_const (fun u hu => ?_)
          rw [bsL1_eq]; exact htr.sup_le α49_pos hu
      _ = α49 * (((bsL1 j88BS + eJRaw : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ = (((132 * (bsL1 j88BS + eJRaw) : ℕ) : ℝ) / (125 : ℝ)) * ((2 : ℝ)⁻¹ ^ 88) := by
          unfold α49; push_cast; ring
      _ ≤ (l1JF : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
          dsimp [l1JF]; rw [bsCeilDiv_eq]
          exact mul_le_mul_of_nonneg_right (le_ceilDivNat (by norm_num)) (by positivity)

/-! ### Exact Polynomial Convolution Identity & `bsSumM2TFused` Soundness -/

private lemma evalChebScaled_eq_monom_sum {nIn : ℕ} {cs : List ℤ} (hlen : cs.length ≤ nIn)
    (x : ℝ) :
    evalChebScaled 88 α49 cs x =
      ((2 : ℝ)⁻¹ ^ 88) *
        ∑ a ∈ Finset.range nIn,
          (((linCombVecZ cs ((List.range nIn).map t2mFactColZ)).getD a 0 : ℝ) /
            (a.factorial : ℝ)) * (x / α49) ^ a := by
  unfold evalChebScaled
  congr 1
  have hu : 2 * (x / α49) - 1 = 2 * (x / α49) - 1 := rfl
  rw [evalChebZ_sum_range nIn cs (2 * (x / α49) - 1) hlen]
  trans ∑ r ∈ Finset.range nIn, ∑ a ∈ Finset.range nIn,
      (cs.getD r 0 : ℝ) * (((t2mFactColZ r).getD a 0 : ℝ) / (a.factorial : ℝ)) * (x / α49) ^ a
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < nIn := Finset.mem_range.mp hr
    rw [← eval_t2mMag_chebT r (x / α49)]
    have hpad : ∑ a ∈ Finset.range (r + 1),
          ((-1 : ℝ) ^ (r + a)) * (t2mMag r a : ℝ) * (x / α49) ^ a =
        ∑ a ∈ Finset.range nIn,
          (((t2mFactColZ r).getD a 0 : ℝ) / (a.factorial : ℝ)) * (x / α49) ^ a := by
      have hn : nIn = (r + 1) + (nIn - (r + 1)) := by omega
      conv_rhs => rw [hn, Finset.sum_range_add]
      have htail : ∑ j ∈ Finset.range (nIn - (r + 1)),
            (((t2mFactColZ r).getD (r + 1 + j) 0 : ℝ) / ((r + 1 + j).factorial : ℝ)) *
              (x / α49) ^ (r + 1 + j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [getD_t2mFactColZ, t2mMag_eq_zero_of_gt r (r + 1 + j) (by omega)]; simp
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [getD_t2mFactColZ]
      have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      field_simp [hfa]
    rw [hpad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [getD_linCombVecZ]
    have hmin : min cs.length ((List.map t2mFactColZ (List.range nIn)).length) = cs.length := by
      simp [hlen]
    rw [hmin]
    have htrunc : ∑ r ∈ Finset.range cs.length,
          cs.getD r 0 * (((List.map t2mFactColZ (List.range nIn)).getD r []).getD a 0) =
        ∑ r ∈ Finset.range nIn, cs.getD r 0 * (t2mFactColZ r).getD a 0 := by
      have hn : nIn = cs.length + (nIn - cs.length) := by omega
      conv_rhs => rw [hn, Finset.sum_range_add]
      have htail : ∑ j ∈ Finset.range (nIn - cs.length),
          cs.getD (cs.length + j) 0 * (t2mFactColZ (cs.length + j)).getD a 0 = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hout : cs.getD (cs.length + j) 0 = 0 := by
          have : ∀ (ys : List ℤ) (idx : ℕ), ys.length ≤ idx → ys.getD idx 0 = 0 := by
            intro ys; induction ys with
            | nil => intro idx _; cases idx <;> rfl
            | cons _ yt ih => intro idx h; cases idx with | zero => simp at h | succ i => exact ih i (by simp at h; omega)
          exact this cs _ (by omega)
        rw [hout, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_lt : r < nIn := Nat.lt_of_lt_of_le (Finset.mem_range.mp hr) hlen
      rw [List.getD_eq_getElem (List.map t2mFactColZ (List.range nIn)) [] (by simp [hr_lt])]
      simp
    rw [htrunc]; push_cast
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring

private lemma conv0_poly_eq_cauchy {nIn : ℕ} (hnIn : 0 < nIn) {j88 cP : List ℤ}
    (hj_len : j88.length ≤ nIn) (hp_len : cP.length ≤ nIn)
    {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    let jFact := linCombVecZ j88 ((List.range nIn).map t2mFactColZ)
    let pFact := linCombVecZ cP ((List.range nIn).map t2mFactColZ)
    let mMax := 2 * nIn - 1
    conv0 (evalChebScaled 88 α49 j88) (evalChebScaled 88 α49 cP) (α49 * (z + 1) / 2) =
      ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ (152 + 2 * mMax)) *
        ∑ idx ∈ Finset.range mMax,
          (((132 * (polyMulZ jFact pFact).getD idx 0 * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
            ((125 * (idx + 1).factorial : ℕ) : ℝ)) *
            evalChebZ (m2tRowZ mMax (idx + 1)) z := by
  intro jFact pFact mMax
  set w := (z + 1) / 2
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hτ0 : 0 ≤ α49 * (z + 1) / 2 := by have := α49_pos; nlinarith
  have hτ_eq : α49 * (z + 1) / 2 = α49 * w := by dsimp [w]; ring
  unfold conv0
  simp only [hτ0, ↓reduceIte, hτ_eq]
  -- Change of variables x = α49 * s on [0, α49 * w]:
  have hchg : (∫ x in (0 : ℝ)..(α49 * w),
        evalChebScaled 88 α49 j88 x * evalChebScaled 88 α49 cP (α49 * w - x)) =
      α49 * ∫ s in (0 : ℝ)..w,
        evalChebScaled 88 α49 j88 (α49 * s) *
          evalChebScaled 88 α49 cP (α49 * (w - s)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => evalChebScaled 88 α49 j88 x * evalChebScaled 88 α49 cP (α49 * w - x))
      α49_pos.ne' (a := 0) (b := w)
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hinv : α49 * (α49⁻¹ * ∫ x in (0 : ℝ)..(α49 * w),
        evalChebScaled 88 α49 j88 x * evalChebScaled 88 α49 cP (α49 * w - x)) =
        ∫ x in (0 : ℝ)..(α49 * w),
          evalChebScaled 88 α49 j88 x * evalChebScaled 88 α49 cP (α49 * w - x) := by
      rw [← mul_assoc, mul_inv_cancel₀ α49_pos.ne', one_mul]
    rw [← hinv, ← hcomp]
    congr 1; refine intervalIntegral.integral_congr fun s _ => ?_
    have : α49 * w - α49 * s = α49 * (w - s) := by ring
    rw [this]
  rw [hchg]
  have hexp_integrand : (fun s : ℝ =>
        evalChebScaled 88 α49 j88 (α49 * s) * evalChebScaled 88 α49 cP (α49 * (w - s))) =
      fun s : ℝ => ((2 : ℝ)⁻¹ ^ 176) *
        ∑ a ∈ Finset.range nIn, ∑ b ∈ Finset.range nIn,
          (((jFact.getD a 0 : ℝ) * (pFact.getD b 0 : ℝ)) /
            ((a.factorial * b.factorial : ℕ) : ℝ)) * (s ^ a * (w - s) ^ b) := by
    ext s
    rw [evalChebScaled_eq_monom_sum hj_len (α49 * s),
        evalChebScaled_eq_monom_sum hp_len (α49 * (w - s))]
    have hs1 : α49 * s / α49 = s := mul_div_cancel_left₀ s α49_pos.ne'
    have hs2 : α49 * (w - s) / α49 = w - s := mul_div_cancel_left₀ (w - s) α49_pos.ne'
    rw [hs1, hs2]
    have hpow176 : ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ 88) = (2 : ℝ)⁻¹ ^ 176 := by
      rw [← pow_add]
    calc (((2 : ℝ)⁻¹ ^ 88) * ∑ a ∈ Finset.range nIn,
            ((jFact.getD a 0 : ℝ) / (a.factorial : ℝ)) * s ^ a) *
          (((2 : ℝ)⁻¹ ^ 88) * ∑ b ∈ Finset.range nIn,
            ((pFact.getD b 0 : ℝ) / (b.factorial : ℝ)) * (w - s) ^ b)
        = ((2 : ℝ)⁻¹ ^ 176) *
            ((∑ a ∈ Finset.range nIn, ((jFact.getD a 0 : ℝ) / (a.factorial : ℝ)) * s ^ a) *
             (∑ b ∈ Finset.range nIn, ((pFact.getD b 0 : ℝ) / (b.factorial : ℝ)) * (w - s) ^ b)) := by
          rw [← hpow176]; ring
      _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          push_cast; ring
  rw [hexp_integrand, intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
  · trans α49 * (((2 : ℝ)⁻¹ ^ 176) *
        ∑ a ∈ Finset.range nIn, ∑ b ∈ Finset.range nIn,
          (((jFact.getD a 0 : ℝ) * (pFact.getD b 0 : ℝ)) /
            (((a + b + 1).factorial : ℕ) : ℝ)) * w ^ (a + b + 1))
    · congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [intervalIntegral.integral_const_mul]
        have hbeta := beta_integral_unit b a w
        have hfab : (((a + b + 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfa_fb : ((a.factorial * b.factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b))
        have hint_val : (∫ s in (0 : ℝ)..w, s ^ a * (w - s) ^ b) =
            (((a.factorial * b.factorial : ℕ) : ℝ) * w ^ (a + b + 1)) /
              (((a + b + 1).factorial : ℕ) : ℝ) := by
          rw [eq_div_iff hfab, mul_comm]; exact hbeta
        rw [hint_val]
        field_simp [hfa_fb, hfab]
      · intro b _
        exact (continuous_const.mul ((continuous_pow a).mul
          ((continuous_const.sub continuous_id).pow b))).intervalIntegrable 0 w
    · -- Group double sum over (a, b) ∈ range nIn × range nIn by idx = a + b < mMax:
      have hdouble_eq_cauchy :
          ∑ a ∈ Finset.range nIn, ∑ b ∈ Finset.range nIn,
            (((jFact.getD a 0 : ℝ) * (pFact.getD b 0 : ℝ)) /
              (((a + b + 1).factorial : ℕ) : ℝ)) * w ^ (a + b + 1) =
          ∑ idx ∈ Finset.range mMax,
            (((polyMulZ jFact pFact).getD idx 0 : ℝ) /
              (((idx + 1).factorial : ℕ) : ℝ)) * w ^ (idx + 1) := by
        have hjF_zero : ∀ a ≥ nIn, jFact.getD a 0 = 0 := by
          intro a ha
          rw [getD_linCombVecZ]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_lt : r < nIn := by
            have := Finset.mem_range.mp hr; simp at this; omega
          rw [List.getD_eq_getElem (List.map t2mFactColZ (List.range nIn)) [] (by simp [hr_lt])]
          simp only [List.getElem_map, List.getElem_range]
          have hR0 : ((t2mFactColZ r).getD a 0 : ℝ) = 0 := by
            rw [getD_t2mFactColZ, t2mMag_eq_zero_of_gt r a (by omega)]; simp
          have hz0 : (t2mFactColZ r).getD a 0 = 0 := by exact_mod_cast hR0
          rw [hz0, mul_zero]
        have hpF_zero : ∀ b ≥ nIn, pFact.getD b 0 = 0 := by
          intro b hb
          rw [getD_linCombVecZ]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_lt : r < nIn := by
            have := Finset.mem_range.mp hr; simp at this; omega
          rw [List.getD_eq_getElem (List.map t2mFactColZ (List.range nIn)) [] (by simp [hr_lt])]
          simp only [List.getElem_map, List.getElem_range]
          have hR0 : ((t2mFactColZ r).getD b 0 : ℝ) = 0 := by
            rw [getD_t2mFactColZ, t2mMag_eq_zero_of_gt r b (by omega)]; simp
          have hz0 : (t2mFactColZ r).getD b 0 = 0 := by exact_mod_cast hR0
          rw [hz0, mul_zero]
        trans ∑ idx ∈ Finset.range mMax,
            (∑ a ∈ Finset.range (idx + 1),
              (jFact.getD a 0 : ℝ) * (pFact.getD (idx - a) 0 : ℝ)) /
              (((idx + 1).factorial : ℕ) : ℝ) * w ^ (idx + 1)
        · -- Reindex (a, b) -> (a, idx = a + b):
          trans ∑ a ∈ Finset.range nIn, ∑ idx ∈ Finset.range mMax,
              (if a ≤ idx then
                (((jFact.getD a 0 : ℝ) * (pFact.getD (idx - a) 0 : ℝ)) /
                  (((idx + 1).factorial : ℕ) : ℝ)) * w ^ (idx + 1)
              else 0)
          · refine Finset.sum_congr rfl fun a ha => ?_
            have ha_lt : a < nIn := Finset.mem_range.mp ha
            have hsplit_idx : mMax = a + (mMax - a) := by dsimp [mMax]; omega
            conv_rhs => rw [hsplit_idx, Finset.sum_range_add]
            have hlo0 : ∑ idx ∈ Finset.range a,
                (if a ≤ idx then
                  (((jFact.getD a 0 : ℝ) * (pFact.getD (idx - a) 0 : ℝ)) /
                    (((idx + 1).factorial : ℕ) : ℝ)) * w ^ (idx + 1)
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun idx hidx => ?_
              have : ¬ (a ≤ idx) := by have := Finset.mem_range.mp hidx; omega
              simp [this]
            rw [hlo0, zero_add]
            have hhi_split : mMax - a = nIn + (mMax - a - nIn) := by
              -- Wait: mMax - a = 2*nIn - 1 - a >= nIn since a <= nIn - 1!
              dsimp [mMax]; omega
            rw [hhi_split, Finset.sum_range_add]
            have htail0 : ∑ j ∈ Finset.range (mMax - a - nIn),
                (if a ≤ a + (nIn + j) then
                  (((jFact.getD a 0 : ℝ) * (pFact.getD (a + (nIn + j) - a) 0 : ℝ)) /
                    (((a + (nIn + j) + 1).factorial : ℕ) : ℝ)) * w ^ (a + (nIn + j) + 1)
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have hsub : a + (nIn + j) - a = nIn + j := by omega
              rw [hsub, hpF_zero (nIn + j) (by omega)]; simp
            rw [htail0, add_zero]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hle : a ≤ a + b := Nat.le_add_right a b
            have hsub : a + b - a = b := Nat.add_sub_cancel_left a b
            simp [hle, hsub]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx hidx => ?_
            rw [Finset.sum_div, Finset.sum_mul]
            by_cases hidx_lt : idx < nIn
            · have hsplit_n : nIn = (idx + 1) + (nIn - (idx + 1)) := by omega
              conv_lhs => rw [hsplit_n, Finset.sum_range_add]
              have htail0 : ∑ j ∈ Finset.range (nIn - (idx + 1)),
                  (if idx + 1 + j ≤ idx then
                    (((jFact.getD (idx + 1 + j) 0 : ℝ) * (pFact.getD (idx - (idx + 1 + j)) 0 : ℝ)) /
                      (((idx + 1).factorial : ℕ) : ℝ)) * w ^ (idx + 1)
                  else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                have : ¬ (idx + 1 + j ≤ idx) := by omega
                simp [this]
              rw [htail0, add_zero]
              refine Finset.sum_congr rfl fun a ha => ?_
              have : a ≤ idx := by have := Finset.mem_range.mp ha; omega
              simp [this]
            · have hsplit_i : idx + 1 = nIn + (idx + 1 - nIn) := by omega
              have hrng : Finset.range (idx + 1) = Finset.range (nIn + (idx + 1 - nIn)) :=
                congrArg Finset.range hsplit_i
              rw [hrng, Finset.sum_range_add]
              have htail0 : ∑ j ∈ Finset.range (idx + 1 - nIn),
                  (((jFact.getD (nIn + j) 0 : ℝ) * (pFact.getD (idx - (nIn + j)) 0 : ℝ)) /
                    (((idx + 1).factorial : ℕ) : ℝ)) * w ^ (idx + 1) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                rw [hjF_zero (nIn + j) (by omega)]; simp
              rw [htail0, add_zero]
              refine Finset.sum_congr rfl fun a ha => ?_
              have : a ≤ idx := by have := Finset.mem_range.mp ha; omega
              simp [this]
        · refine Finset.sum_congr rfl fun idx _ => ?_
          rw [getD_polyMulZ_range]
          push_cast; rfl
      rw [hdouble_eq_cauchy]
      have hscale_out : α49 * ((2 : ℝ)⁻¹ ^ 176) =
          ((132 : ℝ) / (125 : ℝ)) * ((2 : ℝ)⁻¹ ^ 88) *
            ((2 : ℝ)⁻¹ ^ (152 + 2 * mMax)) * ((2 : ℝ) ^ 64) * ((2 : ℝ) ^ (2 * mMax)) := by
        unfold α49
        have h1 : ((2 : ℝ)⁻¹ ^ (152 + 2 * mMax)) * ((2 : ℝ) ^ 64) * ((2 : ℝ) ^ (2 * mMax)) =
            (2 : ℝ)⁻¹ ^ 88 := by
          have hsh : 152 + 2 * mMax = 88 + (64 + 2 * mMax) := by omega
          rw [hsh, pow_add, pow_add]
          have hc64 : ((2 : ℝ)⁻¹ ^ 64) * ((2 : ℝ) ^ 64) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
          have hcm : ((2 : ℝ)⁻¹ ^ (2 * mMax)) * ((2 : ℝ) ^ (2 * mMax)) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
          calc ((2 : ℝ)⁻¹ ^ 88 * ((2 : ℝ)⁻¹ ^ 64 * (2 : ℝ)⁻¹ ^ (2 * mMax))) *
                (2 : ℝ) ^ 64 * (2 : ℝ) ^ (2 * mMax)
              = (2 : ℝ)⁻¹ ^ 88 * (((2 : ℝ)⁻¹ ^ 64 * (2 : ℝ) ^ 64) *
                  ((2 : ℝ)⁻¹ ^ (2 * mMax) * (2 : ℝ) ^ (2 * mMax))) := by ring
            _ = (2 : ℝ)⁻¹ ^ 88 := by rw [hc64, hcm, mul_one, mul_one]
        have h2 : ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ 88) = (2 : ℝ)⁻¹ ^ 176 := by rw [← pow_add]
        calc (132 / 125 : ℝ) * (2 : ℝ)⁻¹ ^ 176
            = (132 / 125 : ℝ) * ((2 : ℝ)⁻¹ ^ 88 * (2 : ℝ)⁻¹ ^ 88) := by rw [h2]
          _ = (132 / 125 : ℝ) * (2 : ℝ)⁻¹ ^ 88 *
                (((2 : ℝ)⁻¹ ^ (152 + 2 * mMax)) * ((2 : ℝ) ^ 64) * ((2 : ℝ) ^ (2 * mMax))) := by
              rw [h1]; ring
          _ = _ := by ring
      rw [← mul_assoc, hscale_out, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx hidx => ?_
      have hidx_le : idx + 1 ≤ mMax := Finset.mem_range.mp hidx
      rw [evalChebZ_m2tRowZ hidx_le z]
      dsimp [w]
      push_cast; ring
  · intro a _
    refine Continuous.intervalIntegrable ?_ 0 w
    exact continuous_finset_sum _ fun b _ =>
      continuous_const.mul ((continuous_pow a).mul ((continuous_const.sub continuous_id).pow b))

private def sumM2TLoopGen (nextFn : Nat → Nat) (p64 : Nat)
    (cms0 : List BSInt) (dens0 : List Nat) (rows0 : List (Nat × Nat × Nat))
    (ap0 an0 sp0 sn0 salt0 : Nat) : Nat × Nat × Nat × Nat :=
  @List.rec BSInt
    (fun _ => List Nat → List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat)
    (fun _ _ ap an sp sn _ => (ap, an, sp, sn))
    (fun c _ ih dens rows ap an sp sn salt =>
      match dens, rows with
      | [], _ => (ap, an, sp, sn)
      | _, [] => (ap, an, sp, sn)
      | den :: dens', (rowP, rowSalt, rowL1) :: rows' =>
          match c with
          | .pos cm =>
              if cm = 0 then ih dens' rows' ap an sp sn salt
              else
                let qm := (132 * cm * p64) / den
                let qSalt := qm * rowSalt
                ih dens' rows'
                  (bsMulAddSalted ap qm rowP salt) (an + salt + qSalt)
                  (sp + salt + qm * rowL1) (sn + salt + qSalt) (nextFn salt)
          | .neg cm =>
              if cm = 0 then ih dens' rows' ap an sp sn salt
              else
                let mag := 132 * cm * p64
                let qm := (mag + den - 1) / den
                let qSalt := qm * rowSalt
                ih dens' rows'
                  (ap + salt + qSalt) (bsMulAddSalted an qm rowP salt)
                  (sp + salt + qSalt) (sn + salt + qm * rowL1) (nextFn salt))
    cms0 dens0 rows0 ap0 an0 sp0 sn0 salt0

def sumM2TLoop :
    Nat → List BSInt → List Nat → List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat →
      Nat × Nat × Nat × Nat :=
  sumM2TLoopGen bsNextSalt

private lemma bsSumM2TFusedBody_eq (nextFn : Nat → Nat) (p64 : Nat)
    (cms : List BSInt) (dens : List Nat) (rows : List (Nat × Nat × Nat))
    (ap an sp sn salt : Nat) :
    @List.rec BSInt
      (fun _ => List Nat → List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat)
      (fun _ _ ap an sp sn _ => (ap, an, sp, sn))
      (fun c _ ih dens rows ap an sp sn salt =>
        bsSumM2TFused.match_1 (fun _ _ => Nat × Nat × Nat × Nat) dens rows
          (fun _ => (ap, an, sp, sn)) (fun _ => (ap, an, sp, sn))
          (fun den dens' rowP rowSalt rowL1 rows' =>
            bsNorm.match_1 (fun _ => Nat × Nat × Nat × Nat) c
              (fun cm =>
                bsNormList.match_1 (fun _ => Nat × Nat × Nat × Nat) (Nat.beq cm 0)
                  (fun _ => ih dens' rows' ap an sp sn salt)
                  (fun _ =>
                    let qm := Nat.div (Nat.mul (Nat.mul 132 cm) p64) den
                    let qSalt := Nat.mul qm rowSalt
                    bsUnpack1DBlock16.match_1 (fun _ _ _ _ _ => Nat × Nat × Nat × Nat)
                      (bsForceNatOpt (bsMulAddSalted ap qm rowP salt))
                      (bsForceNatOpt (Nat.add (Nat.add an salt) qSalt))
                      (bsForceNatOpt (Nat.add (Nat.add sp salt) (Nat.mul qm rowL1)))
                      (bsForceNatOpt (Nat.add (Nat.add sn salt) qSalt))
                      (bsForceNatOpt (nextFn salt))
                      (fun ap1 an1 sp1 sn1 salt' => ih dens' rows' ap1 an1 sp1 sn1 salt')
                      (fun _ _ _ _ _ => (0, 0, 0, 0))))
              (fun cm =>
                bsNormList.match_1 (fun _ => Nat × Nat × Nat × Nat) (Nat.beq cm 0)
                  (fun _ => ih dens' rows' ap an sp sn salt)
                  (fun _ =>
                    let mag := Nat.mul (Nat.mul 132 cm) p64
                    let qm := Nat.div (Nat.sub (Nat.add mag den) 1) den
                    let qSalt := Nat.mul qm rowSalt
                    bsUnpack1DBlock16.match_1 (fun _ _ _ _ _ => Nat × Nat × Nat × Nat)
                      (bsForceNatOpt (Nat.add (Nat.add ap salt) qSalt))
                      (bsForceNatOpt (bsMulAddSalted an qm rowP salt))
                      (bsForceNatOpt (Nat.add (Nat.add sp salt) qSalt))
                      (bsForceNatOpt (Nat.add (Nat.add sn salt) (Nat.mul qm rowL1)))
                      (bsForceNatOpt (nextFn salt))
                      (fun ap1 an1 sp1 sn1 salt' => ih dens' rows' ap1 an1 sp1 sn1 salt')
                      (fun _ _ _ _ _ => (0, 0, 0, 0))))))
      cms dens rows ap an sp sn salt =
      sumM2TLoopGen nextFn p64 cms dens rows ap an sp sn salt := by
  have hdiv : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
  induction cms generalizing dens rows ap an sp sn salt with
  | nil => rfl
  | cons c cms ih =>
      cases dens with
      | nil => cases c <;> rfl
      | cons den dens' =>
          cases rows with
          | nil => cases c <;> rfl
          | cons r0 rows' =>
              rcases r0 with ⟨rowP, rowSalt, rowL1⟩
              cases c with
              | pos cm =>
                  dsimp only [List.rec, bsSumM2TFused.match_1, bsNorm.match_1, sumM2TLoopGen]
                  by_cases hcm : cm = 0
                  · subst hcm; exact ih dens' rows' ap an sp sn salt
                  · have hcmb : Nat.beq cm 0 = false :=
                      Bool.eq_false_iff.mpr (fun hc => hcm (Nat.beq_eq.mp hc))
                    rw [hcmb]
                    dsimp only [bsNormList.match_1]
                    rw [bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq]
                    simp only [bsUnpack1DBlock16.match_1, hcm, ↓reduceIte,
                      Nat.mul_eq, hdiv, Nat.add_eq]
                    exact ih dens' rows' _ _ _ _ _
              | neg cm =>
                  dsimp only [List.rec, bsSumM2TFused.match_1, bsNorm.match_1, sumM2TLoopGen]
                  by_cases hcm : cm = 0
                  · subst hcm; exact ih dens' rows' ap an sp sn salt
                  · have hcmb : Nat.beq cm 0 = false :=
                      Bool.eq_false_iff.mpr (fun hc => hcm (Nat.beq_eq.mp hc))
                    rw [hcmb]
                    dsimp only [bsNormList.match_1]
                    rw [bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq, bsForceNatOpt_eq]
                    simp only [bsUnpack1DBlock16.match_1, hcm, ↓reduceIte,
                      Nat.mul_eq, hdiv, Nat.add_eq, Nat.sub_eq]
                    exact ih dens' rows' _ _ _ _ _

lemma bsSumM2TFused_eq_loop (p64 : Nat) (cms : List BSInt) (dens : List Nat)
    (rows : List (Nat × Nat × Nat)) (ap an sp sn : Nat) :
    bsSumM2TFused p64 cms dens rows ap an sp sn =
      sumM2TLoop p64 cms dens rows ap an sp sn (bsMixSeed cms.length 19) :=
  bsSumM2TFusedBody_eq bsNextSalt p64 cms dens rows ap an sp sn (bsMixSeed cms.length 19)

lemma sumM2TLoop_spec (limM mMax qmCap : ℕ) :
    let rowCap := 2 ^ (2 * mMax) + (2 * mMax + 1)
    ∀ (cms : List BSInt) (dens : List ℕ) (rows : List (Nat × Nat × Nat)) (off : ℕ)
      (accZ : List ℤ) (ap an sp sn salt : ℕ),
      salt ≤ 1073741789 →
      off + cms.length = mMax →
      dens = (List.range cms.length).map (fun j => 125 * (off + j + 1).factorial) →
      rows.length = cms.length →
      (∀ j < cms.length,
        let r := rows.getD j (0, 0, 0)
        r.2.1 = 2 * (off + j + 1) + 1 ∧
        r.2.2 = 2 ^ (2 * mMax) + (2 * (off + j + 1) + 1) ∧
        PackedVecSum limM (m2tRowZ mMax (off + j + 1)) r.1 r.2.1 r.2.2 r.2.1) →
      (∀ j < cms.length,
        (132 * bsMag (cms.getD j (.pos 0)) * (2 ^ 64)) / (125 * (off + j + 1).factorial) + 1 ≤ qmCap) →
      PackedVecSum limM accZ ap an sp sn →
      let (rAP, rAN, rSP, rSN) := sumM2TLoop (2 ^ 64) cms dens rows ap an sp sn salt
      rSP ≤ sp + cms.length * (qmCap * rowCap + 1073741789) ∧
      rSN ≤ sn + cms.length * (qmCap * rowCap + 1073741789) ∧
      ∃ outZ : List ℤ,
        outZ.length ≤ max accZ.length (mMax + 1) ∧
        PackedVecSum limM outZ rAP rAN rSP rSN ∧
        ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
          |evalChebZ accZ z +
            ∑ j ∈ Finset.range cms.length,
              (((132 * toIntBS (cms.getD j (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                ((125 * (off + j + 1).factorial : ℕ) : ℝ)) *
                evalChebZ (m2tRowZ mMax (off + j + 1)) z -
            evalChebZ outZ z| ≤ (cms.length : ℝ) * ((2 : ℝ) ^ (2 * mMax)) := by
  intro rowCap cms
  have hlen_m2tUnit : ∀ m : ℕ, (m2tUnitNat m).length ≤ m + 1 := by
    intro m; induction m with
    | zero => simp [m2tUnitNat]
    | succ m' ih =>
        have hadd_l : ∀ (u v : List ℕ), (vecAddNat u v).length = max u.length v.length := by
          intro u; induction u with | nil => intro v; simp [vecAddNat] | cons _ _ ihu => intro v; cases v <;> simp [vecAddNat, ihu]
        dsimp [m2tUnitNat, mul2ZNat]
        rw [hadd_l, hadd_l, hadd_l]
        simp only [List.length_map, List.length_cons, List.length_tail, List.length_nil]
        omega
  have hlen_m2tRow : ∀ m ≤ mMax, (m2tRowZ mMax m).length ≤ mMax + 1 := by
    intro m hm; unfold m2tRowZ; simp only [List.length_map]
    exact (hlen_m2tUnit m).trans (by omega)
  have haddZ_len : ∀ (u v : List ℤ), (chebAddZ u v).length = max u.length v.length := by
    intro u; induction u with | nil => intro v; simp [chebAddZ] | cons _ _ ih => intro v; cases v <;> simp [chebAddZ, ih]
  have hscZ_len : ∀ (c : ℤ) (u : List ℤ), (chebScaleZ c u).length = u.length := by
    intro c u; induction u with | nil => rfl | cons _ _ ih => simp [chebScaleZ, ih]
  induction cms with
  | nil =>
      intro dens rows off accZ ap an sp sn _ _ _ _ _ _ _ hAcc
      dsimp only [sumM2TLoop, sumM2TLoopGen, List.rec]
      exact ⟨by simp, by simp, accZ, Nat.le_max_left _ _, hAcc, fun _ _ _ => by simp⟩
  | cons c cmsTail ih =>
      intro dens rows off accZ ap an sp sn salt hsalt htot hdens hrows_len hrows hqm hAcc
      have hcons_r : ∀ {α : Type} (n : ℕ) (f : ℕ → α),
          (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun j => f (1 + j)) := by
        intro α n f; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        exact congrArg (f 0 :: ·) (List.map_congr_left fun j _ => by
          dsimp only [Function.comp]; rw [Nat.succ_eq_add_one, Nat.add_comm])
      rw [List.length_cons, hcons_r] at hdens
      set dens' := (List.range cmsTail.length).map (fun j => 125 * (off + (1 + j) + 1).factorial)
      subst hdens
      cases rows with
      | nil => simp at hrows_len
      | cons r0 rows' =>
          rcases r0 with ⟨rowP, rowSalt, rowL1⟩
          rcases hrows 0 (by simp) with ⟨hrSalt, hrL1, hrPV⟩
          simp only [List.getD_cons_zero, Nat.add_zero] at hrSalt hrL1 hrPV
          let den := 125 * (off + 1).factorial
          have hden_pos : 0 < den := Nat.mul_pos (by norm_num) (Nat.factorial_pos _)
          have hoff1_le : off + 1 ≤ mMax := by simp at htot; omega
          have hrowL1_le : rowL1 ≤ rowCap := by
            rw [hrL1]
            exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hoff1_le) 1) (2 ^ (2 * mMax))
          have hrowSalt_le : rowSalt ≤ rowCap := by
            rw [hrSalt]
            exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hoff1_le) 1)
              (Nat.le_add_left _ (2 ^ (2 * mMax)))
          have hdens'_eq : dens' =
              (List.range cmsTail.length).map (fun j => 125 * ((off + 1) + j + 1).factorial) :=
            List.map_congr_left fun j _ => by congr 2; omega
          have hrows'_spec : ∀ j < cmsTail.length,
              let r := rows'.getD j (0, 0, 0)
              r.2.1 = 2 * ((off + 1) + j + 1) + 1 ∧
              r.2.2 = 2 ^ (2 * mMax) + (2 * ((off + 1) + j + 1) + 1) ∧
              PackedVecSum limM (m2tRowZ mMax ((off + 1) + j + 1)) r.1 r.2.1 r.2.2 r.2.1 := by
            intro j hj
            have h1 := hrows (j + 1) (by simp; omega)
            have hadd : off + (j + 1) + 1 = (off + 1) + j + 1 := by omega
            simpa [List.getD, hadd] using h1
          have hqm'_spec : ∀ j < cmsTail.length,
              (132 * bsMag (cmsTail.getD j (.pos 0)) * (2 ^ 64)) /
                (125 * ((off + 1) + j + 1).factorial) + 1 ≤ qmCap := by
            intro j hj
            have h1 := hqm (j + 1) (by simp; omega)
            have hadd : off + (j + 1) + 1 = (off + 1) + j + 1 := by omega
            simpa [List.getD, hadd] using h1
          have hqm0_le : (132 * bsMag c * (2 ^ 64)) / den + 1 ≤ qmCap := by
            simpa [List.getD, den] using hqm 0 (by simp)
          cases c with
          | pos cm =>
              by_cases hcm : cm = 0
              · subst hcm
                change let (rAP, rAN, rSP, rSN) :=
                  sumM2TLoop (2 ^ 64) cmsTail dens' rows' ap an sp sn salt; _
                rcases ih dens' rows' (off + 1) accZ ap an sp sn salt hsalt
                  (by simp at htot; omega) hdens'_eq (by simp at hrows_len; exact hrows_len)
                  hrows'_spec hqm'_spec hAcc with ⟨hSP, hSN, outZ, hout_len, hout_pv, hout_err⟩
                refine ⟨by simp only [List.length_cons]
                           exact hSP.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _),
                        by simp only [List.length_cons]
                           exact hSN.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _),
                        outZ, hout_len, hout_pv, fun z hz1 hz2 => ?_⟩
                rw [List.length_cons, Finset.sum_range_succ']
                simp only [List.getD_cons_zero, List.getD_cons_succ, toIntBS_pos, Nat.cast_zero,
                  Int.cast_zero, mul_zero, zero_mul, zero_div, add_zero, Nat.cast_add, Nat.cast_one]
                have hsum_idx : ∑ k ∈ Finset.range cmsTail.length,
                    (((132 * toIntBS (cmsTail.getD k (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                      ((125 * (off + (k + 1) + 1).factorial : ℕ) : ℝ)) *
                      evalChebZ (m2tRowZ mMax (off + (k + 1) + 1)) z =
                    ∑ k ∈ Finset.range cmsTail.length,
                    (((132 * toIntBS (cmsTail.getD k (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                      ((125 * ((off + 1) + k + 1).factorial : ℕ) : ℝ)) *
                      evalChebZ (m2tRowZ mMax ((off + 1) + k + 1)) z :=
                  Finset.sum_congr rfl fun k _ => by
                    have : off + (k + 1) + 1 = (off + 1) + k + 1 := by omega
                    rw [this]
                rw [hsum_idx]
                refine (hout_err z hz1 hz2).trans ?_
                rw [add_mul, one_mul]
                exact le_add_of_nonneg_right (by positivity)
              · have hcmb : Nat.beq cm 0 = false :=
                  Bool.eq_false_iff.mpr (fun hc => hcm (Nat.beq_eq.mp hc))
                let qm := (132 * cm * (2 ^ 64)) / den
                have hqm_cap : qm ≤ qmCap := by dsimp [qm, bsMag] at hqm0_le ⊢; omega
                let accZ1 := chebAddZ accZ (chebScaleZ (qm : ℤ) (m2tRowZ mMax (off + 1)))
                have hStepPV : PackedVecSum limM accZ1
                    (bsMulAddSalted ap qm rowP salt) (an + salt + qm * rowSalt)
                    (sp + salt + qm * rowL1) (sn + salt + qm * rowSalt) := by
                  rw [bsMulAddSalted_eq]
                  exact (hAcc.addSalt0 salt).addMulPos hrPV qm
                have hstep_def : sumM2TLoop (2 ^ 64) (.pos cm :: cmsTail) (den :: dens')
                    ((rowP, rowSalt, rowL1) :: rows') ap an sp sn salt =
                    sumM2TLoop (2 ^ 64) cmsTail dens' rows'
                      (bsMulAddSalted ap qm rowP salt) (an + salt + qm * rowSalt)
                      (sp + salt + qm * rowL1) (sn + salt + qm * rowSalt) (bsNextSalt salt) := by
                  have hc : sumM2TLoop (2 ^ 64) (.pos cm :: cmsTail) (den :: dens')
                      ((rowP, rowSalt, rowL1) :: rows') ap an sp sn salt =
                      if cm = 0 then sumM2TLoop (2 ^ 64) cmsTail dens' rows' ap an sp sn salt
                      else sumM2TLoop (2 ^ 64) cmsTail dens' rows'
                        (bsMulAddSalted ap qm rowP salt) (an + salt + qm * rowSalt)
                        (sp + salt + qm * rowL1) (sn + salt + qm * rowSalt) (bsNextSalt salt) := rfl
                  rw [hc, if_neg hcm]
                rw [hstep_def]
                rcases ih dens' rows' (off + 1) accZ1
                  (bsMulAddSalted ap qm rowP salt) (an + salt + qm * rowSalt)
                  (sp + salt + qm * rowL1) (sn + salt + qm * rowSalt) (bsNextSalt salt)
                  (bsNextSalt_le salt) (by simp at htot; omega) hdens'_eq
                  (by simp at hrows_len; exact hrows_len) hrows'_spec hqm'_spec hStepPV with
                  ⟨hSP, hSN, outZ, hout_len, hout_pv, hout_err⟩
                have haccZ1_len : max accZ1.length (mMax + 1) = max accZ.length (mMax + 1) := by
                  dsimp [accZ1]; rw [haddZ_len, hscZ_len]
                  have := hlen_m2tRow (off + 1) hoff1_le; omega
                rw [haccZ1_len] at hout_len
                refine ⟨?_, ?_, outZ, hout_len, hout_pv, fun z hz1 hz2 => ?_⟩
                · rw [List.length_cons, Nat.add_one_mul]
                  have := Nat.mul_le_mul hqm_cap hrowL1_le
                  omega
                · rw [List.length_cons, Nat.add_one_mul]
                  have := Nat.mul_le_mul hqm_cap hrowSalt_le
                  omega
                · rw [List.length_cons, Finset.sum_range_succ']
                  simp only [List.getD_cons_zero, List.getD_cons_succ]
                  have hsum_idx : ∑ k ∈ Finset.range cmsTail.length,
                      (((132 * toIntBS (cmsTail.getD k (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                        ((125 * (off + (k + 1) + 1).factorial : ℕ) : ℝ)) *
                        evalChebZ (m2tRowZ mMax (off + (k + 1) + 1)) z =
                      ∑ k ∈ Finset.range cmsTail.length,
                      (((132 * toIntBS (cmsTail.getD k (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                        ((125 * ((off + 1) + k + 1).factorial : ℕ) : ℝ)) *
                        evalChebZ (m2tRowZ mMax ((off + 1) + k + 1)) z :=
                    Finset.sum_congr rfl fun k _ => by
                      have : off + (k + 1) + 1 = (off + 1) + k + 1 := by omega
                      rw [this]
                  rw [hsum_idx]
                  let tailSum := ∑ k ∈ Finset.range cmsTail.length,
                    (((132 * toIntBS (cmsTail.getD k (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                      ((125 * ((off + 1) + k + 1).factorial : ℕ) : ℝ)) *
                      evalChebZ (m2tRowZ mMax ((off + 1) + k + 1)) z
                  have hev_acc1 : evalChebZ accZ1 z =
                      evalChebZ accZ z + (qm : ℝ) * evalChebZ (m2tRowZ mMax (off + 1)) z := by
                    dsimp [accZ1]; rw [evalChebZ_chebAddZ, evalChebZ_chebScaleZ]; simp
                  have hqm_ediv : (qm : ℤ) =
                      ((132 * (cm : ℤ) * (2 ^ 64 : ℤ)) / (den : ℤ)) := by
                    dsimp [qm]
                  have hrow_le : |evalChebZ (m2tRowZ mMax (off + 1)) z| ≤ (2 : ℝ) ^ (2 * mMax) := by
                    rw [evalChebZ_m2tRowZ hoff1_le z, abs_mul,
                        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * mMax)),
                        abs_of_nonneg (pow_nonneg (by linarith) _)]
                    calc ((2 : ℝ) ^ (2 * mMax)) * (((z + 1) / 2) ^ (off + 1))
                        ≤ ((2 : ℝ) ^ (2 * mMax)) * 1 :=
                          mul_le_mul_of_nonneg_left
                            (pow_le_one₀ (by linarith) (by linarith)) (by positivity)
                      _ = (2 : ℝ) ^ (2 * mMax) := mul_one _
                  have hq_err : |(((132 * (cm : ℤ) * (2 ^ 64 : ℤ) : ℤ) : ℝ) / (den : ℝ) - (qm : ℝ)) *
                      evalChebZ (m2tRowZ mMax (off + 1)) z| ≤ (2 : ℝ) ^ (2 * mMax) := by
                    rw [abs_mul]
                    have h1 : |(((132 * (cm : ℤ) * (2 ^ 64 : ℤ) : ℤ) : ℝ) / (den : ℝ) - (qm : ℝ))| ≤ 1 := by
                      have : (qm : ℝ) = (((qm : ℤ) : ℝ)) := by simp
                      rw [this, hqm_ediv]
                      exact abs_div_sub_ediv_le_one _ hden_pos
                    calc _ ≤ 1 * ((2 : ℝ) ^ (2 * mMax)) :=
                          mul_le_mul h1 hrow_le (abs_nonneg _) (by norm_num)
                      _ = _ := one_mul _
                  have hsplit : evalChebZ accZ z +
                      (tailSum + (((132 * toIntBS (.pos cm) * (2 ^ 64 : ℤ) : ℤ) : ℝ) / (den : ℝ)) *
                        evalChebZ (m2tRowZ mMax (off + 1)) z) - evalChebZ outZ z =
                      ((((132 * (cm : ℤ) * (2 ^ 64 : ℤ) : ℤ) : ℝ) / (den : ℝ) - (qm : ℝ)) *
                        evalChebZ (m2tRowZ mMax (off + 1)) z) +
                      (evalChebZ accZ1 z + tailSum - evalChebZ outZ z) := by
                    rw [hev_acc1, toIntBS_pos]; ring
                  have hden_eq : ((125 * (off + 0 + 1).factorial : ℕ) : ℝ) = (den : ℝ) := rfl
                  rw [hden_eq, hsplit, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
                    add_comm ((cmsTail.length : ℝ) * _) _]
                  exact (abs_add_le _ _).trans (add_le_add hq_err (hout_err z hz1 hz2))
          | neg cm =>
              by_cases hcm : cm = 0
              · subst hcm
                change let (rAP, rAN, rSP, rSN) :=
                  sumM2TLoop (2 ^ 64) cmsTail dens' rows' ap an sp sn salt; _
                rcases ih dens' rows' (off + 1) accZ ap an sp sn salt hsalt
                  (by simp at htot; omega) hdens'_eq (by simp at hrows_len; exact hrows_len)
                  hrows'_spec hqm'_spec hAcc with ⟨hSP, hSN, outZ, hout_len, hout_pv, hout_err⟩
                refine ⟨by simp only [List.length_cons]
                           exact hSP.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _),
                        by simp only [List.length_cons]
                           exact hSN.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _),
                        outZ, hout_len, hout_pv, fun z hz1 hz2 => ?_⟩
                rw [List.length_cons, Finset.sum_range_succ']
                simp only [List.getD_cons_zero, List.getD_cons_succ, toIntBS_neg, Nat.cast_zero,
                  neg_zero, Int.cast_zero, mul_zero, zero_mul, zero_div, add_zero, Nat.cast_add, Nat.cast_one]
                have hsum_idx : ∑ k ∈ Finset.range cmsTail.length,
                    (((132 * toIntBS (cmsTail.getD k (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                      ((125 * (off + (k + 1) + 1).factorial : ℕ) : ℝ)) *
                      evalChebZ (m2tRowZ mMax (off + (k + 1) + 1)) z =
                    ∑ k ∈ Finset.range cmsTail.length,
                    (((132 * toIntBS (cmsTail.getD k (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                      ((125 * ((off + 1) + k + 1).factorial : ℕ) : ℝ)) *
                      evalChebZ (m2tRowZ mMax ((off + 1) + k + 1)) z :=
                  Finset.sum_congr rfl fun k _ => by
                    have : off + (k + 1) + 1 = (off + 1) + k + 1 := by omega
                    rw [this]
                rw [hsum_idx]
                refine (hout_err z hz1 hz2).trans ?_
                rw [add_mul, one_mul]
                exact le_add_of_nonneg_right (by positivity)
              · have hcmb : Nat.beq cm 0 = false :=
                  Bool.eq_false_iff.mpr (fun hc => hcm (Nat.beq_eq.mp hc))
                let mag := 132 * cm * (2 ^ 64)
                let qm := (mag + den - 1) / den
                have hqm_cap : qm ≤ qmCap := by
                  dsimp [qm, mag]
                  have : (132 * cm * 2 ^ 64 + den - 1) / den ≤
                      (132 * cm * 2 ^ 64) / den + 1 := by
                    have hsub : 132 * cm * 2 ^ 64 + den - 1 ≤ 132 * cm * 2 ^ 64 + den := by omega
                    calc (132 * cm * 2 ^ 64 + den - 1) / den
                        ≤ (132 * cm * 2 ^ 64 + den) / den := Nat.div_le_div_right hsub
                      _ = (132 * cm * 2 ^ 64) / den + 1 := Nat.add_div_right _ hden_pos
                  exact this.trans hqm0_le
                let accZ1 := chebAddZ accZ (chebScaleZ (-(qm : ℤ)) (m2tRowZ mMax (off + 1)))
                have hStepPV : PackedVecSum limM accZ1
                    (ap + salt + qm * rowSalt) (bsMulAddSalted an qm rowP salt)
                    (sp + salt + qm * rowSalt) (sn + salt + qm * rowL1) := by
                  rw [bsMulAddSalted_eq]
                  refine ((hAcc.addSalt0 salt).addMulPos hrPV.neg qm).congr_getD fun i => ?_
                  simp only [accZ1, getD_chebAddZ_pub, getD_chebScaleZ_pub]
                  ring
                have hstep_def : sumM2TLoop (2 ^ 64) (.neg cm :: cmsTail) (den :: dens')
                    ((rowP, rowSalt, rowL1) :: rows') ap an sp sn salt =
                    sumM2TLoop (2 ^ 64) cmsTail dens' rows'
                      (ap + salt + qm * rowSalt) (bsMulAddSalted an qm rowP salt)
                      (sp + salt + qm * rowSalt) (sn + salt + qm * rowL1) (bsNextSalt salt) := by
                  have hc : sumM2TLoop (2 ^ 64) (.neg cm :: cmsTail) (den :: dens')
                      ((rowP, rowSalt, rowL1) :: rows') ap an sp sn salt =
                      if cm = 0 then sumM2TLoop (2 ^ 64) cmsTail dens' rows' ap an sp sn salt
                      else sumM2TLoop (2 ^ 64) cmsTail dens' rows'
                        (ap + salt + qm * rowSalt) (bsMulAddSalted an qm rowP salt)
                        (sp + salt + qm * rowSalt) (sn + salt + qm * rowL1) (bsNextSalt salt) := rfl
                  rw [hc, if_neg hcm]
                rw [hstep_def]
                rcases ih dens' rows' (off + 1) accZ1
                  (ap + salt + qm * rowSalt) (bsMulAddSalted an qm rowP salt)
                  (sp + salt + qm * rowSalt) (sn + salt + qm * rowL1) (bsNextSalt salt)
                  (bsNextSalt_le salt) (by simp at htot; omega) hdens'_eq
                  (by simp at hrows_len; exact hrows_len) hrows'_spec hqm'_spec hStepPV with
                  ⟨hSP, hSN, outZ, hout_len, hout_pv, hout_err⟩
                have haccZ1_len : max accZ1.length (mMax + 1) = max accZ.length (mMax + 1) := by
                  dsimp [accZ1]; rw [haddZ_len, hscZ_len]
                  have := hlen_m2tRow (off + 1) hoff1_le; omega
                rw [haccZ1_len] at hout_len
                refine ⟨?_, ?_, outZ, hout_len, hout_pv, fun z hz1 hz2 => ?_⟩
                · rw [List.length_cons, Nat.add_one_mul]
                  have := Nat.mul_le_mul hqm_cap hrowSalt_le
                  omega
                · rw [List.length_cons, Nat.add_one_mul]
                  have := Nat.mul_le_mul hqm_cap hrowL1_le
                  omega
                · rw [List.length_cons, Finset.sum_range_succ']
                  simp only [List.getD_cons_zero, List.getD_cons_succ]
                  have hsum_idx : ∑ k ∈ Finset.range cmsTail.length,
                      (((132 * toIntBS (cmsTail.getD k (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                        ((125 * (off + (k + 1) + 1).factorial : ℕ) : ℝ)) *
                        evalChebZ (m2tRowZ mMax (off + (k + 1) + 1)) z =
                      ∑ k ∈ Finset.range cmsTail.length,
                      (((132 * toIntBS (cmsTail.getD k (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                        ((125 * ((off + 1) + k + 1).factorial : ℕ) : ℝ)) *
                        evalChebZ (m2tRowZ mMax ((off + 1) + k + 1)) z :=
                    Finset.sum_congr rfl fun k _ => by
                      have : off + (k + 1) + 1 = (off + 1) + k + 1 := by omega
                      rw [this]
                  rw [hsum_idx]
                  let tailSum := ∑ k ∈ Finset.range cmsTail.length,
                    (((132 * toIntBS (cmsTail.getD k (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                      ((125 * ((off + 1) + k + 1).factorial : ℕ) : ℝ)) *
                      evalChebZ (m2tRowZ mMax ((off + 1) + k + 1)) z
                  have hev_acc1 : evalChebZ accZ1 z =
                      evalChebZ accZ z + (-(qm : ℝ)) * evalChebZ (m2tRowZ mMax (off + 1)) z := by
                    dsimp [accZ1]; rw [evalChebZ_chebAddZ, evalChebZ_chebScaleZ]; simp
                  have hqm_ediv : -(qm : ℤ) =
                      ((132 * (-(cm : ℤ)) * (2 ^ 64 : ℤ)) / (den : ℤ)) := by
                    have hmag_pos : 0 < mag := by
                      dsimp [mag]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hcm)) (by positivity)
                    have hed := toIntBS_bsEdivNat (.neg mag) den
                    unfold bsEdivNat at hed
                    have hd0 : Nat.beq den 0 = false :=
                      Bool.eq_false_iff.mpr (fun hc => hden_pos.ne' (Nat.beq_eq.mp hc))
                    have hm0 : Nat.beq mag 0 = false :=
                      Bool.eq_false_iff.mpr (fun hc => hmag_pos.ne' (Nat.beq_eq.mp hc))
                    simp only [hd0, hm0, Bool.false_eq_true, ↓reduceIte, toIntBS_neg] at hed
                    have hnum : -((mag : ℤ)) = 132 * (-(cm : ℤ)) * (2 ^ 64 : ℤ) := by
                      dsimp [mag]; push_cast; ring
                    rw [← hnum]; exact hed
                  have hrow_le : |evalChebZ (m2tRowZ mMax (off + 1)) z| ≤ (2 : ℝ) ^ (2 * mMax) := by
                    rw [evalChebZ_m2tRowZ hoff1_le z, abs_mul,
                        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * mMax)),
                        abs_of_nonneg (pow_nonneg (by linarith) _)]
                    calc ((2 : ℝ) ^ (2 * mMax)) * (((z + 1) / 2) ^ (off + 1))
                        ≤ ((2 : ℝ) ^ (2 * mMax)) * 1 :=
                          mul_le_mul_of_nonneg_left
                            (pow_le_one₀ (by linarith) (by linarith)) (by positivity)
                      _ = (2 : ℝ) ^ (2 * mMax) := mul_one _
                  have hq_err : |(((132 * (-(cm : ℤ)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) / (den : ℝ) - (-(qm : ℝ))) *
                      evalChebZ (m2tRowZ mMax (off + 1)) z| ≤ (2 : ℝ) ^ (2 * mMax) := by
                    rw [abs_mul]
                    have h1 : |(((132 * (-(cm : ℤ)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) / (den : ℝ) - (-(qm : ℝ)))| ≤ 1 := by
                      have hcast : (-(qm : ℝ)) = (((-(qm : ℤ) : ℤ) : ℝ)) := by push_cast; ring
                      rw [hcast, hqm_ediv]
                      exact abs_div_sub_ediv_le_one _ hden_pos
                    calc _ ≤ 1 * ((2 : ℝ) ^ (2 * mMax)) :=
                          mul_le_mul h1 hrow_le (abs_nonneg _) (by norm_num)
                      _ = _ := one_mul _
                  have hsplit : evalChebZ accZ z +
                      (tailSum + (((132 * toIntBS (.neg cm) * (2 ^ 64 : ℤ) : ℤ) : ℝ) / (den : ℝ)) *
                        evalChebZ (m2tRowZ mMax (off + 1)) z) - evalChebZ outZ z =
                      ((((132 * (-(cm : ℤ)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) / (den : ℝ) - (-(qm : ℝ))) *
                        evalChebZ (m2tRowZ mMax (off + 1)) z) +
                      (evalChebZ accZ1 z + tailSum - evalChebZ outZ z) := by
                    rw [hev_acc1, toIntBS_neg]; ring
                  have hden_eq : ((125 * (off + 0 + 1).factorial : ℕ) : ℝ) = (den : ℝ) := rfl
                  rw [hden_eq, hsplit, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
                    add_comm ((cmsTail.length : ℝ) * _) _]
                  exact (abs_add_le _ _).trans (add_le_add hq_err (hout_err z hz1 hz2))

/-! ### `bsAccumMonomPairsInner` & Main `bsApplyMonomSumFast` Soundness Theorem -/

private def accumMonomInnerLoopGen (nextFn : Nat → Nat) (nIn limC p88 : Nat)
    (t2mFactCols : List (Nat × Nat × Nat × Nat))
    (pairs0 : List (BSMonomPM × (List BSInt × Nat))) (ok0 : Bool)
    (accCP0 accCN0 sCP0 sCN0 ePert0 salt0 : Nat) :
    Bool × Nat × Nat × Nat × Nat × Nat :=
  @List.rec (BSMonomPM × (List BSInt × Nat))
    (fun _ => Bool → Nat → Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat × Nat × Nat)
    (fun ok accCP accCN sCP sCN ePert _ => (ok, accCP, accCN, sCP, sCN, ePert))
    (fun item _ ih ok accCP accCN sCP sCN ePert salt =>
      match item with
      | (BSMonomPM.mk _ eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) =>
          let cP := bsListTake nIn cPFull
          let eP := ePFull + bsL1 (bsListDrop nIn cPFull)
          let l1cP := bsL1 cP
          if (Nat.beq l1cP 0 && Nat.beq eP 0) = true then
            ih ok accCP accCN sCP sCN ePert salt
          else
            let supP := l1cP + eP
            let errJ := bsCeilDiv (132 * eJ * supP) (125 * p88)
            let l1Jp := l1J + bsCeilDiv (132 * eJ) 125
            let errPt := bsCeilDiv (eP * l1Jp) p88
            match bsAccumPacked cP t2mFactCols 0 0 0 0 with
            | (pP, pN, sPP, sPN) =>
                let okP := !(Nat.ble limC sPP) && !(Nat.ble limC sPN)
                let ok' := ok && okJ && okP
                ih ok'
                  (accCP + salt + (jP * pP + jN * pN))
                  (accCN + salt + (jP * pN + jN * pP))
                  (sCP + salt + (sJP * sPP + sJN * sPN))
                  (sCN + salt + (sJP * sPN + sJN * sPP))
                  (ePert + (errJ + errPt)) (nextFn salt))
    pairs0 ok0 accCP0 accCN0 sCP0 sCN0 ePert0 salt0

def accumMonomInnerLoop (nIn limC p88 : Nat)
    (t2mFactCols : List (Nat × Nat × Nat × Nat)) :
    List (BSMonomPM × (List BSInt × Nat)) → Bool → Nat → Nat → Nat → Nat → Nat → Nat →
      Bool × Nat × Nat × Nat × Nat × Nat :=
  accumMonomInnerLoopGen bsNextSalt nIn limC p88 t2mFactCols

private theorem elim_have_salt {T : Type} (v : Nat) (f : Nat → T) (P : Nat → T → Prop)
    (h : ∀ s, P s (f s)) : P v (have saltInit : Nat := v; f saltInit) := h v

private theorem list_rec_ind {α R : Type}
    (base : Bool → Nat → Nat → Nat → Nat → Nat → Nat → R)
    (step : α → List α → (Bool → Nat → Nat → Nat → Nat → Nat → Nat → R) →
      Bool → Nat → Nat → Nat → Nat → Nat → Nat → R)
    (P : List α → Bool → Nat → Nat → Nat → Nat → Nat → Nat → R → Prop)
    (hNil : ∀ ok c1 c2 s1 s2 ep salt, P [] ok c1 c2 s1 s2 ep salt (base ok c1 c2 s1 s2 ep salt))
    (hCons : ∀ a as (recFn : Bool → Nat → Nat → Nat → Nat → Nat → Nat → R),
      (∀ ok c1 c2 s1 s2 ep salt, P as ok c1 c2 s1 s2 ep salt (recFn ok c1 c2 s1 s2 ep salt)) →
      ∀ ok c1 c2 s1 s2 ep salt,
        P (a :: as) ok c1 c2 s1 s2 ep salt (step a as recFn ok c1 c2 s1 s2 ep salt))
    (xs : List α) :
    ∀ ok c1 c2 s1 s2 ep salt,
      P xs ok c1 c2 s1 s2 ep salt
        (@List.rec α (fun _ => Bool → Nat → Nat → Nat → Nat → Nat → Nat → R) base step xs
          ok c1 c2 s1 s2 ep salt) := by
  induction xs with
  | nil => exact hNil
  | cons a as ih => exact hCons a as _ ih

theorem subst_r {R : Type} {P : R → Prop} {x y : R} (h : x = y) (hy : P y) : P x :=
  @Eq.ndrec R y (fun z => P z) hy x h.symm

private theorem match3_mk_r {R : Type}
    (f : Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat → List BSInt → Nat → R)
    (nInPM eJ l1J : Nat) (okJ : Bool) (jP jN sJP sJN : Nat) (cPFull : List BSInt) (ePFull : Nat) :
    bsAccumMonomPairsInner.match_3 (fun _ => R)
      (BSMonomPM.mk nInPM eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) f =
    f nInPM eJ l1J okJ jP jN sJP sJN cPFull ePFull := rfl

private theorem elim_norm_bool_r {R : Type} {P : R → Prop}
    {b : Bool} {t e : Unit → R}
    (hTrue : b = true → P (t ()))
    (hFalse : b = false → P (e ())) :
    P (bsNormList.match_1 (fun _ => R) b t e) := by
  cases b with
  | false => exact hFalse rfl
  | true => exact hTrue rfl

theorem elim_salt4_r {R : Type} (P : R → Prop)
    (q : Nat × Nat × Nat × Nat) (f : Nat → Nat → Nat → Nat → R)
    (h : ∀ pP pN sPP sPN, q = (pP, pN, sPP, sPN) → P (f pP pN sPP sPN)) :
    P (bsSaltColsMod4.match_1 (fun _ => R) q f) := by
  rcases q with ⟨pP, pN, sPP, sPN⟩
  exact h pP pN sPP sPN rfl

private theorem match1_accum_some_r {R : Type}
    (f : Nat → Nat → Nat → Nat → Nat → Nat → R)
    (g : Option Nat → Option Nat → Option Nat → Option Nat → Option Nat → Option Nat → R)
    (a b c d e s : Nat) :
    bsAccumMonomPairsInner.match_1 (fun _ _ _ _ _ _ => R)
      (bsForceNatOpt a) (bsForceNatOpt b) (bsForceNatOpt c)
      (bsForceNatOpt d) (bsForceNatOpt e) (bsForceNatOpt s) f g =
    f a b c d e s := rfl

private theorem bool_match_id (b : Bool) :
    bsNormList.match_1 (fun _ => Bool) b (fun _ => true) (fun _ => false) = b := by
  cases b <;> rfl

private theorem recFn_bool_id {R : Type} (recFn : Bool → Nat → Nat → Nat → Nat → Nat → Nat → R)
    (b : Bool) (c1 c2 s1 s2 ep salt : Nat) :
    recFn (bsNormList.match_1 (fun _ => Bool) b (fun _ => true) (fun _ => false)) c1 c2 s1 s2 ep salt =
    recFn b c1 c2 s1 s2 ep salt :=
  congrArg (fun x => recFn x c1 c2 s1 s2 ep salt) (bool_match_id b)

local elab "apply_elim_salt4_exact" : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt ← Lean.instantiateMVars (← g.getType)
    let .app pFn arg := tgt | Lean.Meta.throwTacticEx `apply_elim_salt4_exact g m!"not P arg"
    let argZ := zetaTopLets arg
    let args := argZ.getAppArgs
    if h : args.size = 3 then
      let motive := args[0]
      let rTy := match motive with | .lam _ _ body _ => body | _ => motive
      let qPtr := args[1]
      let fPtr := args[2]
      let premTy := (← Lean.Meta.inferType (Lean.mkAppN (Lean.mkConst ``elim_salt4_r) #[rTy, pFn, qPtr, fPtr])).bindingDomain!
      let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar premTy
      g.assign (Lean.mkAppN (Lean.mkConst ``elim_salt4_r) #[rTy, pFn, qPtr, fPtr, m])
      Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]
    else
      Lean.Meta.throwTacticEx `apply_elim_salt4_exact g m!"unexpected args size {args.size}"

local elab "apply_match1_accum_exact" : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt ← Lean.instantiateMVars (← g.getType)
    let .app pFn arg := tgt | Lean.Meta.throwTacticEx `apply_match1_accum_exact g m!"not P arg"
    let argZ := zetaTopLets arg
    let args := argZ.getAppArgs
    if h : args.size = 9 then
      let motive := args[0]
      let rec unwrapLams : Lean.Expr → Lean.Expr
        | .lam _ _ b _ => unwrapLams b
        | e => e
      let rTy := unwrapLams motive
      let a := args[1].appArg!
      let b := args[2].appArg!
      let c := args[3].appArg!
      let d := args[4].appArg!
      let e := args[5].appArg!
      let s := args[6].appArg!
      let f := args[7]
      let gFn := args[8]
      let eqPf := Lean.mkAppN (Lean.mkConst ``match1_accum_some_r) #[rTy, f, gFn, a, b, c, d, e, s]
      let rhs := Lean.mkAppN f #[a, b, c, d, e, s]
      let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (.app pFn rhs)
      g.assign (Lean.mkAppN (Lean.mkConst ``subst_r) #[rTy, pFn, argZ, rhs, eqPf, m])
      Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]
    else
      Lean.Meta.throwTacticEx `apply_match1_accum_exact g m!"unexpected args size {args.size}"

private theorem bsAccumMonomPairsInner_ind
    (nIn limC p88 : Nat) (t2mFactCols : List (Nat × Nat × Nat × Nat))
    (P : List (BSMonomPM × (List BSInt × Nat)) → Bool → Nat → Nat → Nat → Nat → Nat → Nat →
      Bool × Nat × Nat × Nat × Nat × Nat → Prop)
    (hNil : ∀ ok c1 c2 s1 s2 ep salt, P [] ok c1 c2 s1 s2 ep salt (ok, c1, c2, s1, s2, ep))
    (hZero : ∀ nInPM eJ l1J okJ jP jN sJP sJN cPFull ePFull rest
      (recFn : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat × Nat × Nat),
      (∀ ok c1 c2 s1 s2 ep salt, P rest ok c1 c2 s1 s2 ep salt (recFn ok c1 c2 s1 s2 ep salt)) →
      (Nat.beq (bsL1 (bsListTake nIn cPFull)) 0 &&
        Nat.beq (Nat.add ePFull (bsL1 (bsListDrop nIn cPFull))) 0) = true →
      ∀ ok c1 c2 s1 s2 ep salt,
        P ((BSMonomPM.mk nInPM eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) :: rest)
          ok c1 c2 s1 s2 ep salt (recFn ok c1 c2 s1 s2 ep salt))
    (hStep : ∀ nInPM eJ l1J okJ jP jN sJP sJN cPFull ePFull rest
      (recFn : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat × Nat × Nat),
      (∀ ok c1 c2 s1 s2 ep salt, P rest ok c1 c2 s1 s2 ep salt (recFn ok c1 c2 s1 s2 ep salt)) →
      (Nat.beq (bsL1 (bsListTake nIn cPFull)) 0 &&
        Nat.beq (Nat.add ePFull (bsL1 (bsListDrop nIn cPFull))) 0) = false →
      ∀ pP pN sPP sPN,
        bsAccumPacked (bsListTake nIn cPFull) t2mFactCols 0 0 0 0 = (pP, pN, sPP, sPN) →
        ∀ ok c1 c2 s1 s2 ep salt,
          P ((BSMonomPM.mk nInPM eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) :: rest)
            ok c1 c2 s1 s2 ep salt
            (recFn (ok && okJ && (!Nat.ble limC sPP && !Nat.ble limC sPN))
              (Nat.add (Nat.add c1 salt) (Nat.add (Nat.mul jP pP) (Nat.mul jN pN)))
              (Nat.add (Nat.add c2 salt) (Nat.add (Nat.mul jP pN) (Nat.mul jN pP)))
              (Nat.add (Nat.add s1 salt) (Nat.add (Nat.mul sJP sPP) (Nat.mul sJN sPN)))
              (Nat.add (Nat.add s2 salt) (Nat.add (Nat.mul sJP sPN) (Nat.mul sJN sPP)))
              (Nat.add ep (Nat.add
                (bsCeilDiv (Nat.mul (Nat.mul 132 eJ)
                  (Nat.add (bsL1 (bsListTake nIn cPFull)) (Nat.add ePFull (bsL1 (bsListDrop nIn cPFull)))))
                  (Nat.mul 125 p88))
                (bsCeilDiv (Nat.mul (Nat.add ePFull (bsL1 (bsListDrop nIn cPFull)))
                  (Nat.add l1J (bsCeilDiv (Nat.mul 132 eJ) 125))) p88)))
              (bsNextSalt salt)))
    (pairs0 : List (BSMonomPM × (List BSInt × Nat)))
    (ok0 : Bool) (accCP0 accCN0 sCP0 sCN0 ePert0 : Nat) :
    P pairs0 ok0 accCP0 accCN0 sCP0 sCN0 ePert0 (bsMixSeed pairs0.length 31)
      (bsAccumMonomPairsInner nIn limC p88 t2mFactCols pairs0 ok0 accCP0 accCN0 sCP0 sCN0 ePert0) := by
  delta bsAccumMonomPairsInner
  apply elim_have_salt (bsMixSeed pairs0.length 31)
  intro salt0
  revert ok0 accCP0 accCN0 sCP0 sCN0 ePert0 salt0
  apply list_rec_ind _ _ P hNil
  intro item rest recFn hrec ok0 accCP0 accCN0 sCP0 sCN0 ePert0 salt0
  rcases item with ⟨⟨nInPM, eJ, l1J, okJ, jP, jN, sJP, sJN⟩, ⟨cPFull, ePFull⟩⟩
  apply subst_r (P := P ((BSMonomPM.mk nInPM eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) :: rest)
    ok0 accCP0 accCN0 sCP0 sCN0 ePert0 salt0)
    (match3_mk_r _ nInPM eJ l1J okJ jP jN sJP sJN cPFull ePFull)
  apply elim_norm_bool_r (P := P ((BSMonomPM.mk nInPM eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) :: rest)
    ok0 accCP0 accCN0 sCP0 sCN0 ePert0 salt0)
  · intro hz
    exact hZero nInPM eJ l1J okJ jP jN sJP sJN cPFull ePFull rest recFn hrec hz
      ok0 accCP0 accCN0 sCP0 sCN0 ePert0 salt0
  · intro hzf
    apply_elim_salt4_exact
    intro pP pN sPP sPN hap
    apply_match1_accum_exact
    apply subst_r (P := P ((BSMonomPM.mk nInPM eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) :: rest)
      ok0 accCP0 accCN0 sCP0 sCN0 ePert0 salt0)
      (recFn_bool_id recFn (ok0 && okJ && (!Nat.ble limC sPP && !Nat.ble limC sPN)) _ _ _ _ _ _)
    exact hStep nInPM eJ l1J okJ jP jN sJP sJN cPFull ePFull rest recFn hrec hzf
      pP pN sPP sPN hap ok0 accCP0 accCN0 sCP0 sCN0 ePert0 salt0

private lemma accumMonomInnerLoop_cons (nIn limC p88 : Nat)
    (t2mFactCols : List (Nat × Nat × Nat × Nat))
    (nInPM eJ l1J : Nat) (okJ : Bool) (jP jN sJP sJN : Nat)
    (cPFull : List BSInt) (ePFull : Nat)
    (rest : List (BSMonomPM × (List BSInt × Nat))) (ok : Bool)
    (accCP accCN sCP sCN ePert salt : Nat) :
    accumMonomInnerLoop nIn limC p88 t2mFactCols
      ((BSMonomPM.mk nInPM eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) :: rest)
      ok accCP accCN sCP sCN ePert salt =
      let cP := bsListTake nIn cPFull
      let eP := ePFull + bsL1 (bsListDrop nIn cPFull)
      let l1cP := bsL1 cP
      if (Nat.beq l1cP 0 && Nat.beq eP 0) = true then
        accumMonomInnerLoop nIn limC p88 t2mFactCols rest ok accCP accCN sCP sCN ePert salt
      else
        let supP := l1cP + eP
        let errJ := bsCeilDiv (132 * eJ * supP) (125 * p88)
        let l1Jp := l1J + bsCeilDiv (132 * eJ) 125
        let errPt := bsCeilDiv (eP * l1Jp) p88
        match bsAccumPacked cP t2mFactCols 0 0 0 0 with
        | (pP, pN, sPP, sPN) =>
            let okP := !(Nat.ble limC sPP) && !(Nat.ble limC sPN)
            let ok' := ok && okJ && okP
            accumMonomInnerLoop nIn limC p88 t2mFactCols rest ok'
              (accCP + salt + (jP * pP + jN * pN))
              (accCN + salt + (jP * pN + jN * pP))
              (sCP + salt + (sJP * sPP + sJN * sPN))
              (sCN + salt + (sJP * sPN + sJN * sPP))
              (ePert + (errJ + errPt)) (bsNextSalt salt) := rfl

private theorem nat_add_eq_hadd (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq_hmul (a b : Nat) : Nat.mul a b = a * b := rfl

private theorem congr2_nat_fn (f : Nat → Nat → Nat) {a1 a2 b1 b2 : Nat}
    (ha : a1 = a2) (hb : b1 = b2) : f a1 b1 = f a2 b2 := by
  subst ha; subst hb; rfl

private theorem norm_c_arg (c salt j1 p1 j2 p2 : Nat) :
    Nat.add (Nat.add c salt) (Nat.add (Nat.mul j1 p1) (Nat.mul j2 p2)) =
    c + salt + (j1 * p1 + j2 * p2) :=
  (nat_add_eq_hadd _ _).trans (congr2_nat_fn (· + ·) (nat_add_eq_hadd c salt)
    ((nat_add_eq_hadd _ _).trans (congr2_nat_fn (· + ·) (nat_mul_eq_hmul j1 p1) (nat_mul_eq_hmul j2 p2))))

private theorem norm_ep_arg (ep l1cP ePFull l1Drop eJ l1J p88 : Nat) :
    Nat.add ep (Nat.add
      (bsCeilDiv (Nat.mul (Nat.mul 132 eJ) (Nat.add l1cP (Nat.add ePFull l1Drop))) (Nat.mul 125 p88))
      (bsCeilDiv (Nat.mul (Nat.add ePFull l1Drop) (Nat.add l1J (bsCeilDiv (Nat.mul 132 eJ) 125))) p88)) =
    ep + (bsCeilDiv (132 * eJ * (l1cP + (ePFull + l1Drop))) (125 * p88) +
      bsCeilDiv ((ePFull + l1Drop) * (l1J + bsCeilDiv (132 * eJ) 125)) p88) := by
  have heP : Nat.add ePFull l1Drop = ePFull + l1Drop := nat_add_eq_hadd ePFull l1Drop
  have hsup : Nat.add l1cP (Nat.add ePFull l1Drop) = l1cP + (ePFull + l1Drop) :=
    (nat_add_eq_hadd _ _).trans (congr2_nat_fn (· + ·) rfl heP)
  have h132 : Nat.mul 132 eJ = 132 * eJ := nat_mul_eq_hmul 132 eJ
  have herrJ : bsCeilDiv (Nat.mul (Nat.mul 132 eJ) (Nat.add l1cP (Nat.add ePFull l1Drop))) (Nat.mul 125 p88) =
      bsCeilDiv (132 * eJ * (l1cP + (ePFull + l1Drop))) (125 * p88) :=
    congr2_nat_fn bsCeilDiv ((nat_mul_eq_hmul _ _).trans (congr2_nat_fn (· * ·) h132 hsup)) (nat_mul_eq_hmul 125 p88)
  have hl1Jp : Nat.add l1J (bsCeilDiv (Nat.mul 132 eJ) 125) = l1J + bsCeilDiv (132 * eJ) 125 :=
    (nat_add_eq_hadd _ _).trans (congr2_nat_fn (· + ·) rfl (congr2_nat_fn bsCeilDiv h132 rfl))
  have herrPt : bsCeilDiv (Nat.mul (Nat.add ePFull l1Drop) (Nat.add l1J (bsCeilDiv (Nat.mul 132 eJ) 125))) p88 =
      bsCeilDiv ((ePFull + l1Drop) * (l1J + bsCeilDiv (132 * eJ) 125)) p88 :=
    congr2_nat_fn bsCeilDiv ((nat_mul_eq_hmul _ _).trans (congr2_nat_fn (· * ·) heP hl1Jp)) rfl
  exact (nat_add_eq_hadd _ _).trans (congr2_nat_fn (· + ·) rfl
    ((nat_add_eq_hadd _ _).trans (congr2_nat_fn (· + ·) herrJ herrPt)))

private theorem congr_recFn5 {R : Type} (recFn : Bool → Nat → Nat → Nat → Nat → Nat → Nat → R)
    (ok' : Bool) {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : Nat} (s : Nat)
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (he : e1 = e2) :
    recFn ok' a1 b1 c1 d1 e1 s = recFn ok' a2 b2 c2 d2 e2 s := by
  subst ha; subst hb; subst hc; subst hd; subst he; rfl

private theorem ite_true_eq {R : Type} {c : Bool} (hc : c = true) (t e : R) :
    (if c = true then t else e) = t := by
  subst hc; rfl

private theorem ite_false_eq {R : Type} {c : Bool} (hc : c = false) (t e : R) :
    (if c = true then t else e) = e := by
  subst hc; rfl

private theorem match_prod4_eq {R : Type} (q : Nat × Nat × Nat × Nat)
    (pP pN sPP sPN : Nat) (f : Nat → Nat → Nat → Nat → R)
    (h : q = (pP, pN, sPP, sPN)) :
    (match q with | (a, b, c, d) => f a b c d) = f pP pN sPP sPN := by
  subst h; rfl

lemma bsAccumMonomPairsInner_eq_loop (nIn limC p88 : Nat)
    (t2mFactCols : List (Nat × Nat × Nat × Nat))
    (pairs : List (BSMonomPM × (List BSInt × Nat))) (ok : Bool)
    (accCP accCN sCP sCN ePert : Nat) :
    bsAccumMonomPairsInner nIn limC p88 t2mFactCols pairs ok accCP accCN sCP sCN ePert =
      accumMonomInnerLoop nIn limC p88 t2mFactCols pairs ok accCP accCN sCP sCN ePert
        (bsMixSeed pairs.length 31) := by
  refine bsAccumMonomPairsInner_ind nIn limC p88 t2mFactCols
    (fun ps ok' c1 c2 s1 s2 ep salt res =>
      res = accumMonomInnerLoop nIn limC p88 t2mFactCols ps ok' c1 c2 s1 s2 ep salt)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun nInPM eJ l1J okJ jP jN sJP sJN cPFull ePFull rest recFn hrec hz
      ok' c1 c2 s1 s2 ep salt => ?_)
    (fun nInPM eJ l1J okJ jP jN sJP sJN cPFull ePFull rest recFn hrec hzf
      pP pN sPP sPN hap ok' c1 c2 s1 s2 ep salt => ?_)
    pairs ok accCP accCN sCP sCN ePert
  · have hcond : (Nat.beq (bsL1 (bsListTake nIn cPFull)) 0 &&
        Nat.beq (ePFull + bsL1 (bsListDrop nIn cPFull)) 0) = true :=
      (congrArg (fun x => Nat.beq (bsL1 (bsListTake nIn cPFull)) 0 && Nat.beq x 0)
        (nat_add_eq_hadd ePFull (bsL1 (bsListDrop nIn cPFull)))).symm.trans hz
    exact (hrec ok' c1 c2 s1 s2 ep salt).trans
      ((accumMonomInnerLoop_cons nIn limC p88 t2mFactCols
        nInPM eJ l1J okJ jP jN sJP sJN cPFull ePFull rest ok' c1 c2 s1 s2 ep salt).trans
        (ite_true_eq hcond _ _)).symm
  · have hcond : (Nat.beq (bsL1 (bsListTake nIn cPFull)) 0 &&
        Nat.beq (ePFull + bsL1 (bsListDrop nIn cPFull)) 0) = false :=
      (congrArg (fun x => Nat.beq (bsL1 (bsListTake nIn cPFull)) 0 && Nat.beq x 0)
        (nat_add_eq_hadd ePFull (bsL1 (bsListDrop nIn cPFull)))).symm.trans hzf
    have hlhs := congr_recFn5 recFn (ok' && okJ && (!Nat.ble limC sPP && !Nat.ble limC sPN))
      (bsNextSalt salt)
      (norm_c_arg c1 salt jP pP jN pN)
      (norm_c_arg c2 salt jP pN jN pP)
      (norm_c_arg s1 salt sJP sPP sJN sPN)
      (norm_c_arg s2 salt sJP sPN sJN sPP)
      (norm_ep_arg ep (bsL1 (bsListTake nIn cPFull)) ePFull (bsL1 (bsListDrop nIn cPFull)) eJ l1J p88)
    have hrhs1 := (accumMonomInnerLoop_cons nIn limC p88 t2mFactCols
        nInPM eJ l1J okJ jP jN sJP sJN cPFull ePFull rest ok' c1 c2 s1 s2 ep salt).trans
        (ite_false_eq hcond _ _)
    have hrhs2 := match_prod4_eq (bsAccumPacked (bsListTake nIn cPFull) t2mFactCols 0 0 0 0)
      pP pN sPP sPN
      (fun pP' pN' sPP' sPN' =>
        accumMonomInnerLoop nIn limC p88 t2mFactCols rest
          (ok' && okJ && (!(Nat.ble limC sPP') && !(Nat.ble limC sPN')))
          (c1 + salt + (jP * pP' + jN * pN'))
          (c2 + salt + (jP * pN' + jN * pP'))
          (s1 + salt + (sJP * sPP' + sJN * sPN'))
          (s2 + salt + (sJP * sPN' + sJN * sPP'))
          (ep + (bsCeilDiv (132 * eJ * (bsL1 (bsListTake nIn cPFull) + (ePFull + bsL1 (bsListDrop nIn cPFull)))) (125 * p88) +
            bsCeilDiv ((ePFull + bsL1 (bsListDrop nIn cPFull)) * (l1J + bsCeilDiv (132 * eJ) 125)) p88))
          (bsNextSalt salt)) hap
    exact hlhs.trans ((hrec _ _ _ _ _ _ _).trans (hrhs1.trans hrhs2).symm)

private lemma t2mFact_entry_abs_le {nIn : ℕ} (hnIn : 0 < nIn)
    {cs : List ℤ} (hl1 : chebL1Nat cs ≤ 2 ^ 120) (a : ℕ) :
    ((linCombVecZ cs ((List.range nIn).map t2mFactColZ)).getD a 0).natAbs ≤
      2 ^ 120 * 6 ^ (nIn - 1) * a.factorial := by
  have haux : ∀ (xs : List ℤ) (cols : List (List ℤ)),
      (∀ col ∈ cols, (col.getD a 0).natAbs ≤ 6 ^ (nIn - 1) * a.factorial) →
      ((linCombVecZ xs cols).getD a 0).natAbs ≤
        chebL1Nat xs * (6 ^ (nIn - 1) * a.factorial) := by
    intro xs; induction xs with
    | nil => intro _ _; simp [linCombVecZ, chebL1Nat]
    | cons x xt ih =>
        intro cols hcols
        cases cols with
        | nil => simp [linCombVecZ]
        | cons col ct =>
            dsimp [linCombVecZ, chebL1Nat]
            rw [getD_chebAddZ_pub, getD_chebScaleZ_pub]
            calc (x * col.getD a 0 + (linCombVecZ xt ct).getD a 0).natAbs
                ≤ (x * col.getD a 0).natAbs + ((linCombVecZ xt ct).getD a 0).natAbs :=
                  Int.natAbs_add_le _ _
              _ = x.natAbs * (col.getD a 0).natAbs + ((linCombVecZ xt ct).getD a 0).natAbs := by
                  rw [Int.natAbs_mul]
              _ ≤ x.natAbs * (6 ^ (nIn - 1) * a.factorial) +
                  chebL1Nat xt * (6 ^ (nIn - 1) * a.factorial) :=
                  Nat.add_le_add (Nat.mul_le_mul_left _ (hcols col List.mem_cons_self))
                    (ih ct (fun c hc => hcols c (List.mem_cons_of_mem col hc)))
              _ = (x.natAbs + chebL1Nat xt) * (6 ^ (nIn - 1) * a.factorial) := by ring
  have h1 := haux cs ((List.range nIn).map t2mFactColZ) (fun col hcol => by
    rcases List.mem_map.mp hcol with ⟨r, hr, rfl⟩
    have hr_lt : r < nIn := List.mem_range.mp hr
    have hcast : (((t2mFactColZ r).getD a 0).natAbs : ℝ) = |((t2mFactColZ r).getD a 0 : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have habs : |((t2mFactColZ r).getD a 0 : ℝ)| = (a.factorial : ℝ) * (t2mMag r a : ℝ) := by
      rw [getD_t2mFactColZ, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hmag_le : t2mMag r a ≤ 6 ^ (nIn - 1) := by
      by_cases ha_le : a < r + 1
      · calc t2mMag r a ≤ ∑ j ∈ Finset.range (r + 1), t2mMag r j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ha_le)
          _ ≤ 6 ^ r := sum_t2mMag_le r
          _ ≤ 6 ^ (nIn - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [t2mMag_eq_zero_of_gt r a (by omega)]; exact Nat.zero_le _
    have hR : (((t2mFactColZ r).getD a 0).natAbs : ℝ) ≤
        ((6 ^ (nIn - 1) * a.factorial : ℕ) : ℝ) := by
      have hmag_R : (t2mMag r a : ℝ) ≤ (6 : ℝ) ^ (nIn - 1) := by exact_mod_cast hmag_le
      rw [hcast, habs]; push_cast; rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hmag_R (Nat.cast_nonneg _)
    exact Nat.cast_le.mp hR)
  calc ((linCombVecZ cs ((List.range nIn).map t2mFactColZ)).getD a 0).natAbs
      ≤ chebL1Nat cs * (6 ^ (nIn - 1) * a.factorial) := h1
    _ ≤ 2 ^ 120 * (6 ^ (nIn - 1) * a.factorial) := Nat.mul_le_mul_right _ hl1
    _ = 2 ^ 120 * 6 ^ (nIn - 1) * a.factorial := by ring

private lemma nat_choose_pos_le_fact (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial := by
  have h := Nat.add_choose_mul_factorial_mul_factorial a b
  have hpos : 1 ≤ (a + b).choose b := Nat.choose_pos (Nat.le_add_left b a)
  calc a.factorial * b.factorial = 1 * (a.factorial * b.factorial) := (Nat.one_mul _).symm
    _ ≤ (a + b).choose b * (a.factorial * b.factorial) := Nat.mul_le_mul_right _ hpos
    _ = (a + b).factorial := by rw [← mul_assoc]; exact h

private lemma cauchy_pair_entry_abs_le {nIn : ℕ} (hnIn : 0 < nIn)
    {j88 cP : List ℤ} (hj_l1 : chebL1Nat j88 ≤ 2 ^ 120) (hp_l1 : chebL1Nat cP ≤ 2 ^ 120)
    (idx : ℕ) :
    let jFact := linCombVecZ j88 ((List.range nIn).map t2mFactColZ)
    let pFact := linCombVecZ cP ((List.range nIn).map t2mFactColZ)
    ((polyMulZ jFact pFact).getD idx 0).natAbs ≤
      (2 ^ 240) * (6 ^ (2 * nIn - 2)) * (idx + 1).factorial := by
  intro jFact pFact
  rw [getD_polyMulZ_range]
  have hsum_abs : ∀ (s : Finset ℕ) (f : ℕ → ℤ),
      (∑ a ∈ s, f a).natAbs ≤ ∑ a ∈ s, (f a).natAbs := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s' hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  calc (∑ a ∈ Finset.range (idx + 1), jFact.getD a 0 * pFact.getD (idx - a) 0).natAbs
      ≤ ∑ a ∈ Finset.range (idx + 1), (jFact.getD a 0 * pFact.getD (idx - a) 0).natAbs :=
        hsum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (idx + 1),
          (2 ^ 240) * (6 ^ (2 * nIn - 2)) * idx.factorial := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha_le : a ≤ idx := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        rw [Int.natAbs_mul]
        have h1 := t2mFact_entry_abs_le hnIn hj_l1 a
        have h2 := t2mFact_entry_abs_le hnIn hp_l1 (idx - a)
        have hfact : a.factorial * (idx - a).factorial ≤ idx.factorial := by
          have := nat_choose_pos_le_fact a (idx - a)
          have hadd : a + (idx - a) = idx := Nat.add_sub_of_le ha_le
          rwa [hadd] at this
        have hpow6 : 6 ^ (nIn - 1) * 6 ^ (nIn - 1) = 6 ^ (2 * nIn - 2) := by
          rw [← pow_add]; congr 1
          clear hj_l1 hp_l1 h1 h2; omega
        have hpow2 : (2 ^ 120 : ℕ) * 2 ^ 120 = 2 ^ 240 := by rw [← pow_add]
        calc (jFact.getD a 0).natAbs * (pFact.getD (idx - a) 0).natAbs
            ≤ (2 ^ 120 * 6 ^ (nIn - 1) * a.factorial) *
              (2 ^ 120 * 6 ^ (nIn - 1) * (idx - a).factorial) := Nat.mul_le_mul h1 h2
          _ = ((2 ^ 120 * 2 ^ 120) * (6 ^ (nIn - 1) * 6 ^ (nIn - 1))) *
              (a.factorial * (idx - a).factorial) := by
              generalize (2 ^ 120 : ℕ) = P120; generalize (6 ^ (nIn - 1)) = P6; ring
          _ = (2 ^ 240 * 6 ^ (2 * nIn - 2)) * (a.factorial * (idx - a).factorial) := by
              rw [hpow2, hpow6]
          _ ≤ (2 ^ 240 * 6 ^ (2 * nIn - 2)) * idx.factorial :=
              Nat.mul_le_mul_left _ hfact
    _ = (idx + 1) * ((2 ^ 240) * (6 ^ (2 * nIn - 2)) * idx.factorial) := by
        simp [Finset.sum_const]
    _ = (2 ^ 240) * (6 ^ (2 * nIn - 2)) * (idx + 1).factorial := by
        rw [Nat.factorial_succ]
        generalize (2 ^ 240 : ℕ) = P240; generalize (6 ^ (2 * nIn - 2)) = P6; ring

private lemma young_pair_perturb_bound {J P : ℝ → ℝ} {j88 cP : List ℤ} {eJ l1J eP : ℕ}
    (hJ : InChebTube 88 α49 j88 eJ J)
    (hl1J : (∫ u in (0 : ℝ)..α49, |J u|) ≤ (l1J : ℝ) * ((2 : ℝ)⁻¹ ^ 88))
    (hP : InChebTube 88 α49 cP eP P)
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) α49) :
    |conv0 J P τ - conv0 (evalChebScaled 88 α49 j88) (evalChebScaled 88 α49 cP) τ| ≤
      ((ceilDivNat (132 * eJ * (chebL1Nat cP + eP)) (125 * 2 ^ 88) +
        ceilDivNat (eP * (l1J + ceilDivNat (132 * eJ) 125)) (2 ^ 88) : ℕ) : ℝ) *
        ((2 : ℝ)⁻¹ ^ 88) := by
  let errJ := ceilDivNat (132 * eJ * (chebL1Nat cP + eP)) (125 * 2 ^ 88)
  let errPt := ceilDivNat (eP * (l1J + ceilDivNat (132 * eJ) 125)) (2 ^ 88)
  set Jp := evalChebScaled 88 α49 j88
  set Pp := evalChebScaled 88 α49 cP
  have hJp_cont : Continuous Jp := continuous_evalChebScaled 88 α49 j88
  have hPp_cont : Continuous Pp := continuous_evalChebScaled 88 α49 cP
  have hsplit : conv0 J P τ - conv0 Jp Pp τ =
      conv0 (fun u => J u - Jp u) P τ + conv0 Jp (fun u => P u - Pp u) τ := by
    have h1 : J = fun u => (J u - Jp u) + Jp u := by ext u; ring
    have h2 : P = fun u => (P u - Pp u) + Pp u := by ext u; ring
    have hdJ : Continuous (fun u => J u - Jp u) := hJ.1.sub hJp_cont
    have hdP : Continuous (fun u => P u - Pp u) := hP.1.sub hPp_cont
    have ha : conv0 J P τ = conv0 (fun u => J u - Jp u) P τ + conv0 Jp P τ := by
      conv_lhs => rw [h1]; exact conv0_add_left hdJ hJp_cont hP.1 τ
    have hb : conv0 Jp P τ = conv0 Jp (fun u => P u - Pp u) τ + conv0 Jp Pp τ := by
      conv_lhs => rw [h2]; exact conv0_add_right hJp_cont hdP hPp_cont τ
    linarith
  have hb1 : |conv0 (fun u => J u - Jp u) P τ| ≤ (errJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    rw [conv0_comm]
    have hl1_diff : (∫ u in (0 : ℝ)..α49, |J u - Jp u|) ≤
        α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
      calc (∫ u in (0 : ℝ)..α49, |J u - Jp u|)
          ≤ ∫ _ in (0 : ℝ)..α49, ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
            intervalIntegral.integral_mono_on α49_pos.le
              ((hJ.1.sub hJp_cont).abs.intervalIntegrable 0 α49) intervalIntegrable_const
              (fun u hu => hJ.2 u hu)
        _ = α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hy := abs_conv0_le_sup_mul_l1 hP.1 (hJ.1.sub hJp_cont)
      (by positivity : (0 : ℝ) ≤ ((chebL1Nat cP + eP : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88))
      (fun x hx => hP.sup_le α49_pos hx) hτ.1 hτ.2
    refine hy.trans ?_
    have heq_f : (((chebL1Nat cP + eP : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) *
        (α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88))) =
        (((132 * eJ * (chebL1Nat cP + eP) : ℕ) : ℝ) / ((125 * 2 ^ 88 : ℕ) : ℝ)) *
          ((2 : ℝ)⁻¹ ^ 88) := by
      unfold α49; push_cast
      have h2 : ((2 : ℝ)⁻¹ ^ 88) = 1 / ((2 : ℝ) ^ 88) := by rw [inv_pow, one_div]
      rw [h2]; ring
    calc (((chebL1Nat cP + eP : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) *
            (∫ u in (0 : ℝ)..α49, |J u - Jp u|)
        ≤ (((chebL1Nat cP + eP : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) *
            (α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88))) :=
          mul_le_mul_of_nonneg_left hl1_diff (by positivity)
      _ = (((132 * eJ * (chebL1Nat cP + eP) : ℕ) : ℝ) / ((125 * 2 ^ 88 : ℕ) : ℝ)) *
            ((2 : ℝ)⁻¹ ^ 88) := heq_f
      _ ≤ (errJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
          mul_le_mul_of_nonneg_right (le_ceilDivNat (by positivity)) (by positivity)
  have hb2 : |conv0 Jp (fun u => P u - Pp u) τ| ≤ (errPt : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    rw [conv0_comm]
    have hl1_Jp : (∫ u in (0 : ℝ)..α49, |Jp u|) ≤
        ((l1J + ceilDivNat (132 * eJ) 125 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
      have hpt_le : ∀ u ∈ Icc 0 α49, |Jp u| ≤ |J u| + (eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
        intro u hu
        have : Jp u = J u - (J u - Jp u) := by ring
        conv_lhs => rw [this]
        exact (abs_sub _ _).trans (add_le_add le_rfl (hJ.2 u hu))
      have hint_sum : (∫ u in (0 : ℝ)..α49, |Jp u|) ≤
          (∫ u in (0 : ℝ)..α49, |J u|) + α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
        calc (∫ u in (0 : ℝ)..α49, |Jp u|)
            ≤ ∫ u in (0 : ℝ)..α49, (|J u| + (eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
              intervalIntegral.integral_mono_on α49_pos.le
                (hJp_cont.abs.intervalIntegrable 0 α49)
                ((hJ.1.abs.intervalIntegrable 0 α49).add intervalIntegrable_const) hpt_le
          _ = (∫ u in (0 : ℝ)..α49, |J u|) + α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
              rw [intervalIntegral.integral_add (hJ.1.abs.intervalIntegrable 0 α49)
                    intervalIntegrable_const,
                  intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hα_ceil : α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) ≤
          (ceilDivNat (132 * eJ) 125 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
        have : α49 * ((eJ : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) =
            (((132 * eJ : ℕ) : ℝ) / (125 : ℝ)) * ((2 : ℝ)⁻¹ ^ 88) := by
          unfold α49; push_cast; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_ceilDivNat (by norm_num)) (by positivity)
      rw [Nat.cast_add, add_mul]
      exact hint_sum.trans (add_le_add hl1J hα_ceil)
    have hy := abs_conv0_le_sup_mul_l1 (hP.1.sub hPp_cont) hJp_cont
      (by positivity : (0 : ℝ) ≤ (eP : ℝ) * ((2 : ℝ)⁻¹ ^ 88))
      (fun x hx => hP.2 x hx) hτ.1 hτ.2
    refine hy.trans ?_
    calc ((eP : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) * (∫ u in (0 : ℝ)..α49, |Jp u|)
        ≤ ((eP : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) *
            (((l1J + ceilDivNat (132 * eJ) 125 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
          mul_le_mul_of_nonneg_left hl1_Jp (by positivity)
      _ = (((eP * (l1J + ceilDivNat (132 * eJ) 125) : ℕ) : ℝ) / ((2 ^ 88 : ℕ) : ℝ)) *
            ((2 : ℝ)⁻¹ ^ 88) := by
          push_cast
          have h2 : ((2 : ℝ)⁻¹ ^ 88) = 1 / ((2 : ℝ) ^ 88) := by rw [inv_pow, one_div]
          rw [h2]; ring
      _ ≤ (errPt : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
          mul_le_mul_of_nonneg_right (le_ceilDivNat (by positivity)) (by positivity)
  rw [hsplit, Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hb1 hb2)

lemma accumMonomInnerLoop_spec {ctx : BSMonomFastCtx} (hctx : ValidMonomCtx ctx) :
    let colCap := 6 ^ (ctx.nIn - 1) * (ctx.nIn - 1).factorial + 3
    let sJCap := 2 ^ 120 * colCap + ctx.nIn * 1073741789 + 3
    let mMax := 2 * ctx.nIn - 1
    ∀ (pairs : List (BSMonomPM × (List BSInt × Nat)))
      (Js Ps : List (ℝ → ℝ)) (done : ℕ)
      (accCauchyZ : List ℤ) (accPolyConv : ℝ → ℝ)
      (accCP accCN sCP sCN ePert salt : ℕ),
      salt ≤ 1073741789 →
      pairs.length = Js.length →
      pairs.length = Ps.length →
      (∀ k < pairs.length,
        ValidMonomPM ctx (pairs.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).1
          (Js.getD k (fun _ => 0)) ∧
        InBSTube1D 88 α49 (pairs.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).2
          (Ps.getD k (fun _ => 0)) ∧
        bsL1 ((pairs.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).2.1.take ctx.nIn) ≤ 2 ^ 120) →
      PackedVecSum ctx.limC accCauchyZ accCP accCN sCP sCN →
      (∀ idx : ℕ, (accCauchyZ.getD idx 0).natAbs ≤
        done * ((2 ^ 240) * (6 ^ (2 * ctx.nIn - 2)) * (idx + 1).factorial)) →
      (∀ z : ℝ, -1 ≤ z → z ≤ 1 →
        accPolyConv (α49 * (z + 1) / 2) =
          ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ (152 + 2 * mMax)) *
            ∑ idx ∈ Finset.range mMax,
              (((132 * accCauchyZ.getD idx 0 * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                ((125 * (idx + 1).factorial : ℕ) : ℝ)) *
                evalChebZ (m2tRowZ mMax (idx + 1)) z) →
      let (okOut, rCP, rCN, rSCP, rSCN, rEPert) :=
        accumMonomInnerLoop ctx.nIn ctx.limC bsP2_88 ctx.t2mFactCols pairs
          true accCP accCN sCP sCN ePert salt
      okOut = true ∧
      rSCP ≤ sCP + pairs.length * (2 * sJCap * sJCap + 1073741789) ∧
      rSCN ≤ sCN + pairs.length * (2 * sJCap * sJCap + 1073741789) ∧
      ∃ outCauchyZ : List ℤ,
        PackedVecSum ctx.limC outCauchyZ rCP rCN rSCP rSCN ∧
        (∀ idx : ℕ, (outCauchyZ.getD idx 0).natAbs ≤
          (done + pairs.length) * ((2 ^ 240) * (6 ^ (2 * ctx.nIn - 2)) * (idx + 1).factorial)) ∧
        ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
          |(accPolyConv (α49 * (z + 1) / 2) +
              ∑ k ∈ Finset.range pairs.length,
                conv0 (Js.getD k (fun _ => 0)) (Ps.getD k (fun _ => 0)) (α49 * (z + 1) / 2)) -
            ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ (152 + 2 * mMax)) *
              ∑ idx ∈ Finset.range mMax,
                (((132 * outCauchyZ.getD idx 0 * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                  ((125 * (idx + 1).factorial : ℕ) : ℝ)) *
                  evalChebZ (m2tRowZ mMax (idx + 1)) z| ≤
            ((rEPert - ePert : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) ∧
          ePert ≤ rEPert := by
  intro colCap sJCap mMax pairs
  rcases hctx with ⟨hnIn, _, _, hsJ_lt, _, _, ht2m_len, ht2m_cols, _, _, _⟩
  induction pairs with
  | nil =>
      intro Js Ps done accCauchyZ accPolyConv accCP accCN sCP sCN ePert _ _ _ _ _ hPV hBnd hEv
      dsimp [accumMonomInnerLoop, accumMonomInnerLoopGen]
      refine ⟨rfl, by simp, by simp, accCauchyZ, hPV, by simpa using hBnd, fun z hz1 hz2 => ⟨?_, le_rfl⟩⟩
      rw [hEv z hz1 hz2]; simp
  | cons item pairsTail ih =>
      intro Js Ps done accCauchyZ accPolyConv accCP accCN sCP sCN ePert salt
        hsalt hlenJ hlenP hpairs hPV hBnd hEv
      cases Js with
      | nil => simp at hlenJ
      | cons J0 JsTail =>
          cases Ps with
          | nil => simp at hlenP
          | cons P0 PsTail =>
              rcases item with ⟨⟨nInPM, eJ, l1J, okJ, jP, jN, sJP, sJN⟩, ⟨cPFull, ePFull⟩⟩
              rcases hpairs 0 (by simp) with ⟨hPM0, hP0, hl1P0⟩
              simp only [List.getD_cons_zero] at hPM0 hP0 hl1P0
              rcases hPM0 with ⟨j88, hj88_len, hj88_l1, hJ0_tube, hl1J0, hokJ, hsJP_le, hsJN_le, hjPV⟩
              try dsimp only at hJ0_tube hl1J0 hokJ hsJP_le hsJN_le hjPV
              have hpairsTail : ∀ k < pairsTail.length,
                  ValidMonomPM ctx (pairsTail.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).1
                    (JsTail.getD k (fun _ => 0)) ∧
                  InBSTube1D 88 α49 (pairsTail.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).2
                    (PsTail.getD k (fun _ => 0)) ∧
                  bsL1 ((pairsTail.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).2.1.take ctx.nIn) ≤ 2 ^ 120 :=
                fun k hk => hpairs (k + 1) (Nat.succ_lt_succ hk)
              let cP := bsListTake ctx.nIn cPFull
              let eP := ePFull + bsL1 (bsListDrop ctx.nIn cPFull)
              have hP_tr : InChebTube 88 α49 (cP.map toIntBS) eP P0 := by
                have hz := (hP0.toZ α49_pos).trunc ctx.nIn
                have h1d : InBSTube1D 88 α49 (bsTubeTrunc ctx.nIn (cPFull, ePFull)) P0 :=
                  hz.to1D α49_pos hP0.1 fun x _ => by
                    have : α49 * (2 * (x / α49) - 1 + 1) / 2 = x := by field_simp [α49_pos.ne']; ring
                    rw [this]
                unfold InBSTube1D bsTubeTrunc at h1d
                simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd,
                  bsNormList_map_toIntBS] at h1d
                have he_eq : bsShiftDownErr ePFull 0 cPFull (bsNormList cP) = eP := by
                  unfold bsShiftDownErr
                  have hfp0 : bsFastPow2 0 = 1 := by rw [bsFastPow2_eq]; rfl
                  rw [hfp0, bsCeilDiv_eq]
                  unfold ceilDivNat
                  rw [Nat.add_sub_cancel, Nat.div_one]
                  dsimp [cP, eP]
                  simp only [bsL1_eq, bsVecSub_map, bsVecScale_map, toIntBS_pos, Nat.cast_one,
                    bsNormList_map_toIntBS, bsListTake_eq, List.map_take, bsListDrop_eq, List.map_drop]
                  have hsc1z : ∀ (ws : List ℤ), chebScaleZ 1 ws = ws := by
                    intro ws; induction ws with
                    | nil => rfl
                    | cons w wt ihw => simp [chebScaleZ, ihw]
                  rw [hsc1z]
                  unfold chebSubZ
                  have hdrop_l1 : ∀ (n : ℕ) (ws : List ℤ),
                      chebL1Nat (chebAddZ ws (chebScaleZ (-1) (ws.take n))) = chebL1Nat (ws.drop n) := by
                    intro n; induction n with
                    | zero => intro ws; cases ws <;> simp [chebAddZ, chebScaleZ, chebL1Nat]
                    | succ n' ihn =>
                        intro ws; cases ws with
                        | nil => rfl
                        | cons w wt =>
                            dsimp [List.take, List.drop, chebScaleZ, chebAddZ, chebL1Nat]
                            have : (w + -1 * w).natAbs = 0 := by ring_nf; rfl
                            rw [this, Nat.zero_add, ihn wt]
                  rw [hdrop_l1]
                rwa [he_eq] at h1d
              by_cases hzero : (Nat.beq (bsL1 cP) 0 && Nat.beq eP 0) = true
              · rcases Bool.and_eq_true_iff.mp hzero with ⟨hl0_b, he0_b⟩
                have hl0 : chebL1Nat (cP.map toIntBS) = 0 := by
                  rw [← bsL1_eq]; exact Nat.beq_eq.mp hl0_b
                have he0 : eP = 0 := Nat.beq_eq.mp he0_b
                have hP0_zero : ∀ x ∈ Icc (0 : ℝ) α49, P0 x = 0 := by
                  intro x hx
                  have hsup := hP_tr.sup_le α49_pos hx
                  rw [hl0, he0, Nat.add_zero, Nat.cast_zero, zero_mul] at hsup
                  exact abs_nonpos_iff.mp hsup
                have hconv0_zero : ∀ τ ∈ Icc (0 : ℝ) α49, conv0 J0 P0 τ = 0 := by
                  intro τ hτ
                  unfold conv0
                  refine (intervalIntegral.integral_congr fun u hu => ?_).trans intervalIntegral.integral_zero
                  rw [Set.uIcc_of_le hτ.1] at hu
                  rw [hP0_zero (τ - u) ⟨by linarith [hu.2], by linarith [hu.1, hτ.2]⟩, mul_zero]
                have hstep_def : accumMonomInnerLoop ctx.nIn ctx.limC bsP2_88 ctx.t2mFactCols
                    ((BSMonomPM.mk nInPM eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) :: pairsTail)
                    true accCP accCN sCP sCN ePert salt =
                    accumMonomInnerLoop ctx.nIn ctx.limC bsP2_88 ctx.t2mFactCols
                      pairsTail true accCP accCN sCP sCN ePert salt := by
                  rw [accumMonomInnerLoop_cons]
                  exact if_pos hzero
                rw [hstep_def]
                rcases ih JsTail PsTail done accCauchyZ accPolyConv accCP accCN sCP sCN ePert salt
                  hsalt (by simp at hlenJ; exact hlenJ) (by simp at hlenP; exact hlenP)
                  hpairsTail hPV hBnd hEv with
                  ⟨hok_out, hSCP, hSCN, outCauchyZ, houtPV, houtBnd, houtErr⟩
                refine ⟨hok_out,
                  by simp only [List.length_cons]
                     exact hSCP.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _),
                  by simp only [List.length_cons]
                     exact hSCN.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _),
                  outCauchyZ, houtPV,
                  fun idx => (houtBnd idx).trans (Nat.mul_le_mul_right _ (by simp)),
                  fun z hz1 hz2 => ?_⟩
                have hτ_in : α49 * (z + 1) / 2 ∈ Icc (0 : ℝ) α49 :=
                  ⟨div_nonneg (mul_nonneg α49_pos.le (by linarith only [hz1])) (by norm_num),
                   (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
                     (by have h := mul_le_mul_of_nonneg_left (by linarith only [hz2] : z + 1 ≤ 2) α49_pos.le
                         linarith only [h])⟩
                rw [List.length_cons, Finset.sum_range_succ']
                simp only [List.getD_cons_zero, List.getD_cons_succ]
                rw [hconv0_zero _ hτ_in, add_zero]
                exact houtErr z hz1 hz2
              · have hzerof : (Nat.beq (bsL1 cP) 0 && Nat.beq eP 0) = false :=
                  Bool.eq_false_iff.mpr hzero
                set vCols := (List.range ctx.nIn).map t2mFactColZ
                have hv_len : ctx.t2mFactCols.length = vCols.length := by simp [vCols, ht2m_len]
                have hAccP := bsAccumPacked_spec ctx.limC colCap cP ctx.t2mFactCols vCols hv_len
                  (fun k hk => by
                    have hk' : k < ctx.nIn := by rwa [← ht2m_len]
                    have hgv : vCols.getD k [] = t2mFactColZ k := by
                      rw [List.getD_eq_getElem _ _ (by simp [vCols, hk'])]; simp [vCols]
                    rw [hgv]; exact ht2m_cols k hk')
                rcases hEqP : bsAccumPacked cP ctx.t2mFactCols 0 0 0 0 with ⟨pP, pN, sPP, sPN⟩
                rw [hEqP] at hAccP
                rcases hAccP with ⟨hpPV, hsPP_le, hsPN_le⟩
                have hcP_len : cP.length ≤ ctx.nIn := by
                  dsimp [cP]; rw [bsListTake_eq]; exact List.length_take_le _ _
                have hcP_l1 : bsL1 cP ≤ 2 ^ 120 := by
                  dsimp [cP]; rw [bsListTake_eq]; exact hl1P0
                have hsPP_cap : sPP ≤ sJCap := by
                  dsimp [sJCap]
                  calc sPP ≤ bsL1 cP * colCap + cP.length * 1073741789 + 3 := hsPP_le
                    _ ≤ 2 ^ 120 * colCap + ctx.nIn * 1073741789 + 3 :=
                        Nat.add_le_add_right
                          (Nat.add_le_add (Nat.mul_le_mul_right _ hcP_l1)
                            (Nat.mul_le_mul_right _ hcP_len)) 3
                have hsPN_cap : sPN ≤ sJCap := by
                  dsimp [sJCap]
                  calc sPN ≤ bsL1 cP * colCap + cP.length * 1073741789 + 3 := hsPN_le
                    _ ≤ 2 ^ 120 * colCap + ctx.nIn * 1073741789 + 3 :=
                        Nat.add_le_add_right
                          (Nat.add_le_add (Nat.mul_le_mul_right _ hcP_l1)
                            (Nat.mul_le_mul_right _ hcP_len)) 3
                have hokP_true : (!(Nat.ble ctx.limC sPP) && !(Nat.ble ctx.limC sPN)) = true := by
                  have h1 : Nat.ble ctx.limC sPP = false :=
                    Bool.eq_false_iff.mpr (fun hc =>
                      not_le_of_gt (lt_of_le_of_lt hsPP_cap hsJ_lt) (Nat.ble_eq.mp hc))
                  have h2 : Nat.ble ctx.limC sPN = false :=
                    Bool.eq_false_iff.mpr (fun hc =>
                      not_le_of_gt (lt_of_le_of_lt hsPN_cap hsJ_lt) (Nat.ble_eq.mp hc))
                  rw [h1, h2]; rfl
                let supP := bsL1 cP + eP
                let errJ := bsCeilDiv (132 * eJ * supP) (125 * bsP2_88)
                let l1Jp := l1J + bsCeilDiv (132 * eJ) 125
                let errPt := bsCeilDiv (eP * l1Jp) bsP2_88
                let pairCauchy := polyMulZ (linCombVecZ j88 vCols) (linCombVecZ (cP.map toIntBS) vCols)
                let nextCauchyZ := chebAddZ accCauchyZ pairCauchy
                have hCauchyPV := hjPV.cauchyMul hpPV
                have hNextPV : PackedVecSum ctx.limC nextCauchyZ
                    (accCP + salt + (jP * pP + jN * pN))
                    (accCN + salt + (jP * pN + jN * pP))
                    (sCP + salt + (sJP * sPP + sJN * sPN))
                    (sCN + salt + (sJP * sPN + sJN * sPP)) := by
                  have h1 := (hPV.addSalt0 salt).addMulPos hCauchyPV 1
                  simp only [Nat.one_mul] at h1
                  refine h1.congr_getD fun i => ?_
                  simp only [nextCauchyZ, pairCauchy, getD_chebAddZ_pub, getD_chebScaleZ_pub,
                    Nat.cast_one, one_mul]
                have hstep_def : accumMonomInnerLoop ctx.nIn ctx.limC bsP2_88 ctx.t2mFactCols
                    ((BSMonomPM.mk nInPM eJ l1J okJ jP jN sJP sJN, (cPFull, ePFull)) :: pairsTail)
                    true accCP accCN sCP sCN ePert salt =
                    accumMonomInnerLoop ctx.nIn ctx.limC bsP2_88 ctx.t2mFactCols
                      pairsTail true
                      (accCP + salt + (jP * pP + jN * pN))
                      (accCN + salt + (jP * pN + jN * pP))
                      (sCP + salt + (sJP * sPP + sJN * sPN))
                      (sCN + salt + (sJP * sPN + sJN * sPP))
                      (ePert + (errJ + errPt)) (bsNextSalt salt) := by
                  rw [accumMonomInnerLoop_cons, if_neg hzero, hEqP]
                  dsimp only []
                  rw [hokJ, hokP_true]
                  rfl
                rw [hstep_def]
                let nextPolyConv : ℝ → ℝ := fun τ =>
                  accPolyConv τ + conv0 (evalChebScaled 88 α49 j88) (evalChebScaled 88 α49 (cP.map toIntBS)) τ
                have hNextBnd : ∀ idx : ℕ, (nextCauchyZ.getD idx 0).natAbs ≤
                    (done + 1) * ((2 ^ 240) * (6 ^ (2 * ctx.nIn - 2)) * (idx + 1).factorial) := by
                  intro idx
                  dsimp [nextCauchyZ]
                  rw [getD_chebAddZ_pub]
                  have hc1 := hBnd idx
                  have hc2 := cauchy_pair_entry_abs_le hnIn hj88_l1
                    (by rwa [← bsL1_eq]) idx
                  calc (accCauchyZ.getD idx 0 + pairCauchy.getD idx 0).natAbs
                      ≤ (accCauchyZ.getD idx 0).natAbs + (pairCauchy.getD idx 0).natAbs :=
                        Int.natAbs_add_le _ _
                    _ ≤ done * ((2 ^ 240) * (6 ^ (2 * ctx.nIn - 2)) * (idx + 1).factorial) +
                        (2 ^ 240) * (6 ^ (2 * ctx.nIn - 2)) * (idx + 1).factorial :=
                        Nat.add_le_add hc1 hc2
                    _ = (done + 1) * ((2 ^ 240) * (6 ^ (2 * ctx.nIn - 2)) * (idx + 1).factorial) :=
                        (Nat.succ_mul done _).symm
                have hNextEv : ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
                    nextPolyConv (α49 * (z + 1) / 2) =
                      ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ (152 + 2 * mMax)) *
                        ∑ idx ∈ Finset.range mMax,
                          (((132 * nextCauchyZ.getD idx 0 * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                            ((125 * (idx + 1).factorial : ℕ) : ℝ)) *
                            evalChebZ (m2tRowZ mMax (idx + 1)) z := by
                  intro z hz1 hz2
                  dsimp [nextPolyConv]
                  rw [hEv z hz1 hz2,
                      conv0_poly_eq_cauchy hnIn hj88_len (by rw [List.length_map]; exact hcP_len) hz1 hz2,
                      ← mul_add, ← Finset.sum_add_distrib]
                  congr 1; refine Finset.sum_congr rfl fun idx _ => ?_
                  dsimp [nextCauchyZ, pairCauchy, vCols]
                  rw [getD_chebAddZ_pub]
                  push_cast; ring
                rcases ih JsTail PsTail (done + 1) nextCauchyZ nextPolyConv
                  (accCP + salt + (jP * pP + jN * pN))
                  (accCN + salt + (jP * pN + jN * pP))
                  (sCP + salt + (sJP * sPP + sJN * sPN))
                  (sCN + salt + (sJP * sPN + sJN * sPP))
                  (ePert + (errJ + errPt)) (bsNextSalt salt) (bsNextSalt_le salt)
                  (by simp at hlenJ; exact hlenJ) (by simp at hlenP; exact hlenP)
                  hpairsTail hNextPV hNextBnd hNextEv with
                  ⟨hok_out, hSCP, hSCN, outCauchyZ, houtPV, houtBnd, houtErr⟩
                have hsProd1 : sJP * sPP + sJN * sPN ≤ 2 * sJCap * sJCap := by
                  calc sJP * sPP + sJN * sPN
                      ≤ sJCap * sJCap + sJCap * sJCap :=
                        Nat.add_le_add (Nat.mul_le_mul hsJP_le hsPP_cap) (Nat.mul_le_mul hsJN_le hsPN_cap)
                    _ = 2 * sJCap * sJCap := by rw [← Nat.two_mul, Nat.mul_assoc]
                have hsProd2 : sJP * sPN + sJN * sPP ≤ 2 * sJCap * sJCap := by
                  calc sJP * sPN + sJN * sPP
                      ≤ sJCap * sJCap + sJCap * sJCap :=
                        Nat.add_le_add (Nat.mul_le_mul hsJP_le hsPN_cap) (Nat.mul_le_mul hsJN_le hsPP_cap)
                    _ = 2 * sJCap * sJCap := by rw [← Nat.two_mul, Nat.mul_assoc]
                have hdone_eq : done + 1 + pairsTail.length = done + (pairsTail.length + 1) := by
                  rw [Nat.add_assoc, Nat.add_comm 1 pairsTail.length]
                have hstep_cap : ∀ (s0 a b L K : ℕ),
                    a ≤ 1073741789 → b ≤ K →
                    s0 + a + b + L * (K + 1073741789) ≤ s0 + (L + 1) * (K + 1073741789) := by
                  intro s0 a b L K ha hb
                  rw [Nat.succ_mul]
                  calc s0 + a + b + L * (K + 1073741789)
                      = s0 + (L * (K + 1073741789) + (b + a)) := by ring
                    _ ≤ s0 + (L * (K + 1073741789) + (K + 1073741789)) :=
                        Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hb ha) _) s0
                rw [List.length_cons, ← hdone_eq]
                refine ⟨hok_out,
                  hSCP.trans (hstep_cap sCP salt _ pairsTail.length (2 * sJCap * sJCap) hsalt hsProd1),
                  hSCN.trans (hstep_cap sCN salt _ pairsTail.length (2 * sJCap * sJCap) hsalt hsProd2),
                  outCauchyZ, houtPV, houtBnd, fun z hz1 hz2 => ?_⟩
                rcases houtErr z hz1 hz2 with ⟨herr_tail, hep_le⟩
                refine ⟨?_, (Nat.le_add_right ePert (errJ + errPt)).trans hep_le⟩
                have hτ_in : α49 * (z + 1) / 2 ∈ Icc (0 : ℝ) α49 :=
                  ⟨div_nonneg (mul_nonneg α49_pos.le (by linarith only [hz1])) (by norm_num),
                   (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
                     (by have h := mul_le_mul_of_nonneg_left (by linarith only [hz2] : z + 1 ≤ 2) α49_pos.le
                         linarith only [h])⟩
                have hyoung := young_pair_perturb_bound hJ0_tube hl1J0 hP_tr (α49 * (z + 1) / 2) hτ_in
                have herr_eq : (errJ + errPt : ℕ) =
                    ceilDivNat (132 * eJ * (chebL1Nat (cP.map toIntBS) + eP)) (125 * 2 ^ 88) +
                    ceilDivNat (eP * (l1J + ceilDivNat (132 * eJ) 125)) (2 ^ 88) := by
                  dsimp only [errJ, errPt, supP, l1Jp]
                  rw [bsCeilDiv_eq, bsCeilDiv_eq, bsCeilDiv_eq, bsP2_88_eq, bsL1_eq]
                rw [← herr_eq] at hyoung
                rw [Finset.sum_range_succ']
                simp only [List.getD_cons_zero, List.getD_cons_succ]
                let tailConv := ∑ k ∈ Finset.range pairsTail.length,
                  conv0 (JsTail.getD k (fun _ => 0)) (PsTail.getD k (fun _ => 0)) (α49 * (z + 1) / 2)
                let target := ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ (152 + 2 * mMax)) *
                  ∑ idx ∈ Finset.range mMax,
                    (((132 * outCauchyZ.getD idx 0 * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
                      ((125 * (idx + 1).factorial : ℕ) : ℝ)) *
                      evalChebZ (m2tRowZ mMax (idx + 1)) z
                have hsplit : (accPolyConv (α49 * (z + 1) / 2) +
                    (tailConv + conv0 J0 P0 (α49 * (z + 1) / 2))) - target =
                    (conv0 J0 P0 (α49 * (z + 1) / 2) -
                      conv0 (evalChebScaled 88 α49 j88) (evalChebScaled 88 α49 (cP.map toIntBS))
                        (α49 * (z + 1) / 2)) +
                    ((nextPolyConv (α49 * (z + 1) / 2) + tailConv) - target) := by
                  dsimp [nextPolyConv]; ring
                have hsub_helper : ∀ (a d r : ℕ), a + d ≤ r → r - a = d + (r - (a + d)) := by
                  intro a d r h; omega
                have hsub_ep := hsub_helper ePert (errJ + errPt) _ hep_le
                rw [hsplit, hsub_ep, Nat.cast_add, add_mul]
                exact (abs_add_le _ _).trans (add_le_add hyoung herr_tail)


end

end TruthMines.UnconditionalPrimeGaps
