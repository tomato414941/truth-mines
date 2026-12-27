module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.GammaRatio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Unbounded two-dimensional archimedean Gamma reflection and entire order bounds

Proves two archimedean inputs with no upper bound on the real or imaginary parts
of the shift parameter `μ : ℂ`:

1. **`realGamma_reflection_unbounded`**: Uniform Stirling reflection bound
   `‖Gammaℝ (1 - conj s + μ) / Gammaℝ (s + μ)‖ ≤ C * (1 + |s.im + μ.im| + |μ.re|) ^ (1 / 2 - s.re)`
   across all `-1 ≤ s.re ≤ 1 / 2` and all `μ : ℂ` with `-1 / 2 + δ_arch ≤ μ.re`,
   where `C ≥ 1` depends only on `δ_arch ∈ (0, 1 / 2]`.
2. **`inv_realGamma_entire_order`**: Global order-2 entire growth bound
   `‖(Gammaℝ (s + μ))⁻¹‖ ≤ Real.exp (b * (1 + ‖s‖) ^ 2)` across all `s : ℂ`,
   allowing Phragmén–Lindelöf strip bounds on `L` to be deduced directly from
   finite-order bounds on the entire completion `Λ`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HeckeTwistDensity

open Complex Finset Filter Topology
open scoped ComplexConjugate Classical
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE

/-! ## Mean-value interval helpers -/

private theorem mvt_upper_of_hasDerivAt {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hub : ∀ t ∈ Set.Icc a b, f' t ≤ M) :
    f b - f a ≤ M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Set.Icc a b) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t :=
      fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hd
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hc' : f' c ≤ M := hub c ⟨hc.1.le, hc.2.le⟩
    rw [hslope, div_le_iff₀ hba] at hc'
    exact hc'

private theorem mvt_lower_of_hasDerivAt {f f' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hlb : ∀ t ∈ Set.Icc a b, m ≤ f' t) :
    m * (b - a) ≤ f b - f a := by
  have h := mvt_upper_of_hasDerivAt (f := fun t => -f t) (f' := fun t => -f' t)
    (M := -m) hab (fun t ht => (hderiv t ht).neg) (fun t ht => neg_le_neg (hlb t ht))
  linarith

/-! ## Unbounded right-half-plane digamma bounds -/

private def digammaTerm (z : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹

private theorem digammaTerm_re (z : ℂ) (n : ℕ) :
    (digammaTerm z n).re =
      ((n : ℝ) + 1)⁻¹ - (z.re + n) / ((z.re + n) ^ 2 + z.im ^ 2) := by
  simp [digammaTerm, Complex.inv_re, Complex.normSq_apply, pow_two, div_eq_mul_inv]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem digammaTerm_re_nonneg {z : ℂ} (hz : 1 ≤ z.re) (n : ℕ) :
    0 ≤ (digammaTerm z n).re := by
  rw [digammaTerm_re, sub_nonneg]
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have h2 : (n : ℝ) + 1 ≤ z.re + n := by linarith
  have h3 : 0 < z.re + n := lt_of_lt_of_le h1 h2
  calc
    (z.re + n) / ((z.re + n) ^ 2 + z.im ^ 2)
      ≤ (z.re + n) / (z.re + n) ^ 2 := by
        apply div_le_div_of_nonneg_left h3.le (sq_pos_of_pos h3)
        nlinarith [sq_nonneg z.im]
    _ = (z.re + n)⁻¹ := by rw [sq, div_mul_eq_div_div, div_self h3.ne', one_div]
    _ ≤ ((n : ℝ) + 1)⁻¹ := inv_anti₀ h1 h2

/-- On `1 ≤ z.re`, every Euler summand of `digamma z + γ` has nonnegative real part,
giving a uniform lower bound `(digamma z).re ≥ -|γ|`. -/
theorem digamma_re_lower_of_one_le {z : ℂ} (hz : 1 ≤ z.re) :
    -|Real.eulerMascheroniConstant| ≤ (digamma z).re := by
  have hsum : HasSum (fun n : ℕ => (digammaTerm z n).re)
      ((digamma z).re + Real.eulerMascheroniConstant) := by
    have h := Complex.reCLM.hasSum (hasSum_digamma_of_re_pos (by linarith : 0 < z.re))
    simpa [digammaTerm] using h
  have h0 : 0 ≤ (digamma z).re + Real.eulerMascheroniConstant :=
    hsum.nonneg fun n => digammaTerm_re_nonneg hz n
  linarith [le_abs_self Real.eulerMascheroniConstant]

/-- Uniform upper bound on `(digamma z).re` across the entire half-plane `1 ≤ z.re`
with no upper bound on either `z.re` or `|z.im|`. -/
theorem digamma_re_upper_of_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.re →
      (digamma z).re ≤ Real.log (1 + z.re + |z.im|) + C := by
  let C : ℝ := 4 + |Real.eulerMascheroniConstant|
  refine ⟨C, by positivity, fun z hz => ?_⟩
  let R : ℝ := 1 + z.re + |z.im|
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [abs_nonneg z.im]
  let N : ℕ := Nat.ceil R
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by linarith)
  have hNR : (N : ℝ) ≤ 2 * R := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ R)
    linarith
  have hsum : HasSum (digammaTerm z) (digamma z + Real.eulerMascheroniConstant) :=
    hasSum_digamma_of_re_pos (by linarith : 0 < z.re)
  have hsplit := hsum.summable.sum_add_tsum_nat_add N
  rw [hsum.tsum_eq] at hsplit
  have hhead : (∑ n ∈ range N, digammaTerm z n).re ≤ 1 + Real.log (2 * R) := by
    rw [show (∑ n ∈ range N, digammaTerm z n).re =
      ∑ n ∈ range N, (digammaTerm z n).re from map_sum Complex.reCLM _ _]
    have hle : ∑ n ∈ range N, (digammaTerm z n).re ≤ ∑ n ∈ range N, ((n : ℝ) + 1)⁻¹ := by
      refine sum_le_sum fun n _ => ?_
      rw [digammaTerm_re]
      have hpos : 0 ≤ (z.re + n) / ((z.re + n) ^ 2 + z.im ^ 2) := by
        have : 0 ≤ z.re + (n : ℝ) := by positivity
        positivity
      linarith
    refine hle.trans ?_
    rw [sum_inv_natCast_add_one_real]
    refine (harmonic_le_one_add_log N).trans ?_
    have hN0 : 0 < (N : ℝ) := by positivity
    linarith [Real.log_le_log hN0 hNR]
  have htail : ‖∑' n : ℕ, digammaTerm z (n + N)‖ ≤ 2 := by
    have hss : Summable (fun n : ℕ => (‖z‖ + 1) * (1 / (((n + N : ℕ) : ℝ) + 1) ^ 2)) :=
      ((summable_nat_add_iff N).mpr summable_one_div_natCast_add_one_sq).mul_left (‖z‖ + 1)
    have hbd (n : ℕ) : ‖digammaTerm z (n + N)‖ ≤
        (‖z‖ + 1) * (1 / (((n + N : ℕ) : ℝ) + 1) ^ 2) := by
      have h := norm_inv_add_one_sub_inv_le (a := 1) zero_lt_one le_rfl hz le_rfl (n + N)
      simpa only [digammaTerm, one_mul, div_eq_mul_inv, mul_one] using h
    have hns := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hss
    have hzn : ‖z‖ + 1 ≤ 2 * (N : ℝ) := by
      have h1 := norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg (by linarith : 0 ≤ z.re)] at h1
      have hRN : R ≤ (N : ℝ) := Nat.le_ceil R
      dsimp only [R] at hRN
      linarith
    calc
      ‖∑' n : ℕ, digammaTerm z (n + N)‖
        ≤ ∑' n : ℕ, ‖digammaTerm z (n + N)‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' n : ℕ, (‖z‖ + 1) * (1 / (((n + N : ℕ) : ℝ) + 1) ^ 2) := hns.tsum_le_tsum hbd hss
      _ = (‖z‖ + 1) * ∑' n : ℕ, (1 / (((n + N : ℕ) : ℝ) + 1) ^ 2) := tsum_mul_left
      _ ≤ (2 * (N : ℝ)) * (N : ℝ)⁻¹ :=
        mul_le_mul hzn (tsum_one_div_natCast_add_add_one_sq_le hN1)
          (tsum_nonneg fun _ => by positivity) (by positivity)
      _ = 2 := by
        have hNne : (N : ℝ) ≠ 0 := by positivity
        field_simp [hNne]
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  have htre : (∑' n : ℕ, digammaTerm z (n + N)).re ≤ 2 :=
    (le_abs_self _).trans ((abs_re_le_norm _).trans htail)
  have hlog2 : Real.log (2 * R) ≤ Real.log R + 1 := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  dsimp only [C, R] at *
  linarith [neg_abs_le Real.eulerMascheroniConstant]

/-! ## Horizontal derivatives of `log ‖Gamma‖` and unbounded horizontal ratios -/

private theorem logNorm_hasDerivAt_real {F : ℂ → ℂ} {t : ℝ} {u : ℂ}
    (hf : HasDerivAt F u (t : ℂ)) (h0 : F (t : ℂ) ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log ‖F (y : ℂ)‖)
      (logDeriv F (t : ℂ)).re t := by
  have hnF := hf.div_const (F (t : ℂ))
  have hslit : F (t : ℂ) / F (t : ℂ) ∈ Complex.slitPlane := by
    rw [div_self h0]; simp [Complex.slitPlane]
  have hcomp : HasDerivAt (fun z : ℂ => Complex.log (F z / F (t : ℂ)))
      (u / F (t : ℂ)) (t : ℂ) := by
    simpa only [Function.comp_def, div_self h0, inv_one, one_mul] using
      (Complex.hasDerivAt_log hslit).comp (t : ℂ) hnF
  have hr := hcomp.real_of_complex.add_const (Real.log ‖F (t : ℂ)‖)
  have heq : (fun y : ℝ => (Complex.log (F (y : ℂ) / F (t : ℂ))).re + Real.log ‖F (t : ℂ)‖)
      =ᶠ[𝓝 t] (fun y : ℝ => Real.log ‖F (y : ℂ)‖) := by
    have hne : ∀ᶠ y : ℝ in 𝓝 t, F (y : ℂ) ≠ 0 :=
      (hf.continuousAt.comp Complex.continuous_ofReal.continuousAt)
        (isOpen_ne.mem_nhds h0)
    filter_upwards [hne] with y hy
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr h0)]
    ring
  rw [logDeriv_apply, hf.deriv]
  exact hr.congr_of_eventuallyEq heq.symm

private theorem logNorm_gamma_re_hasDerivAt (x y : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.log ‖Gamma ((t : ℂ) + (y : ℂ) * I)‖)
      (digamma ((x : ℂ) + (y : ℂ) * I)).re x := by
  let g (z : ℂ) : ℂ := z + (y : ℂ) * I
  let F := Gamma ∘ g
  have hg : HasDerivAt g 1 (x : ℂ) := (hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * I)
  have hre : 0 < (g (x : ℂ)).re := by simpa [g] using hx
  have hno : ∀ n : ℕ, g (x : ℂ) ≠ -(n : ℂ) := by
    intro n h
    rw [h, Complex.neg_re, Complex.natCast_re] at hre
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hF := (Complex.differentiableAt_Gamma _ hno).hasDerivAt.comp (x : ℂ) hg
  have hF0 : F (x : ℂ) ≠ 0 := Gamma_ne_zero hno
  have hlog := logNorm_hasDerivAt_real hF hF0
  rw [show logDeriv F (x : ℂ) = 1 * digamma (g (x : ℂ)) from hg.logDeriv_Gamma hno] at hlog
  simpa only [F, Function.comp_apply, g, one_mul] using hlog

/-- Unbounded horizontal Gamma ratio on `1 ≤ z.re`: for all `z, w : ℂ` with
`1 ≤ z.re ≤ w.re ≤ z.re + 2` and `w.im = z.im`,
`‖Gamma w / Gamma z‖ ≤ C * (1 + z.re + |z.im|) ^ (w.re - z.re)`. -/
theorem gamma_ratio_of_one_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z w : ℂ, 1 ≤ z.re → w.im = z.im →
      0 ≤ w.re - z.re → w.re - z.re ≤ 2 →
      ‖Gamma w / Gamma z‖ ≤ C * (1 + z.re + |z.im|) ^ (w.re - z.re) := by
  obtain ⟨C₀, hC₀, hdig⟩ := digamma_re_upper_of_one_le
  let M : ℝ := C₀ + Real.log 3
  have hM0 : 0 < M := by
    dsimp only [M]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  refine ⟨Real.exp (2 * M), Real.one_le_exp (by positivity), ?_⟩
  intro z w hz him hd0 hd2
  let f (t : ℝ) : ℝ := Real.log ‖Gamma ((t : ℂ) + (z.im : ℂ) * I)‖
  let L : ℝ := Real.log (1 + z.re + |z.im|) + M
  have hfD : ∀ t ∈ Set.Icc z.re w.re,
      HasDerivAt f (digamma ((t : ℂ) + (z.im : ℂ) * I)).re t :=
    fun t ht => logNorm_gamma_re_hasDerivAt t z.im (by linarith [ht.1])
  have hfB : ∀ t ∈ Set.Icc z.re w.re,
      (digamma ((t : ℂ) + (z.im : ℂ) * I)).re ≤ L := by
    intro t ht
    have ht1 : 1 ≤ ((t : ℂ) + (z.im : ℂ) * I).re := by simp; linarith [ht.1]
    have h1 := hdig ((t : ℂ) + (z.im : ℂ) * I) ht1
    have hre_t : ((t : ℂ) + (z.im : ℂ) * I).re = t := by simp
    have him_t : ((t : ℂ) + (z.im : ℂ) * I).im = z.im := by simp
    rw [hre_t, him_t] at h1
    have h3 : 1 + t + |z.im| ≤ 3 * (1 + z.re + |z.im|) := by
      linarith [ht.2, abs_nonneg z.im]
    have hlog3 : Real.log (1 + t + |z.im|) ≤ Real.log (1 + z.re + |z.im|) + Real.log 3 := by
      calc
        Real.log (1 + t + |z.im|)
          ≤ Real.log (3 * (1 + z.re + |z.im|)) :=
            Real.log_le_log (by linarith [ht.1, abs_nonneg z.im]) h3
        _ = Real.log 3 + Real.log (1 + z.re + |z.im|) :=
            Real.log_mul (by norm_num) (by linarith [abs_nonneg z.im])
        _ = _ := add_comm _ _
    dsimp only [L, M]
    linarith
  have hmvt := mvt_upper_of_hasDerivAt (by linarith : z.re ≤ w.re) hfD hfB
  have hzw_z : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
  have hzw_w : (w.re : ℂ) + (z.im : ℂ) * I = w := by
    rw [← him]; exact Complex.re_add_im w
  have hΓz : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have hΓw : Gamma w ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  rw [norm_div]
  apply (Real.log_le_log_iff (div_pos (norm_pos_iff.mpr hΓw) (norm_pos_iff.mpr hΓz))
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith [abs_nonneg z.im]) _))).mp
  rw [Real.log_div (norm_ne_zero_iff.mpr hΓw) (norm_ne_zero_iff.mpr hΓz),
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (by linarith [abs_nonneg z.im]) _).ne',
    Real.log_exp, Real.log_rpow (by linarith [abs_nonneg z.im])]
  dsimp only [f, L] at hmvt
  rw [hzw_z, hzw_w] at hmvt
  nlinarith [hM0]

/-! ## Unbounded real-Gamma reflection across `-1 ≤ s.re ≤ 1 / 2` -/

private theorem gamma_shift_inv (z : ℂ) : (Gamma z)⁻¹ = z / Gamma (z + 1) := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  rw [Gamma_add_one z h]
  field_simp

private theorem realGamma_ratio_le {a b : ℂ} (hr : a.re ≤ b.re) :
    ‖Gammaℝ b / Gammaℝ a‖ ≤ ‖Gamma (b / 2) / Gamma (a / 2)‖ := by
  rw [Gammaℝ_def, Gammaℝ_def, mul_div_mul_comm, norm_mul, norm_div,
    norm_cpow_eq_rpow_re_of_pos Real.pi_pos, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  apply mul_le_of_le_one_left (norm_nonneg _)
  refine (div_le_one (by positivity)).mpr ?_
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
  simp
  linarith

/-- Uniform reflection bound for `Gammaℝ` with **no upper bound** on either `μ.re`
or `|μ.im|`, depending only on the gap `δ_arch ∈ (0, 1 / 2]` from the pole `-1 / 2`. -/
theorem realGamma_reflection_unbounded {δ_arch : ℝ}
    (hδ : 0 < δ_arch) (hδ' : δ_arch ≤ 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (μ s : ℂ),
      -1 / 2 + δ_arch ≤ μ.re → -1 ≤ s.re → s.re ≤ 1 / 2 →
      ‖Gammaℝ (1 - conj s + μ) / Gammaℝ (s + μ)‖ ≤
        C * (1 + |s.im + μ.im| + |μ.re|) ^ (1 / 2 - s.re) := by
  obtain ⟨C₁, hC₁, hhigh⟩ := gamma_ratio_of_one_le
  obtain ⟨B, hB, hlow⟩ := gamma_ratio_vertical_strip
    (a := δ_arch / 2) (b := 4) (by linarith) (by linarith)
  let C₂ : ℝ := max 1 (5 * Real.exp (2 * B))
  have hmax_pos : 0 ≤ max C₁ C₂ := le_trans zero_le_one (le_trans hC₁ (le_max_left _ _))
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), ?_⟩
  intro μ s hμ hs hs'
  let z : ℂ := (s + μ) / 2
  let w : ℂ := (1 - conj s + μ) / 2
  have hz_re : z.re = (s.re + μ.re) / 2 := by simp [z]
  have hw_re : w.re = (1 - s.re + μ.re) / 2 := by simp [w]
  have him : w.im = z.im := by simp [z, w]
  have hzim : z.im = (s.im + μ.im) / 2 := by simp [z]
  have hd : w.re - z.re = 1 / 2 - s.re := by rw [hw_re, hz_re]; ring
  have hd0 : 0 ≤ 1 / 2 - s.re := by linarith
  have hd2 : 1 / 2 - s.re ≤ 2 := by linarith
  have hr : (s + μ).re ≤ (1 - conj s + μ).re := by simp; linarith
  have hbase := realGamma_ratio_le hr
  change ‖Gammaℝ (1 - conj s + μ) / Gammaℝ (s + μ)‖ ≤ ‖Gamma w / Gamma z‖ at hbase
  by_cases hz1 : 1 ≤ z.re
  · have hg := hhigh z w hz1 him (by rw [hd]; exact hd0) (by rw [hd]; exact hd2)
    rw [hd] at hg
    refine hbase.trans (hg.trans ?_)
    have hsc : 1 + z.re + |z.im| ≤ 1 + |s.im + μ.im| + |μ.re| := by
      rw [hz_re, hzim, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [le_abs_self μ.re, abs_nonneg (s.im + μ.im)]
    exact mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow (by linarith [abs_nonneg z.im]) hsc hd0)
      (by positivity) hmax_pos
  · push Not at hz1
    have hμ_up : μ.re < 3 := by linarith
    have hz_lo : -3 / 4 ≤ z.re := by linarith
    have hw_lo : δ_arch / 2 ≤ w.re := by linarith
    have hw_up : w.re ≤ 5 / 2 := by linarith
    have h0 := hlow (z.re + 1) w.re z.im 0
      (by linarith) (by linarith) hw_lo (by linarith)
    have hez : ((z.re + 1 : ℝ) : ℂ) + (z.im : ℂ) * I = z + 1 := by
      apply Complex.ext <;> simp
    have hew : (w.re : ℂ) + ((z.im + 0 : ℝ) : ℂ) * I = w := by
      apply Complex.ext <;> simp [him]
    rw [hez, hew, abs_zero, add_zero] at h0
    have hzn : ‖z‖ ≤ 5 * (1 + |z.im|) := by
      have hm : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith, hz1.le⟩
      nlinarith [norm_le_abs_re_add_abs_im z, abs_nonneg z.im]
    have hexp : Real.exp (B * |w.re - (z.re + 1)|) ≤ Real.exp (2 * B) := by
      apply Real.exp_le_exp.mpr
      have habs : |w.re - (z.re + 1)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    have hrp : (1 + |z.im|) ^ (1 / 2 - s.re) =
        (1 + |z.im|) * (1 + |z.im|) ^ (w.re - (z.re + 1)) := by
      have ht : 0 < 1 + |z.im| := by positivity
      rw [show 1 / 2 - s.re = 1 + (w.re - (z.re + 1)) by linarith,
        Real.rpow_add ht, Real.rpow_one]
    have hstep : ‖Gamma w / Gamma z‖ ≤
        (5 * Real.exp (2 * B)) * (1 + |z.im|) ^ (1 / 2 - s.re) := by
      rw [div_eq_mul_inv, gamma_shift_inv,
        show Gamma w * (z / Gamma (z + 1)) = z * (Gamma w / Gamma (z + 1)) by ring,
        norm_mul]
      refine (mul_le_mul hzn h0 (norm_nonneg _) (by positivity)).trans ?_
      calc
        _ ≤ (5 * (1 + |z.im|)) * (Real.exp (2 * B) *
            (1 + |z.im|) ^ (w.re - (z.re + 1))) := by gcongr
        _ = (5 * Real.exp (2 * B)) * (1 + |z.im|) ^ (1 / 2 - s.re) := by rw [hrp]; ring
    have hsc : 1 + |z.im| ≤ 1 + |s.im + μ.im| + |μ.re| := by
      rw [hzim, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (s.im + μ.im), abs_nonneg μ.re]
    refine hbase.trans (hstep.trans ?_)
    have hC2 : 5 * Real.exp (2 * B) ≤ max C₁ C₂ :=
      le_trans (le_max_right 1 _) (le_max_right _ _)
    exact mul_le_mul hC2
      (Real.rpow_le_rpow (by positivity) hsc hd0)
      (by positivity) hmax_pos

/-! ## Global order-2 entire growth bound for `(Gammaℝ (s + μ))⁻¹` -/

private theorem sinh_bounds_of_pos {u : ℝ} (hu : 0 < u) :
    u ≤ Real.sinh u ∧ Real.sinh u ≤ u * Real.exp u := by
  let f (t : ℝ) : ℝ := (Real.exp t - Real.exp (-t)) / 2
  let f' (t : ℝ) : ℝ := (Real.exp t + Real.exp (-t)) / 2
  have hfD : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (f' t) t := by
    intro t _
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa [f, f', sub_neg_eq_add] using (h1.sub h2).div_const 2
  have hlo : ∀ t ∈ Set.Icc (0 : ℝ) u, 1 ≤ f' t := by
    intro t _
    dsimp only [f']
    have hprod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp t - 1), Real.exp_pos (-t)]
  have hhi : ∀ t ∈ Set.Icc (0 : ℝ) u, f' t ≤ Real.exp u := by
    intro t ht
    dsimp only [f']
    have h1 : Real.exp t ≤ Real.exp u := Real.exp_le_exp.mpr ht.2
    have h2 : Real.exp (-t) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith [ht.1])
    linarith
  have hm_lo := mvt_lower_of_hasDerivAt hu.le hfD hlo
  have hm_hi := mvt_upper_of_hasDerivAt hu.le hfD hhi
  have hf0 : f 0 = 0 := by simp [f]
  have hfu : f u = Real.sinh u := (Real.sinh_eq u).symm
  rw [hf0, hfu, sub_zero, sub_zero, one_mul] at hm_lo
  rw [hf0, hfu, sub_zero, sub_zero, mul_comm] at hm_hi
  exact ⟨hm_lo, hm_hi⟩

private theorem norm_inv_gamma_one_add_im (y : ℝ) :
    ‖(Gamma (1 + (y : ℂ) * I))⁻¹‖ ≤ Real.exp (Real.pi * |y|) ∧
      ‖Gamma (1 + (y : ℂ) * I)‖ ≤ 1 := by
  by_cases hy : y = 0
  · subst hy
    simp only [ofReal_zero, zero_mul, add_zero, Gamma_one, inv_one, norm_one, abs_zero,
      mul_zero, Real.exp_zero, le_rfl, and_self]
  · have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy) I_ne_zero
    have h1 : Gamma (1 + (y : ℂ) * I) = ((y : ℂ) * I) * Gamma ((y : ℂ) * I) := by
      rw [add_comm]; exact Gamma_add_one _ hyI
    have hconj : Gamma (1 - (y : ℂ) * I) = conj (Gamma (1 + (y : ℂ) * I)) := by
      have hc : (1 : ℂ) - (y : ℂ) * I = conj (1 + (y : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [hc, Gamma_conj]
    have hrefl := Gamma_mul_Gamma_one_sub ((y : ℂ) * I)
    have hprod : Gamma (1 + (y : ℂ) * I) * conj (Gamma (1 + (y : ℂ) * I)) =
        ((y : ℂ) * I) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * I))) := by
      rw [← hconj, h1, mul_assoc, hrefl]
    have hsin : Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * I)) =
        (Real.sinh (Real.pi * y) : ℂ) * I := by
      rw [show (Real.pi : ℂ) * ((y : ℂ) * I) = ((Real.pi * y : ℝ) : ℂ) * I by push_cast; ring,
        Complex.sin_mul_I, Complex.ofReal_sinh]
    have hsq : ‖Gamma (1 + (y : ℂ) * I)‖ ^ 2 =
        (Real.pi * |y|) / |Real.sinh (Real.pi * y)| := by
      have hn := congrArg norm hprod
      rw [norm_mul, norm_conj, ← sq, hsin, norm_mul, norm_div, norm_mul, norm_I, mul_one,
        norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hn
      rw [hn]; ring
    let u : ℝ := Real.pi * |y|
    have hu : 0 < u := mul_pos Real.pi_pos (abs_pos.mpr hy)
    obtain ⟨hsinh_ge, hsinh_le⟩ := sinh_bounds_of_pos hu
    have hsinh_pos : 0 < Real.sinh u := lt_of_lt_of_le hu hsinh_ge
    have habs_sinh : |Real.sinh (Real.pi * y)| = Real.sinh u := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have hneg : Real.pi * y = -u := by
          dsimp only [u]; rw [abs_of_neg hlt]; ring
        rw [hneg, Real.sinh_neg, abs_neg, abs_of_pos hsinh_pos]
      · have hpos : Real.pi * y = u := by
          dsimp only [u]; rw [abs_of_pos hgt]
        rw [hpos, abs_of_pos hsinh_pos]
    rw [habs_sinh] at hsq
    have hup : ‖Gamma (1 + (y : ℂ) * I)‖ ≤ 1 := by
      have hdiv : u / Real.sinh u ≤ 1 := (div_le_one hsinh_pos).mpr hsinh_ge
      nlinarith [norm_nonneg (Gamma (1 + (y : ℂ) * I))]
    have hlo_sq : (Real.exp u)⁻¹ ^ 2 ≤ ‖Gamma (1 + (y : ℂ) * I)‖ ^ 2 := by
      rw [hsq]
      calc
        (Real.exp u)⁻¹ ^ 2 ≤ (Real.exp u)⁻¹ := by
          rw [inv_pow, ← Real.exp_nat_mul, inv_le_inv₀ (Real.exp_pos _) (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          push_cast; linarith
        _ = u / (u * Real.exp u) := by
          have hune : u ≠ 0 := hu.ne'
          field_simp [hune]
        _ ≤ u / Real.sinh u := div_le_div_of_nonneg_left hu.le hsinh_pos hsinh_le
    have hlo : (Real.exp u)⁻¹ ≤ ‖Gamma (1 + (y : ℂ) * I)‖ :=
      le_of_sq_le_sq hlo_sq (norm_nonneg _)
    refine ⟨?_, hup⟩
    rw [norm_inv]
    exact (inv_anti₀ (inv_pos.mpr (Real.exp_pos u)) hlo).trans_eq (inv_inv _)

private theorem norm_gamma_and_inv_of_one_le :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z : ℂ, 1 ≤ z.re →
      ‖(Gamma z)⁻¹‖ ≤ Real.exp (B * (1 + ‖z‖)) ∧
        ‖Gamma z‖ ≤ Real.exp (B * (1 + ‖z‖) ^ 2) := by
  obtain ⟨C₀, hC₀, hdig⟩ := digamma_re_upper_of_one_le
  let B : ℝ := max 1 (Real.pi + |Real.eulerMascheroniConstant| + C₀ + 4)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB2 : Real.pi + |Real.eulerMascheroniConstant| + C₀ + 4 ≤ B := le_max_right _ _
  refine ⟨B, hB1, fun z hz => ?_⟩
  let f (t : ℝ) : ℝ := Real.log ‖Gamma ((t : ℂ) + (z.im : ℂ) * I)‖
  have hfD : ∀ t ∈ Set.Icc (1 : ℝ) z.re,
      HasDerivAt f (digamma ((t : ℂ) + (z.im : ℂ) * I)).re t :=
    fun t ht => logNorm_gamma_re_hasDerivAt t z.im (by linarith [ht.1])
  have hzw : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
  have h1z : ((1 : ℝ) : ℂ) + (z.im : ℂ) * I = 1 + (z.im : ℂ) * I := by simp
  have hΓz : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have hΓ1 : Gamma (1 + (z.im : ℂ) * I) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  obtain ⟨hinv1, hup1⟩ := norm_inv_gamma_one_add_im z.im
  have hre_le : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (abs_re_le_norm z)
  have him_le : |z.im| ≤ ‖z‖ := abs_im_le_norm z
  constructor
  · have hlo := mvt_lower_of_hasDerivAt hz hfD
      (fun t ht => digamma_re_lower_of_one_le (by simp; linarith [ht.1]))
    dsimp only [f] at hlo
    rw [hzw, h1z] at hlo
    rw [norm_inv]
    apply (Real.log_le_log_iff (inv_pos.mpr (norm_pos_iff.mpr hΓz)) (Real.exp_pos _)).mp
    rw [Real.log_inv, Real.log_exp]
    have hl1 : -Real.log ‖Gamma (1 + (z.im : ℂ) * I)‖ ≤ Real.pi * |z.im| := by
      rw [norm_inv] at hinv1
      rw [← Real.log_inv]
      exact (Real.log_le_log (inv_pos.mpr (norm_pos_iff.mpr hΓ1)) hinv1).trans_eq (Real.log_exp _)
    have hstep1 : -Real.log ‖Gamma z‖ ≤
        (Real.pi + |Real.eulerMascheroniConstant|) * (1 + ‖z‖) := by
      have : |Real.eulerMascheroniConstant| * (z.re - 1) ≤
          |Real.eulerMascheroniConstant| * (1 + ‖z‖) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z])
          (abs_nonneg Real.eulerMascheroniConstant)
      have : Real.pi * |z.im| ≤ Real.pi * (1 + ‖z‖) :=
        mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · let U : ℝ := 1 + z.re + |z.im| + C₀
    have hup := mvt_upper_of_hasDerivAt (M := U) hz hfD (fun t ht => by
      have ht1 : 1 ≤ ((t : ℂ) + (z.im : ℂ) * I).re := by simp; linarith [ht.1]
      have hd := hdig ((t : ℂ) + (z.im : ℂ) * I) ht1
      have hre_t : ((t : ℂ) + (z.im : ℂ) * I).re = t := by simp
      have him_t : ((t : ℂ) + (z.im : ℂ) * I).im = z.im := by simp
      rw [hre_t, him_t] at hd
      have hlog : Real.log (1 + t + |z.im|) ≤ 1 + z.re + |z.im| :=
        (Real.log_le_self (by linarith [ht.1, abs_nonneg z.im])).trans (by linarith [ht.2])
      dsimp only [U]
      linarith)
    dsimp only [f] at hup
    rw [hzw, h1z] at hup
    apply (Real.log_le_log_iff (norm_pos_iff.mpr hΓz) (Real.exp_pos _)).mp
    rw [Real.log_exp]
    have hl1 : Real.log ‖Gamma (1 + (z.im : ℂ) * I)‖ ≤ 0 :=
      Real.log_nonpos (norm_nonneg _) hup1
    have hU : U ≤ (C₀ + 2) * (1 + ‖z‖) := by
      dsimp only [U]; nlinarith [norm_nonneg z]
    have hzr : z.re - 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hprod : (z.re - 1) * U ≤ (C₀ + 2) * (1 + ‖z‖) ^ 2 := by
      have h0b : 0 ≤ U := by dsimp only [U]; linarith [abs_nonneg z.im]
      calc
        (z.re - 1) * U ≤ (1 + ‖z‖) * ((C₀ + 2) * (1 + ‖z‖)) :=
          mul_le_mul hzr hU h0b (by positivity)
        _ = (C₀ + 2) * (1 + ‖z‖) ^ 2 := by ring
    have hB_le : (C₀ + 2) * (1 + ‖z‖) ^ 2 ≤ B * (1 + ‖z‖) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by linarith [Real.pi_pos, abs_nonneg Real.eulerMascheroniConstant])
        (sq_nonneg _)
    linarith

/-- Global order-2 entire upper bound on `‖(Gamma z)⁻¹‖` across all `z : ℂ`. -/
theorem norm_inv_gamma_entire_order :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, ‖(Gamma z)⁻¹‖ ≤ Real.exp (C * (1 + ‖z‖) ^ 2) := by
  obtain ⟨B, hB, hright⟩ := norm_gamma_and_inv_of_one_le
  let C : ℝ := 16 * B + 2 * Real.pi + 8
  have hC_eq : C = 16 * B + 2 * Real.pi + 8 := rfl
  refine ⟨C, by linarith [Real.pi_pos], fun z => ?_⟩
  by_cases hz1 : 1 ≤ z.re
  · refine (hright z hz1).1.trans (Real.exp_le_exp.mpr ?_)
    have h1 : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 2 := le_self_pow₀ (by linarith [norm_nonneg z]) (by decide)
    calc
      B * (1 + ‖z‖) ≤ B * (1 + ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ C * (1 + ‖z‖) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (sq_nonneg _)
  · by_cases hz0 : 0 ≤ z.re
    · rw [gamma_shift_inv, div_eq_mul_inv, norm_mul]
      have hz1' : 1 ≤ (z + 1).re := by simp; linarith
      have h1 := (hright (z + 1) hz1').1
      have hzn : ‖z‖ ≤ Real.exp ‖z‖ := by
        linarith [Real.add_one_le_exp ‖z‖]
      have hzn1 : 1 + ‖z + 1‖ ≤ 2 * (1 + ‖z‖) := by
        have htri := norm_add_le z 1
        rw [norm_one] at htri
        linarith [norm_nonneg z]
      refine (mul_le_mul hzn h1 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h12 : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 2 := le_self_pow₀ (by linarith [norm_nonneg z]) (by decide)
      have hb1 : B * (1 + ‖z + 1‖) ≤ 2 * B * (1 + ‖z‖) ^ 2 := by
        calc
          B * (1 + ‖z + 1‖) ≤ B * (2 * (1 + ‖z‖)) := mul_le_mul_of_nonneg_left hzn1 (by linarith)
          _ = 2 * B * (1 + ‖z‖) := by ring
          _ ≤ 2 * B * (1 + ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left h12 (by linarith)
      have hb2 : ‖z‖ + 2 * B * (1 + ‖z‖) ^ 2 ≤ (2 * B + 1) * (1 + ‖z‖) ^ 2 := by
        linarith [norm_nonneg z]
      calc
        ‖z‖ + B * (1 + ‖z + 1‖) ≤ ‖z‖ + 2 * B * (1 + ‖z‖) ^ 2 := add_le_add_right hb1 ‖z‖
        _ ≤ (2 * B + 1) * (1 + ‖z‖) ^ 2 := hb2
        _ ≤ C * (1 + ‖z‖) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (sq_nonneg _)
    · push Not at hz0
      have hw1 : 1 ≤ (1 - z).re := by simp; linarith
      have hrefl := Gamma_mul_Gamma_one_sub z
      have hinv : (Gamma z)⁻¹ =
          (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) * Gamma (1 - z) := by
        by_cases hsin0 : Complex.sin ((Real.pi : ℂ) * z) = 0
        · rw [hsin0, zero_div, zero_mul]
          have hgz : Gamma z = 0 ∨ Gamma (1 - z) = 0 := by
            by_contra hne
            push Not at hne
            have hprod := mul_ne_zero hne.1 hne.2
            rw [hrefl, hsin0, div_zero] at hprod
            exact hprod rfl
          rcases hgz with h0 | h0
          · simp [h0]
          · exact False.elim ((Gamma_ne_zero_of_re_pos (by linarith)) h0)
        · have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
          have hgz : Gamma z ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hrefl
            exact (div_ne_zero hpi hsin0) hrefl.symm
          apply mul_left_cancel₀ hgz
          rw [mul_inv_cancel₀ hgz]
          calc
            1 = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
                (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) := by
              field_simp [hpi, hsin0]
            _ = (Gamma z * Gamma (1 - z)) *
                (Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) := by rw [hrefl]
            _ = Gamma z * ((Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) * Gamma (1 - z)) := by
              ring
      rw [hinv, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hsin_le : ‖Complex.sin ((Real.pi : ℂ) * z)‖ / Real.pi ≤ Real.exp (Real.pi * ‖z‖) := by
        let w₀ : ℂ := (Real.pi : ℂ) * z
        have hs : ‖Complex.sin w₀‖ ≤ Real.exp ‖w₀‖ := by
          rw [Complex.sin, norm_div, Complex.norm_ofNat, norm_mul, norm_I, mul_one]
          have h1 := norm_sub_le (Complex.exp (-w₀ * I)) (Complex.exp (w₀ * I))
          have he1 : ‖Complex.exp (-w₀ * I)‖ ≤ Real.exp ‖w₀‖ := by
            rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
            refine (le_abs_self _).trans ((abs_re_le_norm _).trans ?_)
            rw [norm_mul, norm_neg, norm_I, mul_one]
          have he2 : ‖Complex.exp (w₀ * I)‖ ≤ Real.exp ‖w₀‖ := by
            rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
            refine (le_abs_self _).trans ((abs_re_le_norm _).trans ?_)
            rw [norm_mul, norm_I, mul_one]
          linarith
        have hw₀ : ‖w₀‖ = Real.pi * ‖z‖ := by
          dsimp only [w₀]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        rw [hw₀] at hs
        calc
          ‖Complex.sin w₀‖ / Real.pi
            ≤ ‖Complex.sin w₀‖ :=
              div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])
          _ ≤ Real.exp (Real.pi * ‖z‖) := hs
      have hg1 := (hright (1 - z) hw1).2
      have h1z : 1 + ‖1 - z‖ ≤ 2 * (1 + ‖z‖) := by
        have htri := norm_sub_le (1 : ℂ) z
        rw [norm_one] at htri
        linarith [norm_nonneg z]
      refine (mul_le_mul hsin_le hg1 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq1 : (1 + ‖1 - z‖) ^ 2 ≤ 4 * (1 + ‖z‖) ^ 2 := by
        calc
          (1 + ‖1 - z‖) ^ 2 ≤ (2 * (1 + ‖z‖)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1z 2
          _ = 4 * (1 + ‖z‖) ^ 2 := by ring
      have h12 : ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by
        have : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 2 := le_self_pow₀ (by linarith [norm_nonneg z]) (by decide)
        linarith [norm_nonneg z]
      have hb1 : B * (1 + ‖1 - z‖) ^ 2 ≤ 4 * B * (1 + ‖z‖) ^ 2 := by
        calc
          B * (1 + ‖1 - z‖) ^ 2 ≤ B * (4 * (1 + ‖z‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq1 (by linarith)
          _ = 4 * B * (1 + ‖z‖) ^ 2 := by ring
      have hb2 : Real.pi * ‖z‖ ≤ Real.pi * (1 + ‖z‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h12 Real.pi_pos.le
      calc
        Real.pi * ‖z‖ + B * (1 + ‖1 - z‖) ^ 2
          ≤ Real.pi * (1 + ‖z‖) ^ 2 + 4 * B * (1 + ‖z‖) ^ 2 := add_le_add hb2 hb1
        _ = (4 * B + Real.pi) * (1 + ‖z‖) ^ 2 := by ring
        _ ≤ C * (1 + ‖z‖) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (sq_nonneg _)

/-- For any complex shift `μ`, `(Gammaℝ (s + μ))⁻¹` is an entire function of order at most `2`. -/
theorem inv_realGamma_entire_order (μ : ℂ) :
    ∃ b : ℝ, 0 < b ∧ ∀ s : ℂ,
      ‖(Gammaℝ (s + μ))⁻¹‖ ≤ Real.exp (b * (1 + ‖s‖) ^ 2) := by
  obtain ⟨C, hC, hinv⟩ := norm_inv_gamma_entire_order
  let b : ℝ := (4 * C + 2) * (1 + ‖μ‖) ^ 2
  have hb_eq : b = (4 * C + 2) * (1 + ‖μ‖) ^ 2 := rfl
  refine ⟨b, by positivity, fun s => ?_⟩
  rw [Gammaℝ_def, mul_inv, norm_mul]
  have hpi : ‖((Real.pi : ℂ) ^ (-(s + μ) / 2))⁻¹‖ ≤ Real.exp (1 + ‖s + μ‖) := by
    rw [norm_inv, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le,
      Real.rpow_def_of_pos Real.pi_pos]
    apply Real.exp_le_exp.mpr
    have hlogpi : Real.log Real.pi ≤ 2 := by
      have : Real.pi ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at h2
        linarith [Real.pi_lt_four]
      exact (Real.log_le_iff_le_exp Real.pi_pos).mpr this
    have hre_eq : -(-(s + μ) / 2).re = (s.re + μ.re) / 2 := by simp; ring
    rw [hre_eq]
    have hre_le : (s.re + μ.re) / 2 ≤ ‖s + μ‖ / 2 := by
      rw [← Complex.add_re]
      exact div_le_div_of_nonneg_right ((le_abs_self _).trans (abs_re_le_norm (s + μ))) (by norm_num)
    have hlpos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
    nlinarith [norm_nonneg (s + μ)]
  have hg := hinv ((s + μ) / 2)
  have hsm : 1 + ‖(s + μ) / 2‖ ≤ (1 + ‖μ‖) * (1 + ‖s‖) := by
    rw [norm_div, Complex.norm_ofNat]
    have h1 := norm_add_le s μ
    nlinarith [norm_nonneg s, norm_nonneg μ]
  have hsm2 : 1 + ‖s + μ‖ ≤ (1 + ‖μ‖) * (1 + ‖s‖) := by
    have h1 := norm_add_le s μ
    nlinarith [norm_nonneg s, norm_nonneg μ]
  refine (mul_le_mul hpi hg (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : (1 + ‖(s + μ) / 2‖) ^ 2 ≤ (1 + ‖μ‖) ^ 2 * (1 + ‖s‖) ^ 2 := by
    calc
      (1 + ‖(s + μ) / 2‖) ^ 2 ≤ ((1 + ‖μ‖) * (1 + ‖s‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsm 2
      _ = (1 + ‖μ‖) ^ 2 * (1 + ‖s‖) ^ 2 := mul_pow _ _ 2
  have hlin : (1 + ‖μ‖) * (1 + ‖s‖) ≤ (1 + ‖μ‖) ^ 2 * (1 + ‖s‖) ^ 2 := by
    have h1 : 1 + ‖μ‖ ≤ (1 + ‖μ‖) ^ 2 := le_self_pow₀ (by linarith [norm_nonneg μ]) (by decide)
    have h2 : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := le_self_pow₀ (by linarith [norm_nonneg s]) (by decide)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith [sq_nonneg (1 + ‖s‖), sq_nonneg (1 + ‖μ‖)]

end TruthMines.Results.HeckeTwistDensity
