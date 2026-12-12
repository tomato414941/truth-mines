import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.CriticalAndUnforcedInfiniteShellRegularity

/-!
# Forced & Arbitrary-Sign Global `[0, ∞)` Regularity for Dyadic (`N_k = λ^k`) and Double-Exponential Infinite-Shell (`K = ∞`) Viscous Obukhov Cascades

Pure-kernel Lean 4 theorems advancing the infinite-shell (`K = ∞`) viscous Obukhov regularity
problem on both the **standard dyadic/geometric frequency sequence `N_k = λ^k`** (`λ > 1`, where
Stan Palasek, `arXiv:2605.13827v1`, Figure 1 Footnote `*`, conjectured that global regularity in the
3D-motivated parameter regime extends from `f = 0` to smooth external forcing) and on
**double-exponential scales `N_k = N₀^(b^k)`** (`N₀ > 1, b > 1`) for **arbitrary-sign** initial data
(eliminating any artificial `X_k(t) ≥ 0` positivity restriction):

1. **General-Scale Geometric-Decay & Positive-Part Viscous Activation Framework**:
   - Unified `HasGeomInvSq S q` scale class (`((S.N k)^2)⁻¹ ≤ q^k`, `0 < q < 1`) covering
     `dyadicScale` (`N_k = λ^k`), `geometricScale` (`N_k = N₀ λ^k`), and `doubleExpScale`
     (`N_k = N₀^(b^k)`).
   - Cutoff-uniform Sobolev `H^s` Grönwall estimate requiring only an upper bound on the **positive
     part** `(S.N m)^α * X_m(t) ≤ (ν / 2) * (S.N (m + 1))^2` for `m ≥ M_cut` (since negative modes
     `X_m(t) < 0` contribute nonpositively to high-shell Sobolev stretching), combined with
     countable-product Tychonoff–Arzelà–Ascoli `K → ∞` compactness, finite-cutoff Grönwall
     uniqueness in `L^∞_{loc}([0, ∞); 𝒞^{α + 1})`, and `[0, n + 1]` horizon gluing.
2. **Standard Dyadic (`N_k = λ^k`, `λ > 1`) Forced & Arbitrary-Sign Global `[0, ∞)` Regularity**:
   - **Full `𝒞^∞`-forcing resolution across `0 < α ≤ 2`** (including `[1, 2]` of the 3D-motivated
     shell-model intermittency interval `α ∈ [1, 5 / 2]` and the scale-critical endpoint `α = 2`):
     unique global `[0, ∞)` `𝒞^∞` solution for arbitrary-sign `X₀ ∈ 𝒞^∞ ∩ ℓ²` and **every**
     continuous locally uniformly `𝒞^∞` external force `f`.
   - **Gevrey / real-analytic / finite-band smooth forcing and arbitrary-sign unforced resolution
     across all `0 < α < 3`** (covering the entire 3D-motivated shell-model interval
     `α ∈ [1, 5 / 2]`): unique global `[0, ∞)` `𝒞^∞` solution for arbitrary-sign `X₀ ∈ 𝒞^∞ ∩ ℓ²`
     under every continuous `𝒞^∞` force satisfying `f_k(t) ≤ M_g(T) exp(-κ_T (λ^k)^γ)` with
     `γ > max 0 (2 α - 4)` — covering real-analytic forcing (`γ = 1`) for all `0 < α < 5 / 2`,
     super-analytic Gevrey forcing (`γ > 1`, e.g. Gaussian `γ = 2`) across `0 < α < 3`, all
     band-limited / eventually-nonpositive `𝒞^∞` forcing (`f_k(t) ≤ 0` for `k ≥ K_f`), and the
     unforced (`f ≡ 0`) system (with instantaneous two-sided Gaussian-in-frequency smoothing
     `|X_k(t)| ≤ √(2 E₀) exp(-(ν t / 4) (λ^k)^2)` for every `t > 0`).
3. **Arbitrary-Sign Unforced Regularity (`0 < α < 2 b + 1`) & Real-Analytic Forcing Obstruction to
   Palasek Blow-Up (`0 < α < 3 b / 2 + 1`, Including All `α ∈ (2, 5 / 2]`) on `N_k = N₀^(b^k)`**:
   - Resolves arbitrary-sign unforced (`f ≡ 0`) global `[0, ∞)` existence, uniqueness, and
     two-sided Gaussian smoothing across all `0 < α < 2 b + 1` (including `2 b < α < 2 b + 1`).
   - Proves that across all `0 < α < 3 b / 2 + 1` (in particular for all `b > 1` throughout
     `0 < α ≤ 5 / 2`, including Palasek's forced blow-up strip `1 < b < α / 2 ≤ 5 / 4`), **every**
     continuous real-analytic-in-frequency force `|f_k(t)| ≤ M_f(T) exp(-κ_T N_k)` yields a unique
     global `[0, ∞)` `𝒞^∞` solution, proving that Palasek's Theorem 1.3 deactivation force cannot
     be real-analytic in frequency (mirroring the Navier–Stokes analytic-forcing rigidity of
     Constantin, Ignatova, and Vicol, `arXiv:2609.20803`, Corollary 2.3).
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators BoundedContinuousFunction NNReal Topology

/-! ## Section 1: Unified geometric inverse-square scale framework (`HasGeomInvSq`) -/

/-- A `ScaleSequence S` has geometric inverse-square decay with ratio `q ∈ (0, 1)` when
`((S.N k)^2)⁻¹ ≤ q^k` for all `k ∈ ℕ`. This holds simultaneously for `dyadicScale` (`N_k = λ^k`),
`geometricScale` (`N_k = N₀ λ^k`), and `doubleExpScale` (`N_k = N₀^(b^k)`). -/
def HasGeomInvSq (S : ScaleSequence) (q : ℝ) : Prop :=
  0 < q ∧ q < 1 ∧ ∀ k : ℕ, ((S.N k) ^ 2)⁻¹ ≤ q ^ k

theorem geometricScale_hasGeomInvSq {N₀ lam : ℝ} (hN₀ : 1 ≤ N₀) (hlam : 1 < lam) :
    HasGeomInvSq (geometricScale N₀ lam hN₀ hlam) ((lam ^ 2)⁻¹) := by
  have hlam2 : 1 < lam ^ 2 := by nlinarith
  refine ⟨inv_pos.mpr (lt_trans zero_lt_one hlam2), inv_lt_one_of_one_lt₀ hlam2, fun k => ?_⟩
  rw [inv_pow]
  have hpow_pos : 0 < (lam ^ 2) ^ k := pow_pos (lt_trans zero_lt_one hlam2) k
  refine inv_anti₀ hpow_pos ?_
  change (lam ^ 2) ^ k ≤ (N₀ * lam ^ k) ^ 2
  have h1 : (lam ^ 2) ^ k = (lam ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  rw [h1, mul_pow]
  have hN2 : 1 ≤ N₀ ^ 2 := by nlinarith
  have hlk_nn : 0 ≤ (lam ^ k) ^ 2 := sq_nonneg _
  nlinarith

theorem dyadicScale_hasGeomInvSq {lam : ℝ} (hlam : 1 < lam) :
    HasGeomInvSq (dyadicScale lam hlam) ((lam ^ 2)⁻¹) := by
  have hg := geometricScale_hasGeomInvSq (N₀ := 1) le_rfl hlam
  refine ⟨hg.1, hg.2.1, fun k => ?_⟩
  rw [dyadicScale_N_eq_geometricScale_one hlam k]
  exact hg.2.2 k

theorem doubleExpScale_hasGeomInvSq {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) :
    HasGeomInvSq (doubleExpScale N₀ b hN₀ hb) (doubleExpGeomRatio N₀ b) := by
  have hq := doubleExpGeomRatio_bounds hN₀ hb
  exact ⟨hq.1, hq.2, doubleExpScale_inv_sq_le_geom hN₀ hb⟩

/-- Explicit Archimedean divergence `(S.N m)^γ ≥ C` for any `γ > 0` on any `HasGeomInvSq` scale. -/
theorem exists_scale_rpow_ge_of_hasGeomInvSq {S : ScaleSequence} {q γ : ℝ}
    (hq : HasGeomInvSq S q) (hγ : 0 < γ) (C : ℝ) :
    ∃ M : ℕ, ∀ m ≥ M, C ≤ (S.N m) ^ γ := by
  rcases hq with ⟨hq0, hq1, hq_inv⟩
  have hqinv_gt1 : 1 < q⁻¹ := one_lt_inv₀ hq0 |>.mpr hq1
  have hlog : 0 < Real.log (q⁻¹) := Real.log_pos hqinv_gt1
  have hslope : 0 < (γ / 2) * Real.log (q⁻¹) := mul_pos (half_pos hγ) hlog
  refine ⟨Nat.ceil (max 0 C / ((γ / 2) * Real.log (q⁻¹))), fun m hm => ?_⟩
  have hm_ge : max 0 C / ((γ / 2) * Real.log (q⁻¹)) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hm)
  have hmul : max 0 C ≤ (m : ℝ) * ((γ / 2) * Real.log (q⁻¹)) :=
    (div_le_iff₀ hslope).mp hm_ge
  have hsq_ge : (q⁻¹) ^ m ≤ (S.N m) ^ 2 := by
    rw [inv_pow]
    have hpos : 0 < (S.N m) ^ 2 := pow_pos (S.pos m) 2
    have h := hq_inv m
    have hqm_pos : 0 < q ^ m := pow_pos hq0 m
    exact (inv_le_comm₀ hpos hqm_pos).mp h
  have hrpow_ge : ((q⁻¹) ^ m) ^ (γ / 2) ≤ (S.N m) ^ γ := by
    have h1 := Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr hq0.le) m) hsq_ge (half_pos hγ).le
    rw [← Real.rpow_natCast (S.N m) 2, ← Real.rpow_mul (S.pos m).le] at h1
    have hexp : ((2 : ℕ) : ℝ) * (γ / 2) = γ := by push_cast; ring
    rwa [hexp] at h1
  have hexp_eq : ((q⁻¹) ^ m) ^ (γ / 2) = Real.exp ((m : ℝ) * ((γ / 2) * Real.log (q⁻¹))) := by
    have hqi_pos : 0 < q⁻¹ := inv_pos.mpr hq0
    rw [← Real.rpow_natCast (q⁻¹) m, ← Real.rpow_mul hqi_pos.le, Real.rpow_def_of_pos hqi_pos]
    congr 1; ring
  rw [hexp_eq] at hrpow_ge
  have hexp_ge : 1 + (m : ℝ) * ((γ / 2) * Real.log (q⁻¹)) ≤
      Real.exp ((m : ℝ) * ((γ / 2) * Real.log (q⁻¹))) := by
    linarith [Real.add_one_le_exp ((m : ℝ) * ((γ / 2) * Real.log (q⁻¹)))]
  have hC : C ≤ max 0 C := le_max_right 0 C
  linarith

/-- Super-polynomial absorption `(S.N m)^p * exp(-κ * (S.N m)^γ) ≤ ε` for large `m` whenever
`κ > 0`, `γ > 0`, `ε > 0`, and `HasGeomInvSq S q`. -/
theorem exists_poly_mul_exp_neg_rpow_le_of_hasGeomInvSq {S : ScaleSequence} {q : ℝ}
    (hq : HasGeomInvSq S q) (p : ℝ) {κ γ ε : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, (S.N m) ^ p * Real.exp (-κ * (S.N m) ^ γ) ≤ ε := by
  let n : ℕ := Nat.ceil (max 0 p / γ) + 1
  have hn_pos : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn_pos)
  have hp_add_le : p + γ ≤ (n : ℝ) * γ := by
    dsimp [n]; push_cast
    have h1 : max 0 p / γ ≤ (Nat.ceil (max 0 p / γ) : ℝ) := Nat.le_ceil _
    have h2 : max 0 p ≤ (Nat.ceil (max 0 p / γ) : ℝ) * γ := (div_le_iff₀ hγ).mp h1
    have h3 : p ≤ max 0 p := le_max_right 0 p
    linarith
  let C_num : ℝ := ((n : ℝ) / κ) ^ n
  have hCnum_pos : 0 < C_num := pow_pos (div_pos hn_r_pos hκ) n
  obtain ⟨M, hM⟩ := exists_scale_rpow_ge_of_hasGeomInvSq hq hγ (C_num / ε)
  refine ⟨M, fun m hm => ?_⟩
  let u : ℝ := (S.N m) ^ γ
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (S.pos m) γ
  have h1 : ((κ / (n : ℝ)) * u) ^ n ≤ Real.exp (κ * u) := by
    have hs1 : (κ / (n : ℝ)) * u ≤ Real.exp ((κ / (n : ℝ)) * u) :=
      le_trans (by linarith : _ ≤ (κ / (n : ℝ)) * u + 1) (Real.add_one_le_exp _)
    have hs2 := pow_le_pow_left₀ (by positivity) hs1 n
    rw [← Real.exp_nat_mul] at hs2
    have hexp_eq : (n : ℝ) * ((κ / (n : ℝ)) * u) = κ * u := by field_simp [hn_r_pos.ne']
    rwa [hexp_eq] at hs2
  have hun_exp : u ^ n * Real.exp (-κ * u) ≤ C_num := by
    rw [mul_pow] at h1
    have hm1 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-κ * u)).le
    have hcancel : Real.exp (κ * u) * Real.exp (-κ * u) = 1 := by
      rw [← Real.exp_add]
      have : κ * u + -κ * u = 0 := by ring
      rw [this, Real.exp_zero]
    rw [hcancel] at hm1
    have hm2 := mul_le_mul_of_nonneg_left hm1 hCnum_pos.le
    have hprod : C_num * ((κ / (n : ℝ)) ^ n * u ^ n * Real.exp (-κ * u)) =
        u ^ n * Real.exp (-κ * u) := by
      have hc1 : C_num * (κ / (n : ℝ)) ^ n = 1 := by
        dsimp [C_num]; rw [← mul_pow]
        have hb : ((n : ℝ) / κ) * (κ / (n : ℝ)) = 1 := by field_simp [hκ.ne', hn_r_pos.ne']
        rw [hb, one_pow]
      calc C_num * ((κ / (n : ℝ)) ^ n * u ^ n * Real.exp (-κ * u))
          = (C_num * (κ / (n : ℝ)) ^ n) * (u ^ n * Real.exp (-κ * u)) := by ring
        _ = u ^ n * Real.exp (-κ * u) := by rw [hc1, one_mul]
    rw [hprod, mul_one] at hm2
    exact hm2
  have hp_le_un : (S.N m) ^ p ≤ u ^ n / u := by
    rw [le_div_iff₀ hu_pos]
    have hlhs : (S.N m) ^ p * u = (S.N m) ^ (p + γ) := by
      dsimp [u]; rw [← Real.rpow_add (S.pos m)]
    have hrhs : u ^ n = (S.N m) ^ ((n : ℝ) * γ) := by
      dsimp [u]; rw [← Real.rpow_natCast ((S.N m) ^ γ) n, ← Real.rpow_mul (S.pos m).le]
      congr 1; ring
    rw [hlhs, hrhs]
    exact Real.rpow_le_rpow_of_exponent_le (S.one_le m) hp_add_le
  have hCu : C_num / ε ≤ u := hM m hm
  have hdiv_le : C_num / u ≤ ε := by
    rw [div_le_iff₀ hu_pos]
    have hm_ε := (div_le_iff₀ hε).mp hCu
    linarith
  calc (S.N m) ^ p * Real.exp (-κ * (S.N m) ^ γ)
      ≤ (u ^ n / u) * Real.exp (-κ * u) :=
        mul_le_mul_of_nonneg_right hp_le_un (Real.exp_pos _).le
    _ = (u ^ n * Real.exp (-κ * u)) / u := by ring
    _ ≤ C_num / u := div_le_div_of_nonneg_right hun_exp hu_pos.le
    _ ≤ ε := hdiv_le

/-- Uniform-in-`K` Sobolev `H^s` bound from a Besov `𝒞^{s+1}` bound on any `HasGeomInvSq` scale. -/
theorem general_shellSobolevEnergy_le_of_besov_succ {S : ScaleSequence} {q : ℝ}
    (hq : HasGeomInvSq S q) (s : ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (Y : ℕ → ℝ) (hY : ∀ k : ℕ, shellBesovTerm S (s + 1) Y k ≤ M) (K : ℕ) :
    shellSobolevEnergy S s K Y ≤ M ^ 2 / (2 * (1 - q)) := by
  rcases hq with ⟨hq0, hq1, hq_inv⟩
  have hterm : ∀ k ∈ Finset.range (K + 1),
      (S.N k) ^ (2 * s) * (Y k) ^ 2 ≤ M ^ 2 * q ^ k := by
    intro k _
    have hNk_pos : 0 < S.N k := S.pos k
    have hbesov := hY k
    have hnn : 0 ≤ shellBesovTerm S (s + 1) Y k :=
      mul_nonneg (Real.rpow_pos_of_pos hNk_pos _).le (abs_nonneg _)
    have hsq_le : (shellBesovTerm S (s + 1) Y k) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hnn hbesov 2
    have hid : (S.N k) ^ (2 * s) * (Y k) ^ 2 =
        (shellBesovTerm S (s + 1) Y k) ^ 2 * ((S.N k) ^ 2)⁻¹ := by
      unfold shellBesovTerm
      rw [mul_pow, sq_abs, ← Real.rpow_natCast ((S.N k) ^ (s + 1)) 2,
        ← Real.rpow_mul hNk_pos.le]
      have hexp : (s + 1) * (2 : ℕ) = 2 * s + 2 := by push_cast; ring
      rw [hexp, Real.rpow_add hNk_pos, Real.rpow_two]
      have hsq_ne : (S.N k) ^ 2 ≠ 0 := (pow_pos hNk_pos 2).ne'
      field_simp [hsq_ne]
    rw [hid]
    exact mul_le_mul hsq_le (hq_inv k) (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg M)
  unfold shellSobolevEnergy
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hgeom := sum_pow_le_one_div_one_sub hq0.le hq1 K
  have h1q : 0 < 1 - q := by linarith
  have hcomb : ((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (Y k) ^ 2 ≤
      ((1 : ℝ) / 2) * (M ^ 2 * (1 / (1 - q))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans hsum (mul_le_mul_of_nonneg_left hgeom (sq_nonneg M))
  have hrhs : ((1 : ℝ) / 2) * (M ^ 2 * (1 / (1 - q))) = M ^ 2 / (2 * (1 - q)) := by
    field_simp [h1q.ne']
  linarith

/-- Uniform-in-`K` tail kinetic energy decay `R_{M+1}(Y) ≤ B₂² / (2 (1 - q) N_{M+1}²)` from `𝒞^2`. -/
theorem general_shellTailEnergy_le_of_besov2 {S : ScaleSequence} {q : ℝ}
    (hq : HasGeomInvSq S q) {B₂ : ℝ} (_hB₂ : 0 ≤ B₂)
    (Y : ℕ → ℝ) (hY : ∀ k : ℕ, shellBesovTerm S 2 Y k ≤ B₂) (M K : ℕ) :
    shellTailEnergy (M + 1) K Y ≤ B₂ ^ 2 / (2 * (1 - q) * (S.N (M + 1)) ^ 2) := by
  rcases hq with ⟨hq0, hq1, hq_inv⟩
  have hNM_pos : 0 < (S.N (M + 1)) ^ 2 := pow_pos (S.pos (M + 1)) 2
  have hterm : ∀ k ∈ Finset.Ico (M + 1) (K + 1),
      (Y k) ^ 2 ≤ (B₂ ^ 2 / (S.N (M + 1)) ^ 2) * q ^ k := by
    intro k hk
    have hMk : M + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hNM_le : (S.N (M + 1)) ^ 2 ≤ (S.N k) ^ 2 := by
      rcases eq_or_lt_of_le hMk with rfl | hlt
      · exact le_rfl
      · exact pow_le_pow_left₀ (S.pos (M + 1)).le (S.strictMono hlt).le 2
    have hbesov := hY k
    have hnn : 0 ≤ shellBesovTerm S 2 Y k :=
      mul_nonneg (Real.rpow_pos_of_pos (S.pos k) _).le (abs_nonneg _)
    have hsq_le : (shellBesovTerm S 2 Y k) ^ 2 ≤ B₂ ^ 2 := pow_le_pow_left₀ hnn hbesov 2
    have hid : (Y k) ^ 2 = ((shellBesovTerm S 2 Y k) ^ 2 / (S.N k) ^ 2) * ((S.N k) ^ 2)⁻¹ := by
      unfold shellBesovTerm
      rw [Real.rpow_two, mul_pow, sq_abs]
      have hne : S.N k ≠ 0 := (S.pos k).ne'
      field_simp [hne]
    rw [hid]
    have hdiv_le : (shellBesovTerm S 2 Y k) ^ 2 / (S.N k) ^ 2 ≤ B₂ ^ 2 / (S.N (M + 1)) ^ 2 :=
      le_trans (div_le_div_of_nonneg_right hsq_le (sq_nonneg _))
        (div_le_div_of_nonneg_left (sq_nonneg B₂) hNM_pos hNM_le)
    exact mul_le_mul hdiv_le (hq_inv k) (inv_nonneg.mpr (sq_nonneg _))
      (div_nonneg (sq_nonneg B₂) hNM_pos.le)
  unfold shellTailEnergy
  have hsum1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum1
  have hsub : ∑ k ∈ Finset.Ico (M + 1) (K + 1), q ^ k ≤ ∑ k ∈ Finset.range (K + 1), q ^ k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => pow_nonneg hq0.le k)
    intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hgeom := le_trans hsub (sum_pow_le_one_div_one_sub hq0.le hq1 K)
  have h1q : 0 < 1 - q := by linarith
  have hcomb : ((1 : ℝ) / 2) * ∑ k ∈ Finset.Ico (M + 1) (K + 1), (Y k) ^ 2 ≤
      ((1 : ℝ) / 2) * ((B₂ ^ 2 / (S.N (M + 1)) ^ 2) * (1 / (1 - q))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans hsum1 (mul_le_mul_of_nonneg_left hgeom (div_nonneg (sq_nonneg B₂) hNM_pos.le))
  have hrhs : ((1 : ℝ) / 2) * ((B₂ ^ 2 / (S.N (M + 1)) ^ 2) * (1 / (1 - q))) =
      B₂ ^ 2 / (2 * (1 - q) * (S.N (M + 1)) ^ 2) := by
    field_simp [h1q.ne', hNM_pos.ne']
  linarith

/-! ## Section 2: General-scale positive-part-threshold Sobolev bound, `K → ∞` limit, uniqueness, and `[0, ∞)` gluing -/

/-- **Cutoff-Uniform Arbitrary-Sign Galerkin `H^s` Bound from Positive-Part Viscous Activation**:
whenever high shells `m ≥ M_cut` satisfy `(S.N m)^α * X_m(t) ≤ (ν / 2) * (S.N (m + 1))^2` (requiring
no lower bound on negative values `X_m(t) < 0`, since negative modes decrease high-shell Sobolev
stretching!), high-shell convective stretching is absorbed into `-(ν / 2) N_{m+1}^{2s+2} X_{m+1}²`
with zero loss for every `s ≥ 0`. -/
theorem galerkin_sobolev_bound_of_positive_part_threshold
    (S : ScaleSequence) {ν α s E_max F_s T : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hs : 0 ≤ s) (_hEmax : 0 ≤ E_max) (hFs : 0 ≤ F_s) (hT : 0 ≤ T)
    (M_cut K : ℕ) (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t)
    (hE_traj : ∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max)
    (hPos_act : ∀ t ∈ Set.Icc 0 T, ∀ m : ℕ, M_cut ≤ m → m ≤ K →
      (S.N m) ^ α * X t m ≤ (ν / 2) * (S.N (m + 1)) ^ 2)
    (hf_sob : ∀ t ∈ Set.Icc 0 T, shellSobolevEnergy S s K (f t) ≤ F_s) :
    let Λ_pos := (S.N M_cut) ^ α * Real.sqrt (2 * E_max)
    ∀ t ∈ Set.Icc 0 T,
      shellSobolevEnergy S s K (X t) ≤
        Real.exp (2 * Λ_pos * T) *
          (shellSobolevEnergy S s K (X 0) + (T / (ν * (S.N 0) ^ 2)) * F_s) := by
  dsimp only
  let Λ : ℝ := (S.N M_cut) ^ α * Real.sqrt (2 * E_max)
  have hΛ_nn : 0 ≤ Λ :=
    mul_nonneg (Real.rpow_pos_of_pos (S.pos M_cut) α).le (Real.sqrt_nonneg _)
  let R_s : ℝ := (1 / (ν * (S.N 0) ^ 2)) * F_s
  have hRs_nn : 0 ≤ R_s :=
    mul_nonneg (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _))) hFs
  let Φ : ℝ → ℝ := fun t => Real.exp (-(2 * Λ) * t) * shellSobolevEnergy S s K (X t) - R_s * t
  have hΦ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht
    have hexp_d :
        HasDerivAt (fun τ => Real.exp (-(2 * Λ) * τ)) (Real.exp (-(2 * Λ) * t) * (-(2 * Λ))) t :=
      ((hasDerivAt_id t).const_mul (-(2 * Λ))).exp |> fun h => by simpa using h
    have hsob_d := galerkinObukhov_shellSobolevEnergy_hasDerivAt S ν α s K X f t (hODE t ht)
    have hlin_d : HasDerivAt (fun τ => R_s * τ) R_s t := by
      simpa using (hasDerivAt_id t).const_mul R_s
    refine ⟨_, (hexp_d.mul hsob_d).sub hlin_d, ?_⟩
    have hstretch_le :
        -(ν / 2) * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
          (∑ m ∈ Finset.range K,
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) ≤
        2 * Λ * shellSobolevEnergy S s K (X t) := by
      have hdiss_split :
          (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) =
          (S.N 0) ^ (2 * s) * ((S.N 0) ^ 2 * (X t 0) ^ 2) +
            ∑ m ∈ Finset.range K,
              (S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2) :=
        (Finset.sum_range_succ' (fun k => (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) K).trans
          (add_comm _ _)
      have hd0_nn : 0 ≤ (ν / 2) * ((S.N 0) ^ (2 * s) * ((S.N 0) ^ 2 * (X t 0) ^ 2)) :=
        mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_pos_of_pos (S.pos 0) (2 * s)).le (by positivity))
      have hsob_split :
          2 * Λ * shellSobolevEnergy S s K (X t) =
          Λ * ((S.N 0) ^ (2 * s) * (X t 0) ^ 2) +
            ∑ m ∈ Finset.range K, Λ * ((S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2) := by
        unfold shellSobolevEnergy
        have h1 :
            2 * Λ * (((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k) ^ 2) =
            Λ * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k) ^ 2 := by ring
        rw [h1, Finset.sum_range_succ', mul_add, Finset.mul_sum, add_comm]
      have h0_le : 0 ≤ Λ * ((S.N 0) ^ (2 * s) * (X t 0) ^ 2) :=
        mul_nonneg hΛ_nn (mul_nonneg (Real.rpow_pos_of_pos (S.pos 0) (2 * s)).le (sq_nonneg _))
      have hpair : ∀ m ∈ Finset.range K,
          -(ν / 2) * ((S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2)) +
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2 ≤
          Λ * ((S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2) := by
        intro m hm
        have hmK : m ≤ K := le_of_lt (Finset.mem_range.mp hm)
        have hdiff_nn : 0 ≤ (S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s) := by
          have := Real.rpow_le_rpow (S.pos m).le (S.le_succ m) (by linarith : 0 ≤ 2 * s)
          linarith
        have hdiff_le : (S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s) ≤ (S.N (m + 1)) ^ (2 * s) := by
          linarith [Real.rpow_pos_of_pos (S.pos m) (2 * s)]
        have hΛw_nn : 0 ≤ Λ * ((S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2) :=
          mul_nonneg hΛ_nn (mul_nonneg (Real.rpow_pos_of_pos (S.pos (m + 1)) _).le (sq_nonneg _))
        by_cases hm_cut : M_cut ≤ m
        · rcases le_or_gt (X t m) 0 with hXm_np | hXm_pos
          · -- Negative/zero X_m(t): stretching term is ≤ 0!
            have hstr_np :
                ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
                  (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2 ≤ 0 := by
              have h1 : 0 ≤ ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * (S.N m) ^ α :=
                mul_nonneg hdiff_nn (Real.rpow_pos_of_pos (S.pos m) α).le
              have h2 : ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * (S.N m) ^ α * X t m ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos h1 hXm_np
              exact mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _)
            have hd_nn : 0 ≤ (ν / 2) *
                ((S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2)) :=
              mul_nonneg (by positivity)
                (mul_nonneg (Real.rpow_pos_of_pos (S.pos (m + 1)) _).le (by positivity))
            linarith
          · -- Positive X_m(t) > 0 on high shell m ≥ M_cut: (S.N m)^α * X_m(t) ≤ (ν / 2) N_{m+1}²
            have hact := hPos_act t ht m hm_cut hmK
            have hprod_nn : 0 ≤ (S.N m) ^ α * X t m :=
              mul_nonneg (Real.rpow_pos_of_pos (S.pos m) α).le hXm_pos.le
            have hm1 :
                ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * ((S.N m) ^ α * X t m) ≤
                (S.N (m + 1)) ^ (2 * s) * ((ν / 2) * (S.N (m + 1)) ^ 2) :=
              mul_le_mul hdiff_le hact hprod_nn (Real.rpow_pos_of_pos (S.pos (m + 1)) _).le
            have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (X t (m + 1)))
            linarith
        · -- Low shell m < M_cut: (S.N m)^α |X_m(t)| ≤ (S.N M_cut)^α √(2 E_max) = Λ
          have hm_lt : m < M_cut := Nat.lt_of_not_ge hm_cut
          have hN_le : (S.N m) ^ α ≤ (S.N M_cut) ^ α :=
            Real.rpow_le_rpow (S.pos m).le (S.strictMono hm_lt).le hα.le
          have hXm : |X t m| ≤ Real.sqrt (2 * E_max) :=
            le_trans (abs_mode_le_sqrt_two_mul_shellEnergy hmK (X t))
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hE_traj t ht) two_pos.le))
          have hprod_le : (S.N m) ^ α * |X t m| ≤ Λ :=
            mul_le_mul hN_le hXm (abs_nonneg _) (Real.rpow_pos_of_pos (S.pos M_cut) α).le
          have hm1 :
              ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * ((S.N m) ^ α * X t m) ≤
              (S.N (m + 1)) ^ (2 * s) * Λ := by
            calc ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * ((S.N m) ^ α * X t m)
                ≤ ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * ((S.N m) ^ α * |X t m|) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_pos_of_pos (S.pos m) α).le)
                    hdiff_nn
              _ ≤ (S.N (m + 1)) ^ (2 * s) * Λ :=
                  mul_le_mul hdiff_le hprod_le
                    (mul_nonneg (Real.rpow_pos_of_pos (S.pos m) α).le (abs_nonneg _))
                    (Real.rpow_pos_of_pos (S.pos (m + 1)) _).le
          have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (X t (m + 1)))
          have hd_nn : 0 ≤ (ν / 2) *
              ((S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2)) :=
            mul_nonneg (by positivity)
              (mul_nonneg (Real.rpow_pos_of_pos (S.pos (m + 1)) _).le (by positivity))
          linarith
      have hsum_pair := Finset.sum_le_sum hpair
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pair
      rw [hdiss_split, hsob_split]
      linarith
    have hforce_le :
        (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k)) -
          (ν / 2) * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) ≤
        R_s := by
      refine le_trans (weighted_forcing_dissipation_absorption S hν s K (X t) (f t)) ?_
      exact mul_le_mul_of_nonneg_left (hf_sob t ht)
        (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _)))
    have hsob_rate :
        -ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
          (∑ m ∈ Finset.range K,
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) +
          (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k)) ≤
        2 * Λ * shellSobolevEnergy S s K (X t) + R_s := by
      linarith
    have hexp_le_one : Real.exp (-(2 * Λ) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [ht.1]
    have hexp_pos : 0 < Real.exp (-(2 * Λ) * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hsob_rate hexp_pos.le
    have hRs_exp : Real.exp (-(2 * Λ) * t) * R_s ≤ R_s := by nlinarith
    linarith
  have hanti : AntitoneOn Φ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Φ (Set.Icc 0 T) := by
      intro t ht; rcases hΦ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Φ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩
    rw [hd.deriv]; exact hd_le
  intro t ht
  have hΦ_le : Φ t ≤ Φ 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have hΦ0 : Φ 0 = shellSobolevEnergy S s K (X 0) := by dsimp [Φ]; simp
  rw [hΦ0] at hΦ_le
  have h1 : Real.exp (-(2 * Λ) * t) * shellSobolevEnergy S s K (X t) ≤
      shellSobolevEnergy S s K (X 0) + R_s * T := by
    have hrt : R_s * t ≤ R_s * T := mul_le_mul_of_nonneg_left ht.2 hRs_nn
    dsimp [Φ] at hΦ_le; linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * Λ * t)).le
  have hexp_cancel :
      Real.exp (2 * Λ * t) * (Real.exp (-(2 * Λ) * t) * shellSobolevEnergy S s K (X t)) =
        shellSobolevEnergy S s K (X t) := by
    rw [← mul_assoc, ← Real.exp_add]
    have : 2 * Λ * t + -(2 * Λ) * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  have hexp_mono : Real.exp (2 * Λ * t) ≤ Real.exp (2 * Λ * T) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hrhs_nn : 0 ≤ shellSobolevEnergy S s K (X 0) + R_s * T :=
    add_nonneg (shellSobolevEnergy_nonneg S s K (X 0)) (mul_nonneg hRs_nn hT)
  have h2 := le_trans hmul (mul_le_mul_of_nonneg_right hexp_mono hrhs_nn)
  have hrew : R_s * T = (T / (ν * (S.N 0) ^ 2)) * F_s := by dsimp [R_s]; ring
  rwa [hrew] at h2

/-- **General-Scale Finite-Cutoff Grönwall Uniqueness in `L^∞([0, T]; 𝒞^{α + 1})`**:
holds on every `ScaleSequence S` satisfying `HasGeomInvSq S q` (covering `dyadicScale`,
`geometricScale`, and `doubleExpScale`), for all `ν ≥ 0, α ≥ 0` and arbitrary forcing `f`. -/
theorem general_infinite_shell_uniqueness_on_Icc {S : ScaleSequence} {q ν α B T : ℝ}
    (hq : HasGeomInvSq S q) (hν : 0 ≤ ν) (hα : 0 ≤ α) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (X Y f : ℝ → ℕ → ℝ)
    (hinit : ∀ k : ℕ, X 0 k = Y 0 k)
    (hX_ode : ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
      HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t)
    (hY_ode : ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
      HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t)
    (hXY_besov : ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
      shellBesovTerm S (α + 1) (X t) k ≤ B ∧ shellBesovTerm S (α + 1) (Y t) k ≤ B) :
    ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, X t k = Y t k := by
  let D : ℝ → ℕ → ℝ := fun t k => X t k - Y t k
  have hXY_α : ∀ t ∈ Set.Icc 0 T, ∀ j : ℕ,
      (S.N j) ^ α * |X t j| ≤ B ∧ (S.N j) ^ α * |Y t j| ≤ B ∧ |D t j| ≤ 2 * B / S.N j := by
    intro t ht j
    have hNj_pos : 0 < S.N j := S.pos j
    have hNj_ge1 : 1 ≤ S.N j := S.one_le j
    have hα_ge1 : 1 ≤ (S.N j) ^ α := Real.one_le_rpow hNj_ge1 hα
    have hpow_split : (S.N j) ^ (α + 1) = (S.N j) ^ α * S.N j :=
      Real.rpow_add_one hNj_pos.ne' α
    rcases hXY_besov t ht j with ⟨hXb, hYb⟩
    unfold shellBesovTerm at hXb hYb
    rw [hpow_split] at hXb hYb
    have hX1 : (S.N j) ^ α * |X t j| ≤ B := by
      have hm : ((S.N j) ^ α * |X t j|) * 1 ≤ (S.N j) ^ α * S.N j * |X t j| := by
        calc ((S.N j) ^ α * |X t j|) * 1
            ≤ ((S.N j) ^ α * |X t j|) * S.N j :=
              mul_le_mul_of_nonneg_left hNj_ge1
                (mul_nonneg (Real.rpow_pos_of_pos hNj_pos α).le (abs_nonneg _))
          _ = (S.N j) ^ α * S.N j * |X t j| := by ring
      linarith
    have hY1 : (S.N j) ^ α * |Y t j| ≤ B := by
      have hm : ((S.N j) ^ α * |Y t j|) * 1 ≤ (S.N j) ^ α * S.N j * |Y t j| := by
        calc ((S.N j) ^ α * |Y t j|) * 1
            ≤ ((S.N j) ^ α * |Y t j|) * S.N j :=
              mul_le_mul_of_nonneg_left hNj_ge1
                (mul_nonneg (Real.rpow_pos_of_pos hNj_pos α).le (abs_nonneg _))
          _ = (S.N j) ^ α * S.N j * |Y t j| := by ring
      linarith
    have hD1 : |D t j| ≤ 2 * B / S.N j := by
      rw [le_div_iff₀ hNj_pos]
      have habs : |X t j - Y t j| * S.N j ≤ |X t j| * S.N j + |Y t j| * S.N j := by
        have := mul_le_mul_of_nonneg_right (abs_sub (X t j) (Y t j)) hNj_pos.le
        linarith
      have hxN : |X t j| * S.N j ≤ (S.N j) ^ α * S.N j * |X t j| := by
        calc |X t j| * S.N j = 1 * (S.N j * |X t j|) := by ring
          _ ≤ (S.N j) ^ α * (S.N j * |X t j|) :=
            mul_le_mul_of_nonneg_right hα_ge1 (mul_nonneg hNj_pos.le (abs_nonneg _))
          _ = (S.N j) ^ α * S.N j * |X t j| := by ring
      have hyN : |Y t j| * S.N j ≤ (S.N j) ^ α * S.N j * |Y t j| := by
        calc |Y t j| * S.N j = 1 * (S.N j * |Y t j|) := by ring
          _ ≤ (S.N j) ^ α * (S.N j * |Y t j|) :=
            mul_le_mul_of_nonneg_right hα_ge1 (mul_nonneg hNj_pos.le (abs_nonneg _))
          _ = (S.N j) ^ α * S.N j * |Y t j| := by ring
      dsimp [D]; linarith
    exact ⟨hX1, hY1, hD1⟩
  have htrunc_bound : ∀ (K : ℕ), ∀ t ∈ Set.Icc 0 T,
      ∑ k ∈ Finset.range (K + 1), (D t k) ^ 2 ≤
        Real.exp (8 * B * T) * ((8 * B ^ 3 * T) / (S.N (K + 1)) ^ 2) := by
    intro K
    let err_K : ℝ := (8 * B ^ 3) / (S.N (K + 1)) ^ 2
    have herr_nn : 0 ≤ err_K := div_nonneg (by positivity) (sq_nonneg _)
    let W : ℝ → ℝ := fun t =>
      Real.exp (-(8 * B) * t) * (∑ k ∈ Finset.range (K + 1), (D t k) ^ 2) - err_K * t
    have hW_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt W d t ∧ d ≤ 0 := by
      intro t ht
      have hexp_d : HasDerivAt (fun τ => Real.exp (-(8 * B) * τ))
          (Real.exp (-(8 * B) * t) * (-(8 * B))) t :=
        ((hasDerivAt_id t).const_mul (-(8 * B))).exp |> fun h => by simpa using h
      let rhs_diff : ℕ → ℝ := fun k =>
        obukhovInfinitePhysicalRHS S ν α (X t) (f t) k -
          obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k
      have hterm_d : ∀ k ∈ Finset.range (K + 1),
          HasDerivAt (fun τ => (D τ k) ^ 2) (2 * D t k * rhs_diff k) t := by
        intro k _
        have hdD : HasDerivAt (fun τ => D τ k) (rhs_diff k) t :=
          (hX_ode t ht k).sub (hY_ode t ht k)
        convert hdD.pow 2 using 1; ring
      have hsum_d : HasDerivAt (fun τ => ∑ k ∈ Finset.range (K + 1), (D τ k) ^ 2)
          (∑ k ∈ Finset.range (K + 1), 2 * D t k * rhs_diff k) t :=
        (HasDerivAt.sum hterm_d).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ => by simp)
      have hlin_d : HasDerivAt (fun τ => err_K * τ) err_K t := by
        simpa using (hasDerivAt_id t).const_mul err_K
      refine ⟨_, (hexp_d.mul hsum_d).sub hlin_d, ?_⟩
      have hpt : ∀ k ∈ Finset.range (K + 1),
          2 * D t k * rhs_diff k ≤
            5 * B * (D t k) ^ 2 +
              B * (if k = 0 then 0 else (D t (k - 1)) ^ 2) +
              2 * B * (D t (k + 1)) ^ 2 := by
        intro k _
        dsimp [rhs_diff, obukhovInfinitePhysicalRHS]
        have hdiss : -2 * ν * (S.N k) ^ 2 * (D t k) ^ 2 ≤ 0 := by
          have : 0 ≤ 2 * ν * (S.N k) ^ 2 * (D t k) ^ 2 := by positivity
          linarith
        have hhhl :
            -2 * D t k * ((S.N k) ^ α * (X t (k + 1)) ^ 2 - (S.N k) ^ α * (Y t (k + 1)) ^ 2) ≤
            2 * B * (D t k) ^ 2 + 2 * B * (D t (k + 1)) ^ 2 := by
          have hrew :
              -2 * D t k * ((S.N k) ^ α * (X t (k + 1)) ^ 2 - (S.N k) ^ α * (Y t (k + 1)) ^ 2) =
              -((S.N k) ^ α * (X t (k + 1) + Y t (k + 1))) * (2 * D t k * D t (k + 1)) := by
            dsimp [D]; ring
          rw [hrew]
          have hNk_le : (S.N k) ^ α ≤ (S.N (k + 1)) ^ α :=
            Real.rpow_le_rpow (S.pos k).le (S.le_succ k) hα
          rcases hXY_α t ht (k + 1) with ⟨hXkp, hYkp, _⟩
          have hcoef : |(S.N k) ^ α * (X t (k + 1) + Y t (k + 1))| ≤ 2 * B := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos k) α)]
            calc (S.N k) ^ α * |X t (k + 1) + Y t (k + 1)|
                ≤ (S.N (k + 1)) ^ α * (|X t (k + 1)| + |Y t (k + 1)|) :=
                  mul_le_mul hNk_le (abs_add_le _ _) (abs_nonneg _)
                    (Real.rpow_pos_of_pos (S.pos (k + 1)) α).le
              _ ≤ 2 * B := by linarith
          have hab : |2 * D t k * D t (k + 1)| ≤ (D t k) ^ 2 + (D t (k + 1)) ^ 2 := by
            have h1 : 2 * |D t k| * |D t (k + 1)| ≤ (D t k) ^ 2 + (D t (k + 1)) ^ 2 := by
              have hsq := sq_nonneg (|D t k| - |D t (k + 1)|)
              nlinarith [sq_abs (D t k), sq_abs (D t (k + 1))]
            have h2 : |2 * D t k * D t (k + 1)| = 2 * |D t k| * |D t (k + 1)| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]
            linarith
          have hle_abs := le_abs_self (-((S.N k) ^ α * (X t (k + 1) + Y t (k + 1))) *
            (2 * D t k * D t (k + 1)))
          rw [abs_mul, abs_neg] at hle_abs
          have hm := mul_le_mul hcoef hab (abs_nonneg _) (by positivity)
          linarith
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, zero_add] at hhhl hdiss ⊢
          have hexp :
              2 * D t 0 *
                ((-ν * (S.N 0) ^ 2 * X t 0 + 0 - (S.N 0) ^ α * (X t 1) ^ 2 + f t 0) -
                 (-ν * (S.N 0) ^ 2 * Y t 0 + 0 - (S.N 0) ^ α * (Y t 1) ^ 2 + f t 0)) =
              -2 * ν * (S.N 0) ^ 2 * (D t 0) ^ 2 +
                (-2 * D t 0 * ((S.N 0) ^ α * (X t 1) ^ 2 - (S.N 0) ^ α * (Y t 1) ^ 2)) := by
            dsimp [D]; ring
          rw [hexp]
          have : 0 ≤ 3 * B * (D t 0) ^ 2 := by positivity
          linarith
        · simp only [hk0, ↓reduceIte]
          have hexp :
              2 * D t k *
                ((-ν * (S.N k) ^ 2 * X t k + (S.N (k - 1)) ^ α * X t (k - 1) * X t k -
                  (S.N k) ^ α * (X t (k + 1)) ^ 2 + f t k) -
                 (-ν * (S.N k) ^ 2 * Y t k + (S.N (k - 1)) ^ α * Y t (k - 1) * Y t k -
                  (S.N k) ^ α * (Y t (k + 1)) ^ 2 + f t k)) =
              -2 * ν * (S.N k) ^ 2 * (D t k) ^ 2 +
                2 * ((S.N (k - 1)) ^ α * X t (k - 1)) * (D t k) ^ 2 +
                ((S.N (k - 1)) ^ α * Y t k) * (2 * D t k * D t (k - 1)) +
                (-2 * D t k * ((S.N k) ^ α * (X t (k + 1)) ^ 2 -
                  (S.N k) ^ α * (Y t (k + 1)) ^ 2)) := by
            dsimp [D]; ring
          rw [hexp]
          rcases hXY_α t ht (k - 1) with ⟨hXkm, _, _⟩
          rcases hXY_α t ht k with ⟨_, hYk, _⟩
          have hlhh1 : 2 * ((S.N (k - 1)) ^ α * X t (k - 1)) * (D t k) ^ 2 ≤
              2 * B * (D t k) ^ 2 := by
            have h1 : (S.N (k - 1)) ^ α * X t (k - 1) ≤ B := by
              refine le_trans (le_abs_self _) ?_
              rwa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos (k - 1)) α)]
            nlinarith [sq_nonneg (D t k)]
          have hlhh2 : ((S.N (k - 1)) ^ α * Y t k) * (2 * D t k * D t (k - 1)) ≤
              B * (D t k) ^ 2 + B * (D t (k - 1)) ^ 2 := by
            have hkm_le : (S.N (k - 1)) ^ α ≤ (S.N k) ^ α := by
              have hlt : k - 1 < k := by omega
              exact Real.rpow_le_rpow (S.pos (k - 1)).le (S.strictMono hlt).le hα
            have hcoef : |(S.N (k - 1)) ^ α * Y t k| ≤ B := by
              rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos (k - 1)) α)]
              exact le_trans (mul_le_mul_of_nonneg_right hkm_le (abs_nonneg _)) hYk
            have hab : |2 * D t k * D t (k - 1)| ≤ (D t k) ^ 2 + (D t (k - 1)) ^ 2 := by
              have h1 : 2 * |D t k| * |D t (k - 1)| ≤ (D t k) ^ 2 + (D t (k - 1)) ^ 2 := by
                have hsq := sq_nonneg (|D t k| - |D t (k - 1)|)
                nlinarith [sq_abs (D t k), sq_abs (D t (k - 1))]
              have h2 : |2 * D t k * D t (k - 1)| = 2 * |D t k| * |D t (k - 1)| := by
                rw [abs_mul, abs_mul, abs_of_pos two_pos]
              linarith
            have hle_abs := le_abs_self (((S.N (k - 1)) ^ α * Y t k) * (2 * D t k * D t (k - 1)))
            rw [abs_mul] at hle_abs
            have hm := mul_le_mul hcoef hab (abs_nonneg _) hB
            linarith
          linarith
      have hsum_pt := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum_pt
      have hshift_prev :
          ∑ k ∈ Finset.range (K + 1), (if k = 0 then (0 : ℝ) else (D t (k - 1)) ^ 2) ≤
            ∑ k ∈ Finset.range (K + 1), (D t k) ^ 2 := by
        rw [Finset.sum_range_succ' (fun k => if k = 0 then (0 : ℝ) else (D t (k - 1)) ^ 2) K]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_succ K)) (fun _ _ _ => sq_nonneg _)
      have hshift_next :
          ∑ k ∈ Finset.range (K + 1), (D t (k + 1)) ^ 2 ≤
            (∑ k ∈ Finset.range (K + 1), (D t k) ^ 2) + (D t (K + 1)) ^ 2 := by
        have h1 := Finset.sum_range_succ' (fun k => (D t k) ^ 2) (K + 1)
        have h2 := Finset.sum_range_succ (fun k => (D t k) ^ 2) (K + 1)
        have hnn : 0 ≤ (D t 0) ^ 2 := sq_nonneg _
        linarith
      have htail_err : 2 * B * (D t (K + 1)) ^ 2 ≤ err_K := by
        rcases hXY_α t ht (K + 1) with ⟨_, _, hDK1⟩
        have hsq : (D t (K + 1)) ^ 2 ≤ (2 * B / S.N (K + 1)) ^ 2 := by
          rw [← sq_abs (D t (K + 1))]
          exact pow_le_pow_left₀ (abs_nonneg _) hDK1 2
        have hsq' : (D t (K + 1)) ^ 2 ≤ 4 * B ^ 2 / (S.N (K + 1)) ^ 2 := by
          have hrw : (2 * B / S.N (K + 1)) ^ 2 = 4 * B ^ 2 / (S.N (K + 1)) ^ 2 := by ring
          rwa [hrw] at hsq
        have hm := mul_le_mul_of_nonneg_left hsq' (by positivity : 0 ≤ 2 * B)
        have hrw2 : 2 * B * (4 * B ^ 2 / (S.N (K + 1)) ^ 2) = err_K := by dsimp [err_K]; ring
        rwa [hrw2] at hm
      have htot :
          ∑ k ∈ Finset.range (K + 1), 2 * D t k * rhs_diff k ≤
            8 * B * (∑ k ∈ Finset.range (K + 1), (D t k) ^ 2) + err_K := by
        have hm1 := mul_le_mul_of_nonneg_left hshift_prev hB
        have hm2 := mul_le_mul_of_nonneg_left hshift_next (by positivity : 0 ≤ 2 * B)
        linarith
      have hexp_pos : 0 < Real.exp (-(8 * B) * t) := Real.exp_pos _
      have hexp_le1 : Real.exp (-(8 * B) * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [ht.1]
      have hmul := mul_le_mul_of_nonneg_left htot hexp_pos.le
      have herr_exp : Real.exp (-(8 * B) * t) * err_K ≤ err_K := by nlinarith
      linarith
    have hanti : AntitoneOn W (Set.Icc 0 T) := by
      have hcont : ContinuousOn W (Set.Icc 0 T) := by
        intro t ht; rcases hW_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ W (interior (Set.Icc 0 T)) := by
        intro t ht; rcases hW_deriv t (interior_subset ht) with ⟨d, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
      intro t ht; rcases hW_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩
      rw [hd.deriv]; exact hd_le
    intro t ht
    have hW_le : W t ≤ W 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
    have hW0 : W 0 = 0 := by
      dsimp [W, D]
      have hs0 : ∑ k ∈ Finset.range (K + 1), (X 0 k - Y 0 k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hinit k, sub_self, zero_pow (by decide)]
      rw [hs0]; ring
    rw [hW0] at hW_le
    have h1 : Real.exp (-(8 * B) * t) * (∑ k ∈ Finset.range (K + 1), (D t k) ^ 2) ≤ err_K * T := by
      have hert : err_K * t ≤ err_K * T := mul_le_mul_of_nonneg_left ht.2 herr_nn
      dsimp [W] at hW_le; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (8 * B * t)).le
    have hcancel : Real.exp (8 * B * t) *
        (Real.exp (-(8 * B) * t) * (∑ k ∈ Finset.range (K + 1), (D t k) ^ 2)) =
        ∑ k ∈ Finset.range (K + 1), (D t k) ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 8 * B * t + -(8 * B) * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    have hexp_mono : Real.exp (8 * B * t) ≤ Real.exp (8 * B * T) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have h2 := le_trans hmul (mul_le_mul_of_nonneg_right hexp_mono (mul_nonneg herr_nn hT))
    have hrew : err_K * T = (8 * B ^ 3 * T) / (S.N (K + 1)) ^ 2 := by dsimp [err_K]; ring
    rwa [hrew] at h2
  intro t ht k₀
  by_contra hne
  have hpos : 0 < (D t k₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  let num : ℝ := Real.exp (8 * B * T) * (8 * B ^ 3 * T)
  let C_target : ℝ := num / ((D t k₀) ^ 2 / 2) + 1
  obtain ⟨M, hM⟩ := exists_scale_rpow_ge_of_hasGeomInvSq hq two_pos C_target
  let K : ℕ := max k₀ M
  have hk₀_le : k₀ ≤ K := le_max_left _ _
  have hsingle : (D t k₀) ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), (D t k) ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le))
  have htr := le_trans hsingle (htrunc_bound K t ht)
  have hNK1_ge : C_target ≤ (S.N (K + 1)) ^ 2 := by
    have hr := hM (K + 1) (le_trans (le_max_right _ _) (Nat.le_succ _))
    rwa [Real.rpow_two] at hr
  have hNK1_pos : 0 < (S.N (K + 1)) ^ 2 := pow_pos (S.pos _) 2
  have hhalf : Real.exp (8 * B * T) * ((8 * B ^ 3 * T) / (S.N (K + 1)) ^ 2) ≤ (D t k₀) ^ 2 / 2 := by
    have hrew : Real.exp (8 * B * T) * ((8 * B ^ 3 * T) / (S.N (K + 1)) ^ 2) =
        num / (S.N (K + 1)) ^ 2 := by dsimp [num]; ring
    rw [hrew, div_le_iff₀ hNK1_pos]
    have h1 : num ≤ ((D t k₀) ^ 2 / 2) * C_target := by
      dsimp [C_target]
      rw [mul_add, mul_div_cancel₀ _ (half_pos hpos).ne', mul_one]
      linarith [half_pos hpos]
    have h2 := mul_le_mul_of_nonneg_left hNK1_ge (half_pos hpos).le
    linarith
  linarith

/-- **General-Scale Compact-Interval `[0, T]` Infinite-Shell (`K = ∞`) Smooth Solution from
Cutoff-Uniform Positive-Part Viscous Activation**:
given any `HasGeomInvSq S q` scale and any `K`-uniform high-shell positive-part threshold `M_cut`
valid along every `C¹` Galerkin trajectory on `[0, T]`, passes `K → ∞` via countable-product
Tychonoff–Arzelà–Ascoli compactness to produce an exact `C¹` `K = ∞` solution on `[0, T]`
remaining uniformly in `𝒞^∞` (and preserving any closed high-shell pointwise upper envelope `Ψ_env`
certified at time `T` across `K ≥ k`). -/
theorem general_infinite_shell_smooth_solution_on_Icc_of_activation
    {S : ScaleSequence} {q ν α E₀ T : ℝ} (hq : HasGeomInvSq S q)
    (hν : 0 < ν) (hα : 0 < α) (hE₀ : 0 ≤ E₀) (hT : 0 < T)
    (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth S X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_smooth : ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ M_f)
    (hAct_witness :
      ∀ (F_en : ℝ), 0 ≤ F_en →
        (∀ K : ℕ, ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en) →
        ∃ M_cut : ℕ, ∀ (K : ℕ) (X : ℝ → ℕ → ℝ),
          (∀ k ≤ K, X 0 k = X₀ k) →
          (∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en) →
          (∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
            HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) →
          ∀ t ∈ Set.Icc 0 T, ∀ m : ℕ, M_cut ≤ m → m ≤ K →
            (S.N m) ^ α * X t m ≤ (ν / 2) * (S.N (m + 1)) ^ 2) :
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ t ≤ (0 : ℝ), ∀ k : ℕ,
        X t k = X₀ k + ∫ τ in (0 : ℝ)..t, obukhovInfinitePhysicalRHS S ν α X₀ (f τ) k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
        shellBesovTerm S σ (X t) k ≤ B_σ) ∧
      (∀ t ∈ Set.Icc 0 T, InShellSmooth S (X t)) ∧
      (∃ E_max ≥ E₀,
        (∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_max (X t)) ∧
        ((∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, f t k = 0) →
          ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E₀ (X t))) := by
  classical
  obtain ⟨M_f1, hMf1_nn, hf1⟩ := hf_smooth 1 zero_lt_one
  let F_en : ℝ :=
    if (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, f t k = 0) then 0
    else M_f1 ^ 2 / (2 * (1 - q))
  have hFen_nn : 0 ≤ F_en := by
    dsimp [F_en]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (by linarith [hq.2.1])
  have hf_en_all : ∀ (K : ℕ), ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en := by
    intro K t ht
    dsimp [F_en]
    split_ifs with hzero
    · unfold shellEnergy
      have hs : ∑ k ∈ Finset.range (K + 1), (f t k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hzero t ht k]; norm_num
      rw [hs, mul_zero]
    · have hE0_eq : shellEnergy K (f t) = shellSobolevEnergy S 0 K (f t) := by
        unfold shellEnergy shellSobolevEnergy; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_; simp
      rw [hE0_eq]
      have hf1' : ∀ k : ℕ, shellBesovTerm S (0 + 1) (f t) k ≤ M_f1 := by
        intro k; simpa using hf1 t ht k
      exact general_shellSobolevEnergy_le_of_besov_succ hq 0 hMf1_nn (f t) hf1' K
  let E_max : ℝ := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
  have hEmax_ge : E₀ ≤ E_max := by
    dsimp [E_max]
    have : 0 ≤ (T / (ν * (S.N 0) ^ 2)) * F_en :=
      mul_nonneg (div_nonneg hT.le (mul_nonneg hν.le (sq_nonneg _))) hFen_nn
    linarith
  have hEmax_nn : 0 ≤ E_max := le_trans hE₀ hEmax_ge
  have hgal : ∀ K : ℕ, ∃ X : ℝ → ℕ → ℝ,
      (∀ k ≤ K, X 0 k = X₀ k) ∧
      (∀ t : ℝ, ∀ k : ℕ, K < k → X t k = 0) ∧
      (∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) := by
    intro K
    exact galerkin_physical_obukhov_global_solution_on_Icc S hν hE₀ hFen_nn hT.le K X₀ f
      (fun k _ => hf_cont k) (hX₀_en K) (hf_en_all K)
  choose X_seq hX0 hX_gt hX_en hX_deriv using hgal
  obtain ⟨M_cut, hM_cut⟩ := hAct_witness F_en hFen_nn hf_en_all
  have hUnif_besov : ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
      ∀ (K : ℕ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X_seq K t) k ≤ B_σ := by
    intro σ hσ
    obtain ⟨M_X0, hMX0_nn, hX0_s⟩ := hX₀_smooth (σ + 1) (by linarith)
    obtain ⟨M_fs, hMfs_nn, hfs⟩ := hf_smooth (σ + 1) (by linarith)
    let H₀ : ℝ := M_X0 ^ 2 / (2 * (1 - q))
    let F_s : ℝ := M_fs ^ 2 / (2 * (1 - q))
    have hFs_nn : 0 ≤ F_s := div_nonneg (sq_nonneg _) (by linarith [hq.2.1])
    let Λ_pos : ℝ := (S.N M_cut) ^ α * Real.sqrt (2 * E_max)
    let H_max : ℝ := Real.exp (2 * Λ_pos * T) * (H₀ + (T / (ν * (S.N 0) ^ 2)) * F_s)
    refine ⟨Real.sqrt (2 * H_max), Real.sqrt_nonneg _, fun K t ht k => ?_⟩
    by_cases hk : k ≤ K
    · have hsob_init : shellSobolevEnergy S σ K (X_seq K 0) ≤ H₀ := by
        have heq : shellSobolevEnergy S σ K (X_seq K 0) = shellSobolevEnergy S σ K X₀ := by
          unfold shellSobolevEnergy; congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hX0 K j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        rw [heq]
        exact general_shellSobolevEnergy_le_of_besov_succ hq σ hMX0_nn X₀ hX0_s K
      have hf_sob : ∀ τ ∈ Set.Icc 0 T, shellSobolevEnergy S σ K (f τ) ≤ F_s := fun τ hτ =>
        general_shellSobolevEnergy_le_of_besov_succ hq σ hMfs_nn (f τ) (hfs τ hτ) K
      have hact_K := hM_cut K (X_seq K) (hX0 K) (hX_en K) (hX_deriv K)
      have hsob_t := galerkin_sobolev_bound_of_positive_part_threshold S hν hα hσ.le
        hEmax_nn hFs_nn hT.le M_cut K (X_seq K) f (hX_deriv K) (hX_en K) hact_K hf_sob t ht
      have hsob_le : shellSobolevEnergy S σ K (X_seq K t) ≤ H_max := by
        dsimp [H_max]
        exact le_trans hsob_t (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
      exact le_trans (shellBesovTerm_le_sqrt_two_mul_shellSobolevEnergy S σ hk (X_seq K t))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsob_le two_pos.le))
    · have hgt : K < k := Nat.lt_of_not_ge hk
      unfold shellBesovTerm
      rw [hX_gt K t k hgt, abs_zero, mul_zero]
      exact Real.sqrt_nonneg _
  let I := Set.Icc 0 T
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let R_amp : ℝ := Real.sqrt (2 * E_max)
  have hRamp_nn : 0 ≤ R_amp := Real.sqrt_nonneg _
  have hX_abs : ∀ (K : ℕ) (t : ℝ), t ∈ I → ∀ k : ℕ, |X_seq K t k| ≤ R_amp := by
    intro K t ht k
    by_cases hk : k ≤ K
    · exact le_trans (abs_mode_le_sqrt_two_mul_shellEnergy hk (X_seq K t))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hX_en K t ht) two_pos.le))
    · rw [hX_gt K t k (Nat.lt_of_not_ge hk), abs_zero]; exact hRamp_nn
  have hf_I_abs : ∀ t ∈ I, ∀ k : ℕ, |f t k| ≤ M_f1 := by
    intro t ht k
    have hb1 := hf1 t ht k
    unfold shellBesovTerm at hb1
    rw [Real.rpow_one] at hb1
    have h1 : 1 * |f t k| ≤ S.N k * |f t k| :=
      mul_le_mul_of_nonneg_right (S.one_le k) (abs_nonneg _)
    linarith
  let Lip : ℕ → ℝ := fun k =>
    ν * (S.N k) ^ 2 * R_amp + (S.N (k - 1)) ^ α * R_amp ^ 2 + (S.N k) ^ α * R_amp ^ 2 + M_f1
  have hLip_nn : ∀ k : ℕ, 0 ≤ Lip k := fun k => by
    dsimp [Lip]
    have := (Real.rpow_pos_of_pos (S.pos (k - 1)) α).le
    have := (Real.rpow_pos_of_pos (S.pos k) α).le
    positivity
  let LipNN : ℕ → ℝ≥0 := fun k => ⟨Lip k, hLip_nn k⟩
  have hX_deriv_le : ∀ (K : ℕ) (t : ℝ), t ∈ I → ∀ k : ℕ,
      ∃ d : ℝ, HasDerivAt (fun τ => X_seq K τ k) d t ∧ |d| ≤ Lip k := by
    intro K t ht k
    by_cases hk : k ≤ K
    · have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      refine ⟨_, hX_deriv K t ht k hk_mem, ?_⟩
      unfold obukhovPhysicalRHS
      have h1 : |-ν * (S.N k) ^ 2 * X_seq K t k| ≤ ν * (S.N k) ^ 2 * R_amp := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hν, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hX_abs K t ht k) (by positivity)
      have h2 : |(if k = 0 then 0 else (S.N (k - 1)) ^ α * X_seq K t (k - 1) * X_seq K t k)| ≤
          (S.N (k - 1)) ^ α * R_amp ^ 2 := by
        split_ifs
        · simp; exact mul_nonneg (Real.rpow_pos_of_pos (S.pos _) α).le (sq_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos _) α)]
          have hp : |X_seq K t (k - 1)| * |X_seq K t k| ≤ R_amp ^ 2 := by
            rw [sq]; exact mul_le_mul (hX_abs K t ht (k - 1)) (hX_abs K t ht k) (abs_nonneg _) hRamp_nn
          calc (S.N (k - 1)) ^ α * |X_seq K t (k - 1)| * |X_seq K t k|
              = (S.N (k - 1)) ^ α * (|X_seq K t (k - 1)| * |X_seq K t k|) := by ring
            _ ≤ (S.N (k - 1)) ^ α * R_amp ^ 2 :=
              mul_le_mul_of_nonneg_left hp (Real.rpow_pos_of_pos (S.pos _) α).le
      have h3 : |(if k < K then (S.N k) ^ α * (X_seq K t (k + 1)) ^ 2 else 0)| ≤
          (S.N k) ^ α * R_amp ^ 2 := by
        split_ifs
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos k) α), abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hX_abs K t ht (k + 1)) 2)
            (Real.rpow_pos_of_pos (S.pos k) α).le
        · simp; exact mul_nonneg (Real.rpow_pos_of_pos (S.pos k) α).le (sq_nonneg _)
      have h4 := hf_I_abs t ht k
      set A1 := -ν * (S.N k) ^ 2 * X_seq K t k
      set A2 := if k = 0 then 0 else (S.N (k - 1)) ^ α * X_seq K t (k - 1) * X_seq K t k
      set A3 := if k < K then (S.N k) ^ α * (X_seq K t (k + 1)) ^ 2 else 0
      have hab1 := abs_add_le (A1 + A2 - A3) (f t k)
      have hab2 := abs_sub (A1 + A2) A3
      have hab3 := abs_add_le A1 A2
      dsimp [Lip]; linarith
    · have hgt : K < k := Nat.lt_of_not_ge hk
      refine ⟨0, ?_, by simpa using hLip_nn k⟩
      have hfn : (fun τ => X_seq K τ k) = fun _ => 0 := by funext τ; exact hX_gt K τ k hgt
      rw [hfn]; exact hasDerivAt_const t 0
  have hcont_eval : ∀ x : I, Continuous (fun g : I →ᵇ ℝ => g x) := fun x =>
    (LipschitzWith.mk_one fun _ _ => BoundedContinuousFunction.dist_coe_le_dist x).continuous
  let A : ℕ → Set (I →ᵇ ℝ) := fun k =>
    { g : I →ᵇ ℝ | (∀ x : I, g x ∈ Set.Icc (-R_amp) R_amp) ∧ LipschitzWith (LipNN k) g }
  have hA_compact : ∀ k : ℕ, IsCompact (A k) := by
    intro k
    refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-R_amp) R_amp) isCompact_Icc (A k)
      ?_ ?_ ?_
    · have hcl1 : IsClosed { g : I →ᵇ ℝ | ∀ x : I, g x ∈ Set.Icc (-R_amp) R_amp } := by
        have heq : { g : I →ᵇ ℝ | ∀ x : I, g x ∈ Set.Icc (-R_amp) R_amp } =
            ⋂ x : I, (fun g : I →ᵇ ℝ => g x) ⁻¹' Set.Icc (-R_amp) R_amp := by
          ext g; simp
        rw [heq]; exact isClosed_iInter fun x => isClosed_Icc.preimage (hcont_eval x)
      have hcl2 : IsClosed { g : I →ᵇ ℝ | LipschitzWith (LipNN k) g } := by
        have heq : { g : I →ᵇ ℝ | LipschitzWith (LipNN k) g } =
            ⋂ (x : I) (y : I),
              { g : I →ᵇ ℝ | dist (g x) (g y) ≤ (LipNN k : ℝ) * dist x y } := by
          ext g; simp only [Set.mem_iInter]
          exact ⟨fun hg x y => hg.dist_le_mul x y, fun hg => LipschitzWith.of_dist_le_mul hg⟩
        rw [heq]
        exact isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_le ((hcont_eval x).dist (hcont_eval y)) continuous_const
      exact hcl1.inter hcl2
    · intro g x hg; exact hg.1 x
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε / (Lip k + 1), div_pos hε (by linarith [hLip_nn k]), fun y hy ⟨g, hg⟩ => ?_⟩
      have hlip : dist (g x) (g y) ≤ Lip k * dist x y := hg.2.dist_le_mul x y
      rw [dist_comm y x] at hy
      have h1 : Lip k * dist x y ≤ Lip k * (ε / (Lip k + 1)) :=
        mul_le_mul_of_nonneg_left hy.le (hLip_nn k)
      have h2 : Lip k * (ε / (Lip k + 1)) < (Lip k + 1) * (ε / (Lip k + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith [hLip_nn k]))
      have h3 : (Lip k + 1) * (ε / (Lip k + 1)) = ε :=
        mul_div_cancel₀ ε (by linarith [hLip_nn k])
      exact lt_of_le_of_lt hlip (by linarith)
  have hA_cs : ∀ k : ℕ, CompactSpace (A k) := fun k => isCompact_iff_compactSpace.mp (hA_compact k)
  have hX_lip : ∀ (K k : ℕ), LipschitzOnWith (LipNN k) (fun t => X_seq K t k) I := by
    intro K k
    refine (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_deriv_le (𝕜 := ℝ)
      (fun t ht => by rcases hX_deriv_le K t ht k with ⟨d, hd, _⟩; exact hd.differentiableAt)
      (fun t ht => ?_)
    rcases hX_deriv_le K t ht k with ⟨d, hd, hd_le⟩
    rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact hd_le
  let Φ : ℕ → ∀ k : ℕ, A k := fun K k =>
    ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun t : I => X_seq K t.1 k, (hX_lip K k).continuousOn.domRestrict⟩,
      ⟨fun t => abs_le.mp (hX_abs K t.1 t.2 k),
        LipschitzWith.of_dist_le_mul fun t₁ t₂ =>
          (hX_lip K k).dist_le_mul t₁.1 t₁.2 t₂.1 t₂.2⟩⟩
  obtain ⟨Φ_lim, φ, hφ_mono, hφ_tendsto⟩ := CompactSpace.tendsto_subseq Φ
  have hcoord_unif : ∀ k : ℕ,
      Tendsto (fun m : ℕ => ((Φ (φ m) k : A k) : I →ᵇ ℝ)) atTop (𝓝 ((Φ_lim k : A k) : I →ᵇ ℝ)) :=
    fun k => continuous_subtype_val.tendsto _ |>.comp ((tendsto_pi_nhds.mp hφ_tendsto) k)
  have hpt_tendsto : ∀ (k : ℕ) (t : ℝ) (ht : t ∈ I),
      Tendsto (fun m : ℕ => X_seq (φ m) t k) atTop (𝓝 (((Φ_lim k : A k) : I →ᵇ ℝ) ⟨t, ht⟩)) :=
    fun k t ht => (hcont_eval ⟨t, ht⟩).tendsto _ |>.comp (hcoord_unif k)
  let X_lim_ext : ℝ → ℕ → ℝ := fun t k =>
    ((Φ_lim k : A k) : I →ᵇ ℝ) ⟨clampIcc 0 T t, clampIcc_mem_Icc hT.le t⟩
  have hX_lim_ext_cont : ∀ k : ℕ, Continuous (fun t => X_lim_ext t k) := fun k =>
    ((Φ_lim k : A k) : I →ᵇ ℝ).continuous.comp ((continuous_clampIcc 0 T).subtype_mk _)
  let g_lim : ℝ → ℕ → ℝ := fun τ k => obukhovInfinitePhysicalRHS S ν α (X_lim_ext τ) (f τ) k
  have hg_lim_cont : ∀ k : ℕ, Continuous (fun τ => g_lim τ k) := by
    intro k
    dsimp [g_lim, obukhovInfinitePhysicalRHS]
    have hc1 : Continuous (fun τ => -ν * (S.N k) ^ 2 * X_lim_ext τ k) :=
      continuous_const.mul (hX_lim_ext_cont k)
    have hc2 : Continuous (fun τ =>
        if k = 0 then (0 : ℝ) else (S.N (k - 1)) ^ α * X_lim_ext τ (k - 1) * X_lim_ext τ k) := by
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]; exact continuous_const
      · simp only [hk0, ↓reduceIte]
        exact (continuous_const.mul (hX_lim_ext_cont (k - 1))).mul (hX_lim_ext_cont k)
    have hc3 : Continuous (fun τ => (S.N k) ^ α * (X_lim_ext τ (k + 1)) ^ 2) :=
      continuous_const.mul ((hX_lim_ext_cont (k + 1)).pow 2)
    exact ((hc1.add hc2).sub hc3).add (hf_cont k)
  let X_sol : ℝ → ℕ → ℝ := fun t k => X₀ k + ∫ τ in (0 : ℝ)..t, g_lim τ k
  have h0_I : (0 : ℝ) ∈ I := ⟨le_rfl, hT.le⟩
  have hX_lim_zero : ∀ k : ℕ, X_lim_ext 0 k = X₀ k := by
    intro k
    have hpt := hpt_tendsto k 0 h0_I
    have hev : ∀ᶠ m : ℕ in atTop, X_seq (φ m) 0 k = X₀ k := by
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      exact hX0 (φ m) k (le_trans hm (hφ_mono.id_le m))
    have heq := tendsto_nhds_unique hpt (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    dsimp [X_lim_ext]
    have htc0 : (⟨clampIcc 0 T 0, clampIcc_mem_Icc hT.le 0⟩ : I) = ⟨0, h0_I⟩ := by
      ext; exact clampIcc_eq_of_mem h0_I
    rw [htc0, heq]
  have hX_sol_eq_lim : ∀ t ∈ I, ∀ k : ℕ, X_sol t k = X_lim_ext t k := by
    intro t ht k
    have huIcc_sub : Set.uIcc 0 t ⊆ I := by
      rw [Set.uIcc_of_le ht.1]; exact fun τ hτ => ⟨hτ.1, le_trans hτ.2 ht.2⟩
    have hint_tendsto :
        Tendsto (fun m : ℕ =>
          ∫ τ in (0 : ℝ)..t,
            obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k)
          atTop (𝓝 (∫ τ in (0 : ℝ)..t, g_lim τ k)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C_lip : ℝ :=
        ν * (S.N k) ^ 2 + 2 * (S.N (k - 1)) ^ α * R_amp + 2 * (S.N k) ^ α * R_amp + 1
      have hClip_pos : 0 < C_lip := by
        dsimp [C_lip]
        have := (Real.rpow_pos_of_pos (S.pos (k - 1)) α).le
        have := (Real.rpow_pos_of_pos (S.pos k) α).le
        positivity
      let δ : ℝ := ε / (C_lip * (T + 1))
      have hδ_pos : 0 < δ := div_pos hε (mul_pos hClip_pos (by linarith))
      rcases (Metric.tendsto_atTop.mp (hcoord_unif k)) δ hδ_pos with ⟨M1, hM1⟩
      rcases (Metric.tendsto_atTop.mp (hcoord_unif (k - 1))) δ hδ_pos with ⟨M2, hM2⟩
      rcases (Metric.tendsto_atTop.mp (hcoord_unif (k + 1))) δ hδ_pos with ⟨M3, hM3⟩
      refine ⟨max (k + 1) (max M1 (max M2 M3)), fun m hm => ?_⟩
      have hm_k1 : k + 1 ≤ m := le_trans (le_max_left _ _) hm
      have hm1 : M1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
      have hm2 : M2 ≤ m :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
      have hm3 : M3 ≤ m :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
      have hk_lt_φ : k < φ m := lt_of_lt_of_le (Nat.lt_succ_self k) (le_trans hm_k1 (hφ_mono.id_le m))
      have hdiff_le : ∀ τ ∈ Set.uIcc 0 t,
          ‖obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k - g_lim τ k‖ ≤ C_lip * δ := by
        intro τ hτ
        have hτI : τ ∈ I := huIcc_sub hτ
        rw [obukhovPhysicalRHS_eq_infinite_of_lt S ν α hk_lt_φ]
        have htcτ : (⟨clampIcc 0 T τ, clampIcc_mem_Icc hT.le τ⟩ : I) = ⟨τ, hτI⟩ := by
          ext; exact clampIcc_eq_of_mem hτI
        have hdk : |X_seq (φ m) τ k - X_lim_ext τ k| ≤ δ := by
          dsimp [X_lim_ext]; rw [htcτ]
          have hd := BoundedContinuousFunction.dist_coe_le_dist (⟨τ, hτI⟩ : I)
            (f := ((Φ (φ m) k : A k) : I →ᵇ ℝ)) (g := ((Φ_lim k : A k) : I →ᵇ ℝ))
          rw [Real.dist_eq] at hd; exact le_trans hd (hM1 m hm1).le
        have hdkm : |X_seq (φ m) τ (k - 1) - X_lim_ext τ (k - 1)| ≤ δ := by
          dsimp [X_lim_ext]; rw [htcτ]
          have hd := BoundedContinuousFunction.dist_coe_le_dist (⟨τ, hτI⟩ : I)
            (f := ((Φ (φ m) (k - 1) : A (k - 1)) : I →ᵇ ℝ))
            (g := ((Φ_lim (k - 1) : A (k - 1)) : I →ᵇ ℝ))
          rw [Real.dist_eq] at hd; exact le_trans hd (hM2 m hm2).le
        have hdkp : |X_seq (φ m) τ (k + 1) - X_lim_ext τ (k + 1)| ≤ δ := by
          dsimp [X_lim_ext]; rw [htcτ]
          have hd := BoundedContinuousFunction.dist_coe_le_dist (⟨τ, hτI⟩ : I)
            (f := ((Φ (φ m) (k + 1) : A (k + 1)) : I →ᵇ ℝ))
            (g := ((Φ_lim (k + 1) : A (k + 1)) : I →ᵇ ℝ))
          rw [Real.dist_eq] at hd; exact le_trans hd (hM3 m hm3).le
        have hlim_abs : ∀ j : ℕ, |X_lim_ext τ j| ≤ R_amp := by
          intro j; dsimp [X_lim_ext]; rw [htcτ]
          exact abs_le.mpr ((Φ_lim j).2.1 ⟨τ, hτI⟩)
        rw [Real.norm_eq_abs]
        dsimp [g_lim, obukhovInfinitePhysicalRHS]
        have h1 : |(-ν * (S.N k) ^ 2 * X_seq (φ m) τ k) - (-ν * (S.N k) ^ 2 * X_lim_ext τ k)| ≤
            (ν * (S.N k) ^ 2) * δ := by
          have hrew : (-ν * (S.N k) ^ 2 * X_seq (φ m) τ k) - (-ν * (S.N k) ^ 2 * X_lim_ext τ k) =
              -(ν * (S.N k) ^ 2 * (X_seq (φ m) τ k - X_lim_ext τ k)) := by ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos hν, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left hdk (by positivity)
        have h2 :
            |(if k = 0 then 0 else (S.N (k - 1)) ^ α * X_seq (φ m) τ (k - 1) * X_seq (φ m) τ k) -
              (if k = 0 then 0 else (S.N (k - 1)) ^ α * X_lim_ext τ (k - 1) * X_lim_ext τ k)| ≤
            (2 * (S.N (k - 1)) ^ α * R_amp) * δ := by
          split_ifs
          · simp
            exact mul_nonneg
              (mul_nonneg (mul_nonneg two_pos.le (Real.rpow_pos_of_pos (S.pos _) α).le) hRamp_nn)
              hδ_pos.le
          · have hrew :
                (S.N (k - 1)) ^ α * X_seq (φ m) τ (k - 1) * X_seq (φ m) τ k -
                  (S.N (k - 1)) ^ α * X_lim_ext τ (k - 1) * X_lim_ext τ k =
                (S.N (k - 1)) ^ α *
                  ((X_seq (φ m) τ (k - 1) - X_lim_ext τ (k - 1)) * X_seq (φ m) τ k +
                    X_lim_ext τ (k - 1) * (X_seq (φ m) τ k - X_lim_ext τ k)) := by ring
            rw [hrew, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos _) α)]
            have hinner :
                |(X_seq (φ m) τ (k - 1) - X_lim_ext τ (k - 1)) * X_seq (φ m) τ k +
                  X_lim_ext τ (k - 1) * (X_seq (φ m) τ k - X_lim_ext τ k)| ≤
                (2 * R_amp) * δ := by
              refine le_trans (abs_add_le _ _) ?_
              rw [abs_mul (X_seq (φ m) τ (k - 1) - X_lim_ext τ (k - 1)),
                abs_mul (X_lim_ext τ (k - 1))]
              have ha := mul_le_mul hdkm (hX_abs (φ m) τ hτI k) (abs_nonneg _) hδ_pos.le
              have hb' := mul_le_mul (hlim_abs (k - 1)) hdk (abs_nonneg _) hRamp_nn
              linarith
            calc (S.N (k - 1)) ^ α *
                    |(X_seq (φ m) τ (k - 1) - X_lim_ext τ (k - 1)) * X_seq (φ m) τ k +
                      X_lim_ext τ (k - 1) * (X_seq (φ m) τ k - X_lim_ext τ k)|
                ≤ (S.N (k - 1)) ^ α * ((2 * R_amp) * δ) :=
                  mul_le_mul_of_nonneg_left hinner (Real.rpow_pos_of_pos (S.pos _) α).le
              _ = (2 * (S.N (k - 1)) ^ α * R_amp) * δ := by ring
        have h3 : |(S.N k) ^ α * (X_seq (φ m) τ (k + 1)) ^ 2 -
            (S.N k) ^ α * (X_lim_ext τ (k + 1)) ^ 2| ≤ (2 * (S.N k) ^ α * R_amp) * δ := by
          have hrew : (S.N k) ^ α * (X_seq (φ m) τ (k + 1)) ^ 2 -
              (S.N k) ^ α * (X_lim_ext τ (k + 1)) ^ 2 =
              (S.N k) ^ α * (X_seq (φ m) τ (k + 1) + X_lim_ext τ (k + 1)) *
                (X_seq (φ m) τ (k + 1) - X_lim_ext τ (k + 1)) := by ring
          rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos k) α)]
          have hs : |X_seq (φ m) τ (k + 1) + X_lim_ext τ (k + 1)| ≤ 2 * R_amp := by
            refine le_trans (abs_add_le _ _) ?_
            linarith [hX_abs (φ m) τ hτI (k + 1), hlim_abs (k + 1)]
          have hc : (S.N k) ^ α * |X_seq (φ m) τ (k + 1) + X_lim_ext τ (k + 1)| ≤
              2 * (S.N k) ^ α * R_amp := by
            calc (S.N k) ^ α * |X_seq (φ m) τ (k + 1) + X_lim_ext τ (k + 1)|
                ≤ (S.N k) ^ α * (2 * R_amp) :=
                  mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos (S.pos k) α).le
              _ = 2 * (S.N k) ^ α * R_amp := by ring
          exact mul_le_mul hc hdkp (abs_nonneg _)
            (mul_nonneg (mul_nonneg two_pos.le (Real.rpow_pos_of_pos (S.pos k) α).le) hRamp_nn)
        set A1 := -ν * (S.N k) ^ 2 * X_seq (φ m) τ k
        set A2 := if k = 0 then 0 else (S.N (k - 1)) ^ α * X_seq (φ m) τ (k - 1) * X_seq (φ m) τ k
        set A3 := (S.N k) ^ α * (X_seq (φ m) τ (k + 1)) ^ 2
        set B1 := -ν * (S.N k) ^ 2 * X_lim_ext τ k
        set B2 := if k = 0 then 0 else (S.N (k - 1)) ^ α * X_lim_ext τ (k - 1) * X_lim_ext τ k
        set B3 := (S.N k) ^ α * (X_lim_ext τ (k + 1)) ^ 2
        have hrew : (A1 + A2 - A3 + f τ k) - (B1 + B2 - B3 + f τ k) =
            (A1 - B1) + (A2 - B2) - (A3 - B3) := by ring
        rw [hrew]
        have hab12 := abs_add_le (A1 - B1) (A2 - B2)
        have hab123 := abs_sub (A1 - B1 + (A2 - B2)) (A3 - B3)
        dsimp [C_lip]; linarith
      have hint1 : IntervalIntegrable
          (fun τ => obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k) volume 0 t := by
        refine ContinuousOn.intervalIntegrable (ContinuousOn.mono ?_ huIcc_sub)
        unfold obukhovPhysicalRHS
        have hcx : ∀ j : ℕ, ContinuousOn (fun τ => X_seq (φ m) τ j) I :=
          fun j => (hX_lip (φ m) j).continuousOn
        have hc1 : ContinuousOn (fun τ => -ν * (S.N k) ^ 2 * X_seq (φ m) τ k) I :=
          continuousOn_const.mul (hcx k)
        have hc2 : ContinuousOn (fun τ =>
            if k = 0 then (0 : ℝ)
            else (S.N (k - 1)) ^ α * X_seq (φ m) τ (k - 1) * X_seq (φ m) τ k) I := by
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]; exact continuousOn_const
          · simp only [hk0, ↓reduceIte]
            exact (continuousOn_const.mul (hcx (k - 1))).mul (hcx k)
        have hc3 : ContinuousOn (fun τ =>
            if k < φ m then (S.N k) ^ α * (X_seq (φ m) τ (k + 1)) ^ 2 else 0) I := by
          by_cases hkK : k < φ m
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const.mul ((hcx (k + 1)).pow 2)
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const
        exact ((hc1.add hc2).sub hc3).add (hf_cont k).continuousOn
      have hint2 : IntervalIntegrable (fun τ => g_lim τ k) volume 0 t :=
        (hg_lim_cont k).intervalIntegrable 0 t
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hint1 hint2]
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_lip * δ)
        (f := fun τ => obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k - g_lim τ k)
        (a := 0) (b := t) (fun τ hτ => hdiff_le τ (Set.uIoc_subset_uIcc hτ))
      have habs_t : |t - 0| ≤ T := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
      have h1 : C_lip * δ * |t - 0| ≤ C_lip * δ * T :=
        mul_le_mul_of_nonneg_left habs_t (by positivity)
      have h2 : C_lip * δ * T < C_lip * δ * (T + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (mul_pos hClip_pos hδ_pos)
      have h3 : C_lip * δ * (T + 1) = ε := by
        dsimp [δ]; field_simp [hClip_pos.ne', (by linarith : T + 1 ≠ 0)]
      exact lt_of_le_of_lt hnorm_int (by linarith)
    have hftc_ev : ∀ᶠ m : ℕ in atTop,
        X₀ k + ∫ τ in (0 : ℝ)..t,
          obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k =
        X_seq (φ m) t k := by
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      have hk_le : k ≤ φ m := le_trans hm (hφ_mono.id_le m)
      have hk_mem : k ∈ Finset.range (φ m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
      have hint : IntervalIntegrable
          (fun τ => obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k) volume 0 t := by
        refine ContinuousOn.intervalIntegrable (ContinuousOn.mono ?_ huIcc_sub)
        unfold obukhovPhysicalRHS
        have hcx : ∀ j : ℕ, ContinuousOn (fun τ => X_seq (φ m) τ j) I :=
          fun j => (hX_lip (φ m) j).continuousOn
        have hc1 : ContinuousOn (fun τ => -ν * (S.N k) ^ 2 * X_seq (φ m) τ k) I :=
          continuousOn_const.mul (hcx k)
        have hc2 : ContinuousOn (fun τ =>
            if k = 0 then (0 : ℝ)
            else (S.N (k - 1)) ^ α * X_seq (φ m) τ (k - 1) * X_seq (φ m) τ k) I := by
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]; exact continuousOn_const
          · simp only [hk0, ↓reduceIte]
            exact (continuousOn_const.mul (hcx (k - 1))).mul (hcx k)
        have hc3 : ContinuousOn (fun τ =>
            if k < φ m then (S.N k) ^ α * (X_seq (φ m) τ (k + 1)) ^ 2 else 0) I := by
          by_cases hkK : k < φ m
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const.mul ((hcx (k + 1)).pow 2)
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const
        exact ((hc1.add hc2).sub hc3).add (hf_cont k).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ => X_seq (φ m) τ k)
        (f' := fun τ => obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k)
        (a := 0) (b := t)
        (fun τ hτ => hX_deriv (φ m) τ (huIcc_sub hτ) k hk_mem) hint
      rw [hftc, hX0 (φ m) k hk_le]; ring
    have hlhs : Tendsto (fun m : ℕ => X_seq (φ m) t k) atTop (𝓝 (X_sol t k)) :=
      (tendsto_const_nhds.add hint_tendsto).congr' hftc_ev
    have hrhs : Tendsto (fun m : ℕ => X_seq (φ m) t k) atTop (𝓝 (X_lim_ext t k)) := by
      have htc : (⟨clampIcc 0 T t, clampIcc_mem_Icc hT.le t⟩ : I) = ⟨t, ht⟩ := by
        ext; exact clampIcc_eq_of_mem ht
      dsimp [X_lim_ext]; rw [htc]; exact hpt_tendsto k t ht
    exact tendsto_nhds_unique hlhs hrhs
  have hX_sol_besov : ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
      ∀ t ∈ I, ∀ k : ℕ, shellBesovTerm S σ (X_sol t) k ≤ B_σ := by
    intro σ hσ
    obtain ⟨B_σ, hB_nn, hB⟩ := hUnif_besov σ hσ
    refine ⟨B_σ, hB_nn, fun t ht k => ?_⟩
    have hterm_eq : shellBesovTerm S σ (X_sol t) k = shellBesovTerm S σ (X_lim_ext t) k := by
      unfold shellBesovTerm; rw [hX_sol_eq_lim t ht k]
    rw [hterm_eq]
    have htc : (⟨clampIcc 0 T t, clampIcc_mem_Icc hT.le t⟩ : I) = ⟨t, ht⟩ := by
      ext; exact clampIcc_eq_of_mem ht
    have hpt : Tendsto (fun m : ℕ => shellBesovTerm S σ (X_seq (φ m) t) k) atTop
        (𝓝 (shellBesovTerm S σ (X_lim_ext t) k)) := by
      unfold shellBesovTerm
      dsimp [X_lim_ext]; rw [htc]
      exact (continuous_const.mul continuous_abs).tendsto _ |>.comp (hpt_tendsto k t ht)
    exact le_of_tendsto hpt (Filter.Eventually.of_forall fun m => hB (φ m) t ht k)
  have hX_sol_en : ∀ t ∈ I, HasInfiniteShellEnergyBound E_max (X_sol t) := by
    intro t ht K_fix
    have htc : (⟨clampIcc 0 T t, clampIcc_mem_Icc hT.le t⟩ : I) = ⟨t, ht⟩ := by
      ext; exact clampIcc_eq_of_mem ht
    have hsum_tendsto : Tendsto (fun m : ℕ => shellEnergy K_fix (X_seq (φ m) t)) atTop
        (𝓝 (shellEnergy K_fix (X_sol t))) := by
      unfold shellEnergy
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => ?_)
      rw [hX_sol_eq_lim t ht j]
      dsimp [X_lim_ext]; rw [htc]
      exact (continuous_pow 2).tendsto _ |>.comp (hpt_tendsto j t ht)
    have hev : ∀ᶠ m : ℕ in atTop, shellEnergy K_fix (X_seq (φ m) t) ≤ E_max := by
      filter_upwards [Filter.eventually_ge_atTop K_fix] with m hm
      have hle_φ : K_fix ≤ φ m := le_trans hm (hφ_mono.id_le m)
      have hsub : shellEnergy K_fix (X_seq (φ m) t) ≤ shellEnergy (φ m) (X_seq (φ m) t) := by
        unfold shellEnergy
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hle_φ)) (fun _ _ _ => sq_nonneg _)
      exact le_trans hsub (hX_en (φ m) t ht)
    exact le_of_tendsto hsum_tendsto hev
  refine ⟨X_sol, ?_, ?_, ?_, ?_, hX_sol_besov, ?_, ?_⟩
  · intro k; dsimp [X_sol]; rw [intervalIntegral.integral_same, add_zero]
  · intro t ht_neg k
    dsimp [X_sol]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_ge ht_neg] at hτ
    have hX_eq : X_lim_ext τ = X₀ := by
      funext j
      have htc : clampIcc 0 T τ = 0 := clampIcc_eq_left_of_le hT.le hτ.2
      have hsub_eq : (⟨clampIcc 0 T τ, clampIcc_mem_Icc hT.le τ⟩ : I) = ⟨0, h0_I⟩ := by
        ext; exact htc
      have hsub_0 : (⟨clampIcc 0 T 0, clampIcc_mem_Icc hT.le 0⟩ : I) = ⟨0, h0_I⟩ := by
        ext; exact clampIcc_eq_of_mem h0_I
      have hz := hX_lim_zero j
      dsimp [X_lim_ext] at hz ⊢
      rw [hsub_eq, ← hsub_0, hz]
    dsimp [g_lim]; rw [hX_eq]
  · intro k
    dsimp [X_sol]
    have hc := hg_lim_cont k
    exact continuous_iff_continuousAt.mpr fun t =>
      ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).const_add (X₀ k)).continuousAt
  · intro t ht k
    have hc := hg_lim_cont k
    have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).const_add (X₀ k)
    have hg_eq : g_lim t k = obukhovInfinitePhysicalRHS S ν α (X_sol t) (f t) k := by
      dsimp [g_lim]; unfold obukhovInfinitePhysicalRHS
      rw [hX_sol_eq_lim t ht k, hX_sol_eq_lim t ht (k - 1), hX_sol_eq_lim t ht (k + 1)]
    change HasDerivAt (fun τ => X_sol τ k) _ t
    rwa [← hg_eq]
  · intro t ht s hs
    obtain ⟨B_s, hBs_nn, hBs⟩ := hX_sol_besov s hs
    exact ⟨B_s, hBs_nn, hBs t ht⟩
  · refine ⟨E_max, hEmax_ge, hX_sol_en, fun hzero t ht => ?_⟩
    have hFen_zero : F_en = 0 := by
      dsimp [F_en]; split_ifs
      rfl
    have hEmax_eq : E_max = E₀ := by dsimp [E_max]; rw [hFen_zero, mul_zero, add_zero]
    rw [← hEmax_eq]; exact hX_sol_en t ht

/-- **General-Scale Global `[0, ∞)` Existence, Uniqueness, `𝒞^∞` Regularity, and Maximal-Lifespan
Continuation**:
glues compact-interval `[0, n + 1]` solutions via `general_infinite_shell_uniqueness_on_Icc` to
construct a unique global `[0, ∞)` `𝒞^∞` `K = ∞` solution `X` on any `HasGeomInvSq S q` scale.
In particular, any local `C¹` solution `Y` on `[0, T_*)` locally bounded in `𝒞^{α + 1}` coincides
with `X` on `[0, T_*)`, so `sup_{t ∈ [0, T_*)} ‖Y(t)‖_{𝒞^σ} < ∞` for every `σ > 0` (precluding
finite-time maximal-lifespan blow-up `T_* < ∞` in the sense of Palasek Definition 1.2). -/
theorem general_infinite_shell_global_unique_smooth_solution_of_activation
    {S : ScaleSequence} {q ν α E₀ : ℝ} (hq : HasGeomInvSq S q)
    (hν : 0 < ν) (hα : 0 < α) (hE₀ : 0 ≤ E₀)
    (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth S X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_loc_smooth : ∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ M_f)
    (hAct_loc : ∀ T > (0 : ℝ), ∀ (F_en : ℝ), 0 ≤ F_en →
      (∀ K : ℕ, ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en) →
      ∃ M_cut : ℕ, ∀ (K : ℕ) (X : ℝ → ℕ → ℝ),
        (∀ k ≤ K, X 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en) →
        (∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
          HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) →
        ∀ t ∈ Set.Icc 0 T, ∀ m : ℕ, M_cut ≤ m → m ≤ K →
          (S.N m) ^ α * X t m ≤ (ν / 2) * (S.N (m + 1)) ^ 2) :
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X t) k ≤ B_σ) ∧
      (∀ T > (0 : ℝ), ∃ E_T ≥ E₀, ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_T (X t)) ∧
      ((∀ t ≥ (0 : ℝ), ∀ k : ℕ, f t k = 0) →
        ∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
      (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
        (∀ k : ℕ, Y 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
        (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k) := by
  have hhorizon : ∀ n : ℕ,
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ t ≤ (0 : ℝ), ∀ k : ℕ,
          X t k = X₀ k + ∫ τ in (0 : ℝ)..t, obukhovInfinitePhysicalRHS S ν α X₀ (f τ) k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
        (∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), ∀ k : ℕ,
          shellBesovTerm S σ (X t) k ≤ B_σ) ∧
        (∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), InShellSmooth S (X t)) ∧
        (∃ E_max ≥ E₀,
          (∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), HasInfiniteShellEnergyBound E_max (X t)) ∧
          ((∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), ∀ k : ℕ, f t k = 0) →
            ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), HasInfiniteShellEnergyBound E₀ (X t))) := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact general_infinite_shell_smooth_solution_on_Icc_of_activation hq hν hα hE₀ hn1
      X₀ f hX₀_smooth hX₀_en hf_cont (hf_loc_smooth ((n : ℝ) + 1) hn1) (hAct_loc ((n : ℝ) + 1) hn1)
  choose X_h hXh_0 hXh_neg hXh_cont hXh_ode hXh_besov hXh_smooth hXh_en using hhorizon
  have hcompat : ∀ {n m : ℕ}, n ≤ m → ∀ t ≤ (n : ℝ) + 1, ∀ k : ℕ,
      X_h n t k = X_h m t k := by
    intro n m hnm t ht k
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [hXh_neg n t ht0 k, hXh_neg m t ht0 k]
    · have hsub_nm : Set.Icc 0 ((n : ℝ) + 1) ⊆ Set.Icc 0 ((m : ℝ) + 1) := by
        intro τ hτ
        have hnm_r : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
        exact ⟨hτ.1, by linarith [hτ.2]⟩
      obtain ⟨Bn, hBn_nn, hBn⟩ := hXh_besov n (α + 1) (by linarith)
      obtain ⟨Bm, hBm_nn, hBm⟩ := hXh_besov m (α + 1) (by linarith)
      refine general_infinite_shell_uniqueness_on_Icc (B := max Bn Bm) hq hν.le hα.le
        (le_max_of_le_left hBn_nn) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        (X_h n) (X_h m) f
        (fun j => by rw [hXh_0 n j, hXh_0 m j])
        (hXh_ode n)
        (fun τ hτ j => hXh_ode m τ (hsub_nm hτ) j)
        (fun τ hτ j => ⟨le_trans (hBn τ hτ j) (le_max_left _ _),
          le_trans (hBm τ (hsub_nm hτ) j) (le_max_right _ _)⟩)
        t ⟨ht0.le, ht⟩ k
  have hcompat_any : ∀ (n m : ℕ) (t : ℝ), t ≤ (n : ℝ) + 1 → t ≤ (m : ℝ) + 1 → ∀ k : ℕ,
      X_h n t k = X_h m t k := by
    intro n m t htn htm k
    rcases le_total n m with h | h
    · exact hcompat h t htn k
    · exact (hcompat h t htm k).symm
  let idx : ℝ → ℕ := fun t => Nat.floor (max 0 t) + 1
  have h_le_idx : ∀ t : ℝ, t ≤ (idx t : ℝ) + 1 := by
    intro t
    dsimp [idx]; push_cast
    have h1 : t ≤ max 0 t := le_max_right 0 t
    have h2 : max 0 t < (Nat.floor (max 0 t) : ℝ) + 1 := Nat.lt_floor_add_one (max 0 t)
    linarith
  let X_glob : ℝ → ℕ → ℝ := fun t k => X_h (idx t) t k
  have hX_glob_eq_on : ∀ (N : ℕ) (t : ℝ), t ≤ (N : ℝ) + 1 → ∀ k : ℕ,
      X_glob t k = X_h N t k :=
    fun N t ht k => hcompat_any (idx t) N t (h_le_idx t) ht k
  have hev_eq : ∀ (t₀ : ℝ) (k : ℕ),
      let N := idx (t₀ + 1)
      t₀ ≤ (N : ℝ) + 1 ∧ ((fun τ => X_glob τ k) =ᶠ[𝓝 t₀] (fun τ => X_h N τ k)) := by
    intro t₀ k N
    have hlt : t₀ < (N : ℝ) + 1 := by
      have := h_le_idx (t₀ + 1)
      change t₀ + 1 ≤ (N : ℝ) + 1 at this
      linarith
    refine ⟨hlt.le, ?_⟩
    filter_upwards [Iio_mem_nhds hlt] with τ hτ
    exact hX_glob_eq_on N τ (le_of_lt hτ) k
  refine ⟨X_glob, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; rw [hX_glob_eq_on 0 0 (by norm_num) k, hXh_0 0 k]
  · intro k
    refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    exact ((hXh_cont (idx (t₀ + 1)) k).continuousAt).congr (hev_eq t₀ k).2.symm
  · intro t₀ ht₀ k
    let N := idx (t₀ + 1)
    have hmem : t₀ ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht₀, (hev_eq t₀ k).1⟩
    have hd := (hXh_ode N t₀ hmem k).congr_of_eventuallyEq (hev_eq t₀ k).2
    have hrhs_eq : obukhovInfinitePhysicalRHS S ν α (X_h N t₀) (f t₀) k =
        obukhovInfinitePhysicalRHS S ν α (X_glob t₀) (f t₀) k := by
      have hvec : X_h N t₀ = X_glob t₀ := by
        funext j; exact (hX_glob_eq_on N t₀ hmem.2 j).symm
      rw [hvec]
    rwa [hrhs_eq] at hd
  · intro t ht
    let N := idx t
    have hvec : X_glob t = X_h N t := by funext j; exact hX_glob_eq_on N t (h_le_idx t) j
    rw [hvec]; exact hXh_smooth N t ⟨ht, h_le_idx t⟩
  · intro T hT σ hσ
    let N := idx T
    have hT_le : T ≤ (N : ℝ) + 1 := h_le_idx T
    obtain ⟨B_σ, hB_nn, hB⟩ := hXh_besov N σ hσ
    refine ⟨B_σ, hB_nn, fun t ht k => ?_⟩
    have htN : t ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht.1, le_trans ht.2 hT_le⟩
    have hvec : X_glob t = X_h N t := by funext j; exact hX_glob_eq_on N t htN.2 j
    rw [hvec]; exact hB t htN k
  · intro T hT
    let N := idx T
    have hT_le : T ≤ (N : ℝ) + 1 := h_le_idx T
    rcases hXh_en N with ⟨E_T, hET_ge, hET, _⟩
    refine ⟨E_T, hET_ge, fun t ht => ?_⟩
    have htN : t ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht.1, le_trans ht.2 hT_le⟩
    have hvec : X_glob t = X_h N t := by funext j; exact hX_glob_eq_on N t htN.2 j
    rw [hvec]; exact hET t htN
  · intro hzero t ht
    let N := idx t
    rcases hXh_en N with ⟨_, _, _, hE0_unforced⟩
    have hvec : X_glob t = X_h N t := by funext j; exact hX_glob_eq_on N t (h_le_idx t) j
    rw [hvec]
    exact hE0_unforced (fun τ hτ k => hzero τ hτ.1 k) t ⟨ht, h_le_idx t⟩
  · intro T Y hT hY0 hY_ode hY_besov t ht k
    rcases hY_besov with ⟨B_Y, hBY_nn, hBY⟩
    let N := idx T
    have hT_le : T ≤ (N : ℝ) + 1 := h_le_idx T
    obtain ⟨B_X, hBX_nn, hBX⟩ := hXh_besov N (α + 1) (by linarith)
    refine general_infinite_shell_uniqueness_on_Icc (B := max B_Y B_X) hq hν.le hα.le
      (le_max_of_le_left hBY_nn) hT Y X_glob f
      (fun j => by rw [hY0 j, hX_glob_eq_on 0 0 (by norm_num) j, hXh_0 0 j])
      hY_ode
      (fun τ hτ j => by
        let M := idx (τ + 1)
        have hmem : τ ∈ Set.Icc 0 ((M : ℝ) + 1) := ⟨hτ.1, (hev_eq τ j).1⟩
        have hd := (hXh_ode M τ hmem j).congr_of_eventuallyEq (hev_eq τ j).2
        have hvec : X_h M τ = X_glob τ := by funext m; exact (hX_glob_eq_on M τ hmem.2 m).symm
        rwa [hvec] at hd)
      (fun τ hτ j => by
        have hτN : τ ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨hτ.1, le_trans hτ.2 hT_le⟩
        have hvec : X_glob τ = X_h N τ := by funext m; exact hX_glob_eq_on N τ hτN.2 m
        refine ⟨le_trans (hBY τ hτ j) (le_max_left _ _), ?_⟩
        rw [hvec]; exact le_trans (hBX τ hτN j) (le_max_right _ _))
      t ht k

/-! ## Section 3: General-scale Cesàro tail-energy depletion & unconditional `𝒞^∞`-forcing resolution on `dyadicScale` (`N_k = λ^k`, `0 < α ≤ 2`) -/

/-- **General-Scale Cesàro Enstrophy-Depletion Tail-Energy Bound**:
holds on any `ScaleSequence S` satisfying `(S.N (j - 1))^α ≤ (S.N j)^2` for all `j ≥ 1`,
covering both `dyadicScale` / `geometricScale` (`0 < α ≤ 2`) and `doubleExpScale` (`0 < α ≤ 2 b`). -/
theorem general_cesaro_tail_energy_depletion
    (S : ScaleSequence) {ν α E₀ F_en T : ℝ} (hν : 0 < ν)
    (hscale : ∀ j : ℕ, 1 ≤ j → (S.N (j - 1)) ^ α ≤ (S.N j) ^ 2)
    (_hE₀ : 0 ≤ E₀) (hFen : 0 ≤ F_en) (hT : 0 ≤ T)
    {M : ℕ} (hM : 1 ≤ M) (K : ℕ) (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t)
    (hE_init : shellEnergy K (X 0) ≤ E₀)
    (hf_en : ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en) :
    let E_max := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
    ∀ t ∈ Set.Icc 0 T,
      shellTailEnergy (2 * M) K (X t) ≤
        shellTailEnergy (M + 1) K (X 0) +
          (2 * Real.sqrt (2 * E_max) * E_max) / (ν * (M : ℝ)) +
          (T * F_en) / (ν * (S.N (M + 1)) ^ 2) := by
  dsimp only
  let E_max : ℝ := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
  have hapriori : ∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max := by
    intro t ht
    have h1 := forced_galerkinObukhov_a_priori_energy_bound S hν hT hFen K X f hODE hf_en t ht
    dsimp [E_max]; linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  let J : Finset ℕ := Finset.Ico (M + 1) (2 * M + 1)
  have hJ_card : (J.card : ℝ) = (M : ℝ) := by
    dsimp [J]; rw [Nat.card_Ico]; have : (2 * M + 1) - (M + 1) = M := by omega
    rw [this]
  let AvgTail : ℝ → ℝ := fun t => ((1 : ℝ) / (M : ℝ)) * ∑ j ∈ J, shellTailEnergy j K (X t)
  let A_amp : ℝ := Real.sqrt (2 * E_max)
  have hA_nn : 0 ≤ A_amp := Real.sqrt_nonneg _
  let c_M : ℝ := (2 * A_amp) / (ν * (M : ℝ))
  have hcM_nn : 0 ≤ c_M := div_nonneg (mul_nonneg two_pos.le hA_nn) (mul_nonneg hν.le hM_pos.le)
  let r_tail : ℝ := F_en / (ν * (S.N (M + 1)) ^ 2)
  let r_en : ℝ := F_en / (ν * (S.N 0) ^ 2)
  let rate : ℝ := r_tail + c_M * r_en
  have hrate_nn : 0 ≤ rate := by
    dsimp [rate, r_tail, r_en]
    have h1 : 0 ≤ F_en / (ν * (S.N (M + 1)) ^ 2) := div_nonneg hFen (mul_nonneg hν.le (sq_nonneg _))
    have h2 : 0 ≤ F_en / (ν * (S.N 0) ^ 2) := div_nonneg hFen (mul_nonneg hν.le (sq_nonneg _))
    positivity
  let Υ : ℝ → ℝ := fun t => AvgTail t + c_M * shellEnergy K (X t) - rate * t
  have htail_j_deriv : ∀ t ∈ Set.Icc 0 T, ∀ j ∈ J,
      ∃ d_j : ℝ, HasDerivAt (fun τ => shellTailEnergy j K (X τ)) d_j t ∧
        d_j ≤ A_amp * (if j ≤ K then (S.N j) ^ 2 * (X t j) ^ 2 else 0) + r_tail := by
    intro t ht j hj
    have hj1 : 1 ≤ j := le_trans (by omega : 1 ≤ M + 1) (Finset.mem_Ico.mp hj).1
    have hj_ge_M1 : M + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    by_cases hjK : j ≤ K
    · simp only [hjK, ↓reduceIte]
      refine ⟨_, galerkinObukhov_shellTailEnergy_hasDerivAt S ν α hj1 hjK X f t (hODE t ht), ?_⟩
      have hprev_le : (S.N (j - 1)) ^ α ≤ (S.N j) ^ 2 := hscale j hj1
      have hXjm1_abs : |X t (j - 1)| ≤ A_amp := by
        have hjm1_K : j - 1 ≤ K := by omega
        exact le_trans (abs_mode_le_sqrt_two_mul_shellEnergy hjm1_K (X t))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hapriori t ht) two_pos.le))
      have hbdy : (S.N (j - 1)) ^ α * X t (j - 1) * (X t j) ^ 2 ≤
          A_amp * ((S.N j) ^ 2 * (X t j) ^ 2) := by
        have h1 : (S.N (j - 1)) ^ α * X t (j - 1) ≤ (S.N j) ^ 2 * A_amp := by
          calc (S.N (j - 1)) ^ α * X t (j - 1)
              ≤ (S.N (j - 1)) ^ α * |X t (j - 1)| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_pos_of_pos (S.pos _) α).le
            _ ≤ (S.N j) ^ 2 * A_amp :=
                mul_le_mul hprev_le hXjm1_abs (abs_nonneg _) (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg (X t j))
        linarith
      have hforce_tail :
          (∑ k ∈ Finset.Ico j (K + 1), X t k * f t k) -
            ν * (∑ k ∈ Finset.Ico j (K + 1), (S.N k) ^ 2 * (X t k) ^ 2) ≤ r_tail := by
        have hterm : ∀ k ∈ Finset.Ico j (K + 1),
            X t k * f t k - ν * ((S.N k) ^ 2 * (X t k) ^ 2) ≤
              (f t k) ^ 2 / (2 * ν * (S.N (M + 1)) ^ 2) := by
          intro k hk
          have hMk : M + 1 ≤ k := le_trans hj_ge_M1 (Finset.mem_Ico.mp hk).1
          have hNM_le : (S.N (M + 1)) ^ 2 ≤ (S.N k) ^ 2 := by
            rcases eq_or_lt_of_le hMk with rfl | hlt
            · exact le_rfl
            · exact pow_le_pow_left₀ (S.pos (M + 1)).le (S.strictMono hlt).le 2
          have hden_k : 0 < 2 * ν * (S.N k) ^ 2 :=
            mul_pos (mul_pos two_pos hν) (pow_pos (S.pos k) 2)
          have hden_M : 0 < 2 * ν * (S.N (M + 1)) ^ 2 :=
            mul_pos (mul_pos two_pos hν) (pow_pos (S.pos (M + 1)) 2)
          have hyoung : X t k * f t k - (ν / 2) * ((S.N k) ^ 2 * (X t k) ^ 2) ≤
              (f t k) ^ 2 / (2 * ν * (S.N k) ^ 2) := by
            rw [le_div_iff₀ hden_k]
            have hsq : 0 ≤ (ν * (S.N k) ^ 2 * X t k - f t k) ^ 2 := sq_nonneg _
            linarith
          have hdiss_extra : 0 ≤ (ν / 2) * ((S.N k) ^ 2 * (X t k) ^ 2) := by positivity
          have hdiv_mono : (f t k) ^ 2 / (2 * ν * (S.N k) ^ 2) ≤
              (f t k) ^ 2 / (2 * ν * (S.N (M + 1)) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden_M
              (mul_le_mul_of_nonneg_left hNM_le (by positivity))
          linarith
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
        have hsub : ∑ k ∈ Finset.Ico j (K + 1), (f t k) ^ 2 ≤
            ∑ k ∈ Finset.range (K + 1), (f t k) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            (fun _ _ _ => sq_nonneg _)
        have hfK := hf_en t ht
        unfold shellEnergy at hfK
        have hsum_le : ∑ k ∈ Finset.Ico j (K + 1), (f t k) ^ 2 ≤ 2 * F_en := by linarith
        have hden_M : 0 < 2 * ν * (S.N (M + 1)) ^ 2 :=
          mul_pos (mul_pos two_pos hν) (pow_pos (S.pos (M + 1)) 2)
        have hdiv : (∑ k ∈ Finset.Ico j (K + 1), (f t k) ^ 2) / (2 * ν * (S.N (M + 1)) ^ 2) ≤
            (2 * F_en) / (2 * ν * (S.N (M + 1)) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le hden_M.le
        have hrew : (2 * F_en) / (2 * ν * (S.N (M + 1)) ^ 2) = r_tail := by
          dsimp [r_tail]
          field_simp [hν.ne', (pow_pos (S.pos (M + 1)) 2).ne']
        linarith
      linarith
    · simp only [hjK, ↓reduceIte, mul_zero, zero_add]
      have hgt : K < j := Nat.lt_of_not_ge hjK
      have hfn : (fun τ => shellTailEnergy j K (X τ)) = fun _ => 0 := by
        funext τ; exact shellTailEnergy_eq_zero_of_lt hgt (X τ)
      refine ⟨0, ?_, div_nonneg hFen (mul_nonneg hν.le (sq_nonneg _))⟩
      rw [hfn]; exact hasDerivAt_const t 0
  have hΥ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Υ d t ∧ d ≤ 0 := by
    intro t ht
    choose d_fn hd_fn hd_le using htail_j_deriv t ht
    let d_sub : ℕ → ℝ := fun j => if hj : j ∈ J then d_fn j hj else 0
    have hsum_d : HasDerivAt (fun τ => ∑ j ∈ J, shellTailEnergy j K (X τ))
        (∑ j ∈ J, d_sub j) t := by
      have h1 : ∀ j ∈ J, HasDerivAt (fun τ => shellTailEnergy j K (X τ)) (d_sub j) t := by
        intro j hj; dsimp [d_sub]; simp only [hj, ↓reduceDIte]; exact hd_fn j hj
      exact (HasDerivAt.sum h1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ => by simp)
    have havg_d : HasDerivAt AvgTail (((1 : ℝ) / (M : ℝ)) * ∑ j ∈ J, d_sub j) t :=
      hsum_d.const_mul ((1 : ℝ) / (M : ℝ))
    have hen_d := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X f t (hODE t ht)
    have hlin_d : HasDerivAt (fun τ => rate * τ) rate t := by
      simpa using (hasDerivAt_id t).const_mul rate
    refine ⟨_, (havg_d.add (hen_d.const_mul c_M)).sub hlin_d, ?_⟩
    have hsum_dj_le :
        ∑ j ∈ J, d_sub j ≤ A_amp * shellEnstrophy S K (X t) + (M : ℝ) * r_tail := by
      have h1 : ∑ j ∈ J, d_sub j ≤
          ∑ j ∈ J, (A_amp * (if j ≤ K then (S.N j) ^ 2 * (X t j) ^ 2 else 0) + r_tail) := by
        refine Finset.sum_le_sum fun j hj => ?_
        dsimp [d_sub]; simp only [hj, ↓reduceDIte]; exact hd_le j hj
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hJ_card] at h1
      have h2 : ∑ j ∈ J, (if j ≤ K then (S.N j) ^ 2 * (X t j) ^ 2 else 0) ≤
          shellEnstrophy S K (X t) := by
        rw [← Finset.sum_filter]
        unfold shellEnstrophy
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
      nlinarith
    have hAvg_le : ((1 : ℝ) / (M : ℝ)) * ∑ j ∈ J, d_sub j ≤
        (A_amp / (M : ℝ)) * shellEnstrophy S K (X t) + r_tail := by
      have hm := mul_le_mul_of_nonneg_left hsum_dj_le (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
      have hr : ((1 : ℝ) / (M : ℝ)) * (A_amp * shellEnstrophy S K (X t) + (M : ℝ) * r_tail) =
          (A_amp / (M : ℝ)) * shellEnstrophy S K (X t) + r_tail := by
        field_simp [hM_pos.ne']
      linarith
    have hE_rate :
        -ν * shellEnstrophy S K (X t) + (∑ k ∈ Finset.range (K + 1), X t k * f t k) ≤
          -(ν / 2) * shellEnstrophy S K (X t) + r_en := by
      have habs := weighted_forcing_dissipation_absorption S hν 0 K (X t) (f t)
      have hE0_f : shellSobolevEnergy S 0 K (f t) = shellEnergy K (f t) := by
        unfold shellSobolevEnergy shellEnergy; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_; simp
      have hxf : (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * (0 : ℝ)) * (X t k * f t k)) =
          ∑ k ∈ Finset.range (K + 1), X t k * f t k :=
        Finset.sum_congr rfl fun k _ => by simp
      have hen : (∑ k ∈ Finset.range (K + 1),
          (S.N k) ^ (2 * (0 : ℝ)) * ((S.N k) ^ 2 * (X t k) ^ 2)) = shellEnstrophy S K (X t) :=
        Finset.sum_congr rfl fun k _ => by simp
      rw [hE0_f, hxf, hen] at habs
      have hfen_le : (1 / (ν * (S.N 0) ^ 2)) * shellEnergy K (f t) ≤ r_en := by
        dsimp [r_en]; rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hf_en t ht) (by positivity)
      linarith
    have hcE_le := mul_le_mul_of_nonneg_left hE_rate hcM_nn
    have hcM_cancel : c_M * (-(ν / 2) * shellEnstrophy S K (X t) + r_en) =
        -(A_amp / (M : ℝ)) * shellEnstrophy S K (X t) + c_M * r_en := by
      dsimp [c_M]; field_simp [hν.ne', hM_pos.ne']
    rw [hcM_cancel] at hcE_le
    dsimp [rate]; linarith
  have hanti : AntitoneOn Υ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Υ (Set.Icc 0 T) := by
      intro t ht; rcases hΥ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Υ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΥ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΥ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩
    rw [hd.deriv]; exact hd_le
  intro t ht
  have hΥ_le : Υ t ≤ Υ 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have hAvg_ge : shellTailEnergy (2 * M) K (X t) ≤ AvgTail t := by
    dsimp [AvgTail]
    have hsum_ge : (M : ℝ) * shellTailEnergy (2 * M) K (X t) ≤
        ∑ j ∈ J, shellTailEnergy j K (X t) := by
      rw [← hJ_card, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      exact shellTailEnergy_antitone hj_le K (X t)
    have hm := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    have hcancel : ((1 : ℝ) / (M : ℝ)) * ((M : ℝ) * shellTailEnergy (2 * M) K (X t)) =
        shellTailEnergy (2 * M) K (X t) := by field_simp [hM_pos.ne']
    linarith
  have hAvg0_le : AvgTail 0 ≤ shellTailEnergy (M + 1) K (X 0) := by
    dsimp [AvgTail]
    have hsum_le : ∑ j ∈ J, shellTailEnergy j K (X 0) ≤
        (M : ℝ) * shellTailEnergy (M + 1) K (X 0) := by
      rw [← hJ_card, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => ?_
      exact shellTailEnergy_antitone (Finset.mem_Ico.mp hj).1 K (X 0)
    have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    have hcancel : ((1 : ℝ) / (M : ℝ)) * ((M : ℝ) * shellTailEnergy (M + 1) K (X 0)) =
        shellTailEnergy (M + 1) K (X 0) := by field_simp [hM_pos.ne']
    linarith
  have hEt_nn : 0 ≤ c_M * shellEnergy K (X t) := mul_nonneg hcM_nn (shellEnergy_nonneg K (X t))
  have hE0_le : c_M * shellEnergy K (X 0) ≤ c_M * E₀ := mul_le_mul_of_nonneg_left hE_init hcM_nn
  have hrt_le : rate * t ≤ rate * T := mul_le_mul_of_nonneg_left ht.2 hrate_nn
  dsimp [Υ] at hΥ_le
  have hcomb : shellTailEnergy (2 * M) K (X t) ≤
      shellTailEnergy (M + 1) K (X 0) + c_M * E₀ + rate * T := by
    linarith
  have hrhs_eq : c_M * E₀ + rate * T =
      (2 * A_amp * E_max) / (ν * (M : ℝ)) + (T * F_en) / (ν * (S.N (M + 1)) ^ 2) := by
    dsimp [rate, r_tail, r_en, c_M, E_max]
    have hN0_ne : (S.N 0) ^ 2 ≠ 0 := (pow_pos (S.pos 0) 2).ne'
    have hNM_ne : (S.N (M + 1)) ^ 2 ≠ 0 := (pow_pos (S.pos (M + 1)) 2).ne'
    field_simp [hν.ne', hM_pos.ne', hN0_ne, hNM_ne]
    ring
  linarith

/-- **General-Scale Global `[0, ∞)` Unique `𝒞^∞` Solution Under `(S.N (j - 1))^α ≤ (S.N j)^2`**:
applies to every `HasGeomInvSq S q` scale satisfying `(S.N (j - 1))^α ≤ (S.N j)^2` for all `j ≥ 1`,
for arbitrary-sign `𝒞^∞` initial data and all continuous locally uniformly `𝒞^∞` forcing `f`. -/
theorem general_infinite_shell_global_unique_smooth_solution_of_prev_rpow_le_sq
    {S : ScaleSequence} {q ν α E₀ : ℝ} (hq : HasGeomInvSq S q)
    (hν : 0 < ν) (hα : 0 < α)
    (hscale : ∀ j : ℕ, 1 ≤ j → (S.N (j - 1)) ^ α ≤ (S.N j) ^ 2)
    (hE₀ : 0 ≤ E₀) (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth S X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_loc_smooth : ∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ M_f) :
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X t) k ≤ B_σ) ∧
      (∀ T > (0 : ℝ), ∃ E_T ≥ E₀, ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_T (X t)) ∧
      ((∀ t ≥ (0 : ℝ), ∀ k : ℕ, f t k = 0) →
        ∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
      (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
        (∀ k : ℕ, Y 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
        (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k) := by
  refine general_infinite_shell_global_unique_smooth_solution_of_activation hq hν hα hE₀
    X₀ f hX₀_smooth hX₀_en hf_cont hf_loc_smooth ?_
  intro T hT F_en hFen hf_en_all
  obtain ⟨B₂, hB₂_nn, hX₀_b2⟩ := hX₀_smooth 2 two_pos
  have h1q_pos : 0 < 1 - q := by linarith [hq.2.1]
  let E_max : ℝ := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
  let C_init : ℝ := B₂ ^ 2 / (2 * (1 - q) * (ν ^ 2 / 24))
  let C_force : ℝ := (T * F_en) / (ν * (ν ^ 2 / 24))
  obtain ⟨M₁, hM₁⟩ := exists_scale_rpow_ge_of_hasGeomInvSq hq two_pos (max C_init C_force + 1)
  let M₂ : ℕ := Nat.ceil ((2 * Real.sqrt (2 * E_max) * E_max) / (ν * (ν ^ 2 / 24))) + 1
  let M_ces : ℕ := max 1 (max M₁ M₂)
  have hMces_ge1 : 1 ≤ M_ces := le_max_left _ _
  refine ⟨2 * M_ces, fun K X hX0 _hX_en hX_deriv t ht m hm_cut hmK => ?_⟩
  have hE0K : shellEnergy K (X 0) ≤ E₀ := by
    have heq : shellEnergy K (X 0) = shellEnergy K X₀ := by
      unfold shellEnergy; congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hX0 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [heq]; exact hX₀_en K
  have hces := general_cesaro_tail_energy_depletion S hν hscale hE₀ hFen hT.le hMces_ge1
    K X f hX_deriv hE0K (hf_en_all K) t ht
  have hM1_le : M₁ ≤ M_ces + 1 :=
    le_trans (le_trans (le_max_left M₁ M₂) (le_max_right 1 _)) (Nat.le_succ _)
  have hNM_ge : max C_init C_force + 1 ≤ (S.N (M_ces + 1)) ^ 2 := by
    have hr := hM₁ (M_ces + 1) hM1_le; rwa [Real.rpow_two] at hr
  have hNM_pos : 0 < (S.N (M_ces + 1)) ^ 2 := pow_pos (S.pos _) 2
  have hν24 : 0 < ν ^ 2 / 24 := by positivity
  have hterm1 : shellTailEnergy (M_ces + 1) K (X 0) ≤ ν ^ 2 / 24 := by
    have htail_le_X0 : shellTailEnergy (M_ces + 1) K (X 0) ≤ shellTailEnergy (M_ces + 1) K X₀ := by
      unfold shellTailEnergy
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
      rw [hX0 k (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)]
    have hb2 := general_shellTailEnergy_le_of_besov2 hq hB₂_nn X₀ hX₀_b2 M_ces K
    have hC1 : C_init ≤ (S.N (M_ces + 1)) ^ 2 := le_trans (le_max_left _ _) (by linarith)
    have hdiv1 : B₂ ^ 2 / (2 * (1 - q) * (S.N (M_ces + 1)) ^ 2) ≤ ν ^ 2 / 24 := by
      rw [div_le_iff₀ (mul_pos (mul_pos two_pos h1q_pos) hNM_pos)]
      have hm_alg : B₂ ^ 2 ≤ (ν ^ 2 / 24) * (2 * (1 - q)) * C_init := by
        dsimp [C_init]; field_simp [h1q_pos.ne', hν24.ne']; ring_nf; exact le_rfl
      have hm2 := mul_le_mul_of_nonneg_left hC1
        (by positivity : (0 : ℝ) ≤ (ν ^ 2 / 24) * (2 * (1 - q)))
      linarith
    exact le_trans htail_le_X0 (le_trans hb2 hdiv1)
  have hterm2 : (2 * Real.sqrt (2 * E_max) * E_max) / (ν * (M_ces : ℝ)) ≤ ν ^ 2 / 24 := by
    have hM2_le : M₂ ≤ M_ces := le_trans (le_max_right M₁ M₂) (le_max_right 1 _)
    have hM_cast : (2 * Real.sqrt (2 * E_max) * E_max) / (ν * (ν ^ 2 / 24)) ≤ (M_ces : ℝ) := by
      have h1 : (2 * Real.sqrt (2 * E_max) * E_max) / (ν * (ν ^ 2 / 24)) ≤ (M₂ : ℝ) := by
        dsimp [M₂]; push_cast
        linarith [Nat.le_ceil ((2 * Real.sqrt (2 * E_max) * E_max) / (ν * (ν ^ 2 / 24)))]
      exact le_trans h1 (Nat.cast_le.mpr hM2_le)
    have hM_pos : (0 : ℝ) < (M_ces : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hMces_ge1)
    rw [div_le_iff₀ (mul_pos hν hM_pos)]
    have hm_c := (div_le_iff₀ (mul_pos hν hν24)).mp hM_cast
    linarith
  have hterm3 : (T * F_en) / (ν * (S.N (M_ces + 1)) ^ 2) ≤ ν ^ 2 / 24 := by
    have hC3 : C_force ≤ (S.N (M_ces + 1)) ^ 2 := le_trans (le_max_right _ _) (by linarith)
    rw [div_le_iff₀ (mul_pos hν hNM_pos)]
    have hm_f : T * F_en = (ν ^ 2 / 24) * ν * C_force := by
      dsimp [C_force]; field_simp [hν.ne', hν24.ne']
    have hm2 := mul_le_mul_of_nonneg_left hC3 (by positivity : (0 : ℝ) ≤ (ν ^ 2 / 24) * ν)
    linarith
  have htail_le : shellTailEnergy (2 * M_ces) K (X t) ≤ ν ^ 2 / 8 := by
    dsimp [E_max] at hterm2; linarith
  have hXm_abs : |X t m| ≤ ν / 2 := by
    have h1 := abs_mode_le_sqrt_two_mul_shellTailEnergy hm_cut hmK (X t)
    have h2 : 2 * shellTailEnergy (2 * M_ces) K (X t) ≤ (ν / 2) ^ 2 := by linarith
    calc |X t m| ≤ Real.sqrt (2 * shellTailEnergy (2 * M_ces) K (X t)) := h1
      _ ≤ Real.sqrt ((ν / 2) ^ 2) := Real.sqrt_le_sqrt h2
      _ = ν / 2 := Real.sqrt_sq (by positivity)
  have hprev : (S.N m) ^ α ≤ (S.N (m + 1)) ^ 2 := by
    simpa using hscale (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  calc (S.N m) ^ α * X t m
      ≤ (S.N m) ^ α * |X t m| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_pos_of_pos (S.pos m) α).le
    _ ≤ (S.N (m + 1)) ^ 2 * (ν / 2) :=
        mul_le_mul hprev hXm_abs (abs_nonneg _) (sq_nonneg _)
    _ = (ν / 2) * (S.N (m + 1)) ^ 2 := by ring

/-- **Unconditional `𝒞^∞`-Forcing Resolution on Standard Dyadic Scales (`N_k = λ^k`, `0 < α ≤ 2`)**:
settles Palasek's Figure 1 Footnote `*` smooth-forcing conjecture (`arXiv:2605.13827v1`, p. 3) on
the classical Obukhov sequence `N_k = λ^k` (`λ > 1`) across the entire energy-(sub)critical range
`0 < α ≤ 2` (covering `α ∈ [1, 2]` of the 3D-motivated intermittency interval `α ∈ [1, 5 / 2]`
and the scale-critical endpoint `α = 2`), for arbitrary-sign `𝒞^∞` initial data and **every**
continuous locally uniformly `𝒞^∞` force `f`. -/
theorem dyadic_infinite_shell_global_unique_smooth_solution_of_alpha_le_2
    {lam ν α E₀ : ℝ} (hlam : 1 < lam) (hν : 0 < ν) (hα : 0 < α) (hα2 : α ≤ 2) (hE₀ : 0 ≤ E₀)
    (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth (dyadicScale lam hlam) X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_loc_smooth : ∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm (dyadicScale lam hlam) σ (f t) k ≤ M_f) :
    let S := dyadicScale lam hlam
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X t) k ≤ B_σ) ∧
      (∀ T > (0 : ℝ), ∃ E_T ≥ E₀, ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_T (X t)) ∧
      ((∀ t ≥ (0 : ℝ), ∀ k : ℕ, f t k = 0) →
        ∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
      (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
        (∀ k : ℕ, Y 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
        (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k) := by
  let S := dyadicScale lam hlam
  refine general_infinite_shell_global_unique_smooth_solution_of_prev_rpow_le_sq
    (dyadicScale_hasGeomInvSq hlam) hν hα ?_ hE₀ X₀ f hX₀_smooth hX₀_en hf_cont hf_loc_smooth
  intro j hj1
  have h1 : (S.N (j - 1)) ^ α ≤ (S.N (j - 1)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (S.one_le (j - 1)) hα2
  rw [Real.rpow_two] at h1
  have hlt : j - 1 < j := by omega
  have h2 : (S.N (j - 1)) ^ 2 ≤ (S.N j) ^ 2 :=
    pow_le_pow_left₀ (S.pos (j - 1)).le (S.strictMono hlt).le 2
  exact le_trans h1 h2

/-! ## Section 4: Cutoff-uniform local `[0, δ₀]` Sobolev control, arbitrary-sign positive-part Duhamel bound, and two-sided instantaneous Gaussian smoothing -/

/-- **Cutoff-Uniform Local `[0, δ₀]` Galerkin Sobolev `H^s` Bound (`s ≥ α > 0`, Arbitrary Sign)**:
without requiring viscous dissipation (`ν ≥ 0`), any `C¹` Galerkin solution `X` on `[0, T]` with
`ℰ_{s,K}(X(0)) ≤ H₀` and `ℰ_{s,K}(f(t)) ≤ R_s` satisfies `ℰ_{s,K}(X(t)) ≤ 2 (H₀ + 1)` across
`t ∈ [0, min T (1 / (2 (3 + R_s) (H₀ + 1)))]`, with step size `δ₀ > 0` completely independent of
the Galerkin cutoff `K`. -/
theorem galerkin_local_uniform_sobolev_bound
    (S : ScaleSequence) {ν α s T H₀ R_s : ℝ}
    (hν : 0 ≤ ν) (hα : 0 < α) (hαs : α ≤ s) (hT : 0 ≤ T) (hH₀ : 0 ≤ H₀) (hRs : 0 ≤ R_s)
    (K : ℕ) (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t)
    (hH_init : shellSobolevEnergy S s K (X 0) ≤ H₀)
    (hf_sob : ∀ t ∈ Set.Icc 0 T, shellSobolevEnergy S s K (f t) ≤ R_s) :
    let δ₀ := min T (1 / (2 * (3 + R_s) * (H₀ + 1)))
    ∀ t ∈ Set.Icc 0 δ₀, shellSobolevEnergy S s K (X t) ≤ 2 * (H₀ + 1) := by
  dsimp only
  have hs_pos : 0 < s := lt_of_lt_of_le hα hαs
  let δ₀ : ℝ := min T (1 / (2 * (3 + R_s) * (H₀ + 1)))
  let ψ : ℝ → ℝ := fun τ => shellSobolevEnergy S s K (X τ) + 1
  have hψ_ge1 : ∀ τ : ℝ, 1 ≤ ψ τ := fun τ => by
    dsimp [ψ]; linarith [shellSobolevEnergy_nonneg S s K (X τ)]
  have hψ_pos : ∀ τ : ℝ, 0 < ψ τ := fun τ => lt_of_lt_of_le zero_lt_one (hψ_ge1 τ)
  let Φ : ℝ → ℝ := fun τ => -(ψ τ)⁻¹ - (3 + R_s) * τ
  have hΦ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht
    have hsob_d := galerkinObukhov_shellSobolevEnergy_hasDerivAt S ν α s K X f t (hODE t ht)
    have hψ_d : HasDerivAt ψ
        (-ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
          (∑ m ∈ Finset.range K,
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) +
          (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k))) t :=
      hsob_d.add_const 1
    have hinv_d := (hψ_d.inv (hψ_pos t).ne').neg
    have hlin_d : HasDerivAt (fun τ => (3 + R_s) * τ) (3 + R_s) t := by
      simpa using (hasDerivAt_id t).const_mul (3 + R_s)
    refine ⟨_, hinv_d.sub hlin_d, ?_⟩
    have hdiss_le :
        -ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) ≤ 0 := by
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (K + 1),
          (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2) :=
        Finset.sum_nonneg fun k _ =>
          mul_nonneg (Real.rpow_pos_of_pos (S.pos k) _).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      nlinarith
    have hnl_le :
        (∑ m ∈ Finset.range K,
          ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
            (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) ≤ 2 * (ψ t) ^ 2 := by
      have hterm : ∀ m ∈ Finset.range K,
          ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
            (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2 ≤
          ψ t * ((S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2) := by
        intro m hm
        have hm_lt : m < K := Finset.mem_range.mp hm
        have hm_mem : m ∈ Finset.range (K + 1) :=
          Finset.mem_range.mpr (lt_trans hm_lt (Nat.lt_succ_self K))
        have hdiff_nn : 0 ≤ (S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s) :=
          sub_nonneg.mpr (Real.rpow_le_rpow (S.pos m).le (S.le_succ m) (by positivity))
        have hdiff_le : (S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s) ≤ (S.N (m + 1)) ^ (2 * s) := by
          linarith [Real.rpow_pos_of_pos (S.pos m) (2 * s)]
        have hmode_le_ψ : |(S.N m) ^ α * X t m| ≤ ψ t := by
          have hrpow_le : (S.N m) ^ α ≤ (S.N m) ^ s :=
            Real.rpow_le_rpow_of_exponent_le (S.one_le m) hαs
          have habs1 : |(S.N m) ^ α * X t m| ≤ (S.N m) ^ s * |X t m| := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos m) α)]
            exact mul_le_mul_of_nonneg_right hrpow_le (abs_nonneg _)
          have hsq_single : ((S.N m) ^ s * |X t m|) ^ 2 ≤ 2 * shellSobolevEnergy S s K (X t) := by
            have h1 : ((S.N m) ^ s * |X t m|) ^ 2 = (S.N m) ^ (2 * s) * (X t m) ^ 2 := by
              rw [mul_pow, sq_abs, ← Real.rpow_natCast ((S.N m) ^ s) 2, ← Real.rpow_mul (S.pos m).le]
              ring_nf
            rw [h1]; unfold shellSobolevEnergy
            have hsum := Finset.single_le_sum
              (f := fun k => (S.N k) ^ (2 * s) * (X t k) ^ 2)
              (fun k _ => mul_nonneg (Real.rpow_pos_of_pos (S.pos k) (2 * s)).le (sq_nonneg (X t k)))
              hm_mem
            linarith
          have hsq_ψ : ((S.N m) ^ s * |X t m|) ^ 2 ≤ (ψ t) ^ 2 := by
            have hnn_e := shellSobolevEnergy_nonneg S s K (X t)
            dsimp [ψ]; nlinarith
          have h2 : (S.N m) ^ s * |X t m| ≤ ψ t := by
            have hnn_lhs : 0 ≤ (S.N m) ^ s * |X t m| :=
              mul_nonneg (Real.rpow_pos_of_pos (S.pos m) s).le (abs_nonneg _)
            nlinarith [hψ_pos t]
          exact le_trans habs1 h2
        have hprod1 :
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * ((S.N m) ^ α * X t m) ≤
              (S.N (m + 1)) ^ (2 * s) * ψ t := by
          have hle_abs := le_trans (le_abs_self ((S.N m) ^ α * X t m)) hmode_le_ψ
          have hm1 := mul_le_mul_of_nonneg_left hle_abs hdiff_nn
          have hm2 := mul_le_mul_of_nonneg_right hdiff_le (hψ_pos t).le
          linarith
        have hm3 := mul_le_mul_of_nonneg_right hprod1 (sq_nonneg (X t (m + 1)))
        linarith
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum
      have hshift :
          ∑ m ∈ Finset.range K, (S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2 ≤
            2 * shellSobolevEnergy S s K (X t) := by
        unfold shellSobolevEnergy
        rw [Finset.sum_range_succ' (fun k => (S.N k) ^ (2 * s) * (X t k) ^ 2) K]
        have h0 : 0 ≤ (S.N 0) ^ (2 * s) * (X t 0) ^ 2 :=
          mul_nonneg (Real.rpow_pos_of_pos (S.pos 0) _).le (sq_nonneg _)
        linarith
      have hle_2ψ : ∑ m ∈ Finset.range K, (S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2 ≤ 2 * ψ t := by
        dsimp [ψ]; linarith
      have hm_ψ := mul_le_mul_of_nonneg_left hle_2ψ (hψ_pos t).le
      linarith
    have hforce_le :
        (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k)) ≤
          (1 + R_s) * (ψ t) ^ 2 := by
      have hpt : ∀ k ∈ Finset.range (K + 1),
          (S.N k) ^ (2 * s) * (X t k * f t k) ≤
            ((1 : ℝ) / 2) * ((S.N k) ^ (2 * s) * (X t k) ^ 2) +
              ((1 : ℝ) / 2) * ((S.N k) ^ (2 * s) * (f t k) ^ 2) := by
        intro k _
        have hw : 0 ≤ (S.N k) ^ (2 * s) := (Real.rpow_pos_of_pos (S.pos k) _).le
        have hsq : 2 * (X t k * f t k) ≤ (X t k) ^ 2 + (f t k) ^ 2 := by
          nlinarith [sq_nonneg (X t k - f t k)]
        have hm := mul_le_mul_of_nonneg_left hsq hw
        linarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hfK := hf_sob t ht
      have hsum_le :
          (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k)) ≤
            shellSobolevEnergy S s K (X t) + R_s := by
        unfold shellSobolevEnergy at hfK ⊢; linarith
      have hψ1 := hψ_ge1 t
      have hψ_sq : ψ t ≤ (ψ t) ^ 2 := by nlinarith
      have h1_sq : 1 ≤ (ψ t) ^ 2 := by nlinarith
      dsimp [ψ] at hψ_sq; nlinarith
    have htot_num :
        -ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
          (∑ m ∈ Finset.range K,
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) +
          (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k)) ≤
        (3 + R_s) * (ψ t) ^ 2 := by linarith
    have hsq_pos : 0 < (ψ t) ^ 2 := sq_pos_of_pos (hψ_pos t)
    have hdiv :
        -(-(-ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
          (∑ m ∈ Finset.range K,
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) +
          (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k))) / (ψ t) ^ 2) ≤
        3 + R_s := by
      rw [neg_div, neg_neg, div_le_iff₀ hsq_pos]
      exact htot_num
    linarith
  have hanti : AntitoneOn Φ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Φ (Set.Icc 0 T) := by
      intro t ht; rcases hΦ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Φ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩
    rw [hd.deriv]; exact hd_le
  intro t ht
  have ht_T : t ∈ Set.Icc 0 T := ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩
  have h0_T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hΦ_le := hanti h0_T ht_T ht.1
  dsimp [Φ] at hΦ_le
  have hψ0_le : ψ 0 ≤ H₀ + 1 := by dsimp [ψ]; linarith
  have hH1_pos : 0 < H₀ + 1 := by linarith
  have hinv0 : (H₀ + 1)⁻¹ ≤ (ψ 0)⁻¹ := inv_anti₀ (hψ_pos 0) hψ0_le
  have ht_bound : (3 + R_s) * t ≤ 1 / (2 * (H₀ + 1)) := by
    have ht_le : t ≤ 1 / (2 * (3 + R_s) * (H₀ + 1)) := le_trans ht.2 (min_le_right _ _)
    have h3R_pos : 0 < 3 + R_s := by linarith
    have hm := mul_le_mul_of_nonneg_left ht_le h3R_pos.le
    have hrw : (3 + R_s) * (1 / (2 * (3 + R_s) * (H₀ + 1))) = 1 / (2 * (H₀ + 1)) := by
      field_simp [h3R_pos.ne', hH1_pos.ne']
    rwa [hrw] at hm
  have hinv_t : 1 / (2 * (H₀ + 1)) ≤ (ψ t)⁻¹ := by
    have hhalf : (H₀ + 1)⁻¹ - 1 / (2 * (H₀ + 1)) = 1 / (2 * (H₀ + 1)) := by
      field_simp [hH1_pos.ne']; ring
    linarith
  have h2H_pos : 0 < 1 / (2 * (H₀ + 1)) := by positivity
  have hψt_le : ψ t ≤ 2 * (H₀ + 1) := by
    have h1 := inv_anti₀ h2H_pos hinv_t
    rw [inv_inv] at h1
    have hrw : (1 / (2 * (H₀ + 1)))⁻¹ = 2 * (H₀ + 1) := by field_simp [hH1_pos.ne']
    rwa [hrw] at h1
  dsimp [ψ] at hψt_le
  linarith

/-- **Arbitrary-Sign Positive-Part Duhamel & Integrated-Enstrophy Shell Bound**:
along **any** `C¹` Galerkin solution `X` on `[0, T]` (with no sign assumption on `X`), for every
shell `1 ≤ m ≤ K` and any upper bound `f_m(τ) ≤ F_m` (`F_m ≥ 0`) on `[0, T]`, absorbing the
integrated advection `N_{m-1}^α ∫_σ^t X_{m-1}` against single-shell enstrophy dissipation yields
`X_m(t) ≤ √(2 E₀) exp(-(ν / 2) N_m² t + A_m) + T F_m exp(A_m)` across `t ∈ [0, T]`, where
`E_tot = E₀ + (T / (ν N₀²)) F_en` and `A_m = (E_tot / ν²) (N_{m-1}^{2α - 2} / N_m²)`. -/
theorem galerkin_positive_part_duhamel_bound
    (S : ScaleSequence) {ν α E₀ F_en T : ℝ}
    (hν : 0 < ν) (_hα : 0 < α) (_hE₀ : 0 ≤ E₀) (hFen : 0 ≤ F_en) (hT : 0 ≤ T)
    (K : ℕ) (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t)
    (hE_init : shellEnergy K (X 0) ≤ E₀)
    (hf_en : ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en)
    {m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) {F_m : ℝ} (hFm : 0 ≤ F_m)
    (hf_m : ∀ t ∈ Set.Icc 0 T, f t m ≤ F_m) :
    let E_tot := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
    let A_m := (E_tot / ν ^ 2) * ((S.N (m - 1)) ^ (2 * α - 2) / (S.N m) ^ 2)
    ∀ t ∈ Set.Icc 0 T,
      X t m ≤ Real.sqrt (2 * E₀) * Real.exp (-(ν / 2) * (S.N m) ^ 2 * t + A_m) +
        T * F_m * Real.exp A_m := by
  dsimp only
  let E_tot : ℝ := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
  let A_m : ℝ := (E_tot / ν ^ 2) * ((S.N (m - 1)) ^ (2 * α - 2) / (S.N m) ^ 2)
  have hm_mem : m ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmK)
  have hm1_leK : m - 1 ≤ K := Nat.le_trans (Nat.sub_le m 1) hmK
  have hm1_mem : m - 1 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm1_leK)
  let X_prev_cl : ℝ → ℝ := fun τ => X (clampIcc 0 T τ) (m - 1)
  have hX_prev_contOn : ContinuousOn (fun τ => X τ (m - 1)) (Set.Icc 0 T) := fun τ hτ =>
    (hODE τ hτ (m - 1) hm1_mem).continuousAt.continuousWithinAt
  have hX_prev_cl_cont : Continuous X_prev_cl :=
    hX_prev_contOn.comp_continuous (continuous_clampIcc 0 T) (clampIcc_mem_Icc hT)
  let I_prev : ℝ → ℝ := fun τ => ∫ u in (0 : ℝ)..τ, X_prev_cl u
  have hI_deriv : ∀ τ : ℝ, HasDerivAt I_prev (X_prev_cl τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right
      (hX_prev_cl_cont.intervalIntegrable 0 τ)
      (hX_prev_cl_cont.stronglyMeasurableAtFilter volume (𝓝 τ))
      hX_prev_cl_cont.continuousAt
  have hI_cont : Continuous I_prev :=
    continuous_iff_continuousAt.mpr fun τ => (hI_deriv τ).continuousAt
  have hI_zero : I_prev 0 = 0 := by simp [I_prev]
  let c : ℝ := (S.N (m - 1)) ^ (2 * α) / (2 * ν * (S.N m) ^ 2)
  have hc_pos : 0 < c :=
    div_pos (Real.rpow_pos_of_pos (S.pos (m - 1)) _)
      (mul_pos (mul_pos two_pos hν) (pow_pos (S.pos m) 2))
  let R_en : ℝ := F_en / (ν * (S.N 0) ^ 2)
  let w_c : ℝ := (2 * c) / (ν * (S.N (m - 1)) ^ 2)
  have hwc_pos : 0 < w_c :=
    div_pos (mul_pos two_pos hc_pos) (mul_pos hν (pow_pos (S.pos (m - 1)) 2))
  let V : ℝ → ℝ := fun τ =>
    (S.N (m - 1)) ^ α * I_prev τ + w_c * (shellEnergy K (X τ) - R_en * τ) -
      ((ν / 2) * (S.N m) ^ 2) * τ
  have hV_deriv : ∀ τ ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt V d τ ∧ d ≤ 0 := by
    intro τ hτ
    have hI_d : HasDerivAt (fun u => (S.N (m - 1)) ^ α * I_prev u)
        ((S.N (m - 1)) ^ α * X τ (m - 1)) τ := by
      have hcl_eq : X_prev_cl τ = X τ (m - 1) := by
        dsimp [X_prev_cl]; rw [clampIcc_eq_of_mem hτ]
      rw [← hcl_eq]; exact (hI_deriv τ).const_mul ((S.N (m - 1)) ^ α)
    have hen_d := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X f τ (hODE τ hτ)
    have hR_d : HasDerivAt (fun u => R_en * u) R_en τ := by
      simpa using (hasDerivAt_id τ).const_mul R_en
    have hlin_d : HasDerivAt (fun u => ((ν / 2) * (S.N m) ^ 2) * u) ((ν / 2) * (S.N m) ^ 2) τ := by
      simpa using (hasDerivAt_id τ).const_mul ((ν / 2) * (S.N m) ^ 2)
    refine ⟨_, (hI_d.add ((hen_d.sub hR_d).const_mul w_c)).sub hlin_d, ?_⟩
    have habs0 := weighted_forcing_dissipation_absorption S hν 0 K (X τ) (f τ)
    have hsob0_f : shellSobolevEnergy S 0 K (f τ) = shellEnergy K (f τ) := by
      unfold shellSobolevEnergy shellEnergy; simp
    have hsob0_X : (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * (0 : ℝ)) * (X τ k * f τ k)) =
        ∑ k ∈ Finset.range (K + 1), X τ k * f τ k := by simp
    have hsob0_D :
        (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * (0 : ℝ)) * ((S.N k) ^ 2 * (X τ k) ^ 2)) =
        shellEnstrophy S K (X τ) := by unfold shellEnstrophy; simp
    rw [hsob0_f, hsob0_X, hsob0_D] at habs0
    have hf_le := hf_en τ hτ
    have hR_bound : (1 / (ν * (S.N 0) ^ 2)) * shellEnergy K (f τ) ≤ R_en := by
      dsimp [R_en]
      have h1 : (1 / (ν * (S.N 0) ^ 2)) * shellEnergy K (f τ) ≤
          (1 / (ν * (S.N 0) ^ 2)) * F_en :=
        mul_le_mul_of_nonneg_left hf_le
          (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _)))
      linarith [one_div_mul_eq_div (ν * (S.N 0) ^ 2) F_en]
    have hen_rate :
        -ν * shellEnstrophy S K (X τ) + (∑ k ∈ Finset.range (K + 1), X τ k * f τ k) - R_en ≤
          -(ν / 2) * shellEnstrophy S K (X τ) := by linarith
    have hsingle_enst : (S.N (m - 1)) ^ 2 * (X τ (m - 1)) ^ 2 ≤ shellEnstrophy S K (X τ) := by
      unfold shellEnstrophy
      exact Finset.single_le_sum (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hm1_mem
    have hen_single :
        -ν * shellEnstrophy S K (X τ) + (∑ k ∈ Finset.range (K + 1), X τ k * f τ k) - R_en ≤
          -(ν / 2) * ((S.N (m - 1)) ^ 2 * (X τ (m - 1)) ^ 2) := by
      nlinarith [hν]
    have hwc_mul := mul_le_mul_of_nonneg_left hen_single hwc_pos.le
    have hwc_simp : w_c * (-(ν / 2) * ((S.N (m - 1)) ^ 2 * (X τ (m - 1)) ^ 2)) =
        -c * (X τ (m - 1)) ^ 2 := by
      dsimp [w_c]
      field_simp [hν.ne', (S.pos (m - 1)).ne']
    rw [hwc_simp] at hwc_mul
    have hquad :
        (S.N (m - 1)) ^ α * X τ (m - 1) - c * (X τ (m - 1)) ^ 2 - (ν / 2) * (S.N m) ^ 2 ≤ 0 := by
      have hsq_α : ((S.N (m - 1)) ^ α) ^ 2 = (S.N (m - 1)) ^ (2 * α) := by
        rw [← Real.rpow_natCast ((S.N (m - 1)) ^ α) 2, ← Real.rpow_mul (S.pos (m - 1)).le]
        congr 1; push_cast; ring
      have hc_prod : 4 * c * ((ν / 2) * (S.N m) ^ 2) = ((S.N (m - 1)) ^ α) ^ 2 := by
        rw [hsq_α]; dsimp [c]
        field_simp [hν.ne', (S.pos m).ne']
        ring
      have hsq : 0 ≤ (2 * c * X τ (m - 1) - (S.N (m - 1)) ^ α) ^ 2 := sq_nonneg _
      have hmul4 :
          4 * c * ((S.N (m - 1)) ^ α * X τ (m - 1) - c * (X τ (m - 1)) ^ 2 -
            (ν / 2) * (S.N m) ^ 2) ≤ 0 := by
        nlinarith [hc_prod, hsq]
      nlinarith [hc_pos]
    linarith
  have hV_anti : AntitoneOn V (Set.Icc 0 T) := by
    have hcont : ContinuousOn V (Set.Icc 0 T) := by
      intro τ hτ; rcases hV_deriv τ hτ with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ V (interior (Set.Icc 0 T)) := by
      intro τ hτ; rcases hV_deriv τ (interior_subset hτ) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro τ hτ; rcases hV_deriv τ (interior_subset hτ) with ⟨d, hd, hd_le⟩
    rw [hd.deriv]; exact hd_le
  let μ : ℝ → ℝ := fun τ => ν * (S.N m) ^ 2 * τ - (S.N (m - 1)) ^ α * I_prev τ
  have hμ_cont : Continuous μ :=
    ((continuous_const.mul continuous_id) |>.sub (continuous_const.mul hI_cont))
  have hμ_zero : μ 0 = 0 := by simp [μ, hI_zero]
  have hμ_diff_bound : ∀ {σ t : ℝ}, σ ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → σ ≤ t →
      μ σ - μ t ≤ -(ν / 2) * (S.N m) ^ 2 * (t - σ) + A_m := by
    intro σ t hσ ht hσt
    have hV_le := hV_anti hσ ht hσt
    have hE_σ : shellEnergy K (X σ) ≤ E₀ + (σ / (ν * (S.N 0) ^ 2)) * F_en := by
      have h0 := forced_galerkinObukhov_a_priori_energy_bound S hν hσ.1 hFen K X f
        (fun τ hτ => hODE τ ⟨hτ.1, le_trans hτ.2 hσ.2⟩)
        (fun τ hτ => hf_en τ ⟨hτ.1, le_trans hτ.2 hσ.2⟩) σ ⟨hσ.1, le_rfl⟩
      linarith
    have hE_t_nn : 0 ≤ shellEnergy K (X t) := shellEnergy_nonneg K (X t)
    have hR_nn : 0 ≤ R_en := div_nonneg hFen (mul_nonneg hν.le (sq_nonneg _))
    have hdiff_en :
        (shellEnergy K (X σ) - R_en * σ) - (shellEnergy K (X t) - R_en * t) ≤ E_tot := by
      have h1 : (σ / (ν * (S.N 0) ^ 2)) * F_en = R_en * σ := by dsimp [R_en]; ring
      have h2 : (T / (ν * (S.N 0) ^ 2)) * F_en = R_en * T := by dsimp [R_en]; ring
      have h3 : R_en * t ≤ R_en * T := mul_le_mul_of_nonneg_left ht.2 hR_nn
      dsimp [E_tot]; linarith
    have hwc_Am : w_c * E_tot = A_m := by
      dsimp [w_c, c, A_m]
      have hpow_sub :
          (S.N (m - 1)) ^ (2 * α) / (S.N (m - 1)) ^ 2 = (S.N (m - 1)) ^ (2 * α - 2) := by
        rw [← Real.rpow_natCast (S.N (m - 1)) 2, ← Real.rpow_sub (S.pos (m - 1))]
        push_cast; rfl
      have hN1_ne : (S.N (m - 1)) ^ 2 ≠ 0 := (pow_pos (S.pos (m - 1)) 2).ne'
      have hNm_ne : (S.N m) ^ 2 ≠ 0 := (pow_pos (S.pos m) 2).ne'
      calc (2 * ((S.N (m - 1)) ^ (2 * α) / (2 * ν * (S.N m) ^ 2))) /
            (ν * (S.N (m - 1)) ^ 2) * E_tot
          = (E_tot / ν ^ 2) * (((S.N (m - 1)) ^ (2 * α) / (S.N (m - 1)) ^ 2) / (S.N m) ^ 2) := by
            field_simp [hν.ne', hN1_ne, hNm_ne]
        _ = (E_tot / ν ^ 2) * ((S.N (m - 1)) ^ (2 * α - 2) / (S.N m) ^ 2) := by rw [hpow_sub]
    have hwm := mul_le_mul_of_nonneg_left hdiff_en hwc_pos.le
    rw [hwc_Am] at hwm
    dsimp [V, μ] at hV_le ⊢
    linarith
  let g_int : ℝ → ℝ := fun σ => Real.exp (μ σ) * F_m
  have hg_cont : Continuous g_int := (Real.continuous_exp.comp hμ_cont).mul continuous_const
  let Z : ℝ → ℝ := fun τ => Real.exp (μ τ) * X τ m - ∫ σ in (0 : ℝ)..τ, g_int σ
  have hZ_deriv : ∀ τ ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Z d τ ∧ d ≤ 0 := by
    intro τ hτ
    have hcl_eq : X_prev_cl τ = X τ (m - 1) := by
      dsimp [X_prev_cl]; rw [clampIcc_eq_of_mem hτ]
    have hμ_d : HasDerivAt μ (ν * (S.N m) ^ 2 - (S.N (m - 1)) ^ α * X τ (m - 1)) τ := by
      have h1 : HasDerivAt (fun u => ν * (S.N m) ^ 2 * u) (ν * (S.N m) ^ 2) τ := by
        simpa using (hasDerivAt_id τ).const_mul (ν * (S.N m) ^ 2)
      have h2 : HasDerivAt (fun u => (S.N (m - 1)) ^ α * I_prev u)
          ((S.N (m - 1)) ^ α * X τ (m - 1)) τ := by
        rw [← hcl_eq]; exact (hI_deriv τ).const_mul ((S.N (m - 1)) ^ α)
      exact h1.sub h2
    have hexp_d := hμ_d.exp
    have hXm_d := hODE τ hτ m hm_mem
    have hprod_d := hexp_d.mul hXm_d
    have hint_d : HasDerivAt (fun u => ∫ σ in (0 : ℝ)..u, g_int σ) (g_int τ) τ :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 τ)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 τ))
        hg_cont.continuousAt
    refine ⟨_, hprod_d.sub hint_d, ?_⟩
    have hm_ne0 : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm1)
    unfold obukhovPhysicalRHS at hprod_d ⊢
    simp only [hm_ne0, ↓reduceIte]
    have hdrain_nn : 0 ≤ if m < K then (S.N m) ^ α * (X τ (m + 1)) ^ 2 else 0 := by
      split_ifs
      · exact mul_nonneg (Real.rpow_pos_of_pos (S.pos m) α).le (sq_nonneg _)
      · exact le_rfl
    have hfm_le := hf_m τ hτ
    have hexp_pos : 0 < Real.exp (μ τ) := Real.exp_pos _
    dsimp [g_int]
    have halg :
        Real.exp (μ τ) * (ν * (S.N m) ^ 2 - (S.N (m - 1)) ^ α * X τ (m - 1)) * X τ m +
          Real.exp (μ τ) *
            (-ν * (S.N m) ^ 2 * X τ m + (S.N (m - 1)) ^ α * X τ (m - 1) * X τ m -
              (if m < K then (S.N m) ^ α * (X τ (m + 1)) ^ 2 else 0) + f τ m) -
          Real.exp (μ τ) * F_m =
        Real.exp (μ τ) * (-(if m < K then (S.N m) ^ α * (X τ (m + 1)) ^ 2 else 0) +
          (f τ m - F_m)) := by ring
    rw [halg]
    nlinarith
  have hZ_anti : AntitoneOn Z (Set.Icc 0 T) := by
    have hcont : ContinuousOn Z (Set.Icc 0 T) := by
      intro τ hτ; rcases hZ_deriv τ hτ with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Z (interior (Set.Icc 0 T)) := by
      intro τ hτ; rcases hZ_deriv τ (interior_subset hτ) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro τ hτ; rcases hZ_deriv τ (interior_subset hτ) with ⟨d, hd, hd_le⟩
    rw [hd.deriv]; exact hd_le
  intro t ht
  have h0_T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hZ_le := hZ_anti h0_T ht ht.1
  have hZ0 : Z 0 = X 0 m := by simp [Z, hμ_zero]
  rw [hZ0] at hZ_le
  have hint_le :
      ∫ σ in (0 : ℝ)..t, g_int σ ≤ t * (Real.exp (μ t + A_m) * F_m) := by
    have hconst_int :
        ∫ _σ in (0 : ℝ)..t, (Real.exp (μ t + A_m) * F_m) = t * (Real.exp (μ t + A_m) * F_m) := by
      simp [sub_zero]; ring
    rw [← hconst_int]
    refine intervalIntegral.integral_mono_on ht.1 (hg_cont.intervalIntegrable 0 t)
      intervalIntegrable_const fun σ hσ => ?_
    have hσ_T : σ ∈ Set.Icc 0 T := ⟨hσ.1, le_trans hσ.2 ht.2⟩
    have hμ_le : μ σ ≤ μ t + A_m := by
      have hd := hμ_diff_bound hσ_T ht hσ.2
      have hnn : 0 ≤ (ν / 2) * (S.N m) ^ 2 * (t - σ) :=
        mul_nonneg (mul_nonneg (half_pos hν).le (sq_nonneg _)) (sub_nonneg.mpr hσ.2)
      linarith
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hμ_le) hFm
  have hexp_Xm : Real.exp (μ t) * X t m ≤ X 0 m + t * (Real.exp (μ t + A_m) * F_m) := by
    dsimp [Z] at hZ_le; linarith
  have hX0_le : X 0 m ≤ Real.sqrt (2 * E₀) := by
    have h1 := le_trans (le_abs_self (X 0 m)) (abs_mode_le_sqrt_two_mul_shellEnergy hmK (X 0))
    exact le_trans h1 (Real.sqrt_le_sqrt (by linarith))
  have hexp_Xm' :
      Real.exp (μ t) * X t m ≤ Real.sqrt (2 * E₀) + t * (Real.exp (μ t + A_m) * F_m) := by
    linarith
  have hmul_neg := mul_le_mul_of_nonneg_left hexp_Xm' (Real.exp_pos (-μ t)).le
  have hlhs : Real.exp (-μ t) * (Real.exp (μ t) * X t m) = X t m := by
    calc Real.exp (-μ t) * (Real.exp (μ t) * X t m)
        = (Real.exp (-μ t) * Real.exp (μ t)) * X t m := by ring
      _ = 1 * X t m := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = X t m := one_mul _
  have hrhs2 :
      Real.exp (-μ t) * (t * (Real.exp (μ t + A_m) * F_m)) = t * F_m * Real.exp A_m := by
    rw [Real.exp_add (μ t) A_m]
    calc Real.exp (-μ t) * (t * (Real.exp (μ t) * Real.exp A_m * F_m))
        = (Real.exp (-μ t) * Real.exp (μ t)) * (t * F_m * Real.exp A_m) := by ring
      _ = 1 * (t * F_m * Real.exp A_m) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = t * F_m * Real.exp A_m := one_mul _
  rw [hlhs, mul_add, hrhs2] at hmul_neg
  have hμ0_le : -μ t ≤ -(ν / 2) * (S.N m) ^ 2 * t + A_m := by
    have hd := hμ_diff_bound h0_T ht ht.1
    rw [hμ_zero, zero_sub, sub_zero] at hd
    exact hd
  have hterm1 :
      Real.exp (-μ t) * Real.sqrt (2 * E₀) ≤
        Real.sqrt (2 * E₀) * Real.exp (-(ν / 2) * (S.N m) ^ 2 * t + A_m) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hμ0_le) (Real.sqrt_nonneg _)
  have hterm2 : t * F_m * Real.exp A_m ≤ T * F_m * Real.exp A_m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hFm) (Real.exp_pos _).le
  linarith

/-- Two-sided Gevrey-`γ` decay in frequency (`|f_k(t)| ≤ M_f exp(-κ N_k^γ)` with `κ, γ > 0`) on
any `HasGeomInvSq S q` scale automatically implies uniform Besov `𝒞^σ` smoothness of `f` for every
`σ > 0`. -/
theorem gevrey_two_sided_implies_besov_smooth {S : ScaleSequence} {q T M_f κ γ : ℝ}
    (hq : HasGeomInvSq S q) (hMf : 0 ≤ M_f) (hκ : 0 < κ) (hγ : 0 < γ)
    (f : ℝ → ℕ → ℝ)
    (hf_gev : ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, |f t k| ≤ M_f * Real.exp (-κ * (S.N k) ^ γ)) :
    ∀ σ > (0 : ℝ), ∃ B_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ B_f := by
  intro σ hσ
  obtain ⟨M_cut, hM_cut⟩ :=
    exists_poly_mul_exp_neg_rpow_le_of_hasGeomInvSq hq σ hκ hγ zero_lt_one
  let B_f : ℝ := (S.N M_cut) ^ σ * M_f
  have hNM_ge1 : 1 ≤ (S.N M_cut) ^ σ := Real.one_le_rpow (S.one_le M_cut) hσ.le
  refine ⟨B_f, mul_nonneg (by linarith) hMf, fun t ht k => ?_⟩
  unfold shellBesovTerm
  rcases le_or_gt M_cut k with hge | hlt
  · have h1 := mul_le_mul_of_nonneg_left (hf_gev t ht k) (Real.rpow_pos_of_pos (S.pos k) σ).le
    have h2 : (S.N k) ^ σ * (M_f * Real.exp (-κ * (S.N k) ^ γ)) =
        M_f * ((S.N k) ^ σ * Real.exp (-κ * (S.N k) ^ γ)) := by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left (hM_cut k hge) hMf
    have h4 : M_f * 1 ≤ B_f := by dsimp [B_f]; nlinarith
    linarith
  · have hN_le : (S.N k) ^ σ ≤ (S.N M_cut) ^ σ :=
      Real.rpow_le_rpow (S.pos k).le (S.strictMono hlt).le hσ.le
    have hexp_le1 : Real.exp (-κ * (S.N k) ^ γ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 < (S.N k) ^ γ := Real.rpow_pos_of_pos (S.pos k) γ
      nlinarith
    have hf_le : |f t k| ≤ M_f := by
      have h1 := hf_gev t ht k
      have h2 := mul_le_mul_of_nonneg_left hexp_le1 hMf
      linarith
    dsimp [B_f]
    exact mul_le_mul hN_le hf_le (abs_nonneg _) (by linarith)

/-- Exact differentiated `[j, K]` tail kinetic energy along any `C¹` solution of the **full `K = ∞`**
physical Obukhov ODE (`1 ≤ j ≤ K`), retaining both the lower-boundary flux `N_{j-1}^α X_{j-1} X_j²`
and the top-shell truncation flux `-N_K^α X_K X_{K+1}²`. -/
theorem infiniteObukhov_shellTailEnergy_hasDerivAt (S : ScaleSequence) (ν α : ℝ)
    {j K : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (X f : ℝ → ℕ → ℝ) (t : ℝ)
    (hODE : ∀ k : ℕ,
      HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) :
    HasDerivAt (fun τ => shellTailEnergy j K (X τ))
      (-ν * (∑ k ∈ Finset.Ico j (K + 1), (S.N k) ^ 2 * (X t k) ^ 2) +
        (S.N (j - 1)) ^ α * X t (j - 1) * (X t j) ^ 2 -
        (S.N K) ^ α * X t K * (X t (K + 1)) ^ 2 +
        ∑ k ∈ Finset.Ico j (K + 1), X t k * f t k) t := by
  let f_mod : ℝ → ℕ → ℝ := fun τ k =>
    f τ k - (if k = K then (S.N K) ^ α * (X τ (K + 1)) ^ 2 else 0)
  have hODE_K : ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f_mod t) k) t := by
    intro k hk
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hRHS_eq : obukhovInfinitePhysicalRHS S ν α (X t) (f t) k =
        obukhovPhysicalRHS S ν α K (X t) (f_mod t) k := by
      unfold obukhovInfinitePhysicalRHS obukhovPhysicalRHS
      dsimp [f_mod]
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · have hnlt : ¬ (k < k) := Nat.lt_irrefl k
        simp only [hnlt, ↓reduceIte]; ring
      · have hne : k ≠ K := ne_of_lt hlt
        simp only [hlt, hne, ↓reduceIte]; ring
    rw [← hRHS_eq]; exact hODE k
  have hd := galerkinObukhov_shellTailEnergy_hasDerivAt S ν α hj1 hjK X f_mod t hODE_K
  convert hd using 1
  have hmem : K ∈ Finset.Ico j (K + 1) := Finset.mem_Ico.mpr ⟨hjK, Nat.lt_succ_self K⟩
  have hexp :
      (∑ k ∈ Finset.Ico j (K + 1), X t k * f_mod t k) =
        (∑ k ∈ Finset.Ico j (K + 1), X t k * f t k) -
          ∑ k ∈ Finset.Ico j (K + 1),
            (if k = K then X t k * ((S.N K) ^ α * (X t (K + 1)) ^ 2) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [f_mod]; split_ifs <;> ring
  rw [hexp, Finset.sum_ite_eq' (Finset.Ico j (K + 1)) K]
  simp only [hmem, ↓reduceIte]; ring

/-- **Two-Sided Arbitrary-Sign Instantaneous Gaussian-in-Frequency Smoothing**:
for **any** `C¹` `K = ∞` solution `X` (of arbitrary sign!) bounded in `𝒞^{α + 1}` on `[t / 2, t]`
(`t > 0`) with kinetic energy `HasInfiniteShellEnergyBound E₀ (X (t / 2))` and `f_k(τ) = 0` for
`k ≥ K_f` on `[t / 2, t]` (in particular when `f ≡ 0` or `f` is band-limited), high modes satisfy
the two-sided Gaussian-in-frequency bound `|X_k(t)| ≤ √(2 E₀) exp(-(ν t / 4) N_k²)` for all
`k ≥ k_*(t)`. -/
theorem general_arbitrary_sign_two_sided_gaussian_smoothing
    {S : ScaleSequence} {q ν α E₀ t B : ℝ} (hq : HasGeomInvSq S q)
    (hν : 0 < ν) (hα : 0 ≤ α) (hE₀ : 0 ≤ E₀) (ht : 0 < t) (hB : 0 ≤ B)
    (K_f : ℕ) (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ τ ∈ Set.Icc (t / 2) t, ∀ k : ℕ,
      HasDerivAt (fun u => X u k) (obukhovInfinitePhysicalRHS S ν α (X τ) (f τ) k) τ)
    (hf_high_zero : ∀ τ ∈ Set.Icc (t / 2) t, ∀ k ≥ K_f, f τ k = 0)
    (hE_half : HasInfiniteShellEnergyBound E₀ (X (t / 2)))
    (hX_besov : ∀ τ ∈ Set.Icc (t / 2) t, ∀ k : ℕ, shellBesovTerm S (α + 1) (X τ) k ≤ B) :
    ∃ k_star : ℕ, ∀ k ≥ k_star,
      |X t k| ≤ Real.sqrt (2 * E₀) * Real.exp (-(ν * t / 4) * (S.N k) ^ 2) := by
  obtain ⟨M_act, hM_act⟩ :=
    exists_scale_rpow_ge_of_hasGeomInvSq hq two_pos ((2 * B) / ν + 1)
  let k_star : ℕ := max 1 (max K_f M_act)
  refine ⟨k_star, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_left _ _) hj
  have hj_Kf : K_f ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hj
  have hj_M : M_act ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hj
  have hNj_sq : (2 * B) / ν + 1 ≤ (S.N j) ^ 2 := by
    have hr := hM_act j hj_M; rwa [Real.rpow_two] at hr
  have hB_le_νNj : B ≤ (ν / 2) * (S.N j) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hNj_sq (half_pos hν).le
    have hrw : (ν / 2) * ((2 * B) / ν + 1) = B + ν / 2 := by field_simp [hν.ne']
    rw [hrw] at hm; linarith
  have hX_α_bound : ∀ τ ∈ Set.Icc (t / 2) t, ∀ m : ℕ,
      (S.N m) ^ α * |X τ m| ≤ B ∧ |X τ m| ≤ B / S.N m := by
    intro τ hτ m
    have hb := hX_besov τ hτ m
    unfold shellBesovTerm at hb
    have hsplit : (S.N m) ^ (α + 1) = (S.N m) ^ α * S.N m := by
      rw [Real.rpow_add (S.pos m), Real.rpow_one]
    rw [hsplit] at hb
    have h1 : (S.N m) ^ α * |X τ m| ≤ B := by
      have hm1 : 1 ≤ S.N m := S.one_le m
      have hnn : 0 ≤ (S.N m) ^ α * |X τ m| :=
        mul_nonneg (Real.rpow_pos_of_pos (S.pos m) α).le (abs_nonneg _)
      nlinarith
    have h2 : |X τ m| ≤ B / S.N m := by
      rw [le_div_iff₀ (S.pos m)]
      have hm1 : 1 ≤ (S.N m) ^ α := Real.one_le_rpow (S.one_le m) hα
      have hnn : 0 ≤ S.N m * |X τ m| := mul_nonneg (S.pos m).le (abs_nonneg _)
      nlinarith
    exact ⟨h1, h2⟩
  let rate_j : ℝ := ν * (S.N j) ^ 2
  have hK_bound : ∀ K : ℕ, j ≤ K →
      Real.exp (rate_j * (t / 2)) * ((1 / 2 : ℝ) * (X t j) ^ 2) ≤
        E₀ + Real.exp (rate_j * (t / 2)) * (t / 2) * (B ^ 3 / (S.N (K + 1)) ^ 2) := by
    intro K hjK
    let err_K : ℝ := B ^ 3 / (S.N (K + 1)) ^ 2
    have herr_nn : 0 ≤ err_K := div_nonneg (pow_nonneg hB 3) (sq_nonneg _)
    let C_err : ℝ := Real.exp (rate_j * (t / 2)) * err_K
    let W : ℝ → ℝ := fun τ =>
      Real.exp (rate_j * (τ - t / 2)) * shellTailEnergy j K (X τ) - C_err * (τ - t / 2)
    have hW_deriv : ∀ τ ∈ Set.Icc (t / 2) t, ∃ d : ℝ, HasDerivAt W d τ ∧ d ≤ 0 := by
      intro τ hτ
      have hexp_d : HasDerivAt (fun u => Real.exp (rate_j * (u - t / 2)))
          (Real.exp (rate_j * (τ - t / 2)) * rate_j) τ := by
        have h1 : HasDerivAt (fun u => rate_j * (u - t / 2)) rate_j τ := by
          simpa using ((hasDerivAt_id τ).sub_const (t / 2)).const_mul rate_j
        exact h1.exp
      have htail_d := infiniteObukhov_shellTailEnergy_hasDerivAt S ν α hj1 hjK X f τ (hODE τ hτ)
      have hlin_d : HasDerivAt (fun u => C_err * (u - t / 2)) C_err τ := by
        simpa using ((hasDerivAt_id τ).sub_const (t / 2)).const_mul C_err
      refine ⟨_, (hexp_d.mul htail_d).sub hlin_d, ?_⟩
      have hf_sum_zero : ∑ k ∈ Finset.Ico j (K + 1), X τ k * f τ k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hf_high_zero τ hτ k (le_trans hj_Kf (Finset.mem_Ico.mp hk).1), mul_zero]
      have hlow_bdy :
          (S.N (j - 1)) ^ α * X τ (j - 1) * (X τ j) ^ 2 ≤
            (ν / 2) * (∑ k ∈ Finset.Ico j (K + 1), (S.N k) ^ 2 * (X τ k) ^ 2) := by
        have h1 : (S.N (j - 1)) ^ α * X τ (j - 1) ≤ (ν / 2) * (S.N j) ^ 2 := by
          have ha := (hX_α_bound τ hτ (j - 1)).1
          have hle_abs : (S.N (j - 1)) ^ α * X τ (j - 1) ≤ (S.N (j - 1)) ^ α * |X τ (j - 1)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_pos_of_pos (S.pos (j - 1)) α).le
          exact le_trans hle_abs (le_trans ha hB_le_νNj)
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (X τ j))
        have hj_mem : j ∈ Finset.Ico j (K + 1) :=
          Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hjK⟩
        have h3 : (S.N j) ^ 2 * (X τ j) ^ 2 ≤
            ∑ k ∈ Finset.Ico j (K + 1), (S.N k) ^ 2 * (X τ k) ^ 2 :=
          Finset.single_le_sum (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hj_mem
        nlinarith [hν]
      have hdiss_tail :
          rate_j * shellTailEnergy j K (X τ) ≤
            (ν / 2) * (∑ k ∈ Finset.Ico j (K + 1), (S.N k) ^ 2 * (X τ k) ^ 2) := by
        dsimp [rate_j]; unfold shellTailEnergy
        have hsum_le :
            (S.N j) ^ 2 * (∑ k ∈ Finset.Ico j (K + 1), (X τ k) ^ 2) ≤
              ∑ k ∈ Finset.Ico j (K + 1), (S.N k) ^ 2 * (X τ k) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          have hjk : j ≤ k := (Finset.mem_Ico.mp hk).1
          have hN_le : (S.N j) ^ 2 ≤ (S.N k) ^ 2 := by
            rcases eq_or_lt_of_le hjk with rfl | hlt
            · exact le_rfl
            · exact pow_le_pow_left₀ (S.pos j).le (S.strictMono hlt).le 2
          exact mul_le_mul_of_nonneg_right hN_le (sq_nonneg _)
        nlinarith [hν]
      have htop_bdy : -(S.N K) ^ α * X τ K * (X τ (K + 1)) ^ 2 ≤ err_K := by
        have hK1 := (hX_α_bound τ hτ K).1
        have hK2 := (hX_α_bound τ hτ (K + 1)).2
        have habs_top : |-(S.N K) ^ α * X τ K| ≤ B := by
          rw [neg_mul, abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos K) α)]
          exact hK1
        have hsq_K1 : (X τ (K + 1)) ^ 2 ≤ B ^ 2 / (S.N (K + 1)) ^ 2 := by
          have hs : |X τ (K + 1)| ^ 2 ≤ (B / S.N (K + 1)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hK2 2
          rw [sq_abs] at hs
          have hrw : (B / S.N (K + 1)) ^ 2 = B ^ 2 / (S.N (K + 1)) ^ 2 := by ring
          rwa [hrw] at hs
        have hle1 := le_trans (le_abs_self (-(S.N K) ^ α * X τ K)) habs_top
        have hm := mul_le_mul hle1 hsq_K1 (sq_nonneg _) hB
        have hrw2 : B * (B ^ 2 / (S.N (K + 1)) ^ 2) = err_K := by dsimp [err_K]; ring
        rwa [hrw2] at hm
      have htot_tail :
          -ν * (∑ k ∈ Finset.Ico j (K + 1), (S.N k) ^ 2 * (X τ k) ^ 2) +
            (S.N (j - 1)) ^ α * X τ (j - 1) * (X τ j) ^ 2 -
            (S.N K) ^ α * X τ K * (X τ (K + 1)) ^ 2 +
            ∑ k ∈ Finset.Ico j (K + 1), X τ k * f τ k ≤
          -rate_j * shellTailEnergy j K (X τ) + err_K := by linarith
      have hexp_pos : 0 < Real.exp (rate_j * (τ - t / 2)) := Real.exp_pos _
      have hexp_mono : Real.exp (rate_j * (τ - t / 2)) ≤ Real.exp (rate_j * (t / 2)) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by dsimp [rate_j]; positivity))
        linarith [hτ.2]
      have hm_exp := mul_le_mul_of_nonneg_left htot_tail hexp_pos.le
      have herr_exp : Real.exp (rate_j * (τ - t / 2)) * err_K ≤ C_err := by
        dsimp [C_err]; exact mul_le_mul_of_nonneg_right hexp_mono herr_nn
      linarith
    have hanti : AntitoneOn W (Set.Icc (t / 2) t) := by
      have hcont : ContinuousOn W (Set.Icc (t / 2) t) := by
        intro τ hτ; rcases hW_deriv τ hτ with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ W (interior (Set.Icc (t / 2) t)) := by
        intro τ hτ; rcases hW_deriv τ (interior_subset hτ) with ⟨d, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc (t / 2) t) hcont hdiff ?_
      intro τ hτ; rcases hW_deriv τ (interior_subset hτ) with ⟨d, hd, hd_le⟩
      rw [hd.deriv]; exact hd_le
    have hhalf_mem : t / 2 ∈ Set.Icc (t / 2) t := ⟨le_rfl, by linarith⟩
    have ht_mem : t ∈ Set.Icc (t / 2) t := ⟨by linarith, le_rfl⟩
    have hW_le := hanti hhalf_mem ht_mem (by linarith)
    dsimp [W, C_err, err_K] at hW_le
    have hsub_t : t - t / 2 = t / 2 := by ring
    rw [sub_self, mul_zero, Real.exp_zero, one_mul, mul_zero, sub_zero, hsub_t] at hW_le
    have htail_half_le : shellTailEnergy j K (X (t / 2)) ≤ E₀ := by
      have hle_en : shellTailEnergy j K (X (t / 2)) ≤ shellEnergy K (X (t / 2)) := by
        unfold shellTailEnergy shellEnergy
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun _ _ _ => sq_nonneg _)
      exact le_trans hle_en (hE_half K)
    have hsingle_t : ((1 / 2 : ℝ) * (X t j) ^ 2) ≤ shellTailEnergy j K (X t) := by
      unfold shellTailEnergy
      have hj_mem : j ∈ Finset.Ico j (K + 1) :=
        Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hjK⟩
      have hs := Finset.single_le_sum (f := fun k => (X t k) ^ 2) (fun k _ => sq_nonneg (X t k)) hj_mem
      linarith
    have hm_single := mul_le_mul_of_nonneg_left hsingle_t (Real.exp_pos (rate_j * (t / 2))).le
    linarith
  rcases hq with ⟨hq0, hq1, hq_inv⟩
  have hlim_zero :
      Tendsto (fun n : ℕ =>
        E₀ + Real.exp (rate_j * (t / 2)) * (t / 2) * B ^ 3 * q ^ (j + n + 1))
        atTop (𝓝 E₀) := by
    have hpow0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have hshift : Tendsto (fun n : ℕ => q ^ (j + n + 1)) atTop (𝓝 0) := by
      have h1 := hpow0.const_mul (q ^ (j + 1))
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [← pow_add]
      congr 1; omega
    have hmul := hshift.const_mul (Real.exp (rate_j * (t / 2)) * (t / 2) * B ^ 3)
    rw [mul_zero] at hmul
    simpa using hmul.const_add E₀
  have hconst_le : Real.exp (rate_j * (t / 2)) * ((1 / 2 : ℝ) * (X t j) ^ 2) ≤ E₀ := by
    refine ge_of_tendsto hlim_zero (Filter.Eventually.of_forall fun n => ?_)
    have h1 := hK_bound (j + n) (Nat.le_add_right j n)
    have h2 : B ^ 3 / (S.N (j + n + 1)) ^ 2 ≤ B ^ 3 * q ^ (j + n + 1) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hq_inv (j + n + 1)) (pow_nonneg hB 3)
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg (Real.exp_pos (rate_j * (t / 2))).le (half_pos ht).le)
    linarith
  have hsq_le : (X t j) ^ 2 ≤ (Real.sqrt (2 * E₀) * Real.exp (-(ν * t / 4) * (S.N j) ^ 2)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hconst_le (Real.exp_pos (-(rate_j * (t / 2)))).le
    have hl :
        Real.exp (-(rate_j * (t / 2))) *
          (Real.exp (rate_j * (t / 2)) * ((1 / 2 : ℝ) * (X t j) ^ 2)) =
        ((1 / 2 : ℝ) * (X t j) ^ 2) := by
      calc Real.exp (-(rate_j * (t / 2))) *
            (Real.exp (rate_j * (t / 2)) * ((1 / 2 : ℝ) * (X t j) ^ 2))
          = (Real.exp (-(rate_j * (t / 2))) * Real.exp (rate_j * (t / 2))) *
              ((1 / 2 : ℝ) * (X t j) ^ 2) := by ring
        _ = 1 * ((1 / 2 : ℝ) * (X t j) ^ 2) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ = ((1 / 2 : ℝ) * (X t j) ^ 2) := one_mul _
    rw [hl] at hm
    have hrhs_sq :
        (Real.sqrt (2 * E₀) * Real.exp (-(ν * t / 4) * (S.N j) ^ 2)) ^ 2 =
          2 * Real.exp (-(rate_j * (t / 2))) * E₀ := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      dsimp [rate_j]
      have hexp_eq : (2 : ℝ) * (-(ν * t / 4) * (S.N j) ^ 2) = -(ν * (S.N j) ^ 2 * (t / 2)) := by
        ring
      rw [hexp_eq]; ring
    rw [hrhs_sq]; linarith
  have hrhs_nn : 0 ≤ Real.sqrt (2 * E₀) * Real.exp (-(ν * t / 4) * (S.N j) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq_le

/-- **Unified General-Scale Subcritical-Duhamel Global `[0, ∞)` Existence, Uniqueness, and `𝒞^∞`
Regularity (Arbitrary-Sign Data)**:
on any `HasGeomInvSq S q` scale where `(S.N (m - 1))^{2α - 2} / (S.N m)^2 ≤ C_adv (S.N m)^θ`
with **`θ < 2`**, combining the cutoff-uniform `[0, δ₀]` Sobolev bound (`s = α + 2`) with the
arbitrary-sign positive-part Duhamel bound on `[δ₀, T]` establishes global `[0, ∞)` existence,
uniqueness, and `𝒞^∞` regularity for arbitrary-sign `X₀ ∈ 𝒞^∞ ∩ ℓ²` and any continuous locally
`𝒞^∞` force satisfying `f_m(t) ≤ M_g(T) exp(-κ_T (S.N m)^γ)` (`γ > max 0 θ`) for high shells
`m ≥ K_f(T)` (covering Gevrey-`γ`, real-analytic, band-limited, high-shell-nonpositive `𝒞^∞`, and
`f ≡ 0`). -/
theorem general_infinite_shell_global_unique_smooth_solution_of_subcritical_duhamel
    {S : ScaleSequence} {q ν α E₀ θ C_adv : ℝ}
    (hq : HasGeomInvSq S q) (hν : 0 < ν) (hα : 0 < α) (hE₀ : 0 ≤ E₀)
    (hθ2 : θ < 2) (hC_adv : 0 < C_adv)
    (hscale_adv : ∀ m : ℕ, 1 ≤ m →
      (S.N (m - 1)) ^ (2 * α - 2) / (S.N m) ^ 2 ≤ C_adv * (S.N m) ^ θ)
    (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth S X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_loc_smooth : ∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ M_f)
    (hf_upper : ∀ T > (0 : ℝ), ∃ (K_f : ℕ) (M_g κ γ : ℝ),
      0 ≤ M_g ∧ 0 < κ ∧ 0 < γ ∧ θ < γ ∧
        ∀ t ∈ Set.Icc 0 T, ∀ m ≥ K_f, f t m ≤ M_g * Real.exp (-κ * (S.N m) ^ γ)) :
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X t) k ≤ B_σ) ∧
      (∀ T > (0 : ℝ), ∃ E_T ≥ E₀, ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_T (X t)) ∧
      ((∀ t ≥ (0 : ℝ), ∀ k : ℕ, f t k = 0) →
        ∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
      (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
        (∀ k : ℕ, Y 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
        (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k) := by
  refine general_infinite_shell_global_unique_smooth_solution_of_activation
    hq hν hα hE₀ X₀ f hX₀_smooth hX₀_en hf_cont hf_loc_smooth ?_
  intro T hT F_en hFen hf_en_all
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq.2.1
  let s₀ : ℝ := α + 2
  have hs₀_pos : 0 < s₀ := by dsimp [s₀]; positivity
  have hαs₀ : α ≤ s₀ := by dsimp [s₀]; linarith
  obtain ⟨B_init, hB_init_nn, hB_init⟩ := hX₀_smooth (s₀ + 1) (by positivity)
  obtain ⟨B_f_loc, hBf_loc_nn, hBf_loc⟩ := hf_loc_smooth T hT (s₀ + 1) (by positivity)
  let H₀ : ℝ := B_init ^ 2 / (2 * (1 - q))
  have hH₀_nn : 0 ≤ H₀ := div_nonneg (sq_nonneg _) (by positivity)
  let R_s : ℝ := B_f_loc ^ 2 / (2 * (1 - q))
  have hRs_nn : 0 ≤ R_s := div_nonneg (sq_nonneg _) (by positivity)
  let δ₀ : ℝ := min T (1 / (2 * (3 + R_s) * (H₀ + 1)))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min hT (div_pos zero_lt_one (mul_pos (mul_pos two_pos (by linarith)) (by linarith)))
  -- Cutoff M₀ for short-time [0, δ₀] via Sobolev s₀ = α + 2
  obtain ⟨M₀, hM₀⟩ :=
    exists_scale_rpow_ge_of_hasGeomInvSq hq two_pos ((4 * Real.sqrt (H₀ + 1)) / ν + 1)
  -- Cutoffs M₁..M₄ for [δ₀, T] via positive-part Duhamel
  obtain ⟨K_f, M_g, κ, γ, hMg_nn, hκ_pos, hγ_pos, hθγ, hf_up⟩ := hf_upper T hT
  let E_tot : ℝ := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
  have hEtot_nn : 0 ≤ E_tot :=
    add_nonneg hE₀ (mul_nonneg (div_nonneg hT.le (mul_nonneg hν.le (sq_nonneg _))) hFen)
  let C_A : ℝ := (E_tot / ν ^ 2) * C_adv
  have hCA_nn : 0 ≤ C_A := mul_nonneg (div_nonneg hEtot_nn (sq_nonneg _)) hC_adv.le
  obtain ⟨M₁, hM₁⟩ :=
    exists_scale_rpow_ge_of_hasGeomInvSq hq (sub_pos.mpr hθ2) ((4 * C_A) / (ν * δ₀) + 1)
  obtain ⟨M₂, hM₂⟩ :=
    exists_poly_mul_exp_neg_rpow_le_of_hasGeomInvSq hq α
      (by positivity : 0 < ν * δ₀ / 4) two_pos
      (div_pos (by positivity : 0 < ν / 4) (by positivity : 0 < Real.sqrt (2 * E₀) + 1))
  obtain ⟨M₃, hM₃⟩ :=
    exists_scale_rpow_ge_of_hasGeomInvSq hq (sub_pos.mpr hθγ) ((2 * C_A) / κ + 1)
  obtain ⟨M₄, hM₄⟩ :=
    exists_poly_mul_exp_neg_rpow_le_of_hasGeomInvSq hq α
      (half_pos hκ_pos) hγ_pos
      (div_pos (by positivity : 0 < ν / 4) (by positivity : 0 < T * M_g + 1))
  let M_cut : ℕ := max 1 (max (max M₀ K_f) (max (max M₁ M₂) (max M₃ M₄)))
  refine ⟨M_cut, fun K X hX0 _hX_en hX_deriv t ht m hm_cut hmK => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm_cut
  have htail_rest : max (max M₀ K_f) (max (max M₁ M₂) (max M₃ M₄)) ≤ m :=
    le_trans (le_max_right 1 _) hm_cut
  have hm_M0 : M₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) htail_rest
  have hm_Kf : K_f ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) htail_rest
  have h1234 : max (max M₁ M₂) (max M₃ M₄) ≤ m := le_trans (le_max_right _ _) htail_rest
  have hm_M1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1234
  have hm_M2 : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h1234
  have hm_M3 : M₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1234
  have hm_M4 : M₄ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1234
  have hNm1_sq_ge1 : 1 ≤ (S.N (m + 1)) ^ 2 := by
    have h1 := S.one_le (m + 1); nlinarith
  rcases le_or_gt t δ₀ with ht_short | ht_long
  · -- Short-time window [0, δ₀]: local Sobolev H^{α+2} bound
    have hH0_K : shellSobolevEnergy S s₀ K (X 0) ≤ H₀ := by
      have heq : shellSobolevEnergy S s₀ K (X 0) = shellSobolevEnergy S s₀ K X₀ := by
        unfold shellSobolevEnergy; congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hX0 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [heq]
      exact general_shellSobolevEnergy_le_of_besov_succ hq s₀ hB_init_nn X₀ hB_init K
    have hf_sob_K : ∀ τ ∈ Set.Icc 0 T, shellSobolevEnergy S s₀ K (f τ) ≤ R_s := fun τ hτ =>
      general_shellSobolevEnergy_le_of_besov_succ hq s₀ hBf_loc_nn (f τ) (hBf_loc τ hτ) K
    have hsob_t := galerkin_local_uniform_sobolev_bound S hν.le hα hαs₀ hT.le hH₀_nn hRs_nn
      K X f hX_deriv hH0_K hf_sob_K t ⟨ht.1, ht_short⟩
    have hbes_m := shellBesovTerm_le_sqrt_two_mul_shellSobolevEnergy S s₀ hmK (X t)
    have hsqrt_le : Real.sqrt (2 * shellSobolevEnergy S s₀ K (X t)) ≤
        2 * Real.sqrt (H₀ + 1) := by
      have h1 : 2 * shellSobolevEnergy S s₀ K (X t) ≤ (2 * Real.sqrt (H₀ + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      exact le_trans (Real.sqrt_le_sqrt h1) (Real.sqrt_sq (by positivity)).le
    have hbes_bound : (S.N m) ^ (α + 2) * |X t m| ≤ 2 * Real.sqrt (H₀ + 1) :=
      le_trans hbes_m hsqrt_le
    have hsplit : (S.N m) ^ (α + 2) = (S.N m) ^ α * (S.N m) ^ 2 := by
      rw [Real.rpow_add (S.pos m), Real.rpow_two]
    rw [hsplit] at hbes_bound
    have hNm_sq_ge : (4 * Real.sqrt (H₀ + 1)) / ν + 1 ≤ (S.N m) ^ 2 := by
      have hr := hM₀ m hm_M0; rwa [Real.rpow_two] at hr
    have hdiv_le : (2 * Real.sqrt (H₀ + 1)) / (S.N m) ^ 2 ≤ ν / 2 := by
      rw [div_le_iff₀ (pow_pos (S.pos m) 2)]
      have hm := mul_le_mul_of_nonneg_left hNm_sq_ge (half_pos hν).le
      have hrw : (ν / 2) * ((4 * Real.sqrt (H₀ + 1)) / ν + 1) = 2 * Real.sqrt (H₀ + 1) + ν / 2 := by
        field_simp [hν.ne']; ring
      rw [hrw] at hm; linarith
    have hα_abs : (S.N m) ^ α * |X t m| ≤ ν / 2 := by
      have h1 : (S.N m) ^ α * |X t m| ≤ (2 * Real.sqrt (H₀ + 1)) / (S.N m) ^ 2 := by
        rw [le_div_iff₀ (pow_pos (S.pos m) 2)]
        linarith
      exact le_trans h1 hdiv_le
    calc (S.N m) ^ α * X t m
        ≤ (S.N m) ^ α * |X t m| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_pos_of_pos (S.pos m) α).le
      _ ≤ ν / 2 := hα_abs
      _ ≤ (ν / 2) * (S.N (m + 1)) ^ 2 := by nlinarith
  · -- Post-transient window [δ₀, T]: positive-part Duhamel + Gevrey/band forcing decay
    have hE0_K : shellEnergy K (X 0) ≤ E₀ := by
      have heq : shellEnergy K (X 0) = shellEnergy K X₀ := by
        unfold shellEnergy; congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hX0 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [heq]; exact hX₀_en K
    let F_m : ℝ := M_g * Real.exp (-κ * (S.N m) ^ γ)
    have hFm_nn : 0 ≤ F_m := mul_nonneg hMg_nn (Real.exp_pos _).le
    have hduhamel := galerkin_positive_part_duhamel_bound S hν hα hE₀ hFen hT.le
      K X f hX_deriv hE0_K (hf_en_all K) hm1 hmK hFm_nn
      (fun τ hτ => hf_up τ hτ m hm_Kf) t ht
    let A_m : ℝ := (E_tot / ν ^ 2) * ((S.N (m - 1)) ^ (2 * α - 2) / (S.N m) ^ 2)
    change X t m ≤ Real.sqrt (2 * E₀) * Real.exp (-(ν / 2) * (S.N m) ^ 2 * t + A_m) +
      T * F_m * Real.exp A_m at hduhamel
    have hAm_le : A_m ≤ C_A * (S.N m) ^ θ := by
      dsimp [A_m, C_A]
      have hs := hscale_adv m hm1
      have hm := mul_le_mul_of_nonneg_left hs (div_nonneg hEtot_nn (sq_nonneg ν))
      linarith
    -- Bound Term 1 on t ≥ δ₀
    have hAm_le_diss : A_m ≤ (ν * δ₀ / 4) * (S.N m) ^ 2 := by
      have hr := hM₁ m hm_M1
      have hm_r := mul_le_mul_of_nonneg_left hr
        (mul_nonneg (by positivity : 0 ≤ ν * δ₀ / 4) (Real.rpow_pos_of_pos (S.pos m) θ).le)
      have hrhs_eq :
          (ν * δ₀ / 4) * (S.N m) ^ θ * (S.N m) ^ (2 - θ) = (ν * δ₀ / 4) * (S.N m) ^ 2 := by
        rw [mul_assoc, ← Real.rpow_add (S.pos m)]
        have : θ + (2 - θ) = 2 := by ring
        rw [this, Real.rpow_two]
      rw [hrhs_eq] at hm_r
      have hlhs_ge : C_A * (S.N m) ^ θ ≤
          (ν * δ₀ / 4) * (S.N m) ^ θ * ((4 * C_A) / (ν * δ₀) + 1) := by
        have hw : (ν * δ₀ / 4) * ((4 * C_A) / (ν * δ₀) + 1) = C_A + ν * δ₀ / 4 := by
          field_simp [hν.ne', hδ₀_pos.ne']
        calc C_A * (S.N m) ^ θ
            ≤ (C_A + ν * δ₀ / 4) * (S.N m) ^ θ :=
              mul_le_mul_of_nonneg_right (by linarith [mul_pos hν hδ₀_pos])
                (Real.rpow_pos_of_pos (S.pos m) θ).le
          _ = (ν * δ₀ / 4) * ((4 * C_A) / (ν * δ₀) + 1) * (S.N m) ^ θ := by rw [hw]
          _ = (ν * δ₀ / 4) * (S.N m) ^ θ * ((4 * C_A) / (ν * δ₀) + 1) := by ring
      exact le_trans hAm_le (le_trans hlhs_ge hm_r)
    have hexp1_le :
        -(ν / 2) * (S.N m) ^ 2 * t + A_m ≤ -(ν * δ₀ / 4) * (S.N m) ^ 2 := by
      have ht_ge : (ν / 2) * (S.N m) ^ 2 * δ₀ ≤ (ν / 2) * (S.N m) ^ 2 * t :=
        mul_le_mul_of_nonneg_left ht_long.le (by positivity)
      linarith
    have hterm1 :
        (S.N m) ^ α * (Real.sqrt (2 * E₀) * Real.exp (-(ν / 2) * (S.N m) ^ 2 * t + A_m)) ≤
          ν / 4 := by
      have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1_le)
        (mul_nonneg (Real.rpow_pos_of_pos (S.pos m) α).le (Real.sqrt_nonneg (2 * E₀)))
      have h2 :
          (S.N m) ^ α * Real.sqrt (2 * E₀) * Real.exp (-(ν * δ₀ / 4) * (S.N m) ^ 2) =
            Real.sqrt (2 * E₀) *
              ((S.N m) ^ α * Real.exp (-(ν * δ₀ / 4) * (S.N m) ^ (2 : ℝ))) := by
        rw [Real.rpow_two]; ring
      have h3 := mul_le_mul_of_nonneg_left (hM₂ m hm_M2) (Real.sqrt_nonneg (2 * E₀))
      have h4 : Real.sqrt (2 * E₀) * ((ν / 4) / (Real.sqrt (2 * E₀) + 1)) ≤ ν / 4 := by
        have hden : 0 < Real.sqrt (2 * E₀) + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith [Real.sqrt_nonneg (2 * E₀)]
      linarith
    -- Bound Term 2
    have hAm_le_gev : A_m ≤ (κ / 2) * (S.N m) ^ γ := by
      have hr := hM₃ m hm_M3
      have hm_r := mul_le_mul_of_nonneg_left hr
        (mul_nonneg (half_pos hκ_pos).le (Real.rpow_pos_of_pos (S.pos m) θ).le)
      have hrhs_eq :
          (κ / 2) * (S.N m) ^ θ * (S.N m) ^ (γ - θ) = (κ / 2) * (S.N m) ^ γ := by
        rw [mul_assoc, ← Real.rpow_add (S.pos m)]
        have : θ + (γ - θ) = γ := by ring
        rw [this]
      rw [hrhs_eq] at hm_r
      have hlhs_ge : C_A * (S.N m) ^ θ ≤
          (κ / 2) * (S.N m) ^ θ * ((2 * C_A) / κ + 1) := by
        have hw : (κ / 2) * ((2 * C_A) / κ + 1) = C_A + κ / 2 := by
          field_simp [hκ_pos.ne']
        calc C_A * (S.N m) ^ θ
            ≤ (C_A + κ / 2) * (S.N m) ^ θ :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos (S.pos m) θ).le
          _ = (κ / 2) * ((2 * C_A) / κ + 1) * (S.N m) ^ θ := by rw [hw]
          _ = (κ / 2) * (S.N m) ^ θ * ((2 * C_A) / κ + 1) := by ring
      exact le_trans hAm_le (le_trans hlhs_ge hm_r)
    have hterm2 : (S.N m) ^ α * (T * F_m * Real.exp A_m) ≤ ν / 4 := by
      have hrw_Fm : T * F_m * Real.exp A_m =
          (T * M_g) * Real.exp (-κ * (S.N m) ^ γ + A_m) := by
        dsimp [F_m]
        rw [Real.exp_add]
        ring
      have hexp2_le : -κ * (S.N m) ^ γ + A_m ≤ -(κ / 2) * (S.N m) ^ γ := by linarith
      calc (S.N m) ^ α * (T * F_m * Real.exp A_m)
          = ((S.N m) ^ α * (T * M_g)) * Real.exp (-κ * (S.N m) ^ γ + A_m) := by
            rw [hrw_Fm]; ring
        _ ≤ ((S.N m) ^ α * (T * M_g)) * Real.exp (-(κ / 2) * (S.N m) ^ γ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp2_le)
              (mul_nonneg (Real.rpow_pos_of_pos (S.pos m) α).le (mul_nonneg hT.le hMg_nn))
        _ = (T * M_g) * ((S.N m) ^ α * Real.exp (-(κ / 2) * (S.N m) ^ γ)) := by ring
        _ ≤ (T * M_g) * ((ν / 4) / (T * M_g + 1)) :=
            mul_le_mul_of_nonneg_left (hM₄ m hm_M4) (mul_nonneg hT.le hMg_nn)
        _ ≤ ν / 4 := by
            have hden : 0 < T * M_g + 1 := by positivity
            rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith
    have hm_duh := mul_le_mul_of_nonneg_left hduhamel (Real.rpow_pos_of_pos (S.pos m) α).le
    rw [mul_add] at hm_duh
    have hquarter_sum : ν / 4 + ν / 4 ≤ ν / 2 := by ring_nf; exact le_rfl
    have hsum_half : (S.N m) ^ α * X t m ≤ ν / 2 :=
      le_trans hm_duh (le_trans (add_le_add hterm1 hterm2) hquarter_sum)
    calc (S.N m) ^ α * X t m
        ≤ ν / 2 := hsum_half
      _ = (ν / 2) * 1 := (mul_one _).symm
      _ ≤ (ν / 2) * (S.N (m + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hNm1_sq_ge1 (half_pos hν).le

/-! ## Section 5: Main `K = ∞` global regularity theorems on standard dyadic (`N_k = λ^k`, `0 < α < 3`) and double-exponential (`N_k = N₀^(b^k)`, `0 < α < 2 b + 1`) scales -/

/-- Exact scale-advection ratio bound on `dyadicScale lam hlam` (`N_m = λ^m`, `λ > 1`):
`(λ^{m-1})^{2α - 2} / (λ^m)^2 = λ^{-(2α - 2)} (λ^m)^{2α - 4}` for every `m ≥ 1`. -/
theorem dyadicScale_advection_ratio_eq {lam : ℝ} (hlam : 1 < lam) (α : ℝ)
    {m : ℕ} (hm1 : 1 ≤ m) :
    ((dyadicScale lam hlam).N (m - 1)) ^ (2 * α - 2) / ((dyadicScale lam hlam).N m) ^ 2 =
      lam ^ (-(2 * α - 2)) * ((dyadicScale lam hlam).N m) ^ (2 * α - 4) := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  change (lam ^ (m - 1)) ^ (2 * α - 2) / (lam ^ m) ^ 2 =
    lam ^ (-(2 * α - 2)) * (lam ^ m) ^ (2 * α - 4)
  rw [← Real.rpow_natCast lam (m - 1), ← Real.rpow_natCast lam m,
    ← Real.rpow_natCast (lam ^ (m : ℝ)) 2,
    ← Real.rpow_mul hlam_pos.le, ← Real.rpow_mul hlam_pos.le, ← Real.rpow_mul hlam_pos.le,
    ← Real.rpow_sub hlam_pos, ← Real.rpow_add hlam_pos]
  congr 1
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [Nat.cast_sub hm1]
  rw [hm_cast]; push_cast; ring

/-- Exact scale-advection ratio identity on `doubleExpScale N₀ b hN₀ hb` (`N_m = N₀^(b^m)`):
`N_{m-1}^{2α - 2} / N_m^2 = N_m^{(2α - 2) / b - 2}` for every `m ≥ 1`. -/
theorem doubleExpScale_advection_ratio_eq {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (α : ℝ)
    {m : ℕ} (hm1 : 1 ≤ m) :
    ((doubleExpScale N₀ b hN₀ hb).N (m - 1)) ^ (2 * α - 2) /
      ((doubleExpScale N₀ b hN₀ hb).N m) ^ 2 =
    ((doubleExpScale N₀ b hN₀ hb).N m) ^ ((2 * α - 2) / b - 2) := by
  rw [doubleExpScale_prev_rpow_eq hN₀ hb (2 * α - 2) hm1,
    ← Real.rpow_natCast ((doubleExpScale N₀ b hN₀ hb).N m) 2,
    ← Real.rpow_sub ((doubleExpScale N₀ b hN₀ hb).pos m)]
  push_cast; rfl

/-- **Sub-Cubic (`0 < α < 3`) `K = ∞` Global Regularity on Standard Dyadic Scales (`N_k = λ^k`,
Arbitrary-Sign Data, Gevrey / Real-Analytic / Band-Limited / High-Shell-Nonpositive `𝒞^∞` Forcing)**:
directly on the classical Obukhov sequence `N_k = λ^k` (`λ > 1`) of Palasek (`arXiv:2605.13827v1`
§1.1 & Figure 1 Footnote `*`), proves global `[0, ∞)` existence, uniqueness, and `𝒞^∞` regularity
across all `0 < α < 3` (covering the full 3D-motivated parameter range `α ∈ [1, 5 / 2]`) for
arbitrary-sign `X₀ ∈ 𝒞^∞ ∩ ℓ²` and any continuous locally `𝒞^∞` force satisfying
`f_m(t) ≤ M_g(T) exp(-κ_T (λ^m)^γ)` (`γ > max 0 (2 α - 4)`) for `m ≥ K_f(T)` — including:
- real-analytic-in-frequency forcing (`γ = 1`, `|f_k(t)| ≤ M_f(T) e^{-κ_T λ^k}`) for `0 < α < 5 / 2`;
- super-analytic Gevrey forcing (`γ > 1`, e.g. Gaussian `γ = 2`) for all `0 < α < 3`;
- all band-limited, finite-mode, or eventually-nonpositive `𝒞^∞` forces (`f_k(t) ≤ 0` for `k ≥ K_f`),
  and unforced dynamics `f ≡ 0`. -/
theorem dyadic_infinite_shell_global_unique_smooth_solution_of_sub3_gevrey_or_band_forcing
    {lam ν α E₀ : ℝ} (hlam : 1 < lam) (hν : 0 < ν) (hα : 0 < α) (hα3 : α < 3) (hE₀ : 0 ≤ E₀)
    (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth (dyadicScale lam hlam) X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_loc_smooth : ∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm (dyadicScale lam hlam) σ (f t) k ≤ M_f)
    (hf_upper : ∀ T > (0 : ℝ), ∃ (K_f : ℕ) (M_g κ γ : ℝ),
      0 ≤ M_g ∧ 0 < κ ∧ 0 < γ ∧ 2 * α - 4 < γ ∧
        ∀ t ∈ Set.Icc 0 T, ∀ m ≥ K_f,
          f t m ≤ M_g * Real.exp (-κ * ((dyadicScale lam hlam).N m) ^ γ)) :
    let S := dyadicScale lam hlam
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X t) k ≤ B_σ) ∧
      (∀ T > (0 : ℝ), ∃ E_T ≥ E₀, ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_T (X t)) ∧
      ((∀ t ≥ (0 : ℝ), ∀ k : ℕ, f t k = 0) →
        ∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
      (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
        (∀ k : ℕ, Y 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
        (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k) := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  exact general_infinite_shell_global_unique_smooth_solution_of_subcritical_duhamel
    (dyadicScale_hasGeomInvSq hlam) hν hα hE₀ (by linarith : 2 * α - 4 < 2)
    (Real.rpow_pos_of_pos hlam_pos (-(2 * α - 2)))
    (fun m hm1 => (dyadicScale_advection_ratio_eq hlam α hm1).le)
    X₀ f hX₀_smooth hX₀_en hf_cont hf_loc_smooth hf_upper

/-- **Real-Analytic-Forcing Resolution on Standard Dyadic Scales (`N_k = λ^k`, `0 < α < 5 / 2`)**:
for any continuous force satisfying `|f_k(t)| ≤ M_f(T) exp(-κ_T λ^k)` (`κ_T > 0`, Fourier-real-analytic
forcing) and arbitrary-sign `X₀ ∈ 𝒞^∞ ∩ ℓ²`, the `K = ∞` viscous Obukhov ODE on `N_k = λ^k` admits
a unique global `[0, ∞)` `𝒞^∞` solution across all `0 < α < 5 / 2`. -/
theorem dyadic_real_analytic_forcing_global_unique_smooth_solution_of_alpha_lt_five_halves
    {lam ν α E₀ : ℝ} (hlam : 1 < lam) (hν : 0 < ν) (hα : 0 < α) (hα52 : α < 5 / 2)
    (hE₀ : 0 ≤ E₀) (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth (dyadicScale lam hlam) X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_analytic : ∀ T > (0 : ℝ), ∃ (M_f κ : ℝ), 0 ≤ M_f ∧ 0 < κ ∧
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, |f t k| ≤ M_f * Real.exp (-κ * lam ^ k)) :
    let S := dyadicScale lam hlam
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X t) k ≤ B_σ) ∧
      (∀ T > (0 : ℝ), ∃ E_T ≥ E₀, ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_T (X t)) ∧
      (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
        (∀ k : ℕ, Y 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
        (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k) := by
  have hf_gev1 : ∀ T > (0 : ℝ), ∃ (M_f κ : ℝ), 0 ≤ M_f ∧ 0 < κ ∧
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
        |f t k| ≤ M_f * Real.exp (-κ * ((dyadicScale lam hlam).N k) ^ (1 : ℝ)) := by
    intro T hT
    obtain ⟨M_f, κ, hMf, hκ, hfa⟩ := hf_analytic T hT
    refine ⟨M_f, κ, hMf, hκ, fun t ht k => ?_⟩
    rw [Real.rpow_one]; exact hfa t ht k
  have hf_loc : ∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm (dyadicScale lam hlam) σ (f t) k ≤ B_f := by
    intro T hT
    obtain ⟨M_f, κ, hMf, hκ, hfg⟩ := hf_gev1 T hT
    exact gevrey_two_sided_implies_besov_smooth (dyadicScale_hasGeomInvSq hlam) hMf hκ zero_lt_one
      f hfg
  rcases dyadic_infinite_shell_global_unique_smooth_solution_of_sub3_gevrey_or_band_forcing
      hlam hν hα (by linarith) hE₀ X₀ f hX₀_smooth hX₀_en hf_cont hf_loc
      (fun T hT => by
        obtain ⟨M_f, κ, hMf, hκ, hfg⟩ := hf_gev1 T hT
        exact ⟨0, M_f, κ, 1, hMf, hκ, zero_lt_one, by linarith,
          fun t ht m _ => le_trans (le_abs_self _) (hfg t ht m)⟩) with
    ⟨X, h0, hc, hode, hsm, hbes, hen, _, huniq⟩
  exact ⟨X, h0, hc, hode, hsm, hbes, hen, huniq⟩

/-- **Unforced & Band-Limited Arbitrary-Sign Global `[0, ∞)` Regularity and Instantaneous Two-Sided
Gaussian Smoothing on Standard Dyadic Scales (`N_k = λ^k`, `0 < α < 3`)**:
proves global `[0, ∞)` existence, uniqueness, `𝒞^∞` regularity, and instantaneous two-sided
Gaussian-in-frequency decay `|X_k(t)| ≤ √(2 E_T) exp(-(ν t / 4) λ^{2k})` (`t > 0`, with `E_T = E₀`
when `f ≡ 0`) across all `0 < α < 3` on `N_k = λ^k` for arbitrary-sign `X₀ ∈ 𝒞^∞ ∩ ℓ²` and any
band-limited `𝒞^∞` force (`f_k(t) = 0` for `k ≥ K_f`; in particular `f ≡ 0`). -/
theorem dyadic_band_limited_or_unforced_arbitrary_sign_global_regularity_and_gaussian_smoothing
    {lam ν α E₀ : ℝ} (hlam : 1 < lam) (hν : 0 < ν) (hα : 0 < α) (hα3 : α < 3) (hE₀ : 0 ≤ E₀)
    (K_f : ℕ) (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth (dyadicScale lam hlam) X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_band : ∀ t ≥ (0 : ℝ), ∀ k ≥ K_f, f t k = 0)
    (hf_low_bdd : ∀ T > (0 : ℝ), ∃ M_low ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k < K_f, |f t k| ≤ M_low) :
    let S := dyadicScale lam hlam
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
      ((∀ t ≥ (0 : ℝ), ∀ k : ℕ, f t k = 0) →
        (∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
        (∀ t > (0 : ℝ), ∃ k_star : ℕ, ∀ k ≥ k_star,
          |X t k| ≤ Real.sqrt (2 * E₀) * Real.exp (-(ν * t / 4) * (S.N k) ^ 2))) ∧
      (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
        (∀ k : ℕ, Y 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
        (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k) := by
  let S := dyadicScale lam hlam
  have hf_loc : ∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ B_f := by
    intro T hT σ hσ
    obtain ⟨M_low, hMlow_nn, hMlow⟩ := hf_low_bdd T hT
    refine ⟨(S.N K_f) ^ σ * M_low,
      mul_nonneg (Real.rpow_pos_of_pos (S.pos K_f) σ).le hMlow_nn, fun t ht k => ?_⟩
    unfold shellBesovTerm
    rcases lt_or_ge k K_f with hlt | hge
    · exact mul_le_mul (Real.rpow_le_rpow (S.pos k).le (S.strictMono hlt).le hσ.le)
        (hMlow t ht k hlt) (abs_nonneg _) (Real.rpow_pos_of_pos (S.pos K_f) σ).le
    · rw [hf_band t ht.1 k hge, abs_zero, mul_zero]
      exact mul_nonneg (Real.rpow_pos_of_pos (S.pos K_f) σ).le hMlow_nn
  rcases dyadic_infinite_shell_global_unique_smooth_solution_of_sub3_gevrey_or_band_forcing
      hlam hν hα hα3 hE₀ X₀ f hX₀_smooth hX₀_en hf_cont hf_loc
      (fun T _ => ⟨K_f, 0, 1, max 1 (2 * α - 3), le_rfl, zero_lt_one,
        lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        lt_of_lt_of_le (by linarith : 2 * α - 4 < 2 * α - 3) (le_max_right _ _),
        fun t ht m hm => by rw [zero_mul, hf_band t ht.1 m hm]⟩) with
    ⟨X, h0, hc, hode, hsm, hbes, _, hen0, huniq⟩
  refine ⟨X, h0, hc, hode, hsm, fun hzero => ⟨hen0 hzero, fun t ht => ?_⟩, huniq⟩
  obtain ⟨B, hB_nn, hB⟩ := hbes t ht (α + 1) (by positivity)
  exact general_arbitrary_sign_two_sided_gaussian_smoothing
    (dyadicScale_hasGeomInvSq hlam) hν hα.le hE₀ ht hB_nn K_f X f
    (fun τ hτ => hode τ (le_trans (half_pos ht).le hτ.1))
    (fun τ hτ k hk => hf_band τ (le_trans (half_pos ht).le hτ.1) k hk)
    (hen0 hzero (t / 2) (half_pos ht).le)
    (fun τ hτ k => hB τ ⟨le_trans (half_pos ht).le hτ.1, hτ.2⟩ k)

/-- **Arbitrary-Sign Unforced Global `[0, ∞)` Existence, Uniqueness, `𝒞^∞` Regularity, and
Instantaneous Two-Sided Gaussian Smoothing on Double-Exponential Scales (`0 < α < 2 b + 1`)**:
removes every positivity restriction (`X₀ : ℕ → ℝ` has arbitrary signs!) across the entire regime
`0 < α < 2 b + 1` on `N_k = N₀^(b^k)` (`N₀ > 1, b > 1`), settling arbitrary-sign unforced global
regularity across `1 < b < α / 2` whenever `α < 2 b + 1` (including all `b > 1` for `0 < α ≤ 3`)
and proving instantaneous two-sided Gaussian-in-frequency decay
`|X_k(t)| ≤ √(2 E₀) exp(-(ν t / 4) N_k²)` for every `t > 0`. -/
theorem doubleExp_unforced_arbitrary_sign_global_unique_smooth_solution_of_alpha_lt_2b_add_1
    {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν)
    (hα : 0 < α) (hα2b1 : α < 2 * b + 1) (hE₀ : 0 ≤ E₀)
    (X₀ : ℕ → ℝ)
    (hX₀_smooth : InShellSmooth (doubleExpScale N₀ b hN₀ hb) X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀) :
    let S := doubleExpScale N₀ b hN₀ hb
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (fun _ => 0) k) t) ∧
      (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
      (∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
      (∀ t > (0 : ℝ), ∃ k_star : ℕ, ∀ k ≥ k_star,
        |X t k| ≤ Real.sqrt (2 * E₀) * Real.exp (-(ν * t / 4) * (S.N k) ^ 2)) ∧
      (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
        (∀ k : ℕ, Y 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (fun _ => 0) k) t) →
        (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k) := by
  let S := doubleExpScale N₀ b hN₀ hb
  let f0 : ℝ → ℕ → ℝ := fun _ _ => 0
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hθ2 : (2 * α - 2) / b - 2 < 2 := by
    have h1 : (2 * α - 2) / b < 4 := (div_lt_iff₀ hb_pos).mpr (by linarith)
    linarith
  rcases general_infinite_shell_global_unique_smooth_solution_of_subcritical_duhamel
      (doubleExpScale_hasGeomInvSq hN₀ hb) hν hα hE₀ hθ2 zero_lt_one
      (fun m hm1 => by rw [one_mul]; exact (doubleExpScale_advection_ratio_eq hN₀ hb α hm1).le)
      X₀ f0 hX₀_smooth hX₀_en
      (fun _ => continuous_const)
      (fun _ _ σ _ => ⟨0, le_rfl, fun _ _ k => by simp [shellBesovTerm, f0]⟩)
      (fun _ _ => ⟨0, 0, 1, max 1 ((2 * α - 2) / b - 1), le_rfl, zero_lt_one,
        lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        lt_of_lt_of_le (by linarith) (le_max_right _ _),
        fun _ _ _ _ => by simp [f0]⟩) with
    ⟨X, h0, hc, hode, hsm, hbes, _, hen0, huniq⟩
  have hE_all : ∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t) :=
    hen0 (fun _ _ _ => rfl)
  refine ⟨X, h0, hc, hode, hsm, hE_all, fun t ht => ?_, huniq⟩
  obtain ⟨B, hB_nn, hB⟩ := hbes t ht (α + 1) (by positivity)
  exact general_arbitrary_sign_two_sided_gaussian_smoothing
    (doubleExpScale_hasGeomInvSq hN₀ hb) hν hα.le hE₀ ht hB_nn 0 X f0
    (fun τ hτ => hode τ (le_trans (half_pos ht).le hτ.1))
    (fun _ _ _ _ => rfl)
    (hE_all (t / 2) (half_pos ht).le)
    (fun τ hτ k => hB τ ⟨le_trans (half_pos ht).le hτ.1, hτ.2⟩ k)

/-- **Real-Analytic-in-Frequency Forcing Prevents Double-Exponential Blow-Up Across
`0 < α < (3 * b) / 2 + 1` (Including All `b > 1` Throughout `0 < α ≤ 5 / 2`)**:
for any continuous force satisfying `|f_k(t)| ≤ M_f(T) exp(-κ_T N_k)` (`κ_T > 0`) on
`N_k = N₀^(b^k)` (`N₀ > 1, b > 1`) and arbitrary-sign `X₀ ∈ 𝒞^∞ ∩ ℓ²`, the `K = ∞` viscous Obukhov
ODE admits a unique global `[0, ∞)` `𝒞^∞` solution whenever `0 < α < (3 * b) / 2 + 1`.
In particular, across `2 < α ≤ 5 / 2` and `1 < b < α / 2` (where Palasek's Theorem 1.3 constructs
`𝒞^∞`-forced finite-time blow-up with Gevrey exponent `N_k^{α(b-1)/b²}`, `α(b-1)/b² < 1`),
`α ≤ 5 / 2 < (3 * b) / 2 + 1` holds for every `b > 1`, proving that no real-analytic-in-frequency
force can produce finite-time `𝒞^{α + 1}` blow-up from `𝒞^∞ ∩ ℓ²` data. -/
theorem doubleExp_real_analytic_forcing_global_unique_smooth_solution_of_alpha_lt_3b_div_2_add_1
    {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν)
    (hα : 0 < α) (hα_an : α < (3 * b) / 2 + 1) (hE₀ : 0 ≤ E₀)
    (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth (doubleExpScale N₀ b hN₀ hb) X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_analytic : ∀ T > (0 : ℝ), ∃ (M_f κ : ℝ), 0 ≤ M_f ∧ 0 < κ ∧
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
        |f t k| ≤ M_f * Real.exp (-κ * (doubleExpScale N₀ b hN₀ hb).N k)) :
    let S := doubleExpScale N₀ b hN₀ hb
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X t) k ≤ B_σ) ∧
      (∀ T > (0 : ℝ), ∃ E_T ≥ E₀, ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_T (X t)) ∧
      (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
        (∀ k : ℕ, Y 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
        (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k) := by
  let S := doubleExpScale N₀ b hN₀ hb
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hθ1 : (2 * α - 2) / b - 2 < 1 := by
    have h1 : (2 * α - 2) / b < 3 := (div_lt_iff₀ hb_pos).mpr (by linarith)
    linarith
  have hf_gev1 : ∀ T > (0 : ℝ), ∃ (M_f κ : ℝ), 0 ≤ M_f ∧ 0 < κ ∧
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
        |f t k| ≤ M_f * Real.exp (-κ * (S.N k) ^ (1 : ℝ)) := by
    intro T hT
    obtain ⟨M_f, κ, hMf, hκ, hfa⟩ := hf_analytic T hT
    refine ⟨M_f, κ, hMf, hκ, fun t ht k => ?_⟩
    rw [Real.rpow_one]; exact hfa t ht k
  have hf_loc : ∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ B_f := by
    intro T hT
    obtain ⟨M_f, κ, hMf, hκ, hfg⟩ := hf_gev1 T hT
    exact gevrey_two_sided_implies_besov_smooth (doubleExpScale_hasGeomInvSq hN₀ hb)
      hMf hκ zero_lt_one f hfg
  rcases general_infinite_shell_global_unique_smooth_solution_of_subcritical_duhamel
      (doubleExpScale_hasGeomInvSq hN₀ hb) hν hα hE₀ (by linarith : (2 * α - 2) / b - 2 < 2)
      zero_lt_one
      (fun m hm1 => by rw [one_mul]; exact (doubleExpScale_advection_ratio_eq hN₀ hb α hm1).le)
      X₀ f hX₀_smooth hX₀_en hf_cont hf_loc
      (fun T hT => by
        obtain ⟨M_f, κ, hMf, hκ, hfg⟩ := hf_gev1 T hT
        exact ⟨0, M_f, κ, 1, hMf, hκ, zero_lt_one, hθ1,
          fun t ht m _ => le_trans (le_abs_self _) (hfg t ht m)⟩) with
    ⟨X, h0, hc, hode, hsm, hbes, hen, _, huniq⟩
  exact ⟨X, h0, hc, hode, hsm, hbes, hen, huniq⟩


end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
