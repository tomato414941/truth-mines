import TruthMines.LonelyRunnerCodimensionThree.FullSpectrumStabilization

set_option autoImplicit false

/-!
# Scaled-Detuning Zonotope Containment, Unconditional Two-Prime Bridge & Rank-`≤ 1` Detuning Theory

This module establishes three foundational components toward closing `HnfTileRealizationBridge`:

1. **Exact `3`D Open-Zonotope Containment under Scaled Detuning & General-`ds` Surjective
   `4`-Column Realization
   (`openZonotope_fourColCompression_subset_of_scaled_detuning`,
   `surjective_fourColCompression_of_coprime_detuning`)**:
   Whenever two `4`-column compressions on the same `(N, Q, v_a, v_b)` have proportional detunings
   `U_g * W_+ = U_+ * W_g` (`1 ≤ U_g ≤ U_+`) with `U_g * A_+ ≤ U_+ * g` and
   `U_g * (N - A_+) ≤ U_+ * (N - g)`, convex re-weighting of `(u_0, u_1)` yields the exact real
   inclusion `openZonotope ρ C_g ⊆ openZonotope ρ C_+`. Moreover, for arbitrary `1 ≤ ds`,
   `Int.gcd A N = 1` and `Int.gcd (A * Q 1 - N * q 1) ds = 1` make
   `fourColCompression A N q Q ![1, 0] ![h, ds]` surjective onto `ℤ^3`.
2. **Reduced `k_0 ≤ 2` & Unconditional Two-Prime-Factor (`ω(N / gcd(kp, N)) ≤ 2`) Realizations
   (`hnfTile_realization_of_reduced_k_le_two`,
   `hnfTile_realization_of_le_two_primeFactors`,
   `hnfTile_realization_of_N_le_two_primeFactors`)**:
   Discharges all `(N, k, kp)` with `k / gcd(k, kp) ≤ 2` across all `ds ≥ 1`, and proves
   `(k : ℝ) / (2 * N) ∈ lonelyRunnerSpectrum 1 4` unconditionally for all `ds = 1` HNF tiles whose
   reduced modulus `N / gcd(kp, N)` (or `N` itself) has at most two distinct prime factors.
3. **Complete Rank-`≤ 1` Detuning Decomposition, Period Bound & Coprime-Period Realization
   (`collinear_detuning_common_slope`, `rank_le_one_detuning_period_bound`,
   `hnfTile_realization_of_rank_le_one_coprime_period`)**:
   Decomposes pairwise collinear detuning vectors along a primitive slope `v` (`gcd(v_0, v_1) = 1`),
   proves `1 ≤ d ≤ k` and `d * k < N` (`d = gcd(P, N)`) for all `k / gcd(k, kp) ≥ 3` (including
   `gcd(k, kp) > 1` and simultaneous pinches), and proves unconditional `S_1(𝕋^4)` realization
   across all `N` whenever `gcd(P, N) = 1`.
-/

namespace TruthMines.LonelyRunnerCodimensionThree

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap

/-! ### Section 1: Scaled-Detuning Open-Zonotope Containment & General-`ds` Surjective `4`-Columns -/

/-- **Exact `3`D Open-Zonotope Containment under Scaled Detuning**:
for any `0 < N`, `1 ≤ U_g ≤ U_pos`, and `A_pos, g : ℤ` satisfying `U_g * A_pos ≤ U_pos * g` and
`U_g * (N - A_pos) ≤ U_pos * (N - g)`, if `q_pos, q', Q, v_a, v_b : Fin 2 → ℤ` satisfy
`∀ r, U_g * (A_pos * Q r - N * q_pos r) = U_pos * (g * Q r - N * q' r)`, then
`openZonotope ρ (fourColCompression g N q' Q v_a v_b) ⊆
 openZonotope ρ (fourColCompression A_pos N q_pos Q v_a v_b)` for every `ρ : ℝ`. -/
theorem openZonotope_fourColCompression_subset_of_scaled_detuning
    {N A_pos g U_g U_pos : ℤ} (hN_pos : 0 < N) (hUg_pos : 1 ≤ U_g) (_hUg_le : U_g ≤ U_pos)
    (h_lo : U_g * A_pos ≤ U_pos * g) (h_hi : U_g * (N - A_pos) ≤ U_pos * (N - g))
    {q_pos q' Q v_a v_b : Fin 2 → ℤ}
    (hW_scale : ∀ r : Fin 2, U_g * (A_pos * Q r - N * q_pos r) = U_pos * (g * Q r - N * q' r))
    (ρ : ℝ) :
    openZonotope ρ (fourColCompression g N q' Q v_a v_b) ⊆
      openZonotope ρ (fourColCompression A_pos N q_pos Q v_a v_b) := by
  rintro t ⟨u', hu'_lt, htu'⟩
  have hU_pos : 1 ≤ U_pos := le_trans hUg_pos _hUg_le
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hUR_pos : (0 : ℝ) < (U_pos : ℝ) := by exact_mod_cast (by omega : 0 < U_pos)
  have hden_pos : (0 : ℝ) < (U_pos : ℝ) * (N : ℝ) := mul_pos hUR_pos hNR_pos
  have hden_ne : (U_pos : ℝ) * (N : ℝ) ≠ 0 := ne_of_gt hden_pos
  let w00 : ℝ := ((U_pos : ℝ) * (g : ℝ) + (U_g : ℝ) * ((N : ℝ) - (A_pos : ℝ))) /
    ((U_pos : ℝ) * (N : ℝ))
  let w01 : ℝ := ((U_pos : ℝ) * ((N : ℝ) - (g : ℝ)) - (U_g : ℝ) * ((N : ℝ) - (A_pos : ℝ))) /
    ((U_pos : ℝ) * (N : ℝ))
  let w10 : ℝ := ((U_pos : ℝ) * (g : ℝ) - (U_g : ℝ) * (A_pos : ℝ)) / ((U_pos : ℝ) * (N : ℝ))
  let w11 : ℝ := ((U_pos : ℝ) * ((N : ℝ) - (g : ℝ)) + (U_g : ℝ) * (A_pos : ℝ)) /
    ((U_pos : ℝ) * (N : ℝ))
  have hw00_nonneg : 0 ≤ w00 := by
    apply div_nonneg _ (le_of_lt hden_pos)
    have hZ : 0 ≤ U_pos * g + U_g * (N - A_pos) := by
      have h1 : U_g * N ≤ U_pos * g + U_g * (N - A_pos) := by linarith [h_lo]
      have h2 : 0 < U_g * N := mul_pos (by omega) hN_pos
      omega
    exact_mod_cast hZ
  have hw01_nonneg : 0 ≤ w01 := by
    apply div_nonneg _ (le_of_lt hden_pos)
    have hZ : 0 ≤ U_pos * (N - g) - U_g * (N - A_pos) := by linarith [h_hi]
    exact_mod_cast hZ
  have hw10_nonneg : 0 ≤ w10 := by
    apply div_nonneg _ (le_of_lt hden_pos)
    have hZ : 0 ≤ U_pos * g - U_g * A_pos := by linarith [h_lo]
    exact_mod_cast hZ
  have hw11_nonneg : 0 ≤ w11 := by
    apply div_nonneg _ (le_of_lt hden_pos)
    have hZ : 0 ≤ U_pos * (N - g) + U_g * A_pos := by
      have h1 : U_g * N ≤ U_pos * (N - g) + U_g * A_pos := by linarith [h_hi]
      have h2 : 0 < U_g * N := mul_pos (by omega) hN_pos
      omega
    exact_mod_cast hZ
  have hw0_sum : w00 + w01 = 1 := by
    dsimp [w00, w01]; field_simp [hden_ne]; ring
  have hw1_sum : w10 + w11 = 1 := by
    dsimp [w10, w11]; field_simp [hden_ne]; ring
  have hconv_lt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → |a * u' 0 + b * u' 1| < ρ := by
    intro a b ha hb hab
    have htri := abs_add_le (a * u' 0) (b * u' 1)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0; subst hb1; simpa using hu'_lt 1
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * |u' 0| < a * ρ := mul_lt_mul_of_pos_left (hu'_lt 0) ha_pos
      have h2 : b * |u' 1| ≤ b * ρ := mul_le_mul_of_nonneg_left (le_of_lt (hu'_lt 1)) hb
      calc
        |a * u' 0 + b * u' 1| ≤ a * |u' 0| + b * |u' 1| := htri
        _ < a * ρ + b * ρ := add_lt_add_of_lt_of_le h1 h2
        _ = (a + b) * ρ := by ring
        _ = ρ := by rw [hab, one_mul]
  let u : Fin 4 → ℝ := ![w00 * u' 0 + w01 * u' 1, w10 * u' 0 + w11 * u' 1, u' 2, u' 3]
  refine ⟨u, fun i ↦ ?_, fun s ↦ ?_⟩
  · fin_cases i
    · exact hconv_lt w00 w01 hw00_nonneg hw01_nonneg hw0_sum
    · exact hconv_lt w10 w11 hw10_nonneg hw11_nonneg hw1_sum
    · exact hu'_lt 2
    · exact hu'_lt 3
  · rw [htu' s, Fin.sum_univ_four, Fin.sum_univ_four]
    have hsucc : ∀ r : Fin 2,
        (q_pos r : ℝ) * (w00 * u' 0 + w01 * u' 1) +
          ((Q r - q_pos r : ℤ) : ℝ) * (w10 * u' 0 + w11 * u' 1) =
        (q' r : ℝ) * u' 0 + ((Q r - q' r : ℤ) : ℝ) * u' 1 := by
      intro r
      have hWr : (U_g : ℝ) * ((A_pos : ℝ) * (Q r : ℝ) - (N : ℝ) * (q_pos r : ℝ)) =
          (U_pos : ℝ) * ((g : ℝ) * (Q r : ℝ) - (N : ℝ) * (q' r : ℝ)) := by
        exact_mod_cast hW_scale r
      dsimp [w00, w01, w10, w11]
      push_cast
      field_simp [hden_ne]
      linear_combination (u' 1 - u' 0) * hWr
    fin_cases s
    · dsimp [fourColCompression, u, w00, w01, w10, w11]
      push_cast
      field_simp [hden_ne]
      ring
    · dsimp [fourColCompression, u]
      linarith [hsucc 0]
    · dsimp [fourColCompression, u]
      linarith [hsucc 1]

/-- **General-`ds` Surjective `4`-Column Realization**:
for any `1 ≤ A ≤ N - 1` with `Int.gcd A N = 1` and any `1 ≤ ds` with
`Int.gcd (A * Q 1 - N * q 1) ds = 1`, the `4`-column matrix
`C' := fourColCompression A N q Q ![1, 0] ![h, ds]` has surjective `intMatVec C'` onto `ℤ^3`,
and any tile boundary point `t₂ ∈ fullParityCoset C' ∩ closedZonotope ρ (tileMatrix3D N Q ![1, 0] ![h, ds])`
with `fullParityCoset C' ∩ openZonotope ρ C' = ∅` (`0 ≤ ρ < 1`) realizes
`ρ / 2 ∈ lonelyRunnerSpectrum 1 4`. -/
theorem surjective_fourColCompression_of_coprime_detuning
    {A N h ds : ℤ} (hA1 : 1 ≤ A) (_hA2 : A ≤ N - 1) (hcopA : Int.gcd A N = 1)
    (hds1 : 1 ≤ ds) {q Q : Fin 2 → ℤ}
    (hcopW : Int.gcd (A * Q 1 - N * q 1) ds = 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {t₂ : Fin 3 → ℤ}
    (ht₂_par : (fun s ↦ (t₂ s : ℝ)) ∈
      fullParityCoset (fourColCompression A N q Q ![1, 0] ![h, ds]))
    (ht₂_tile : (fun s ↦ (t₂ s : ℝ)) ∈
      closedZonotope ρ (tileMatrix3D N Q ![1, 0] ![h, ds]))
    (hdisj : fullParityCoset (fourColCompression A N q Q ![1, 0] ![h, ds]) ∩
      openZonotope ρ (fourColCompression A N q Q ![1, 0] ![h, ds]) = ∅) :
    Function.Surjective (intMatVec (fourColCompression A N q Q ![1, 0] ![h, ds])) ∧
    ρ / 2 ∈ lonelyRunnerSpectrum 1 4 := by
  let C' := fourColCompression A N q Q ![1, 0] ![h, ds]
  have hsurj : Function.Surjective (intMatVec C') := by
    intro y
    let z₁₀ : ℤ := Int.gcdB A N * y 0
    let z₀₀ : ℤ := z₁₀ + Int.gcdA A N * y 0
    have hbezA : (1 : ℤ) = A * Int.gcdA A N + N * Int.gcdB A N := by
      have h := Int.gcd_eq_gcd_ab A N
      rw [hcopA] at h
      simpa using h
    let W₁ : ℤ := A * Q 1 - N * q 1
    have hbezW : (1 : ℤ) = W₁ * Int.gcdA W₁ ds + ds * Int.gcdB W₁ ds := by
      have h := Int.gcd_eq_gcd_ab W₁ ds
      rw [hcopW] at h
      simpa using h
    let rem₂ : ℤ := y 2 - (q 1 * z₀₀ + (Q 1 - q 1) * z₁₀)
    let t_par : ℤ := -(Int.gcdA W₁ ds * rem₂)
    let z₃ : ℤ := Int.gcdB W₁ ds * rem₂
    let z₀ : ℤ := z₀₀ + (N - A) * t_par
    let z₁ : ℤ := z₁₀ - A * t_par
    let z₂ : ℤ := y 1 - (q 0 * z₀ + (Q 0 - q 0) * z₁ + h * z₃)
    refine ⟨![z₀, z₁, z₂, z₃], ?_⟩
    ext s
    dsimp [intMatVec, C']
    rw [Fin.sum_univ_four]
    fin_cases s
    · simp only [Fin.zero_eta, fourColCompression, ↓reduceDIte, zero_mul, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc
        A * z₀ + (N - A) * z₁
          = (A * Int.gcdA A N + N * Int.gcdB A N) * y 0 := by
              dsimp [z₀, z₁, z₀₀, z₁₀]; ring
        _ = 1 * y 0 := by rw [← hbezA]
        _ = y 0 := one_mul _
    · dsimp [fourColCompression, z₂]; ring
    · dsimp [fourColCompression]
      calc
        q 1 * z₀ + (Q 1 - q 1) * z₁ + 0 * z₂ + ds * z₃
          = q 1 * z₀₀ + (Q 1 - q 1) * z₁₀ + (W₁ * Int.gcdA W₁ ds + ds * Int.gcdB W₁ ds) * rem₂ := by
              dsimp [z₀, z₁, t_par, z₃, W₁]; ring
        _ = q 1 * z₀₀ + (Q 1 - q 1) * z₁₀ + 1 * rem₂ := by rw [← hbezW]
        _ = y 2 := by dsimp [rem₂]; ring
  have hcos_eq : fullParityCoset C' = colLatticeCoset C' :=
    fullParityCoset_eq_colLatticeCoset_of_surjective hsurj
  have hdet_ne : det2Int ![1, 0] ![h, ds] ≠ 0 := by
    have : det2Int ![1, 0] ![h, ds] = ds := by dsimp [det2Int]; ring
    omega
  refine ⟨hsurj, fourColCompression_realization_of_disjoint (by omega : A ≠ 0) hdet_ne hρ0 hρ1
    ht₂_tile (hcos_eq ▸ ht₂_par) (hcos_eq ▸ hdisj)⟩

/-! ### Section 2: Reduced `k₀ ≤ 2` & Unconditional Two-Prime-Factor (`ω ≤ 2`) Realization -/

lemma gcd_k_kp_eq_gcd_kp_N {N k kp : ℤ} (hN_eq : N = k + 2 * kp) :
    Int.gcd k kp = Int.gcd kp N := by
  apply Nat.dvd_antisymm
  · have hk : ((Int.gcd k kp : ℕ) : ℤ) ∣ k := Int.gcd_dvd_left k kp
    have hkp : ((Int.gcd k kp : ℕ) : ℤ) ∣ kp := Int.gcd_dvd_right k kp
    have hN : ((Int.gcd k kp : ℕ) : ℤ) ∣ N := by
      rw [hN_eq]; exact dvd_add hk (dvd_mul_of_dvd_right hkp 2)
    exact Int.dvd_gcd hkp hN
  · have hkp : ((Int.gcd kp N : ℕ) : ℤ) ∣ kp := Int.gcd_dvd_left kp N
    have hN : ((Int.gcd kp N : ℕ) : ℤ) ∣ N := Int.gcd_dvd_right kp N
    have hk : ((Int.gcd kp N : ℕ) : ℤ) ∣ k := by
      have : k = N - 2 * kp := by omega
      rw [this]; exact dvd_sub hN (dvd_mul_of_dvd_right hkp 2)
    exact Int.dvd_gcd hk hkp

/-- **Reduced `k₀ ≤ 2` Realization**:
whenever `1 ≤ k`, `1 ≤ kp`, `N = k + 2 * kp`, and `k / gcd(k, kp) ≤ 2`, we have
`(k : ℝ) / (2 * N) ∈ lonelyRunnerSpectrum 1 4` unconditionally (for all `ds ≥ 1`). -/
theorem hnfTile_realization_of_reduced_k_le_two
    {N k kp : ℤ} (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    (hk₀_le : k / ((Int.gcd k kp : ℕ) : ℤ) ≤ 2) :
    (k : ℝ) / (2 * (N : ℝ)) ∈ lonelyRunnerSpectrum 1 4 := by
  let g₀ : ℤ := ((Int.gcd k kp : ℕ) : ℤ)
  have hg₀_pos : 0 < g₀ := by
    dsimp [g₀]
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega : k ≠ 0))
  have hgk : g₀ ∣ k := Int.gcd_dvd_left k kp
  have hgkp : g₀ ∣ kp := Int.gcd_dvd_right k kp
  let k₀ : ℤ := k / g₀
  let kp₀ : ℤ := kp / g₀
  have hk_dec : k = g₀ * k₀ := (Int.mul_ediv_cancel' hgk).symm
  have hkp_dec : kp = g₀ * kp₀ := (Int.mul_ediv_cancel' hgkp).symm
  have hk₀_pos : 1 ≤ k₀ := by
    have : g₀ * 0 < g₀ * k₀ := by linarith
    have := lt_of_mul_lt_mul_left this (le_of_lt hg₀_pos)
    omega
  have hkp₀_pos : 1 ≤ kp₀ := by
    have : g₀ * 0 < g₀ * kp₀ := by linarith
    have := lt_of_mul_lt_mul_left this (le_of_lt hg₀_pos)
    omega
  let N₀ : ℤ := k₀ + 2 * kp₀
  have hN_dec : N = g₀ * N₀ := by dsimp [N₀]; linarith
  have hg₀R : (g₀ : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg₀_pos)
  have hN₀R : (N₀ : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [N₀]; omega : N₀ ≠ 0)
  have hrat_eq : (k : ℝ) / (2 * (N : ℝ)) = (k₀ : ℝ) / (2 * (N₀ : ℝ)) := by
    rw [hk_dec, hN_dec]
    push_cast
    field_simp [hg₀R, hN₀R]
  rw [hrat_eq]
  have hk₀_cases : k₀ = 1 ∨ k₀ = 2 := by dsimp [k₀, g₀] at hk₀_pos hk₀_le ⊢; omega
  rcases hk₀_cases with hk1 | hk2
  · rw [hk1]
    simpa using one_div_two_mul_odd_mem_lonelyRunnerSpectrum_one_four hkp₀_pos
      (by dsimp [N₀]; omega : N₀ = 1 + 2 * kp₀)
  · rw [hk2]
    simpa using two_div_two_mul_even_mem_lonelyRunnerSpectrum_one_four hkp₀_pos
      (by dsimp [N₀]; omega : N₀ = 2 + 2 * kp₀)

/-- **Unconditional Two-Prime-Factor Realization (`ds = 1`, `ω(N / gcd(kp, N)) ≤ 2`)**:
for any unimodular (`h = 0, ds = 1`) HNF `3`D tile decomposition in `HnfTileRealizationBridge`,
if the reduced modulus `N / gcd(kp, N)` has at most two distinct prime factors, then
`(k : ℝ) / (2 * N) ∈ lonelyRunnerSpectrum 1 4`. -/
theorem hnfTile_realization_of_le_two_primeFactors
    {n : ℕ} {N k kp : ℤ} (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    {C₂ : Fin 3 → Fin n → ℤ} {t₂ : Fin 3 → ℤ} {q_nt : Fin n → Fin 2 → ℤ}
    (hC₂_nonneg : ∀ j : Fin n, 0 ≤ C₂ 0 j)
    (hbez : ∃ z : Fin n → ℤ, (∑ j : Fin n, C₂ 0 j * z j) = 1)
    (ht₂0 : t₂ 0 = k)
    (hdisj₂ : fullParityCoset C₂ ∩ openZonotope ((k : ℝ) / (N : ℝ)) C₂ = ∅)
    (ht₂_par : (fun s ↦ (t₂ s : ℝ)) ∈ fullParityCoset C₂)
    (hcard : 2 ≤ (Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j)).card)
    (hN_Ipos : N = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), C₂ 0 j)
    (hpar_tile : fullParityCoset
      (tileMatrix3D N (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
        ![1, 0] ![0, 1]) = fullParityCoset C₂)
    (hcl_tile : (fun s ↦ (t₂ s : ℝ)) ∈
      closedZonotope ((k : ℝ) / (N : ℝ))
        (tileMatrix3D N (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
          ![1, 0] ![0, 1]))
    (hopen : ∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
      (∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), 0 ≤ μ j ∧ μ j ≤ 1) →
      (A : ℝ) = (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), μ j * (C₂ 0 j : ℝ)) →
      (∀ r : Fin 2, (q r : ℝ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), μ j * (q_nt j r : ℝ)) →
      openZonotope ((k : ℝ) / (N : ℝ))
        (fourColCompression A N q
          (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
          ![1, 0] ![0, 1]) ⊆
        openZonotope ((k : ℝ) / (N : ℝ)) C₂)
    (hprimes : (N / ((Int.gcd kp N : ℕ) : ℤ)).natAbs.primeFactors.card ≤ 2) :
    (k : ℝ) / (2 * (N : ℝ)) ∈ lonelyRunnerSpectrum 1 4 := by
  let I_pos := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j)
  let Q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt j r
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let ρ : ℝ := (k : ℝ) / (N : ℝ)
  have hρ0 : 0 ≤ ρ := div_nonneg (by exact_mod_cast (by omega : 0 ≤ k)) (le_of_lt hNR)
  have hρ1 : ρ < 1 := (div_lt_one hNR).mpr (by exact_mod_cast (by omega : k < N))
  rcases hbez with ⟨z, hz_all⟩
  have hz_Ipos : (∑ j ∈ I_pos, C₂ 0 j * z j) = 1 := by
    rw [← hz_all]
    refine Finset.sum_subset (Finset.subset_univ I_pos) (fun j _ hj_not ↦ ?_)
    have hlt1 : ¬ (1 ≤ C₂ 0 j) := by
      intro h1
      have hmem : j ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
      exact hj_not hmem
    have h0 : C₂ 0 j = 0 := by linarith [hC₂_nonneg j]
    rw [h0, zero_mul]
  have ht₂_tile_par : (fun s ↦ (t₂ s : ℝ)) ∈ fullParityCoset (tileMatrix3D N Q ![1, 0] ![0, 1]) := by
    rwa [hpar_tile]
  rcases ht₂_tile_par with ⟨m_star, hm_starR⟩
  have hm_star : ∀ s : Fin 3, t₂ s =
      zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) s + 2 * m_star s :=
    fun s ↦ by
      have hs := hm_starR s
      dsimp only at hs
      exact_mod_cast hs
  have hm_star0 : m_star 0 = -kp := by
    have h0 := hm_star 0
    rw [ht₂0, zonotopeParity_tileMatrix3D_zero] at h0
    omega
  let g₀ : ℤ := ((Int.gcd kp N : ℕ) : ℤ)
  let N₁ : ℤ := N / g₀
  have hg₀_pos : 0 < g₀ := by
    dsimp [g₀]; exact_mod_cast Nat.gcd_pos_of_pos_right kp.natAbs (Int.natAbs_pos.mpr (by omega))
  have hg₀_kp : g₀ ∣ kp := Int.gcd_dvd_left kp N
  have hg₀_N : g₀ ∣ N := Int.gcd_dvd_right kp N
  have hN_dec : N = g₀ * N₁ := (Int.mul_ediv_cancel' hg₀_N).symm
  have hkp_dec : kp = g₀ * (kp / g₀) := (Int.mul_ediv_cancel' hg₀_kp).symm
  have hN₁_ge3 : 3 ≤ N₁ := by
    have hkp₁_pos : 1 ≤ kp / g₀ := by
      have : g₀ * 0 < g₀ * (kp / g₀) := by linarith
      have := lt_of_mul_lt_mul_left this (le_of_lt hg₀_pos)
      omega
    have hk_pos_g : g₀ * (2 * (kp / g₀)) < g₀ * N₁ := by linarith
    have := lt_of_mul_lt_mul_left hk_pos_g (le_of_lt hg₀_pos)
    omega
  have hN₁_nat_ge3 : 3 ≤ N₁.natAbs := by
    have : (N₁.natAbs : ℤ) = N₁ := Int.natAbs_of_nonneg (by omega)
    omega
  -- Every integer `a` failing `gcd(a, N) ∣ m_star 0` shares a prime factor with `N₁`
  have hex_prime_of_not_dvd : ∀ a : ℤ, ¬ (((Int.gcd a N : ℕ) : ℤ) ∣ m_star 0) →
      ∃ p ∈ N₁.natAbs.primeFactors, ((p : ℕ) : ℤ) ∣ a := by
    intro a hndvd
    have hncop : Nat.gcd a.natAbs N₁.natAbs ≠ 1 := by
      intro hcop1
      apply hndvd
      rw [hm_star0]
      refine dvd_neg.mpr (dvd_trans ?_ hg₀_kp)
      -- Show `gcd(a, N) ∣ g₀` from `gcd(a, N) ∣ a` and `gcd(a, N) ∣ g₀ * N₁` with `gcd(a, N₁) = 1`
      have hd_a : Int.gcd a N ∣ a.natAbs := Int.gcd_dvd_natAbs_left a N
      have hd_N : Int.gcd a N ∣ N.natAbs := Int.gcd_dvd_natAbs_right a N
      have hN_nat : N.natAbs = N₁.natAbs * g₀.natAbs := by
        rw [hN_dec, mul_comm, Int.natAbs_mul]
      rw [hN_nat] at hd_N
      have hd_cop : Nat.Coprime (Int.gcd a N) N₁.natAbs :=
        Nat.Coprime.coprime_dvd_left hd_a hcop1
      have hd_g₀ : Int.gcd a N ∣ g₀.natAbs := hd_cop.dvd_of_dvd_mul_left hd_N
      have hg₀_eq : ((g₀.natAbs : ℕ) : ℤ) = g₀ := Int.natAbs_of_nonneg (le_of_lt hg₀_pos)
      rw [← hg₀_eq]
      exact Int.ofNat_dvd.mpr hd_g₀
    obtain ⟨p, hp_prime, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hncop
    have hp_a : p ∣ a.natAbs := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left _ _)
    have hp_N₁ : p ∣ N₁.natAbs := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right _ _)
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_N₁, by omega⟩, ?_⟩
    exact Int.ofNat_dvd_left.mpr hp_a
  have hcard_pos_pf : 1 ≤ N₁.natAbs.primeFactors.card := by
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : N₁.natAbs ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩⟩
  have hdet_std : |det2Int ![1, 0] ![0, 1]| = 1 := by dsimp [det2Int]; norm_num
  have hpos_entries : ∀ j ∈ I_pos, 1 ≤ C₂ 0 j := fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hrat_half : ρ / 2 = (k : ℝ) / (2 * (N : ℝ)) := by
    dsimp [ρ]; field_simp [ne_of_gt hNR]
  rw [← hrat_half]
  have hpf_cases : N₁.natAbs.primeFactors.card = 1 ∨ N₁.natAbs.primeFactors.card = 2 := by
    dsimp [N₁, g₀] at hcard_pos_pf hprimes ⊢; omega
  rcases hpf_cases with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨p₁, hp₁_eq⟩
    have hp₁_mem : p₁ ∈ N₁.natAbs.primeFactors := by rw [hp₁_eq]; exact Finset.mem_singleton_self p₁
    rcases Nat.mem_primeFactors.mp hp₁_mem with ⟨hp₁_pr, hp₁_dvd, _⟩
    have hB₁_not1 : ¬ (((p₁ : ℕ) : ℤ) ∣ 1) := by
      intro hd1
      have : p₁ ≤ 1 := Nat.le_of_dvd zero_lt_one (Int.ofNat_dvd.mp hd1)
      linarith [hp₁_pr.two_le]
    have hB₁_N : ((p₁ : ℕ) : ℤ) ∣ N := by
      refine dvd_trans ?_ ⟨g₀, by rw [hN_dec, mul_comm]⟩
      have hN₁_eq : ((N₁.natAbs : ℕ) : ℤ) = N₁ := Int.natAbs_of_nonneg (by omega)
      rw [← hN₁_eq]
      exact Int.ofNat_dvd.mpr hp₁_dvd
    exact two_factor_codim3_realization_of_abs_det_eq_one hρ0 hρ1 hdisj₂ hcard hpos_entries
      hz_Ipos hN_Ipos hdet_std hm_star hpar_tile hcl_tile hopen hB₁_not1 hB₁_not1 hB₁_N hB₁_N
      (fun a hna ↦ by
        rcases hex_prime_of_not_dvd a hna with ⟨p, hp, hpa⟩
        rw [hp₁_eq, Finset.mem_singleton] at hp
        subst hp
        exact Or.inl hpa)
  · rcases Finset.card_eq_two.mp h2 with ⟨p₁, p₂, _, hp_eq⟩
    have hp₁_mem : p₁ ∈ N₁.natAbs.primeFactors := by simp [hp_eq]
    have hp₂_mem : p₂ ∈ N₁.natAbs.primeFactors := by simp [hp_eq]
    rcases Nat.mem_primeFactors.mp hp₁_mem with ⟨hp₁_pr, hp₁_dvd, _⟩
    rcases Nat.mem_primeFactors.mp hp₂_mem with ⟨hp₂_pr, hp₂_dvd, _⟩
    have hN₁_eq : ((N₁.natAbs : ℕ) : ℤ) = N₁ := Int.natAbs_of_nonneg (by omega)
    have hB₁_not1 : ¬ (((p₁ : ℕ) : ℤ) ∣ 1) := by
      intro hd1
      have : p₁ ≤ 1 := Nat.le_of_dvd zero_lt_one (Int.ofNat_dvd.mp hd1)
      linarith [hp₁_pr.two_le]
    have hB₂_not1 : ¬ (((p₂ : ℕ) : ℤ) ∣ 1) := by
      intro hd1
      have : p₂ ≤ 1 := Nat.le_of_dvd zero_lt_one (Int.ofNat_dvd.mp hd1)
      linarith [hp₂_pr.two_le]
    have hB₁_N : ((p₁ : ℕ) : ℤ) ∣ N :=
      dvd_trans (hN₁_eq ▸ Int.ofNat_dvd.mpr hp₁_dvd) ⟨g₀, by rw [hN_dec, mul_comm]⟩
    have hB₂_N : ((p₂ : ℕ) : ℤ) ∣ N :=
      dvd_trans (hN₁_eq ▸ Int.ofNat_dvd.mpr hp₂_dvd) ⟨g₀, by rw [hN_dec, mul_comm]⟩
    exact two_factor_codim3_realization_of_abs_det_eq_one hρ0 hρ1 hdisj₂ hcard hpos_entries
      hz_Ipos hN_Ipos hdet_std hm_star hpar_tile hcl_tile hopen hB₁_not1 hB₂_not1 hB₁_N hB₂_N
      (fun a hna ↦ by
        rcases hex_prime_of_not_dvd a hna with ⟨p, hp, hpa⟩
        rw [hp_eq, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Or.inl hpa
        · exact Or.inr hpa)

/-- Direct corollary of `hnfTile_realization_of_le_two_primeFactors` when `N` itself has at most two
distinct prime factors (`ω(N) ≤ 2`). -/
theorem hnfTile_realization_of_N_le_two_primeFactors
    {n : ℕ} {N k kp : ℤ} (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    {C₂ : Fin 3 → Fin n → ℤ} {t₂ : Fin 3 → ℤ} {q_nt : Fin n → Fin 2 → ℤ}
    (hC₂_nonneg : ∀ j : Fin n, 0 ≤ C₂ 0 j)
    (hbez : ∃ z : Fin n → ℤ, (∑ j : Fin n, C₂ 0 j * z j) = 1)
    (ht₂0 : t₂ 0 = k)
    (hdisj₂ : fullParityCoset C₂ ∩ openZonotope ((k : ℝ) / (N : ℝ)) C₂ = ∅)
    (ht₂_par : (fun s ↦ (t₂ s : ℝ)) ∈ fullParityCoset C₂)
    (hcard : 2 ≤ (Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j)).card)
    (hN_Ipos : N = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), C₂ 0 j)
    (hpar_tile : fullParityCoset
      (tileMatrix3D N (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
        ![1, 0] ![0, 1]) = fullParityCoset C₂)
    (hcl_tile : (fun s ↦ (t₂ s : ℝ)) ∈
      closedZonotope ((k : ℝ) / (N : ℝ))
        (tileMatrix3D N (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
          ![1, 0] ![0, 1]))
    (hopen : ∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
      (∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), 0 ≤ μ j ∧ μ j ≤ 1) →
      (A : ℝ) = (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), μ j * (C₂ 0 j : ℝ)) →
      (∀ r : Fin 2, (q r : ℝ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), μ j * (q_nt j r : ℝ)) →
      openZonotope ((k : ℝ) / (N : ℝ))
        (fourColCompression A N q
          (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
          ![1, 0] ![0, 1]) ⊆
        openZonotope ((k : ℝ) / (N : ℝ)) C₂)
    (hprimesN : N.natAbs.primeFactors.card ≤ 2) :
    (k : ℝ) / (2 * (N : ℝ)) ∈ lonelyRunnerSpectrum 1 4 := by
  refine hnfTile_realization_of_le_two_primeFactors hk hkp hN_eq hC₂_nonneg hbez ht₂0
    hdisj₂ ht₂_par hcard hN_Ipos hpar_tile hcl_tile hopen ?_
  have hg_dvd : ((Int.gcd kp N : ℕ) : ℤ) ∣ N := Int.gcd_dvd_right kp N
  have hN₁_dvd : (N / ((Int.gcd kp N : ℕ) : ℤ)).natAbs ∣ N.natAbs := by
    have hmul : ((Int.gcd kp N : ℕ) : ℤ) * (N / ((Int.gcd kp N : ℕ) : ℤ)) = N :=
      Int.mul_ediv_cancel' hg_dvd
    have hnat := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul] at hnat
    exact ⟨_, by rw [← hnat, mul_comm]⟩
  exact le_trans (Finset.card_le_card (Nat.primeFactors_mono hN₁_dvd (by omega))) hprimesN

/-! ### Section 3: Rank-`≤ 1` Detuning Decomposition, Period Bound & Coprime-Period Realization -/

/-- **Common-Slope Decomposition for Pairwise-Collinear Detuning Vectors**:
given `0 < N`, `N = ∑ i ∈ I_pos, A i`, `(∑ i ∈ I_pos, A i * z i) = 1`,
`Q r = ∑ i ∈ I_pos, q_nt i r`, and pairwise collinearity
`∀ i₁ ∈ I_pos, ∀ i₂ ∈ I_pos, det2Int (W i₁) (W i₂) = 0` where `W i r = A i * Q r - N * q_nt i r`,
there exist a primitive slope `v : Fin 2 → ℤ` (`Int.gcd (v 0) (v 1) = 1`), an integer `P : ℤ`,
row shifts `M : Fin 2 → ℤ`, and column parameters `p_nt : Fin n → ℤ` such that:
1. `∀ r, Q r = N * M r + P * v r`,
2. `∀ i ∈ I_pos, ∀ r, q_nt i r = A i * M r + p_nt i * v r`,
3. `∀ i ∈ I_pos, ∀ r, A i * Q r - N * q_nt i r = (A i * P - N * p_nt i) * v r`, and
4. `P = ∑ i ∈ I_pos, p_nt i`. -/
theorem collinear_detuning_common_slope
    {n : ℕ} {I_pos : Finset (Fin n)} {N : ℤ} (hN_pos : 0 < N)
    {A z : Fin n → ℤ} (_hN_sum : N = ∑ i ∈ I_pos, A i)
    (hbez : (∑ i ∈ I_pos, A i * z i) = 1)
    {q_nt : Fin n → Fin 2 → ℤ} {Q : Fin 2 → ℤ}
    (hQ_sum : ∀ r : Fin 2, Q r = ∑ i ∈ I_pos, q_nt i r)
    (hcol : ∀ i₁ ∈ I_pos, ∀ i₂ ∈ I_pos,
      det2Int (fun r ↦ A i₁ * Q r - N * q_nt i₁ r)
        (fun r ↦ A i₂ * Q r - N * q_nt i₂ r) = 0) :
    ∃ (v : Fin 2 → ℤ) (P : ℤ) (M : Fin 2 → ℤ) (p_nt : Fin n → ℤ),
      Int.gcd (v 0) (v 1) = 1 ∧
      (∀ r : Fin 2, Q r = N * M r + P * v r) ∧
      (∀ i ∈ I_pos, ∀ r : Fin 2, q_nt i r = A i * M r + p_nt i * v r) ∧
      (∀ i ∈ I_pos, ∀ r : Fin 2, A i * Q r - N * q_nt i r = (A i * P - N * p_nt i) * v r) ∧
      P = ∑ i ∈ I_pos, p_nt i := by
  let W : Fin n → Fin 2 → ℤ := fun i r ↦ A i * Q r - N * q_nt i r
  by_cases h_nonzero : ∃ i₀ ∈ I_pos, W i₀ 0 ≠ 0 ∨ W i₀ 1 ≠ 0
  · rcases h_nonzero with ⟨i₀, hi₀, hW₀_nz⟩
    let g_v : ℤ := ((Int.gcd (W i₀ 0) (W i₀ 1) : ℕ) : ℤ)
    have hg_v_pos : 0 < g_v := by
      dsimp [g_v]
      rcases hW₀_nz with h0 | h1
      · exact_mod_cast Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h0)
      · exact_mod_cast Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h1)
    let v : Fin 2 → ℤ := fun r ↦ W i₀ r / g_v
    have hW₀_dec : ∀ r : Fin 2, W i₀ r = g_v * v r := by
      intro r; fin_cases r
      · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left (W i₀ 0) (W i₀ 1))).symm
      · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right (W i₀ 0) (W i₀ 1))).symm
    have hv_cop : Int.gcd (v 0) (v 1) = 1 := by
      have hmul : Int.gcd (g_v * v 0) (g_v * v 1) = g_v.natAbs * Int.gcd (v 0) (v 1) :=
        Int.gcd_mul_left g_v (v 0) (v 1)
      rw [← hW₀_dec 0, ← hW₀_dec 1] at hmul
      have hZ : g_v = g_v * ((Int.gcd (v 0) (v 1) : ℕ) : ℤ) := by
        calc
          g_v = ((Int.gcd (W i₀ 0) (W i₀ 1) : ℕ) : ℤ) := rfl
          _ = ((g_v.natAbs * Int.gcd (v 0) (v 1) : ℕ) : ℤ) := by rw [hmul]
          _ = g_v * ((Int.gcd (v 0) (v 1) : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Int.natAbs_of_nonneg (le_of_lt hg_v_pos)]
      have h1 : ((Int.gcd (v 0) (v 1) : ℕ) : ℤ) = 1 := by
        have : g_v * (((Int.gcd (v 0) (v 1) : ℕ) : ℤ) - 1) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hg_v_pos)
        linarith
      exact_mod_cast h1
    have hprop_v : ∀ i ∈ I_pos, W i 0 * v 1 = W i 1 * v 0 := by
      intro i hi
      have hd : W i 0 * W i₀ 1 - W i 1 * W i₀ 0 = 0 := hcol i hi i₀ hi₀
      rw [hW₀_dec 0, hW₀_dec 1] at hd
      have : g_v * (W i 0 * v 1 - W i 1 * v 0) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hg_v_pos)
      linarith
    let α : ℤ := Int.gcdA (v 0) (v 1)
    let β : ℤ := Int.gcdB (v 0) (v 1)
    have hbez_v : v 0 * α + v 1 * β = 1 := by
      have h := Int.gcd_eq_gcd_ab (v 0) (v 1)
      rw [hv_cop] at h
      simpa using h.symm
    let P : ℤ := α * Q 0 + β * Q 1
    let p_nt : Fin n → ℤ := fun i ↦ α * q_nt i 0 + β * q_nt i 1
    have hW_eq : ∀ i ∈ I_pos, ∀ r : Fin 2, W i r = (A i * P - N * p_nt i) * v r := by
      intro i hi r
      have hu : A i * P - N * p_nt i = α * W i 0 + β * W i 1 := by
        dsimp [P, p_nt, W]; ring
      rw [hu]
      have hp := hprop_v i hi
      fin_cases r
      · calc
          W i 0 = W i 0 * (v 0 * α + v 1 * β) := by rw [hbez_v]; ring
          _ = α * W i 0 * v 0 + β * (W i 0 * v 1) := by ring
          _ = (α * W i 0 + β * W i 1) * v 0 := by rw [hp]; ring
      · calc
          W i 1 = W i 1 * (v 0 * α + v 1 * β) := by rw [hbez_v]; ring
          _ = α * (W i 1 * v 0) + β * W i 1 * v 1 := by ring
          _ = (α * W i 0 + β * W i 1) * v 1 := by rw [← hp]; ring
    have hA_diff : ∀ i ∈ I_pos, ∀ r : Fin 2,
        A i * (Q r - P * v r) = N * (q_nt i r - p_nt i * v r) := by
      intro i hi r
      have hw := hW_eq i hi r
      dsimp [W] at hw
      linarith
    let M : Fin 2 → ℤ := fun r ↦ ∑ i ∈ I_pos, z i * (q_nt i r - p_nt i * v r)
    have hQ_dec : ∀ r : Fin 2, Q r = N * M r + P * v r := by
      intro r
      have h1 : Q r - P * v r = N * M r := by
        calc
          Q r - P * v r = (∑ i ∈ I_pos, A i * z i) * (Q r - P * v r) := by
            rw [hbez, one_mul]
          _ = ∑ i ∈ I_pos, z i * (A i * (Q r - P * v r)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i ∈ I_pos, z i * (N * (q_nt i r - p_nt i * v r)) := by
            refine Finset.sum_congr rfl fun i hi ↦ by rw [hA_diff i hi r]
          _ = N * M r := by
            dsimp [M]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hq_dec : ∀ i ∈ I_pos, ∀ r : Fin 2, q_nt i r = A i * M r + p_nt i * v r := by
      intro i hi r
      have h1 := hA_diff i hi r
      have h2 : Q r - P * v r = N * M r := by linarith [hQ_dec r]
      rw [h2] at h1
      have : N * (q_nt i r - p_nt i * v r - A i * M r) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hN_pos)
      linarith
    have hP_sum : P = ∑ i ∈ I_pos, p_nt i := by
      dsimp [P, p_nt]
      rw [hQ_sum 0, hQ_sum 1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact ⟨v, P, M, p_nt, hv_cop, hQ_dec, hq_dec, hW_eq, hP_sum⟩
  · push Not at h_nonzero
    let v : Fin 2 → ℤ := ![1, 0]
    let M : Fin 2 → ℤ := fun r ↦ ∑ i ∈ I_pos, z i * q_nt i r
    have hA_Q : ∀ i ∈ I_pos, ∀ r : Fin 2, A i * Q r = N * q_nt i r := by
      intro i hi r
      fin_cases r
      · have h := (h_nonzero i hi).1; dsimp [W] at h ⊢; linarith
      · have h := (h_nonzero i hi).2; dsimp [W] at h ⊢; linarith
    have hQ_dec : ∀ r : Fin 2, Q r = N * M r + 0 * v r := by
      intro r
      rw [zero_mul, add_zero]
      calc
        Q r = (∑ i ∈ I_pos, A i * z i) * Q r := by rw [hbez, one_mul]
        _ = ∑ i ∈ I_pos, z i * (A i * Q r) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ I_pos, z i * (N * q_nt i r) := by
          refine Finset.sum_congr rfl fun i hi ↦ by rw [hA_Q i hi r]
        _ = N * M r := by
          dsimp [M]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hq_dec : ∀ i ∈ I_pos, ∀ r : Fin 2, q_nt i r = A i * M r + 0 * v r := by
      intro i hi r
      rw [zero_mul, add_zero]
      have h1 := hA_Q i hi r
      have h2 := hQ_dec r
      rw [zero_mul, add_zero] at h2
      rw [h2] at h1
      have : N * (q_nt i r - A i * M r) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hN_pos)
      linarith
    refine ⟨v, 0, M, fun _ ↦ 0, by decide, hQ_dec, hq_dec, fun i hi r ↦ ?_, by simp⟩
    rw [mul_zero, mul_zero, sub_self, zero_mul]
    linarith [hA_Q i hi r]

/-- Boundary distance lower bound on a standard (`h = 0, ds = 1`) `3`D tile: if `t₂ 0 = k` lies in
`fullParityCoset (tileMatrix3D N Q ![1, 0] ![0, 1]) ∩ closedZonotope (k / N) (tileMatrix3D N Q ![1, 0] ![0, 1])`
(`N = k + 2 * kp`, `1 ≤ k`, `1 ≤ kp`), then `(kp : ℝ) / N ≤ distInt ((kp * Q r : ℝ) / N)` for
`r = 0, 1`. -/
lemma tile_std_boundary_distInt_ge
    {N k kp : ℤ} (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    {Q : Fin 2 → ℤ} {t₂ : Fin 3 → ℤ} (ht₂0 : t₂ 0 = k)
    (ht₂_par : (fun s ↦ (t₂ s : ℝ)) ∈ fullParityCoset (tileMatrix3D N Q ![1, 0] ![0, 1]))
    (hcl_tile : (fun s ↦ (t₂ s : ℝ)) ∈
      closedZonotope ((k : ℝ) / (N : ℝ)) (tileMatrix3D N Q ![1, 0] ![0, 1]))
    (r : Fin 2) :
    (kp : ℝ) / (N : ℝ) ≤ distInt (((kp * Q r : ℤ) : ℝ) / (N : ℝ)) := by
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  rcases ht₂_par with ⟨m_star, hm_starR⟩
  have hm_star : ∀ s : Fin 3, t₂ s =
      zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) s + 2 * m_star s :=
    fun s ↦ by
      have hs := hm_starR s
      dsimp only at hs
      exact_mod_cast hs
  rcases hcl_tile with ⟨u, hu_le, htu⟩
  have hu0 : u 0 = (k : ℝ) / (N : ℝ) := by
    have h0 := htu 0
    dsimp only at h0
    rw [ht₂0, Fin.sum_univ_three] at h0
    dsimp [tileMatrix3D] at h0
    push_cast at h0
    field_simp [ne_of_gt hNR]
    linarith
  have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
  have hdist0 : distInt (0 : ℝ) = 0 := by
    unfold distInt; rw [Int.fract_zero]; norm_num
  have hdist_le_abs : ∀ y : ℝ, distInt y ≤ |y| := by
    intro y
    have h := (abs_le.mp (abs_distInt_sub_distInt_le y 0)).2
    rw [hdist0, sub_zero, sub_zero] at h
    exact h
  let ur : ℝ := u r.succ
  have hur_le : |ur| ≤ (k : ℝ) / (N : ℝ) := hu_le r.succ
  have hur_eq : ur = 2 * (((kp * Q r : ℤ) : ℝ) / (N : ℝ) - 1 / 2 + ((m_star r.succ + 1 : ℤ) : ℝ)) := by
    have hpar_r : (t₂ r.succ : ℝ) = (Q r : ℝ) + 1 + 2 * (m_star r.succ : ℝ) := by
      have hr := hm_star r.succ
      rw [zonotopeParity_tileMatrix3D_succ] at hr
      have h10 : (![1, 0] : Fin 2 → ℤ) r + (![0, 1] : Fin 2 → ℤ) r = 1 := by
        fin_cases r <;> rfl
      have hr' : t₂ r.succ = Q r + 1 + 2 * m_star r.succ := by linarith
      exact_mod_cast hr'
    have hcl_r : (t₂ r.succ : ℝ) = (Q r : ℝ) * u 0 + ur := by
      have hr := htu r.succ
      dsimp only at hr
      rw [Fin.sum_univ_three] at hr
      have hmat : (tileMatrix3D N Q ![1, 0] ![0, 1] r.succ 0 : ℝ) * u 0 +
          (tileMatrix3D N Q ![1, 0] ![0, 1] r.succ 1 : ℝ) * u 1 +
          (tileMatrix3D N Q ![1, 0] ![0, 1] r.succ 2 : ℝ) * u 2 = (Q r : ℝ) * u 0 + ur := by
        dsimp [ur]
        fin_cases r <;> (dsimp [tileMatrix3D]; push_cast; ring)
      linarith
    rw [hu0, hpar_r] at hcl_r
    have hkpQ_cast : ((kp * Q r : ℤ) : ℝ) = (kp : ℝ) * (Q r : ℝ) := Int.cast_mul kp (Q r)
    have hm_cast : ((m_star r.succ + 1 : ℤ) : ℝ) = (m_star r.succ : ℝ) + 1 := by push_cast; ring
    rw [hkpQ_cast, hm_cast]
    field_simp [ne_of_gt hNR] at hcl_r ⊢
    linear_combination (Q r : ℝ) * hNR_eq - hcl_r
  have hhalf_le : |ur / 2| ≤ 1 / 2 - (kp : ℝ) / (N : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hk_half : ((k : ℝ) / (N : ℝ)) / 2 = 1 / 2 - (kp : ℝ) / (N : ℝ) := by
      field_simp [ne_of_gt hNR]; linarith
    rw [← hk_half]
    exact div_le_div_of_nonneg_right hur_le (by norm_num)
  have hdist_ur : distInt (ur / 2) = 1 / 2 - distInt (((kp * Q r : ℤ) : ℝ) / (N : ℝ)) := by
    have hdiv2 : ur / 2 = (((kp * Q r : ℤ) : ℝ) / (N : ℝ) - 1 / 2) + ((m_star r.succ + 1 : ℤ) : ℝ) := by
      linarith [hur_eq]
    rw [hdiv2, distInt_add_int, distInt_sub_half]
  linarith [hdist_le_abs (ur / 2), hhalf_le, hdist_ur]

/-- Strict interior avoidance on a standard (`h = 0, ds = 1`) HNF `3`D tile decomposition: no
interior slice `kp < j < N - kp` can simultaneously satisfy `kp / N < distInt (j * Q 0 / N)` and
`kp / N < distInt (j * Q 1 / N)`. -/
lemma tile_std_no_interior_both_gt
    {n : ℕ} {N k kp : ℤ} (hk : 1 ≤ k) (_hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    {C₂ : Fin 3 → Fin n → ℤ} {q_nt : Fin n → Fin 2 → ℤ}
    (hdisj₂ : fullParityCoset C₂ ∩ openZonotope ((k : ℝ) / (N : ℝ)) C₂ = ∅)
    (hN_Ipos : N = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), C₂ 0 i)
    (hpar_tile : fullParityCoset
      (tileMatrix3D N (fun r ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i r)
        ![1, 0] ![0, 1]) = fullParityCoset C₂)
    (hmulti : ∀ (u_pos : Fin n → ℝ) (u_a u_b : ℝ),
      (∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i),
        |u_pos i| < (k : ℝ) / (N : ℝ)) →
      |u_a| < (k : ℝ) / (N : ℝ) → |u_b| < (k : ℝ) / (N : ℝ) →
      ![∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (C₂ 0 i : ℝ) * u_pos i,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (q_nt i 0 : ℝ) * u_pos i) +
          u_a + ((0 : ℤ) : ℝ) * u_b,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (q_nt i 1 : ℝ) * u_pos i) +
          ((1 : ℤ) : ℝ) * u_b] ∈ openZonotope ((k : ℝ) / (N : ℝ)) C₂)
    {j : ℤ} (hj1 : kp < j) (hj2 : j < N - kp)
    (hgt0 : (kp : ℝ) / (N : ℝ) <
      distInt (((j * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i 0) : ℤ) : ℝ) /
        (N : ℝ)))
    (hgt1 : (kp : ℝ) / (N : ℝ) <
      distInt (((j * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), q_nt i 1) : ℤ) : ℝ) /
        (N : ℝ))) :
    False := by
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let ρ : ℝ := (k : ℝ) / (N : ℝ)
  have hNR_eq : (N : ℝ) = (k : ℝ) + 2 * (kp : ℝ) := by exact_mod_cast hN_eq
  have hρ_id : 1 - 2 * ((kp : ℝ) / (N : ℝ)) = ρ := by
    dsimp [ρ]; field_simp [ne_of_gt hNR]; linarith
  let I_pos := Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i)
  let Q : Fin 2 → ℤ := fun r ↦ ∑ i ∈ I_pos, q_nt i r
  let x : Fin 2 → ℝ := fun r ↦ ((j * Q r : ℤ) : ℝ) / (N : ℝ)
  let fl : Fin 2 → ℤ := fun r ↦ ⌊x r⌋
  let u₀ : ℝ := ((N - 2 * j : ℤ) : ℝ) / (N : ℝ)
  let ub : Fin 2 → ℝ := fun r ↦ 2 * x r - 2 * (fl r : ℝ) - 1
  have hu₀_lt : |u₀| < ρ := by
    dsimp [u₀, ρ]
    rw [abs_div, abs_of_pos hNR, div_lt_div_iff_of_pos_right hNR]
    have : |N - 2 * j| < k := by rw [abs_lt]; omega
    exact_mod_cast this
  have hub_lt : ∀ r : Fin 2, |ub r| < ρ := by
    intro r
    have heq : |ub r| = 1 - 2 * distInt (x r) := by
      have : ub r = -(1 + 2 * (⌊x r⌋ : ℝ) - 2 * x r) := by dsimp [ub, fl]; ring
      rw [this, abs_neg, abs_one_add_two_floor_sub_two_mul]
    rw [heq, ← hρ_id]
    fin_cases r
    · dsimp [x, Q, I_pos]; linarith [hgt0]
    · dsimp [x, Q, I_pos]; linarith [hgt1]
  have hmem_open := hmulti (fun _ ↦ u₀) (ub 0) (ub 1) (fun _ _ ↦ hu₀_lt) (hub_lt 0) (hub_lt 1)
  have hNR_sum : (∑ i ∈ I_pos, (C₂ 0 i : ℝ)) = (N : ℝ) := by
    have : ((∑ i ∈ I_pos, C₂ 0 i : ℤ) : ℝ) = (N : ℝ) := by exact_mod_cast hN_Ipos.symm
    simpa using this
  have hrow0 : (∑ i ∈ I_pos, (C₂ 0 i : ℝ) * u₀) = (N : ℝ) * u₀ := by
    rw [← Finset.sum_mul, hNR_sum]
  have hrow_q : ∀ r : Fin 2, (∑ i ∈ I_pos, (q_nt i r : ℝ) * u₀) = (Q r : ℝ) * u₀ := by
    intro r
    rw [← Finset.sum_mul]
    have : (∑ i ∈ I_pos, (q_nt i r : ℝ)) = (Q r : ℝ) := by dsimp [Q]; push_cast; rfl
    rw [this]
  rw [hrow0, hrow_q 0, hrow_q 1] at hmem_open
  have hmem_par : ![(N : ℝ) * u₀, (Q 0 : ℝ) * u₀ + ub 0 + ((0 : ℤ) : ℝ) * ub 1,
      (Q 1 : ℝ) * u₀ + ((1 : ℤ) : ℝ) * ub 1] ∈ fullParityCoset C₂ := by
    rw [← hpar_tile]
    refine ⟨![-j, -(fl 0) - 1, -(fl 1) - 1], fun s ↦ ?_⟩
    fin_cases s
    · dsimp [u₀]; rw [zonotopeParity_tileMatrix3D_zero]; push_cast; field_simp [ne_of_gt hNR]; ring
    · change (Q 0 : ℝ) * u₀ + ub 0 + ((0 : ℤ) : ℝ) * ub 1 =
        ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (0 : Fin 2).succ +
          2 * (-(fl 0) - 1) : ℤ) : ℝ)
      rw [zonotopeParity_tileMatrix3D_succ]
      dsimp [u₀, ub, x]; push_cast; field_simp [ne_of_gt hNR]; ring
    · change (Q 1 : ℝ) * u₀ + ((1 : ℤ) : ℝ) * ub 1 =
        ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (1 : Fin 2).succ +
          2 * (-(fl 1) - 1) : ℤ) : ℝ)
      rw [zonotopeParity_tileMatrix3D_succ]
      dsimp [u₀, ub, x]; push_cast; field_simp [ne_of_gt hNR]; ring
  have hhit : _ ∈ fullParityCoset C₂ ∩ openZonotope ρ C₂ := ⟨hmem_par, hmem_open⟩
  rw [hdisj₂] at hhit
  exact hhit

/-- Coordinate-1 symmetric companion to `fourColCompression_std_pinch_eq_zero`: if coordinate `0`
is strictly above `kp / N` while coordinate `1` pinches at `kp / N`, then `A * Q 1 - N * q 1 = 0`. -/
lemma fourColCompression_std_pinch1_eq_zero
    {N k kp A : ℤ} (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    (hA1 : 1 ≤ A) (hA2 : A ≤ N - 1)
    {q Q : Fin 2 → ℤ}
    (hdisj : fullParityCoset (fourColCompression A N q Q ![1, 0] ![0, 1]) ∩
      openZonotope ((k : ℝ) / (N : ℝ)) (fourColCompression A N q Q ![1, 0] ![0, 1]) = ∅)
    {j : ℤ} (hj1 : kp < j) (hj2 : j < N - kp)
    (hopen0 : (kp : ℝ) / (N : ℝ) < distInt (((j * Q 0 : ℤ) : ℝ) / (N : ℝ)))
    (hpinch1 : distInt (((j * Q 1 : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ)) :
    A * Q 1 - N * q 1 = 0 := by
  let q_sw : Fin 2 → ℤ := ![q 1, q 0]
  let Q_sw : Fin 2 → ℤ := ![Q 1, Q 0]
  have hdisj_sw : fullParityCoset (fourColCompression A N q_sw Q_sw ![1, 0] ![0, 1]) ∩
      openZonotope ((k : ℝ) / (N : ℝ)) (fourColCompression A N q_sw Q_sw ![1, 0] ![0, 1]) = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hpar_sw ⟨u, hu_lt, htu⟩
    rw [fullParityCoset_fourColCompression] at hpar_sw
    rcases hpar_sw with ⟨z, hz⟩
    let t' : Fin 3 → ℝ := ![t 0, t 2, t 1]
    have ht'_par : t' ∈ fullParityCoset (fourColCompression A N q Q ![1, 0] ![0, 1]) := by
      rw [fullParityCoset_fourColCompression]
      refine ⟨![z 0, z 2, z 1], fun s ↦ ?_⟩
      fin_cases s
      · simpa [t', zonotopeParity_tileMatrix3D_zero] using hz 0
      · change t 2 = ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (0 : Fin 2).succ +
            2 * z 2 : ℤ) : ℝ)
        have h2 := hz 2
        change t 2 = ((zonotopeParity (tileMatrix3D N Q_sw ![1, 0] ![0, 1]) (1 : Fin 2).succ +
            2 * z 2 : ℤ) : ℝ) at h2
        rw [zonotopeParity_tileMatrix3D_succ] at h2 ⊢
        simpa [Q_sw] using h2
      · change t 1 = ((zonotopeParity (tileMatrix3D N Q ![1, 0] ![0, 1]) (1 : Fin 2).succ +
            2 * z 1 : ℤ) : ℝ)
        have h1 := hz 1
        change t 1 = ((zonotopeParity (tileMatrix3D N Q_sw ![1, 0] ![0, 1]) (0 : Fin 2).succ +
            2 * z 1 : ℤ) : ℝ) at h1
        rw [zonotopeParity_tileMatrix3D_succ] at h1 ⊢
        simpa [Q_sw] using h1
    have ht'_open : t' ∈ openZonotope ((k : ℝ) / (N : ℝ))
        (fourColCompression A N q Q ![1, 0] ![0, 1]) := by
      refine ⟨![u 0, u 1, u 3, u 2], fun i ↦ by fin_cases i <;> exact hu_lt _, fun s ↦ ?_⟩
      fin_cases s
      · have h0 := htu 0
        rw [Fin.sum_univ_four] at h0 ⊢
        dsimp [t', fourColCompression] at h0 ⊢
        linarith
      · have h2 := htu 2
        rw [Fin.sum_univ_four] at h2 ⊢
        dsimp [t', fourColCompression, q_sw, Q_sw] at h2 ⊢
        linarith
      · have h1 := htu 1
        rw [Fin.sum_univ_four] at h1 ⊢
        dsimp [t', fourColCompression, q_sw, Q_sw] at h1 ⊢
        linarith
    have hmem : t' ∈ fullParityCoset (fourColCompression A N q Q ![1, 0] ![0, 1]) ∩
        openZonotope ((k : ℝ) / (N : ℝ)) (fourColCompression A N q Q ![1, 0] ![0, 1]) :=
      ⟨ht'_par, ht'_open⟩
    rw [hdisj] at hmem
    exact hmem
  exact fourColCompression_std_pinch_eq_zero hk hkp hN_eq hA1 hA2 hdisj_sw hj1 hj2 hpinch1 hopen0

/-- **Rank-`≤ 1` Detuning Period & Width Bound (`ds = 1`, `3 ≤ k / gcd(k, kp)`)**:
for any standard (`h = 0, ds = 1`) HNF `3`D tile decomposition in `HnfTileRealizationBridge` with
`3 ≤ k / gcd(k, kp)` whose positive-column detuning vectors are pairwise collinear, let
`(v, P, M, p_nt)` be a common-slope decomposition (`Int.gcd (v 0) (v 1) = 1`,
`Q r = N * M r + P * v r`, `q_nt i r = C₂ 0 i * M r + p_nt i * v r`). Then
`d := ((Int.gcd P N : ℕ) : ℤ)` satisfies `1 ≤ d`, `d ≤ k`, `d * k < N`, and
`∃ i ∈ I_pos, C₂ 0 i * P - N * p_nt i ≠ 0`. -/
theorem rank_le_one_detuning_period_bound
    {n : ℕ} {N k kp : ℤ} (hk : 3 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    (hk₀_ge3 : 3 ≤ k / ((Int.gcd k kp : ℕ) : ℤ))
    {C₂ : Fin 3 → Fin n → ℤ} {t₂ : Fin 3 → ℤ} {q_nt : Fin n → Fin 2 → ℤ}
    (hC₂_nonneg : ∀ j : Fin n, 0 ≤ C₂ 0 j)
    (hbez : ∃ z : Fin n → ℤ, (∑ j : Fin n, C₂ 0 j * z j) = 1)
    (ht₂0 : t₂ 0 = k)
    (hdisj₂ : fullParityCoset C₂ ∩ openZonotope ((k : ℝ) / (N : ℝ)) C₂ = ∅)
    (ht₂_par : (fun s ↦ (t₂ s : ℝ)) ∈ fullParityCoset C₂)
    (hcard : 2 ≤ (Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j)).card)
    (hN_Ipos : N = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), C₂ 0 j)
    (hpar_tile : fullParityCoset
      (tileMatrix3D N (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
        ![1, 0] ![0, 1]) = fullParityCoset C₂)
    (hcl_tile : (fun s ↦ (t₂ s : ℝ)) ∈
      closedZonotope ((k : ℝ) / (N : ℝ))
        (tileMatrix3D N (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
          ![1, 0] ![0, 1]))
    (hmulti : ∀ (u_pos : Fin n → ℝ) (u_a u_b : ℝ),
      (∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i),
        |u_pos i| < (k : ℝ) / (N : ℝ)) →
      |u_a| < (k : ℝ) / (N : ℝ) → |u_b| < (k : ℝ) / (N : ℝ) →
      ![∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (C₂ 0 i : ℝ) * u_pos i,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (q_nt i 0 : ℝ) * u_pos i) +
          u_a + ((0 : ℤ) : ℝ) * u_b,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ C₂ 0 i), (q_nt i 1 : ℝ) * u_pos i) +
          ((1 : ℤ) : ℝ) * u_b] ∈ openZonotope ((k : ℝ) / (N : ℝ)) C₂)
    (hopen : ∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
      (∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), 0 ≤ μ j ∧ μ j ≤ 1) →
      (A : ℝ) = (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), μ j * (C₂ 0 j : ℝ)) →
      (∀ r : Fin 2, (q r : ℝ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), μ j * (q_nt j r : ℝ)) →
      openZonotope ((k : ℝ) / (N : ℝ))
        (fourColCompression A N q
          (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
          ![1, 0] ![0, 1]) ⊆
        openZonotope ((k : ℝ) / (N : ℝ)) C₂)
    {v : Fin 2 → ℤ} {P : ℤ} {M : Fin 2 → ℤ} {p_nt : Fin n → ℤ}
    (hv_cop : Int.gcd (v 0) (v 1) = 1)
    (hQ_dec : ∀ r : Fin 2,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r) = N * M r + P * v r)
    (_hq_dec : ∀ i ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), ∀ r : Fin 2,
      q_nt i r = C₂ 0 i * M r + p_nt i * v r) :
    let d : ℤ := ((Int.gcd P N : ℕ) : ℤ)
    1 ≤ d ∧ d ≤ k ∧ d * k < N ∧
    (∃ i ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), C₂ 0 i * P - N * p_nt i ≠ 0) := by
  classical
  intro d
  let I_pos := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j)
  let Q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt j r
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hk1 : 1 ≤ k := by omega
  rcases hbez with ⟨z, hz_all⟩
  have hz_Ipos : (∑ j ∈ I_pos, C₂ 0 j * z j) = 1 := by
    rw [← hz_all]
    refine Finset.sum_subset (Finset.subset_univ I_pos) (fun j _ hj_not ↦ ?_)
    have hlt1 : ¬ (1 ≤ C₂ 0 j) := by
      intro h1
      have hmem : j ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
      exact hj_not hmem
    have h0 : C₂ 0 j = 0 := by linarith [hC₂_nonneg j]
    rw [h0, zero_mul]
  have ht₂_tile_par : (fun s ↦ (t₂ s : ℝ)) ∈ fullParityCoset (tileMatrix3D N Q ![1, 0] ![0, 1]) := by
    rwa [hpar_tile]
  have hbot : ∀ r : Fin 2, (kp : ℝ) / (N : ℝ) ≤ distInt (((kp * Q r : ℤ) : ℝ) / (N : ℝ)) :=
    tile_std_boundary_distInt_ge hk1 hkp hN_eq ht₂0 ht₂_tile_par hcl_tile
  have hnot_dvd_Q : ∀ r : Fin 2, ¬ (N ∣ Q r) := by
    intro r ⟨m, hm⟩
    have hdist0 : distInt (((kp * Q r : ℤ) : ℝ) / (N : ℝ)) = 0 := by
      have heq : ((kp * Q r : ℤ) : ℝ) / (N : ℝ) = 0 + ((kp * m : ℤ) : ℝ) := by
        rw [hm]; push_cast; field_simp [ne_of_gt hNR]; ring
      rw [heq, distInt_add_int]
      unfold distInt; rw [Int.fract_zero]; norm_num
    have hkp_pos : (0 : ℝ) < (kp : ℝ) / (N : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < kp)) hNR
    linarith [hbot r]
  have hC_i_bounds : ∀ i ∈ I_pos, 1 ≤ C₂ 0 i ∧ C₂ 0 i ≤ N - 1 := by
    intro i hi
    have h1 : 1 ≤ C₂ 0 i := (Finset.mem_filter.mp hi).2
    have hex_other : ∃ j ∈ I_pos, j ≠ i := by
      by_contra hall
      push Not at hall
      have heq : I_pos = {i} := by
        ext j; simp only [Finset.mem_singleton]
        exact ⟨fun hj ↦ hall j hj, fun h ↦ h ▸ hi⟩
      have hcard' : 2 ≤ I_pos.card := hcard
      rw [heq, Finset.card_singleton] at hcard'
      omega
    rcases hex_other with ⟨j, hj, hji⟩
    have hj1 : 1 ≤ C₂ 0 j := (Finset.mem_filter.mp hj).2
    have hpair_sub : ({i, j} : Finset (Fin n)) ⊆ I_pos := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle_sum : C₂ 0 i + C₂ 0 j ≤ N := by
      rw [hN_Ipos, ← Finset.sum_pair hji.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun x _ _ ↦ hC₂_nonneg x)
    exact ⟨h1, by omega⟩
  have hC_i_disj : ∀ i ∈ I_pos,
      fullParityCoset (fourColCompression (C₂ 0 i) N (q_nt i) Q ![1, 0] ![0, 1]) ∩
        openZonotope ((k : ℝ) / (N : ℝ))
          (fourColCompression (C₂ 0 i) N (q_nt i) Q ![1, 0] ![0, 1]) = ∅ := by
    intro i hi
    let μ : Fin n → ℝ := fun j ↦ if j = i then 1 else 0
    have hμ : ∀ j ∈ I_pos, 0 ≤ μ j ∧ μ j ≤ 1 := by
      intro j _; dsimp [μ]; split_ifs <;> constructor <;> norm_num
    have hA_μ : ((C₂ 0 i : ℤ) : ℝ) = ∑ j ∈ I_pos, μ j * (C₂ 0 j : ℝ) := by
      dsimp [μ]; simp_rw [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq']; simp [hi]
    have hq_μ : ∀ r : Fin 2, (q_nt i r : ℝ) = ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ) := by
      intro r; dsimp [μ]; simp_rw [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq']; simp [hi]
    have hsub := hopen (C₂ 0 i) (q_nt i) μ hμ hA_μ hq_μ
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hpar hopen_t
    rw [fullParityCoset_fourColCompression, hpar_tile] at hpar
    have hmem : t ∈ fullParityCoset C₂ ∩ openZonotope ((k : ℝ) / (N : ℝ)) C₂ :=
      ⟨hpar, hsub hopen_t⟩
    rw [hdisj₂] at hmem
    exact hmem
  -- Single-coordinate pinch at any interior `j` is impossible
  have hno_single_pinch : ∀ j : ℤ, kp < j → j < N - kp →
      ¬ (distInt (((j * Q 0 : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ) ∧
         (kp : ℝ) / (N : ℝ) < distInt (((j * Q 1 : ℤ) : ℝ) / (N : ℝ))) ∧
      ¬ ((kp : ℝ) / (N : ℝ) < distInt (((j * Q 0 : ℤ) : ℝ) / (N : ℝ)) ∧
         distInt (((j * Q 1 : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ)) := by
    intro j hj1 hj2
    constructor
    · rintro ⟨hp0, ho1⟩
      have hW0 : ∀ i ∈ I_pos, C₂ 0 i * Q 0 = N * q_nt i 0 := by
        intro i hi
        have h := fourColCompression_std_pinch_eq_zero hk1 hkp hN_eq (hC_i_bounds i hi).1
          (hC_i_bounds i hi).2 (hC_i_disj i hi) hj1 hj2 hp0 ho1
        linarith
      apply hnot_dvd_Q 0
      refine ⟨∑ i ∈ I_pos, q_nt i 0 * z i, ?_⟩
      calc
        Q 0 = (∑ i ∈ I_pos, C₂ 0 i * z i) * Q 0 := by rw [hz_Ipos, one_mul]
        _ = ∑ i ∈ I_pos, (C₂ 0 i * Q 0) * z i := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ I_pos, (N * q_nt i 0) * z i :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hW0 i hi]
        _ = N * ∑ i ∈ I_pos, q_nt i 0 * z i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    · rintro ⟨ho0, hp1⟩
      have hW1 : ∀ i ∈ I_pos, C₂ 0 i * Q 1 = N * q_nt i 1 := by
        intro i hi
        have h := fourColCompression_std_pinch1_eq_zero hk1 hkp hN_eq (hC_i_bounds i hi).1
          (hC_i_bounds i hi).2 (hC_i_disj i hi) hj1 hj2 ho0 hp1
        linarith
      apply hnot_dvd_Q 1
      refine ⟨∑ i ∈ I_pos, q_nt i 1 * z i, ?_⟩
      calc
        Q 1 = (∑ i ∈ I_pos, C₂ 0 i * z i) * Q 1 := by rw [hz_Ipos, one_mul]
        _ = ∑ i ∈ I_pos, (C₂ 0 i * Q 1) * z i := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ I_pos, (N * q_nt i 1) * z i :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hW1 i hi]
        _ = N * ∑ i ∈ I_pos, q_nt i 1 * z i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hd_pos : 1 ≤ d := by
    have : 0 < d := by
      dsimp [d]; exact_mod_cast Nat.gcd_pos_of_pos_right P.natAbs (Int.natAbs_pos.mpr (by omega))
    omega
  have hd_dvd_P : d ∣ P := Int.gcd_dvd_left P N
  have hd_dvd_N : d ∣ N := Int.gcd_dvd_right P N
  have hd_lt_N : d < N := by
    have hd_le : d ≤ N := Int.le_of_dvd hN_pos hd_dvd_N
    by_contra hge
    have hd_eq : d = N := by omega
    have hN_P : N ∣ P := hd_eq ▸ hd_dvd_P
    rcases hN_P with ⟨mP, hmP⟩
    apply hnot_dvd_Q 0
    refine ⟨M 0 + mP * v 0, ?_⟩
    have hQ0 : Q 0 = N * M 0 + P * v 0 := hQ_dec 0
    rw [hQ0, hmP]; ring
  have hex_u_nz : ∃ i ∈ I_pos, C₂ 0 i * P - N * p_nt i ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hN_P : N ∣ P := by
      refine ⟨∑ i ∈ I_pos, p_nt i * z i, ?_⟩
      calc
        P = (∑ i ∈ I_pos, C₂ 0 i * z i) * P := by rw [hz_Ipos, one_mul]
        _ = ∑ i ∈ I_pos, (C₂ 0 i * P) * z i := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ I_pos, (N * p_nt i) * z i :=
          Finset.sum_congr rfl fun i hi ↦ by rw [sub_eq_zero.mp (hall0 i hi)]
        _ = N * ∑ i ∈ I_pos, p_nt i * z i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hdvd_nat : N.natAbs ∣ Int.gcd P N :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hN_P) (dvd_refl _)
    have hN_eq_nat : ((N.natAbs : ℕ) : ℤ) = N := Int.natAbs_of_nonneg (le_of_lt hN_pos)
    have hN_dvd_d : N ∣ d := hN_eq_nat ▸ Int.ofNat_dvd.mpr hdvd_nat
    have hN_le_d : N ≤ d := Int.le_of_dvd (by omega) hN_dvd_d
    omega
  -- Set up reduced `(g₀, k₀, kp₀, N₀)` and `(N₁, P₁)`
  let g₀ : ℤ := ((Int.gcd k kp : ℕ) : ℤ)
  have hg₀_pos : 0 < g₀ := by
    dsimp [g₀]; exact_mod_cast Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega : k ≠ 0))
  have hgk : g₀ ∣ k := Int.gcd_dvd_left k kp
  have hgkp : g₀ ∣ kp := Int.gcd_dvd_right k kp
  let k₀ : ℤ := k / g₀
  let kp₀ : ℤ := kp / g₀
  have hk_dec : k = g₀ * k₀ := (Int.mul_ediv_cancel' hgk).symm
  have hkp_dec : kp = g₀ * kp₀ := (Int.mul_ediv_cancel' hgkp).symm
  let N₀ : ℤ := k₀ + 2 * kp₀
  have hN_g₀ : N = g₀ * N₀ := by dsimp [N₀]; linarith
  have hcop_k₀_kp₀ : Int.gcd k₀ kp₀ = 1 := by
    have hmul : Int.gcd (g₀ * k₀) (g₀ * kp₀) = g₀.natAbs * Int.gcd k₀ kp₀ :=
      Int.gcd_mul_left g₀ k₀ kp₀
    rw [← hk_dec, ← hkp_dec] at hmul
    have hZ : g₀ = g₀ * ((Int.gcd k₀ kp₀ : ℕ) : ℤ) := by
      calc
        g₀ = ((Int.gcd k kp : ℕ) : ℤ) := rfl
        _ = ((g₀.natAbs * Int.gcd k₀ kp₀ : ℕ) : ℤ) := by rw [hmul]
        _ = g₀ * ((Int.gcd k₀ kp₀ : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Int.natAbs_of_nonneg (le_of_lt hg₀_pos)]
    have h1 : ((Int.gcd k₀ kp₀ : ℕ) : ℤ) = 1 := by
      have : g₀ * (((Int.gcd k₀ kp₀ : ℕ) : ℤ) - 1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hg₀_pos)
      linarith
    exact_mod_cast h1
  have hcop_kp₀_N₀ : Int.gcd kp₀ N₀ = 1 := by
    have heq := gcd_k_kp_eq_gcd_kp_N (rfl : N₀ = k₀ + 2 * kp₀)
    rwa [← heq]
  let N₁ : ℤ := N / d
  let P₁ : ℤ := P / d
  have hN_d : N = d * N₁ := (Int.mul_ediv_cancel' hd_dvd_N).symm
  have hP_d : P = d * P₁ := (Int.mul_ediv_cancel' hd_dvd_P).symm
  have hcop_P₁_N₁ : Int.gcd P₁ N₁ = 1 := by
    have hmul : Int.gcd (d * P₁) (d * N₁) = d.natAbs * Int.gcd P₁ N₁ :=
      Int.gcd_mul_left d P₁ N₁
    rw [← hP_d, ← hN_d] at hmul
    have hZ : d = d * ((Int.gcd P₁ N₁ : ℕ) : ℤ) := by
      calc
        d = ((Int.gcd P N : ℕ) : ℤ) := rfl
        _ = ((d.natAbs * Int.gcd P₁ N₁ : ℕ) : ℤ) := by rw [hmul]
        _ = d * ((Int.gcd P₁ N₁ : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Int.natAbs_of_nonneg (by omega)]
    have h1 : ((Int.gcd P₁ N₁ : ℕ) : ℤ) = 1 := by
      have : d * (((Int.gcd P₁ N₁ : ℕ) : ℤ) - 1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (by omega : d ≠ 0)
      linarith
    exact_mod_cast h1
  have hN₁_ge2 : 2 ≤ N₁ := by
    have : d * 1 < d * N₁ := by linarith
    have := lt_of_mul_lt_mul_left this (by omega : 0 ≤ d)
    omega
  -- Prove `k < N₁` (`d * k < N`)
  have hk_lt_N₁ : k < N₁ := by
    by_contra hN₁_le_k
    push Not at hN₁_le_k
    by_cases hN₁_eq_k : N₁ = k
    · -- `N = d * k` implies `2 * kp₀ = (d - 1) * k₀`, forcing `k₀ ∣ 2`, contradiction
      have h2kp₀ : 2 * kp₀ = (d - 1) * k₀ := by
        have h1 : g₀ * (2 * kp₀) = g₀ * ((d - 1) * k₀) := by
          have hN_dk : N = d * k := by rw [hN_d, hN₁_eq_k]
          calc
            g₀ * (2 * kp₀) = 2 * (g₀ * kp₀) := by ring
            _ = 2 * kp := by rw [← hkp_dec]
            _ = (d - 1) * k := by linarith
            _ = g₀ * ((d - 1) * k₀) := by rw [hk_dec]; ring
        exact mul_left_cancel₀ (ne_of_gt hg₀_pos) h1
      have hk₀_dvd_2kp₀ : k₀ ∣ 2 * kp₀ := ⟨d - 1, by linarith⟩
      have hbez_k₀ : (1 : ℤ) = k₀ * Int.gcdA k₀ kp₀ + kp₀ * Int.gcdB k₀ kp₀ := by
        have h := Int.gcd_eq_gcd_ab k₀ kp₀
        rw [hcop_k₀_kp₀] at h; simpa using h
      have hk₀_dvd_2 : k₀ ∣ 2 := by
        rcases hk₀_dvd_2kp₀ with ⟨c, hc⟩
        refine ⟨2 * Int.gcdA k₀ kp₀ + c * Int.gcdB k₀ kp₀, ?_⟩
        calc
          (2 : ℤ) = 2 * (k₀ * Int.gcdA k₀ kp₀ + kp₀ * Int.gcdB k₀ kp₀) := by
            rw [← hbez_k₀]; ring
          _ = 2 * k₀ * Int.gcdA k₀ kp₀ + (2 * kp₀) * Int.gcdB k₀ kp₀ := by ring
          _ = k₀ * (2 * Int.gcdA k₀ kp₀ + c * Int.gcdB k₀ kp₀) := by rw [hc]; ring
      have hk₀_le2 : k₀ ≤ 2 := Int.le_of_dvd (by decide) hk₀_dvd_2
      dsimp [k₀, g₀] at hk₀_le2
      omega
    · -- `2 ≤ N₁ ≤ k - 1`: slice `j₁ = kp + N₁` forces `Q r ≡ ± 1 (mod N₀)`, then `j₂ = kp + g₀` hits!
      have hN₁_lt_k : N₁ ≤ k - 1 := by omega
      let j₁ : ℤ := kp + N₁
      have hj₁_lo : kp < j₁ := by omega
      have hj₁_hi : j₁ < N - kp := by omega
      have hj₁_dist : ∀ r : Fin 2,
          distInt (((j₁ * Q r : ℤ) : ℝ) / (N : ℝ)) =
            distInt (((kp * Q r : ℤ) : ℝ) / (N : ℝ)) := by
        intro r
        have hdvd_diff : j₁ * Q r = kp * Q r + N * (N₁ * M r + P₁ * v r) := by
          have hQr : Q r = N * M r + P * v r := hQ_dec r
          dsimp [j₁]
          calc
            (kp + N₁) * Q r = kp * Q r + N₁ * (N * M r + (d * P₁) * v r) := by
              rw [hQr, hP_d]; ring
            _ = kp * Q r + N * (N₁ * M r) + (d * N₁) * (P₁ * v r) := by ring
            _ = kp * Q r + N * (N₁ * M r + P₁ * v r) := by rw [← hN_d]; ring
        have hfrac : ((j₁ * Q r : ℤ) : ℝ) / (N : ℝ) =
            ((kp * Q r : ℤ) / (N : ℝ)) + ((N₁ * M r + P₁ * v r : ℤ) : ℝ) := by
          rw [hdvd_diff]; push_cast; field_simp [ne_of_gt hNR]
        rw [hfrac, distInt_add_int]
      have hge0 : (kp : ℝ) / (N : ℝ) ≤ distInt (((j₁ * Q 0 : ℤ) : ℝ) / (N : ℝ)) := by
        rw [hj₁_dist 0]; exact hbot 0
      have hge1 : (kp : ℝ) / (N : ℝ) ≤ distInt (((j₁ * Q 1 : ℤ) : ℝ) / (N : ℝ)) := by
        rw [hj₁_dist 1]; exact hbot 1
      have hboth_eq : ∀ r : Fin 2,
          distInt (((kp * Q r : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ) := by
        have hsp := hno_single_pinch j₁ hj₁_lo hj₁_hi
        by_cases he0 : distInt (((j₁ * Q 0 : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ)
        · have he1 : distInt (((j₁ * Q 1 : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ) := by
            by_contra hne1
            exact hsp.1 ⟨he0, lt_of_le_of_ne hge1 (Ne.symm hne1)⟩
          intro r; fin_cases r
          · dsimp; rw [← hj₁_dist 0]; exact he0
          · dsimp; rw [← hj₁_dist 1]; exact he1
        · have hgt0 : (kp : ℝ) / (N : ℝ) < distInt (((j₁ * Q 0 : ℤ) : ℝ) / (N : ℝ)) :=
            lt_of_le_of_ne hge0 (Ne.symm he0)
          by_cases he1 : distInt (((j₁ * Q 1 : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) / (N : ℝ)
          · exact False.elim (hsp.2 ⟨hgt0, he1⟩)
          · exact False.elim (tile_std_no_interior_both_gt hk1 hkp hN_eq hdisj₂ hN_Ipos
              hpar_tile hmulti hj₁_lo hj₁_hi hgt0 (lt_of_le_of_ne hge1 (Ne.symm he1)))
      -- From `distInt (kp * Q r / N) = kp / N`, extract `ε_r ∈ {1, -1}` with `N₀ ∣ (Q r - ε_r)`
      have hQ_pm1 : ∀ r : Fin 2, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ l : ℤ, Q r = ε + N₀ * l := by
        intro r
        have hmul_eq : (N : ℝ) * distInt (((kp * Q r : ℤ) : ℝ) / (N : ℝ)) = (kp : ℝ) := by
          rw [hboth_eq r, mul_div_cancel₀ _ (ne_of_gt hNR)]
        rw [mul_distInt_int_div_eq hN_pos] at hmul_eq
        have hmin_eq : min ((kp * Q r) % N) (N - (kp * Q r) % N) = kp := by exact_mod_cast hmul_eq
        have hrem_cases : (kp * Q r) % N = kp ∨ (kp * Q r) % N = N - kp := by
          by_cases hle : (kp * Q r) % N ≤ N - (kp * Q r) % N
          · rw [min_eq_left hle] at hmin_eq; exact Or.inl hmin_eq
          · push Not at hle; rw [min_eq_right (le_of_lt hle)] at hmin_eq; exact Or.inr (by omega)
        have hbez_kp₀ : (1 : ℤ) = kp₀ * Int.gcdA kp₀ N₀ + N₀ * Int.gcdB kp₀ N₀ := by
          have h := Int.gcd_eq_gcd_ab kp₀ N₀
          rw [hcop_kp₀_N₀] at h; simpa using h
        rcases hrem_cases with hpos_rem | hneg_rem
        · have hN_dvd : N ∣ kp * (Q r - 1) := by
            have : (kp * (Q r - 1)) % N = 0 := by
              have hexp : kp * (Q r - 1) = kp * Q r - kp := by ring
              have hdiv := Int.mul_ediv_add_emod (kp * Q r) N
              rw [hpos_rem] at hdiv
              have hq_mul : kp * (Q r - 1) = N * ((kp * Q r) / N) := by linarith
              rw [hq_mul, Int.mul_emod_right]
            exact Int.dvd_of_emod_eq_zero this
          rcases hN_dvd with ⟨c, hc⟩
          have hN₀_kp₀ : kp₀ * (Q r - 1) = N₀ * c := by
            have : g₀ * (kp₀ * (Q r - 1)) = g₀ * (N₀ * c) := by
              calc
                g₀ * (kp₀ * (Q r - 1)) = (g₀ * kp₀) * (Q r - 1) := by ring
                _ = kp * (Q r - 1) := by rw [← hkp_dec]
                _ = N * c := hc
                _ = g₀ * (N₀ * c) := by rw [hN_g₀]; ring
            exact mul_left_cancel₀ (ne_of_gt hg₀_pos) this
          refine ⟨1, Or.inl rfl, c * Int.gcdA kp₀ N₀ + (Q r - 1) * Int.gcdB kp₀ N₀, ?_⟩
          have h1 : Q r - 1 = N₀ * (c * Int.gcdA kp₀ N₀ + (Q r - 1) * Int.gcdB kp₀ N₀) := by
            calc
              Q r - 1 = (Q r - 1) * (kp₀ * Int.gcdA kp₀ N₀ + N₀ * Int.gcdB kp₀ N₀) := by
                rw [← hbez_kp₀]; ring
              _ = (kp₀ * (Q r - 1)) * Int.gcdA kp₀ N₀ + N₀ * ((Q r - 1) * Int.gcdB kp₀ N₀) := by
                ring
              _ = N₀ * (c * Int.gcdA kp₀ N₀ + (Q r - 1) * Int.gcdB kp₀ N₀) := by
                rw [hN₀_kp₀]; ring
          linarith
        · have hN_dvd : N ∣ kp * (Q r + 1) := by
            have hdiv := Int.mul_ediv_add_emod (kp * Q r) N
            rw [hneg_rem] at hdiv
            refine ⟨(kp * Q r) / N + 1, ?_⟩
            linarith
          rcases hN_dvd with ⟨c, hc⟩
          have hN₀_kp₀ : kp₀ * (Q r + 1) = N₀ * c := by
            have : g₀ * (kp₀ * (Q r + 1)) = g₀ * (N₀ * c) := by
              calc
                g₀ * (kp₀ * (Q r + 1)) = (g₀ * kp₀) * (Q r + 1) := by ring
                _ = kp * (Q r + 1) := by rw [← hkp_dec]
                _ = N * c := hc
                _ = g₀ * (N₀ * c) := by rw [hN_g₀]; ring
            exact mul_left_cancel₀ (ne_of_gt hg₀_pos) this
          refine ⟨-1, Or.inr rfl, c * Int.gcdA kp₀ N₀ + (Q r + 1) * Int.gcdB kp₀ N₀, ?_⟩
          have h1 : Q r + 1 = N₀ * (c * Int.gcdA kp₀ N₀ + (Q r + 1) * Int.gcdB kp₀ N₀) := by
            calc
              Q r + 1 = (Q r + 1) * (kp₀ * Int.gcdA kp₀ N₀ + N₀ * Int.gcdB kp₀ N₀) := by
                rw [← hbez_kp₀]; ring
              _ = (kp₀ * (Q r + 1)) * Int.gcdA kp₀ N₀ + N₀ * ((Q r + 1) * Int.gcdB kp₀ N₀) := by
                ring
              _ = N₀ * (c * Int.gcdA kp₀ N₀ + (Q r + 1) * Int.gcdB kp₀ N₀) := by
                rw [hN₀_kp₀]; ring
          linarith
      -- Now evaluate interior slice `j₂ := kp + g₀`!
      let j₂ : ℤ := kp + g₀
      have hk_ge_3g₀ : 3 * g₀ ≤ k := by
        rw [hk_dec]
        have : 3 ≤ k₀ := hk₀_ge3
        nlinarith
      have hj₂_lo : kp < j₂ := by dsimp [j₂]; omega
      have hj₂_hi : j₂ < N - kp := by dsimp [j₂]; omega
      have hj₂_gt : ∀ r : Fin 2,
          (kp : ℝ) / (N : ℝ) < distInt (((j₂ * Q r : ℤ) : ℝ) / (N : ℝ)) := by
        intro r
        rcases hQ_pm1 r with ⟨ε, hε, l, hl⟩
        have hj₂_mod : j₂ * Q r = ε * j₂ + N * ((kp₀ + 1) * l) := by
          dsimp [j₂]
          rw [hl, hN_g₀, hkp_dec]
          ring
        have hdist_eq : distInt (((j₂ * Q r : ℤ) : ℝ) / (N : ℝ)) =
            distInt (((j₂ : ℤ) : ℝ) / (N : ℝ)) := by
          have hfrac : ((j₂ * Q r : ℤ) : ℝ) / (N : ℝ) =
              ((ε * j₂ : ℤ) : ℝ) / (N : ℝ) + (((kp₀ + 1) * l : ℤ) : ℝ) := by
            rw [hj₂_mod]; push_cast; field_simp [ne_of_gt hNR]
          rw [hfrac, distInt_add_int]
          rcases hε with rfl | rfl
          · simp
          · have : ((-1 * j₂ : ℤ) : ℝ) / (N : ℝ) = -(((j₂ : ℤ) : ℝ) / (N : ℝ)) := by
              push_cast; ring
            rw [this, distInt_neg]
        rw [hdist_eq]
        have h2j₂_lt : 2 * j₂ < N := by dsimp [j₂]; omega
        have hmul_j₂ : (N : ℝ) * distInt (((j₂ : ℤ) : ℝ) / (N : ℝ)) = (j₂ : ℝ) := by
          rw [mul_distInt_int_div_eq hN_pos]
          have hrem : j₂ % N = j₂ := Int.emod_eq_of_lt (by dsimp [j₂]; omega) (by omega)
          rw [hrem, min_eq_left (by omega)]
        have hltR : (N : ℝ) * ((kp : ℝ) / (N : ℝ)) <
            (N : ℝ) * distInt (((j₂ : ℤ) : ℝ) / (N : ℝ)) := by
          rw [mul_div_cancel₀ _ (ne_of_gt hNR), hmul_j₂]
          exact_mod_cast hj₂_lo
        exact lt_of_mul_lt_mul_left hltR (le_of_lt hNR)
      exact tile_std_no_interior_both_gt hk1 hkp hN_eq hdisj₂ hN_Ipos hpar_tile hmulti
        hj₂_lo hj₂_hi (hj₂_gt 0) (hj₂_gt 1)
  have hdk_lt_N : d * k < N := by
    rw [hN_d]
    exact mul_lt_mul_of_pos_left hk_lt_N₁ (by omega : 0 < d)
  -- Finally, prove `d ≤ k` from `hbot` and `k < N₁`
  have hd_le_k : d ≤ k := by
    let Q' : Fin 2 → ℤ := fun r ↦ N₁ * M r + P₁ * v r
    have hQ_dQ' : ∀ r : Fin 2, Q r = d * Q' r := by
      intro r
      have hQr : Q r = N * M r + P * v r := hQ_dec r
      dsimp [Q']
      rw [hQr, hN_d, hP_d]; ring
    let s_fn : Fin 2 → ℤ := fun r ↦ min ((kp * Q' r) % N₁) (N₁ - (kp * Q' r) % N₁)
    have hN₁_pos : 0 < N₁ := by omega
    have hds_ge_kp : ∀ r : Fin 2, kp ≤ d * s_fn r := by
      intro r
      have h1 : (kp : ℝ) ≤ (N : ℝ) * distInt (((kp * Q r : ℤ) : ℝ) / (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (hbot r) (le_of_lt hNR)
        rwa [mul_div_cancel₀ _ (ne_of_gt hNR)] at this
      have hfrac : ((kp * Q r : ℤ) : ℝ) / (N : ℝ) = ((kp * Q' r : ℤ) : ℝ) / (N₁ : ℝ) := by
        rw [hQ_dQ' r, hN_d]; push_cast
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        have hN₁R : (N₁ : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN₁_pos)
        field_simp [hdR, hN₁R]
      rw [hfrac, hN_d, Int.cast_mul, mul_assoc, mul_distInt_int_div_eq hN₁_pos] at h1
      exact_mod_cast h1
    have h2s_le : ∀ r : Fin 2, 2 * s_fn r ≤ N₁ := by
      intro r
      have hle1 : s_fn r ≤ (kp * Q' r) % N₁ := min_le_left _ _
      have hle2 : s_fn r ≤ N₁ - (kp * Q' r) % N₁ := min_le_right _ _
      omega
    by_cases hstrict : 2 * s_fn 0 < N₁ ∨ 2 * s_fn 1 < N₁
    · rcases hstrict with hs0 | hs1
      · have h1 : 2 * kp ≤ d * (2 * s_fn 0) := by linarith [hds_ge_kp 0]
        have h2 : d * (2 * s_fn 0) ≤ d * (N₁ - 1) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h3 : d * (N₁ - 1) = N - d := by rw [hN_d]; ring
        omega
      · have h1 : 2 * kp ≤ d * (2 * s_fn 1) := by linarith [hds_ge_kp 1]
        have h2 : d * (2 * s_fn 1) ≤ d * (N₁ - 1) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h3 : d * (N₁ - 1) = N - d := by rw [hN_d]; ring
        omega
    · push Not at hstrict
      let m : ℤ := s_fn 0
      have hN₁_2m : N₁ = 2 * m := by dsimp [m]; linarith [h2s_le 0, hstrict.1]
      have hm_pos : 1 ≤ m := by omega
      have hs1_m : s_fn 1 = m := by linarith [h2s_le 1, hstrict.2, hN₁_2m]
      have hrem_eq_m : ∀ r : Fin 2, (kp * Q' r) % N₁ = m := by
        intro r
        have hs_r : s_fn r = m := by
          fin_cases r
          · rfl
          · dsimp; exact hs1_m
        dsimp [s_fn] at hs_r
        have h1 : m ≤ (kp * Q' r) % N₁ := by rw [← hs_r]; exact min_le_left _ _
        have h2 : m ≤ N₁ - (kp * Q' r) % N₁ := by rw [← hs_r]; exact min_le_right _ _
        omega
      have hm_dvd_Q' : ∀ r : Fin 2, m ∣ kp * Q' r := by
        intro r
        have hdiv := Int.mul_ediv_add_emod (kp * Q' r) N₁
        rw [hrem_eq_m r] at hdiv
        refine ⟨2 * ((kp * Q' r) / N₁) + 1, ?_⟩
        calc
          kp * Q' r = N₁ * ((kp * Q' r) / N₁) + m := hdiv.symm
          _ = (2 * m) * ((kp * Q' r) / N₁) + m := by rw [hN₁_2m]
          _ = m * (2 * ((kp * Q' r) / N₁) + 1) := by ring
      have hm_dvd_v : ∀ r : Fin 2, m ∣ kp * P₁ * v r := by
        intro r
        rcases hm_dvd_Q' r with ⟨c, hc⟩
        have hexp : kp * P₁ * v r = kp * Q' r - m * (2 * kp * M r) := by
          dsimp [Q']; rw [hN₁_2m]; ring
        rw [hexp, hc]
        exact ⟨c - 2 * kp * M r, by ring⟩
      have hm_dvd_kpP₁ : m ∣ kp * P₁ := by
        have hbez_v : (1 : ℤ) = v 0 * Int.gcdA (v 0) (v 1) + v 1 * Int.gcdB (v 0) (v 1) := by
          have h := Int.gcd_eq_gcd_ab (v 0) (v 1)
          rw [hv_cop] at h; simpa using h
        have hid : kp * P₁ =
            (kp * P₁ * v 0) * Int.gcdA (v 0) (v 1) + (kp * P₁ * v 1) * Int.gcdB (v 0) (v 1) := by
          calc
            kp * P₁ = kp * P₁ * (v 0 * Int.gcdA (v 0) (v 1) + v 1 * Int.gcdB (v 0) (v 1)) := by
              rw [← hbez_v]; ring
            _ = (kp * P₁ * v 0) * Int.gcdA (v 0) (v 1) +
                (kp * P₁ * v 1) * Int.gcdB (v 0) (v 1) := by ring
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_left (hm_dvd_v 0) _) (dvd_mul_of_dvd_left (hm_dvd_v 1) _)
      have hm_dvd_kp : m ∣ kp := by
        have hbez_P₁ : (1 : ℤ) = P₁ * Int.gcdA P₁ N₁ + N₁ * Int.gcdB P₁ N₁ := by
          have h := Int.gcd_eq_gcd_ab P₁ N₁
          rw [hcop_P₁_N₁] at h; simpa using h
        rcases hm_dvd_kpP₁ with ⟨c, hc⟩
        refine ⟨c * Int.gcdA P₁ N₁ + 2 * kp * Int.gcdB P₁ N₁, ?_⟩
        calc
          kp = kp * (P₁ * Int.gcdA P₁ N₁ + N₁ * Int.gcdB P₁ N₁) := by rw [← hbez_P₁]; ring
          _ = (kp * P₁) * Int.gcdA P₁ N₁ + kp * (2 * m) * Int.gcdB P₁ N₁ := by rw [hN₁_2m]; ring
          _ = m * (c * Int.gcdA P₁ N₁ + 2 * kp * Int.gcdB P₁ N₁) := by rw [hc]; ring
      have hm_dvd_k : m ∣ k := by
        have hm_N : m ∣ N := ⟨2 * d, by rw [hN_d, hN₁_2m]; ring⟩
        have hk_sub : k = N - 2 * kp := by omega
        rw [hk_sub]
        exact dvd_sub hm_N (dvd_mul_of_dvd_right hm_dvd_kp 2)
      have hm_dvd_g₀ : m ∣ g₀ := by
        have hm_nat : m.natAbs ∣ Int.gcd k kp :=
          Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hm_dvd_k) (Int.natAbs_dvd_natAbs.mpr hm_dvd_kp)
        have hm_eq : ((m.natAbs : ℕ) : ℤ) = m := Int.natAbs_of_nonneg (by omega)
        exact hm_eq ▸ Int.ofNat_dvd.mpr hm_nat
      have hm_le_g₀ : m ≤ g₀ := Int.le_of_dvd hg₀_pos hm_dvd_g₀
      have hk_ge_3m : 3 * m ≤ k := by
        have hk_ge_3g₀ : 3 * g₀ ≤ k := by
          rw [hk_dec]; have : 3 ≤ k₀ := hk₀_ge3; nlinarith
        linarith
      omega
  exact ⟨hd_pos, hd_le_k, hdk_lt_N, hex_u_nz⟩

/-- **Unconditional Rank-`≤ 1` Coprime-Period Realization (`ds = 1`, `Int.gcd P N = 1`)**:
across **all** `N` (arbitrary number of prime factors), whenever a standard (`h = 0, ds = 1`) HNF
`3`D tile decomposition has pairwise collinear detuning vectors with `Int.gcd P N = 1`,
`(k : ℝ) / (2 * N) ∈ lonelyRunnerSpectrum 1 4`. -/
theorem hnfTile_realization_of_rank_le_one_coprime_period
    {n : ℕ} {N k kp : ℤ} (hk : 1 ≤ k) (hkp : 1 ≤ kp) (hN_eq : N = k + 2 * kp)
    {C₂ : Fin 3 → Fin n → ℤ} {t₂ : Fin 3 → ℤ} {q_nt : Fin n → Fin 2 → ℤ}
    (hC₂_nonneg : ∀ j : Fin n, 0 ≤ C₂ 0 j)
    (hdisj₂ : fullParityCoset C₂ ∩ openZonotope ((k : ℝ) / (N : ℝ)) C₂ = ∅)
    (ht₂_par : (fun s ↦ (t₂ s : ℝ)) ∈ fullParityCoset C₂)
    (hcard : 2 ≤ (Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j)).card)
    (hN_Ipos : N = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), C₂ 0 j)
    (hpar_tile : fullParityCoset
      (tileMatrix3D N (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
        ![1, 0] ![0, 1]) = fullParityCoset C₂)
    (hcl_tile : (fun s ↦ (t₂ s : ℝ)) ∈
      closedZonotope ((k : ℝ) / (N : ℝ))
        (tileMatrix3D N (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
          ![1, 0] ![0, 1]))
    (hopen : ∀ (A : ℤ) (q : Fin 2 → ℤ) (μ : Fin n → ℝ),
      (∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), 0 ≤ μ j ∧ μ j ≤ 1) →
      (A : ℝ) = (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), μ j * (C₂ 0 j : ℝ)) →
      (∀ r : Fin 2, (q r : ℝ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), μ j * (q_nt j r : ℝ)) →
      openZonotope ((k : ℝ) / (N : ℝ))
        (fourColCompression A N q
          (fun r ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r)
          ![1, 0] ![0, 1]) ⊆
        openZonotope ((k : ℝ) / (N : ℝ)) C₂)
    {v : Fin 2 → ℤ} {P : ℤ} {M : Fin 2 → ℤ} {p_nt : Fin n → ℤ}
    (hcopP : Int.gcd P N = 1)
    (hQ_dec : ∀ r : Fin 2,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r) = N * M r + P * v r)
    (hW_eq : ∀ i ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), ∀ r : Fin 2,
      C₂ 0 i * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), q_nt j r) - N * q_nt i r =
        (C₂ 0 i * P - N * p_nt i) * v r)
    (hP_sum : P = ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j), p_nt i) :
    (k : ℝ) / (2 * (N : ℝ)) ∈ lonelyRunnerSpectrum 1 4 := by
  classical
  let I_pos := Finset.univ.filter (fun j : Fin n ↦ 1 ≤ C₂ 0 j)
  let Q : Fin 2 → ℤ := fun r ↦ ∑ j ∈ I_pos, q_nt j r
  have hN_ge3 : 3 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let ρ : ℝ := (k : ℝ) / (N : ℝ)
  have hρ0 : 0 ≤ ρ := div_nonneg (by exact_mod_cast (by omega : 0 ≤ k)) (le_of_lt hNR)
  have hρ1 : ρ < 1 := (div_lt_one hNR).mpr (by exact_mod_cast (by omega : k < N))
  have hC_i_bounds : ∀ i ∈ I_pos, 1 ≤ C₂ 0 i ∧ C₂ 0 i ≤ N - 1 := by
    intro i hi
    have h1 : 1 ≤ C₂ 0 i := (Finset.mem_filter.mp hi).2
    have hex_other : ∃ j ∈ I_pos, j ≠ i := by
      by_contra hall
      push Not at hall
      have heq : I_pos = {i} := by
        ext j; simp only [Finset.mem_singleton]
        exact ⟨fun hj ↦ hall j hj, fun h ↦ h ▸ hi⟩
      have hcard' : 2 ≤ I_pos.card := hcard
      rw [heq, Finset.card_singleton] at hcard'
      omega
    rcases hex_other with ⟨j, hj, hji⟩
    have hj1 : 1 ≤ C₂ 0 j := (Finset.mem_filter.mp hj).2
    have hpair_sub : ({i, j} : Finset (Fin n)) ⊆ I_pos := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle_sum : C₂ 0 i + C₂ 0 j ≤ N := by
      rw [hN_Ipos, ← Finset.sum_pair hji.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun x _ _ ↦ hC₂_nonneg x)
    exact ⟨h1, by omega⟩
  let u : Fin n → ℤ := fun i ↦ C₂ 0 i * P - N * p_nt i
  have hbezP : (1 : ℤ) = P * Int.gcdA P N + N * Int.gcdB P N := by
    have h := Int.gcd_eq_gcd_ab P N
    rw [hcopP] at h; simpa using h
  have hu_nz : ∀ i ∈ I_pos, u i ≠ 0 := by
    intro i hi h0
    have hAi_P : C₂ 0 i * P = N * p_nt i := by dsimp [u] at h0; linarith
    have hN_dvd : N ∣ C₂ 0 i := by
      refine ⟨p_nt i * Int.gcdA P N + C₂ 0 i * Int.gcdB P N, ?_⟩
      calc
        C₂ 0 i = C₂ 0 i * (P * Int.gcdA P N + N * Int.gcdB P N) := by rw [← hbezP]; ring
        _ = (C₂ 0 i * P) * Int.gcdA P N + N * (C₂ 0 i * Int.gcdB P N) := by ring
        _ = N * (p_nt i * Int.gcdA P N + C₂ 0 i * Int.gcdB P N) := by rw [hAi_P]; ring
    have hle : N ≤ C₂ 0 i := Int.le_of_dvd (by linarith [(hC_i_bounds i hi).1]) hN_dvd
    linarith [(hC_i_bounds i hi).2]
  have hu_sum0 : (∑ i ∈ I_pos, u i) = 0 := by
    dsimp [u]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hN_Ipos, ← hP_sum]
    ring
  let S_pos := I_pos.filter (fun i ↦ 1 ≤ u i)
  let S_neg := I_pos.filter (fun i ↦ u i ≤ -1)
  have hpart : S_pos ∪ S_neg = I_pos := by
    ext i
    simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have hnz := hu_nz i hi
      by_cases h1 : 1 ≤ u i
      · exact Or.inl ⟨hi, h1⟩
      · exact Or.inr ⟨hi, by omega⟩
  have hdisj_S : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have hu1 := (Finset.mem_filter.mp h1).2
    have hu2 := (Finset.mem_filter.mp h2).2
    omega
  let A_pos : ℤ := ∑ i ∈ S_pos, C₂ 0 i
  let q_pos : Fin 2 → ℤ := fun r ↦ ∑ i ∈ S_pos, q_nt i r
  let U_pos : ℤ := ∑ i ∈ S_pos, u i
  have hU_neg_eq : (∑ i ∈ S_neg, -u i) = U_pos := by
    have h1 : (∑ i ∈ S_pos, u i) + (∑ i ∈ S_neg, u i) = 0 := by
      rw [← Finset.sum_union hdisj_S, hpart, hu_sum0]
    rw [Finset.sum_neg_distrib]
    dsimp [U_pos]; omega
  have hS_pos_ne : S_pos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hU0 : U_pos = 0 := by dsimp [U_pos]; rw [hempty, Finset.sum_empty]
    have hS_neg_eq : S_neg = I_pos := by rw [← hpart, hempty, Finset.empty_union]
    have hI_ne : I_pos.Nonempty := Finset.card_pos.mp (by have : 2 ≤ I_pos.card := hcard; omega)
    rcases hI_ne with ⟨i₀, hi₀⟩
    have hi₀_neg : i₀ ∈ S_neg := hS_neg_eq ▸ hi₀
    have h1 : 1 ≤ -u i₀ := by have := (Finset.mem_filter.mp hi₀_neg).2; omega
    have hsum_ge : 1 ≤ ∑ i ∈ S_neg, -u i :=
      le_trans h1 (Finset.single_le_sum (f := fun i ↦ -u i) (fun j hj ↦ by
        have := (Finset.mem_filter.mp hj).2; omega) hi₀_neg)
    omega
  have hU_pos : 1 ≤ U_pos := by
    rcases hS_pos_ne with ⟨i₀, hi₀⟩
    exact le_trans (Finset.mem_filter.mp hi₀).2
      (Finset.single_le_sum (fun j hj ↦ by linarith [(Finset.mem_filter.mp hj).2]) hi₀)
  -- Construct the unit `g` mod `N` with `g * P - N * p' = 1`
  let a_inv : ℤ := Int.gcdA P N
  let b_inv : ℤ := Int.gcdB P N
  let g : ℤ := a_inv % N
  let p' : ℤ := -(b_inv + P * (a_inv / N))
  have hgP_id : g * P - N * p' = 1 := by
    have hdiv := Int.mul_ediv_add_emod a_inv N
    dsimp [g, p']
    calc
      (a_inv % N) * P - N * -(b_inv + P * (a_inv / N))
        = (N * (a_inv / N) + a_inv % N) * P + N * b_inv := by ring
      _ = P * a_inv + N * b_inv := by rw [hdiv]; ring
      _ = 1 := hbezP.symm
  have hg_bounds : 1 ≤ g ∧ g ≤ N - 1 := by
    have hg0 : 0 ≤ g := Int.emod_nonneg a_inv (ne_of_gt hN_pos)
    have hg_lt : g < N := Int.emod_lt_of_pos a_inv hN_pos
    have hg_ne0 : g ≠ 0 := by
      intro h0
      have hdvd1 : N ∣ 1 := ⟨-p', by rw [← hgP_id, h0]; ring⟩
      have : N ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
      omega
    omega
  have hcop_g : Int.gcd g N = 1 := by
    have hd1 : ((Int.gcd g N : ℕ) : ℤ) ∣ 1 := by
      rw [← hgP_id]
      exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left g N) P)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right g N) p')
    have hpos_g : 1 ≤ ((Int.gcd g N : ℕ) : ℤ) := by
      have : 0 < Int.gcd g N := Nat.gcd_pos_of_pos_right g.natAbs (Int.natAbs_pos.mpr (by omega))
      exact_mod_cast this
    have hle1 : ((Int.gcd g N : ℕ) : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd1
    have heq1 : ((Int.gcd g N : ℕ) : ℤ) = 1 := by omega
    exact_mod_cast heq1
  -- Prove `1 * A_pos ≤ U_pos * g` and `1 * (N - A_pos) ≤ U_pos * (N - g)`
  have h_lo : 1 * A_pos ≤ U_pos * g := by
    rw [one_mul]
    dsimp [A_pos, U_pos]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_I : i ∈ I_pos := (Finset.mem_filter.mp hi).1
    have hui1 : 1 ≤ u i := (Finset.mem_filter.mp hi).2
    have hAi := hC_i_bounds i hi_I
    have hdvd : N ∣ (C₂ 0 i - u i * g) := by
      refine ⟨g * p_nt i - C₂ 0 i * p', ?_⟩
      calc
        C₂ 0 i - u i * g = C₂ 0 i * (g * P - N * p') - (C₂ 0 i * P - N * p_nt i) * g := by
          rw [hgP_id]; dsimp [u]; ring
        _ = N * (g * p_nt i - C₂ 0 i * p') := by ring
    by_contra hgt
    push Not at hgt
    have hpos_diff : 0 < C₂ 0 i - u i * g := by omega
    have hlt_N : C₂ 0 i - u i * g < N := by
      have : 1 ≤ u i * g := mul_le_mul hui1 hg_bounds.1 zero_le_one (by omega)
      omega
    have hle_N : N ≤ C₂ 0 i - u i * g := Int.le_of_dvd hpos_diff hdvd
    omega
  have h_hi : 1 * (N - A_pos) ≤ U_pos * (N - g) := by
    rw [one_mul]
    have hNA : N - A_pos = ∑ i ∈ S_neg, C₂ 0 i := by
      have hsum : A_pos + ∑ i ∈ S_neg, C₂ 0 i = N := by
        dsimp [A_pos]; rw [← Finset.sum_union hdisj_S, hpart, ← hN_Ipos]
      omega
    rw [hNA, ← hU_neg_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_I : i ∈ I_pos := (Finset.mem_filter.mp hi).1
    have hui1 : 1 ≤ -u i := by have := (Finset.mem_filter.mp hi).2; omega
    have hAi := hC_i_bounds i hi_I
    have hdvd : N ∣ (C₂ 0 i - (-u i) * (N - g)) := by
      refine ⟨u i - C₂ 0 i * p' + g * p_nt i, ?_⟩
      calc
        C₂ 0 i - (-u i) * (N - g) =
            C₂ 0 i * (g * P - N * p') + N * u i - (C₂ 0 i * P - N * p_nt i) * g := by
          rw [hgP_id]; dsimp [u]; ring
        _ = N * (u i - C₂ 0 i * p' + g * p_nt i) := by ring
    by_contra hgt
    push Not at hgt
    have hpos_diff : 0 < C₂ 0 i - (-u i) * (N - g) := by omega
    have hlt_N : C₂ 0 i - (-u i) * (N - g) < N := by
      have : 1 ≤ (-u i) * (N - g) := mul_le_mul hui1 (by omega) zero_le_one (by omega)
      omega
    have hle_N : N ≤ C₂ 0 i - (-u i) * (N - g) := Int.le_of_dvd hpos_diff hdvd
    omega
  -- Apply `openZonotope_fourColCompression_subset_of_scaled_detuning` and `unimodular_switched_fourCol_surjective_realization`
  let q' : Fin 2 → ℤ := fun r ↦ g * M r + p' * v r
  have hW_scale : ∀ r : Fin 2, 1 * (A_pos * Q r - N * q_pos r) = U_pos * (g * Q r - N * q' r) := by
    intro r
    rw [one_mul]
    have hWp : A_pos * Q r - N * q_pos r = U_pos * v r := by
      dsimp [A_pos, q_pos, U_pos]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact hW_eq i (Finset.mem_filter.mp hi).1 r
    have hWg : g * Q r - N * q' r = v r := by
      have hQr : Q r = N * M r + P * v r := hQ_dec r
      dsimp [q']
      rw [hQr]
      calc
        g * (N * M r + P * v r) - N * (g * M r + p' * v r)
          = (g * P - N * p') * v r := by ring
        _ = 1 * v r := by rw [hgP_id]
        _ = v r := one_mul _
    rw [hWp, hWg]
  have hopen_Cg_sub_Cp :=
    openZonotope_fourColCompression_subset_of_scaled_detuning hN_pos (le_refl 1) hU_pos
      h_lo h_hi (v_a := ![1, 0]) (v_b := ![0, 1]) hW_scale ρ
  let μ : Fin n → ℝ := fun j ↦ if j ∈ S_pos then 1 else 0
  have hS_sub : S_pos ⊆ I_pos := fun _ hj ↦ (Finset.mem_filter.mp hj).1
  have hμ_bnd : ∀ j ∈ I_pos, 0 ≤ μ j ∧ μ j ≤ 1 := by
    intro j _; dsimp [μ]; split_ifs <;> constructor <;> norm_num
  have hA_μ : (A_pos : ℝ) = ∑ j ∈ I_pos, μ j * (C₂ 0 j : ℝ) := by
    dsimp [A_pos, μ]; push_cast; simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]
  have hq_μ : ∀ r : Fin 2, (q_pos r : ℝ) = ∑ j ∈ I_pos, μ j * (q_nt j r : ℝ) := by
    intro r; dsimp [q_pos, μ]; push_cast; simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]
  have hopen_Cp_sub_C₂ := hopen A_pos q_pos μ hμ_bnd hA_μ hq_μ
  have hdisj_Cg : fullParityCoset (fourColCompression g N q' Q ![1, 0] ![0, 1]) ∩
      openZonotope ρ (fourColCompression g N q' Q ![1, 0] ![0, 1]) = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hpar hopen_t
    rw [fullParityCoset_fourColCompression, hpar_tile] at hpar
    have hmem : t ∈ fullParityCoset C₂ ∩ openZonotope ρ C₂ :=
      ⟨hpar, hopen_Cp_sub_C₂ (hopen_Cg_sub_Cp hopen_t)⟩
    rw [hdisj₂] at hmem
    exact hmem
  have ht₂_par_Cg : (fun s ↦ (t₂ s : ℝ)) ∈
      fullParityCoset (fourColCompression g N q' Q ![1, 0] ![0, 1]) := by
    rwa [fullParityCoset_fourColCompression, hpar_tile]
  have hrat_half : ρ / 2 = (k : ℝ) / (2 * (N : ℝ)) := by
    dsimp [ρ]; field_simp [ne_of_gt hNR]
  rw [← hrat_half]
  exact (unimodular_switched_fourCol_surjective_realization hg_bounds.1 hg_bounds.2 hcop_g
    (by norm_num : (1 : ℤ) * 1 - 0 * 0 = 1) q' Q hρ0 hρ1 ht₂_par_Cg hcl_tile hdisj_Cg).2

end TruthMines.LonelyRunnerCodimensionThree
