module

public import TruthMines.BlackHoleUniqueness.DistortedExtremalKerrCollar

/-!
# Horizon Jet Matching to Extremal Kerr and All-Order Spin-2 Eigenmode Realization

Proves Main Theorem 2(d) (`distortedExtremalKerr_horizon_jets_and_spin2_realization`).
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff Topology

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. First-order transverse jet vanishing from local `t²` factorization -/

private lemma dek_raw_entries (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) :
    let r := z 1
    let y := z 2
    let den := dekDen a₀ N q r y
    let G := distortedExtremalKerrMetric4 a₀ N q z
    G 0 0 = dekF00 a₀ N q r y / den ∧
    G 0 1 = dekF01 a₀ N q r y / den ∧
    G 1 0 = dekF01 a₀ N q r y / den ∧
    G 0 3 = dekF03 a₀ N q r y / den ∧
    G 3 0 = dekF03 a₀ N q r y / den ∧
    G 1 1 = dekF11 a₀ N q r y / den ∧
    G 1 3 = dekF13 a₀ N q r y / den ∧
    G 3 1 = dekF13 a₀ N q r y / den ∧
    G 2 2 = dekBs a₀ N q r y * dekEVs N q r y / (dekEUs N q r y * (1 - y ^ 2)) ∧
    G 3 3 = dekF33 a₀ N q r y / den ∧
    G 0 2 = 0 ∧ G 2 0 = 0 ∧ G 1 2 = 0 ∧ G 2 1 = 0 ∧ G 2 3 = 0 ∧ G 3 2 = 0 := by
  dsimp only [distortedExtremalKerrMetric4]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma pderiv4_one_eq_zero_of_eventually_sq_factor {F : Vec4 → ℝ} {x : Vec4}
    (hF : DifferentiableAt ℝ F x)
    {h : ℝ → ℝ} (hh : ContinuousAt h 0)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), F (x + t • basisVec4 1) = t ^ 2 * h t) :
    pderiv4 1 F x = 0 := by
  refine pderiv4_eq_of_hasDerivAt hF ?_
  rw [hasDerivAt_iff_tendsto_slope]
  have h0 : F x = 0 := by
    have hmem := heq.self_of_nhds
    simpa using hmem
  have hlim : Tendsto (fun t : ℝ => t * h t) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun t : ℝ => t * h t) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) * h 0)) :=
      (continuousAt_id.mul hh).tendsto
    simpa using h1.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds heq, self_mem_nhdsWithin] with t ht ht_ne
  have hne : t ≠ 0 := ht_ne
  simp only [slope_def_field, zero_smul, add_zero, sub_zero, h0, ht]
  field_simp [hne]

private lemma pderiv4_one_quot_eq_of_sq_diffs {N₁ N₂ D₁ D₂ : Vec4 → ℝ} {x : Vec4}
    (hN₁ : ContDiffAt ℝ (⊤ : ℕ∞) N₁ x) (hN₂ : ContDiffAt ℝ (⊤ : ℕ∞) N₂ x)
    (hD₁ : ContDiffAt ℝ (⊤ : ℕ∞) D₁ x) (hD₂ : ContDiffAt ℝ (⊤ : ℕ∞) D₂ x)
    (hD₁0 : D₁ x ≠ 0) (hD₂0 : D₂ x ≠ 0)
    {qN qD : ℝ → ℝ} (hqN : ContinuousAt qN 0) (hqD : ContinuousAt qD 0)
    (hN_eq : ∀ t : ℝ, N₁ (x + t • basisVec4 1) - N₂ (x + t • basisVec4 1) = t ^ 2 * qN t)
    (hD_eq : ∀ t : ℝ, D₁ (x + t • basisVec4 1) - D₂ (x + t • basisVec4 1) = t ^ 2 * qD t) :
    pderiv4 1 (fun z => N₁ z / D₁ z) x = pderiv4 1 (fun z => N₂ z / D₂ z) x := by
  have hQ₁ : DifferentiableAt ℝ (fun z => N₁ z / D₁ z) x :=
    (hN₁.div hD₁ hD₁0).differentiableAt (by simp)
  have hQ₂ : DifferentiableAt ℝ (fun z => N₂ z / D₂ z) x :=
    (hN₂.div hD₂ hD₂0).differentiableAt (by simp)
  have hshift_cont : ContinuousAt (fun t : ℝ => x + t • basisVec4 1) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have h0_eq : x + (0 : ℝ) • basisVec4 1 = x := by simp
  have hN₂_t : ContinuousAt (fun t : ℝ => N₂ (x + t • basisVec4 1)) 0 :=
    ContinuousAt.comp_of_eq hN₂.continuousAt hshift_cont h0_eq
  have hD₁_t : ContinuousAt (fun t : ℝ => D₁ (x + t • basisVec4 1)) 0 :=
    ContinuousAt.comp_of_eq hD₁.continuousAt hshift_cont h0_eq
  have hD₂_t : ContinuousAt (fun t : ℝ => D₂ (x + t • basisVec4 1)) 0 :=
    ContinuousAt.comp_of_eq hD₂.continuousAt hshift_cont h0_eq
  have hden_cont : ContinuousAt
      (fun t : ℝ => D₁ (x + t • basisVec4 1) * D₂ (x + t • basisVec4 1)) 0 :=
    hD₁_t.mul hD₂_t
  have hden0 : D₁ (x + (0 : ℝ) • basisVec4 1) * D₂ (x + (0 : ℝ) • basisVec4 1) ≠ 0 := by
    simpa using mul_ne_zero hD₁0 hD₂0
  let h : ℝ → ℝ := fun t =>
    (qN t * D₂ (x + t • basisVec4 1) - N₂ (x + t • basisVec4 1) * qD t) /
      (D₁ (x + t • basisVec4 1) * D₂ (x + t • basisVec4 1))
  have hh_cont : ContinuousAt h 0 :=
    ((hqN.mul hD₂_t).sub (hN₂_t.mul hqD)).div hden_cont hden0
  have hD₁_ev : ∀ᶠ t in 𝓝 (0 : ℝ), D₁ (x + t • basisVec4 1) ≠ 0 :=
    hD₁_t.eventually_ne (by simpa using hD₁0)
  have hD₂_ev : ∀ᶠ t in 𝓝 (0 : ℝ), D₂ (x + t • basisVec4 1) ≠ 0 :=
    hD₂_t.eventually_ne (by simpa using hD₂0)
  have hsub0 : pderiv4 1 (fun z => N₁ z / D₁ z - N₂ z / D₂ z) x = 0 := by
    refine pderiv4_one_eq_zero_of_eventually_sq_factor (hQ₁.sub hQ₂) hh_cont ?_
    filter_upwards [hD₁_ev, hD₂_ev] with t ht₁ ht₂
    dsimp only [h]
    rw [div_sub_div _ _ ht₁ ht₂]
    have hnum : N₁ (x + t • basisVec4 1) * D₂ (x + t • basisVec4 1) -
        D₁ (x + t • basisVec4 1) * N₂ (x + t • basisVec4 1) =
        (N₁ (x + t • basisVec4 1) - N₂ (x + t • basisVec4 1)) * D₂ (x + t • basisVec4 1) -
          N₂ (x + t • basisVec4 1) * (D₁ (x + t • basisVec4 1) - D₂ (x + t • basisVec4 1)) := by
      ring
    rw [hnum, hN_eq t, hD_eq t]
    ring
  rw [pderiv4_sub hQ₁ hQ₂ 1] at hsub0
  linarith

private lemma dekCh_eq_two_add_r_sq (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    dekCh N q r y = 2 + r ^ 2 * (weylReducedPhi N q r y *
      (expSlope (r ^ 2 * weylReducedPhi N q r y) -
       expSlope (-(r ^ 2 * weylReducedPhi N q r y)))) := by
  unfold dekCh
  have h1 := mul_expSlope (r ^ 2 * weylReducedPhi N q r y)
  have h2 := mul_expSlope (-(r ^ 2 * weylReducedPhi N q r y))
  linarith

private lemma dek_kerr_zero_aux (a₀ : ℝ) (r y : ℝ) :
    dekSh 2 (fun _ => 0) r y = 0 ∧
    dekUp 2 (fun _ => 0) r y = 0 ∧
    dekVp 2 (fun _ => 0) r y = 0 ∧
    dekDA3 a₀ 2 (fun _ => 0) r y = 0 ∧
    dekDB a₀ 2 (fun _ => 0) r y = 0 ∧
    dekDCt a₀ 2 (fun _ => 0) r y = 0 ∧
    dekDDt a₀ 2 (fun _ => 0) r y = 0 ∧
    dekEUs 2 (fun _ => 0) r y = 1 ∧
    dekEVs 2 (fun _ => 0) r y = 1 ∧
    dekBs a₀ 2 (fun _ => 0) r y = a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2 ∧
    dekDen a₀ 2 (fun _ => 0) r y = a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2 ∧
    dekCombCt a₀ 2 (fun _ => 0) r y = 0 := by
  simp [dekSh, dekUp, dekVp, dekDA3, dekDB, dekDCt, dekDDt, dekEUs, dekEVs, dekBs, dekDen,
    dekCombCt]

private def weylRed3U (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 3 N, q n * r ^ (n - 3) * legendreP n y

private def weylRed3Phi (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 3 N, q n * r ^ (n - 3) * legendreP (n - 1) y

private def weylRed3Sigma (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 3 N, q n * r ^ (n - 3) * (y * legendreP (n - 1) y - legendreP (n - 2) y)

private lemma contDiff_weylRed3 (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylRed3U N q p.1 p.2) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylRed3Phi N q p.1 p.2) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylRed3Sigma N q p.1 p.2) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold weylRed3U
    refine ContDiff.sum fun n _ => ?_
    have hleg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => legendreP n p.2) :=
      (contDiff_legendreP n).comp contDiff_snd
    fun_prop
  · unfold weylRed3Phi
    refine ContDiff.sum fun n _ => ?_
    have hleg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => legendreP (n - 1) p.2) :=
      (contDiff_legendreP (n - 1)).comp contDiff_snd
    fun_prop
  · unfold weylRed3Sigma
    refine ContDiff.sum fun n _ => ?_
    have hleg1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => legendreP (n - 1) p.2) :=
      (contDiff_legendreP (n - 1)).comp contDiff_snd
    have hleg2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => legendreP (n - 2) p.2) :=
      (contDiff_legendreP (n - 2)).comp contDiff_snd
    fun_prop

private lemma weylReduced_eq_r_mul_of_q2_zero (N : ℕ) {q : ℕ → ℝ} (hq2 : q 2 = 0) (r y : ℝ) :
    weylReducedU N q r y = r * weylRed3U N q r y ∧
    weylReducedPhi N q r y = r * weylRed3Phi N q r y ∧
    weylReducedSigma N q r y = r * weylRed3Sigma N q r y := by
  have hsplit : ∀ (g : ℕ → ℝ),
      ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * g n =
        r * ∑ n ∈ Finset.Icc 3 N, q n * r ^ (n - 3) * g n := by
    intro g
    rw [Finset.mul_sum]
    by_cases hN : 2 ≤ N
    · have hIcc : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), hq2, zero_mul, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
      have hpow : r ^ (n - 2) = r * r ^ (n - 3) := by
        conv_lhs => rw [show n - 2 = 1 + (n - 3) by omega]; rw [pow_add, pow_one]
      rw [hpow]; ring
    · have h2 : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty hN
      have h3 : Finset.Icc 3 N = ∅ := Finset.Icc_eq_empty (by omega)
      simp [h2, h3]
  exact ⟨hsplit (fun n => legendreP n y),
         hsplit (fun n => legendreP (n - 1) y),
         hsplit (fun n => y * legendreP (n - 1) y - legendreP (n - 2) y)⟩

/-! ### 2. Part 1 of Main Theorem 2(d): Horizon values and first radial derivatives -/

private lemma dek_horizon_values_and_S2 {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {x : Vec4} (hx : x ∈ nhekHorizon4) :
    distortedExtremalKerrMetric4 a₀ N q x = extremalKerrMetric4 a₀ x ∧
    distortedExtremalKerrMetric4 a₀ N q x 2 2 = extKerrGyy a₀ (x 2) ∧
    distortedExtremalKerrMetric4 a₀ N q x 3 3 = extKerrGpp a₀ (x 2) := by
  let y₀ := x 2
  have ha2 : a₀ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ha₀)
  have h1py0 : 1 + y₀ ^ 2 ≠ 0 := by positivity
  have hGx_eq : distortedExtremalKerrMetric4 a₀ N q x = extremalKerrMetric4 a₀ x := by
    ext μ ν
    have hk0 := dek_kerr_zero_aux a₀ 0 (x 2)
    have hr1 := dek_raw_entries a₀ N q x
    have hr0 := dek_raw_entries a₀ 2 (fun _ => 0) x
    revert μ ν
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [extremalKerrMetric4]
    · rw [hr1.1, hr0.1, hx.1]; simp [dekF00]
    · rw [hr1.2.1, hr0.2.1, hx.1, hk0.2.2.2.2.2.2.2.2.2.2.1]
      simp [dekF01, dekDen, dekEUs, dekBs]
    · rw [hr1.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hr1.2.2.2.1, hr0.2.2.2.1, hx.1]; simp [dekF03]
    · rw [hr1.2.2.1, hr0.2.2.1, hx.1, hk0.2.2.2.2.2.2.2.2.2.2.1]
      simp [dekF01, dekDen, dekEUs, dekBs]
    · rw [hr1.2.2.2.2.2.1, hr0.2.2.2.2.2.1, hx.1]
      have hf11_0 : dekF11 a₀ N q 0 y₀ = 0 := by
        unfold dekF11 dekCombCt dekDB dekDCt dekDDt dekEUs dekEVs
        rw [dekCh_eq_two_add_r_sq]; ring
      have hf11_k : dekF11 a₀ 2 (fun _ => 0) 0 y₀ = 0 := by
        unfold dekF11 dekCombCt dekDB dekDCt dekDDt dekEUs dekEVs
        rw [dekCh_eq_two_add_r_sq]; ring
      change dekF11 a₀ N q 0 y₀ / dekDen a₀ N q 0 y₀ =
        dekF11 a₀ 2 (fun _ => 0) 0 y₀ / dekDen a₀ 2 (fun _ => 0) 0 y₀
      rw [hf11_0, hf11_k, zero_div, zero_div]
    · rw [hr1.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hr1.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.1, hx.1, hk0.2.2.2.2.2.2.2.2.2.2.1]
      simp [dekF13, dekDen, dekEUs, dekBs]
    · rw [hr1.2.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hr1.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.1, hx.1]
      change dekBs a₀ N q 0 y₀ * dekEVs N q 0 y₀ / (dekEUs N q 0 y₀ * (1 - y₀ ^ 2)) =
        dekBs a₀ 2 (fun _ => 0) 0 y₀ * dekEVs 2 (fun _ => 0) 0 y₀ /
          (dekEUs 2 (fun _ => 0) 0 y₀ * (1 - y₀ ^ 2))
      rw [hk0.2.2.2.2.2.2.2.1, hk0.2.2.2.2.2.2.2.2.1, hk0.2.2.2.2.2.2.2.2.2.1]
      simp [dekBs, dekEUs, dekEVs]; rfl
    · rw [hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hr1.2.2.2.2.1, hr0.2.2.2.2.1, hx.1]; simp [dekF03]
    · rw [hr1.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.1, hx.1, hk0.2.2.2.2.2.2.2.2.2.2.1]
      simp [dekF13, dekDen, dekEUs, dekBs]
    · rw [hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    · rw [hr1.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.1, hx.1]
      change dekF33 a₀ N q 0 y₀ / dekDen a₀ N q 0 y₀ =
        dekF33 a₀ 2 (fun _ => 0) 0 y₀ / dekDen a₀ 2 (fun _ => 0) 0 y₀
      rw [hk0.2.2.2.2.2.2.2.2.2.2.1]; simp [dekF33, dekDen, dekEUs, dekBs]; rfl
  have hG22 : distortedExtremalKerrMetric4 a₀ N q x 2 2 = extKerrGyy a₀ (x 2) := by
    rw [(dek_raw_entries a₀ N q x).2.2.2.2.2.2.2.2.1, hx.1]
    unfold dekBs dekEVs dekEUs extKerrGyy
    ring
  have hG33 : distortedExtremalKerrMetric4 a₀ N q x 3 3 = extKerrGpp a₀ (x 2) := by
    rw [(dek_raw_entries a₀ N q x).2.2.2.2.2.2.2.2.2.1, hx.1]
    have hf33_0 : dekF33 a₀ N q 0 (x 2) = 4 * a₀ ^ 4 * (1 - y₀ ^ 2) := by
      unfold dekF33 dekEUs; dsimp [y₀]; ring
    have hd0 : dekDen a₀ N q 0 (x 2) = a₀ ^ 2 * (1 + y₀ ^ 2) := by
      unfold dekDen dekEUs dekBs; dsimp [y₀]; ring
    rw [hf33_0, hd0]
    unfold extKerrGpp
    dsimp [y₀] at ha2 h1py0 ⊢
    apply sub_eq_zero.mp
    field_simp [ha2, h1py0]
    ring
  exact ⟨hGx_eq, hG22, hG33⟩

private lemma dek_horizon_pderiv_non1 {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {x : Vec4} (hx : x ∈ nhekHorizon4) :
    ∀ μ ν : Fin 4, (¬(μ = 1 ∧ ν = 1) ∧ ¬(μ = 1 ∧ ν = 3) ∧ ¬(μ = 3 ∧ ν = 1)) →
      pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x =
        pderiv4 1 (fun z => extremalKerrMetric4 a₀ z μ ν) x := by
  let y₀ := x 2
  have h1my0 : 1 - y₀ ^ 2 ≠ 0 := by have hlt := abs_lt.mp hx.2; nlinarith
  have ha2 : a₀ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ha₀)
  have h1py0 : 1 + y₀ ^ 2 ≠ 0 := by positivity
  have hpair4 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1, z 2)) :=
    (contDiff_coord4 1).prodMk (contDiff_coord4 2)
  have hpair_t : Continuous (fun t : ℝ => (t, y₀)) := continuous_id.prodMk continuous_const
  have hsh_coord : ∀ t : ℝ, (x + t • basisVec4 1) 1 = t ∧ (x + t • basisVec4 1) 2 = y₀ := by
    intro t
    refine ⟨?_, ?_⟩
    · simp [basisVec4_apply, hx.1]
    · simp [basisVec4_apply, y₀]
  have hden_cd : ∀ (N' : ℕ) (q' : ℕ → ℝ),
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => dekDen a₀ N' q' (z 1) (z 2)) x := fun N' q' =>
    ((contDiff_dekDen a₀ N' q').comp hpair4).contDiffAt
  have hden22_cd : ∀ (N' : ℕ) (q' : ℕ → ℝ),
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => dekEUs N' q' (z 1) (z 2) * (1 - (z 2) ^ 2)) x :=
    fun N' q' =>
      (((contDiff_dekEUs N' q').comp hpair4).mul
        (contDiff_const.sub ((contDiff_coord4 2).pow 2))).contDiffAt
  have hden0_ne : ∀ (N' : ℕ) (q' : ℕ → ℝ), dekDen a₀ N' q' (x 1) (x 2) ≠ 0 := by
    intro N' q'
    rw [hx.1]
    have : dekDen a₀ N' q' 0 (x 2) = a₀ ^ 2 * (1 + y₀ ^ 2) := by
      unfold dekDen dekEUs dekBs; dsimp [y₀]; ring
    rw [this]; exact mul_ne_zero ha2 h1py0
  have hden22_0_ne : ∀ (N' : ℕ) (q' : ℕ → ℝ),
      dekEUs N' q' (x 1) (x 2) * (1 - (x 2) ^ 2) ≠ 0 := by
    intro N' q'
    rw [hx.1]
    have : dekEUs N' q' 0 (x 2) = 1 := by unfold dekEUs; ring
    rw [this, one_mul]; exact h1my0
  let qDen : ℝ → ℝ := fun t =>
    dekUp N q t y₀ * (a₀ ^ 2 * y₀ ^ 2 + (a₀ + t) ^ 2) +
      dekEUs N q t y₀ * dekDB a₀ N q t y₀
  have hqDen_cont : ContinuousAt qDen 0 := by
    have h1 := (contDiff_dekUp N q).continuous.comp hpair_t
    have h2 := (contDiff_dekEUs N q).continuous.comp hpair_t
    have h3 := (contDiff_dekDB a₀ N q).continuous.comp hpair_t
    exact (by dsimp [qDen]; fun_prop : Continuous qDen).continuousAt
  have hDen_sq : ∀ t : ℝ,
      dekDen a₀ N q ((x + t • basisVec4 1) 1) ((x + t • basisVec4 1) 2) -
        dekDen a₀ 2 (fun _ => 0) ((x + t • basisVec4 1) 1) ((x + t • basisVec4 1) 2) =
      t ^ 2 * qDen t := by
    intro t
    rw [(hsh_coord t).1, (hsh_coord t).2, (dek_kerr_zero_aux a₀ t y₀).2.2.2.2.2.2.2.2.2.2.1]
    dsimp [qDen]; unfold dekDen dekEUs dekBs; ring
  have hp00 : pderiv4 1 (fun z => dekF00 a₀ N q (z 1) (z 2) / dekDen a₀ N q (z 1) (z 2)) x =
      pderiv4 1 (fun z => dekF00 a₀ 2 (fun _ => 0) (z 1) (z 2) /
        dekDen a₀ 2 (fun _ => 0) (z 1) (z 2)) x := by
    refine pderiv4_one_quot_eq_of_sq_diffs
      (((contDiff_dekF00 a₀ N q).comp hpair4).contDiffAt)
      (((contDiff_dekF00 a₀ 2 (fun _ => 0)).comp hpair4).contDiffAt)
      (hden_cd N q) (hden_cd 2 (fun _ => 0))
      (hden0_ne N q) (hden0_ne 2 (fun _ => 0))
      (qN := fun t => a₀ ^ 2 * dekDDt a₀ N q t y₀ * t ^ 2)
      ?_ hqDen_cont ?_ hDen_sq
    · have h1 := (contDiff_dekDDt a₀ N q).continuous.comp hpair_t
      exact (by fun_prop : Continuous _).continuousAt
    · intro t
      rw [(hsh_coord t).1, (hsh_coord t).2]
      unfold dekF00
      rw [(dek_kerr_zero_aux a₀ t y₀).2.2.2.2.2.2.1]
      ring
  have hp01 : pderiv4 1 (fun z => dekF01 a₀ N q (z 1) (z 2) / dekDen a₀ N q (z 1) (z 2)) x =
      pderiv4 1 (fun z => dekF01 a₀ 2 (fun _ => 0) (z 1) (z 2) /
        dekDen a₀ 2 (fun _ => 0) (z 1) (z 2)) x := by
    refine pderiv4_one_quot_eq_of_sq_diffs
      (((contDiff_dekF01 a₀ N q).comp hpair4).contDiffAt)
      (((contDiff_dekF01 a₀ 2 (fun _ => 0)).comp hpair4).contDiffAt)
      (hden_cd N q) (hden_cd 2 (fun _ => 0))
      (hden0_ne N q) (hden0_ne 2 (fun _ => 0))
      (qN := fun t => -a₀ ^ 2 * dekDDt a₀ N q t y₀ +
        2 * a₀ * (2 * a₀ + t) * dekCombCt a₀ N q t y₀)
      ?_ hqDen_cont ?_ hDen_sq
    · have h1 := (contDiff_dekDDt a₀ N q).continuous.comp hpair_t
      have h2 := (contDiff_dekCombCt a₀ N q).continuous.comp hpair_t
      exact (by fun_prop : Continuous _).continuousAt
    · intro t
      rw [(hsh_coord t).1, (hsh_coord t).2]
      unfold dekF01
      rw [(dek_kerr_zero_aux a₀ t y₀).2.2.2.2.2.2.1,
          (dek_kerr_zero_aux a₀ t y₀).2.2.2.2.2.2.2.2.2.2.2]
      ring
  have hp03 : pderiv4 1 (fun z => dekF03 a₀ N q (z 1) (z 2) / dekDen a₀ N q (z 1) (z 2)) x =
      pderiv4 1 (fun z => dekF03 a₀ 2 (fun _ => 0) (z 1) (z 2) /
        dekDen a₀ 2 (fun _ => 0) (z 1) (z 2)) x := by
    refine pderiv4_one_quot_eq_of_sq_diffs
      (((contDiff_dekF03 a₀ N q).comp hpair4).contDiffAt)
      (((contDiff_dekF03 a₀ 2 (fun _ => 0)).comp hpair4).contDiffAt)
      (hden_cd N q) (hden_cd 2 (fun _ => 0))
      (hden0_ne N q) (hden0_ne 2 (fun _ => 0))
      (qN := fun t => a₀ * dekDDt a₀ N q t y₀ * t ^ 2 +
        4 * a₀ ^ 2 * t * dekCombCt a₀ N q t y₀)
      ?_ hqDen_cont ?_ hDen_sq
    · have h1 := (contDiff_dekDDt a₀ N q).continuous.comp hpair_t
      have h2 := (contDiff_dekCombCt a₀ N q).continuous.comp hpair_t
      exact (by fun_prop : Continuous _).continuousAt
    · intro t
      rw [(hsh_coord t).1, (hsh_coord t).2]
      unfold dekF03
      rw [(dek_kerr_zero_aux a₀ t y₀).2.2.2.2.2.2.1,
          (dek_kerr_zero_aux a₀ t y₀).2.2.2.2.2.2.2.2.2.2.2]
      ring
  have hp33 : pderiv4 1 (fun z => dekF33 a₀ N q (z 1) (z 2) / dekDen a₀ N q (z 1) (z 2)) x =
      pderiv4 1 (fun z => dekF33 a₀ 2 (fun _ => 0) (z 1) (z 2) /
        dekDen a₀ 2 (fun _ => 0) (z 1) (z 2)) x := by
    refine pderiv4_one_quot_eq_of_sq_diffs
      (((contDiff_dekF33 a₀ N q).comp hpair4).contDiffAt)
      (((contDiff_dekF33 a₀ 2 (fun _ => 0)).comp hpair4).contDiffAt)
      (hden_cd N q) (hden_cd 2 (fun _ => 0))
      (hden0_ne N q) (hden0_ne 2 (fun _ => 0))
      (qN := fun t => dekDDt a₀ N q t y₀ * t ^ 2 -
        4 * a₀ ^ 2 * t * (dekEUs N q t y₀) ^ 2 * dekDA3 a₀ N q t y₀ -
        4 * a₀ ^ 2 * dekUp N q t y₀ * (2 + t ^ 2 * dekUp N q t y₀) *
          (-a₀ ^ 2 * (1 - y₀ ^ 2) + t ^ 2) +
        8 * a₀ * t * dekCombCt a₀ N q t y₀)
      ?_ hqDen_cont ?_ hDen_sq
    · have h1 := (contDiff_dekDDt a₀ N q).continuous.comp hpair_t
      have h2 := (contDiff_dekEUs N q).continuous.comp hpair_t
      have h3 := (contDiff_dekDA3 a₀ N q).continuous.comp hpair_t
      have h4 := (contDiff_dekUp N q).continuous.comp hpair_t
      have h5 := (contDiff_dekCombCt a₀ N q).continuous.comp hpair_t
      exact (by fun_prop : Continuous _).continuousAt
    · intro t
      rw [(hsh_coord t).1, (hsh_coord t).2]
      unfold dekF33
      have hk := dek_kerr_zero_aux a₀ t y₀
      rw [hk.2.1, hk.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2]
      ring
  have hp22 : pderiv4 1 (fun z => dekBs a₀ N q (z 1) (z 2) * dekEVs N q (z 1) (z 2) /
        (dekEUs N q (z 1) (z 2) * (1 - (z 2) ^ 2))) x =
      pderiv4 1 (fun z => dekBs a₀ 2 (fun _ => 0) (z 1) (z 2) *
        dekEVs 2 (fun _ => 0) (z 1) (z 2) /
        (dekEUs 2 (fun _ => 0) (z 1) (z 2) * (1 - (z 2) ^ 2))) x := by
    refine pderiv4_one_quot_eq_of_sq_diffs
      ((((contDiff_dekBs a₀ N q).comp hpair4).mul
        ((contDiff_dekEVs N q).comp hpair4)).contDiffAt)
      ((((contDiff_dekBs a₀ 2 (fun _ => 0)).comp hpair4).mul
        ((contDiff_dekEVs 2 (fun _ => 0)).comp hpair4)).contDiffAt)
      (hden22_cd N q) (hden22_cd 2 (fun _ => 0))
      (hden22_0_ne N q) (hden22_0_ne 2 (fun _ => 0))
      (qN := fun t => dekDB a₀ N q t y₀ * dekEVs N q t y₀ +
        (a₀ ^ 2 * y₀ ^ 2 + (a₀ + t) ^ 2) * t ^ 2 * dekVp N q t y₀)
      (qD := fun t => dekUp N q t y₀ * (1 - y₀ ^ 2))
      ?_ ?_ ?_ ?_
    · have h1 := (contDiff_dekDB a₀ N q).continuous.comp hpair_t
      have h2 := (contDiff_dekEVs N q).continuous.comp hpair_t
      have h3 := (contDiff_dekVp N q).continuous.comp hpair_t
      exact (by fun_prop : Continuous _).continuousAt
    · have h1 := (contDiff_dekUp N q).continuous.comp hpair_t
      exact (by fun_prop : Continuous _).continuousAt
    · intro t
      rw [(hsh_coord t).1, (hsh_coord t).2]
      have hk := dek_kerr_zero_aux a₀ t y₀
      rw [hk.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.1]
      unfold dekBs dekEVs; ring
    · intro t
      rw [(hsh_coord t).1, (hsh_coord t).2]
      rw [(dek_kerr_zero_aux a₀ t y₀).2.2.2.2.2.2.2.1]
      unfold dekEUs; ring
  intro μ ν hnot
  revert μ ν hnot
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    intro hnot <;> simp only [extremalKerrMetric4]
  · rw [funext fun z => (dek_raw_entries a₀ N q z).1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).1]; exact hp00
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.1]; exact hp01
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.2.2.2.2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.2.2.2.2.2.1]
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.1]; exact hp03
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.1]; exact hp01
  · exact False.elim (hnot.1 ⟨rfl, rfl⟩)
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.2.2.2.2.2.2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.2.2.2.2.2.2.2.1]
  · exact False.elim (hnot.2.1 ⟨rfl, rfl⟩)
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.2.2.2.2.2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.2.2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.2.2.2.1]; exact hp22
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.1]; exact hp03
  · exact False.elim (hnot.2.2 ⟨rfl, rfl⟩)
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  · rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.2.2.2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.2.2.2.2.1]; exact hp33

private def dekQ11_dA3 (a₀ t y₀ sh3 s3 : ℝ) : ℝ :=
  (1 / 4 : ℝ) * a₀ ^ 2 * (y₀ ^ 2 - 1) * t ^ 2 * sh3 ^ 2 * (4 + t ^ 6 * sh3 ^ 2) +
    4 * a₀ * s3 * (1 + a₀ * t ^ 2 * s3)

private def dekQ11_W (t y₀ sh3 c2 : ℝ) : ℝ :=
  2 + t ^ 2 * c2 + y₀ * t ^ 3 * sh3

private def dekQ11_dB2 (a₀ t y₀ sh3 c2 s3 : ℝ) : ℝ :=
  (1 / 4 : ℝ) * a₀ ^ 2 * sh3 *
      ((t * c2 + y₀ * t ^ 2 * sh3) * (4 * y₀ + t ^ 3 * sh3 * dekQ11_W t y₀ sh3 c2) +
        2 * t ^ 2 * sh3 * dekQ11_W t y₀ sh3 c2) +
    4 * a₀ * s3 * (1 + a₀ * t ^ 2 * s3)

private def dekQ11_dB1 (a₀ t y₀ sh3 c2 s3 : ℝ) : ℝ :=
  2 * a₀ ^ 2 * (2 * s3 + y₀ * sh3) + t * dekQ11_dB2 a₀ t y₀ sh3 c2 s3

private def dekQ11_dCt2 (a₀ t y₀ sh3 c2 s3 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a₀ * (a₀ * (1 - y₀ ^ 2) * t ^ 2 * sh3 ^ 2 +
      (t ^ 3 * sh3 ^ 2 + y₀ * sh3 * (2 + t ^ 2 * c2)) +
      2 * a₀ * s3 * (t ^ 5 * sh3 ^ 2 + y₀ * t ^ 2 * sh3 * (2 + t ^ 2 * c2)))

private def dekQ11_dDt2 (a₀ t y₀ sh3 c2 s3 : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y₀) ^ 4 + (1 - y₀) ^ 4) *
      t ^ 2 * sh3 ^ 2 * (4 + t ^ 6 * sh3 ^ 2) +
      4 * y₀ * (1 + y₀ ^ 2) * sh3 * (2 * t * c2 + t ^ 5 * sh3 ^ 2 * (2 + t ^ 2 * c2))) +
    (1 - y₀ ^ 2) * 4 * a₀ * s3 * (1 + a₀ * t ^ 2 * s3)

private def dekQ11_comb (a₀ t y₀ sh3 c2 up3 s3 : ℝ) : ℝ :=
  dekQ11_dCt2 a₀ t y₀ sh3 c2 s3 +
    t ^ 2 * up3 * (2 * a₀ ^ 2 * s3 + t * dekQ11_dCt2 a₀ t y₀ sh3 c2 s3) + a₀ * up3

private def dekQ11Poly (a₀ t y₀ sh3 c2 up3 vp s3 : ℝ) : ℝ :=
  a₀ ^ 2 * dekQ11_dDt2 a₀ t y₀ sh3 c2 s3 -
    dekQ11_dA3 a₀ t y₀ sh3 s3 * (2 * a₀ + t) ^ 2 * (1 + t ^ 2 * (t * up3)) ^ 2 +
    2 * (2 * a₀ + t) * (2 * a₀ ^ 2 * (2 * s3 + y₀ * sh3)) +
    2 * (a₀ ^ 2 * y₀ ^ 2 + (a₀ + t) ^ 2) * dekQ11_dB2 a₀ t y₀ sh3 c2 s3 +
    2 * (a₀ ^ 2 * y₀ ^ 2 + (a₀ + t) ^ 2) * dekQ11_dB1 a₀ t y₀ sh3 c2 s3 * t ^ 3 * vp +
    (dekQ11_dB1 a₀ t y₀ sh3 c2 s3) ^ 2 * t ^ 2 * (1 + t ^ 4 * vp) +
    (a₀ ^ 2 * y₀ ^ 2 + (a₀ + t) ^ 2) ^ 2 * vp -
    4 * a₀ * (a₀ ^ 2 * (2 * s3 + (1 - y₀ ^ 2) * up3)) -
    4 * a₀ * (2 * a₀ + t) * dekQ11_comb a₀ t y₀ sh3 c2 up3 s3 -
    up3 * (2 * (t * (2 * a₀ + t) ^ 2 - a₀ ^ 2 * (1 - y₀ ^ 2) * (4 * a₀ + t)) +
      t ^ 2 * up3 * (-a₀ ^ 2 * (1 - y₀ ^ 2) + t ^ 2) * (2 * a₀ + t) ^ 2)

private lemma continuous_dekQ11Poly {f1 f2 f3 f4 f5 : ℝ → ℝ} (a₀ y₀ : ℝ)
    (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3)
    (h4 : Continuous f4) (h5 : Continuous f5) :
    Continuous (fun t : ℝ => dekQ11Poly a₀ t y₀ (f1 t) (f2 t) (f3 t) (f4 t) (f5 t)) := by
  have hcW : Continuous (fun t => dekQ11_W t y₀ (f1 t) (f2 t)) := by
    unfold dekQ11_W; fun_prop
  have hcdA3 : Continuous (fun t => dekQ11_dA3 a₀ t y₀ (f1 t) (f5 t)) := by
    unfold dekQ11_dA3; fun_prop
  have hcdB2 : Continuous (fun t => dekQ11_dB2 a₀ t y₀ (f1 t) (f2 t) (f5 t)) := by
    unfold dekQ11_dB2; fun_prop
  have hcdB1 : Continuous (fun t => dekQ11_dB1 a₀ t y₀ (f1 t) (f2 t) (f5 t)) := by
    unfold dekQ11_dB1; fun_prop
  have hcdCt2 : Continuous (fun t => dekQ11_dCt2 a₀ t y₀ (f1 t) (f2 t) (f5 t)) := by
    unfold dekQ11_dCt2; fun_prop
  have hcdDt2 : Continuous (fun t => dekQ11_dDt2 a₀ t y₀ (f1 t) (f2 t) (f5 t)) := by
    unfold dekQ11_dDt2; fun_prop
  have hccomb : Continuous (fun t => dekQ11_comb a₀ t y₀ (f1 t) (f2 t) (f3 t) (f5 t)) := by
    unfold dekQ11_comb; fun_prop
  unfold dekQ11Poly
  fun_prop

private lemma dekF11_q2_alg (a₀ t y₀ sh3 c2 up3 vp s3 : ℝ) :
    let sh := t * sh3
    let ch := 2 + t ^ 2 * c2
    let up := t * up3
    let s2 := t * s3
    let AK := -a₀ ^ 2 * (1 - y₀ ^ 2) + t ^ 2
    let BK := a₀ ^ 2 * y₀ ^ 2 + (a₀ + t) ^ 2
    let CtK := a₀ * (a₀ * (1 - y₀ ^ 2) + t)
    let EUs := 1 + t ^ 2 * up
    let EVs := 1 + t ^ 4 * vp
    let dA3 := (1 / 4 : ℝ) * a₀ ^ 2 * (y₀ ^ 2 - 1) * t * sh ^ 2 * (4 + t ^ 4 * sh ^ 2) +
      4 * a₀ * s2 * (1 + a₀ * t * s2)
    let dB := (1 / 4 : ℝ) * a₀ ^ 2 * (y₀ * t ^ 2 * sh ^ 2 + sh * ch) *
        (4 * y₀ + y₀ * t ^ 4 * sh ^ 2 + t ^ 2 * sh * ch) +
      4 * a₀ * s2 * (a₀ + t + a₀ * t ^ 2 * s2)
    let dCt := (1 / 2 : ℝ) * a₀ * (a₀ * (1 - y₀ ^ 2) * t ^ 2 * sh ^ 2 +
        t * (t ^ 2 * sh ^ 2 + y₀ * sh * ch) +
        2 * a₀ * s2 * ((2 + t ^ 4 * sh ^ 2) + y₀ * (t ^ 2 * sh * ch)))
    let dDt := -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y₀) ^ 4 + (1 - y₀) ^ 4) *
        t ^ 2 * sh ^ 2 * (4 + t ^ 4 * sh ^ 2) +
        4 * y₀ * (1 + y₀ ^ 2) * (2 + t ^ 4 * sh ^ 2) * sh * ch) +
      (1 - y₀ ^ 2) * 4 * a₀ * s2 * (2 * a₀ + t + a₀ * t ^ 2 * s2)
    let combCt := EUs * dCt + up * CtK
    a₀ ^ 2 * dDt - dA3 * t * (2 * a₀ + t) ^ 2 * EUs ^ 2 +
      (2 * BK * dB + t ^ 2 * dB ^ 2) * EVs + BK ^ 2 * t ^ 2 * vp -
      4 * a₀ * (2 * a₀ + t) * combCt - up * (2 + t ^ 2 * up) * AK * (2 * a₀ + t) ^ 2 =
    t ^ 2 * dekQ11Poly a₀ t y₀ sh3 c2 up3 vp s3 := by
  unfold dekQ11Poly dekQ11_dDt2 dekQ11_dA3 dekQ11_dB1 dekQ11_dB2 dekQ11_W dekQ11_comb dekQ11_dCt2
  dsimp only
  ring

private lemma dekF11_eq_t_sq_dekQ11Poly (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (t y₀ sh3 c2 up3 s3 : ℝ)
    (hsh : dekSh N q t y₀ = t * sh3) (hch : dekCh N q t y₀ = 2 + t ^ 2 * c2)
    (hup : dekUp N q t y₀ = t * up3) (hs2 : weylReducedSigma N q t y₀ = t * s3) :
    dekF11 a₀ N q t y₀ = t ^ 2 * dekQ11Poly a₀ t y₀ sh3 c2 up3 (dekVp N q t y₀) s3 := by
  unfold dekF11 dekCombCt dekEUs dekEVs dekDA3 dekDB dekDCt dekDDt
  rw [hsh, hup, hs2, hch]
  exact dekF11_q2_alg a₀ t y₀ sh3 c2 up3 (dekVp N q t y₀) s3

private lemma dekF11_kerr_zero (a₀ t y₀ : ℝ) :
    dekF11 a₀ 2 (fun _ => 0) t y₀ = 0 := by
  have hk := dek_kerr_zero_aux a₀ t y₀
  unfold dekF11
  rw [hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.2.1,
      hk.2.2.2.2.2.2.2.2.2.2.2]
  ring

private def dekQ11Factor (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (y₀ t : ℝ) : ℝ :=
  let sh3 := weylRed3Phi N q t y₀ *
    (expSlope (t ^ 2 * weylReducedPhi N q t y₀) + expSlope (-(t ^ 2 * weylReducedPhi N q t y₀)))
  let up3 := 2 * weylRed3U N q t y₀ * expSlope (2 * (t ^ 2 * weylReducedU N q t y₀))
  let c2 := weylReducedPhi N q t y₀ *
    (expSlope (t ^ 2 * weylReducedPhi N q t y₀) - expSlope (-(t ^ 2 * weylReducedPhi N q t y₀)))
  let s3 := weylRed3Sigma N q t y₀
  dekQ11Poly a₀ t y₀ sh3 c2 up3 (dekVp N q t y₀) s3

private lemma continuous_dekQ11Factor_aux {u3 p3 s3 phi u2 vp : ℝ → ℝ} (a₀ y₀ : ℝ)
    (hu3 : Continuous u3) (hp3 : Continuous p3) (hs3 : Continuous s3)
    (hphi : Continuous phi) (hu2 : Continuous u2) (hvp : Continuous vp) :
    Continuous (fun t : ℝ =>
      dekQ11Poly a₀ t y₀
        (p3 t * (expSlope (t ^ 2 * phi t) + expSlope (-(t ^ 2 * phi t))))
        (phi t * (expSlope (t ^ 2 * phi t) - expSlope (-(t ^ 2 * phi t))))
        (2 * u3 t * expSlope (2 * (t ^ 2 * u2 t)))
        (vp t)
        (s3 t)) := by
  have hexp : Continuous expSlope := contDiff_expSlope.continuous
  refine continuous_dekQ11Poly a₀ y₀ ?_ ?_ ?_ hvp hs3
  · fun_prop
  · fun_prop
  · fun_prop

private lemma continuous_slice2D {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (y₀ : ℝ) :
    Continuous (fun t : ℝ => F t y₀) :=
  hF.comp (continuous_id.prodMk continuous_const)

private lemma continuous_dekQ11Factor (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (y₀ : ℝ) :
    Continuous (dekQ11Factor a₀ N q y₀) := by
  have hcd3 := contDiff_weylRed3 N q
  exact continuous_dekQ11Factor_aux a₀ y₀
    (continuous_slice2D hcd3.1.continuous y₀)
    (continuous_slice2D hcd3.2.1.continuous y₀)
    (continuous_slice2D hcd3.2.2.continuous y₀)
    (continuous_slice2D (contDiff_weylReducedPhi N q).continuous y₀)
    (continuous_slice2D (contDiff_weylReducedU N q).continuous y₀)
    (continuous_slice2D (contDiff_dekVp N q).continuous y₀)

private lemma dekF11_sub_kerr_eq_sq (a₀ : ℝ) (N : ℕ) {q : ℕ → ℝ} (hq2 : q 2 = 0) (t y₀ : ℝ) :
    dekF11 a₀ N q t y₀ - dekF11 a₀ 2 (fun _ => 0) t y₀ =
      t ^ 2 * dekQ11Factor a₀ N q y₀ t := by
  rw [dekF11_kerr_zero, sub_zero]
  have hw := weylReduced_eq_r_mul_of_q2_zero N hq2 t y₀
  have hsh : dekSh N q t y₀ =
      t * (weylRed3Phi N q t y₀ *
        (expSlope (t ^ 2 * weylReducedPhi N q t y₀) +
         expSlope (-(t ^ 2 * weylReducedPhi N q t y₀)))) := by
    unfold dekSh
    rw [hw.2.1, mul_assoc]
  have hup' : dekUp N q t y₀ =
      t * (2 * weylRed3U N q t y₀ * expSlope (2 * (t ^ 2 * weylReducedU N q t y₀))) := by
    unfold dekUp
    have hmul : 2 * (t * weylRed3U N q t y₀) = t * (2 * weylRed3U N q t y₀) := by ring
    conv_lhs => arg 1; rw [hw.1, hmul]
    rw [mul_assoc]
  exact dekF11_eq_t_sq_dekQ11Poly a₀ N q t y₀ _ _ _ _
    hsh (dekCh_eq_two_add_r_sq N q t y₀) hup' hw.2.2

private lemma dek_horizon_pderiv_13_q2_zero {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {x : Vec4} (hx : x ∈ nhekHorizon4) (hq2 : q 2 = 0) :
    pderiv4 1 (fun z => dekF13 a₀ N q (z 1) (z 2) / dekDen a₀ N q (z 1) (z 2)) x =
      pderiv4 1 (fun z => dekF13 a₀ 2 (fun _ => 0) (z 1) (z 2) /
        dekDen a₀ 2 (fun _ => 0) (z 1) (z 2)) x := by
  let y₀ := x 2
  have ha2 : a₀ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ha₀)
  have h1py0 : 1 + y₀ ^ 2 ≠ 0 := by positivity
  have hpair4 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1, z 2)) :=
    (contDiff_coord4 1).prodMk (contDiff_coord4 2)
  have hpair_t : Continuous (fun t : ℝ => (t, y₀)) := continuous_id.prodMk continuous_const
  have hsh_coord : ∀ t : ℝ, (x + t • basisVec4 1) 1 = t ∧ (x + t • basisVec4 1) 2 = y₀ :=
    fun t => ⟨by simp [basisVec4_apply, hx.1], by simp [basisVec4_apply, y₀]⟩
  have hden0_ne : ∀ (N' : ℕ) (q' : ℕ → ℝ), dekDen a₀ N' q' (x 1) (x 2) ≠ 0 := by
    intro N' q'; rw [hx.1]
    have : dekDen a₀ N' q' 0 (x 2) = a₀ ^ 2 * (1 + y₀ ^ 2) := by
      unfold dekDen dekEUs dekBs; dsimp [y₀]; ring
    rw [this]; exact mul_ne_zero ha2 h1py0
  let qDen : ℝ → ℝ := fun t =>
    dekUp N q t y₀ * (a₀ ^ 2 * y₀ ^ 2 + (a₀ + t) ^ 2) + dekEUs N q t y₀ * dekDB a₀ N q t y₀
  have hqDen_cont : ContinuousAt qDen 0 := by
    have h1 := (contDiff_dekUp N q).continuous.comp hpair_t
    have h2 := (contDiff_dekEUs N q).continuous.comp hpair_t
    have h3 := (contDiff_dekDB a₀ N q).continuous.comp hpair_t
    exact (by dsimp [qDen]; fun_prop : Continuous qDen).continuousAt
  have hDen_sq : ∀ t : ℝ,
      dekDen a₀ N q ((x + t • basisVec4 1) 1) ((x + t • basisVec4 1) 2) -
        dekDen a₀ 2 (fun _ => 0) ((x + t • basisVec4 1) 1) ((x + t • basisVec4 1) 2) =
      t ^ 2 * qDen t := by
    intro t
    rw [(hsh_coord t).1, (hsh_coord t).2, (dek_kerr_zero_aux a₀ t y₀).2.2.2.2.2.2.2.2.2.2.1]
    dsimp [qDen]; unfold dekDen dekEUs dekBs; ring
  have hcd3 := contDiff_weylRed3 N q
  let u3f : ℝ → ℝ := fun t => weylRed3U N q t y₀
  let p3f : ℝ → ℝ := fun t => weylRed3Phi N q t y₀
  let s3f : ℝ → ℝ := fun t => weylRed3Sigma N q t y₀
  let sh3f : ℝ → ℝ := fun t => p3f t *
    (expSlope (t ^ 2 * weylReducedPhi N q t y₀) + expSlope (-(t ^ 2 * weylReducedPhi N q t y₀)))
  let up3f : ℝ → ℝ := fun t => 2 * u3f t * expSlope (2 * (t ^ 2 * weylReducedU N q t y₀))
  let c2f : ℝ → ℝ := fun t => weylReducedPhi N q t y₀ *
    (expSlope (t ^ 2 * weylReducedPhi N q t y₀) - expSlope (-(t ^ 2 * weylReducedPhi N q t y₀)))
  have hu3_cont : Continuous u3f := hcd3.1.continuous.comp hpair_t
  have hp3_cont : Continuous p3f := hcd3.2.1.continuous.comp hpair_t
  have hs3_cont : Continuous s3f := hcd3.2.2.continuous.comp hpair_t
  have hphi_cont : Continuous (fun t => weylReducedPhi N q t y₀) :=
    (contDiff_weylReducedPhi N q).continuous.comp hpair_t
  have hu2_cont : Continuous (fun t => weylReducedU N q t y₀) :=
    (contDiff_weylReducedU N q).continuous.comp hpair_t
  have hexp_cont : Continuous expSlope := contDiff_expSlope.continuous
  have hsh3_cont : Continuous sh3f := by dsimp [sh3f]; fun_prop
  have hup3_cont : Continuous up3f := by dsimp [up3f]; fun_prop
  have hc2_cont : Continuous c2f := by dsimp [c2f]; fun_prop
  have hsh_eq : ∀ t : ℝ, dekSh N q t y₀ = t * sh3f t := by
    intro t
    have hp := (weylReduced_eq_r_mul_of_q2_zero N hq2 t y₀).2.1
    change weylReducedPhi N q t y₀ *
        (expSlope (t ^ 2 * weylReducedPhi N q t y₀) +
         expSlope (-(t ^ 2 * weylReducedPhi N q t y₀))) =
      t * (p3f t *
        (expSlope (t ^ 2 * weylReducedPhi N q t y₀) +
         expSlope (-(t ^ 2 * weylReducedPhi N q t y₀))))
    conv_lhs => arg 1; rw [hp]
    dsimp [p3f]; ring
  have hup_eq : ∀ t : ℝ, dekUp N q t y₀ = t * up3f t := by
    intro t
    have hu := (weylReduced_eq_r_mul_of_q2_zero N hq2 t y₀).1
    change 2 * weylReducedU N q t y₀ * expSlope (2 * (t ^ 2 * weylReducedU N q t y₀)) =
      t * (2 * u3f t * expSlope (2 * (t ^ 2 * weylReducedU N q t y₀)))
    conv_lhs => arg 1; arg 2; rw [hu]
    dsimp [u3f]; ring
  have hs2_eq : ∀ t : ℝ, weylReducedSigma N q t y₀ = t * s3f t :=
    fun t => (weylReduced_eq_r_mul_of_q2_zero N hq2 t y₀).2.2
  have hch_eq : ∀ t : ℝ, dekCh N q t y₀ = 2 + t ^ 2 * c2f t :=
    fun t => dekCh_eq_two_add_r_sq N q t y₀
  let dCt2 : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * a₀ * (a₀ * (1 - y₀ ^ 2) * t ^ 2 * (sh3f t) ^ 2 +
      (t ^ 3 * (sh3f t) ^ 2 + y₀ * sh3f t * (2 + t ^ 2 * c2f t)) +
      2 * a₀ * s3f t * (t ^ 5 * (sh3f t) ^ 2 + y₀ * t ^ 2 * sh3f t * (2 + t ^ 2 * c2f t)))
  let combCt2 : ℝ → ℝ := fun t =>
    dCt2 t + t ^ 2 * up3f t * (2 * a₀ ^ 2 * s3f t + t * dCt2 t) + a₀ * up3f t
  have hcomb_decomp : ∀ t : ℝ,
      dekCombCt a₀ N q t y₀ =
        t * (a₀ ^ 2 * (2 * s3f t + (1 - y₀ ^ 2) * up3f t)) + t ^ 2 * combCt2 t := by
    intro t
    have hdCt : dekDCt a₀ N q t y₀ = t * (2 * a₀ ^ 2 * s3f t) + t ^ 2 * dCt2 t := by
      unfold dekDCt; rw [hsh_eq t, hs2_eq t, hch_eq t]; dsimp [dCt2]; ring
    unfold dekCombCt dekEUs
    rw [hup_eq t, hdCt]; dsimp [combCt2]; ring
  refine pderiv4_one_quot_eq_of_sq_diffs
    (((contDiff_dekF13 a₀ N q).comp hpair4).contDiffAt)
    (((contDiff_dekF13 a₀ 2 (fun _ => 0)).comp hpair4).contDiffAt)
    (((contDiff_dekDen a₀ N q).comp hpair4).contDiffAt)
    (((contDiff_dekDen a₀ 2 (fun _ => 0)).comp hpair4).contDiffAt)
    (hden0_ne N q) (hden0_ne 2 (fun _ => 0))
    (qN := fun t => -a₀ * dekDDt a₀ N q t y₀ -
      2 * a₀ * (2 * a₀ + t) * (dekEUs N q t y₀) ^ 2 * dekDA3 a₀ N q t y₀ -
      2 * a₀ * up3f t * (2 + t ^ 3 * up3f t) * (2 * a₀ + t) *
        (-a₀ ^ 2 * (1 - y₀ ^ 2) + t ^ 2) +
      2 * (-2 * a₀ ^ 2 + 2 * a₀ * t + t ^ 2) *
        (a₀ ^ 2 * (2 * s3f t + (1 - y₀ ^ 2) * up3f t) + t * combCt2 t))
    ?_ hqDen_cont ?_ hDen_sq
  · have h1 := (contDiff_dekDDt a₀ N q).continuous.comp hpair_t
    have h2 := (contDiff_dekEUs N q).continuous.comp hpair_t
    have h3 := (contDiff_dekDA3 a₀ N q).continuous.comp hpair_t
    have h5 : Continuous combCt2 := by dsimp [combCt2, dCt2]; fun_prop
    exact (by fun_prop : Continuous _).continuousAt
  · intro t
    rw [(hsh_coord t).1, (hsh_coord t).2]
    unfold dekF13
    have hk := dek_kerr_zero_aux a₀ t y₀
    rw [hk.2.1, hk.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2,
        hcomb_decomp t, hup_eq t]
    ring

private lemma dek_horizon_pderiv_11_q2_zero {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {x : Vec4} (hx : x ∈ nhekHorizon4) (hq2 : q 2 = 0) :
    pderiv4 1 (fun z => dekF11 a₀ N q (z 1) (z 2) / dekDen a₀ N q (z 1) (z 2)) x =
      pderiv4 1 (fun z => dekF11 a₀ 2 (fun _ => 0) (z 1) (z 2) /
        dekDen a₀ 2 (fun _ => 0) (z 1) (z 2)) x := by
  let y₀ := x 2
  have ha2 : a₀ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ha₀)
  have h1py0 : 1 + y₀ ^ 2 ≠ 0 := by positivity
  have hpair4 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1, z 2)) :=
    (contDiff_coord4 1).prodMk (contDiff_coord4 2)
  have hpair_t : Continuous (fun t : ℝ => (t, y₀)) := continuous_id.prodMk continuous_const
  have hsh_coord : ∀ t : ℝ, (x + t • basisVec4 1) 1 = t ∧ (x + t • basisVec4 1) 2 = y₀ :=
    fun t => ⟨by simp [basisVec4_apply, hx.1], by simp [basisVec4_apply, y₀]⟩
  have hden0_ne : ∀ (N' : ℕ) (q' : ℕ → ℝ), dekDen a₀ N' q' (x 1) (x 2) ≠ 0 := by
    intro N' q'; rw [hx.1]
    have : dekDen a₀ N' q' 0 (x 2) = a₀ ^ 2 * (1 + y₀ ^ 2) := by
      unfold dekDen dekEUs dekBs; dsimp [y₀]; ring
    rw [this]; exact mul_ne_zero ha2 h1py0
  let qDen : ℝ → ℝ := fun t =>
    dekUp N q t y₀ * (a₀ ^ 2 * y₀ ^ 2 + (a₀ + t) ^ 2) + dekEUs N q t y₀ * dekDB a₀ N q t y₀
  have hqDen_cont : ContinuousAt qDen 0 := by
    have h1 := (contDiff_dekUp N q).continuous.comp hpair_t
    have h2 := (contDiff_dekEUs N q).continuous.comp hpair_t
    have h3 := (contDiff_dekDB a₀ N q).continuous.comp hpair_t
    exact (by dsimp [qDen]; fun_prop : Continuous qDen).continuousAt
  have hDen_sq : ∀ t : ℝ,
      dekDen a₀ N q ((x + t • basisVec4 1) 1) ((x + t • basisVec4 1) 2) -
        dekDen a₀ 2 (fun _ => 0) ((x + t • basisVec4 1) 1) ((x + t • basisVec4 1) 2) =
      t ^ 2 * qDen t := by
    intro t
    rw [(hsh_coord t).1, (hsh_coord t).2, (dek_kerr_zero_aux a₀ t y₀).2.2.2.2.2.2.2.2.2.2.1]
    dsimp [qDen]; unfold dekDen dekEUs dekBs; ring
  refine pderiv4_one_quot_eq_of_sq_diffs
    (((contDiff_dekF11 a₀ N q).comp hpair4).contDiffAt)
    (((contDiff_dekF11 a₀ 2 (fun _ => 0)).comp hpair4).contDiffAt)
    (((contDiff_dekDen a₀ N q).comp hpair4).contDiffAt)
    (((contDiff_dekDen a₀ 2 (fun _ => 0)).comp hpair4).contDiffAt)
    (hden0_ne N q) (hden0_ne 2 (fun _ => 0))
    (qN := dekQ11Factor a₀ N q y₀)
    (continuous_dekQ11Factor a₀ N q y₀).continuousAt
    hqDen_cont ?_ hDen_sq
  intro t
  rw [(hsh_coord t).1, (hsh_coord t).2]
  exact dekF11_sub_kerr_eq_sq a₀ N hq2 t y₀

private lemma dek_horizon_pderiv_q2_zero {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {x : Vec4} (hx : x ∈ nhekHorizon4) (hq2 : q 2 = 0) :
    ∀ μ ν : Fin 4,
      pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x =
        pderiv4 1 (fun z => extremalKerrMetric4 a₀ z μ ν) x := by
  intro μ ν
  by_cases h11 : μ = 1 ∧ ν = 1
  · rcases h11 with ⟨rfl, rfl⟩
    simp only [extremalKerrMetric4]
    rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.1,
        funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.1]
    exact dek_horizon_pderiv_11_q2_zero ha₀ N q hx hq2
  · by_cases h13 : μ = 1 ∧ ν = 3
    · rcases h13 with ⟨rfl, rfl⟩
      simp only [extremalKerrMetric4]
      rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.2.1,
          funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.2.1]
      exact dek_horizon_pderiv_13_q2_zero ha₀ N q hx hq2
    · by_cases h31 : μ = 3 ∧ ν = 1
      · rcases h31 with ⟨rfl, rfl⟩
        simp only [extremalKerrMetric4]
        rw [funext fun z => (dek_raw_entries a₀ N q z).2.2.2.2.2.2.2.1,
            funext fun z => (dek_raw_entries a₀ 2 (fun _ => 0) z).2.2.2.2.2.2.2.1]
        exact dek_horizon_pderiv_13_q2_zero ha₀ N q hx hq2
      · exact dek_horizon_pderiv_non1 ha₀ N q hx μ ν ⟨h11, h13, h31⟩

/-! ### 3. Part 2 of Main Theorem 2(d): Single-multipole spin-2 eigenmode realization -/

private lemma weylPotentials_single_multipole {n : ℕ} (hn : 2 ≤ n) (c r y : ℝ) :
    let q_single : ℕ → ℝ := fun m => if m = n then c else 0
    weylPotentialU n q_single r y = r ^ n * (c * legendreP n y) ∧
    weylPotentialPhi n q_single r y = r ^ n * (c * legendreP (n - 1) y) ∧
    weylPotentialSigma n q_single r y =
      r ^ n * (c * (y * legendreP (n - 1) y - legendreP (n - 2) y)) ∧
    weylPotentialV n q_single r y =
      r ^ n * (r ^ n * (((n : ℝ) * (n : ℝ) / ((n : ℝ) + (n : ℝ))) * c * c *
        (legendreP n y * legendreP n y - legendreP (n - 1) y * legendreP (n - 1) y))) := by
  dsimp only
  have hn_mem : n ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hn, le_refl n⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold weylPotentialU
    rw [Finset.sum_eq_single n]
    · simp; ring
    · intro m _ hmn; simp [hmn]
    · intro hnot; exact False.elim (hnot hn_mem)
  · unfold weylPotentialPhi
    rw [Finset.sum_eq_single n]
    · simp; ring
    · intro m _ hmn; simp [hmn]
    · intro hnot; exact False.elim (hnot hn_mem)
  · unfold weylPotentialSigma
    rw [Finset.sum_eq_single n]
    · simp; ring
    · intro m _ hmn; simp [hmn]
    · intro hnot; exact False.elim (hnot hn_mem)
  · unfold weylPotentialV
    rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte]
        have hpow : r ^ (n + n) = r ^ n * r ^ n := pow_add r n n
        rw [hpow]; ring
      · intro k _ hkn; simp [hkn]
      · intro hnot; exact False.elim (hnot hn_mem)
    · intro m _ hmn
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hmn]
    · intro hnot; exact False.elim (hnot hn_mem)

private lemma dek_spin2_realization_part2 {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n)
    (c v y φ : ℝ) (hy : |y| < 1) :
    let q_single : ℕ → ℝ := fun m => if m = n then c else 0
    let ΔG := fun r =>
      distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)
    let amp := (2 * c / ((n : ℝ) * ((n : ℝ) - 1))) *
      ((1 - y ^ 2) / (1 + y ^ 2)) * spin2LegendreMode n y
    Tendsto (fun r => ΔG r 2 2 / (r ^ n * extKerrGyy a₀ y)) (𝓝[≠] (0 : ℝ)) (𝓝 (-amp)) ∧
    Tendsto (fun r => ΔG r 3 3 / (r ^ n * extKerrGpp a₀ y)) (𝓝[≠] (0 : ℝ)) (𝓝 amp) := by
  dsimp only
  let q_single : ℕ → ℝ := fun m => if m = n then c else 0
  have hn0 : n ≠ 0 := by omega
  have hn_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_ne_zero (by linarith) (by linarith)
  have h1my2_pos : 0 < 1 - y ^ 2 := by have hlt := abs_lt.mp hy; nlinarith
  have h1my2 : 1 - y ^ 2 ≠ 0 := ne_of_gt h1my2_pos
  have h1py2 : 1 + y ^ 2 ≠ 0 := by positivity
  have ha2 : a₀ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ha₀)
  have hgyy_ne : extKerrGyy a₀ y ≠ 0 := ne_of_gt (by unfold extKerrGyy; positivity)
  have hgpp_ne : extKerrGpp a₀ y ≠ 0 := ne_of_gt (by unfold extKerrGpp; positivity)
  let u₀ : ℝ := c * legendreP n y
  let p₀ : ℝ := c * legendreP (n - 1) y
  let s₀ : ℝ := c * (y * legendreP (n - 1) y - legendreP (n - 2) y)
  let v₀ : ℝ := ((n : ℝ) * (n : ℝ) / ((n : ℝ) + (n : ℝ))) * c * c *
    (legendreP n y * legendreP n y - legendreP (n - 1) y * legendreP (n - 1) y)
  let du : ℝ → ℝ := fun r => 2 * u₀ * expSlope (2 * (r ^ n * u₀))
  let dv : ℝ → ℝ := fun r => 2 * (r ^ n * v₀) * expSlope (2 * (r ^ n * (r ^ n * v₀)))
  let dp2 : ℝ → ℝ := fun r => 2 * p₀ * expSlope (2 * (r ^ n * p₀))
  let dpm2 : ℝ → ℝ := fun r => -2 * p₀ * expSlope (-2 * (r ^ n * p₀))
  let dp4 : ℝ → ℝ := fun r => 4 * p₀ * expSlope (4 * (r ^ n * p₀))
  let dpm4 : ℝ → ℝ := fun r => -4 * p₀ * expSlope (-4 * (r ^ n * p₀))
  have hexp_cont : Continuous expSlope := contDiff_expSlope.continuous
  have hdu_cont : Continuous du := by dsimp [du]; fun_prop
  have hdv_cont : Continuous dv := by dsimp [dv]; fun_prop
  have hdp2_cont : Continuous dp2 := by dsimp [dp2]; fun_prop
  have hdpm2_cont : Continuous dpm2 := by dsimp [dpm2]; fun_prop
  have hdp4_cont : Continuous dp4 := by dsimp [dp4]; fun_prop
  have hdpm4_cont : Continuous dpm4 := by dsimp [dpm4]; fun_prop
  have hexp_eq : ∀ r : ℝ,
      Real.exp (2 * weylPotentialU n q_single r y) = 1 + r ^ n * du r ∧
      Real.exp (2 * weylPotentialV n q_single r y) = 1 + r ^ n * dv r ∧
      Real.exp (2 * weylPotentialPhi n q_single r y) = 1 + r ^ n * dp2 r ∧
      Real.exp (-2 * weylPotentialPhi n q_single r y) = 1 + r ^ n * dpm2 r ∧
      Real.exp (4 * weylPotentialPhi n q_single r y) = 1 + r ^ n * dp4 r ∧
      Real.exp (-4 * weylPotentialPhi n q_single r y) = 1 + r ^ n * dpm4 r := by
    intro r
    have hpot := weylPotentials_single_multipole hn c r y
    change weylPotentialU n q_single r y = r ^ n * u₀ ∧
      weylPotentialPhi n q_single r y = r ^ n * p₀ ∧
      weylPotentialSigma n q_single r y = r ^ n * s₀ ∧
      weylPotentialV n q_single r y = r ^ n * (r ^ n * v₀) at hpot
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpot.1]; dsimp [du]; have h := mul_expSlope (2 * (r ^ n * u₀)); linarith
    · rw [hpot.2.2.2]; dsimp [dv]; have h := mul_expSlope (2 * (r ^ n * (r ^ n * v₀))); linarith
    · rw [hpot.2.1]; dsimp [dp2]; have h := mul_expSlope (2 * (r ^ n * p₀)); linarith
    · rw [hpot.2.1]; dsimp [dpm2]; have h := mul_expSlope (-2 * (r ^ n * p₀)); linarith
    · rw [hpot.2.1]; dsimp [dp4]; have h := mul_expSlope (4 * (r ^ n * p₀)); linarith
    · rw [hpot.2.1]; dsimp [dpm4]; have h := mul_expSlope (-4 * (r ^ n * p₀)); linarith
  let BK : ℝ → ℝ := fun r => a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2
  let AK : ℝ → ℝ := fun r => r ^ 2 - (1 - y ^ 2) * a₀ ^ 2
  let CtK : ℝ → ℝ := fun r => a₀ ^ 2 * (1 - y ^ 2) + a₀ * r
  let DtK : ℝ → ℝ := fun r =>
    -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 + y) ^ 4 + (1 - y) ^ 4) +
      (1 - y ^ 2) * ((2 * a₀ + r) ^ 2 - (1 / 2 : ℝ) * a₀ ^ 2 * (1 - y ^ 2))
  let dC_n : ℝ → ℝ := fun r => (1 / 2 : ℝ) * a₀ * (dp2 r + dpm2 r)
  let dS_n : ℝ → ℝ := fun r => (1 / 2 : ℝ) * a₀ * (dp2 r - dpm2 r)
  let dA_n : ℝ → ℝ := fun r =>
    4 * a₀ * r * s₀ + r ^ n * (4 * a₀ ^ 2 * s₀ ^ 2) -
      (1 - y ^ 2) * (2 * a₀ * dC_n r + r ^ n * (dC_n r) ^ 2)
  let dB_n : ℝ → ℝ := fun r =>
    (1 / 4 : ℝ) * a₀ ^ 2 *
        (4 * y * ((1 + y) * dp2 r - (1 - y) * dpm2 r) +
          r ^ n * ((1 + y) * dp2 r - (1 - y) * dpm2 r) ^ 2) +
      4 * a₀ * (a₀ + r) * s₀ + r ^ n * (4 * a₀ ^ 2 * s₀ ^ 2)
  let dCt_n : ℝ → ℝ := fun r =>
    a₀ * (1 - y ^ 2) * dC_n r + 2 * a₀ ^ 2 * s₀ +
      (r + r ^ n * (2 * a₀ * s₀)) * (dC_n r + y * dS_n r)
  let dDt_n : ℝ → ℝ := fun r =>
    -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 + y) ^ 4 * dp4 r + (1 - y) ^ 4 * dpm4 r) +
      (1 - y ^ 2) * (4 * a₀ * (2 * a₀ + r) * s₀ + r ^ n * (4 * a₀ ^ 2 * s₀ ^ 2))
  have hABCD_single : ∀ r : ℝ,
      weylErnstA a₀ n q_single r y = AK r + r ^ n * dA_n r ∧
      distortedExtremalKerrB a₀ n q_single r y = BK r + r ^ n * dB_n r ∧
      weylErnstCt a₀ n q_single r y = CtK r + r ^ n * dCt_n r ∧
      weylErnstDt a₀ n q_single r y = DtK r + r ^ n * dDt_n r := by
    intro r
    have hpot := weylPotentials_single_multipole hn c r y
    have hsig : weylPotentialSigma n q_single r y = r ^ n * s₀ := hpot.2.2.1
    have he := hexp_eq r
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold weylErnstA weylErnstX weylErnstC
      rw [hsig, he.2.2.1, he.2.2.2.1]; dsimp [AK, dA_n, dC_n]; ring
    · unfold distortedExtremalKerrB
      dsimp only
      rw [hsig, he.2.2.1, he.2.2.2.1]; dsimp [BK, dB_n]; ring
    · unfold weylErnstCt weylErnstX weylErnstC weylErnstS
      rw [hsig, he.2.2.1, he.2.2.2.1]; dsimp [CtK, dCt_n, dC_n, dS_n]; ring
    · unfold weylErnstDt weylErnstX
      rw [hsig, he.2.2.2.2.1, he.2.2.2.2.2]; dsimp [DtK, dDt_n]; ring
  have hABCD_kerr : ∀ r : ℝ,
      weylPotentialU 2 (fun _ => 0) r y = 0 ∧
      weylPotentialV 2 (fun _ => 0) r y = 0 ∧
      weylErnstA a₀ 2 (fun _ => 0) r y = AK r ∧
      distortedExtremalKerrB a₀ 2 (fun _ => 0) r y = BK r ∧
      weylErnstCt a₀ 2 (fun _ => 0) r y = CtK r ∧
      weylErnstDt a₀ 2 (fun _ => 0) r y = DtK r := by
    intro r
    have hu0 : weylPotentialU 2 (fun _ => 0) r y = 0 := by
      rw [weylPotentialU_eq_r_sq_mul]; simp
    have hp0 : weylPotentialPhi 2 (fun _ => 0) r y = 0 := by
      rw [weylPotentialPhi_eq_r_sq_mul]; simp
    have hs0 : weylPotentialSigma 2 (fun _ => 0) r y = 0 := by
      rw [weylPotentialSigma_eq_r_sq_mul]; simp
    have hv0 : weylPotentialV 2 (fun _ => 0) r y = 0 := by
      rw [weylPotentialV_eq_r_pow4_mul]; simp
    refine ⟨hu0, hv0, ?_, ?_, ?_, ?_⟩
    · unfold weylErnstA weylErnstX weylErnstC; rw [hp0, hs0]; simp only [mul_zero, Real.exp_zero]
      dsimp [AK]; ring
    · unfold distortedExtremalKerrB; dsimp only; rw [hp0, hs0]; simp only [mul_zero, Real.exp_zero]
      dsimp [BK]; ring
    · unfold weylErnstCt weylErnstX weylErnstC weylErnstS; rw [hp0, hs0]
      simp only [mul_zero, Real.exp_zero]; dsimp [CtK]; ring
    · unfold weylErnstDt weylErnstX; rw [hp0, hs0]; simp only [mul_zero, Real.exp_zero]
      dsimp [DtK]; ring
  have hr0_pow : (0 : ℝ) ^ n = 0 := zero_pow hn0
  have hdu0 : du 0 = 2 * u₀ := by simp [du, hr0_pow]
  have hdv0 : dv 0 = 0 := by simp [dv, hr0_pow]
  have hdp2_0 : dp2 0 = 2 * p₀ := by simp [dp2, hr0_pow]
  have hdpm2_0 : dpm2 0 = -2 * p₀ := by simp [dpm2, hr0_pow]
  have hdp4_0 : dp4 0 = 4 * p₀ := by simp [dp4, hr0_pow]
  have hdpm4_0 : dpm4 0 = -4 * p₀ := by simp [dpm4, hr0_pow]
  let spin2Comb : ℝ :=
    4 * y * legendreP (n - 1) y + 4 * (y * legendreP (n - 1) y - legendreP (n - 2) y) -
      2 * (1 + y ^ 2) * legendreP n y
  have hspin2 : spin2Comb =
      -(2 / ((n : ℝ) * ((n : ℝ) - 1))) * (1 - y ^ 2) * spin2LegendreMode n y :=
    legendreP_weyl_spin2_identity hn y
  -- Limit 1: ΔG_{22} / (r^n * extKerrGyy a₀ y) -> -amp
  let Q22 : ℝ → ℝ := fun r => dB_n r * (1 + r ^ n * dv r) + BK r * (dv r - du r)
  have hQ22_cont : Continuous Q22 := by dsimp [Q22, dB_n, BK]; fun_prop
  have hlim22 : Tendsto
      (fun r => (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 2 2 / (r ^ n * extKerrGyy a₀ y))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (-((2 * c / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((1 - y ^ 2) / (1 + y ^ 2)) * spin2LegendreMode n y))) := by
    let den22 : ℝ → ℝ := fun r => (1 + r ^ n * du r) * (1 - y ^ 2) * extKerrGyy a₀ y
    have hden22_cont : Continuous den22 := by dsimp [den22]; fun_prop
    have hden22_0 : den22 0 ≠ 0 := by
      dsimp [den22]; simp only [hr0_pow, zero_mul, add_zero, one_mul]
      exact mul_ne_zero h1my2 hgyy_ne
    have hquot : Tendsto (fun r => Q22 r / den22 r) (𝓝[≠] (0 : ℝ))
        (𝓝 (Q22 0 / den22 0)) :=
      ((hQ22_cont.continuousAt.div hden22_cont.continuousAt hden22_0).tendsto).mono_left
        nhdsWithin_le_nhds
    have hval22 : Q22 0 / den22 0 =
        -((2 * c / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((1 - y ^ 2) / (1 + y ^ 2)) * spin2LegendreMode n y) := by
      have hQ22_0 : Q22 0 = a₀ ^ 2 * c * spin2Comb := by
        dsimp [Q22, dB_n, BK, spin2Comb, u₀, p₀, s₀]
        rw [hr0_pow, hdu0, hdv0, hdp2_0, hdpm2_0]; ring
      have hden0_eq : den22 0 = a₀ ^ 2 * (1 + y ^ 2) := by
        dsimp [den22]; rw [hr0_pow]; unfold extKerrGyy
        apply sub_eq_zero.mp; field_simp [h1my2]; ring
      rw [hQ22_0, hden0_eq, hspin2]
      apply sub_eq_zero.mp
      field_simp [ha2, h1py2, hn_ne]
      ring
    rw [hval22] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr_ne
    have hrn_ne : r ^ n ≠ 0 := pow_ne_zero n hr_ne
    have hent1 := (distortedExtremalKerrMetric4_entries a₀ n q_single (mkVec4 v r y φ)).2.2.2.2.2.1
    have hent0 := (distortedExtremalKerrMetric4_entries a₀ 2 (fun _ => 0)
      (mkVec4 v r y φ)).2.2.2.2.2.1
    simp only [mkVec4_one, mkVec4_two] at hent1 hent0
    change Q22 r / den22 r =
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 2 2 -
        distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) (mkVec4 v r y φ) 2 2) /
      (r ^ n * extKerrGyy a₀ y)
    rw [hent1, hent0, (hABCD_kerr r).1, (hABCD_kerr r).2.1, (hABCD_kerr r).2.2.2.1]
    simp only [mul_zero, Real.exp_zero, mul_one, one_mul]
    have heu_pos : 1 + r ^ n * du r ≠ 0 := by
      rw [← (hexp_eq r).1]; exact Real.exp_ne_zero _
    rw [(hexp_eq r).1, (hexp_eq r).2.1, (hABCD_single r).2.1]
    have hnum_id : (BK r + r ^ n * dB_n r) * (1 + r ^ n * dv r) - BK r * (1 + r ^ n * du r) =
        r ^ n * Q22 r := by dsimp [Q22]; ring
    dsimp [den22]
    generalize Q22 r = q22 at hnum_id ⊢
    generalize 1 + r ^ n * du r = EU at heu_pos hnum_id ⊢
    generalize (BK r + r ^ n * dB_n r) * (1 + r ^ n * dv r) = N1 at hnum_id ⊢
    generalize BK r = bk at hnum_id ⊢
    have hN1 : N1 = bk * EU + r ^ n * q22 := by linarith
    rw [hN1]
    apply sub_eq_zero.mp
    field_simp [heu_pos, h1my2, hrn_ne, hgyy_ne]
    ring
  -- Limit 2: ΔG_{33} / (r^n * extKerrGpp a₀ y) -> +amp
  let Num33K : ℝ → ℝ := fun r => r ^ 2 * DtK r - 4 * a₀ ^ 2 * AK r + 8 * a₀ * r * CtK r
  let dEU2_sq : ℝ → ℝ := fun r => 2 * du r + r ^ n * (du r) ^ 2
  let dNum33_n : ℝ → ℝ := fun r =>
    r ^ 2 * dDt_n r -
      4 * a₀ ^ 2 * (dEU2_sq r * AK r + (1 + r ^ n * dEU2_sq r) * dA_n r) +
      8 * a₀ * r * (du r * CtK r + (1 + r ^ n * du r) * dCt_n r)
  let dDen_n : ℝ → ℝ := fun r => dB_n r + du r * (BK r + r ^ n * dB_n r)
  let Q33 : ℝ → ℝ := fun r => dNum33_n r * BK r - Num33K r * dDen_n r
  have hQ33_cont : Continuous Q33 := by
    dsimp [Q33, dNum33_n, dEU2_sq, Num33K, dDen_n, AK, BK, CtK, DtK, dA_n, dB_n, dCt_n, dDt_n,
      dC_n, dS_n]
    fun_prop
  have hlim33 : Tendsto
      (fun r => (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 3 3 / (r ^ n * extKerrGpp a₀ y))
      (𝓝[≠] (0 : ℝ))
      (𝓝 ((2 * c / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((1 - y ^ 2) / (1 + y ^ 2)) * spin2LegendreMode n y)) := by
    let den33 : ℝ → ℝ := fun r =>
      (1 + r ^ n * du r) * (BK r + r ^ n * dB_n r) * BK r * extKerrGpp a₀ y
    have hden33_cont : Continuous den33 := by dsimp [den33, BK, dB_n]; fun_prop
    have hBK0_ne : BK 0 ≠ 0 := by
      have : BK 0 = a₀ ^ 2 * (1 + y ^ 2) := by dsimp [BK]; ring
      rw [this]; exact mul_ne_zero ha2 h1py2
    have hden33_0 : den33 0 ≠ 0 := by
      dsimp [den33]; simp only [hr0_pow, zero_mul, add_zero, one_mul]
      exact mul_ne_zero (mul_ne_zero hBK0_ne hBK0_ne) hgpp_ne
    have hquot : Tendsto (fun r => Q33 r / den33 r) (𝓝[≠] (0 : ℝ))
        (𝓝 (Q33 0 / den33 0)) :=
      ((hQ33_cont.continuousAt.div hden33_cont.continuousAt hden33_0).tendsto).mono_left
        nhdsWithin_le_nhds
    have hval33 : Q33 0 / den33 0 =
        (2 * c / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((1 - y ^ 2) / (1 + y ^ 2)) * spin2LegendreMode n y := by
      have hQ33_0 : Q33 0 = -4 * a₀ ^ 6 * (1 - y ^ 2) * c * spin2Comb := by
        dsimp [Q33, dNum33_n, dEU2_sq, Num33K, dDen_n, AK, BK, CtK, DtK, dA_n, dB_n, dCt_n,
          dDt_n, dC_n, dS_n, spin2Comb, u₀, p₀, s₀]
        rw [hr0_pow, hdu0, hdp2_0, hdpm2_0, hdp4_0, hdpm4_0]; ring
      have hden0_eq : den33 0 = 4 * a₀ ^ 6 * (1 - y ^ 2) * (1 + y ^ 2) := by
        dsimp [den33, BK]; simp only [hr0_pow, zero_mul, add_zero, one_mul]; unfold extKerrGpp
        apply sub_eq_zero.mp; field_simp [h1py2]; ring
      rw [hQ33_0, hden0_eq, hspin2]
      have ha6 : a₀ ^ 6 ≠ 0 := pow_ne_zero 6 (ne_of_gt ha₀)
      apply sub_eq_zero.mp
      field_simp [ha6, h1my2, h1py2, hn_ne]
      ring
    rw [hval33] at hquot
    refine hquot.congr' ?_
    have hB_pos_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), BK r + r ^ n * dB_n r ≠ 0 := by
      have hc : ContinuousAt (fun r => BK r + r ^ n * dB_n r) 0 :=
        (by dsimp [BK, dB_n]; fun_prop : Continuous _).continuousAt
      have h0 : BK 0 + (0 : ℝ) ^ n * dB_n 0 ≠ 0 := by simpa [hr0_pow] using hBK0_ne
      exact nhdsWithin_le_nhds (hc.eventually_ne h0)
    have hBK_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), BK r ≠ 0 := by
      have hc : ContinuousAt BK 0 := (by dsimp [BK]; fun_prop : Continuous BK).continuousAt
      exact nhdsWithin_le_nhds (hc.eventually_ne hBK0_ne)
    filter_upwards [self_mem_nhdsWithin, hB_pos_ev, hBK_ev] with r hr_ne hBs_ne hBK_ne
    have hrn_ne : r ^ n ≠ 0 := pow_ne_zero n hr_ne
    have hent1 :=
      (distortedExtremalKerrMetric4_entries a₀ n q_single (mkVec4 v r y φ)).2.2.2.2.2.2.1
    have hent0 := (distortedExtremalKerrMetric4_entries a₀ 2 (fun _ => 0)
      (mkVec4 v r y φ)).2.2.2.2.2.2.1
    simp only [mkVec4_one, mkVec4_two] at hent1 hent0
    change Q33 r / den33 r =
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 3 3 -
        distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) (mkVec4 v r y φ) 3 3) /
      (r ^ n * extKerrGpp a₀ y)
    rw [hent1, hent0, (hABCD_kerr r).1, (hABCD_kerr r).2.2.1, (hABCD_kerr r).2.2.2.1,
        (hABCD_kerr r).2.2.2.2.1, (hABCD_kerr r).2.2.2.2.2]
    simp only [mul_zero, Real.exp_zero, one_pow, mul_one, one_mul]
    have heu_pos : 1 + r ^ n * du r ≠ 0 := by
      rw [← (hexp_eq r).1]; exact Real.exp_ne_zero _
    rw [(hexp_eq r).1, (hABCD_single r).1, (hABCD_single r).2.1, (hABCD_single r).2.2.1,
        (hABCD_single r).2.2.2]
    have hnum_id :
        ((r ^ 2 * (DtK r + r ^ n * dDt_n r) -
          4 * a₀ ^ 2 * (1 + r ^ n * du r) ^ 2 * (AK r + r ^ n * dA_n r) +
          8 * a₀ * r * (1 + r ^ n * du r) * (CtK r + r ^ n * dCt_n r)) * BK r) -
        ((1 + r ^ n * du r) * (BK r + r ^ n * dB_n r)) *
          (r ^ 2 * DtK r - 4 * a₀ ^ 2 * AK r + 8 * a₀ * r * CtK r) =
        r ^ n * Q33 r := by
      dsimp [Q33, dNum33_n, dEU2_sq, Num33K, dDen_n]; ring
    dsimp [den33]
    generalize Q33 r = q33 at hnum_id ⊢
    generalize r ^ 2 * (DtK r + r ^ n * dDt_n r) -
        4 * a₀ ^ 2 * (1 + r ^ n * du r) ^ 2 * (AK r + r ^ n * dA_n r) +
        8 * a₀ * r * (1 + r ^ n * du r) * (CtK r + r ^ n * dCt_n r) = N1 at hnum_id ⊢
    generalize r ^ 2 * DtK r - 4 * a₀ ^ 2 * AK r + 8 * a₀ * r * CtK r = N0 at hnum_id ⊢
    generalize 1 + r ^ n * du r = EU at heu_pos hnum_id ⊢
    generalize BK r + r ^ n * dB_n r = Bs at hBs_ne hnum_id ⊢
    generalize BK r = bk at hBK_ne hnum_id ⊢
    have hden1_ne : EU * Bs ≠ 0 := mul_ne_zero heu_pos hBs_ne
    rw [div_sub_div _ _ hden1_ne hBK_ne, hnum_id]
    apply sub_eq_zero.mp
    field_simp [heu_pos, hBs_ne, hBK_ne, hrn_ne, hgpp_ne]
    ring
  exact ⟨hlim22, hlim33⟩

/-- **Main Theorem 2(d) — Identical horizon cross-section & Killing/transverse first-order jet to
extremal Kerr (`q = 0`), and all-order electric spin-2 eigenmode realization**. -/
theorem distortedExtremalKerr_horizon_jets_and_spin2_realization {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    (∀ x ∈ nhekHorizon4,
      distortedExtremalKerrMetric4 a₀ N q x = extremalKerrMetric4 a₀ x ∧
      distortedExtremalKerrMetric4 a₀ N q x 2 2 = extKerrGyy a₀ (x 2) ∧
      distortedExtremalKerrMetric4 a₀ N q x 3 3 = extKerrGpp a₀ (x 2) ∧
      (∀ μ ν : Fin 4, (¬(μ = 1 ∧ ν = 1) ∧ ¬(μ = 1 ∧ ν = 3) ∧ ¬(μ = 3 ∧ ν = 1)) →
        pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x =
          pderiv4 1 (fun z => extremalKerrMetric4 a₀ z μ ν) x) ∧
      (q 2 = 0 → ∀ μ ν : Fin 4,
        pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x =
          pderiv4 1 (fun z => extremalKerrMetric4 a₀ z μ ν) x)) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (c : ℝ) (v y φ : ℝ), |y| < 1 →
      let q_single : ℕ → ℝ := fun m => if m = n then c else 0
      let ΔG := fun r =>
        distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
          extremalKerrMetric4 a₀ (mkVec4 v r y φ)
      let amp := (2 * c / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((1 - y ^ 2) / (1 + y ^ 2)) * spin2LegendreMode n y
      Tendsto (fun r => ΔG r 2 2 / (r ^ n * extKerrGyy a₀ y)) (𝓝[≠] (0 : ℝ)) (𝓝 (-amp)) ∧
      Tendsto (fun r => ΔG r 3 3 / (r ^ n * extKerrGpp a₀ y)) (𝓝[≠] (0 : ℝ)) (𝓝 amp)) := by
  refine ⟨fun x hx => ?_, fun hn c v y φ hy => dek_spin2_realization_part2 ha₀ hn c v y φ hy⟩
  obtain ⟨h1, h2, h3⟩ := dek_horizon_values_and_S2 ha₀ N q hx
  exact ⟨h1, h2, h3, dek_horizon_pderiv_non1 ha₀ N q hx, dek_horizon_pderiv_q2_zero ha₀ N q hx⟩

end TruthMines.BlackHoleUniqueness
