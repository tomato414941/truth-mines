import TruthMines.MaynardMultiBodySieve.MultiBodyCorrelations

/-!
# First-Variation Multi-Body Rayleigh Gain and `k = 53` 4-Body Lower Bound (`M_{53} > 3.9968`)

1. **Pure-Kernel First-Variation Multi-Body Perturbation Theorem
   (`standardMaynardConstant_gt_of_firstVariation`)**:
   Proves completely inside the Lean 4 kernel that for any coordinate-symmetric continuous base
   profile `F` on `R_{k+1}` with positive `L^2` energy and Rayleigh quotient
   `λ_0 = (k + 1) J_0(F) / I_{k+1}(F)`, any coordinate-symmetric continuous perturbation `H`
   (such as a 2-body, 3-body, or 4-body rational power-sum correlation mode) with non-vanishing
   first-variation gradient pairing
   `(k + 1) ⟨M_0 F, M_0 H⟩_{R_k} - λ_0 ⟨F, H⟩_{R_{k+1}} ≠ 0` forces `M_{k+1} > λ_0`.
2. **Explicit 57-Term 4-Body Rational Witness at `k = 53` (`standardMaynardConstant_52_gt_39968_div_10000`)**:
   Fixes the exact 57-term 4-body trial specification (`A = 175`, `coeff_den = 100000`) verified
   in `certificates/maynard-multibody-sieve/` (Claim `multibody-lower-53`), reducing
   `M_{53} > 39968 / 10000 = 3.9968` (surpassing Polymath8b Table 3's `3.98621` and Lewulis
   Table 1's `3.99017`) to `MultiBody53EnergyCert`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
open TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.MaynardMultiBodySieve

/-! ## Section 1: Pure-Kernel First-Variation Multi-Body Perturbation Theorem -/

/-- `L^2` inner product `⟨F, G⟩_{R_n} = ∫_{R_n} F(t) G(t) dt` on `standardSimplex n`. -/
noncomputable def standardSimplexInner (n : ℕ) (F G : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ t in standardSimplex n, F t * G t

/-- Marginal `0`-th coordinate inner product
`⟨M_0 F, M_0 G⟩_{R_k} = ∫_{R_k} (M_0 F)(s) (M_0 G)(s) ds`. -/
noncomputable def standardMarginalZeroInner (k : ℕ)
    (F G : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∫ s in standardSimplex k,
    marginalFiberIntegral 1 (0 : Fin (k + 1)) F s *
      marginalFiberIntegral 1 (0 : Fin (k + 1)) G s

private lemma integrableOn_sq_marginalFiber_of_continuousOn {k : ℕ}
    {G : (Fin (k + 1) → ℝ) → ℝ} (hG : ContinuousOn G (standardSimplex (k + 1))) :
    IntegrableOn (fun s => (marginalFiberIntegral 1 (0 : Fin (k + 1)) G s) ^ 2)
      (standardSimplex k) volume := by
  have hK := isCompact_standardSimplex (k + 1)
  have htube : activeTubeSet 1 1 (0 : Fin (k + 1)) = standardSimplex (k + 1) := by
    ext t
    simp only [activeTubeSet, standardSimplex, dilatedSimplex, Set.mem_ofPred_eq,
      and_iff_left_iff_imp]
    rintro ⟨ht0, htsum⟩
    have h0 : 0 ≤ t 0 := ht0 0
    have hsplit := sum_eq_add_deletedSum (0 : Fin (k + 1)) t
    linarith
  have hG1 : IntegrableOn G (standardSimplex (k + 1)) volume := hG.integrableOn_compact hK
  have hG2 : IntegrableOn (fun t => (G t) ^ 2) (standardSimplex (k + 1)) volume :=
    (hG.pow 2).integrableOn_compact hK
  have hF_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) (0 : Fin (k + 1)) (G := G)
    (by rwa [htube])
  have hF2_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) (0 : Fin (k + 1))
    (G := fun t => (G t) ^ 2) (by rwa [htube])
  have hae1 := hF_fub.1
  have hae2 := hF2_fub.1
  rw [ae_restrict_iff' (measurableSet_dilatedSimplex k 1)] at hae1 hae2
  have hae_bound : ∀ᵐ s ∂(volume.restrict (standardSimplex k)),
      (marginalFiberIntegral 1 (0 : Fin (k + 1)) G s) ^ 2 ≤
        ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j), (G ((0 : Fin (k + 1)).insertNth u s)) ^ 2 := by
    unfold standardSimplex
    rw [ae_restrict_iff' (measurableSet_dilatedSimplex k 1)]
    filter_upwards [hae1, hae2] with s hFi hF2i hs
    have hb : 0 ≤ 1 - ∑ j : Fin k, s j := by linarith [hs.2]
    have h1_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (1 - ∑ j : Fin k, s j) :=
      continuous_const.intervalIntegrable 0 _
    have hdiv_eq : (fun u : ℝ => (G ((0 : Fin (k + 1)).insertNth u s)) ^ 2 / (1 : ℝ)) =
        fun u => (G ((0 : Fin (k + 1)).insertNth u s)) ^ 2 := by
      ext u; exact div_one _
    have hcs := sq_intervalIntegral_le_mul_intervalIntegral_div hb (hFi hs) h1_int
      (by rw [hdiv_eq]; exact hF2i hs) (fun _ _ => zero_lt_one)
    rw [hdiv_eq] at hcs
    have h1_val : (∫ _ : ℝ in (0 : ℝ)..(1 - ∑ j : Fin k, s j), (1 : ℝ)) ≤ 1 := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      have hsum_nn : 0 ≤ ∑ j : Fin k, s j := Finset.sum_nonneg (fun j _ => hs.1 j)
      linarith
    have hD_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j),
        (G ((0 : Fin (k + 1)).insertNth u s)) ^ 2 :=
      intervalIntegral.integral_nonneg hb (fun _ _ => sq_nonneg _)
    unfold marginalFiberIntegral
    exact hcs.trans (by nlinarith)
  refine Integrable.mono' hF2_fub.2
    ((continuous_pow 2).comp_aestronglyMeasurable hF_fub.2.aestronglyMeasurable) ?_
  filter_upwards [hae_bound] with s hs_le
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hs_le

private lemma marginalFiberIntegral_add_smul_ae {k : ℕ} (η : ℝ)
    {F H : (Fin (k + 1) → ℝ) → ℝ}
    (hF : ContinuousOn F (standardSimplex (k + 1)))
    (hH : ContinuousOn H (standardSimplex (k + 1))) :
    ∀ᵐ s ∂(volume.restrict (standardSimplex k)),
      marginalFiberIntegral 1 (0 : Fin (k + 1)) (fun t => F t + η * H t) s =
        marginalFiberIntegral 1 (0 : Fin (k + 1)) F s +
          η * marginalFiberIntegral 1 (0 : Fin (k + 1)) H s := by
  have hK := isCompact_standardSimplex (k + 1)
  have htube : activeTubeSet 1 1 (0 : Fin (k + 1)) = standardSimplex (k + 1) := by
    ext t
    simp only [activeTubeSet, standardSimplex, dilatedSimplex, Set.mem_ofPred_eq,
      and_iff_left_iff_imp]
    rintro ⟨ht0, htsum⟩
    have h0 : 0 ≤ t 0 := ht0 0
    have hsplit := sum_eq_add_deletedSum (0 : Fin (k + 1)) t
    linarith
  have hF_fub := (fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) (0 : Fin (k + 1)) (G := F)
    (by rw [htube]; exact hF.integrableOn_compact hK)).1
  have hH_fub := (fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) (0 : Fin (k + 1)) (G := H)
    (by rw [htube]; exact hH.integrableOn_compact hK)).1
  unfold standardSimplex
  rw [ae_restrict_iff' (measurableSet_dilatedSimplex k 1)] at hF_fub hH_fub ⊢
  filter_upwards [hF_fub, hH_fub] with s hFi hHi hs
  unfold marginalFiberIntegral
  rw [intervalIntegral.integral_add (hFi hs) ((hHi hs).const_mul η),
    intervalIntegral.integral_const_mul]

/-- Exact quadratic perturbation expansion of `I_{k+1}(F + η H)`. -/
lemma standardSimplexEnergy_add_smul {k : ℕ} (η : ℝ)
    {F H : (Fin (k + 1) → ℝ) → ℝ}
    (hF : ContinuousOn F (standardSimplex (k + 1)))
    (hH : ContinuousOn H (standardSimplex (k + 1))) :
    standardSimplexEnergy (k + 1) (fun t => F t + η * H t) =
      standardSimplexEnergy (k + 1) F +
        2 * η * standardSimplexInner (k + 1) F H +
        η ^ 2 * standardSimplexEnergy (k + 1) H := by
  have hK := isCompact_standardSimplex (k + 1)
  have hF2 : IntegrableOn (fun t => (F t) ^ 2) (standardSimplex (k + 1)) volume :=
    (hF.pow 2).integrableOn_compact hK
  have hFH : IntegrableOn (fun t => 2 * η * (F t * H t)) (standardSimplex (k + 1)) volume :=
    ((hF.mul hH).const_mul (2 * η)).integrableOn_compact hK
  have hH2 : IntegrableOn (fun t => η ^ 2 * (H t) ^ 2) (standardSimplex (k + 1)) volume :=
    ((hH.pow 2).const_mul (η ^ 2)).integrableOn_compact hK
  change (∫ t in standardSimplex (k + 1), (F t + η * H t) ^ 2) =
    (∫ t in standardSimplex (k + 1), (F t) ^ 2) +
      2 * η * (∫ t in standardSimplex (k + 1), F t * H t) +
      η ^ 2 * (∫ t in standardSimplex (k + 1), (H t) ^ 2)
  have hF2_FH : IntegrableOn (fun t => (F t) ^ 2 + 2 * η * (F t * H t))
      (standardSimplex (k + 1)) volume := hF2.add hFH
  have hfn : (fun t : Fin (k + 1) → ℝ => (F t + η * H t) ^ 2) =
      fun t => ((F t) ^ 2 + 2 * η * (F t * H t)) + η ^ 2 * (H t) ^ 2 := by
    ext t; ring
  rw [hfn, integral_add hF2_FH hH2, integral_add hF2 hFH,
    integral_const_mul, integral_const_mul]

/-- Exact quadratic perturbation expansion of `J_0(F + η H)`. -/
lemma standardMarginalEnergy_zero_add_smul {k : ℕ} (η : ℝ)
    {F H : (Fin (k + 1) → ℝ) → ℝ}
    (hF : ContinuousOn F (standardSimplex (k + 1)))
    (hH : ContinuousOn H (standardSimplex (k + 1))) :
    standardMarginalEnergy (0 : Fin (k + 1)) (fun t => F t + η * H t) =
      standardMarginalEnergy (0 : Fin (k + 1)) F +
        2 * η * standardMarginalZeroInner k F H +
        η ^ 2 * standardMarginalEnergy (0 : Fin (k + 1)) H := by
  have hMF2 := integrableOn_sq_marginalFiber_of_continuousOn hF
  have hMH2 := integrableOn_sq_marginalFiber_of_continuousOn hH
  have hMFH2 := integrableOn_sq_marginalFiber_of_continuousOn (hF.add hH)
  have hCross_int : IntegrableOn
      (fun s => marginalFiberIntegral 1 (0 : Fin (k + 1)) F s *
        marginalFiberIntegral 1 (0 : Fin (k + 1)) H s) (standardSimplex k) volume := by
    have hae := marginalFiberIntegral_add_smul_ae 1 hF hH
    have hpol : ∀ᵐ s ∂(volume.restrict (standardSimplex k)),
        marginalFiberIntegral 1 (0 : Fin (k + 1)) F s *
          marginalFiberIntegral 1 (0 : Fin (k + 1)) H s =
          ((1 : ℝ) / 2) * ((marginalFiberIntegral 1 (0 : Fin (k + 1)) (fun t => F t + H t) s) ^ 2 -
            (marginalFiberIntegral 1 (0 : Fin (k + 1)) F s) ^ 2 -
            (marginalFiberIntegral 1 (0 : Fin (k + 1)) H s) ^ 2) := by
      filter_upwards [hae] with s hs_eq
      simp only [one_mul] at hs_eq
      rw [hs_eq]; ring
    exact Integrable.congr (((hMFH2.sub hMF2).sub hMH2).const_mul ((1 : ℝ) / 2))
      (hpol.mono (fun _ h => h.symm))
  have hae_η := marginalFiberIntegral_add_smul_ae η hF hH
  have hae_sq : ∀ᵐ s ∂(volume.restrict (standardSimplex k)),
      (marginalFiberIntegral 1 (0 : Fin (k + 1)) (fun t => F t + η * H t) s) ^ 2 =
        ((marginalFiberIntegral 1 (0 : Fin (k + 1)) F s) ^ 2 +
          2 * η * (marginalFiberIntegral 1 (0 : Fin (k + 1)) F s *
            marginalFiberIntegral 1 (0 : Fin (k + 1)) H s)) +
          η ^ 2 * (marginalFiberIntegral 1 (0 : Fin (k + 1)) H s) ^ 2 := by
    filter_upwards [hae_η] with s hs_eq
    rw [hs_eq]; ring
  unfold standardMarginalEnergy truncatedMarginalEnergy standardMarginalZeroInner
  have hdil : dilatedSimplex k (1 - 0) = standardSimplex k := by
    simp [standardSimplex]
  rw [hdil]
  simp only [add_zero]
  have hCross2 : IntegrableOn (fun s => (2 * η) * (marginalFiberIntegral 1 0 F s * marginalFiberIntegral 1 0 H s))
      (standardSimplex k) volume := hCross_int.const_mul (2 * η)
  have hMH2_eta : IntegrableOn (fun s => (η ^ 2) * (marginalFiberIntegral 1 0 H s) ^ 2)
      (standardSimplex k) volume := hMH2.const_mul (η ^ 2)
  have hMF2_Cross : IntegrableOn (fun s => (marginalFiberIntegral 1 0 F s) ^ 2 +
      (2 * η) * (marginalFiberIntegral 1 0 F s * marginalFiberIntegral 1 0 H s))
      (standardSimplex k) volume := hMF2.add hCross2
  rw [integral_congr_ae hae_sq,
    integral_add hMF2_Cross hMH2_eta,
    integral_add hMF2 hCross2,
    integral_const_mul, integral_const_mul]

/-- **First-Variation Multi-Body Rayleigh Gain Theorem**:
If a coordinate-symmetric continuous base trial `F` on `R_{k+1}` has positive `L^2` energy
`I_{k+1}(F) > 0` and Rayleigh quotient `λ_0 = (k + 1) J_0(F) / I_{k+1}(F)`, and a
coordinate-symmetric continuous perturbation `H` (e.g. a multi-body rational power-sum mode) has
non-vanishing first-variation gradient pairing
`(k + 1) ⟨M_0 F, M_0 H⟩_{R_k} - λ_0 ⟨F, H⟩_{R_{k+1}} ≠ 0`, then `λ_0 < M_{k+1}`. -/
theorem standardMaynardConstant_gt_of_firstVariation {k : ℕ}
    {F H : (Fin (k + 1) → ℝ) → ℝ}
    (hFSym : IsCoordSymmetric F) (hHSym : IsCoordSymmetric H)
    (hFCont : ContinuousOn F (standardSimplex (k + 1)))
    (hHCont : ContinuousOn H (standardSimplex (k + 1)))
    (hFPos : 0 < standardSimplexEnergy (k + 1) F)
    (hGrad : ((k : ℝ) + 1) * standardMarginalZeroInner k F H -
      ((((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) F) /
        standardSimplexEnergy (k + 1) F) * standardSimplexInner (k + 1) F H ≠ 0) :
    (((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) F) /
        standardSimplexEnergy (k + 1) F <
      standardMaynardConstant k := by
  set I0 := standardSimplexEnergy (k + 1) F
  set J0 := standardMarginalEnergy (0 : Fin (k + 1)) F
  set lam := (((k : ℝ) + 1) * J0) / I0
  set G1 := ((k : ℝ) + 1) * standardMarginalZeroInner k F H -
    lam * standardSimplexInner (k + 1) F H
  set B := |standardSimplexInner (k + 1) F H| + standardSimplexEnergy (k + 1) H +
    |((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) H -
      lam * standardSimplexEnergy (k + 1) H| + 1
  have hB_pos : 0 < B := by
    have hIH_nn : 0 ≤ standardSimplexEnergy (k + 1) H :=
      setIntegral_nonneg (measurableSet_dilatedSimplex (k + 1) 1) (fun _ _ => sq_nonneg _)
    have h1 : 0 ≤ |standardSimplexInner (k + 1) F H| := abs_nonneg _
    have h2 : 0 ≤ |((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) H -
        lam * standardSimplexEnergy (k + 1) H| := abs_nonneg _
    dsimp [B]; linarith
  have hG1_abs : 0 < |G1| := abs_pos.mpr hGrad
  let eps := min (I0 / (4 * B)) (min 1 (|G1| / B))
  have heps_pos : 0 < eps := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have heps_le1 : eps ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have heps_I0 : eps * B ≤ I0 / 4 := by
    have hle : eps ≤ I0 / (4 * B) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hle hB_pos.le
    have hcancel : (I0 / (4 * B)) * B = I0 / 4 := by field_simp [hB_pos.ne']
    linarith
  have heps_G1 : eps * B ≤ |G1| := by
    have hle : eps ≤ |G1| / B := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right hle hB_pos.le
    rwa [div_mul_cancel₀ _ hB_pos.ne'] at hmul
  let η : ℝ := if 0 < G1 then eps else -eps
  have hη_abs : |η| = eps := by
    dsimp [η]
    split_ifs <;> simp [abs_of_pos heps_pos]
  have hη_G1 : η * G1 = eps * |G1| := by
    dsimp [η]
    split_ifs with hpos
    · rw [abs_of_pos hpos]
    · have hneg : G1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hGrad
      rw [abs_of_neg hneg]; ring
  have hη2_le : η ^ 2 ≤ eps := by
    have hsq : η ^ 2 = eps ^ 2 := by rw [← sq_abs η, hη_abs]
    rw [hsq]
    nlinarith [heps_pos, heps_le1]
  have hIH_nn : 0 ≤ standardSimplexEnergy (k + 1) H :=
    setIntegral_nonneg (measurableSet_dilatedSimplex (k + 1) 1) (fun _ _ => sq_nonneg _)
  have hI_exp := standardSimplexEnergy_add_smul η hFCont hHCont
  have hJ_exp := standardMarginalEnergy_zero_add_smul η hFCont hHCont
  have hcross_abs : |2 * η * standardSimplexInner (k + 1) F H| ≤ 2 * (eps * B) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hη_abs]
    have hleB : |standardSimplexInner (k + 1) F H| ≤ B := by
      have h2 : 0 ≤ |((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) H -
          lam * standardSimplexEnergy (k + 1) H| := abs_nonneg _
      dsimp [B]; linarith
    nlinarith [heps_pos]
  have hIη_pos : 0 < standardSimplexEnergy (k + 1) (fun t => F t + η * H t) := by
    rw [hI_exp]
    have hl := neg_le_of_abs_le hcross_abs
    have hsq_nn : 0 ≤ η ^ 2 * standardSimplexEnergy (k + 1) H :=
      mul_nonneg (sq_nonneg η) hIH_nn
    linarith [heps_I0, hFPos]
  have hlam_I0 : lam * I0 = ((k : ℝ) + 1) * J0 := div_mul_cancel₀ _ hFPos.ne'
  have hdiff_eq : ((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) (fun t => F t + η * H t) -
      lam * standardSimplexEnergy (k + 1) (fun t => F t + η * H t) =
      2 * (η * G1) + η ^ 2 * (((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) H -
        lam * standardSimplexEnergy (k + 1) H) := by
    rw [hJ_exp, hI_exp]
    dsimp [G1, I0, J0]
    linear_combination -hlam_I0
  have hQ_abs : |η ^ 2 * (((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) H -
      lam * standardSimplexEnergy (k + 1) H)| < eps * |G1| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg η)]
    have hsq_eq : η ^ 2 = eps * eps := by
      have h1 : η ^ 2 = eps ^ 2 := by rw [← sq_abs η, hη_abs]
      linarith
    rw [hsq_eq]
    have hQ_lt_B : |((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) H -
        lam * standardSimplexEnergy (k + 1) H| < B := by
      have h1 : 0 ≤ |standardSimplexInner (k + 1) F H| := abs_nonneg _
      dsimp [B]; linarith
    calc (eps * eps) * |((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1)) H -
          lam * standardSimplexEnergy (k + 1) H|
        < (eps * eps) * B := mul_lt_mul_of_pos_left hQ_lt_B (mul_pos heps_pos heps_pos)
      _ = eps * (eps * B) := by ring
      _ ≤ eps * |G1| := mul_le_mul_of_nonneg_left heps_G1 heps_pos.le
  have hdiff_pos : 0 < ((k : ℝ) + 1) *
      standardMarginalEnergy (0 : Fin (k + 1)) (fun t => F t + η * H t) -
      lam * standardSimplexEnergy (k + 1) (fun t => F t + η * H t) := by
    rw [hdiff_eq, hη_G1]
    have hl := neg_lt_of_abs_lt hQ_abs
    have hpos_eg : 0 < eps * |G1| := mul_pos heps_pos hG1_abs
    linarith
  have hSym_η : IsCoordSymmetric (fun t => F t + η * H t) := by
    intro σ x
    dsimp only
    rw [hFSym σ x, hHSym σ x]
  have hK := isCompact_dilatedSimplex (k + 1) zero_le_one
  have hCont_η : ContinuousOn (fun t => F t + η * H t) (dilatedSimplex (k + 1) 1) :=
    hFCont.add (continuousOn_const.mul hHCont)
  have hAdm_η : IsAdmissibleSimplexTest (k + 1) 1 (fun t => F t + η * H t) :=
    ⟨(hCont_η.pow 2).integrableOn_compact hK, hCont_η.integrableOn_compact hK, hIη_pos⟩
  have hle_M := standardMaynardConstant_ge_of_coordSymmetric hSym_η hAdm_η
  have hlt_q : lam < (((k : ℝ) + 1) *
      standardMarginalEnergy (0 : Fin (k + 1)) (fun t => F t + η * H t)) /
      standardSimplexEnergy (k + 1) (fun t => F t + η * H t) := by
    rw [lt_div_iff₀ hIη_pos]
    linarith
  exact hlt_q.trans_le hle_M

/-! ## Section 2: Explicit 57-Term 4-Body Rational Trial Witness at `k = 53` (`N = 52`) -/

/-- Rational pole scale `A = 175` of the `k = 53` 4-body trial witness `witness_multibody53.json`. -/
def witness53A : ℝ := 175

/-- Explicit 57-term 4-body rational trial specification from `witness_multibody53.json`
(`coeff_den = 100000`, spanning 1-body through 4-body Newton power-sum correlations). -/
noncomputable def witness53Terms : List MultiBodyTerm := [
  { collarDeg := 0, modes := [], coeff := (38671863 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1], coeff := (-10532771 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1], coeff := (886748 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 1], coeff := (-30293 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 1, 1], coeff := (302 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 1, 2], coeff := (-693 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 1, 3], coeff := (-3 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 2], coeff := (61952 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 2, 2], coeff := (358 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 3], coeff := (-6631 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 2], coeff := (-1305833 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 2, 2], coeff := (-23137 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 2, 3], coeff := (1981 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 3], coeff := (102849 : ℝ) / 100000 },
  { collarDeg := 0, modes := [2], coeff := (10518538 : ℝ) / 100000 },
  { collarDeg := 0, modes := [2, 2], coeff := (43274 : ℝ) / 100000 },
  { collarDeg := 0, modes := [2, 2, 2], coeff := (-857 : ℝ) / 100000 },
  { collarDeg := 0, modes := [2, 3], coeff := (361065 : ℝ) / 100000 },
  { collarDeg := 0, modes := [3], coeff := (-2102697 : ℝ) / 100000 },
  { collarDeg := 0, modes := [3, 3], coeff := (-120477 : ℝ) / 100000 },
  { collarDeg := 1, modes := [], coeff := (109401849 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1], coeff := (-19653409 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1], coeff := (1342374 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1, 1], coeff := (-39319 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1, 1, 1], coeff := (410 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1, 1, 2], coeff := (-401 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1, 2], coeff := (27954 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1, 3], coeff := (1426 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 2], coeff := (-607192 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 2, 2], coeff := (3315 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 3], coeff := (-129860 : ℝ) / 100000 },
  { collarDeg := 1, modes := [2], coeff := (3343686 : ℝ) / 100000 },
  { collarDeg := 1, modes := [2, 2], coeff := (-53069 : ℝ) / 100000 },
  { collarDeg := 1, modes := [2, 3], coeff := (-29990 : ℝ) / 100000 },
  { collarDeg := 1, modes := [3], coeff := (2821905 : ℝ) / 100000 },
  { collarDeg := 2, modes := [], coeff := (24007327 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1], coeff := (-5783240 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 1], coeff := (290911 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 1, 1], coeff := (-8793 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 1, 1, 1], coeff := (219 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 1, 2], coeff := (-8048 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 2], coeff := (-102421 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 3], coeff := (168682 : ℝ) / 100000 },
  { collarDeg := 2, modes := [2], coeff := (6225839 : ℝ) / 100000 },
  { collarDeg := 2, modes := [2, 2], coeff := (20484 : ℝ) / 100000 },
  { collarDeg := 2, modes := [3], coeff := (-3729956 : ℝ) / 100000 },
  { collarDeg := 3, modes := [], coeff := (64104429 : ℝ) / 100000 },
  { collarDeg := 3, modes := [1], coeff := (-6565664 : ℝ) / 100000 },
  { collarDeg := 3, modes := [1, 1], coeff := (341436 : ℝ) / 100000 },
  { collarDeg := 3, modes := [1, 1, 1], coeff := (-8046 : ℝ) / 100000 },
  { collarDeg := 3, modes := [1, 2], coeff := (255571 : ℝ) / 100000 },
  { collarDeg := 3, modes := [2], coeff := (-4944085 : ℝ) / 100000 },
  { collarDeg := 3, modes := [3], coeff := (-585198 : ℝ) / 100000 },
  { collarDeg := 4, modes := [], coeff := (9259979 : ℝ) / 100000 },
  { collarDeg := 4, modes := [1], coeff := (-737179 : ℝ) / 100000 },
  { collarDeg := 4, modes := [1, 1], coeff := (40867 : ℝ) / 100000 },
  { collarDeg := 4, modes := [2], coeff := (-1301842 : ℝ) / 100000 }
]

/-- The 53-dimensional coordinate-symmetric 4-body trial function on `R_{53}`. -/
noncomputable def witness53Trial : (Fin 53 → ℝ) → ℝ :=
  multiBodyTrial witness53A witness53Terms

/-- Finite Laplace-Bromwich interval-arithmetic certificate obligation discharged by
`certificates/maynard-multibody-sieve/` (`verify_multibody53.cpp` and `independent_multibody53.py`):
`I_{53}(witness53Trial) > 0` and `(39968 / 10000) * I_{53}(witness53Trial) < 53 * J_0(witness53Trial)`. -/
def MultiBody53EnergyCert : Prop :=
  0 < standardSimplexEnergy 53 witness53Trial ∧
    ((39968 : ℝ) / 10000) * standardSimplexEnergy 53 witness53Trial <
      (53 : ℝ) * standardMarginalEnergy (0 : Fin 53) witness53Trial

/-- **Certified 4-Body Variational Lower Bound `M_{53} > 39968 / 10000 = 3.9968`**:
Transfers `MultiBody53EnergyCert` directly via `standardMaynardConstant_ge_multiBodyTrial` to
`standardMaynardConstant 52` (`M_{53}`), surpassing Polymath8b Table 3 (`3.98621`) and
Lewulis Table 1 (`3.99017`). -/
theorem standardMaynardConstant_52_gt_39968_div_10000 (hCert : MultiBody53EnergyCert) :
    (39968 : ℝ) / 10000 < standardMaynardConstant 52 := by
  have hle := standardMaynardConstant_ge_multiBodyTrial (k := 52) (A := witness53A)
    (by unfold witness53A; norm_num) witness53Terms hCert.1
  change ((((52 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 53) witness53Trial) /
      standardSimplexEnergy 53 witness53Trial) ≤ standardMaynardConstant 52 at hle
  have hlt : (39968 : ℝ) / 10000 <
      (((52 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 53) witness53Trial) /
        standardSimplexEnergy 53 witness53Trial := by
    rw [lt_div_iff₀ hCert.1]
    linarith [hCert.2]
  exact hlt.trans_le hle

end TruthMines.MaynardMultiBodySieve
