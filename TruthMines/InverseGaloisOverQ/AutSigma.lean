module

public import TruthMines.InverseGaloisOverQ.AutSigmaMid2

/-!
# Weyl Steinberg Generator `autSigma : M4896 ≃ₐ[ℚ] M4896` (`L3`)
-/

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

@[expose] public section

namespace TruthMines.InverseGaloisOverQ

open Polynomial

lemma cert_L3 :
    cert2DSubCheckV8 15 lhsL3MidOk18 dhWdhL3Ok18 rhsL3MidOk18 gamWgamL3Ok18 = true := by
  decide +kernel

noncomputable def tmuL : L2448 :=
  evalL2448 cTmuOk18 * (evalL2448 dlOk18)⁻¹

noncomputable def sigmaMultL : L2448 :=
  tmuL * gammaL⁻¹

theorem sigmaMultL_sq_mul_gammaL : sigmaMultL ^ 2 * gammaL = sigmaL2448 gammaL := by
  have hz := cert2D_mul_eq_of_subCheckV8 (by decide) (by decide) (by decide) (by decide) cert_L3
  have hl1 : evalL2448 lhsL3MidOk18 = evalL2448 cTmuOk18 ^ 2 := by
    rw [lhsL3MidOk18_eq, evalL2448_l2448Red,
      evalL2448_ok18Kron2DFast (nA := 17) (sA := 8) (nB := 17) (sB := 8) cTmuOk18 cTmuOk18
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    ring
  have hr1 : evalL2448 rhsL3MidOk18 = evalL2448 dlOk18 ^ 2 := by
    rw [rhsL3MidOk18_eq, evalL2448_l2448Red,
      evalL2448_ok18Kron2DFast (nA := 17) (sA := 8) (nB := 17) (sB := 8) dlOk18 dlOk18
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    ring
  have hl2 : evalL2448 dhWdhL3Ok18 = algebraMap E144 L2448 h8DerivE * evalL2448 wDhSigmaOk18 := by
    rw [dhWdhL3Ok18_eq, evalL2448_l2448Red,
      evalL2448_ok18Kron2DFast (nA := 1) (sA := 8) (nB := 17) (sB := 8) [dhOk18] wDhSigmaOk18
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [evalL2448, evalE144_dhOk18]
  have hr2 : evalL2448 gamWgamL3Ok18 = algebraMap E144 L2448 gammaNumE * evalL2448 wGamSigmaOk18 := by
    rw [gamWgamL3Ok18_eq, evalL2448_l2448Red,
      evalL2448_ok18Kron2DFast (nA := 1) (sA := 8) (nB := 17) (sB := 8) [aGamOk18] wGamSigmaOk18
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hgn : evalL2448 [aGamOk18] = algebraMap E144 L2448 gammaNumE := by
      simp [evalL2448]; rfl
    rw [hgn]
  rw [hl1, hl2, hr1, hr2, evalL2448_wDhSigma, evalL2448_wGamSigma] at hz
  set D := evalL2448 dlOk18
  have hD : D ≠ 0 := evalL2448_dlOk18_ne_zero
  have hd_ne : (dZk18 : L2448) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  have hdhL_ne : algebraMap E144 L2448 h8DerivE ≠ 0 :=
    (map_ne_zero_iff (algebraMap E144 L2448) (RingHom.injective _)).mpr h8DerivE_ne_zero
  have hsig_dh_ne : sigmaE144 h8DerivE ≠ 0 := by
    change sigmaE144Hom h8DerivE ≠ 0
    exact (map_ne_zero_iff sigmaE144Hom sigmaE144Hom.injective).mpr h8DerivE_ne_zero
  have hγL : gammaL = algebraMap E144 L2448 gammaNumE * (algebraMap E144 L2448 h8DerivE)⁻¹ := by
    unfold gammaL gammaE; rw [map_mul, map_inv₀]
  have hsig_γL : sigmaL2448 gammaL = sigmaE144 gammaNumE * (sigmaE144 h8DerivE)⁻¹ := by
    unfold gammaL gammaE; rw [sigmaL2448_algebraMap_E144, map_mul, map_inv₀]
  have htmu_sq : tmuL ^ 2 = gammaL * sigmaL2448 gammaL := by
    unfold tmuL
    rw [hsig_γL, hγL]
    apply mul_right_cancel₀ (pow_ne_zero 2 hD)
    apply mul_right_cancel₀ hdhL_ne
    apply mul_right_cancel₀ hsig_dh_ne
    apply mul_right_cancel₀ hd_ne
    apply mul_right_cancel₀ hD
    have hD_inv : D⁻¹ * D = 1 := inv_mul_cancel₀ hD
    have h1 : (evalL2448 cTmuOk18 * D⁻¹) ^ 2 * D ^ 2 = evalL2448 cTmuOk18 ^ 2 := by
      calc (evalL2448 cTmuOk18 * D⁻¹) ^ 2 * D ^ 2
          = evalL2448 cTmuOk18 ^ 2 * (D⁻¹ * D) ^ 2 := by ring
        _ = evalL2448 cTmuOk18 ^ 2 := by rw [hD_inv]; ring
    have h2 : (algebraMap E144 L2448 gammaNumE * (algebraMap E144 L2448 h8DerivE)⁻¹) *
        (sigmaE144 gammaNumE * (sigmaE144 h8DerivE)⁻¹) * D ^ 2 *
        algebraMap E144 L2448 h8DerivE * sigmaE144 h8DerivE =
        D ^ 2 * algebraMap E144 L2448 gammaNumE * sigmaE144 gammaNumE := by
      calc (algebraMap E144 L2448 gammaNumE * (algebraMap E144 L2448 h8DerivE)⁻¹) *
              (sigmaE144 gammaNumE * (sigmaE144 h8DerivE)⁻¹) * D ^ 2 *
              algebraMap E144 L2448 h8DerivE * sigmaE144 h8DerivE
          = D ^ 2 * algebraMap E144 L2448 gammaNumE * sigmaE144 gammaNumE *
              ((algebraMap E144 L2448 h8DerivE)⁻¹ * algebraMap E144 L2448 h8DerivE) *
              ((sigmaE144 h8DerivE)⁻¹ * sigmaE144 h8DerivE) := by ring
        _ = D ^ 2 * algebraMap E144 L2448 gammaNumE * sigmaE144 gammaNumE := by
              rw [inv_mul_cancel₀ hdhL_ne, inv_mul_cancel₀ hsig_dh_ne]; ring
    rw [h1, h2]
    linear_combination hz
  unfold sigmaMultL
  calc (tmuL * gammaL⁻¹) ^ 2 * gammaL
      = tmuL ^ 2 * (gammaL⁻¹ * gammaL) * gammaL⁻¹ := by ring
    _ = (gammaL * sigmaL2448 gammaL) * 1 * gammaL⁻¹ := by
          rw [htmu_sq, inv_mul_cancel₀ gammaL_ne_zero]
    _ = sigmaL2448 gammaL * (gammaL * gammaL⁻¹) := by ring
    _ = sigmaL2448 gammaL := by rw [mul_inv_cancel₀ gammaL_ne_zero, mul_one]

lemma eval_kummer_sigma :
    ((X : L2448[X]) ^ 2 - C gammaL).eval₂ ((algebraMap L2448 M4896).comp sigmaL2448Hom)
      (algebraMap L2448 M4896 sigmaMultL * yM) = 0 := by
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, RingHom.comp_apply]
  have hy2 : yM ^ 2 = algebraMap L2448 M4896 gammaL := by
    rw [yM_sq]; exact (IsScalarTower.algebraMap_apply E144 L2448 M4896 gammaE).symm
  rw [mul_pow, hy2, ← map_pow, ← map_mul]
  change algebraMap L2448 M4896 (sigmaMultL ^ 2 * gammaL) -
    algebraMap L2448 M4896 (sigmaL2448 gammaL) = 0
  rw [sigmaMultL_sq_mul_gammaL, sub_self]

noncomputable def sigmaM4896RingHom : M4896 →+* M4896 :=
  AdjoinRoot.lift ((algebraMap L2448 M4896).comp sigmaL2448Hom)
    (algebraMap L2448 M4896 sigmaMultL * yM) eval_kummer_sigma

/-- Weyl Steinberg generator `σ : M4896 ≃ₐ[ℚ] M4896`. -/
noncomputable def autSigma : M4896 ≃ₐ[ℚ] M4896 :=
  algEquivOfRingHomM sigmaM4896RingHom

theorem autSigma_a18M : autSigma a18M = bM := by
  unfold autSigma a18M bM
  rw [algEquivOfRingHomM_apply, IsScalarTower.algebraMap_apply K18 L2448 M4896]
  have h1 : sigmaM4896RingHom (algebraMap L2448 M4896 aL) =
      algebraMap L2448 M4896 (sigmaL2448 aL) :=
    AdjoinRoot.lift_of eval_kummer_sigma
  change sigmaM4896RingHom (algebraMap L2448 M4896 aL) = _
  rw [h1, sigmaL2448_aL]

theorem autSigma_betaM : autSigma betaM = algebraMap L2448 M4896 sigBetaL := by
  unfold autSigma betaM
  rw [algEquivOfRingHomM_apply, IsScalarTower.algebraMap_apply E144 L2448 M4896]
  have h1 : sigmaM4896RingHom (algebraMap L2448 M4896 betaL) =
      algebraMap L2448 M4896 (sigmaL2448 betaL) :=
    AdjoinRoot.lift_of eval_kummer_sigma
  change sigmaM4896RingHom (algebraMap L2448 M4896 betaL) = _
  rw [h1, sigmaL2448_betaL]

theorem autSigma_bM : autSigma bM = a18M := by
  unfold autSigma bM a18M
  rw [algEquivOfRingHomM_apply]
  have h1 : sigmaM4896RingHom (algebraMap L2448 M4896 bL) =
      algebraMap L2448 M4896 (sigmaL2448 bL) :=
    AdjoinRoot.lift_of eval_kummer_sigma
  rw [h1, sigmaL2448_bL, IsScalarTower.algebraMap_apply K18 L2448 M4896]
  rfl

theorem autSigma_yM : autSigma yM = algebraMap L2448 M4896 sigmaMultL * yM :=
  AdjoinRoot.lift_root eval_kummer_sigma


end TruthMines.InverseGaloisOverQ
