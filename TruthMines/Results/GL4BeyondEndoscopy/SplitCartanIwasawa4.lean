-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.UnipotentTriangularConjugation4
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealHaarDensity
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankStepRows

/-! # Exactly normalized real Iwasawa coordinates for the split Cartan

The compact-normalized real Haar is the ordinary determinant-density
measure multiplied by the product of four real Gamma factors. Converting
NAK to ANK cancels the inverse Borel modulus; the positive diagonal
measure retains its genuine full-sign normalization 2^4. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V4" => Fin 4 → ℝ
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

theorem realGLWeighted4_exact_Haar :
    realGLWeighted 4 = ENNReal.ofReal (2*Real.pi^4) • realGLHaar 4 := by
  have hg2 : Complex.Gammaℝ (2:ℂ) = (Real.pi:ℂ)⁻¹ := by
    rw [Complex.Gammaℝ_def]
    norm_num [Complex.Gamma_one,Complex.cpow_neg_one]
  have hg3 : Complex.Gammaℝ (3:ℂ) = (2*(Real.pi:ℂ))⁻¹ := by
    rw [show (3:ℂ) = 1+2 by norm_num,Complex.Gammaℝ_add_two (by norm_num),Complex.Gammaℝ_one]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hg4 : Complex.Gammaℝ (4:ℂ) = ((Real.pi:ℂ)^2)⁻¹ := by
    rw [show (4:ℂ) = 2+2 by norm_num,Complex.Gammaℝ_add_two (by norm_num),hg2]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hg : (∏ j : Fin 4, Complex.Gammaℝ ((j.val:ℂ)+1)).re = (2*Real.pi^4)⁻¹ := by
    have hp : (∏ j : Fin 4, Complex.Gammaℝ ((j.val:ℂ)+1)) =
        (((2*Real.pi^4)⁻¹ : ℝ):ℂ) := by
      rw [Fin.prod_univ_four]
      norm_num [Complex.Gammaℝ_one,hg2,hg3,hg4]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring
    rw [hp,Complex.ofReal_re]
  have h := realGLHaar_eq_entry_determinant_density 4
  rw [hg] at h
  rw [h,smul_smul,← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one,one_smul]

def positiveDiagonalUnits4 (a : positiveDiagonal 4) : Fin 4 → ℝˣ :=
  fun i => Units.mk0 (a.val i) (a.property i).ne'

theorem positiveDiagonalGL_eq4 (a : positiveDiagonal 4) :
    positiveDiagonalGL a = Gn.diag (positiveDiagonalUnits4 a) := rfl

theorem positiveDiagonalGL_splitTorus4 (a : positiveDiagonal 4) :
    positiveDiagonalGL a ∈ splitTorus4 := by
  refine ⟨positiveDiagonalUnits4 a,?_⟩
  apply Units.ext
  rfl

/-- Positive torus product Haar density without the sign multiplicity. -/
def positiveTorusDensity4 (a : positiveDiagonal 4) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i : Fin 4, (a.val i)⁻¹)

theorem measurable_positiveTorusDensity4 : Measurable positiveTorusDensity4 :=
  (Finset.measurable_prod _ (fun i _ =>
    ((measurable_pi_apply i).comp measurable_subtype_coe).inv)).ennreal_ofReal

private theorem realIwasawaDensity4_fact (a : positiveDiagonal 4) :
    realIwasawaDensity a =
      16 * positiveTorusDensity4 a * ENNReal.ofReal (rootJacobian (positiveDiagonalUnits4 a)) := by
  have h : ∏ i : Fin 4, (2:ℝ) / a.val i = 16 * ∏ i : Fin 4, (a.val i)⁻¹ := by
    rw [show (fun i : Fin 4 => (2:ℝ)/a.val i) = fun i => 2*(a.val i)⁻¹ from funext fun _ => div_eq_mul_inv _ _,
      Finset.prod_mul_distrib]
    norm_num
  rw [realIwasawaDensity,h,← show rootJacobian (positiveDiagonalUnits4 a) =
      ∏ p : Unitriangular.UpperIndex 4, a.val p.val.2 / a.val p.val.1 from rfl,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : 0 ≤ (16:ℝ)),
    positiveTorusDensity4]
  norm_num

/-- Exact actual ANK nonnegative integration, with native N coordinates,
probability K and the full signed diagonal calibration. -/
theorem realGLWeighted4_AN_lintegral (F : RealGL4 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g, F g ∂realGLWeighted 4) =
      ENNReal.ofReal (2*Real.pi^4)*16 *
        (∫⁻ a, positiveTorusDensity4 a * (∫⁻ u : UpperCoordinates 4, ∫⁻ k : orthInGL 4,
          F (positiveDiagonalGL a * (rootChart 4 u).val * k.val) ∂realCompactHaar 4)
          ∂positiveDiagonalLebesgue 4) := by
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : MeasurableMul₂ RealGL4 := ⟨continuous_mul.measurable⟩
  rw [realGLWeighted4_exact_Haar,lintegral_smul_measure,smul_eq_mul,realGLHaar_iwasawa_lintegral 4 F hF]
  let G (a : positiveDiagonal 4) (u : UpperCoordinates 4) (k : orthInGL 4) :=
    F (positiveDiagonalGL a * (rootChart 4 u).val * k.val)
  have hG : Measurable (fun p : positiveDiagonal 4 × (UpperCoordinates 4 × orthInGL 4) =>
      G p.1 p.2.1 p.2.2) := by
    have hA : Continuous (fun a : positiveDiagonal 4 => positiveDiagonalGL a) := by
      apply (realGL_chart 4).isEmbedding.isInducing.continuous_iff.mpr
      change Continuous (fun a : positiveDiagonal 4 => Matrix.diagonal a.val)
      apply continuous_matrix
      intro i j
      by_cases hij : i=j
      · subst j
        simp only [Matrix.diagonal_apply_eq]
        exact (continuous_apply i).comp continuous_subtype_val
      · simp only [Matrix.diagonal_apply_ne _ hij]
        exact continuous_const
    have hN : Continuous (fun u : UpperCoordinates 4 => (rootChart 4 u).val) := by
      apply (realGL_chart 4).isEmbedding.isInducing.continuous_iff.mpr
      change Continuous (fun u : UpperCoordinates 4 => (Unitriangular.ofUpper u).toMatrix)
      apply continuous_matrix
      intro i j
      by_cases hij : i < j
      · simp only [Unitriangular.ofUpper_apply _ hij]
        exact continuous_apply _
      · by_cases he : i=j
        · subst j; simp [Unitriangular.ofUpper]
        · have hm (u : UpperCoordinates 4) : (Unitriangular.ofUpper u).toMatrix i j = 0 := by
            simp [Unitriangular.ofUpper,hij,he]
          simp_rw [hm]
          exact continuous_const
    exact hF.comp (((hA.comp continuous_fst).mul (hN.comp continuous_snd.fst)).mul
        (continuous_subtype_val.comp continuous_snd.snd)).measurable
  have hInner (a : positiveDiagonal 4) :
      realIwasawaDensity a * (∫⁻ u : UpperCoordinates 4, ∫⁻ k : orthInGL 4,
        F ((rootChart 4 u).val * positiveDiagonalGL a * k.val) ∂realCompactHaar 4) =
      16 * (positiveTorusDensity4 a * ∫⁻ u : UpperCoordinates 4, ∫⁻ k : orthInGL 4,
        G a u k ∂realCompactHaar 4) := by
    let d := positiveDiagonalUnits4 a
    let J := rootJacobian d
    have hJ : 0 < J := Finset.prod_pos fun p _ => div_pos (a.property p.val.2) (a.property p.val.1)
    have hGa : Measurable (fun p : UpperCoordinates 4 × orthInGL 4 => G a p.1 p.2) :=
      hG.comp (measurable_const.prodMk measurable_id)
    let Q (u : UpperCoordinates 4) := ∫⁻ k : orthInGL 4, G a u k ∂realCompactHaar 4
    have hQ : Measurable Q := hGa.lintegral_prod_right'
    have hr (u : UpperCoordinates 4) (k : orthInGL 4) :
        F ((rootChart 4 u).val*positiveDiagonalGL a*k.val) = G a (rescaleEntries d u) k := by
      change _ = F (positiveDiagonalGL a*(rootChart 4 (rescaleEntries d u)).val*k.val)
      rw [rescaleEntries_group,positiveDiagonalGL_eq4]
      change F _ = F _
      congr 1
      dsimp [d]
      group
    have hI : (∫⁻ u : UpperCoordinates 4, ∫⁻ k : orthInGL 4,
        F ((rootChart 4 u).val*positiveDiagonalGL a*k.val) ∂realCompactHaar 4) =
        ∫⁻ u, Q (rescaleEntries d u) := by
      simp_rw [hr]
      rfl
    rw [hI,← lintegral_map hQ (measurable_rescaleEntries d),map_rescaleEntries d,
      lintegral_smul_measure,smul_eq_mul,abs_of_nonneg (inv_nonneg.mpr hJ.le),
      realIwasawaDensity4_fact]
    change 16 * positiveTorusDensity4 a * ENNReal.ofReal J *
      (ENNReal.ofReal J⁻¹ * ∫⁻ u, Q u) = _
    rw [mul_assoc (16*positiveTorusDensity4 a),← mul_assoc (ENNReal.ofReal J),
      ← ENNReal.ofReal_mul hJ.le,mul_inv_cancel₀ hJ.ne',ENNReal.ofReal_one,one_mul]
    ac_rfl
  simp_rw [hInner]
  have hMeas : Measurable (fun a : positiveDiagonal 4 => positiveTorusDensity4 a *
      ∫⁻ u : UpperCoordinates 4, ∫⁻ k : orthInGL 4, G a u k ∂realCompactHaar 4) :=
    measurable_positiveTorusDensity4.mul (by
      have hp : Measurable (fun p : (positiveDiagonal 4 × UpperCoordinates 4) × orthInGL 4 =>
          G p.1.1 p.1.2 p.2) := hG.comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
      exact hp.lintegral_prod_right'.lintegral_prod_right')
  rw [lintegral_const_mul 16 hMeas,← mul_assoc]

end TruthMines.Results.GL4BeyondEndoscopy
