module

public import TruthMines.NumberFieldBsdRegulatorAndPeriods.AdelicGl2AndMultiEmbeddingHeisenberg
public import TruthMines.MultiplicativeBsdRegulator.NeronTateRegulatorTranscendence
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Multi-Place Transcendence and Period–Regulator Algebraic Independence for Number-Field Birch–Swinnerton-Dyer Invariants

Assembles the main unconditional theorems over arbitrary algebraic number fields `K`
(`[Field K] [NumberField K]`, arbitrary signature `(r₁, r₂)`, including non-solvable extensions):

1. **4-Tuple Multi-Place Period–Regulator Algebraic Independence
   (`algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange`,
   `algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator`,
   `algebraicIndependent_realPeriod_complexPeriod_pi_absBsdRegulator`)**:
   For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) having at least one prime
   `p` of multiplicative (or potentially multiplicative) reduction `1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`,
   every number field `K` (`[Field K] [NumberField K]`), every `K`-rational coordinate change
   `C : VariableChange K`, and every `ℤ`-linearly independent `r`-tuple
   `P : Fin r → (C • (W.baseChange K)).toAffine.Point` (`0 < r`), the four real invariants
   `![realPeriod W, complexPeriod W, Real.pi, numberFieldBsdRegulator (C • (W.baseChange K)) P]`
   (and similarly with `absBsdRegulator`) are algebraically independent over `ℚ`.
2. **Silverman's Canonical Height and Elliptic Regulator Transcendence Over Arbitrary Number Fields
   (`transcendental_numberFieldBsdRegulator_of_rat_j_multiplicative`,
   `transcendental_absBsdRegulator_of_rat_j_multiplicative`,
   `transcendental_numberFieldNeronTateHeight_of_rat_j_multiplicative`,
   `transcendental_absNeronTateHeight_of_rat_j_multiplicative`,
   `transcendental_numberFieldBsdRegulator`, `transcendental_numberFieldNeronTateHeight`)**:
   Proves transcendence over `ℚ` of `numberFieldNeronTateHeight E P`, `absNeronTateHeight E P`,
   `numberFieldBsdRegulator E P`, and `absBsdRegulator E P` across all number fields `K` and all
   `K`-curves `E : WeierstrassCurve K` (`[E.IsElliptic]`) whose `j`-invariant lies in `ℚ` with
   `1 < ‖(j₀ : ℚ_[p])‖` (including `K`-twists not `K`-isomorphic to any elliptic curve over `ℚ`),
   resolving the number-field multiplicative-reduction case of J. H. Silverman's canonical height
   and elliptic regulator problems (MathOverflow #56331, 2011/2013; MathOverflow #291723, 2018).
3. **Dokchitser–Dokchitser Number-Field Strong-BSD Archimedean Leading Factor Transcendence
   (`transcendental_dokchitserArchimedeanBsdFactor_variableChange`,
   `transcendental_dokchitserArchimedeanBsdFactor`)**:
   Proves transcendence over `ℚ` of the multi-place Strong-BSD archimedean factor
   `dokchitserArchimedeanBsdFactor E P = Ω(E / K) * Reg_{BSD}(E / K, P) / √|discr(K)|`
   (T. Dokchitser & V. Dokchitser, *Ann. of Math.* **172** (2010), 567–596, Conjecture 2.1 &
   Remark 2.3) across every `K`-isomorphic Weierstrass model `E = C • (W.baseChange K)`.
4. **Explicit Multi-Signature Non-Vacuity Witnesses on Cremona `37a1` (`y² + y = x³ - x`)**:
   * `cremona37a1_imagQuadratic_rank2_periods_and_dokchitserBsd_transcendental`: rank-`2` subgroup
     `![(0, 0), (3/4, -1/2 + √-5 / 8)]` over the imaginary quadratic field `ℚ(√-5)` of class
     number `2` and purely complex signature `(r₁, r₂) = (0, 1)`.
   * `cremona37a1_nonGaloisCubic_mixedSignature_periods_and_dokchitserBsd_transcendental`:
     mixed-signature `(r₁, r₂) = (1, 1)` witness over the non-Galois `S₃`-cubic field
     `ℚ[t]/(t³ - t - 2)` (`¬ Normal ℚ K_cubic`), exercising simultaneous positive exponents on
     both `realPeriod` and `complexPeriod` alongside `√|discr(K_cubic)|`.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MultiplicativeBsdRegulator
open scoped Matrix BigOperators Polynomial

namespace TruthMines.NumberFieldBsdRegulatorAndPeriods

/-! ## Section 1: 4-Tuple Multi-Place Period–Regulator Algebraic Independence -/

section FourTuplePeriodRegulatorMain

private def pointEquivOfCurveEq {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

private theorem pointEquivOfCurveEq_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (x y : F)
    (hns₁ : W₁.toAffine.Nonsingular x y) (hns₂ : W₂.toAffine.Nonsingular x y) :
    pointEquivOfCurveEq h (Point.some x y hns₁) = Point.some x y hns₂ := by
  subst h
  rfl

private theorem numberFieldBsdRegulator_of_curveEq
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} [h₁ : W₁.IsElliptic] [h₂ : W₂.IsElliptic]
    (h : W₁ = W₂) {r : ℕ} (Q : Fin r → W₁.toAffine.Point) :
    numberFieldBsdRegulator W₁ Q =
      numberFieldBsdRegulator W₂ (fun i ↦ pointEquivOfCurveEq h (Q i)) := by
  subst h
  obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
  rfl

private theorem linearIndependent_comp_addEquiv
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] {ι : Type*} [Fintype ι]
    (φ : A ≃+ B) {v : ι → A} (hv : LinearIndependent ℤ v) :
    LinearIndependent ℤ (fun i ↦ φ (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  refine Fintype.linearIndependent_iff.mp hv c ?_ i
  apply φ.injective
  rw [map_sum, map_zero]
  simpa only [map_zsmul] using hc

private theorem linearIndependent_comp_injective_addMonoidHom
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] {ι : Type*} [Fintype ι]
    (φ : A →+ B) (hφ : Function.Injective φ) {v : ι → A} (hv : LinearIndependent ℤ v) :
    LinearIndependent ℤ (fun i ↦ φ (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  refine Fintype.linearIndependent_iff.mp hv c ?_ i
  apply hφ
  rw [map_sum, map_zero]
  simpa only [map_zsmul] using hc

private theorem linearIndependent_fin_one_of_not_isOfFinAddOrder_nf
    {A : Type*} [AddCommGroup A] {P : A} (hP : ¬ IsOfFinAddOrder P) :
    LinearIndependent ℤ (![P] : Fin 1 → A) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] at hg ⊢
  by_contra hg0
  have hnsmul : (g 0).natAbs • P = 0 := by
    rcases Int.natAbs_eq (g 0) with hpos | hneg
    · have h1 : ((g 0).natAbs : ℤ) • P = 0 := hpos ▸ hg
      simpa [natCast_zsmul] using h1
    · have h1 : -(((g 0).natAbs : ℤ) • P) = 0 := by
        rw [← neg_smul, ← hneg]; exact hg
      simpa [natCast_zsmul] using neg_eq_zero.mp h1
  exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨(g 0).natAbs, Int.natAbs_pos.mpr hg0, hnsmul⟩)

/-- **4-Tuple Multi-Place Period–Regulator Algebraic Independence Across Arbitrary Number Fields
and Arbitrary `K`-Rational Weierstrass Models**:

Let `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) be any elliptic curve over `ℚ` having a prime `p`
of multiplicative or potentially multiplicative reduction (`1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`),
let `K` (`[Field K] [NumberField K]`) be any algebraic number field of arbitrary signature
`(r₁, r₂)` (including non-solvable extensions), let `C : VariableChange K` be any `K`-rational
Weierstrass coordinate change, and let `P : Fin r → (C • (W.baseChange K)).toAffine.Point` (`0 < r`)
be any `ℤ`-linearly independent `r`-tuple of `K`-rational points. Then the four real invariants
`![realPeriod W, complexPeriod W, Real.pi, numberFieldBsdRegulator (C • (W.baseChange K)) P]`
are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    (C : VariableChange K)
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (C • (W.baseChange K)).toAffine.Point}
    (hP : LinearIndependent ℤ P) :
    AlgebraicIndependent ℚ
      ![realPeriod W,
        complexPeriod W,
        Real.pi,
        numberFieldBsdRegulator (C • (W.baseChange K)) P] := by
  -- Step 1: Transfer `P` from `C • (W.baseChange K)` to `W.baseChange K`:
  let P_WK : Fin r → (W.baseChange K).toAffine.Point :=
    fun i ↦ variableChangePointEquiv C (W.baseChange K) (P i)
  have hP_WK_indep : LinearIndependent ℤ P_WK :=
    linearIndependent_comp_addEquiv (variableChangePointEquiv C (W.baseChange K)) hP
  have hreg_C : numberFieldBsdRegulator (W.baseChange K) P_WK =
      numberFieldBsdRegulator (C • (W.baseChange K)) P :=
    numberFieldBsdRegulator_variableChange C (W.baseChange K) P
  -- Step 2: Convert `W` to its short integral Weierstrass model `E₀ = shortWeierstrassCurve A B`:
  let C₀ : VariableChange ℚ := shortIntegralChange W
  let A : ℤ := shortIntegralA W
  let B : ℤ := shortIntegralB W
  let E₀ : WeierstrassCurve ℚ := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq₀ : C₀ • W = E₀ := shortIntegralChange_smul_eq W
  let _ : E₀.IsElliptic := shortIntegralModel_isElliptic W
  have hE₀_mult : 1 < ‖(E₀.map (algebraMap ℚ ℚ_[p])).j‖ := by
    rw [WeierstrassCurve.map_j, shortIntegralModel_j W, ← WeierstrassCurve.map_j]
    exact hW_mult
  let C₀_K : VariableChange K := C₀.map (algebraMap ℚ K)
  have hEq₀_K : C₀_K • (W.baseChange K) = E₀.baseChange K := by
    rw [← hEq₀]
    ext <;> simp [C₀_K, WeierstrassCurve.baseChange, WeierstrassCurve.map, VariableChange.map,
      WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆]
  let P_C₀K : Fin r → (C₀_K • (W.baseChange K)).toAffine.Point :=
    fun i ↦ (variableChangePointEquiv C₀_K (W.baseChange K)).symm (P_WK i)
  let φ_EK : (W.baseChange K).toAffine.Point ≃+ (E₀.baseChange K).toAffine.Point :=
    (variableChangePointEquiv C₀_K (W.baseChange K)).symm.trans (pointEquivOfCurveEq hEq₀_K)
  let P_EK : Fin r → (E₀.baseChange K).toAffine.Point := fun i ↦ φ_EK (P_WK i)
  have hP_EK_indep : LinearIndependent ℤ P_EK :=
    linearIndependent_comp_addEquiv φ_EK hP_WK_indep
  have hreg_E₀K : numberFieldBsdRegulator (E₀.baseChange K) P_EK =
      numberFieldBsdRegulator (W.baseChange K) P_WK := by
    have hback : (fun i ↦ variableChangePointEquiv C₀_K (W.baseChange K) (P_C₀K i)) = P_WK := by
      ext i; exact (variableChangePointEquiv C₀_K (W.baseChange K)).apply_symm_apply (P_WK i)
    calc numberFieldBsdRegulator (E₀.baseChange K) P_EK
        = numberFieldBsdRegulator (C₀_K • (W.baseChange K)) P_C₀K :=
            (numberFieldBsdRegulator_of_curveEq hEq₀_K P_C₀K).symm
      _ = numberFieldBsdRegulator (W.baseChange K)
            (fun i ↦ variableChangePointEquiv C₀_K (W.baseChange K) (P_C₀K i)) :=
            (numberFieldBsdRegulator_variableChange C₀_K (W.baseChange K) P_C₀K).symm
      _ = numberFieldBsdRegulator (W.baseChange K) P_WK := by rw [hback]
  -- Step 3: Base-change from `K` to a Galois closure `L : IntermediateField ℚ ℂ` (`I ∈ L`):
  obtain ⟨L, hL_nf, hL_gal, hI_L, ⟨ι_KL⟩⟩ := exists_galois_closure_with_I K
  let _ : NumberField L := hL_nf
  let _ : IsGalois ℚ L := hL_gal
  let _ : Algebra K L := ι_KL.toRingHom.toAlgebra
  let P_EKL : Fin r → ((E₀.baseChange K).baseChange L).toAffine.Point :=
    fun i ↦ baseChangePointHom L (E₀.baseChange K) (P_EK i)
  have hP_EKL_indep : LinearIndependent ℤ P_EKL :=
    linearIndependent_comp_injective_addMonoidHom
      (baseChangePointHom L (E₀.baseChange K))
      (baseChangePointHom_injective L (E₀.baseChange K)) hP_EK_indep
  have hreg_base : numberFieldBsdRegulator ((E₀.baseChange K).baseChange L) P_EKL =
      ((Module.finrank K L : ℝ) ^ r) * numberFieldBsdRegulator (E₀.baseChange K) P_EK :=
    numberFieldBsdRegulator_baseChange (E₀.baseChange K) P_EK
  let E_L : WeierstrassCurve L := shortWeierstrassCurve (A : L) (B : L)
  have hEq_EL : (E₀.baseChange K).baseChange L = E_L := by
    ext <;> simp [E₀, E_L, shortWeierstrassCurve]
  let _ : E_L.IsElliptic := hEq_EL ▸ inferInstanceAs ((E₀.baseChange K).baseChange L).IsElliptic
  let P_EL : Fin r → E_L.toAffine.Point := fun i ↦ pointEquivOfCurveEq hEq_EL (P_EKL i)
  have hP_EL_indep : LinearIndependent ℤ P_EL :=
    linearIndependent_comp_addEquiv (pointEquivOfCurveEq hEq_EL) hP_EKL_indep
  have hreg_EL : numberFieldBsdRegulator E_L P_EL =
      ((Module.finrank K L : ℝ) ^ r) * numberFieldBsdRegulator (C • (W.baseChange K)) P := by
    rw [← numberFieldBsdRegulator_of_curveEq hEq_EL P_EKL, hreg_base, hreg_E₀K, hreg_C]
  -- Step 4: Apply `algebraicIndependent_shortIntegral_periods_and_regulator` & rational rescaling:
  have hAI_short :=
    algebraicIndependent_shortIntegral_periods_and_regulator L hI_L A B p hE₀_mult hr hP_EL_indep
  have hreal_scale : realPeriod E₀ = |((C₀.u : ℚ) : ℝ)| * realPeriod W := by
    rw [← hEq₀, realPeriod_variableChange]
  have hcomp_scale : complexPeriod E₀ = ((C₀.u : ℚ) : ℝ) ^ 2 * complexPeriod W := by
    rw [← hEq₀, complexPeriod_variableChange]
  have hu_ne : (C₀.u : ℚ) ≠ 0 := Units.ne_zero C₀.u
  have hd_pos : 0 < (Module.finrank K L : ℝ) ^ r := by
    have hL_pos : 0 < numberFieldBsdRegulator E_L P_EL :=
      numberFieldBsdRegulator_pos E_L hP_EL_indep
    have hK_pos : 0 < numberFieldBsdRegulator (C • (W.baseChange K)) P :=
      numberFieldBsdRegulator_pos (C • (W.baseChange K)) hP
    rw [hreg_EL] at hL_pos
    exact pos_of_mul_pos_left hL_pos hK_pos.le
  have hd_nat_ne : (Module.finrank K L ^ r : ℕ) ≠ 0 := by
    intro h0
    have hr0 : ((Module.finrank K L : ℝ) ^ r) = 0 := by exact_mod_cast h0
    linarith
  let c_vec : Fin 4 → ℚ :=
    ![|(C₀.u : ℚ)|⁻¹, ((C₀.u : ℚ) ^ 2)⁻¹, 1, ((Module.finrank K L ^ r : ℕ) : ℚ)⁻¹]
  have hc_vec : ∀ i : Fin 4, c_vec i ≠ 0 := by
    intro i; fin_cases i
    · exact inv_ne_zero (abs_ne_zero.mpr hu_ne)
    · exact inv_ne_zero (pow_ne_zero 2 hu_ne)
    · exact one_ne_zero
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr hd_nat_ne)
  have hscaled := algebraicIndependent_scale_rat hAI_short c_vec hc_vec
  have htarget :
      (fun i : Fin 4 ↦ (c_vec i : ℝ) *
        ![realPeriod E₀, complexPeriod E₀, Real.pi, numberFieldBsdRegulator E_L P_EL] i) =
      ![realPeriod W, complexPeriod W, Real.pi,
        numberFieldBsdRegulator (C • (W.baseChange K)) P] := by
    ext i; fin_cases i
    · dsimp [c_vec]
      rw [hreal_scale, Rat.cast_inv, Rat.cast_abs, ← mul_assoc,
        inv_mul_cancel₀ (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr hu_ne)), one_mul]
    · dsimp [c_vec]
      rw [hcomp_scale, Rat.cast_inv, Rat.cast_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 (Rat.cast_ne_zero.mpr hu_ne)), one_mul]
    · simp [c_vec]
    · dsimp [c_vec]
      rw [hreg_EL, Rat.cast_inv, Rat.cast_natCast, Nat.cast_pow, ← mul_assoc,
        inv_mul_cancel₀ hd_pos.ne', one_mul]
  rwa [htarget] at hscaled

/-- **4-Tuple Multi-Place Period–Regulator Algebraic Independence on `W.baseChange K`**:
Specialization of `algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange`
to `C = 1` (`W.baseChange K`). -/
theorem algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (W.baseChange K).toAffine.Point}
    (hP : LinearIndependent ℤ P) :
    AlgebraicIndependent ℚ
      ![realPeriod W,
        complexPeriod W,
        Real.pi,
        numberFieldBsdRegulator (W.baseChange K) P] := by
  have h1 : (1 : VariableChange K) • (W.baseChange K) = W.baseChange K := one_smul _ _
  let P₁ : Fin r → ((1 : VariableChange K) • (W.baseChange K)).toAffine.Point :=
    fun i ↦ pointEquivOfCurveEq h1.symm (P i)
  have hP₁ : LinearIndependent ℤ P₁ :=
    linearIndependent_comp_addEquiv (pointEquivOfCurveEq h1.symm) hP
  have hreg : numberFieldBsdRegulator ((1 : VariableChange K) • (W.baseChange K)) P₁ =
      numberFieldBsdRegulator (W.baseChange K) P :=
    (numberFieldBsdRegulator_of_curveEq h1.symm P).symm
  rw [← hreg]
  exact algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange
    W p hW_mult K 1 hr hP₁

/-- **4-Tuple Multi-Place Period–Regulator Algebraic Independence for Degree-Normalized
`absBsdRegulator`**:
Algebraic independence over `ℚ` of
`![realPeriod W, complexPeriod W, Real.pi, absBsdRegulator (C • (W.baseChange K)) P]`. -/
theorem algebraicIndependent_realPeriod_complexPeriod_pi_absBsdRegulator
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    (C : VariableChange K)
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (C • (W.baseChange K)).toAffine.Point}
    (hP : LinearIndependent ℤ P) :
    AlgebraicIndependent ℚ
      ![realPeriod W,
        complexPeriod W,
        Real.pi,
        absBsdRegulator (C • (W.baseChange K)) P] := by
  have hAI :=
    algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange
      W p hW_mult K C hr hP
  have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  let c_vec : Fin 4 → ℚ := ![1, 1, 1, ((Module.finrank ℚ K ^ r : ℕ) : ℚ)⁻¹]
  have hc_vec : ∀ i : Fin 4, c_vec i ≠ 0 := by
    intro i; fin_cases i
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero r hd_pos.ne'))
  have hscaled := algebraicIndependent_scale_rat hAI c_vec hc_vec
  have htarget :
      (fun i : Fin 4 ↦ (c_vec i : ℝ) *
        ![realPeriod W, complexPeriod W, Real.pi,
          numberFieldBsdRegulator (C • (W.baseChange K)) P] i) =
      ![realPeriod W, complexPeriod W, Real.pi,
        absBsdRegulator (C • (W.baseChange K)) P] := by
    ext i; fin_cases i <;> simp [c_vec, absBsdRegulator]
  rwa [htarget] at hscaled

end FourTuplePeriodRegulatorMain

/-! ## Section 2: Silverman's Canonical Height and Elliptic Regulator Transcendence Over Arbitrary Number Fields -/

section SilvermanHeightAndRegulatorTranscendenceNF

private theorem transcendental_of_algebraicIndependent {ι : Type*} {v : ι → ℝ}
    (hv : AlgebraicIndependent ℚ v) (i : ι) : Transcendental ℚ (v i) := by
  rintro ⟨P, hP_ne0, hP_eval⟩
  have hmv_eval :
      MvPolynomial.aeval v (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ) P) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    exact hP_eval
  have hmv0 : Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ) P = 0 :=
    algebraicIndependent_iff.mp hv _ hmv_eval
  apply hP_ne0
  have hback := congrArg (MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : Polynomial ℚ))) hmv0
  simpa [← Polynomial.aeval_algHom_apply] using hback

private theorem transcendental_of_rat_mul {q : ℚ} {x : ℝ}
    (hx : Transcendental ℚ ((q : ℝ) * x)) : Transcendental ℚ x := by
  intro halg
  have hq_alg : IsAlgebraic ℚ (q : ℝ) := isAlgebraic_algebraMap q
  exact hx (hq_alg.mul halg)

private theorem j_of_curveEq {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    [h₁ : W₁.IsElliptic] [h₂ : W₂.IsElliptic] (h : W₁ = W₂) :
    W₁.j = W₂.j := by
  subst h
  obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
  rfl

private theorem j_mul_Δ_eq_c4_pow_three {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] : W.j * W.Δ = W.c₄ ^ 3 := by
  rw [WeierstrassCurve.j, mul_comm, ← mul_assoc]
  have hinv : W.Δ * (↑(W.Δ'⁻¹) : F) = 1 := by
    rw [← WeierstrassCurve.coe_Δ', Units.val_inv_eq_inv_val]
    exact mul_inv_cancel₀ W.isUnit_Δ.ne_zero
  rw [hinv, one_mul]

private def shortModelChangeField {F : Type*} [Field F] [CharZero F]
    (E : WeierstrassCurve F) : VariableChange F where
  u := Units.mk0 (6⁻¹ : F) (inv_ne_zero (by norm_num))
  r := -E.b₂ / 12
  s := -E.a₁ / 2
  t := (E.a₁ * E.b₂ / 12 - E.a₃) / 2

private theorem shortModelChangeField_smul_eq {F : Type*} [Field F] [CharZero F]
    (E : WeierstrassCurve F) :
    shortModelChangeField E • E = shortWeierstrassCurve (-27 * E.c₄) (-54 * E.c₆) := by
  set C := shortModelChangeField E
  have hu_inv : (↑(C.u⁻¹) : F) = 6 := by
    rw [Units.val_inv_eq_inv_val]
    dsimp [C, shortModelChangeField]
    exact inv_inv _
  ext
  · rw [variableChange_a₁, hu_inv]
    dsimp [C, shortModelChangeField, shortWeierstrassCurve]
    ring
  · rw [variableChange_a₂, hu_inv]
    dsimp [C, shortModelChangeField, shortWeierstrassCurve, WeierstrassCurve.b₂]
    ring
  · rw [variableChange_a₃, hu_inv]
    dsimp [C, shortModelChangeField, shortWeierstrassCurve, WeierstrassCurve.b₂]
    ring
  · rw [variableChange_a₄, hu_inv]
    dsimp [C, shortModelChangeField, shortWeierstrassCurve, WeierstrassCurve.c₄,
      WeierstrassCurve.b₄, WeierstrassCurve.b₂]
    ring
  · rw [variableChange_a₆, hu_inv]
    dsimp [C, shortModelChangeField, shortWeierstrassCurve, WeierstrassCurve.c₆,
      WeierstrassCurve.b₆, WeierstrassCurve.b₄, WeierstrassCurve.b₂]
    ring

private def ratModelOfJ (j₀ : ℚ) : WeierstrassCurve ℚ :=
  shortWeierstrassCurve (-3 * j₀ * (j₀ - 1728)) (-2 * j₀ * (j₀ - 1728) ^ 2)

private theorem ratModelOfJ_Δ (j₀ : ℚ) :
    (ratModelOfJ j₀).Δ = 2985984 * j₀ ^ 2 * (j₀ - 1728) ^ 3 := by
  dsimp [ratModelOfJ, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private theorem ratModelOfJ_isElliptic {j₀ : ℚ} (hj0 : j₀ ≠ 0) (hj1728 : j₀ ≠ 1728) :
    (ratModelOfJ j₀).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, ratModelOfJ_Δ]
  refine IsUnit.mk0 _ ?_
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj0))
    (pow_ne_zero 3 (sub_ne_zero.mpr hj1728))

private theorem ratModelOfJ_j {j₀ : ℚ} (hj0 : j₀ ≠ 0) (hj1728 : j₀ ≠ 1728) :
    letI : (ratModelOfJ j₀).IsElliptic := ratModelOfJ_isElliptic hj0 hj1728
    (ratModelOfJ j₀).j = j₀ := by
  let _ : (ratModelOfJ j₀).IsElliptic := ratModelOfJ_isElliptic hj0 hj1728
  rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, WeierstrassCurve.coe_Δ', ratModelOfJ_Δ]
  dsimp [ratModelOfJ, shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  ring

/-- **Transcendence of the Arbitrary-Rank Number-Field BSD Regulator for Twisted `K`-Curves With
Non-Integral Rational `j`-Invariant** (Silverman, MathOverflow #56331 & #291723, over arbitrary
number fields `K`):

Let `K` (`[Field K] [NumberField K]`) be any algebraic number field, let `E : WeierstrassCurve K`
(`[E.IsElliptic]`) be any elliptic curve over `K` (including quadratic or higher twists not
`K`-isomorphic to any elliptic curve over `ℚ`) whose `j`-invariant satisfies
`E.j = algebraMap ℚ K j₀` with `1 < ‖(j₀ : ℚ_[p])‖` at some prime `p`, and let
`P : Fin r → E.toAffine.Point` (`0 < r`) be any `ℤ`-linearly independent `r`-tuple in `E(K)`.
Then `numberFieldBsdRegulator E P` is transcendental over `ℚ`. -/
theorem transcendental_numberFieldBsdRegulator_of_rat_j_multiplicative
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (j₀ : ℚ) (hj : E.j = algebraMap ℚ K j₀)
    (p : ℕ) [Fact p.Prime] (hp : 1 < ‖(j₀ : ℚ_[p])‖)
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → E.toAffine.Point} (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (numberFieldBsdRegulator E P) := by
  classical
  have hj0 : j₀ ≠ 0 := by
    rintro rfl; simp at hp; linarith
  have hj1728 : j₀ ≠ 1728 := by
    rintro rfl
    have hle : ‖((1728 : ℤ) : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one 1728
    have hcast : ((1728 : ℚ) : ℚ_[p]) = ((1728 : ℤ) : ℚ_[p]) := by norm_num
    rw [hcast] at hp
    linarith
  let W₀ : WeierstrassCurve ℚ := ratModelOfJ j₀
  let _ : W₀.IsElliptic := ratModelOfJ_isElliptic hj0 hj1728
  have hW₀_j : W₀.j = j₀ := ratModelOfJ_j hj0 hj1728
  have hW₀_mult : 1 < ‖(W₀.map (algebraMap ℚ ℚ_[p])).j‖ := by
    rw [WeierstrassCurve.map_j, hW₀_j]; exact hp
  -- Short Weierstrass coordinates `A₁, B₁ ∈ K` of `E` and `A₀, B₀ ∈ K` of `W₀.baseChange K`:
  let C_E : VariableChange K := shortModelChangeField E
  let A₁ : K := -27 * E.c₄
  let B₁ : K := -54 * E.c₆
  let E₁ : WeierstrassCurve K := shortWeierstrassCurve A₁ B₁
  have hCE : C_E • E = E₁ := shortModelChangeField_smul_eq E
  let _ : E₁.IsElliptic := hCE ▸ inferInstanceAs (C_E • E).IsElliptic
  let A₀_Q : ℚ := -3 * j₀ * (j₀ - 1728)
  let B₀_Q : ℚ := -2 * j₀ * (j₀ - 1728) ^ 2
  let A₀ : K := algebraMap ℚ K A₀_Q
  let B₀ : K := algebraMap ℚ K B₀_Q
  have hA₀_ne : A₀ ≠ 0 := by
    have hQ : A₀_Q ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hj0) (sub_ne_zero.mpr hj1728)
    intro h0
    exact hQ ((algebraMap ℚ K).injective (h0.trans (map_zero _).symm))
  have hB₀_ne : B₀ ≠ 0 := by
    have hQ : B₀_Q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hj0) (pow_ne_zero 2 (sub_ne_zero.mpr hj1728))
    intro h0
    exact hQ ((algebraMap ℚ K).injective (h0.trans (map_zero _).symm))
  have hE₁_j_rat : E₁.j = algebraMap ℚ K j₀ := by
    rw [← j_of_curveEq hCE, WeierstrassCurve.variableChange_j, hj]
  have hW₀K_j_rat : (W₀.baseChange K).j = algebraMap ℚ K j₀ := by
    change (W₀.map (algebraMap ℚ K)).j = algebraMap ℚ K j₀
    rw [WeierstrassCurve.map_j, hW₀_j]
  have hE₁_j : E₁.j = (W₀.baseChange K).j := hE₁_j_rat.trans hW₀K_j_rat.symm
  have hE₁_c₄_eq : E₁.c₄ = -48 * A₁ := by
    change (shortWeierstrassCurve A₁ B₁).c₄ = -48 * A₁
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hE₁_Δ_eq : E₁.Δ = -16 * (4 * A₁ ^ 3 + 27 * B₁ ^ 2) := by
    change (shortWeierstrassCurve A₁ B₁).Δ = -16 * (4 * A₁ ^ 3 + 27 * B₁ ^ 2)
    dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hW₀K_c₄_eq : (W₀.baseChange K).c₄ = -48 * A₀ := by
    have hW₀K_eq : W₀.baseChange K = shortWeierstrassCurve A₀ B₀ := by
      ext <;> simp [W₀, ratModelOfJ, shortWeierstrassCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, A₀, B₀, A₀_Q, B₀_Q]
    rw [hW₀K_eq]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hW₀K_Δ_eq : (W₀.baseChange K).Δ = -16 * (4 * A₀ ^ 3 + 27 * B₀ ^ 2) := by
    have hW₀K_eq : W₀.baseChange K = shortWeierstrassCurve A₀ B₀ := by
      ext <;> simp [W₀, ratModelOfJ, shortWeierstrassCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, A₀, B₀, A₀_Q, B₀_Q]
    rw [hW₀K_eq]
    dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hcross : A₀ ^ 3 * B₁ ^ 2 = A₁ ^ 3 * B₀ ^ 2 := by
    have h1 : E₁.c₄ ^ 3 * (W₀.baseChange K).Δ = (W₀.baseChange K).c₄ ^ 3 * E₁.Δ := by
      rw [← j_mul_Δ_eq_c4_pow_three E₁, ← j_mul_Δ_eq_c4_pow_three (W₀.baseChange K), hE₁_j]
      ring
    rw [hE₁_c₄_eq, hE₁_Δ_eq, hW₀K_c₄_eq, hW₀K_Δ_eq] at h1
    linear_combination -h1 / 47775744
  have hA₁_ne : A₁ ≠ 0 := by
    intro h0
    have hE₁_c₄ : E₁.c₄ = 0 := by rw [hE₁_c₄_eq, h0]; ring
    have hj_zero : E₁.j = 0 := by rw [WeierstrassCurve.j, hE₁_c₄]; simp
    rw [hE₁_j_rat] at hj_zero
    exact hj0 ((algebraMap ℚ K).injective (hj_zero.trans (map_zero _).symm))
  have hB₁_ne : B₁ ≠ 0 := by
    intro h0
    have h0' : A₁ ^ 3 * B₀ ^ 2 = 0 := by rw [← hcross, h0]; ring
    exact mul_ne_zero (pow_ne_zero 3 hA₁_ne) (pow_ne_zero 2 hB₀_ne) h0'
  let d : K := (B₁ * A₀) / (B₀ * A₁)
  have hd_ne : d ≠ 0 :=
    div_ne_zero (mul_ne_zero hB₁_ne hA₀_ne) (mul_ne_zero hB₀_ne hA₁_ne)
  have hd_A : d ^ 2 * A₀ = A₁ := by
    change ((B₁ * A₀) / (B₀ * A₁)) ^ 2 * A₀ = A₁
    field_simp [hA₀_ne, hB₀_ne, hA₁_ne, hB₁_ne]
    linear_combination hcross
  have hd_B : d ^ 3 * B₀ = B₁ := by
    have hstep1 : d ^ 3 * B₀ = d * (d ^ 2 * A₀) * B₀ / A₀ := by
      field_simp [hA₀_ne]
    rw [hstep1, hd_A]
    change ((B₁ * A₀) / (B₀ * A₁)) * A₁ * B₀ / A₀ = B₁
    field_simp [hA₀_ne, hB₀_ne, hA₁_ne]
  -- Adjoin `u_L` with `u_L ^ 2 = d` inside a finite-dimensional `L_ext : IntermediateField ℚ ℂ`:
  obtain ⟨σ_K⟩ : Nonempty (K →+* ℂ) := NumberField.Embeddings.instNonemptyRingHom K ℂ
  let φ_K : K →ₐ[ℚ] ℂ := σ_K.toRatAlgHom
  let e_K : K ≃ₐ[ℚ] φ_K.fieldRange := AlgEquiv.ofInjectiveField φ_K
  let _ : FiniteDimensional ℚ φ_K.fieldRange := e_K.toLinearEquiv.finiteDimensional
  have hd_alg : IsAlgebraic ℚ (φ_K d) :=
    (Algebra.IsAlgebraic.isAlgebraic d).algHom φ_K
  let d_qb : qbar := ⟨φ_K d, mem_algebraicClosure_iff.mpr hd_alg⟩
  obtain ⟨u_qb, hu_qb⟩ := IsAlgClosed.isSquare d_qb
  have hu_int : IsIntegral ℚ (u_qb : ℂ) :=
    (mem_algebraicClosure_iff.mp u_qb.2).isIntegral
  let F_u : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({(u_qb : ℂ)} : Set ℂ)
  let _ : FiniteDimensional ℚ F_u :=
    IntermediateField.adjoin.finiteDimensional hu_int
  let L_ext : IntermediateField ℚ ℂ := φ_K.fieldRange ⊔ F_u
  let _ : NumberField L_ext := ⟨⟩
  let ι_KL : K →ₐ[ℚ] L_ext :=
    (IntermediateField.inclusion le_sup_left).comp e_K.toAlgHom
  let _ : Algebra K L_ext := ι_KL.toRingHom.toAlgebra
  have hu_mem_L : (u_qb : ℂ) ∈ L_ext :=
    (@le_sup_right (IntermediateField ℚ ℂ) _ φ_K.fieldRange F_u)
      (IntermediateField.mem_adjoin_simple_self ℚ (u_qb : ℂ))
  let u_L : L_ext := ⟨(u_qb : ℂ), hu_mem_L⟩
  have hu_sq : u_L ^ 2 = algebraMap K L_ext d := by
    apply Subtype.ext
    change (u_qb : ℂ) ^ 2 = φ_K d
    rw [sq]
    exact (congrArg Subtype.val hu_qb).symm
  have hu_ne : u_L ≠ 0 := by
    intro h0
    have h1 : algebraMap K L_ext d = 0 := by rw [← hu_sq, h0, zero_pow two_ne_zero]
    exact hd_ne ((algebraMap K L_ext).injective (h1.trans (map_zero _).symm))
  -- Over `L_ext`, `E₁.baseChange L_ext = C_tw • (W₀.baseChange L_ext)`:
  let C_tw : VariableChange L_ext := ⟨Units.mk0 u_L⁻¹ (inv_ne_zero hu_ne), 0, 0, 0⟩
  have hC_tw : C_tw • (W₀.baseChange L_ext) = E₁.baseChange L_ext := by
    have hu_inv_val : (↑(C_tw.u⁻¹) : L_ext) = u_L := by
      rw [Units.val_inv_eq_inv_val]; dsimp [C_tw]; exact inv_inv u_L
    have hu4 : u_L ^ 4 * algebraMap ℚ L_ext A₀_Q = algebraMap K L_ext A₁ := by
      have h1 : u_L ^ 4 = (algebraMap K L_ext d) ^ 2 := by
        calc u_L ^ 4 = (u_L ^ 2) ^ 2 := by ring
          _ = (algebraMap K L_ext d) ^ 2 := by rw [hu_sq]
      have hA₀_map : algebraMap ℚ L_ext A₀_Q = algebraMap K L_ext A₀ :=
        (ι_KL.commutes A₀_Q).symm
      rw [h1, hA₀_map, ← map_pow, ← map_mul, hd_A]
    have hu6 : u_L ^ 6 * algebraMap ℚ L_ext B₀_Q = algebraMap K L_ext B₁ := by
      have h1 : u_L ^ 6 = (algebraMap K L_ext d) ^ 3 := by
        calc u_L ^ 6 = (u_L ^ 2) ^ 3 := by ring
          _ = (algebraMap K L_ext d) ^ 3 := by rw [hu_sq]
      have hB₀_map : algebraMap ℚ L_ext B₀_Q = algebraMap K L_ext B₀ :=
        (ι_KL.commutes B₀_Q).symm
      rw [h1, hB₀_map, ← map_pow, ← map_mul, hd_B]
    have hW₀_def : W₀ = shortWeierstrassCurve A₀_Q B₀_Q := rfl
    have hE₁_def : E₁ = shortWeierstrassCurve A₁ B₁ := rfl
    rw [hW₀_def, hE₁_def]
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · rw [variableChange_a₁, hu_inv_val]
      simp [C_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · rw [variableChange_a₂, hu_inv_val]
      simp [C_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · rw [variableChange_a₃, hu_inv_val]
      simp [C_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · rw [variableChange_a₄, hu_inv_val]
      dsimp [C_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      simp only [map_zero, mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
      exact hu4
    · rw [variableChange_a₆, hu_inv_val]
      dsimp [C_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      simp only [map_zero, mul_zero, zero_mul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0)]
      exact hu6
  -- Transfer `P : Fin r → E.toAffine.Point` to `C_tw • (W₀.baseChange L_ext)`:
  let P_CE : Fin r → (C_E • E).toAffine.Point :=
    fun i ↦ (variableChangePointEquiv C_E E).symm (P i)
  let φ₁ : E.toAffine.Point ≃+ E₁.toAffine.Point :=
    (variableChangePointEquiv C_E E).symm.trans (pointEquivOfCurveEq hCE)
  let P₁ : Fin r → E₁.toAffine.Point := fun i ↦ φ₁ (P i)
  have hP₁_indep : LinearIndependent ℤ P₁ := linearIndependent_comp_addEquiv φ₁ hP
  have hreg_E₁ : numberFieldBsdRegulator E₁ P₁ = numberFieldBsdRegulator E P := by
    have hback : (fun i ↦ variableChangePointEquiv C_E E (P_CE i)) = P := by
      ext i; exact (variableChangePointEquiv C_E E).apply_symm_apply (P i)
    calc numberFieldBsdRegulator E₁ P₁
        = numberFieldBsdRegulator (C_E • E) P_CE :=
            (numberFieldBsdRegulator_of_curveEq hCE P_CE).symm
      _ = numberFieldBsdRegulator E (fun i ↦ variableChangePointEquiv C_E E (P_CE i)) :=
            (numberFieldBsdRegulator_variableChange C_E E P_CE).symm
      _ = numberFieldBsdRegulator E P := by rw [hback]
  let P₁_L : Fin r → (E₁.baseChange L_ext).toAffine.Point :=
    fun i ↦ baseChangePointHom L_ext E₁ (P₁ i)
  have hP₁_L_indep : LinearIndependent ℤ P₁_L :=
    linearIndependent_comp_injective_addMonoidHom
      (baseChangePointHom L_ext E₁) (baseChangePointHom_injective L_ext E₁) hP₁_indep
  let P_tw : Fin r → (C_tw • (W₀.baseChange L_ext)).toAffine.Point :=
    fun i ↦ pointEquivOfCurveEq hC_tw.symm (P₁_L i)
  have hP_tw_indep : LinearIndependent ℤ P_tw :=
    linearIndependent_comp_addEquiv (pointEquivOfCurveEq hC_tw.symm) hP₁_L_indep
  have hAI :=
    algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange
      W₀ p hW₀_mult L_ext C_tw hr hP_tw_indep
  have htrans_tw : Transcendental ℚ (numberFieldBsdRegulator (C_tw • (W₀.baseChange L_ext)) P_tw) :=
    transcendental_of_algebraicIndependent hAI 3
  have hreg_tw :
      numberFieldBsdRegulator (C_tw • (W₀.baseChange L_ext)) P_tw =
        (((Module.finrank K L_ext ^ r : ℕ) : ℚ) : ℝ) * numberFieldBsdRegulator E P := by
    rw [← numberFieldBsdRegulator_of_curveEq hC_tw.symm P₁_L,
      numberFieldBsdRegulator_baseChange E₁ P₁, hreg_E₁]
    push_cast; rfl
  rw [hreg_tw] at htrans_tw
  exact transcendental_of_rat_mul htrans_tw

/-- **Transcendence of the Degree-Normalized `absBsdRegulator` for Twisted `K`-Curves With
Non-Integral Rational `j`-Invariant**. -/
theorem transcendental_absBsdRegulator_of_rat_j_multiplicative
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (j₀ : ℚ) (hj : E.j = algebraMap ℚ K j₀)
    (p : ℕ) [Fact p.Prime] (hp : 1 < ‖(j₀ : ℚ_[p])‖)
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → E.toAffine.Point} (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (absBsdRegulator E P) := by
  have htr := transcendental_numberFieldBsdRegulator_of_rat_j_multiplicative E j₀ hj p hp hr hP
  have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hq_ne : ((Module.finrank ℚ K ^ r : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero r hd_pos.ne')
  have heq : (((Module.finrank ℚ K ^ r : ℕ) : ℚ) : ℝ) * absBsdRegulator E P =
      numberFieldBsdRegulator E P := by
    unfold absBsdRegulator
    have hne : ((Module.finrank ℚ K : ℝ) ^ r) ≠ 0 := by exact_mod_cast hq_ne
    push_cast
    exact mul_inv_cancel_left₀ hne _
  exact transcendental_of_rat_mul (heq.symm ▸ htr)

/-- **Transcendence of Silverman's Canonical Néron–Tate Height `numberFieldNeronTateHeight` Over
Arbitrary Number Fields `K`** (Silverman, MathOverflow #56331 & #291723):

For every number field `K`, every elliptic curve `E : WeierstrassCurve K` (`[E.IsElliptic]`) with
`E.j = algebraMap ℚ K j₀` and `1 < ‖(j₀ : ℚ_[p])‖`, and every non-torsion `K`-rational point
`P : E.toAffine.Point` (`¬ IsOfFinAddOrder P`), `numberFieldNeronTateHeight E P` is transcendental
over `ℚ`. -/
theorem transcendental_numberFieldNeronTateHeight_of_rat_j_multiplicative
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (j₀ : ℚ) (hj : E.j = algebraMap ℚ K j₀)
    (p : ℕ) [Fact p.Prime] (hp : 1 < ‖(j₀ : ℚ_[p])‖)
    {P : E.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    Transcendental ℚ (numberFieldNeronTateHeight E P) := by
  have htr := transcendental_numberFieldBsdRegulator_of_rat_j_multiplicative E j₀ hj p hp
    Nat.one_pos (linearIndependent_fin_one_of_not_isOfFinAddOrder_nf hP)
  have hreg1 : numberFieldBsdRegulator E (![P] : Fin 1 → E.toAffine.Point) =
      ((2 : ℚ) : ℝ) * numberFieldNeronTateHeight E P := by
    simp [numberFieldBsdRegulator, numberFieldBsdHeightMatrix, numberFieldNeronTatePairing_self]
  exact transcendental_of_rat_mul (hreg1 ▸ htr)

/-- **Transcendence of the Absolute Canonical Néron–Tate Height `absNeronTateHeight` Over Arbitrary
Number Fields `K`**. -/
theorem transcendental_absNeronTateHeight_of_rat_j_multiplicative
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (j₀ : ℚ) (hj : E.j = algebraMap ℚ K j₀)
    (p : ℕ) [Fact p.Prime] (hp : 1 < ‖(j₀ : ℚ_[p])‖)
    {P : E.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    Transcendental ℚ (absNeronTateHeight E P) := by
  have htr := transcendental_numberFieldNeronTateHeight_of_rat_j_multiplicative E j₀ hj p hp hP
  have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hq_ne : ((Module.finrank ℚ K : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have heq : (((Module.finrank ℚ K : ℕ) : ℚ) : ℝ) * absNeronTateHeight E P =
      numberFieldNeronTateHeight E P := by
    unfold absNeronTateHeight
    have hne : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast hq_ne
    push_cast
    exact mul_div_cancel₀ _ hne
  exact transcendental_of_rat_mul (heq.symm ▸ htr)

/-- **Transcendence of the Number-Field BSD Regulator `numberFieldBsdRegulator (W.baseChange K) P`**
for any elliptic curve `W : WeierstrassCurve ℚ` with multiplicative reduction at `p` base-changed
to an arbitrary number field `K`. -/
theorem transcendental_numberFieldBsdRegulator
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (W.baseChange K).toAffine.Point}
    (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (numberFieldBsdRegulator (W.baseChange K) P) :=
  transcendental_of_algebraicIndependent
    (algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator
      W p hW_mult K hr hP) 3

/-- **Transcendence of the Number-Field Canonical Néron–Tate Height
`numberFieldNeronTateHeight (W.baseChange K) P`** for any non-torsion `P ∈ W(K)`. -/
theorem transcendental_numberFieldNeronTateHeight
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    {P : (W.baseChange K).toAffine.Point}
    (hP : ¬ IsOfFinAddOrder P) :
    Transcendental ℚ (numberFieldNeronTateHeight (W.baseChange K) P) := by
  rw [WeierstrassCurve.map_j] at hW_mult
  have hbc_j : (W.baseChange K).j = algebraMap ℚ K W.j := by
    change (W.map (algebraMap ℚ K)).j = algebraMap ℚ K W.j
    exact WeierstrassCurve.map_j (f := algebraMap ℚ K) W
  exact transcendental_numberFieldNeronTateHeight_of_rat_j_multiplicative
    (W.baseChange K) W.j hbc_j p hW_mult hP

end SilvermanHeightAndRegulatorTranscendenceNF

/-! ## Section 3: Dokchitser–Dokchitser Number-Field Strong-BSD Archimedean Factor Transcendence -/

section DokchitserArchimedeanBsdFactorMain

/-- **Transcendence of the Dokchitser–Dokchitser Number-Field Strong-BSD Archimedean Factor Across
All `K`-Isomorphic Models `C • (W.baseChange K)`** (T. Dokchitser & V. Dokchitser, *Ann. of Math.*
**172** (2010), 567–596, Conjecture 2.1 & Remark 2.3):

For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) having a prime `p` with
`1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`, every algebraic number field `K` (`[Field K] [NumberField K]`)
of arbitrary signature `(r₁, r₂)`, every `K`-rational coordinate change `C : VariableChange K`,
and every `ℤ`-linearly independent `r`-tuple `P : Fin r → (C • (W.baseChange K)).toAffine.Point`
(`0 < r`), the multi-place Strong-BSD archimedean factor
`dokchitserArchimedeanBsdFactor (C • (W.baseChange K)) P =
  dokchitserNumberFieldPeriod (C • (W.baseChange K)) *
    numberFieldBsdRegulator (C • (W.baseChange K)) P / √|discr(K)|`
is transcendental over `ℚ`. -/
theorem transcendental_dokchitserArchimedeanBsdFactor_variableChange
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    (C : VariableChange K)
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (C • (W.baseChange K)).toAffine.Point}
    (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (dokchitserArchimedeanBsdFactor (C • (W.baseChange K)) P) := by
  have hAI :=
    algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange
      W p hW_mult K C hr hP
  intro halg
  have halg_sq : IsAlgebraic ℚ
      ((dokchitserArchimedeanBsdFactor (C • (W.baseChange K)) P) ^ 2) :=
    isAlgebraic_iff_isIntegral.mpr ((isAlgebraic_iff_isIntegral.mp halg).pow 2)
  obtain ⟨Q_rat, hQ_ne0, hQ_eval⟩ := halg_sq
  let r₁ := InfinitePlace.nrRealPlaces K
  let r₂ := InfinitePlace.nrComplexPlaces K
  let q_norm : ℚ := |Algebra.norm ℚ (C.u : K)|
  have hq_norm_ne : q_norm ≠ 0 :=
    abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (Units.ne_zero C.u))
  let d_K : ℚ := |(NumberField.discr K : ℚ)|
  have hd_K_pos : 0 < d_K :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  let c_sq : ℚ := q_norm ^ 2 / d_K
  have hc_sq_ne : c_sq ≠ 0 := div_ne_zero (pow_ne_zero 2 hq_norm_ne) hd_K_pos.ne'
  let x_vec : Fin 4 → ℝ :=
    ![realPeriod W, complexPeriod W, Real.pi,
      numberFieldBsdRegulator (C • (W.baseChange K)) P]
  have hF_sq :
      (dokchitserArchimedeanBsdFactor (C • (W.baseChange K)) P) ^ 2 =
        (c_sq : ℝ) * (x_vec 0 ^ (2 * r₁) * x_vec 1 ^ (2 * r₂) * x_vec 3 ^ 2) := by
    unfold dokchitserArchimedeanBsdFactor
    rw [dokchitserNumberFieldPeriod_variableChange, dokchitserNumberFieldPeriod_baseChange,
      div_pow]
    have hdiscr_abs : |(NumberField.discr K : ℝ)| = (d_K : ℝ) := by
      dsimp [d_K]; push_cast; rfl
    have hsqrt_sq : (Real.sqrt |(NumberField.discr K : ℝ)|) ^ 2 = (d_K : ℝ) := by
      rw [hdiscr_abs]
      exact Real.sq_sqrt (by exact_mod_cast hd_K_pos.le)
    have hnorm_abs : |(Algebra.norm ℚ (C.u : K) : ℝ)| = (q_norm : ℝ) := by
      dsimp [q_norm]; push_cast; rfl
    rw [hsqrt_sq, hnorm_abs]
    dsimp [c_sq, x_vec, r₁, r₂]
    push_cast
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 r₁, mul_comm 2 r₂]
    ring
  let M_mv : MvPolynomial (Fin 4) ℚ :=
    MvPolynomial.C c_sq *
      (MvPolynomial.X 0) ^ (2 * r₁) * (MvPolynomial.X 1) ^ (2 * r₂) * (MvPolynomial.X 3) ^ 2
  have hM_eval : MvPolynomial.aeval x_vec M_mv =
      (dokchitserArchimedeanBsdFactor (C • (W.baseChange K)) P) ^ 2 := by
    dsimp [M_mv]
    simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rw [hF_sq]
    change (c_sq : ℝ) * x_vec 0 ^ (2 * r₁) * x_vec 1 ^ (2 * r₂) * x_vec 3 ^ 2 = _
    ring
  let R_mv : MvPolynomial (Fin 4) ℚ := Polynomial.aeval M_mv Q_rat
  have hR_eval : MvPolynomial.aeval x_vec R_mv = 0 := by
    dsimp [R_mv]
    rw [← Polynomial.aeval_algHom_apply, hM_eval]
    exact hQ_eval
  have hR_zero : R_mv = 0 := algebraicIndependent_iff.mp hAI R_mv hR_eval
  let evT : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval ![1, 1, 0, Polynomial.X]
  have hevT_M : evT M_mv = Polynomial.C c_sq * Polynomial.X ^ 2 := by
    dsimp [evT, M_mv]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcomp_zero : Q_rat.comp (Polynomial.C c_sq * Polynomial.X ^ 2) = 0 := by
    rw [Polynomial.comp_eq_aeval, ← hevT_M, Polynomial.aeval_algHom_apply evT M_mv Q_rat]
    change evT R_mv = 0
    rw [hR_zero, map_zero]
  let p_quad : Polynomial ℚ := Polynomial.C c_sq * Polynomial.X ^ 2
  have hp_deg : p_quad.natDegree = 2 := by
    dsimp [p_quad]
    rw [Polynomial.natDegree_C_mul hc_sq_ne, Polynomial.natDegree_X_pow]
  have hp_lc : p_quad.leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_ne_zero]
    intro hp0
    rw [hp0, Polynomial.natDegree_zero] at hp_deg
    omega
  have hcomp_lc : (Q_rat.comp p_quad).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_comp (by omega : p_quad.natDegree ≠ 0)]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne0) (pow_ne_zero _ hp_lc)
  exact hcomp_lc (by rw [hcomp_zero, Polynomial.leadingCoeff_zero])

/-- **Transcendence of the Dokchitser–Dokchitser Number-Field Strong-BSD Archimedean Factor on
`W.baseChange K`**:
Specialization of `transcendental_dokchitserArchimedeanBsdFactor_variableChange` to `C = 1`. -/
theorem transcendental_dokchitserArchimedeanBsdFactor
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (W.baseChange K).toAffine.Point}
    (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (dokchitserArchimedeanBsdFactor (W.baseChange K) P) := by
  have h1 : (1 : VariableChange K) • (W.baseChange K) = W.baseChange K := one_smul _ _
  let P₁ : Fin r → ((1 : VariableChange K) • (W.baseChange K)).toAffine.Point :=
    fun i ↦ pointEquivOfCurveEq h1.symm (P i)
  have hP₁ : LinearIndependent ℤ P₁ :=
    linearIndependent_comp_addEquiv (pointEquivOfCurveEq h1.symm) hP
  have hfac :
      dokchitserArchimedeanBsdFactor ((1 : VariableChange K) • (W.baseChange K)) P₁ =
        dokchitserArchimedeanBsdFactor (W.baseChange K) P := by
    unfold dokchitserArchimedeanBsdFactor
    rw [(numberFieldBsdRegulator_of_curveEq h1.symm P).symm, h1]
  rw [← hfac]
  exact transcendental_dokchitserArchimedeanBsdFactor_variableChange W p hW_mult K 1 hr hP₁

end DokchitserArchimedeanBsdFactorMain


/-! ## Section 4: Explicit Multi-Signature Non-Vacuity Witnesses on Cremona `37a1` -/

section Cremona37a1MultiSignatureWitnesses

/-- Defining polynomial `X² + 5 ∈ ℚ[X]` for the imaginary quadratic field `ℚ(√-5)` (class number `2`,
signature `(r₁, r₂) = (0, 1)`). -/
def imagQuadPoly : ℚ[X] :=
  X ^ 2 + C 5

/-- The imaginary quadratic number field `ℚ(√-5) = AdjoinRoot (X² + 5 : ℚ[X])`. -/
abbrev ImagQuadQSqrtNeg5 : Type :=
  AdjoinRoot imagQuadPoly

private theorem imagQuadPoly_natDegree : imagQuadPoly.natDegree = 2 := by
  dsimp [imagQuadPoly]
  compute_degree!

private theorem imagQuadPoly_irreducible : Irreducible imagQuadPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [imagQuadPoly_natDegree]; decide) ?_
  intro q hroot
  simp only [imagQuadPoly, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  nlinarith [sq_nonneg q]

instance imagQuadPoly_fact_irreducible : Fact (Irreducible imagQuadPoly) :=
  ⟨imagQuadPoly_irreducible⟩

private theorem imagQuadRoot_sq :
    (AdjoinRoot.root imagQuadPoly : ImagQuadQSqrtNeg5) ^ 2 = -5 := by
  have h0 : Polynomial.eval₂ (algebraMap ℚ ImagQuadQSqrtNeg5)
      (AdjoinRoot.root imagQuadPoly) (X ^ 2 + C 5) = 0 :=
    AdjoinRoot.eval₂_root imagQuadPoly
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_ofNat] at h0
  linear_combination h0

private theorem imagQuad_signature :
    InfinitePlace.nrRealPlaces ImagQuadQSqrtNeg5 = 0 ∧
      InfinitePlace.nrComplexPlaces ImagQuadQSqrtNeg5 = 1 := by
  classical
  have hno_real : IsEmpty { φ : ImagQuadQSqrtNeg5 →+* ℂ // ComplexEmbedding.IsReal φ } := by
    refine ⟨fun ⟨φ, hφ⟩ ↦ ?_⟩
    let ρ : ImagQuadQSqrtNeg5 →+* ℝ := hφ.embedding
    have hsq : (ρ (AdjoinRoot.root imagQuadPoly)) ^ 2 = -5 := by
      rw [← map_pow, imagQuadRoot_sq, map_neg, map_ofNat]
    nlinarith [sq_nonneg (ρ (AdjoinRoot.root imagQuadPoly))]
  have hr1 : InfinitePlace.nrRealPlaces ImagQuadQSqrtNeg5 = 0 := by
    rw [← InfinitePlace.card_real_embeddings]
    exact Fintype.card_eq_zero
  have hdeg : Module.finrank ℚ ImagQuadQSqrtNeg5 = 2 :=
    (AdjoinRoot.powerBasis imagQuadPoly_irreducible.ne_zero).finrank.trans imagQuadPoly_natDegree
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank ImagQuadQSqrtNeg5
  rw [hr1, hdeg] at hsum
  exact ⟨hr1, by omega⟩

/-- The `ℚ`-rational generator `P₁ = (0, 0)` base-changed to `curve37a1(ℚ(√-5))`. -/
def cremona37a1ImagQuadPt1 : (curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.Point :=
  Point.some 0 0 (((curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curve37a1,
      WeierstrassCurve.baseChange, WeierstrassCurve.map]))

/-- Heegner-type imaginary-quadratic generator
`P₂ = (3 / 4, -1 / 2 + √-5 / 8) ∈ curve37a1(ℚ(√-5))`. -/
def cremona37a1ImagQuadPt2 : (curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.Point :=
  Point.some (3 / 4) (-1 / 2 + (1 / 8) * AdjoinRoot.root imagQuadPoly)
    (((curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.equation_iff_nonsingular).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [curve37a1, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      simp only [map_zero, map_one, map_neg]
      linear_combination (1 / 64 : ImagQuadQSqrtNeg5) * imagQuadRoot_sq))

/-- Explicit rank-`2` tuple `![(0, 0), (3 / 4, -1 / 2 + √-5 / 8)]` on `curve37a1(ℚ(√-5))`. -/
def cremona37a1ImagQuadPair :
    Fin 2 → (curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.Point :=
  ![cremona37a1ImagQuadPt1, cremona37a1ImagQuadPt2]

private theorem cremona37a1ImagQuadPt1_not_isOfFinAddOrder :
    ¬ IsOfFinAddOrder cremona37a1ImagQuadPt1 := by
  have hns0 : curve37a1.toAffine.Nonsingular 0 0 :=
    (curve37a1.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, curve37a1])
  obtain ⟨hnsK, hbc⟩ := baseChangePointHom_some ImagQuadQSqrtNeg5 curve37a1 hns0
  have hpt_eq : baseChangePointHom ImagQuadQSqrtNeg5 curve37a1 point37a1 =
      cremona37a1ImagQuadPt1 := by
    dsimp [point37a1, cremona37a1ImagQuadPt1]
    rw [hbc]
    simp only [map_zero]
  intro hfin
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  refine point37a1_not_isOfFinAddOrder (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
  apply baseChangePointHom_injective ImagQuadQSqrtNeg5 curve37a1
  rw [map_nsmul, hpt_eq, hn0, map_zero]

private theorem cremona37a1ImagQuadPt2_not_isOfFinAddOrder :
    ¬ IsOfFinAddOrder cremona37a1ImagQuadPt2 := by
  set s : ImagQuadQSqrtNeg5 := AdjoinRoot.root imagQuadPoly
  have hs_ne : s ≠ 0 := by
    intro h0
    have hsq := imagQuadRoot_sq
    change s ^ 2 = -5 at hsq
    rw [h0] at hsq
    norm_num at hsq
  let u_tw : ImagQuadQSqrtNeg5ˣ := Units.mk0 (s / 10) (div_ne_zero hs_ne (by norm_num))
  have hu_inv : ((u_tw⁻¹ : ImagQuadQSqrtNeg5ˣ) : ImagQuadQSqrtNeg5) = -2 * s := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_eq_of_mul_eq_one_right (by
      linear_combination (-1 / 5 : ImagQuadQSqrtNeg5) * imagQuadRoot_sq)
  let C_tw : VariableChange ImagQuadQSqrtNeg5 := ⟨u_tw, 0, 0, -1 / 2⟩
  let E_tw : WeierstrassCurve ℚ := shortWeierstrassCurve ((-400 : ℤ) : ℚ) ((-2000 : ℤ) : ℚ)
  let _ : E_tw.IsElliptic := by
    constructor
    norm_num [E_tw, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hsmul : C_tw • (curve37a1.baseChange ImagQuadQSqrtNeg5) =
      E_tw.baseChange ImagQuadQSqrtNeg5 := by
    ext
    · rw [variableChange_a₁, hu_inv]
      dsimp [C_tw, curve37a1, E_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map]
      simp
    · rw [variableChange_a₂, hu_inv]
      dsimp [C_tw, curve37a1, E_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, WeierstrassCurve.b₂]
      simp
    · rw [variableChange_a₃, hu_inv]
      dsimp [C_tw, curve37a1, E_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map]
      simp only [map_zero, map_one]
      ring
    · rw [variableChange_a₄, hu_inv]
      dsimp [C_tw, curve37a1, E_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      simp only [map_zero, map_one, map_neg, map_ofNat]
      linear_combination (-16 * s ^ 2 + 80 : ImagQuadQSqrtNeg5) * imagQuadRoot_sq
    · rw [variableChange_a₆, hu_inv]
      dsimp [C_tw, curve37a1, E_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      simp only [map_zero, map_one, map_neg, map_ofNat]
      linear_combination (16 * s ^ 4 - 80 * s ^ 2 + 400 : ImagQuadQSqrtNeg5) * imagQuadRoot_sq
  have hns_Q : E_tw.toAffine.Nonsingular (-15) (-25) :=
    (E_tw.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, E_tw, shortWeierstrassCurve])
  let Q₁ : E_tw.toAffine.Point := Point.some (-15) (-25) hns_Q
  let Q₂ : E_tw.toAffine.Point :=
    Point.some (241 / 4) (3511 / 8) ((E_tw.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, E_tw, shortWeierstrassCurve]))
  have h2Q₁ : (2 : ℕ) • Q₁ = Q₂ := by
    rw [two_nsmul]
    dsimp [Q₁, Q₂]
    rw [Point.add_self_of_Y_ne
      (by norm_num [WeierstrassCurve.Affine.negY, E_tw, shortWeierstrassCurve])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, E_tw, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, E_tw, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, E_tw, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, E_tw, shortWeierstrassCurve]
  have hQ₂_inf : ¬ IsOfFinAddOrder Q₂ :=
    not_isOfFinAddOrder_of_two_dvd_shortDen (-400) (-2000) Q₂ (by
      have hd : shortDen (-400) (-2000) Q₂ = 2 := by dsimp [shortDen, Q₂]; norm_num
      rw [hd])
  have hQ₁_inf : ¬ IsOfFinAddOrder Q₁ := by
    intro hfin
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    refine hQ₂_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
    rw [← h2Q₁, ← mul_nsmul, mul_comm, mul_nsmul, hn0, nsmul_zero]
  obtain ⟨hnsK_Q, hbc_Q⟩ := baseChangePointHom_some ImagQuadQSqrtNeg5 E_tw hns_Q
  let ψ : (E_tw.baseChange ImagQuadQSqrtNeg5).toAffine.Point ≃+
      (curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.Point :=
    (pointEquivOfCurveEq hsmul.symm).trans
      (variableChangePointEquiv C_tw (curve37a1.baseChange ImagQuadQSqrtNeg5))
  have hψ_Q₁ : ψ (baseChangePointHom ImagQuadQSqrtNeg5 E_tw Q₁) = cremona37a1ImagQuadPt2 := by
    dsimp [Q₁]
    rw [hbc_Q]
    have hns_C : (C_tw • (curve37a1.baseChange ImagQuadQSqrtNeg5)).toAffine.Nonsingular
        (algebraMap ℚ ImagQuadQSqrtNeg5 (-15)) (algebraMap ℚ ImagQuadQSqrtNeg5 (-25)) :=
      hsmul.symm ▸ hnsK_Q
    dsimp [ψ]
    rw [pointEquivOfCurveEq_some hsmul.symm _ _ hnsK_Q hns_C]
    change Point.some (variableChangeX C_tw (algebraMap ℚ ImagQuadQSqrtNeg5 (-15)))
        (variableChangeY C_tw (algebraMap ℚ ImagQuadQSqrtNeg5 (-15))
          (algebraMap ℚ ImagQuadQSqrtNeg5 (-25))) _ = cremona37a1ImagQuadPt2
    dsimp [cremona37a1ImagQuadPt2]
    congr 1
    · simp only [variableChangeX, C_tw, u_tw, Units.val_mk0, map_neg, map_ofNat]
      linear_combination (-3 / 20 : ImagQuadQSqrtNeg5) * imagQuadRoot_sq
    · simp only [variableChangeY, C_tw, u_tw, Units.val_mk0, map_neg, map_ofNat]
      linear_combination (-1 / 40 * s : ImagQuadQSqrtNeg5) * imagQuadRoot_sq
  intro hfin
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  refine hQ₁_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
  apply baseChangePointHom_injective ImagQuadQSqrtNeg5 E_tw
  apply ψ.injective
  rw [map_nsmul, map_nsmul, hψ_Q₁, hn0, map_zero, map_zero]

private theorem zsmul_eq_zero_of_not_isOfFinAddOrder
    {A : Type*} [AddCommGroup A] {P : A} (hP : ¬ IsOfFinAddOrder P)
    {m : ℤ} (hm : m • P = 0) : m = 0 := by
  by_contra hm0
  have hnsmul : m.natAbs • P = 0 := by
    rcases Int.natAbs_eq m with hpos | hneg
    · have h1 : (m.natAbs : ℤ) • P = 0 := hpos ▸ hm
      simpa [natCast_zsmul] using h1
    · have h1 : -((m.natAbs : ℤ) • P) = 0 := by
        rw [← neg_smul, ← hneg]; exact hm
      simpa [natCast_zsmul] using neg_eq_zero.mp h1
  exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m.natAbs, Int.natAbs_pos.mpr hm0, hnsmul⟩)

private theorem addCommGroup_zsmul_neg {G : Type*} [AddCommGroup G] (m : ℤ) (x : G) :
    m • (-x) = -(m • x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← smul_add, neg_add_cancel, smul_zero]

private theorem addCommGroup_zero_add_zero {G : Type*} [AddCommGroup G] :
    (0 : G) + 0 = 0 :=
  add_zero 0

theorem cremona37a1ImagQuadPair_linearIndependent :
    LinearIndependent ℤ cremona37a1ImagQuadPair := by
  set s : ImagQuadQSqrtNeg5 := AdjoinRoot.root imagQuadPoly
  let τ : ImagQuadQSqrtNeg5 →ₐ[ℚ] ImagQuadQSqrtNeg5 :=
    AdjoinRoot.liftAlgHom imagQuadPoly (Algebra.ofId ℚ ImagQuadQSqrtNeg5) (-s) (by
      change Polynomial.eval₂ (algebraMap ℚ ImagQuadQSqrtNeg5) (-s) (X ^ 2 + C 5) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        map_ofNat]
      linear_combination imagQuadRoot_sq)
  have hτ_s : τ s = -s := AdjoinRoot.liftAlgHom_root _ _ _ _
  let σ_pt : (curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.Point →+
      (curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.Point :=
    Point.map (W' := curve37a1.toAffine) τ
  have hns₁ : (curve37a1.toAffine.baseChange ImagQuadQSqrtNeg5).Nonsingular 0 0 :=
    ((curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, curve37a1,
        WeierstrassCurve.baseChange, WeierstrassCurve.map])
  have hns₂ : (curve37a1.toAffine.baseChange ImagQuadQSqrtNeg5).Nonsingular
      (3 / 4) (-1 / 2 + (1 / 8) * s) :=
    ((curve37a1.baseChange ImagQuadQSqrtNeg5).toAffine.equation_iff_nonsingular).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [curve37a1, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      simp only [map_zero, map_one, map_neg]
      linear_combination (1 / 64 : ImagQuadQSqrtNeg5) * imagQuadRoot_sq)
  have hσ_P₁ : σ_pt cremona37a1ImagQuadPt1 = cremona37a1ImagQuadPt1 := by
    have hm := Point.map_some (W' := curve37a1.toAffine) (f := τ) hns₁
    have hpt : cremona37a1ImagQuadPt1 = Point.some 0 0 hns₁ := rfl
    rw [hpt]
    refine hm.trans ?_
    congr 1 <;> exact map_zero τ
  have hσ_P₂ : σ_pt cremona37a1ImagQuadPt2 = -cremona37a1ImagQuadPt2 := by
    have hm := Point.map_some (W' := curve37a1.toAffine) (f := τ) hns₂
    have hpt : cremona37a1ImagQuadPt2 = Point.some (3 / 4) (-1 / 2 + (1 / 8) * s) hns₂ := rfl
    have hneg := Point.neg_some hns₂
    rw [hpt, hneg]
    refine hm.trans ?_
    congr 1
    · simp [map_div₀, map_ofNat]
    · simp only [WeierstrassCurve.Affine.negY, map_add, map_mul, map_neg, map_div₀, map_one,
        map_ofNat, hτ_s]
      have ha₁ : (curve37a1.toAffine.baseChange ImagQuadQSqrtNeg5).a₁ = 0 := by
        change algebraMap ℚ ImagQuadQSqrtNeg5 0 = 0
        exact map_zero _
      have ha₃ : (curve37a1.toAffine.baseChange ImagQuadQSqrtNeg5).a₃ = 1 := by
        change algebraMap ℚ ImagQuadQSqrtNeg5 1 = 1
        exact map_one _
      rw [ha₁, ha₃]
      ring
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  simp only [Fin.sum_univ_two, Fin.isValue, cremona37a1ImagQuadPair,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hconj : c 0 • cremona37a1ImagQuadPt1 - c 1 • cremona37a1ImagQuadPt2 = 0 := by
    have hmap := congrArg σ_pt hc
    rw [map_add, map_zsmul, map_zsmul, hσ_P₁, hσ_P₂,
      addCommGroup_zsmul_neg (c 1) cremona37a1ImagQuadPt2, map_zero] at hmap
    simpa only [sub_eq_add_neg] using hmap
  have h2c0 : (2 * c 0) • cremona37a1ImagQuadPt1 = 0 := by
    have hab : (2 * c 0) • cremona37a1ImagQuadPt1 =
        (c 0 • cremona37a1ImagQuadPt1 + c 1 • cremona37a1ImagQuadPt2) +
          (c 0 • cremona37a1ImagQuadPt1 - c 1 • cremona37a1ImagQuadPt2) := by
      rw [two_mul, add_zsmul]
      abel
    rw [hab, hc, hconj]
    exact addCommGroup_zero_add_zero
  have hc0 : c 0 = 0 := by
    have h2 : 2 * c 0 = 0 :=
      zsmul_eq_zero_of_not_isOfFinAddOrder cremona37a1ImagQuadPt1_not_isOfFinAddOrder h2c0
    omega
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_zsmul, zero_add] at hc
    exact zsmul_eq_zero_of_not_isOfFinAddOrder cremona37a1ImagQuadPt2_not_isOfFinAddOrder hc
  fin_cases i
  · exact hc0
  · exact hc1

/-- **Explicit Rank-`2` Purely-Complex Witness on Cremona `37a1` Over `ℚ(√-5)`**:
Over the imaginary quadratic field `ImagQuadQSqrtNeg5 = ℚ(√-5)` of class number `2` and signature
`(r₁, r₂) = (0, 1)`, the rank-`2` tuple `![(0, 0), (3 / 4, -1 / 2 + √-5 / 8)]` on `37a1` yields
4-tuple algebraic independence of `![realPeriod 37a1, complexPeriod 37a1, π, Reg_{37a1/ℚ(√-5)}]`
and transcendence over `ℚ` of both the number-field BSD regulator and the Dokchitser–Dokchitser
Strong-BSD archimedean factor. -/
theorem cremona37a1_imagQuadratic_rank2_periods_and_dokchitserBsd_transcendental :
    InfinitePlace.nrRealPlaces ImagQuadQSqrtNeg5 = 0 ∧
      InfinitePlace.nrComplexPlaces ImagQuadQSqrtNeg5 = 1 ∧
      AlgebraicIndependent ℚ
        ![realPeriod curve37a1, complexPeriod curve37a1, Real.pi,
          numberFieldBsdRegulator (curve37a1.baseChange ImagQuadQSqrtNeg5)
            cremona37a1ImagQuadPair] ∧
      Transcendental ℚ
        (numberFieldBsdRegulator (curve37a1.baseChange ImagQuadQSqrtNeg5)
          cremona37a1ImagQuadPair) ∧
      Transcendental ℚ
        (dokchitserArchimedeanBsdFactor (curve37a1.baseChange ImagQuadQSqrtNeg5)
          cremona37a1ImagQuadPair) := by
  let _ : Fact (Nat.Prime 37) := ⟨curve37a1_prime37⟩
  obtain ⟨hr1, hr2⟩ := imagQuad_signature
  exact ⟨hr1, hr2,
    algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator
      curve37a1 37 curve37a1_multiplicativeReduction_at_37 ImagQuadQSqrtNeg5
      (by decide : 0 < 2) cremona37a1ImagQuadPair_linearIndependent,
    transcendental_numberFieldBsdRegulator
      curve37a1 37 curve37a1_multiplicativeReduction_at_37 ImagQuadQSqrtNeg5
      (by decide : 0 < 2) cremona37a1ImagQuadPair_linearIndependent,
    transcendental_dokchitserArchimedeanBsdFactor
      curve37a1 37 curve37a1_multiplicativeReduction_at_37 ImagQuadQSqrtNeg5
      (by decide : 0 < 2) cremona37a1ImagQuadPair_linearIndependent⟩

/-- Defining polynomial `X³ - X - 2 ∈ ℚ[X]` for the non-Galois `S₃`-cubic field of mixed signature
`(r₁, r₂) = (1, 1)`. -/
def nonGaloisCubicPoly : ℚ[X] :=
  X ^ 3 - X - C 2

/-- The non-Galois cubic number field `ℚ[t]/(t³ - t - 2)`. -/
abbrev NonGaloisCubicQ : Type :=
  AdjoinRoot nonGaloisCubicPoly

private theorem nonGaloisCubicPoly_natDegree : nonGaloisCubicPoly.natDegree = 3 := by
  dsimp [nonGaloisCubicPoly]
  compute_degree!

private theorem nonGaloisCubicPoly_monic : nonGaloisCubicPoly.Monic := by
  dsimp [nonGaloisCubicPoly]
  monicity!

private theorem nonGaloisCubicPoly_irreducible : Irreducible nonGaloisCubicPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [nonGaloisCubicPoly_natDegree]; decide) ?_
  intro q hroot
  simp only [nonGaloisCubicPoly, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  set n : ℤ := q.num
  set d : ℕ := q.den
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr q.pos
  have hd_ne : (d : ℚ) ≠ 0 := hd_pos.ne'
  have hq_eq : (n : ℚ) / (d : ℚ) = q := Rat.num_div_den q
  rw [← hq_eq] at hroot
  have hrat_clear : (n : ℚ) ^ 3 - (n : ℚ) * (d : ℚ) ^ 2 - 2 * (d : ℚ) ^ 3 = 0 := by
    have hm := congrArg (fun x : ℚ ↦ x * (d : ℚ) ^ 3) hroot
    simp only [zero_mul] at hm
    field_simp [hd_ne] at hm
    linarith
  have hint : n ^ 3 - n * (d : ℤ) ^ 2 - 2 * (d : ℤ) ^ 3 = 0 := by
    exact_mod_cast hrat_clear
  have hd_dvd_Z : (d : ℤ) ∣ n ^ 3 := ⟨n * (d : ℤ) + 2 * (d : ℤ) ^ 2, by linarith⟩
  have hd_dvd_nat : d ∣ n.natAbs ^ 3 := by
    have h1 : d ∣ (n ^ 3).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd_dvd_Z
    rwa [Int.natAbs_pow] at h1
  have hcop : Nat.Coprime d (n.natAbs ^ 3) := q.reduced.symm.pow_right 3
  have hd1 : d = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hd_dvd_nat))
  have hint1 : n ^ 3 - n - 2 = 0 := by
    have hd_z : (d : ℤ) = 1 := by exact_mod_cast hd1
    rw [hd_z] at hint
    linarith
  by_cases hn2 : 2 ≤ n
  · nlinarith [sq_nonneg (n + 1)]
  · by_cases hnm1 : n ≤ -1
    · nlinarith [sq_nonneg n]
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0] at hint1; norm_num at hint1
      · rw [h1] at hint1; norm_num at hint1

instance nonGaloisCubicPoly_fact_irreducible : Fact (Irreducible nonGaloisCubicPoly) :=
  ⟨nonGaloisCubicPoly_irreducible⟩

private theorem nonGaloisCubicRoot_eq :
    (AdjoinRoot.root nonGaloisCubicPoly : NonGaloisCubicQ) ^ 3 -
      AdjoinRoot.root nonGaloisCubicPoly - 2 = 0 := by
  have h0 : Polynomial.eval₂ (algebraMap ℚ NonGaloisCubicQ)
      (AdjoinRoot.root nonGaloisCubicPoly) (X ^ 3 - X - C 2) = 0 :=
    AdjoinRoot.eval₂_root nonGaloisCubicPoly
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_ofNat] at h0
  exact h0

private theorem real_cubic_root_unique {x₁ x₂ : ℝ}
    (h₁ : x₁ ^ 3 - x₁ - 2 = 0) (h₂ : x₂ ^ 3 - x₂ - 2 = 0) : x₁ = x₂ := by
  have hgt1 : ∀ x : ℝ, x ^ 3 - x - 2 = 0 → 1 < x := by
    intro x hx
    by_contra hle
    have hle' : x ≤ 1 := le_of_not_gt hle
    by_cases hx0 : 0 ≤ x
    · nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hle')]
    · have hx0' : x < 0 := lt_of_not_ge hx0
      by_cases hxm1 : x ≤ -1
      · nlinarith [sq_nonneg x]
      · have hxm1' : -1 < x := lt_of_not_ge hxm1
        have hcube_neg : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
        linarith
  have hx₁ : 1 < x₁ := hgt1 x₁ h₁
  have hx₂ : 1 < x₂ := hgt1 x₂ h₂
  have hdiff : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hsub | hquad
  · linarith
  · nlinarith

private theorem nonGaloisCubic_signature_and_not_normal :
    InfinitePlace.nrRealPlaces NonGaloisCubicQ = 1 ∧
      InfinitePlace.nrComplexPlaces NonGaloisCubicQ = 1 ∧
      ¬ Normal ℚ NonGaloisCubicQ := by
  classical
  have hsub : Subsingleton { φ : NonGaloisCubicQ →+* ℂ // ComplexEmbedding.IsReal φ } := by
    refine ⟨fun ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ ↦ Subtype.ext ?_⟩
    let ρ₁ : NonGaloisCubicQ →+* ℝ := hφ₁.embedding
    let ρ₂ : NonGaloisCubicQ →+* ℝ := hφ₂.embedding
    set t : NonGaloisCubicQ := AdjoinRoot.root nonGaloisCubicPoly
    have hr₁ : (ρ₁ t) ^ 3 - ρ₁ t - 2 = 0 := by
      have hm := congrArg ρ₁ nonGaloisCubicRoot_eq
      simpa only [t, map_sub, map_pow, map_ofNat, map_zero] using hm
    have hr₂ : (ρ₂ t) ^ 3 - ρ₂ t - 2 = 0 := by
      have hm := congrArg ρ₂ nonGaloisCubicRoot_eq
      simpa only [t, map_sub, map_pow, map_ofNat, map_zero] using hm
    have hρ_eq : ρ₁ t = ρ₂ t := real_cubic_root_unique hr₁ hr₂
    have hφ_t : φ₁ t = φ₂ t := by
      have hc₁ : ((ρ₁ t : ℝ) : ℂ) = φ₁ t := ComplexEmbedding.IsReal.coe_embedding_apply hφ₁ t
      have hc₂ : ((ρ₂ t : ℝ) : ℂ) = φ₂ t := ComplexEmbedding.IsReal.coe_embedding_apply hφ₂ t
      rw [← hc₁, ← hc₂, hρ_eq]
    have halg : φ₁.toRatAlgHom = φ₂.toRatAlgHom := by
      refine AdjoinRoot.algHom_ext ?_
      exact hφ_t
    exact RingHom.ext fun x ↦ AlgHom.congr_fun halg x
  have hr1_le : InfinitePlace.nrRealPlaces NonGaloisCubicQ ≤ 1 := by
    rw [← InfinitePlace.card_real_embeddings]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hdeg : Module.finrank ℚ NonGaloisCubicQ = 3 :=
    (AdjoinRoot.powerBasis nonGaloisCubicPoly_irreducible.ne_zero).finrank.trans
      nonGaloisCubicPoly_natDegree
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank NonGaloisCubicQ
  rw [hdeg] at hsum
  have hr1 : InfinitePlace.nrRealPlaces NonGaloisCubicQ = 1 := by omega
  have hr2 : InfinitePlace.nrComplexPlaces NonGaloisCubicQ = 1 := by omega
  refine ⟨hr1, hr2, fun hN ↦ ?_⟩
  have hcard1 : Fintype.card { φ : NonGaloisCubicQ →+* ℂ // ComplexEmbedding.IsReal φ } = 1 :=
    (InfinitePlace.card_real_embeddings NonGaloisCubicQ).trans hr1
  have hpos_card : 0 < Fintype.card { φ : NonGaloisCubicQ →+* ℂ // ComplexEmbedding.IsReal φ } := by
    rw [hcard1]; exact Nat.one_pos
  obtain ⟨⟨φ_r, hφ_r⟩⟩ := Fintype.card_pos_iff.mp hpos_card
  let ρ : NonGaloisCubicQ →+* ℝ := hφ_r.embedding
  set t : NonGaloisCubicQ := AdjoinRoot.root nonGaloisCubicPoly
  have haev_t : Polynomial.aeval t nonGaloisCubicPoly = 0 := by
    change Polynomial.eval₂ (algebraMap ℚ NonGaloisCubicQ) t nonGaloisCubicPoly = 0
    exact AdjoinRoot.eval₂_root nonGaloisCubicPoly
  have hmin : nonGaloisCubicPoly = minpoly ℚ t :=
    minpoly.eq_of_irreducible_of_monic nonGaloisCubicPoly_irreducible haev_t
      nonGaloisCubicPoly_monic
  have hsp_min := hN.splits t
  rw [← hmin] at hsp_min
  have hsp_R : (nonGaloisCubicPoly.map (algebraMap ℚ ℝ)).Splits := by
    have hmap := hsp_min.map ρ
    rw [Polynomial.map_map] at hmap
    have hcomp : ρ.comp (@algebraMap ℚ NonGaloisCubicQ _ _ _) = algebraMap ℚ ℝ :=
      Subsingleton.elim _ _
    rwa [hcomp] at hmap
  set f_R : ℝ[X] := nonGaloisCubicPoly.map (algebraMap ℚ ℝ)
  have hf_R_deg : f_R.natDegree = 3 :=
    (nonGaloisCubicPoly_monic.natDegree_map (algebraMap ℚ ℝ)).trans nonGaloisCubicPoly_natDegree
  have hf_R_ne0 : f_R ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hf_R_deg; omega
  have hnodup : f_R.roots.Nodup :=
    Polynomial.nodup_roots (nonGaloisCubicPoly_irreducible.separable.map)
  have hcard_roots : f_R.roots.toFinset.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp_R.natDegree_eq_card_roots, hf_R_deg]
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < f_R.roots.toFinset.card)
  have hev : ∀ x ∈ f_R.roots.toFinset, x ^ 3 - x - 2 = 0 := by
    intro x hx
    have hmem : x ∈ f_R.roots := Multiset.mem_toFinset.mp hx
    have hr := (Polynomial.mem_roots hf_R_ne0).mp hmem
    rw [Polynomial.IsRoot.def] at hr
    dsimp [f_R, nonGaloisCubicPoly] at hr
    rw [Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, map_ofNat] at hr
    exact hr
  exact hne (real_cubic_root_unique (hev x₁ hx₁) (hev x₂ hx₂))

/-- Base-changed point `P = (0, 0) ∈ curve37a1(ℚ[t]/(t³ - t - 2))`. -/
def cremona37a1NonGaloisCubicPt : (curve37a1.baseChange NonGaloisCubicQ).toAffine.Point :=
  baseChangePointHom NonGaloisCubicQ curve37a1 point37a1

/-- **Explicit Non-Galois Mixed-Signature Witness on Cremona `37a1` Over `ℚ[t]/(t³ - t - 2)`**:
Over the non-Galois `S₃`-cubic number field `NonGaloisCubicQ = ℚ[t]/(t³ - t - 2)` (`¬ Normal ℚ`)
of mixed signature `(r₁, r₂) = (1, 1)`, the point `(0, 0)` on `37a1` yields simultaneous 4-tuple
algebraic independence of `![realPeriod 37a1, complexPeriod 37a1, π, Reg_{37a1/K}]` and
transcendence over `ℚ` of the Dokchitser–Dokchitser Strong-BSD archimedean factor
`(realPeriod 37a1)¹ · (complexPeriod 37a1)¹ · Reg_{37a1/K} / √|discr(K)|`. -/
theorem cremona37a1_nonGaloisCubic_mixedSignature_periods_and_dokchitserBsd_transcendental :
    InfinitePlace.nrRealPlaces NonGaloisCubicQ = 1 ∧
      InfinitePlace.nrComplexPlaces NonGaloisCubicQ = 1 ∧
      ¬ Normal ℚ NonGaloisCubicQ ∧
      AlgebraicIndependent ℚ
        ![realPeriod curve37a1, complexPeriod curve37a1, Real.pi,
          numberFieldBsdRegulator (curve37a1.baseChange NonGaloisCubicQ)
            ![cremona37a1NonGaloisCubicPt]] ∧
      Transcendental ℚ
        (dokchitserArchimedeanBsdFactor (curve37a1.baseChange NonGaloisCubicQ)
          ![cremona37a1NonGaloisCubicPt]) := by
  let _ : Fact (Nat.Prime 37) := ⟨curve37a1_prime37⟩
  obtain ⟨hr1, hr2, hnotN⟩ := nonGaloisCubic_signature_and_not_normal
  have hP_inf : ¬ IsOfFinAddOrder cremona37a1NonGaloisCubicPt := by
    intro hfin
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    refine point37a1_not_isOfFinAddOrder (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
    apply baseChangePointHom_injective NonGaloisCubicQ curve37a1
    rw [map_nsmul, ← cremona37a1NonGaloisCubicPt, hn0, map_zero]
  have hlin : LinearIndependent ℤ (![cremona37a1NonGaloisCubicPt] :
      Fin 1 → (curve37a1.baseChange NonGaloisCubicQ).toAffine.Point) :=
    linearIndependent_fin_one_of_not_isOfFinAddOrder_nf hP_inf
  exact ⟨hr1, hr2, hnotN,
    algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator
      curve37a1 37 curve37a1_multiplicativeReduction_at_37 NonGaloisCubicQ Nat.one_pos hlin,
    transcendental_dokchitserArchimedeanBsdFactor
      curve37a1 37 curve37a1_multiplicativeReduction_at_37 NonGaloisCubicQ Nat.one_pos hlin⟩

end Cremona37a1MultiSignatureWitnesses

end TruthMines.NumberFieldBsdRegulatorAndPeriods

end
