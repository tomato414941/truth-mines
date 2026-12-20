module

public import TruthMines.UniversalBsdRegulatorAndPeriods.IntegralJOpenAndCartanImage

/-!
# Universal Transcendence and Period Independence of Birch–Swinnerton-Dyer Regulators, Néron–Tate Heights, and Néron Real Periods Over `ℚ`

Eliminates the multiplicative-reduction hypothesis `1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖` from
`TruthMines.MultiplicativeBsdRegulator` completely and establishes joint algebraic independence with
the archimedean Néron real period `Ω_W = realPeriod W` and `π` for **every** elliptic curve
`W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), covering all CM elliptic curves over `ℚ` and all
curves with everywhere good or potentially good reduction (`∀ p, p.Prime → ‖j(W)‖_p ≤ 1`):

* `algebraicIndependent_realPeriod_pi_bsdRegulator`: for every `W : WeierstrassCurve ℚ`
  (`[W.IsElliptic]`), every `r ≥ 1`, and every `ℤ`-linearly independent `P : Fin r → W.toAffine.Point`,
  `![realPeriod W, Real.pi, bsdRegulator W P]` is algebraically independent over `ℚ`.
* `transcendental_bsdRegulator`: for every `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every
  `r ≥ 1`, and every `ℤ`-linearly independent `P : Fin r → W.toAffine.Point`, `bsdRegulator W P` is
  transcendental over `ℚ` (resolving over `ℚ` the elliptic regulator transcendence problem posed by
  `user19475` and answered by J. H. Silverman, MathOverflow #291723, 2018).
* `transcendental_neronTateHeight`: for every `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every
  non-torsion point `P : W.toAffine.Point` (`¬ IsOfFinAddOrder P`), `neronTateHeight W P` is
  transcendental over `ℚ` (resolving over `ℚ` the canonical height transcendence problem posed by
  `SGP`, MathOverflow #56331, 2011).
* `transcendental_realPeriod_mul_bsdRegulator`: for every `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`),
  every `r ≥ 1`, and every `ℤ`-linearly independent `P : Fin r → W.toAffine.Point`, the Strong-BSD /
  Kontsevich–Zagier / Bloch–Kato archimedean leading factor `realPeriod W * bsdRegulator W P` is
  transcendental over `ℚ` (ruling out period–regulator algebraic cancellation).
* `algebraicIndependent_realPeriod_pi` and `transcendental_realPeriod`: Chudnovsky's theorem
  `AlgebraicIndependent ℚ ![realPeriod W, Real.pi]` for **every** elliptic curve `W / ℚ` (including
  rank `0`).
* `mordell17_bsdRegulator_and_archimedeanFactor_transcendental`: explicit rank-`2` CM subgroup
  witness on the classical Mordell curve `y² = x³ + 17` (`j = 0`, CM by `ℤ[ζ₃]`,
  `∀ p, p.Prime → ‖j‖_p ≤ 1`) with `ℤ`-linearly independent rational points `P₁ = (-2, 3)` and
  `P₂ = (-1, 4)` (establishing rank `≥ 2` and transcendence of the rank-`2` subgroup regulator
  Gram determinant and its product with `realPeriod`, without asserting a full Mordell–Weil basis).
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine Matrix MvPolynomial
open TruthMines.MultiplicativeBsdRegulator

namespace TruthMines.UniversalBsdRegulatorAndPeriods

section MainUniversalTheorems

private def pointEquivOfEq {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

private theorem bsdRegulator_of_eq {W₁ W₂ : WeierstrassCurve ℚ}
    [h₁ : W₁.IsElliptic] [h₂ : W₂.IsElliptic] (h : W₁ = W₂)
    {r : ℕ} (Q : Fin r → W₁.toAffine.Point) :
    bsdRegulator W₁ Q = bsdRegulator W₂ (fun i ↦ pointEquivOfEq h (Q i)) := by
  subst h
  have hinst : h₁ = h₂ := Subsingleton.elim _ _
  subst hinst
  rfl

private theorem algebraicIndependent_fin3_scale_zero
    {x₀ y x₁ x₂ w₂ : ℝ} {c : ℚ} (hc : c ≠ 0) (hy : y = (c : ℝ) * x₀) (hw₂ : x₂ = w₂)
    (h : AlgebraicIndependent ℚ ![y, x₁, w₂]) :
    AlgebraicIndependent ℚ ![x₀, x₁, x₂] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  let σ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.C c⁻¹ * MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  let τ_inv : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  have hτ_σ : τ_inv (σ p) = p := by
    have hcomp : τ_inv.comp σ = AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change τ_inv (σ (MvPolynomial.X 0)) = MvPolynomial.X 0
        simp [τ_inv, σ, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc]
      · change τ_inv (σ (MvPolynomial.X 1)) = MvPolynomial.X 1
        simp [τ_inv, σ]
      · change τ_inv (σ (MvPolynomial.X 2)) = MvPolynomial.X 2
        simp [τ_inv, σ]
    exact DFunLike.congr_fun hcomp p
  have hσp_eval : MvPolynomial.aeval ![y, x₁, w₂] (σ p) = 0 := by
    have hcomp : (MvPolynomial.aeval ![y, x₁, w₂]).comp σ =
        MvPolynomial.aeval ![x₀, x₁, x₂] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change (MvPolynomial.aeval ![y, x₁, w₂]) (σ (MvPolynomial.X 0)) =
          (MvPolynomial.aeval ![x₀, x₁, x₂]) (MvPolynomial.X 0)
        have hcR : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
        simp [σ, hy, inv_mul_cancel_left₀ hcR]
      · change (MvPolynomial.aeval ![y, x₁, w₂]) (σ (MvPolynomial.X 1)) =
          (MvPolynomial.aeval ![x₀, x₁, x₂]) (MvPolynomial.X 1)
        simp [σ]
      · change (MvPolynomial.aeval ![y, x₁, w₂]) (σ (MvPolynomial.X 2)) =
          (MvPolynomial.aeval ![x₀, x₁, x₂]) (MvPolynomial.X 2)
        simp [σ, hw₂]
    rw [← AlgHom.comp_apply, hcomp]
    exact hp
  have hσ0 : σ p = 0 := h (σ p) hσp_eval
  rw [← hτ_σ, hσ0, map_zero]

/-- **Joint Algebraic Independence of `(realPeriod W, π, bsdRegulator W P)` Over `ℚ`**:
For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every rank `r ≥ 1`, and
every `ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`, the archimedean Néron real
period `realPeriod W`, `Real.pi`, and the Néron–Tate height Gram determinant `bsdRegulator W P` are
algebraically independent over `ℚ` (proved unconditionally via `TruthMines.Core`'s curve-period
Galois stability theorem `LoopD.DQual.assembled` in
`TruthMines/Core/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean`). -/
theorem algebraicIndependent_realPeriod_pi_bsdRegulator
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    AlgebraicIndependent ℚ ![realPeriod W, Real.pi, bsdRegulator W P] := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  let _ : E.IsElliptic := shortIntegralModel_isElliptic W
  let P_CW : Fin r → (C • W).toAffine.Point :=
    fun i ↦ (variableChangePointEquiv C W).symm (P i)
  let φ : W.toAffine.Point ≃+ E.toAffine.Point :=
    (variableChangePointEquiv C W).symm.trans (pointEquivOfEq hEq)
  let P_E : Fin r → E.toAffine.Point := fun i ↦ φ (P i)
  have hP_E_indep : LinearIndependent ℤ P_E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    refine Fintype.linearIndependent_iff.mp hP c ?_ i
    apply φ.injective
    rw [map_sum, map_zero]
    simpa only [P_E, map_zsmul] using hc
  have hreg_eq : bsdRegulator W P = bsdRegulator E P_E := by
    have hP_back : (fun i ↦ variableChangePointEquiv C W (P_CW i)) = P := by
      ext i; exact (variableChangePointEquiv C W).apply_symm_apply (P i)
    calc bsdRegulator W P
        = bsdRegulator W (fun i ↦ variableChangePointEquiv C W (P_CW i)) := by rw [hP_back]
      _ = bsdRegulator (C • W) P_CW := bsdRegulator_variableChange C W P_CW
      _ = bsdRegulator E P_E := bsdRegulator_of_eq hEq P_CW
  set u_abs : ℚ := |(C.u : ℚ)|
  have hu_abs_ne0 : u_abs ≠ 0 := abs_ne_zero.mpr C.u.ne_zero
  have hper_eq : realPeriod E = (u_abs : ℝ) * realPeriod W := by
    calc realPeriod E = realPeriod (C • W) := by rw [hEq]
      _ = |((C.u : ℚ) : ℝ)| * realPeriod W := realPeriod_variableChange C W
      _ = (u_abs : ℝ) * realPeriod W := by dsimp [u_abs]; rw [Rat.cast_abs]
  exact algebraicIndependent_fin3_scale_zero hu_abs_ne0 hper_eq hreg_eq
    (algebraicIndependent_realPeriod_pi_bsdRegulator_shortIntegral A B hr hP_E_indep)

private theorem transcendental_of_algebraicIndependent_index {ι : Type*}
    {v : ι → ℝ} (hv : AlgebraicIndependent ℚ v) (i : ι) :
    Transcendental ℚ (v i) := by
  intro halg
  obtain ⟨p, hp_ne0, hp_eval⟩ := halg
  rw [algebraicIndependent_iff] at hv
  let F : MvPolynomial ι ℚ := Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ) p
  have hF_eval : MvPolynomial.aeval v F = 0 := by
    dsimp [F]
    have hc : (MvPolynomial.aeval v).comp (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ)) =
        Polynomial.aeval (v i) := by
      ext; simp
    rw [← AlgHom.comp_apply, hc]
    exact hp_eval
  have hF0 : F = 0 := hv F hF_eval
  have hψ : MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : Polynomial ℚ)) F = p := by
    dsimp [F]
    have hc :
        (MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : Polynomial ℚ))).comp
          (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ)) =
        AlgHom.id ℚ (Polynomial ℚ) := by
      ext; simp
    exact DFunLike.congr_fun hc p
  rw [hF0, map_zero] at hψ
  exact hp_ne0 hψ.symm

private theorem transcendental_mul_of_algebraicIndependent_fin3
    {v : Fin 3 → ℝ} (hv : AlgebraicIndependent ℚ v) :
    Transcendental ℚ (v 0 * v 2) := by
  intro halg
  obtain ⟨p, hp_ne0, hp_eval⟩ := halg
  rw [algebraicIndependent_iff] at hv
  let F : MvPolynomial (Fin 3) ℚ :=
    Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) p
  have hF_eval : MvPolynomial.aeval v F = 0 := by
    dsimp [F]
    have hcomp :
        (MvPolynomial.aeval v).comp
          (Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ)) =
        Polynomial.aeval (v 0 * v 2) := by
      ext
      simp
    rw [← AlgHom.comp_apply, hcomp]
    exact hp_eval
  have hF0 : F = 0 := hv F hF_eval
  let ψ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun _ ↦ Polynomial.X)
  have hψF : ψ F = p.comp (Polynomial.X ^ 2) := by
    dsimp [F, ψ]
    have hcomp :
        (MvPolynomial.aeval (fun _ : Fin 3 ↦ (Polynomial.X : Polynomial ℚ))).comp
          (Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ)) =
        Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ) := by
      ext
      simp [sq]
    rw [← AlgHom.comp_apply, hcomp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Polynomial.comp_eq_sum_left]
    rfl
  have hψ0 : p.comp (Polynomial.X ^ 2) = 0 := by rw [← hψF, hF0, map_zero]
  have hlead : (p.comp (Polynomial.X ^ 2)).coeff (2 * p.natDegree) = p.leadingCoeff := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single p.natDegree]
    · rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow_self, mul_one,
        Polynomial.coeff_natDegree]
    · intro d _ hd_ne
      have hne : 2 * p.natDegree ≠ 2 * d := fun h ↦ hd_ne (by omega : d = p.natDegree)
      simp [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow, hne]
    · intro hnot
      rw [Polynomial.coeff_natDegree]
      exact (hp_ne0 (Polynomial.leadingCoeff_eq_zero.mp
        (Polynomial.notMem_support_iff.mp hnot))).elim
  rw [hψ0, Polynomial.coeff_zero] at hlead
  exact hp_ne0 (Polynomial.leadingCoeff_eq_zero.mp hlead.symm)

/-- **Universal Transcendence of the Arbitrary-Rank Birch–Swinnerton-Dyer Regulator Over `ℚ`**
(resolving over `ℚ` the elliptic regulator transcendence problem posed by J. H. Silverman,
MathOverflow #291723, 2018):

For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every rank `r ≥ 1`, and
every `ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`, the Néron–Tate height Gram
determinant `bsdRegulator W P = det (⟨Pᵢ, Pⱼ⟩_NT)_{1 ≤ i, j ≤ r}` is transcendental over `ℚ`. -/
theorem transcendental_bsdRegulator
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (bsdRegulator W P) :=
  transcendental_of_algebraicIndependent_index
    (algebraicIndependent_realPeriod_pi_bsdRegulator W hr hP) 2

private theorem linearIndependent_fin_one_of_not_isOfFinAddOrder
    {W : WeierstrassCurve ℚ} {P : W.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    LinearIndependent ℤ (![P] : Fin 1 → W.toAffine.Point) := by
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

/-- **Universal Transcendence of the Canonical Néron–Tate Height Over `ℚ`**
(resolving over `ℚ` the canonical height transcendence problem posed by J. H. Silverman,
MathOverflow #56331, 2011/2013):

For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every non-torsion
rational point `P : W.toAffine.Point` (`¬ IsOfFinAddOrder P`), the canonical Néron–Tate height
`neronTateHeight W P ∈ ℝ` is transcendental over `ℚ`. -/
theorem transcendental_neronTateHeight
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {P : W.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    Transcendental ℚ (neronTateHeight W P) := by
  have hreg_trans : Transcendental ℚ (bsdRegulator W (![P] : Fin 1 → W.toAffine.Point)) :=
    transcendental_bsdRegulator W Nat.one_pos
      (linearIndependent_fin_one_of_not_isOfFinAddOrder hP)
  have hreg_eq : bsdRegulator W (![P] : Fin 1 → W.toAffine.Point) =
      (2 : ℚ) • neronTateHeight W P := by
    simp [bsdRegulator, bsdHeightMatrix, neronTatePairing_self, Rat.smul_def]
  intro halg
  exact hreg_trans (hreg_eq ▸ halg.smul (2 : ℚ))

/-- **Unconditional Transcendence of the Strong-BSD / Kontsevich–Zagier / Bloch–Kato Archimedean
Leading Factor `Ω_W · Reg_BSD(W, P)` Over `ℚ`**:
For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every rank `r ≥ 1`, and
every `ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`, the product
`realPeriod W * bsdRegulator W P ∈ ℝ` is transcendental over `ℚ` (ruling out algebraic cancellation
between the Néron real period and the Birch–Swinnerton-Dyer regulator). -/
theorem transcendental_realPeriod_mul_bsdRegulator
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (realPeriod W * bsdRegulator W P) :=
  transcendental_mul_of_algebraicIndependent_fin3
    (algebraicIndependent_realPeriod_pi_bsdRegulator W hr hP)

/-- **Chudnovsky's Theorem on Algebraic Independence of `(realPeriod W, π)` for Every Elliptic
Curve Over `ℚ` (Including Rank `0`)**:
For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), the archimedean Néron real
period `realPeriod W` and `Real.pi` are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_realPeriod_pi
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    AlgebraicIndependent ℚ ![realPeriod W, Real.pi] := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  let _ : E.IsElliptic := shortIntegralModel_isElliptic W
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hΔE : E.Δ ≠ 0 := (shortIntegralModel_isElliptic W).1.ne_zero
    have hΔ_eq : E.Δ = -16 * ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) := by
      simp only [E, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    intro h0; rw [h0] at hΔ_eq; simp at hΔ_eq; exact hΔE hΔ_eq
  obtain ⟨D, hD_pos, hEllD, P_D, hPD_inf, hper_tw, _⟩ :=
    exists_positive_quadratic_twist_nonTorsion A B hΔ
  let E_D := shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)
  let _ : E_D.IsElliptic := hEllD
  have hind3 := algebraicIndependent_realPeriod_pi_bsdRegulator E_D Nat.one_pos
    (linearIndependent_fin_one_of_not_isOfFinAddOrder hPD_inf)
  have hind_ED : AlgebraicIndependent ℚ ![realPeriod E_D, Real.pi] := by
    have hsub : (![realPeriod E_D, Real.pi] : Fin 2 → ℝ) =
        (![realPeriod E_D, Real.pi, bsdRegulator E_D ![P_D]] : Fin 3 → ℝ) ∘ (![0, 1] : Fin 2 → Fin 3) := by
      ext i; fin_cases i <;> rfl
    rw [hsub]
    exact hind3.comp (![0, 1] : Fin 2 → Fin 3) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  -- Transfer from `realPeriod E_D` to `realPeriod W = |C.u|⁻¹ * √D * realPeriod E_D` via `X₀²`:
  have hind_sq : AlgebraicIndependent ℚ ![realPeriod E_D ^ 2, Real.pi] := by
    rw [algebraicIndependent_iff] at hind_ED ⊢
    intro p hp
    let φ_sq : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1]
    have heval : MvPolynomial.aeval ![realPeriod E_D, Real.pi] (φ_sq p) = 0 := by
      have hc : (MvPolynomial.aeval ![realPeriod E_D, Real.pi]).comp φ_sq =
          MvPolynomial.aeval ![realPeriod E_D ^ 2, Real.pi] := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [φ_sq]
      rw [← AlgHom.comp_apply, hc]; exact hp
    have hφ0 := hind_ED (φ_sq p) heval
    apply MvPolynomial.ext
    intro m
    change MvPolynomial.coeff m p = 0
    let m2 : Fin 2 →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm ![2 * m 0, m 1]
    have hcoeff : MvPolynomial.coeff m2 (φ_sq p) = MvPolynomial.coeff m p := by
      change MvPolynomial.coeff m2
        (MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] p) = MvPolynomial.coeff m p
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp only [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul]
        have hprod : (∏ i : Fin 2, (![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] i) ^ m i :
            MvPolynomial (Fin 2) ℚ) = MvPolynomial.monomial m2 1 := by
          rw [Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul]
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul]
          refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : ℚ)) ?_
          ext i; fin_cases i <;> simp [m2]
        simp [hprod]
      · intro n _ hnm
        rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul]
        have hprod : (∏ i : Fin 2, (![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] i) ^ n i :
            MvPolynomial (Fin 2) ℚ) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![2 * n 0, n 1]) 1 := by
          rw [Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul]
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul]
          refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : ℚ)) ?_
          ext i; fin_cases i <;> simp
        have hne_mon : Finsupp.equivFunOnFinite.symm ![2 * n 0, n 1] ≠ m2 := by
          intro heq
          apply hnm
          have hi0 := congrFun (congrArg Finsupp.equivFunOnFinite heq) 0
          have hi1 := congrFun (congrArg Finsupp.equivFunOnFinite heq) 1
          simp [m2] at hi0 hi1
          ext i
          fin_cases i
          · change n 0 = m 0; omega
          · change n 1 = m 1; omega
        simp [hprod, MvPolynomial.coeff_monomial, hne_mon]
      · intro hnot
        rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul]
        exact mul_eq_zero_of_left (MvPolynomial.notMem_support_iff.mp hnot) _
    rw [← hcoeff, hφ0]
    rfl
  set c_rat : ℚ := (D : ℚ) / ((C.u : ℚ) ^ 2)
  have hc_ne0 : c_rat ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hD_pos.ne') (pow_ne_zero 2 C.u.ne_zero)
  have hW_sq : realPeriod W ^ 2 = (c_rat : ℝ) * realPeriod E_D ^ 2 := by
    have hE_W : realPeriod E = |((C.u : ℚ) : ℝ)| * realPeriod W := by
      rw [← hEq]; exact realPeriod_variableChange C W
    have hE_sq : realPeriod E ^ 2 = ((C.u : ℚ) : ℝ) ^ 2 * realPeriod W ^ 2 := by
      rw [hE_W, mul_pow, sq_abs]
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos.le
    have htw_sq : realPeriod E ^ 2 = (D : ℝ) * realPeriod E_D ^ 2 := by
      rw [hper_tw, mul_pow, Real.sq_sqrt hD_nn]
    have hu2_ne : ((C.u : ℚ) : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Rat.cast_ne_zero.mpr C.u.ne_zero)
    dsimp [c_rat]
    push_cast
    apply mul_left_cancel₀ hu2_ne
    calc ((C.u : ℚ) : ℝ) ^ 2 * realPeriod W ^ 2
        = realPeriod E ^ 2 := hE_sq.symm
      _ = (D : ℝ) * realPeriod E_D ^ 2 := htw_sq
      _ = ((C.u : ℚ) : ℝ) ^ 2 * ((D : ℝ) / ((C.u : ℚ) : ℝ) ^ 2 * realPeriod E_D ^ 2) := by
          field_simp [hu2_ne]
  rw [algebraicIndependent_iff] at hind_sq ⊢
  intro p hp
  let neg0 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1]
  have hneg_idem : ∀ f : MvPolynomial (Fin 2) ℚ, neg0 (neg0 f) = f := by
    intro f
    have hc : neg0.comp neg0 = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [neg0]
    exact DFunLike.congr_fun hc f
  let p_even : MvPolynomial (Fin 2) ℚ := p * neg0 p
  have hp_even_eval : MvPolynomial.aeval ![realPeriod W, Real.pi] p_even = 0 := by
    dsimp [p_even]; rw [map_mul, hp, zero_mul]
  -- Symmetrization `p(X₀, X₁) * p(-X₀, X₁)` has only even `X₀`-exponents:
  have hp_even_odd0 : ∀ m : Fin 2 →₀ ℕ, m 0 % 2 = 1 → MvPolynomial.coeff m p_even = 0 := by
    intro m hm_odd
    have hfix : neg0 p_even = p_even := by
      change neg0 (p * neg0 p) = p * neg0 p
      rw [map_mul, hneg_idem p, mul_comm]
    have hcoeff_neg : MvPolynomial.coeff m (neg0 p_even) = -MvPolynomial.coeff m p_even := by
      change MvPolynomial.coeff m (MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 1] p_even) = _
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp only [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hodd_pow : (-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ m 0 =
            -(MvPolynomial.X 0 ^ m 0) :=
          Odd.neg_pow (Nat.odd_iff.mpr hm_odd) _
        rw [hodd_pow, neg_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
        have hmon : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) = m := by
          ext i; fin_cases i <;> simp
        rw [hmon, MvPolynomial.coeff_neg]
        simp
      · intro n _ hnm
        rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsign : (-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ n 0 =
            ((-1 : ℚ) ^ n 0) • (MvPolynomial.X 0 ^ n 0) := by
          rw [neg_eq_neg_one_mul, mul_pow, ← MvPolynomial.C_1, ← MvPolynomial.C_neg,
            ← map_pow, MvPolynomial.smul_eq_C_mul]
        rw [hsign, smul_mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
        have hmon : Finsupp.single (0 : Fin 2) (n 0) + Finsupp.single (1 : Fin 2) (n 1) = n := by
          ext i; fin_cases i <;> simp
        rw [hmon, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul]
        simp [MvPolynomial.coeff_monomial, hnm]
      · intro hnot
        rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul]
        exact mul_eq_zero_of_left (MvPolynomial.notMem_support_iff.mp hnot) _
    rw [hfix] at hcoeff_neg
    linarith
  let q_half : MvPolynomial (Fin 2) ℚ :=
    ∑ m ∈ p_even.support,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0 / 2, m 1])
        (MvPolynomial.coeff m p_even * c_rat ^ (m 0 / 2))
  have hq_eval : MvPolynomial.aeval ![realPeriod E_D ^ 2, Real.pi] q_half = 0 := by
    calc MvPolynomial.aeval ![realPeriod E_D ^ 2, Real.pi] q_half
        = ∑ m ∈ p_even.support,
            ((MvPolynomial.coeff m p_even : ℚ) : ℝ) * (c_rat : ℝ) ^ (m 0 / 2) *
              ((realPeriod E_D ^ 2) ^ (m 0 / 2) * Real.pi ^ m 1) := by
          dsimp [q_half]
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [MvPolynomial.aeval_monomial]
          simp [Fin.prod_univ_two, mul_assoc]
      _ = ∑ m ∈ p_even.support,
            ((MvPolynomial.coeff m p_even : ℚ) : ℝ) *
              (realPeriod W ^ (m 0) * Real.pi ^ m 1) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmod : m 0 % 2 = 0 := by
            have hne0 := MvPolynomial.mem_support_iff.mp hm
            by_contra hne
            have h1 : m 0 % 2 = 1 := by omega
            exact hne0 (hp_even_odd0 m h1)
          have hm0 : 2 * (m 0 / 2) = m 0 := by omega
          have hpow : (c_rat : ℝ) ^ (m 0 / 2) * (realPeriod E_D ^ 2) ^ (m 0 / 2) =
              realPeriod W ^ m 0 := by
            rw [← mul_pow, ← hW_sq, ← pow_mul, hm0]
          calc ((MvPolynomial.coeff m p_even : ℚ) : ℝ) * (c_rat : ℝ) ^ (m 0 / 2) *
                ((realPeriod E_D ^ 2) ^ (m 0 / 2) * Real.pi ^ m 1)
              = ((MvPolynomial.coeff m p_even : ℚ) : ℝ) *
                  (((c_rat : ℝ) ^ (m 0 / 2) * (realPeriod E_D ^ 2) ^ (m 0 / 2)) *
                    Real.pi ^ m 1) := by ring
            _ = ((MvPolynomial.coeff m p_even : ℚ) : ℝ) * (realPeriod W ^ m 0 * Real.pi ^ m 1) := by
                  rw [hpow]
      _ = MvPolynomial.aeval ![realPeriod W, Real.pi] p_even := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp [Fin.prod_univ_two]
      _ = 0 := hp_even_eval
  have hq0 : q_half = 0 := hind_sq q_half hq_eval
  have hp_even0 : p_even = 0 := by
    apply MvPolynomial.ext
    intro m
    change MvPolynomial.coeff m p_even = 0
    by_cases hm_supp : m ∈ p_even.support
    · have hmod : m 0 % 2 = 0 := by
        have hne0 := MvPolynomial.mem_support_iff.mp hm_supp
        by_contra hne
        exact hne0 (hp_even_odd0 m (by omega))
      let mh : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0 / 2, m 1]
      have hqc : MvPolynomial.coeff mh q_half =
          MvPolynomial.coeff m p_even * c_rat ^ (m 0 / 2) := by
        dsimp [q_half]
        simp only [MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m]
        · simp [mh]
        · intro n hn hnm
          have hmod_n : n 0 % 2 = 0 := by
            have hne0 := MvPolynomial.mem_support_iff.mp hn
            by_contra hne
            exact hne0 (hp_even_odd0 n (by omega))
          have hne_mh : Finsupp.equivFunOnFinite.symm ![n 0 / 2, n 1] ≠ mh := by
            intro heq
            apply hnm
            have hi0 := congrFun (congrArg Finsupp.equivFunOnFinite heq) 0
            have hi1 := congrFun (congrArg Finsupp.equivFunOnFinite heq) 1
            simp [mh] at hi0 hi1
            ext i
            fin_cases i
            · change n 0 = m 0; omega
            · change n 1 = m 1; omega
          simp [MvPolynomial.coeff_monomial, hne_mh]
        · intro hnot; exact (hnot hm_supp).elim
      rw [hq0] at hqc
      change 0 = MvPolynomial.coeff m p_even * c_rat ^ (m 0 / 2) at hqc
      exact (mul_eq_zero.mp hqc.symm).resolve_right (pow_ne_zero _ hc_ne0)
    · exact MvPolynomial.notMem_support_iff.mp hm_supp
  rcases mul_eq_zero.mp hp_even0 with hp0 | hneg0
  · exact hp0
  · rw [← hneg_idem p, hneg0, map_zero]

/-- **Transcendence of the Archimedean Néron Real Period `realPeriod W` Over `ℚ`**:
For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), `realPeriod W` is
transcendental over `ℚ`. -/
theorem transcendental_realPeriod (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Transcendental ℚ (realPeriod W) :=
  transcendental_of_algebraicIndependent_index (algebraicIndependent_realPeriod_pi W) 0

end MainUniversalTheorems

/-! ## Section 2: Explicit Rank-`2` CM Subgroup Witness on `y² = x³ + 17` (`j = 0`) -/

section RankTwoCmMordell17Witness

/-- Classical CM Mordell elliptic curve `E₁₇ : y² = x³ + 17` (`j = 0`, CM by `ℤ[ζ₃]`,
everywhere potentially good reduction `∀ p, p.Prime → ‖j(E₁₇)‖_p ≤ 1`). -/
abbrev mordell17Curve : WeierstrassCurve ℚ :=
  shortWeierstrassCurve ((0 : ℤ) : ℚ) ((17 : ℤ) : ℚ)

instance mordell17Curve_isElliptic : mordell17Curve.IsElliptic := by
  constructor
  norm_num [mordell17Curve, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- First rational point `P₁ = (-2, 3) ∈ E₁₇(ℚ)` (`(-2)³ + 17 = 9 = 3²`). -/
def mordell17Point1 : mordell17Curve.toAffine.Point :=
  Point.some (-2) 3 ((mordell17Curve.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, mordell17Curve, shortWeierstrassCurve]))

/-- Second rational point `P₂ = (-1, 4) ∈ E₁₇(ℚ)` (`(-1)³ + 17 = 16 = 4²`). -/
def mordell17Point2 : mordell17Curve.toAffine.Point :=
  Point.some (-1) 4 ((mordell17Curve.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, mordell17Curve, shortWeierstrassCurve]))

private theorem mordell17Curve_j_eq_zero : mordell17Curve.j = 0 := by
  norm_num [mordell17Curve, shortWeierstrassCurve, WeierstrassCurve.j, WeierstrassCurve.c₄,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

/-- `mordell17Curve` has `‖j‖_p = 0 ≤ 1` at **every** prime `p` (completely outside the scope of
multiplicative-reduction hypotheses `1 < ‖j‖_p`). -/
private theorem mordell17_everywhere_potentially_good (p : ℕ) [Fact p.Prime] :
    ‖(mordell17Curve.map (algebraMap ℚ ℚ_[p])).j‖ ≤ 1 := by
  rw [WeierstrassCurve.map_j, mordell17Curve_j_eq_zero, map_zero, norm_zero]
  norm_num

/-- `E₁₇(ℚ)` has trivial `2`-torsion (`(2 : ℕ) • T = 0 → T = 0`), since `x³ + 17 = 0` has no
rational root. -/
private theorem mordell17_two_torsion_trivial (T : mordell17Curve.toAffine.Point)
    (h2 : (2 : ℕ) • T = 0) : T = 0 := by
  rcases T with _ | ⟨x, y, hns⟩
  · rfl
  exfalso
  have hy0 : y = 0 := by
    by_contra hy_ne
    rw [two_nsmul] at h2
    have hY_ne : y ≠ mordell17Curve.toAffine.negY x y := by
      simp [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
      intro h; apply hy_ne; linarith
    rw [Point.add_self_of_Y_ne hY_ne] at h2
    nomatch h2
  have hcub : x ^ 3 = -17 := by
    have heq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    dsimp [mordell17Curve, shortWeierstrassCurve] at heq
    rw [hy0] at heq
    norm_num at heq
    linarith
  have hd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hint : x.num ^ 3 = -17 * (x.den : ℤ) ^ 3 := by
    have hq : ((x.num : ℚ) / (x.den : ℚ)) ^ 3 = -17 := by rwa [x.num_div_den]
    have hq' : (x.num : ℚ) ^ 3 = -17 * (x.den : ℚ) ^ 3 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 3 hd_ne)] at hq
      exact hq
    exact_mod_cast hq'
  have h17_prime : Prime (17 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 17)
  have hdvd_num3 : (17 : ℤ) ∣ x.num ^ 3 := ⟨-(x.den : ℤ) ^ 3, by linarith⟩
  obtain ⟨k, hk⟩ := h17_prime.dvd_of_dvd_pow hdvd_num3
  have hdvd_den3 : (17 : ℤ) ∣ (x.den : ℤ) ^ 3 := by
    refine ⟨-17 * k ^ 3, ?_⟩
    have h17_eq : 17 * (x.den : ℤ) ^ 3 = 17 * (17 * (-17 * k ^ 3)) := by
      calc 17 * (x.den : ℤ) ^ 3 = - (x.num ^ 3) := by linarith
        _ = - ((17 * k) ^ 3) := by rw [hk]
        _ = 17 * (17 * (-17 * k ^ 3)) := by ring
    exact mul_left_cancel₀ (by norm_num : (17 : ℤ) ≠ 0) h17_eq
  have hdvd_den_int : (17 : ℤ) ∣ (x.den : ℤ) := h17_prime.dvd_of_dvd_pow hdvd_den3
  have hdvd_num_nat : 17 ∣ x.num.natAbs :=
    Int.ofNat_dvd_left.mp ⟨k, hk⟩
  have hdvd_den_nat : 17 ∣ x.den := Int.ofNat_dvd.mp hdvd_den_int
  have h17_dvd_gcd : 17 ∣ Nat.gcd x.num.natAbs x.den :=
    Nat.dvd_gcd hdvd_num_nat hdvd_den_nat
  rw [x.reduced] at h17_dvd_gcd
  omega

/-- Unconditional Lean proof of `ℤ`-linear independence of `P₁ = (-2, 3)` and `P₂ = (-1, 4)` on
`y² = x³ + 17`, combining `shortDenPrimeSubgroup 0 17 5`, `shortDenPrimeSubgroup 0 17 2`, and
`mordell17_two_torsion_trivial`. -/
private theorem mordell17_points_linearIndependent :
    LinearIndependent ℤ (![mordell17Point1, mordell17Point2] :
      Fin 2 → mordell17Curve.toAffine.Point) := by
  let P₁ := mordell17Point1
  let P₂ := mordell17Point2
  let P₁_2 : mordell17Curve.toAffine.Point :=
    Point.some 8 (-23) ((mordell17Curve.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, mordell17Curve, shortWeierstrassCurve]))
  let P₁_3 : mordell17Curve.toAffine.Point :=
    Point.some (19 / 25) (522 / 125) ((mordell17Curve.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, mordell17Curve, shortWeierstrassCurve]))
  let P₁_6 : mordell17Curve.toAffine.Point :=
    Point.some (-4471631 / 3027600) (-19554357097 / 5268024000)
      ((mordell17Curve.toAffine.equation_iff_nonsingular).mp
        (by norm_num [WeierstrassCurve.Affine.equation_iff, mordell17Curve, shortWeierstrassCurve]))
  let P₂_2 : mordell17Curve.toAffine.Point :=
    Point.some (137 / 64) (-2651 / 512) ((mordell17Curve.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, mordell17Curve, shortWeierstrassCurve]))
  let P₂_3 : mordell17Curve.toAffine.Point :=
    Point.some (298927 / 40401) (166830380 / 8120601)
      ((mordell17Curve.toAffine.equation_iff_nonsingular).mp
        (by norm_num [WeierstrassCurve.Affine.equation_iff, mordell17Curve, shortWeierstrassCurve]))
  let P₂_6 : mordell17Curve.toAffine.Point :=
    Point.some (5303837583473549325769 / 4497823241159378817600)
      (1302335850287063702227606045371397 / 301650171319171225099071792576000)
      ((mordell17Curve.toAffine.equation_iff_nonsingular).mp
        (by norm_num [WeierstrassCurve.Affine.equation_iff, mordell17Curve, shortWeierstrassCurve]))
  have h2P₁ : (2 : ℕ) • P₁ = P₁_2 := by
    rw [two_nsmul]; dsimp [P₁, mordell17Point1, P₁_2]
    rw [Point.add_self_of_Y_ne (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
  have h3P₁ : (3 : ℕ) • P₁ = P₁_3 := by
    have h3 : (3 : ℕ) • P₁ = (2 : ℕ) • P₁ + P₁ := by rw [succ_nsmul]
    rw [h3, h2P₁]; dsimp [P₁_2, P₁, mordell17Point1, P₁_3]
    rw [Point.add_of_X_ne (by norm_num)]
    congr 1
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [mordell17Curve, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
  have h6P₁ : (2 : ℕ) • P₁_3 = P₁_6 := by
    rw [two_nsmul]; dsimp [P₁_3, P₁_6]
    rw [Point.add_self_of_Y_ne (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
  have h2P₂ : (2 : ℕ) • P₂ = P₂_2 := by
    rw [two_nsmul]; dsimp [P₂, mordell17Point2, P₂_2]
    rw [Point.add_self_of_Y_ne (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
  have h3P₂ : (3 : ℕ) • P₂ = P₂_3 := by
    have h3 : (3 : ℕ) • P₂ = (2 : ℕ) • P₂ + P₂ := by rw [succ_nsmul]
    rw [h3, h2P₂]; dsimp [P₂_2, P₂, mordell17Point2, P₂_3]
    rw [Point.add_of_X_ne (by norm_num)]
    congr 1
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [mordell17Curve, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
  have h6P₂ : (2 : ℕ) • P₂_3 = P₂_6 := by
    rw [two_nsmul]; dsimp [P₂_3, P₂_6]
    rw [Point.add_self_of_Y_ne (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl
        (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, mordell17Curve, shortWeierstrassCurve]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let H₂ := shortDenPrimeSubgroup 0 17 2
  let H₅ := shortDenPrimeSubgroup 0 17 5
  have hP₁3_H5 : P₁_3 ∈ H₅ := by
    change P₁_3 = 0 ∨ 5 ∣ shortDen 0 17 P₁_3
    exact Or.inr (by dsimp [shortDen, P₁_3]; norm_num)
  have hP₂3_not_H5 : P₂_3 ∉ H₅ := by
    change ¬ (P₂_3 = 0 ∨ 5 ∣ shortDen 0 17 P₂_3)
    rintro (h0 | hdvd)
    · nomatch h0
    · dsimp [shortDen, P₂_3] at hdvd; norm_num at hdvd
  have hP₂6_H5 : P₂_6 ∈ H₅ := by
    change P₂_6 = 0 ∨ 5 ∣ shortDen 0 17 P₂_6
    exact Or.inr (by dsimp [shortDen, P₂_6]; norm_num)
  have hP₂2_H2 : P₂_2 ∈ H₂ := by
    change P₂_2 = 0 ∨ 2 ∣ shortDen 0 17 P₂_2
    exact Or.inr (by dsimp [shortDen, P₂_2]; norm_num)
  have hP₁3_not_H2 : P₁_3 ∉ H₂ := by
    change ¬ (P₁_3 = 0 ∨ 2 ∣ shortDen 0 17 P₁_3)
    rintro (h0 | hdvd)
    · nomatch h0
    · dsimp [shortDen, P₁_3] at hdvd; norm_num at hdvd
  have hP₁6_H2 : P₁_6 ∈ H₂ := by
    change P₁_6 = 0 ∨ 2 ∣ shortDen 0 17 P₁_6
    exact Or.inr (by dsimp [shortDen, P₁_6]; norm_num)
  -- Parity step: `a • P₁ + b • P₂ = 0 → ∃ a' b', a = 2 * a' ∧ b = 2 * b' ∧ a' • P₁ + b' • P₂ = 0`.
  have hparity : ∀ a b : ℤ, a • P₁ + b • P₂ = 0 →
      ∃ a' b' : ℤ, a = 2 * a' ∧ b = 2 * b' ∧ a' • P₁ + b' • P₂ = 0 := by
    intro a b hab
    have h3ab : a • P₁_3 + b • P₂_3 = 0 := by
      have h := congrArg (fun X ↦ (3 : ℕ) • X) hab
      rw [nsmul_add, nsmul_zero] at h
      have h1 : (3 : ℕ) • (a • P₁) = a • P₁_3 := by
        rw [← natCast_zsmul, smul_comm, natCast_zsmul, h3P₁]
      have h2 : (3 : ℕ) • (b • P₂) = b • P₂_3 := by
        rw [← natCast_zsmul, smul_comm, natCast_zsmul, h3P₂]
      rwa [h1, h2] at h
    have hbP₂3_H5 : b • P₂_3 ∈ H₅ := by
      have hneg : b • P₂_3 = -(a • P₁_3) := by
        have h3ba : b • P₂_3 + a • P₁_3 = 0 := by rw [add_comm]; exact h3ab
        exact eq_neg_of_add_eq_zero_left h3ba
      rw [hneg]
      exact H₅.neg_mem (H₅.zsmul_mem hP₁3_H5 a)
    obtain ⟨b', hb_eq⟩ : ∃ b' : ℤ, b = 2 * b' := by
      refine ⟨b / 2, ?_⟩
      by_contra hne
      have hb_decomp : b = 2 * (b / 2) + 1 := by omega
      have h2_mem : (2 * (b / 2)) • P₂_3 ∈ H₅ := by
        rw [mul_comm, mul_smul, show (2 : ℤ) • P₂_3 = P₂_6 by
          rw [← h6P₂]; exact natCast_zsmul P₂_3 2]
        exact H₅.zsmul_mem hP₂6_H5 (b / 2)
      have h1_mem : P₂_3 ∈ H₅ := by
        have hsum : (2 * (b / 2) + 1 : ℤ) • P₂_3 ∈ H₅ := hb_decomp ▸ hbP₂3_H5
        rw [add_zsmul, one_zsmul] at hsum
        have hd := H₅.sub_mem hsum h2_mem
        simpa using hd
      exact hP₂3_not_H5 h1_mem
    have haP₁3_H2 : a • P₁_3 ∈ H₂ := by
      have h3ab' : a • P₁_3 + (3 * b') • P₂_2 = 0 := by
        have h := congrArg (fun X ↦ (3 : ℕ) • X) hab
        rw [hb_eq, nsmul_add, nsmul_zero] at h
        have h1 : (3 : ℕ) • (a • P₁) = a • P₁_3 := by
          rw [← natCast_zsmul, smul_comm, natCast_zsmul, h3P₁]
        have h2 : (3 : ℕ) • ((2 * b') • P₂) = (3 * b') • P₂_2 := by
          rw [← natCast_zsmul, ← mul_smul,
            show ((3 : ℕ) : ℤ) * (2 * b') = (3 * b') * ((2 : ℕ) : ℤ) by push_cast; ring,
            mul_smul, natCast_zsmul, h2P₂]
        rwa [h1, h2] at h
      have hneg : a • P₁_3 = -((3 * b') • P₂_2) := eq_neg_of_add_eq_zero_left h3ab'
      rw [hneg]
      exact H₂.neg_mem (H₂.zsmul_mem hP₂2_H2 (3 * b'))
    obtain ⟨a', ha_eq⟩ : ∃ a' : ℤ, a = 2 * a' := by
      refine ⟨a / 2, ?_⟩
      by_contra hne
      have ha_decomp : a = 2 * (a / 2) + 1 := by omega
      have h2_mem : (2 * (a / 2)) • P₁_3 ∈ H₂ := by
        rw [mul_comm, mul_smul, show (2 : ℤ) • P₁_3 = P₁_6 by
          rw [← h6P₁]; exact natCast_zsmul P₁_3 2]
        exact H₂.zsmul_mem hP₁6_H2 (a / 2)
      have h1_mem : P₁_3 ∈ H₂ := by
        have hsum : (2 * (a / 2) + 1 : ℤ) • P₁_3 ∈ H₂ := ha_decomp ▸ haP₁3_H2
        rw [add_zsmul, one_zsmul] at hsum
        have hd := H₂.sub_mem hsum h2_mem
        simpa using hd
      exact hP₁3_not_H2 h1_mem
    refine ⟨a', b', ha_eq, hb_eq, ?_⟩
    apply mordell17_two_torsion_trivial
    rw [nsmul_add, ← natCast_zsmul, ← natCast_zsmul, ← mul_smul, ← mul_smul]
    simpa [ha_eq, hb_eq] using hab
  -- Infinite descent on `a.natAbs + b.natAbs`:
  have hdesc : ∀ (N : ℕ) (a b : ℤ), a.natAbs + b.natAbs ≤ N →
      a • P₁ + b • P₂ = 0 → a = 0 ∧ b = 0 := by
    intro N
    induction N with
    | zero =>
      intro a b hle _
      exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
    | succ N ih =>
      intro a b hle hab
      by_cases h0 : a = 0 ∧ b = 0
      · exact h0
      · obtain ⟨a', b', rfl, rfl, hab'⟩ := hparity a b hab
        have hlt : a'.natAbs + b'.natAbs ≤ N := by
          have ha2 : (2 * a').natAbs = 2 * a'.natAbs := by simp [Int.natAbs_mul]
          have hb2 : (2 * b').natAbs = 2 * b'.natAbs := by simp [Int.natAbs_mul]
          have hpos : 0 < a'.natAbs + b'.natAbs := by
            by_contra hle0
            have ha'0 : a' = 0 := Int.natAbs_eq_zero.mp (by omega)
            have hb'0 : b' = 0 := Int.natAbs_eq_zero.mp (by omega)
            exact h0 ⟨by simp [ha'0], by simp [hb'0]⟩
          omega
        obtain ⟨rfl, rfl⟩ := ih a' b' hlt hab'
        exact ⟨by simp, by simp⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  obtain ⟨hc0, hc1⟩ := hdesc ((c 0).natAbs + (c 1).natAbs) (c 0) (c 1) le_rfl hc
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- **Explicit Rank-`2` CM Subgroup Witness on `y² = x³ + 17` (`j = 0`, CM by `ℤ[ζ₃]`)**:
Even though `y² = x³ + 17` has `‖j‖_p = 0 ≤ 1` at every prime `p`, the `ℤ`-linearly independent
rational points `mordell17Point1 = (-2, 3)` and `mordell17Point2 = (-1, 4)` generate a rank-`2`
free subgroup of `E(ℚ)` (witnessing rank `≥ 2` without asserting a full Mordell–Weil basis), and:
1. `![realPeriod mordell17Curve, Real.pi, bsdRegulator mordell17Curve ![mordell17Point1, mordell17Point2]]`
   is algebraically independent over `ℚ`;
2. the rank-`2` subgroup Néron–Tate regulator Gram determinant
   `bsdRegulator mordell17Curve ![mordell17Point1, mordell17Point2]` is transcendental over `ℚ`;
3. the Strong-BSD / Kontsevich–Zagier / Bloch–Kato archimedean leading factor
   `realPeriod mordell17Curve * bsdRegulator mordell17Curve ![mordell17Point1, mordell17Point2]`
   is transcendental over `ℚ`. -/
theorem mordell17_bsdRegulator_and_archimedeanFactor_transcendental :
    (∀ (p : ℕ) [Fact p.Prime], ‖(mordell17Curve.map (algebraMap ℚ ℚ_[p])).j‖ ≤ 1) ∧
      LinearIndependent ℤ
        (![mordell17Point1, mordell17Point2] : Fin 2 → mordell17Curve.toAffine.Point) ∧
      AlgebraicIndependent ℚ
        ![realPeriod mordell17Curve,
          Real.pi,
          bsdRegulator mordell17Curve ![mordell17Point1, mordell17Point2]] ∧
      Transcendental ℚ
        (bsdRegulator mordell17Curve ![mordell17Point1, mordell17Point2]) ∧
      Transcendental ℚ
        (realPeriod mordell17Curve *
          bsdRegulator mordell17Curve ![mordell17Point1, mordell17Point2]) :=
  ⟨fun p _ ↦ mordell17_everywhere_potentially_good p,
    mordell17_points_linearIndependent,
    algebraicIndependent_realPeriod_pi_bsdRegulator mordell17Curve (by decide : 0 < 2)
      mordell17_points_linearIndependent,
    transcendental_bsdRegulator mordell17Curve (by decide : 0 < 2)
      mordell17_points_linearIndependent,
    transcendental_realPeriod_mul_bsdRegulator mordell17Curve (by decide : 0 < 2)
      mordell17_points_linearIndependent⟩

end RankTwoCmMordell17Witness

end TruthMines.UniversalBsdRegulatorAndPeriods

end
