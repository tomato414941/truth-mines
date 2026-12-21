module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
public import Mathlib.Data.ZMod.Basic
public import TruthMines.Core.InformationTheory.Quantum.LiebConcavity
public import TruthMines.Core.InformationTheory.Quantum.Stinespring

/-!
# Positive-Definite Umegaki Quantum Relative Entropy: Joint Convexity and Klein's Inequality

Finite-dimensional formalization of **Umegaki quantum relative entropy** for
positive-definite operators, towards Target 2 (*Lieb concavity & strong subadditivity of von
Neumann entropy*) of the approved `quantum-many-body-info` Core track. This module proves the
positive-definite theory (joint convexity, partial-trace monotonicity, and Klein's
inequality); the extension to arbitrary positive-semidefinite states, general CPTP
data processing, and Lieb–Ruskai strong subadditivity remain future work built on this
positive-definite core:
- Functional-calculus bridges for `CFC.log` and `Real.negMulLog` under isometric conjugation
  (`cfc_conj_isometry`, `vonNeumannEntropy_conjIsometry`), Kronecker identity embeddings
  (`cfc_kronecker_one_right`, `cfc_one_kronecker_left`), and norm continuity of
  `vonNeumannEntropy` (`continuousOn_cfc_negMulLog`);
- Positive-definite Umegaki relative entropy
  `posDefRelativeEntropy A B = Re Tr(A (CFC.log A - CFC.log B))`, its `h → 0⁺` power-difference
  limit from `LiebConcavity.lieb_concavity_trace_mul`, **Joint Convexity**
  (`posDefRelativeEntropy_convex`), discrete sign-shift Weyl–Heisenberg unitary twirling,
  **Partial-Trace Monotonicity** (`posDefRelativeEntropy_partialTraceRight_le`,
  `posDefRelativeEntropy_partialTraceLeft_le`), and **Klein's Inequality**
  (`posDefRelativeEntropy_nonneg_of_trace_eq`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
open Filter Topology

namespace TruthMines.Core.InformationTheory.Quantum

/-! ## Functional-calculus bridges for `CFC.log`, isometries, and `vonNeumannEntropy` -/

section FunctionalCalculusBridges

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α]

omit [DecidableEq ι] in
/-- Every quantum state `ρ : DensityMatrix ι` forces the index type `ι` to be nonempty
(since `Tr(ρ) = 1 ≠ 0`). -/
theorem DensityMatrix.nonempty (ρ : DensityMatrix ι) : Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  have htr : ρ.mat.trace = 0 := by simp [Matrix.trace]
  exact one_ne_zero (ρ.trace_one.symm.trans htr)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem conjTranspose_kronecker (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    (X ⊗ₖ Y)ᴴ = Xᴴ ⊗ₖ Yᴴ := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [Matrix.conjTranspose_apply]

private def isometryNonUnitalStarAlgHom (V : Matrix α ι ℂ) (hV : Vᴴ * V = 1) :
    Matrix ι ι ℂ →⋆ₙₐ[ℝ] Matrix α α ℂ where
  toFun X := V * X * Vᴴ
  map_smul' r X := by simp [Matrix.mul_smul, Matrix.smul_mul]
  map_zero' := by simp
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_mul' X Y := by
    calc V * (X * Y) * Vᴴ = V * X * (Vᴴ * V) * Y * Vᴴ := by
          rw [hV]; simp only [Matrix.mul_assoc, one_mul]
      _ = (V * X * Vᴴ) * (V * Y * Vᴴ) := by simp only [Matrix.mul_assoc]
  map_star' X := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Isometric conjugation `X ↦ V X Vᴴ` (`Vᴴ * V = 1`) commutes with `cfc f` for every
`f : ℝ → ℝ` satisfying `f 0 = 0`. -/
theorem cfc_conj_isometry (V : Matrix α ι ℂ) (hV : Vᴴ * V = 1)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (V * H * Vᴴ) = V * cfc f H * Vᴴ := by
  let φ := isometryNonUnitalStarAlgHom V hV
  have hcont_φ : Continuous φ := by
    change Continuous (fun X : Matrix ι ι ℂ => V * X * Vᴴ)
    refine continuous_matrix fun a₁ a₂ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuous_finsetSum _ fun i₂ _ => ?_
    refine (continuous_finsetSum _ fun i₁ _ => ?_).mul continuous_const
    exact continuous_const.mul ((continuous_apply i₂).comp (continuous_apply i₁))
  have hcont_f : ContinuousOn f (quasispectrum ℝ H) := by
    rw [quasispectrum_eq_spectrum_union_zero ℝ H, continuousOn_iff_continuous_domRestrict]
    fun_prop
  have hcont_f' : ContinuousOn f (quasispectrum ℝ (φ H)) := by
    rw [quasispectrum_eq_spectrum_union_zero ℝ (φ H), continuousOn_iff_continuous_domRestrict]
    fun_prop
  have hφH : IsSelfAdjoint (φ H) := by
    change (V * H * Vᴴ)ᴴ = V * H * Vᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH.eq, Matrix.mul_assoc]
  rw [← cfcₙ_eq_cfc (a := H) hcont_f hf0]
  change cfc f (φ H) = φ (cfcₙ f H)
  rw [← cfcₙ_eq_cfc (a := φ H) hcont_f' hf0]
  exact (NonUnitalStarAlgHomClass.map_cfcₙ (S := ℝ) φ f H hcont_f hf0 hcont_φ
    hH.isSelfAdjoint hφH).symm

/-- Isometric conjugation `X ↦ V X Vᴴ` (`Vᴴ * V = 1`) commutes with `CFC.log` on Hermitian
matrices (using `Real.log 0 = 0`). -/
theorem cfc_log_conj_isometry (V : Matrix α ι ℂ) (hV : Vᴴ * V = 1)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    CFC.log (V * H * Vᴴ) = V * CFC.log H * Vᴴ :=
  cfc_conj_isometry V hV hH Real.log_zero

/-- Unitary conjugation commutes with `cfc f` for every `f : ℝ → ℝ` on Hermitian matrices. -/
theorem cfc_conj_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f (U * H * Uᴴ) = U * cfc f H * Uᴴ := by
  let ψ : Matrix ι ι ℂ →⋆ₐ[ℝ] Matrix ι ι ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) ⟨U, hU⟩).toStarAlgHom.restrictScalars ℝ
  have hcont : ContinuousOn f (spectrum ℝ H) := by
    rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  have hcont_ψ : Continuous ψ := by
    change Continuous (fun M : Matrix ι ι ℂ => U * M * Uᴴ)
    fun_prop
  have hψH : IsSelfAdjoint (ψ H) := by
    change (U * H * Uᴴ)ᴴ = U * H * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH.eq, Matrix.mul_assoc]
  simpa [ψ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
    (StarAlgHomClass.map_cfc (S := ℝ) ψ f H hcont hcont_ψ hH.isSelfAdjoint hψH).symm

/-- `cfc f` on a real diagonal matrix applies `f` entrywise along the diagonal. -/
theorem cfc_diagonal_real (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i => (d i : ℂ))) =
      Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
  by_cases hι : Nonempty ι
  · let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (d i : ℂ))
    have hD : D.IsHermitian := by
      ext i j
      by_cases h : i = j
      · subst h; simp [D]
      · simp [D, Matrix.diagonal, h, Ne.symm h]
    have hmem : ∀ i : ι, d i ∈ spectrum ℝ D := by
      intro i
      rw [spectrum.mem_iff]
      change ¬IsUnit (algebraMap ℝ (Matrix ι ι ℂ) (d i) - D)
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdiag : algebraMap ℝ (Matrix ι ι ℂ) (d i) - D =
          Matrix.diagonal (fun j => ((d i - d j : ℝ) : ℂ)) := by
        ext r s
        by_cases hrs : r = s
        · subst hrs; simp [D, Algebra.algebraMap_eq_smul_one]
        · simp [D, Matrix.diagonal, hrs, Algebra.algebraMap_eq_smul_one]
      rw [hdiag, Matrix.det_diagonal]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
      exact not_isUnit_zero
    let φ : C(spectrum ℝ D, ℝ) →⋆ₐ[ℝ] Matrix ι ι ℂ :=
      { toFun := fun g => Matrix.diagonal (fun i => ((g ⟨d i, hmem i⟩ : ℝ) : ℂ))
        map_zero' := by ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
        map_one' := by simp [Matrix.diagonal_one]
        map_mul' := fun g₁ g₂ => by simp [Matrix.diagonal_mul_diagonal]
        map_add' := fun g₁ g₂ => by simp [Matrix.diagonal_add]
        commutes' := fun r => by
          ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h, Algebra.algebraMap_eq_smul_one]
        map_star' := fun g => by
          ext i j
          by_cases h : i = j
          · subst h; simp
          · simp [Matrix.diagonal, h, Ne.symm h] }
    have hcont_φ : Continuous φ := by
      change Continuous (fun g : C(spectrum ℝ D, ℝ) =>
        Matrix.diagonal (fun i => ((g ⟨d i, hmem i⟩ : ℝ) : ℂ)))
      refine continuous_matrix fun i j => ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        exact Complex.continuous_ofReal.comp
          (continuous_eval_const (⟨d i, hmem i⟩ : spectrum ℝ D))
      · simp [Matrix.diagonal, hij, continuous_const]
    have hid_φ : φ (.restrict (spectrum ℝ D) (.id ℝ)) = D := rfl
    have hEq := cfcHom_eq_of_continuous_of_map_id hD.isSelfAdjoint φ hcont_φ hid_φ
    change cfc f D = _
    rw [cfc_apply f D hD.isSelfAdjoint (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop),
      hEq]
    rfl
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact Subsingleton.elim _ _

/-- Right tensoring with the identity `H ↦ H ⊗ₖ 1` commutes with `cfc f` on Hermitian matrices. -/
theorem cfc_kronecker_one_right {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f (H ⊗ₖ (1 : Matrix κ κ ℂ)) = cfc f H ⊗ₖ (1 : Matrix κ κ ℂ) := by
  let φ : Matrix ι ι ℂ →⋆ₐ[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
    { toFun := fun X => X ⊗ₖ (1 : Matrix κ κ ℂ)
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun X Y => by rw [← Matrix.mul_kronecker_mul, mul_one]
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun X Y => by ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; simp [add_mul]
      commutes' := fun r => by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul, Matrix.one_apply, Prod.ext_iff]
        by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [hi, hk]
      map_star' := fun X => by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        by_cases hk : k₁ = k₂
        · subst hk; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        · simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hk, Ne.symm hk] }
  have hcont_φ : Continuous φ := by
    change Continuous (fun X : Matrix ι ι ℂ => X ⊗ₖ (1 : Matrix κ κ ℂ))
    refine continuous_matrix fun p q => ?_
    exact (((continuous_apply q.1).comp (continuous_apply p.1)).mul continuous_const)
  have hcont_f : ContinuousOn f (spectrum ℝ H) := by
    rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  have hφH : IsSelfAdjoint (φ H) := by
    change (H ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ = H ⊗ₖ (1 : Matrix κ κ ℂ)
    rw [conjTranspose_kronecker, hH.eq, Matrix.conjTranspose_one]
  exact (StarAlgHomClass.map_cfc (S := ℝ) φ f H hcont_f hcont_φ hH.isSelfAdjoint hφH).symm

/-- Left tensoring with the identity `H ↦ 1 ⊗ₖ H` commutes with `cfc f` on Hermitian matrices. -/
theorem cfc_one_kronecker_left {H : Matrix κ κ ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((1 : Matrix ι ι ℂ) ⊗ₖ H) = (1 : Matrix ι ι ℂ) ⊗ₖ cfc f H := by
  let φ : Matrix κ κ ℂ →⋆ₐ[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
    { toFun := fun Y => (1 : Matrix ι ι ℂ) ⊗ₖ Y
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun X Y => by rw [← Matrix.mul_kronecker_mul, mul_one]
      map_zero' := Matrix.kronecker_zero _
      map_add' := fun X Y => by ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; simp [mul_add]
      commutes' := fun r => by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul, Matrix.one_apply, Prod.ext_iff]
        by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [hi, hk]
      map_star' := fun Y => by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        by_cases hi : i₁ = i₂
        · subst hi; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        · simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hi, Ne.symm hi] }
  have hcont_φ : Continuous φ := by
    change Continuous (fun Y : Matrix κ κ ℂ => (1 : Matrix ι ι ℂ) ⊗ₖ Y)
    refine continuous_matrix fun p q => ?_
    exact (continuous_const.mul ((continuous_apply q.2).comp (continuous_apply p.2)))
  have hcont_f : ContinuousOn f (spectrum ℝ H) := by
    rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  have hφH : IsSelfAdjoint (φ H) := by
    change ((1 : Matrix ι ι ℂ) ⊗ₖ H)ᴴ = (1 : Matrix ι ι ℂ) ⊗ₖ H
    rw [conjTranspose_kronecker, Matrix.conjTranspose_one, hH.eq]
  exact (StarAlgHomClass.map_cfc (S := ℝ) φ f H hcont_f hcont_φ hH.isSelfAdjoint hφH).symm

/-- Functional-calculus representation of von Neumann entropy:
`S(ρ) = Re Tr(cfc Real.negMulLog ρ.mat)`. -/
theorem DensityMatrix.vonNeumannEntropy_eq_trace_cfc_negMulLog (ρ : DensityMatrix ι) :
    ρ.vonNeumannEntropy = (cfc Real.negMulLog ρ.mat).trace.re := by
  rw [ρ.vonNeumannEntropy_eq_sum_negMulLog, ρ.isHermitian.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  let U : Matrix ι ι ℂ := (ρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp ρ.isHermitian.eigenvectorUnitary.2
  have hstar : (star ρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = Uᴴ := rfl
  rw [hstar, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  simp [Function.comp_apply]

/-- For every quantum state `ρ`, `Re Tr(ρ · CFC.log ρ) = -S(ρ)` (using `Real.log 0 = 0`). -/
theorem DensityMatrix.trace_mul_cfc_log_eq_neg_vonNeumannEntropy (ρ : DensityMatrix ι) :
    (ρ.mat * CFC.log ρ.mat).trace.re = -ρ.vonNeumannEntropy := by
  rw [ρ.vonNeumannEntropy_eq_trace_cfc_negMulLog]
  have hEq : ρ.mat * CFC.log ρ.mat = -cfc Real.negMulLog ρ.mat := by
    let h1 := ρ.isHermitian
    let U : Matrix ι ι ℂ := (h1.eigenvectorUnitary : Matrix ι ι ℂ)
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp h1.eigenvectorUnitary.2
    have hspec : ρ.mat = U * Matrix.diagonal (RCLike.ofReal ∘ h1.eigenvalues) * Uᴴ := by
      have hs := h1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      exact hs
    have hlog : CFC.log ρ.mat =
        U * Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ h1.eigenvalues) * Uᴴ := by
      change cfc Real.log ρ.mat = _
      rw [h1.cfc_eq Real.log, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      rfl
    have hneg : cfc Real.negMulLog ρ.mat =
        U * Matrix.diagonal (RCLike.ofReal ∘ Real.negMulLog ∘ h1.eigenvalues) * Uᴴ := by
      rw [h1.cfc_eq Real.negMulLog, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      rfl
    rw [hlog, hneg]
    calc ρ.mat *
            (U * Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ h1.eigenvalues) * Uᴴ)
        = (U * Matrix.diagonal (RCLike.ofReal ∘ h1.eigenvalues) * Uᴴ) *
            (U * Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ h1.eigenvalues) * Uᴴ) :=
            congrArg (· * (U * Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ h1.eigenvalues) * Uᴴ))
              hspec
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ h1.eigenvalues) * (Uᴴ * U) *
            Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ h1.eigenvalues)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ h1.eigenvalues) *
            Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ h1.eigenvalues)) * Uᴴ := by
            rw [hUU, mul_one]
      _ = -(U * Matrix.diagonal (RCLike.ofReal ∘ Real.negMulLog ∘ h1.eigenvalues) *
            Uᴴ) := by
            rw [Matrix.diagonal_mul_diagonal, ← Matrix.neg_mul, ← Matrix.mul_neg]
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, Matrix.neg_apply, Function.comp_apply,
                Real.negMulLog_def]
              change ((h1.eigenvalues i : ℝ) : ℂ) * ((Real.log (h1.eigenvalues i) : ℝ) : ℂ) =
                -((-(h1.eigenvalues i) * Real.log (h1.eigenvalues i) : ℝ) : ℂ)
              push_cast
              ring
            · simp [Matrix.diagonal, hij]
  rw [hEq, Matrix.trace_neg, Complex.neg_re]

/-- Continuity of `H ↦ cfc Real.negMulLog H` on Hermitian matrices. -/
theorem continuousOn_cfc_negMulLog :
    ContinuousOn (fun H : Matrix ι ι ℂ => cfc Real.negMulLog H) {H | IsSelfAdjoint H} := by
  by_cases hι : Nonempty ι
  · have : Nonempty ι := hι
    have hmulLog : Continuous Real.negMulLog := by
      have hEq : Real.negMulLog = fun x : ℝ => -(x * Real.log x) := by
        ext x; simp [Real.negMulLog_def]
      rw [hEq]
      exact Real.continuous_mul_log.neg
    refine ContinuousOn.cfc (s := fun H₀ => Metric.closedBall (0 : ℝ) (‖H₀‖ + 1))
      Real.negMulLog (a := id) (t := {H : Matrix ι ι ℂ | IsSelfAdjoint H})
      (fun H₀ _ => isCompact_closedBall 0 (‖H₀‖ + 1)) continuousOn_id ?_ (fun _ hH => hH)
      (fun _ _ => hmulLog.continuousOn)
    intro H₀ _
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.ball_mem_nhds H₀ zero_lt_one] with H hH z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz_le : ‖z‖ ≤ ‖H‖ := spectrum.norm_le_norm_of_mem hz
    have hH_lt : ‖H‖ < ‖H₀‖ + 1 := by
      have hd : ‖H - H₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hH
      linarith [norm_sub_norm_le H H₀]
    linarith
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hconst : (fun H : Matrix ι ι ℂ => cfc Real.negMulLog H) = fun _ => 0 := by
      ext H i j; exact IsEmpty.elim inferInstance i
    rw [hconst]
    exact continuousOn_const

omit [DecidableEq ι] [DecidableEq α] in
/-- Action of an isometric embedding `V : Matrix α ι ℂ` (`Vᴴ * V = 1`) on a `DensityMatrix`. -/
def DensityMatrix.conjIsometry (ρ : DensityMatrix ι) (V : Matrix α ι ℂ)
    (hV : IsIsometryMatrix V) : DensityMatrix α where
  mat := V * ρ.mat * Vᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same V
  trace_one := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, one_mul, ρ.trace_one]

/-- Von Neumann entropy is invariant under every isometric embedding `V` (`Vᴴ * V = 1`). -/
theorem DensityMatrix.vonNeumannEntropy_conjIsometry (ρ : DensityMatrix ι)
    (V : Matrix α ι ℂ) (hV : IsIsometryMatrix V) :
    (ρ.conjIsometry V hV).vonNeumannEntropy = ρ.vonNeumannEntropy := by
  rw [vonNeumannEntropy_eq_trace_cfc_negMulLog, vonNeumannEntropy_eq_trace_cfc_negMulLog]
  change (cfc Real.negMulLog (V * ρ.mat * Vᴴ)).trace.re = _
  rw [cfc_conj_isometry V hV ρ.isHermitian Real.negMulLog_zero,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, one_mul]

end FunctionalCalculusBridges

/-! ## Positive-definite Umegaki relative entropy, joint convexity, and partial-trace monotonicity -/

section PosDefRelativeEntropyAndTwirling

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Umegaki relative entropy `D(A ‖ B) = Re Tr(A (log A - log B))` on complex matrices. -/
noncomputable def posDefRelativeEntropy (A B : Matrix ι ι ℂ) : ℝ :=
  (A * (CFC.log A - CFC.log B)).trace.re

private theorem cfc_rpow_sub_one_eq {X : Matrix ι ι ℂ} (hX : X.PosDef) (h : ℝ) :
    cfc (fun x : ℝ => h⁻¹ * (x ^ h - 1)) X = h⁻¹ • (X ^ h - (1 : Matrix ι ι ℂ)) := by
  let h1 := hX.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := (h1.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU_r : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp h1.eigenvectorUnitary.2
  have hlhs :
      cfc (fun x : ℝ => h⁻¹ * (x ^ h - 1)) X =
        U * Matrix.diagonal (fun i => ((h⁻¹ * (h1.eigenvalues i ^ h - 1) : ℝ) : ℂ)) * Uᴴ := by
    rw [h1.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  have hrpow :
      X ^ h = U * Matrix.diagonal (fun i => ((h1.eigenvalues i ^ h : ℝ) : ℂ)) * Uᴴ :=
    cfc_rpow_eq_spectral hX.posSemidef h
  have hid : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * Uᴴ := by rw [mul_one, hUU_r]
  rw [hlhs, hrpow]
  conv_rhs => rw [hid]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Complex.real_smul]
  · simp [Matrix.diagonal, hij]

/-- Right-derivative representation of Umegaki relative entropy:
`h⁻¹ (Re Tr A - Re Tr(A^{1-h} B^h)) → D(A ‖ B)` as `h → 0⁺` for positive-definite `A, B`. -/
theorem tendsto_rpow_diff_posDefRelativeEntropy
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun h : ℝ => h⁻¹ * (A.trace.re - ((A ^ (1 - h)) * (B ^ h)).trace.re))
      (𝓝[>] (0 : ℝ)) (𝓝 (posDefRelativeEntropy A B)) := by
  have hlogA : Tendsto (fun h : ℝ => h⁻¹ • (A ^ h - (1 : Matrix ι ι ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (CFC.log A)) := by
    simpa only [cfc_rpow_sub_one_eq hA] using
      CFC.tendsto_cfc_rpow_sub_one_log hA.isStrictlyPositive
  have hlogB : Tendsto (fun h : ℝ => h⁻¹ • (B ^ h - (1 : Matrix ι ι ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (CFC.log B)) := by
    simpa only [cfc_rpow_sub_one_eq hB] using
      CFC.tendsto_cfc_rpow_sub_one_log hB.isStrictlyPositive
  have hA1h : Tendsto (fun h : ℝ => A ^ (1 - h)) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    have hc : Continuous (fun h : ℝ => A ^ (1 - h)) :=
      (continuous_rpow_exp_of_posDef hA).comp (continuous_const.sub continuous_id)
    have h0 : A ^ (1 - (0 : ℝ)) = A := by
      rw [sub_zero, CFC.rpow_one A hA.posSemidef.nonneg]
    have ht : Tendsto (fun h : ℝ => A ^ (1 - h)) (𝓝[>] (0 : ℝ)) (𝓝 (A ^ (1 - (0 : ℝ)))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [h0] at ht
  have hMat :
      Tendsto (fun h : ℝ =>
          (A ^ (1 - h)) * (h⁻¹ • (A ^ h - (1 : Matrix ι ι ℂ)) -
            h⁻¹ • (B ^ h - (1 : Matrix ι ι ℂ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (A * (CFC.log A - CFC.log B))) :=
    hA1h.mul (hlogA.sub hlogB)
  have hTrCont : Continuous (fun M : Matrix ι ι ℂ => M.trace.re) := by
    change Continuous (fun M : Matrix ι ι ℂ => (∑ i : ι, M i i).re)
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_apply i).comp (continuous_apply i)
  have hTr :
      Tendsto (fun h : ℝ =>
          ((A ^ (1 - h)) * (h⁻¹ • (A ^ h - (1 : Matrix ι ι ℂ)) -
            h⁻¹ • (B ^ h - (1 : Matrix ι ι ℂ)))).trace.re)
        (𝓝[>] (0 : ℝ)) (𝓝 (posDefRelativeEntropy A B)) :=
    (hTrCont.tendsto _).comp hMat
  refine hTr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  have hA_split : (A ^ (1 - h)) * (A ^ h) = A := by
    rw [← CFC.rpow_add hA.isUnit, sub_add_cancel, CFC.rpow_one A hA.posSemidef.nonneg]
  have hAlg :
      (A ^ (1 - h)) * (h⁻¹ • (A ^ h - (1 : Matrix ι ι ℂ)) -
          h⁻¹ • (B ^ h - (1 : Matrix ι ι ℂ))) =
        h⁻¹ • (A - (A ^ (1 - h)) * (B ^ h)) := by
    rw [← smul_sub, Matrix.mul_smul, sub_sub_sub_cancel_right, Matrix.mul_sub, hA_split]
  rw [hAlg]
  have hsmul_re : ∀ (r : ℝ) (M : Matrix ι ι ℂ), (r • M).trace.re = r * M.trace.re := by
    intro r M
    have hrc : r • M = ((r : ℝ) : ℂ) • M := by ext i j; simp [Complex.real_smul]
    rw [hrc, Matrix.trace_smul, smul_eq_mul]
    simp [Complex.mul_re]
  rw [hsmul_re, Matrix.trace_sub, Complex.sub_re]

/-- **Joint Convexity of Umegaki Quantum Relative Entropy on Positive-Definite Operators
(Lieb & Ruskai 1973; Lindblad 1974)**:
For positive-definite `A₁, A₂, B₁, B₂ ∈ M_ι(ℂ)` and `t ∈ [0, 1]`,
`D((1 - t) A₁ + t A₂ ‖ (1 - t) B₁ + t B₂) ≤ (1 - t) D(A₁ ‖ B₁) + t D(A₂ ‖ B₂)`. -/
theorem posDefRelativeEntropy_convex
    {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    posDefRelativeEntropy ((1 - t) • A₁ + t • A₂) ((1 - t) • B₁ + t • B₂) ≤
      (1 - t) * posDefRelativeEntropy A₁ B₁ + t * posDefRelativeEntropy A₂ B₂ := by
  let A : Matrix ι ι ℂ := (1 - t) • A₁ + t • A₂
  let B : Matrix ι ι ℂ := (1 - t) • B₁ + t • B₂
  have hA : A.PosDef := posDef_convex_comb hA₁ hA₂ ht0 ht1
  have hB : B.PosDef := posDef_convex_comb hB₁ hB₂ ht0 ht1
  have htL := tendsto_rpow_diff_posDefRelativeEntropy hA hB
  have htR :
      Tendsto (fun h : ℝ =>
          (1 - t) * (h⁻¹ * (A₁.trace.re - ((A₁ ^ (1 - h)) * (B₁ ^ h)).trace.re)) +
            t * (h⁻¹ * (A₂.trace.re - ((A₂ ^ (1 - h)) * (B₂ ^ h)).trace.re)))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((1 - t) * posDefRelativeEntropy A₁ B₁ + t * posDefRelativeEntropy A₂ B₂)) :=
    ((tendsto_rpow_diff_posDefRelativeEntropy hA₁ hB₁).const_mul (1 - t)).add
      ((tendsto_rpow_diff_posDefRelativeEntropy hA₂ hB₂).const_mul t)
  refine le_of_tendsto_of_tendsto htL htR ?_
  have hwin : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h ∧ h < 1 :=
    (nhdsGT_basis (0 : ℝ)).mem_of_mem zero_lt_one
  filter_upwards [hwin] with h ⟨hh0, hh1⟩
  have hlieb := lieb_concavity_trace_mul
    hA₁.posSemidef.nonneg hA₂.posSemidef.nonneg hB₁.posSemidef.nonneg hB₂.posSemidef.nonneg
    (p := 1 - h) (t := t) (by linarith) (by linarith) ht0 ht1
  have hexp : 1 - (1 - h) = h := by ring
  rw [hexp] at hlieb
  have htrA : A.trace.re = (1 - t) * A₁.trace.re + t * A₂.trace.re := by
    have hsm : ∀ (r : ℝ) (M : Matrix ι ι ℂ), (r • M).trace.re = r * M.trace.re := by
      intro r M
      have hrc : r • M = ((r : ℝ) : ℂ) • M := by ext i j; simp [Complex.real_smul]
      rw [hrc, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re]
    dsimp [A]
    rw [Matrix.trace_add, Complex.add_re, hsm, hsm]
  have hsub :
      A.trace.re - ((A ^ (1 - h)) * (B ^ h)).trace.re ≤
        (1 - t) * (A₁.trace.re - ((A₁ ^ (1 - h)) * (B₁ ^ h)).trace.re) +
          t * (A₂.trace.re - ((A₂ ^ (1 - h)) * (B₂ ^ h)).trace.re) := by
    dsimp [A, B] at htrA ⊢
    linarith
  have hinv_pos : 0 ≤ h⁻¹ := inv_nonneg.mpr hh0.le
  calc h⁻¹ * (A.trace.re - ((A ^ (1 - h)) * (B ^ h)).trace.re)
      ≤ h⁻¹ * ((1 - t) * (A₁.trace.re - ((A₁ ^ (1 - h)) * (B₁ ^ h)).trace.re) +
          t * (A₂.trace.re - ((A₂ ^ (1 - h)) * (B₂ ^ h)).trace.re)) :=
        mul_le_mul_of_nonneg_left hsub hinv_pos
    _ = (1 - t) * (h⁻¹ * (A₁.trace.re - ((A₁ ^ (1 - h)) * (B₁ ^ h)).trace.re)) +
          t * (h⁻¹ * (A₂.trace.re - ((A₂ ^ (1 - h)) * (B₂ ^ h)).trace.re)) := by ring

/-- Finite uniform-average Jensen inequality for `posDefRelativeEntropy`. -/
theorem posDefRelativeEntropy_uniform_sum_le
    {γ : Type*} [Fintype γ] [Nonempty γ]
    {A B : γ → Matrix ι ι ℂ}
    (hA : ∀ g : γ, (A g).PosDef) (hB : ∀ g : γ, (B g).PosDef) :
    posDefRelativeEntropy
        ((Fintype.card γ : ℝ)⁻¹ • ∑ g : γ, A g)
        ((Fintype.card γ : ℝ)⁻¹ • ∑ g : γ, B g) ≤
      (Fintype.card γ : ℝ)⁻¹ * ∑ g : γ, posDefRelativeEntropy (A g) (B g) := by
  classical
  suffices hfin : ∀ (s : Finset γ), s.Nonempty →
      ((s.card : ℝ)⁻¹ • ∑ g ∈ s, A g).PosDef ∧
      ((s.card : ℝ)⁻¹ • ∑ g ∈ s, B g).PosDef ∧
      posDefRelativeEntropy
          ((s.card : ℝ)⁻¹ • ∑ g ∈ s, A g)
          ((s.card : ℝ)⁻¹ • ∑ g ∈ s, B g) ≤
        (s.card : ℝ)⁻¹ * ∑ g ∈ s, posDefRelativeEntropy (A g) (B g) by
    exact (hfin Finset.univ Finset.univ_nonempty).2.2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro hne
    exact (Finset.not_nonempty_empty hne).elim
  | @insert g₀ s hg₀ ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨hAs, hBs, hDs⟩ := ih hs
      let n : ℝ := s.card
      have hn_pos : 0 < n := Nat.cast_pos.mpr hs.card_pos
      have hn1_pos : 0 < n + 1 := by linarith
      let t : ℝ := (n + 1)⁻¹
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := by
        dsimp [t]
        exact inv_le_one_of_one_le₀ (by linarith)
      have h1t : 1 - t = n * (n + 1)⁻¹ := by
        dsimp [t]
        field_simp
        ring
      have hcard : ((insert g₀ s).card : ℝ) = n + 1 := by
        rw [Finset.card_insert_of_notMem hg₀]
        push_cast [n]
        ring
      have hcomb : ∀ F : γ → Matrix ι ι ℂ,
          ((insert g₀ s).card : ℝ)⁻¹ • ∑ g ∈ insert g₀ s, F g =
            (1 - t) • ((s.card : ℝ)⁻¹ • ∑ g ∈ s, F g) + t • F g₀ := by
        intro F
        rw [Finset.sum_insert hg₀, hcard, h1t, smul_smul]
        have hmul_n : n * (n + 1)⁻¹ * (s.card : ℝ)⁻¹ = t := by
          dsimp [t, n]
          field_simp [hn_pos.ne', hn1_pos.ne']
        rw [hmul_n]
        change t • (F g₀ + ∑ g ∈ s, F g) = t • ∑ g ∈ s, F g + t • F g₀
        rw [smul_add, add_comm]
      rw [hcomb A, hcomb B]
      refine ⟨posDef_convex_comb hAs (hA g₀) ht0 ht1,
        posDef_convex_comb hBs (hB g₀) ht0 ht1, ?_⟩
      have hstep1 := posDefRelativeEntropy_convex hAs (hA g₀) hBs (hB g₀) ht0 ht1
      have hstep2 :
          (1 - t) * posDefRelativeEntropy
              ((s.card : ℝ)⁻¹ • ∑ g ∈ s, A g) ((s.card : ℝ)⁻¹ • ∑ g ∈ s, B g) ≤
            (1 - t) * ((s.card : ℝ)⁻¹ * ∑ g ∈ s, posDefRelativeEntropy (A g) (B g)) :=
        mul_le_mul_of_nonneg_left hDs (sub_nonneg.mpr ht1)
      have hstep3 :
          (1 - t) * ((s.card : ℝ)⁻¹ * ∑ g ∈ s, posDefRelativeEntropy (A g) (B g)) +
              t * posDefRelativeEntropy (A g₀) (B g₀) =
            ((insert g₀ s).card : ℝ)⁻¹ *
              ∑ g ∈ insert g₀ s, posDefRelativeEntropy (A g) (B g) := by
        rw [Finset.sum_insert hg₀, hcard, h1t]
        dsimp [t, n]
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp [hA g₀, hB g₀]

/-- Unitary invariance of `posDefRelativeEntropy`. -/
theorem posDefRelativeEntropy_conj_unitary
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    posDefRelativeEntropy (U * A * Uᴴ) (U * B * Uᴴ) = posDefRelativeEntropy A B := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  unfold posDefRelativeEntropy
  rw [cfc_log_conj_isometry U hUU hA, cfc_log_conj_isometry U hUU hB,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hmul :
      (U * A * Uᴴ) * (U * (CFC.log A - CFC.log B) * Uᴴ) =
        U * (A * (CFC.log A - CFC.log B)) * Uᴴ := by
    calc U * A * Uᴴ * (U * (CFC.log A - CFC.log B) * Uᴴ)
        = U * (A * (Uᴴ * U) * (CFC.log A - CFC.log B)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (A * (CFC.log A - CFC.log B)) * Uᴴ := by rw [hUU, mul_one]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul]

private theorem cfc_log_pos_smul {X : Matrix ι ι ℂ} (hX : X.PosDef) {c : ℝ} (hc : 0 < c) :
    CFC.log (c • X) = Real.log c • (1 : Matrix ι ι ℂ) + CFC.log X := by
  let h1 := hX.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := (h1.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := h1.eigenvectorUnitary.2
  have hUU_r : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hspec : X = U * Matrix.diagonal (fun i => ((h1.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hs := h1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hcX : c • X = U * Matrix.diagonal (fun i => ((c * h1.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Complex.real_smul]
  change cfc Real.log (c • X) = Real.log c • (1 : Matrix ι ι ℂ) + cfc Real.log X
  have hD : (Matrix.diagonal (fun i => ((c * h1.eigenvalues i : ℝ) : ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal, hij, Ne.symm hij]
  have hD₀ : (Matrix.diagonal (fun i => ((h1.eigenvalues i : ℝ) : ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal, hij, Ne.symm hij]
  have hlogX : cfc Real.log X =
      U * Matrix.diagonal (fun i => ((Real.log (h1.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [cfc_conj_unitary hU hD₀ Real.log, cfc_diagonal_real]
  rw [hcX, cfc_conj_unitary hU hD Real.log, cfc_diagonal_real, hlogX]
  have hid : Real.log c • (1 : Matrix ι ι ℂ) =
      U * Matrix.diagonal (fun _ : ι => ((Real.log c : ℝ) : ℂ)) * Uᴴ := by
    have hd : Matrix.diagonal (fun _ : ι => ((Real.log c : ℝ) : ℂ)) =
        Real.log c • (1 : Matrix ι ι ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Complex.real_smul]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU_r]
  rw [hid, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    rw [Real.log_mul hc.ne' (hX.eigenvalues_pos i).ne', Complex.ofReal_add]
  · simp [Matrix.diagonal, hij]

/-- Scaling and tensoring with the maximally mixed identity on a nonempty ancilla `κ` preserves
`posDefRelativeEntropy`. -/
theorem posDefRelativeEntropy_inv_card_kronecker_one [Nonempty κ]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    posDefRelativeEntropy
        (((Fintype.card κ : ℝ)⁻¹ • A) ⊗ₖ (1 : Matrix κ κ ℂ))
        (((Fintype.card κ : ℝ)⁻¹ • B) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      posDefRelativeEntropy A B := by
  let c : ℝ := (Fintype.card κ : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hcA : (c • A).IsHermitian := (hA.posSemidef.smul hc_pos.le).isHermitian
  have hcB : (c • B).IsHermitian := (hB.posSemidef.smul hc_pos.le).isHermitian
  unfold posDefRelativeEntropy
  change (((c • A) ⊗ₖ (1 : Matrix κ κ ℂ)) *
      (cfc Real.log ((c • A) ⊗ₖ (1 : Matrix κ κ ℂ)) -
        cfc Real.log ((c • B) ⊗ₖ (1 : Matrix κ κ ℂ)))).trace.re = _
  rw [cfc_kronecker_one_right hcA Real.log, cfc_kronecker_one_right hcB Real.log]
  change (((c • A) ⊗ₖ (1 : Matrix κ κ ℂ)) *
      ((CFC.log (c • A)) ⊗ₖ (1 : Matrix κ κ ℂ) -
        (CFC.log (c • B)) ⊗ₖ (1 : Matrix κ κ ℂ))).trace.re = _
  have hsub_k :
      (CFC.log (c • A)) ⊗ₖ (1 : Matrix κ κ ℂ) - (CFC.log (c • B)) ⊗ₖ (1 : Matrix κ κ ℂ) =
        (CFC.log A - CFC.log B) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    have hdiff : CFC.log (c • A) - CFC.log (c • B) = CFC.log A - CFC.log B := by
      rw [cfc_log_pos_smul hA hc_pos, cfc_log_pos_smul hB hc_pos]
      abel
    rw [← hdiff]
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp [sub_mul]
  rw [hsub_k, ← Matrix.mul_kronecker_mul, mul_one, Matrix.trace_kronecker]
  have htr1 : (1 : Matrix κ κ ℂ).trace = (Fintype.card κ : ℂ) := by simp
  have hrc : c • A = ((c : ℝ) : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [htr1, hrc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hcancel :
      ((c : ℝ) : ℂ) * (A * (CFC.log A - CFC.log B)).trace * (Fintype.card κ : ℂ) =
        (A * (CFC.log A - CFC.log B)).trace := by
    have hne : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp [c]
    push_cast
    field_simp [hne]
  rw [hcancel]

/-- **Partial-Trace Monotonicity of Umegaki Relative Entropy on Positive-Definite Matrices
(Lindblad 1975; Uhlmann 1977)**:
For any positive-definite `A, B ∈ M_{ι × κ}(ℂ)`,
`D(Tr_κ A ‖ Tr_κ B) ≤ D(A ‖ B)`. -/
theorem posDefRelativeEntropy_partialTraceRight_le
    {A B : Matrix (ι × κ) (ι × κ) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    posDefRelativeEntropy (partialTraceRight A) (partialTraceRight B) ≤
      posDefRelativeEntropy A B := by
  by_cases hκ : Nonempty κ
  · have : Nonempty κ := hκ
    let d : ℕ := Fintype.card κ
    have : NeZero d := ⟨Fintype.card_ne_zero⟩
    let e : κ ≃ ZMod d := Fintype.equivOfCardEq (by rw [ZMod.card])
    let sgn : Bool → ℂ := fun b => if b then -1 else 1
    have hsgn_star : ∀ b : Bool, star (sgn b) = sgn b := by rintro (_ | _) <;> simp [sgn]
    have hsgn_sq : ∀ b : Bool, sgn b * sgn b = 1 := by rintro (_ | _) <;> simp [sgn]
    let W : (κ → Bool) → ZMod d → Matrix κ κ ℂ := fun s c =>
      Matrix.of fun k₁ k₂ => if e k₁ = e k₂ + c then sgn (s k₁) else 0
    have hW_unit : ∀ (s : κ → Bool) (c : ZMod d), W s c ∈ Matrix.unitaryGroup κ ℂ := by
      intro s c
      rw [Matrix.mem_unitaryGroup_iff']
      ext k₁ k₂
      simp only [W, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (e.symm (e k₁ + c))]
      · by_cases hk : k₁ = k₂
        · subst hk
          simp [hsgn_star, hsgn_sq]
        · simp [hk]
      · intro k _ hk
        have hne : e k ≠ e k₁ + c := by
          intro h
          apply hk
          apply e.injective
          rw [Equiv.apply_symm_apply, h]
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let G := (κ → Bool) × ZMod d
    let U : G → Matrix (ι × κ) (ι × κ) ℂ := fun g => (1 : Matrix ι ι ℂ) ⊗ₖ W g.1 g.2
    have hU_unit : ∀ g : G, U g ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
      intro g
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      dsimp [U]
      rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, one_mul, ← Matrix.star_eq_conjTranspose,
        (Matrix.mem_unitaryGroup_iff').mp (hW_unit g.1 g.2),
        Matrix.one_kronecker_one]
    have hsgn_sum : ∀ k₁ k₂ : κ,
        (∑ s : κ → Bool, sgn (s k₁) * sgn (s k₂)) =
          if k₁ = k₂ then (Fintype.card (κ → Bool) : ℂ) else 0 := by
      intro k₁ k₂
      by_cases hk : k₁ = k₂
      · subst hk
        simp [hsgn_sq]
      · let flip : (κ → Bool) ≃ (κ → Bool) :=
          { toFun := fun s => Function.update s k₁ (!s k₁)
            invFun := fun s => Function.update s k₁ (!s k₁)
            left_inv := fun s => by ext k; by_cases h : k = k₁ <;> simp [Function.update, h]
            right_inv := fun s => by ext k; by_cases h : k = k₁ <;> simp [Function.update, h] }
        have hneg :
            (∑ s : κ → Bool, sgn (s k₁) * sgn (s k₂)) =
              -(∑ s : κ → Bool, sgn (s k₁) * sgn (s k₂)) := by
          conv_lhs =>
            rw [← Equiv.sum_comp flip]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          have h1 : flip s k₁ = !s k₁ := by simp [flip]
          have h2 : flip s k₂ = s k₂ := by simp [flip, Ne.symm hk]
          rw [h1, h2]
          cases s k₁ <;> cases s k₂ <;> simp [sgn]
        simp only [hk, ↓reduceIte]
        exact CharZero.eq_neg_self_iff.mp hneg
    have htwirl : ∀ M : Matrix (ι × κ) (ι × κ) ℂ,
        (Fintype.card G : ℝ)⁻¹ • ∑ g : G, U g * M * (U g)ᴴ =
          ((Fintype.card κ : ℝ)⁻¹ • partialTraceRight M) ⊗ₖ (1 : Matrix κ κ ℂ) := by
      intro M
      ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
      have hentry : ∀ (s : κ → Bool) (c : ZMod d),
          (U (s, c) * M * (U (s, c))ᴴ) (i₁, k₁) (i₂, k₂) =
            sgn (s k₁) * sgn (s k₂) * M (i₁, e.symm (e k₁ - c)) (i₂, e.symm (e k₂ - c)) := by
        intro s c
        simp only [U, W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
          Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i₂]
        · rw [Finset.sum_eq_single (e.symm (e k₂ - c))]
          · have he2 : e (e.symm (e k₂ - c)) + c = e k₂ := by simp
            rw [he2]
            simp only [↓reduceIte, hsgn_star, one_mul]
            rw [Finset.sum_eq_single i₁]
            · rw [Finset.sum_eq_single (e.symm (e k₁ - c))]
              · have he1 : e (e.symm (e k₁ - c)) + c = e k₁ := by simp
                rw [he1]
                simp only [↓reduceIte, one_mul]
                ring
              · intro k' _ hk'
                have hne : e k₁ ≠ e k' + c := by
                  intro h; apply hk'; apply e.injective; simp [h]
                simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro i' _ hi'
              exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hi']
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro k' _ hk'
            have hne : e k₂ ≠ e k' + c := by
              intro h; apply hk'; apply e.injective; simp [h]
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i' _ hi'
          exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hi']
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsumG :
          (∑ g : G, (U g * M * (U g)ᴴ) (i₁, k₁) (i₂, k₂)) =
            if k₁ = k₂ then
              (Fintype.card (κ → Bool) : ℂ) * partialTraceRight M i₁ i₂
            else 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [hentry]
        have hfactor :
            (∑ s : κ → Bool, ∑ c : ZMod d,
                sgn (s k₁) * sgn (s k₂) *
                  M (i₁, e.symm (e k₁ - c)) (i₂, e.symm (e k₂ - c))) =
              (∑ s : κ → Bool, sgn (s k₁) * sgn (s k₂)) *
                ∑ c : ZMod d, M (i₁, e.symm (e k₁ - c)) (i₂, e.symm (e k₂ - c)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]
        rw [hfactor, hsgn_sum]
        by_cases hk : k₁ = k₂
        · subst hk
          simp only [↓reduceIte, partialTraceRight_apply]
          congr 1
          let ψ : ZMod d ≃ κ :=
            { toFun := fun c => e.symm (e k₁ - c)
              invFun := fun k => e k₁ - e k
              left_inv := fun c => by simp
              right_inv := fun k => by simp }
          exact Equiv.sum_comp ψ (fun k => M (i₁, k) (i₂, k))
        · simp [hk]
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.one_apply,
        Complex.real_smul, hsumG]
      have hcardG : (Fintype.card G : ℝ) =
          (Fintype.card (κ → Bool) : ℝ) * (Fintype.card κ : ℝ) := by
        dsimp [G, d]
        rw [Fintype.card_prod, ZMod.card]
        push_cast
        ring
      have hb_ne : (Fintype.card (κ → Bool) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hk_ne : (Fintype.card κ : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [↓reduceIte, mul_one, hcardG]
        push_cast
        field_simp [hb_ne, hk_ne]
      · simp [hk]
    have hUG_posDef : ∀ (X : Matrix (ι × κ) (ι × κ) ℂ),
        X.PosDef → ∀ g : G, (U g * X * (U g)ᴴ).PosDef := by
      intro X hX g
      refine hX.mul_mul_conjTranspose_same ?_
      intro v₁ v₂ hv
      have hUg_r : U g * (U g)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp (hU_unit g)
      have hv' : (v₁ ᵥ* U g) ᵥ* (U g)ᴴ = (v₂ ᵥ* U g) ᵥ* (U g)ᴴ :=
        congrArg (fun w => w ᵥ* (U g)ᴴ) hv
      calc v₁ = v₁ ᵥ* (U g * (U g)ᴴ) := by rw [hUg_r, Matrix.vecMul_one]
        _ = (v₁ ᵥ* U g) ᵥ* (U g)ᴴ := (Matrix.vecMul_vecMul _ _ _).symm
        _ = (v₂ ᵥ* U g) ᵥ* (U g)ᴴ := hv'
        _ = v₂ ᵥ* (U g * (U g)ᴴ) := Matrix.vecMul_vecMul _ _ _
        _ = v₂ := by rw [hUg_r, Matrix.vecMul_one]
    have hPT_posDef : ∀ (X : Matrix (ι × κ) (ι × κ) ℂ),
        X.PosDef → (partialTraceRight X).PosDef := by
      intro X hX
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_partialTraceRight hX.isHermitian)
        fun {x} hx => ?_
      obtain ⟨k₀⟩ := hκ
      let xk : κ → (ι × κ → ℂ) := fun k p => if p.2 = k then x p.1 else 0
      have hx0 : xk k₀ ≠ 0 := by
        intro h0
        apply hx
        ext i
        have hi := congrFun h0 (i, k₀)
        simpa [xk] using hi
      have hsum :
          (star x ⬝ᵥ (partialTraceRight X *ᵥ x)).re =
            ∑ k : κ, (star (xk k) ⬝ᵥ (X *ᵥ xk k)).re := by
        have hterm : ∀ k : κ,
            star (xk k) ⬝ᵥ (X *ᵥ xk k) =
              ∑ i₁ : ι, star (x i₁) * (∑ i₂ : ι, X (i₁, k) (i₂, k) * x i₂) := by
          intro k
          change (∑ p : ι × κ, star (xk k p) * (∑ q : ι × κ, X p q * xk k q)) = _
          simp only [Fintype.sum_prod_type, xk]
          rw [Finset.sum_comm, Finset.sum_eq_single k]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            rw [Finset.sum_eq_single k]
            · simp
            · intro k' _ hk'; simp [hk']
            · intro h; exact (h (Finset.mem_univ k)).elim
          · intro k' _ hk'; simp [hk']
          · intro h; exact (h (Finset.mem_univ k)).elim
        have hc :
            star x ⬝ᵥ (partialTraceRight X *ᵥ x) =
              ∑ k : κ, star (xk k) ⬝ᵥ (X *ᵥ xk k) := by
          simp_rw [hterm]
          rw [Finset.sum_comm]
          change (∑ i₁ : ι, star (x i₁) * (∑ i₂ : ι, partialTraceRight X i₁ i₂ * x i₂)) = _
          simp only [partialTraceRight_apply]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i₂ _ => Finset.sum_mul _ _ _
        rw [hc, Complex.re_sum]
      have hpos : 0 < (star (xk k₀) ⬝ᵥ (X *ᵥ xk k₀)).re :=
        (RCLike.pos_iff.mp (hX.dotProduct_mulVec_pos hx0)).1
      have hnn : ∀ k ∈ Finset.univ.erase k₀, 0 ≤ (star (xk k) ⬝ᵥ (X *ᵥ xk k)).re :=
        fun k _ => (RCLike.nonneg_iff.mp (hX.posSemidef.dotProduct_mulVec_nonneg (xk k))).1
      have hre_pos : 0 < (star x ⬝ᵥ (partialTraceRight X *ᵥ x)).re := by
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        linarith [Finset.sum_nonneg hnn]
      have him : (star x ⬝ᵥ (partialTraceRight X *ᵥ x)).im = 0 :=
        (RCLike.nonneg_iff.mp ((posSemidef_partialTraceRight hX.posSemidef).dotProduct_mulVec_nonneg x)).2
      exact RCLike.pos_iff.mpr ⟨hre_pos, him⟩
    calc posDefRelativeEntropy (partialTraceRight A) (partialTraceRight B)
        = posDefRelativeEntropy
            (((Fintype.card κ : ℝ)⁻¹ • partialTraceRight A) ⊗ₖ (1 : Matrix κ κ ℂ))
            (((Fintype.card κ : ℝ)⁻¹ • partialTraceRight B) ⊗ₖ (1 : Matrix κ κ ℂ)) :=
          (posDefRelativeEntropy_inv_card_kronecker_one (hPT_posDef A hA) (hPT_posDef B hB)).symm
      _ = posDefRelativeEntropy
            ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, U g * A * (U g)ᴴ)
            ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, U g * B * (U g)ᴴ) := by
          rw [htwirl A, htwirl B]
      _ ≤ (Fintype.card G : ℝ)⁻¹ *
            ∑ g : G, posDefRelativeEntropy (U g * A * (U g)ᴴ) (U g * B * (U g)ᴴ) :=
          posDefRelativeEntropy_uniform_sum_le (hUG_posDef A hA) (hUG_posDef B hB)
      _ = posDefRelativeEntropy A B := by
          have heach : ∀ g : G,
              posDefRelativeEntropy (U g * A * (U g)ᴴ) (U g * B * (U g)ᴴ) =
                posDefRelativeEntropy A B :=
            fun g => posDefRelativeEntropy_conj_unitary (hU_unit g) hA.isHermitian hB.isHermitian
          simp_rw [heach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hG_ne]
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    have : IsEmpty (ι × κ) := ⟨fun p => IsEmpty.false p.2⟩
    have hpt0 : ∀ X : Matrix (ι × κ) (ι × κ) ℂ, partialTraceRight X = 0 := by
      intro X; ext i₁ i₂; simp [partialTraceRight]
    rw [hpt0 A, hpt0 B]
    have h0 : posDefRelativeEntropy (0 : Matrix ι ι ℂ) 0 = 0 := by
      simp [posDefRelativeEntropy]
    have hAB0 : posDefRelativeEntropy A B = 0 := by
      simp [posDefRelativeEntropy, Matrix.trace]
    rw [h0, hAB0]

/-- Reindexing invariance of `posDefRelativeEntropy` under any bijection `e : κ ≃ ι`. -/
theorem posDefRelativeEntropy_submatrix_equiv (e : κ ≃ ι)
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    posDefRelativeEntropy (A.submatrix e e) (B.submatrix e e) =
      posDefRelativeEntropy A B := by
  let V : Matrix κ ι ℂ := Matrix.of fun k i => if e k = i then 1 else 0
  have hV_iso : Vᴴ * V = 1 := by
    ext i₁ i₂
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i₁)]
    · by_cases hi : i₁ = i₂ <;> simp [hi]
    · intro k _ hk
      have hne : e k ≠ i₁ := fun h => hk (e.injective (by simp [h]))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsub : ∀ X : Matrix ι ι ℂ, X.submatrix e e = V * X * Vᴴ := by
    intro X
    ext k₁ k₂
    simp only [V, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (e k₂)]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (e k₁)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsub A, hsub B]
  unfold posDefRelativeEntropy
  rw [cfc_log_conj_isometry V hV_iso hA, cfc_log_conj_isometry V hV_iso hB,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hmul :
      (V * A * Vᴴ) * (V * (CFC.log A - CFC.log B) * Vᴴ) =
        V * (A * (CFC.log A - CFC.log B)) * Vᴴ := by
    calc V * A * Vᴴ * (V * (CFC.log A - CFC.log B) * Vᴴ)
        = V * (A * (Vᴴ * V) * (CFC.log A - CFC.log B)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (A * (CFC.log A - CFC.log B)) * Vᴴ := by rw [hV_iso, mul_one]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_iso, one_mul]

/-- Left partial-trace monotonicity of `posDefRelativeEntropy`:
`D(Tr_ι A ‖ Tr_ι B) ≤ D(A ‖ B)` for positive-definite `A, B ∈ M_{ι × κ}(ℂ)`. -/
theorem posDefRelativeEntropy_partialTraceLeft_le
    {A B : Matrix (ι × κ) (ι × κ) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    posDefRelativeEntropy (partialTraceLeft A) (partialTraceLeft B) ≤
      posDefRelativeEntropy A B := by
  let e : κ × ι ≃ ι × κ := Equiv.prodComm κ ι
  have hpt : ∀ M : Matrix (ι × κ) (ι × κ) ℂ,
      partialTraceRight (M.submatrix e e) = partialTraceLeft M := by
    intro M; ext k₁ k₂; rfl
  rw [← hpt A, ← hpt B, ← posDefRelativeEntropy_submatrix_equiv e hA.isHermitian hB.isHermitian]
  exact posDefRelativeEntropy_partialTraceRight_le (hA.submatrix e.injective)
    (hB.submatrix e.injective)

/-- **Klein's Inequality for Positive-Definite Operators (Klein 1931)**:
If `A, B ∈ M_ι(ℂ)` are positive definite with `Tr(A) = Tr(B)`, then `0 ≤ D(A ‖ B)`. -/
theorem posDefRelativeEntropy_nonneg_of_trace_eq
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (htr : A.trace = B.trace) :
    0 ≤ posDefRelativeEntropy A B := by
  let e : Unit × ι ≃ ι := Equiv.punitProd ι
  have hle := posDefRelativeEntropy_partialTraceRight_le
    (hA.submatrix e.injective) (hB.submatrix e.injective)
  rw [posDefRelativeEntropy_submatrix_equiv e hA.isHermitian hB.isHermitian] at hle
  have hpt_eq : partialTraceRight (A.submatrix e e) = partialTraceRight (B.submatrix e e) := by
    ext u₁ u₂
    cases u₁; cases u₂
    change (∑ i : ι, A i i) = ∑ i : ι, B i i
    exact htr
  rw [hpt_eq] at hle
  have hzero : ∀ X : Matrix Unit Unit ℂ, posDefRelativeEntropy X X = 0 := by
    intro X; simp [posDefRelativeEntropy]
  rwa [hzero] at hle

end PosDefRelativeEntropyAndTwirling
