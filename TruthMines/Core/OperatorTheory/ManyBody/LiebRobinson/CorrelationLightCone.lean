module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.FiniteRate
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace
public import Mathlib.Tactic.NoncommRing
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone.Kernel
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone.Localization
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone.Balance

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

noncomputable def covariance (ρ : DensityMatrix (SpinWord d)) (A B : SpinOp d) : ℂ :=
  Matrix.trace (ρ.mat * (A * B)) - Matrix.trace (ρ.mat * A) * Matrix.trace (ρ.mat * B)

theorem covariance_conjUnitary (ρ : DensityMatrix (SpinWord d)) (U : SpinOp d)
    (hU : U ∈ Matrix.unitaryGroup (SpinWord d) ℂ) (A B : SpinOp d) :
    covariance (ρ.conjUnitary U hU) A B =
      covariance ρ (star U * A * U) (star U * B * U) := by
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have htrace (M : SpinOp d) :
      Matrix.trace (U * ρ.mat * star U * M) =
        Matrix.trace (ρ.mat * (star U * M * U)) := by
    calc
      _ = Matrix.trace (U * (ρ.mat * (star U * M))) := by simp only [mul_assoc]
      _ = Matrix.trace ((ρ.mat * (star U * M)) * U) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  have hprod : (star U * A * U) * (star U * B * U) = star U * (A * B) * U := by
    calc
      _ = star U * A * (U * star U) * B * U := by noncomm_ring
      _ = _ := by rw [hUU, mul_one]; noncomm_ring
  change Matrix.trace (U * ρ.mat * star U * (A * B)) -
    Matrix.trace (U * ρ.mat * star U * A) * Matrix.trace (U * ρ.mat * star U * B) = _
  rw [htrace, htrace, htrace, covariance, hprod]

noncomputable def Clusters [MetricSpace ι] (ρ : DensityMatrix (SpinWord d))
    (χ q₀ : ℝ) : Prop :=
  0 < χ ∧ 0 ≤ q₀ ∧ ∀ (X Y : Finset ι) (R : ℝ), 0 ≤ R → Disjoint X Y →
    (∀ x ∈ X, ∀ y ∈ Y, R ≤ dist x y) →
    ∀ (A B : SpinOp d), SupportedOn X A → SupportedOn Y B →
      ‖covariance ρ A B‖ ≤ q₀ * ‖A‖ * ‖B‖ * Real.exp (-R / χ)

/-- The exact finite-rate correlation light cone. This is a target proposition. -/
noncomputable def FiniteRateCorrelationLightConeGoal [MetricSpace ι]
    (Φ : Interaction d a b) (K₀ : ι → ι → ℝ) (η C M : ℝ) : Prop :=
  let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
  a ≤ b → (∀ i, 0 < d i) → 0 < η → 0 < C → 0 ≤ M →
  (∀ x y, 0 < K₀ x y ∧ K₀ x y = K₀ y x) →
  (∀ x, ∑ y, K₀ x y ≤ M) →
  (∀ x y, ∑ z, K x z * K z y ≤ C * K x y) →
  ∃ U : ℝ → ℝ → SpinOp d, IsPropagator Φ U ∧
    ∀ (t s : ℝ), t ∈ Icc a b → s ∈ Icc a b →
      ∀ (ρ : DensityMatrix (SpinWord d)) (χ q₀ : ℝ), Clusters ρ χ q₀ →
      ∀ (X Y : Finset ι) (R : ℝ), 0 < R →
        (∀ x ∈ X, ∀ y ∈ Y, R ≤ dist x y) →
        ∀ (A B : SpinOp d), SupportedOn X A → SupportedOn Y B →
          let q := (2 * C / η) * (∫ r in (min s t)..(max s t), Φ.finiteRate K r)
          ‖covariance ρ (heisenberg U t s A) (heisenberg U t s B)‖ ≤
            max 2 (q₀ + (4 * M / C) * ((X.card : ℝ) + (Y.card : ℝ))) *
              ‖A‖ * ‖B‖ * Real.exp (-(R - 2 * q) / (χ + 2 / η))


end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

private theorem diagonal_entry_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (i : n) : ‖M i i‖ ≤ ‖M‖ := by
  let e : EuclideanSpace ℂ n := EuclideanSpace.basisFun n ℂ i
  have he : e.ofLp = Pi.single i 1 := by simp [e, EuclideanSpace.basisFun_apply]
  have hen : ‖e‖ = 1 := (EuclideanSpace.basisFun n ℂ).orthonormal.1 i
  have hv : ((((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) M)) e).ofLp i = M i i := by
    simp only [Matrix.ofLp_toEuclideanCLM, he, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← hv]
  calc
    _ ≤ ‖(((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) M)) e‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) M)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hen, mul_one, Matrix.cstar_norm_def]

theorem density_expectation_le {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityMatrix n) (A : Matrix n n ℂ) :
    ‖Matrix.trace (ρ.mat * A)‖ ≤ ‖A‖ := by
  let U := ρ.isHermitian.eigenvectorUnitary
  let p := ρ.isHermitian.eigenvalues
  let E : Matrix n n ℂ := Matrix.diagonal (fun i => (p i : ℂ))
  let B : Matrix n n ℂ := (↑(star U) : Matrix n n ℂ) * A * (↑U : Matrix n n ℂ)
  have hB : ‖B‖ = ‖A‖ := by
    dsimp only [B]
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hdiag : ρ.mat = (↑U : Matrix n n ℂ) * E * (↑(star U) : Matrix n n ℂ) :=
    ρ.isHermitian.spectral_theorem
  have ht : Matrix.trace (ρ.mat * A) = Matrix.trace (E * B) := by
    rw [hdiag]
    calc
      _ = Matrix.trace ((↑U : Matrix n n ℂ) * (E * ((↑(star U) : Matrix n n ℂ) * A))) := by
        simp only [mul_assoc]
      _ = Matrix.trace ((E * ((↑(star U) : Matrix n n ℂ) * A)) * (↑U : Matrix n n ℂ)) :=
        Matrix.trace_mul_comm _ _
      _ = _ := by simp only [B, mul_assoc]
  have htrace : Matrix.trace (E * B) = ∑ i, (p i : ℂ) * B i i := by
    simp [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [ht, htrace]
  calc
    _ ≤ ∑ i, ‖(p i : ℂ) * B i i‖ := norm_sum_le _ _
    _ ≤ ∑ i, p i * ‖A‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ.eigenvalues_nonneg i)]
      exact mul_le_mul_of_nonneg_left
        ((diagonal_entry_norm_le B i).trans_eq hB) (ρ.eigenvalues_nonneg i)
    _ = _ := by rw [← Finset.sum_mul, ρ.sum_eigenvalues_eq_one, one_mul]

theorem covariance_norm_le (ρ : DensityMatrix (SpinWord d)) (A B : SpinOp d) :
    ‖covariance ρ A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  unfold covariance
  refine (norm_sub_le _ _).trans ?_
  have h₁ := (density_expectation_le ρ (A * B)).trans (norm_mul_le A B)
  have h₂ : ‖Matrix.trace (ρ.mat * A) * Matrix.trace (ρ.mat * B)‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (density_expectation_le ρ A) (density_expectation_le ρ B)
      (norm_nonneg _) (norm_nonneg _)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem covariance_perturbation (ρ : DensityMatrix (SpinWord d)) (A A' B B' : SpinOp d) :
    ‖covariance ρ A B - covariance ρ A' B'‖ ≤
      2 * ‖A - A'‖ * ‖B‖ + 2 * ‖A'‖ * ‖B - B'‖ := by
  have h : covariance ρ A B - covariance ρ A' B' =
      covariance ρ (A - A') B + covariance ρ A' (B - B') := by
    simp only [covariance, sub_mul, mul_sub, Matrix.trace_sub]
    ring
  rw [h]
  exact (norm_add_le _ _).trans
    (add_le_add (covariance_norm_le _ _ _) (covariance_norm_le _ _ _))

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MetricSpace ι]
  {d : ι → ℕ} {a b : ℝ}

/-- Volume-uniform nearest-neighbor form of the correlation light cone.
The metric has edge lengths at most one. The entire assertion is a target proposition. -/
noncomputable def VolumeUniformCorrelationLightConeGoal
    (Φ : Interaction d a b) (G : SimpleGraph ι) [DecidableRel G.Adj] (D J₀ : ℝ) : Prop :=
  let v := 24 * J₀ * D * Real.exp 1
  a ≤ b → (∀ i, 0 < d i) → 1 ≤ D → 0 ≤ J₀ →
  (∀ i, ((Finset.univ.filter (G.Adj i)).card : ℝ) ≤ D) →
  (∀ i j, G.Adj i j → dist i j ≤ 1) →
  (∀ r ∈ Icc a b, ∀ i, Φ.pairStrength i i r ≤ J₀) →
  (∀ r ∈ Icc a b, ∀ (Z : Finset ι) (i j : ι), i ∈ Z → j ∈ Z → i ≠ j →
      ¬G.Adj i j → Φ.term Z r = 0) →
  ∃ U : ℝ → ℝ → SpinOp d, IsPropagator Φ U ∧
    ∀ (t s : ℝ), t ∈ Icc a b → s ∈ Icc a b →
      ∀ (ρ : DensityMatrix (SpinWord d)) (χ q₀ : ℝ), Clusters ρ χ q₀ →
      ∀ (X Y : Finset ι) (R : ℝ), 0 < R →
        (∀ x ∈ X, ∀ y ∈ Y, R ≤ dist x y) →
        ∀ (A B : SpinOp d), SupportedOn X A → SupportedOn Y B →
          ‖covariance ρ (heisenberg U t s A) (heisenberg U t s B)‖ ≤
            max 2 (q₀ + 2 * ((X.card : ℝ) + (Y.card : ℝ))) * ‖A‖ * ‖B‖ *
              Real.exp (-(R - 2 * v * |t - s|) / (χ + 2))

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone
