import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.MorreyTwoByTwo.Basic

/-!
# Linear Covariance, Non-Vacuity, and Volume Identities for Morrey Quasiconvexity

This module proves analytical sanity, non-vacuity, translation invariance, and left `2 × 2` linear
covariance (`A ↦ f (L * A)`) for both `IsPeriodicQuasiconvex` and `IsMorreyQuasiconvex`.
-/

namespace TruthMines.MorreyTwoByTwo

open MeasureTheory Matrix

theorem jacMat2_zero (x : Vec2) : jacMat2 (0 : Vec2 → Vec2) x = 0 := by
  ext i j
  simp [jacMat2]

theorem isUnitPeriodic_zero : IsUnitPeriodic (0 : Vec2 → Vec2) := by
  intro x j
  rfl

theorem isUnitPeriodic_comp_left (g : Vec2 → Vec2) {φ : Vec2 → Vec2}
    (hφ : IsUnitPeriodic φ) :
    IsUnitPeriodic (fun x => g (φ x)) := by
  intro x j
  simp [hφ x j]

/-- Chain rule for left matrix multiplication of a differentiable planar vector field:
`D(x ↦ L · φ(x))(x) = L * Dφ(x)`. -/
theorem jacMat2_comp_mulVec (L : Mat2) {φ : Vec2 → Vec2} {x : Vec2}
    (hφ : DifferentiableAt ℝ φ x) :
    jacMat2 (fun y : Vec2 => L.mulVec (φ y)) x = L * jacMat2 φ x := by
  have hcoord : ∀ k : Fin 2, DifferentiableAt ℝ (fun y : Vec2 => φ y k) x := fun k =>
    (differentiableAt_pi.mp hφ) k
  ext i j
  simp only [jacMat2, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  have h0 := (hcoord 0).hasFDerivAt.const_smul (L i 0)
  have h1 := (hcoord 1).hasFDerivAt.const_smul (L i 1)
  have hadd := h0.add h1
  have hfun : (fun y : Vec2 => L i 0 * φ y 0 + L i 1 * φ y 1) =
      ((L i 0 • fun y => φ y 0) + L i 1 • fun y => φ y 1) := rfl
  rw [hfun, hadd.fderiv]
  simp

theorem contDiff_comp_mulVec (L : Mat2) {φ : Vec2 → Vec2} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun y : Vec2 => L.mulVec (φ y)) := by
  let T : Vec2 →L[ℝ] Vec2 :=
    ContinuousLinearMap.pi fun i =>
      (L i 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
      (L i 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  have heq : (fun y : Vec2 => L.mulVec (φ y)) = fun y : Vec2 => T (φ y) := by
    ext y i
    simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  exact T.contDiff.comp hφ

theorem IsPeriodicQuasiconvex.translate {f : Mat2 → ℝ}
    (hf : IsPeriodicQuasiconvex f) (A₀ : Mat2) :
    IsPeriodicQuasiconvex (fun A => f (A - A₀)) := by
  intro A φ hφ hper
  dsimp only
  have hsub : ∀ x, A + jacMat2 φ x - A₀ = (A - A₀) + jacMat2 φ x := by
    intro x; abel
  simp_rw [hsub]
  exact hf (A - A₀) φ hφ hper

theorem IsPeriodicQuasiconvex.comp_mul_left {f : Mat2 → ℝ}
    (hf : IsPeriodicQuasiconvex f) (L : Mat2) :
    IsPeriodicQuasiconvex (fun A => f (L * A)) := by
  intro A φ hφ hper
  dsimp only
  let ψ : Vec2 → Vec2 := fun y => L.mulVec (φ y)
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_comp_mulVec L hφ
  have hψ_per : IsUnitPeriodic ψ := isUnitPeriodic_comp_left L.mulVec hper
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hjac : ∀ x, L * (A + jacMat2 φ x) = L * A + jacMat2 ψ x := by
    intro x
    rw [Matrix.mul_add, jacMat2_comp_mulVec L (hdiff x)]
  simp_rw [hjac]
  exact hf (L * A) ψ hψ_cd hψ_per

theorem IsMorreyQuasiconvex.translate {f : Mat2 → ℝ}
    (hf : IsMorreyQuasiconvex f) (A₀ : Mat2) :
    IsMorreyQuasiconvex (fun A => f (A - A₀)) := by
  intro Ω A φ hopen hne0 hlt hcd hcs htsub
  dsimp only
  have hsub : ∀ x, A + jacMat2 φ x - A₀ = (A - A₀) + jacMat2 φ x := by
    intro x; abel
  simp_rw [hsub]
  exact hf Ω (A - A₀) φ hopen hne0 hlt hcd hcs htsub

theorem IsMorreyQuasiconvex.comp_mul_left {f : Mat2 → ℝ}
    (hf : IsMorreyQuasiconvex f) (L : Mat2) :
    IsMorreyQuasiconvex (fun A => f (L * A)) := by
  intro Ω A φ hopen hne0 hlt hcd hcs htsub
  dsimp only
  let ψ : Vec2 → Vec2 := fun y => L.mulVec (φ y)
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_comp_mulVec L hcd
  have hsub_supp : Function.support ψ ⊆ Function.support φ := by
    intro x hx hφ0
    apply hx
    simp [ψ, hφ0]
  have htsub_ψ : tsupport ψ ⊆ tsupport φ := closure_mono hsub_supp
  have hψ_cs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact hcs
    (hsub_supp.trans subset_closure)
  have hdiff : Differentiable ℝ φ := hcd.differentiable (by norm_num)
  have hjac : ∀ x, L * (A + jacMat2 φ x) = L * A + jacMat2 ψ x := by
    intro x
    rw [Matrix.mul_add, jacMat2_comp_mulVec L (hdiff x)]
  simp_rw [hjac]
  exact hf Ω (L * A) ψ hopen hne0 hlt hψ_cd hψ_cs (htsub_ψ.trans htsub)

/-- The unit square `[0, 1]²` has Lebesgue volume `1`. -/
theorem volume_unitSquare : volume unitSquare = 1 := by
  have heq : unitSquare = Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i trivial⟩
  rw [heq]
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
      (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

/-- Every constant function is periodic-quasiconvex (non-vacuity check). -/
theorem isPeriodicQuasiconvex_const (c : ℝ) :
    IsPeriodicQuasiconvex (fun _ : Mat2 => c) := by
  intro A φ _ _
  simp [Measure.real, volume_unitSquare]

/-- The open unit square `(0, 1)²` is open and has finite positive Lebesgue volume `1`, confirming
that the domain and compact-support hypotheses of `IsMorreyQuasiconvex` are non-vacuous. -/
def openUnitSquare : Set Vec2 :=
  Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1)

theorem isOpen_openUnitSquare : IsOpen openUnitSquare :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem volume_openUnitSquare : volume openUnitSquare = 1 := by
  unfold openUnitSquare
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
      (Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Ioo]

theorem isMorreyQuasiconvex_const (c : ℝ) :
    IsMorreyQuasiconvex (fun _ : Mat2 => c) := by
  intro Ω A φ _ _ hlt _ _ _
  have _ : volume Ω < ⊤ := lt_top_iff_ne_top.mpr hlt
  simp [Measure.real, smul_eq_mul]

end TruthMines.MorreyTwoByTwo
