import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TruthMines.MorreyTwoByTwo.Basic
import TruthMines.MorreyTwoByTwo.ConformalDisk
import TruthMines.MorreyTwoByTwo.Covariance

/-!
# Morrey's $2 \times 2$ Quasiconvexity Problem: Target Statements and Minorant Reduction

Morrey (1952, *Quasi-convexity and the lower semicontinuity of multiple integrals*, Pacific J.
Math. **2**, 25–53) asked whether every finite-valued rank-one convex function
`f : ℝ^{m×n} → ℝ` is quasiconvex. While Šverák (1992) disproved the implication for `m ≥ 3, n ≥ 2`
(and by transposition Cassese 2026 for `m = 2, n ≥ 3`), the planar `2 × 2` case (`m = n = 2`)
remains the central unresolved case of Morrey's problem.

This module states the exact unconditional target propositions (`MorreyTwoByTwoConjecture` and
`MorreyTwoByTwoPeriodicConjecture`) in terms of the clean-room definitions in `Basic.lean`, and
establishes the exact variational minorant reduction (`isMorreyQuasiconvex_of_minorant_family` and
`isPeriodicQuasiconvex_of_minorant_family`) linking multi-stage quasiconvex Bellman envelopes
(such as `diskMinorant` in `ConformalDisk.lean` and its two-sided linear/translation orbit) to
Morrey quasiconvexity of an arbitrary rank-one convex function `f : Mat2 → ℝ`.
-/

namespace TruthMines.MorreyTwoByTwo

open MeasureTheory

/-- **Morrey's $2 \times 2$ Quasiconvexity Problem (zero-boundary formulation, Morrey 1952)**:
Every finite-valued rank-one convex function `f : ℝ^{2×2} → ℝ` is Morrey quasiconvex. -/
def MorreyTwoByTwoConjecture : Prop :=
  ∀ ⦃f : Mat2 → ℝ⦄, IsRankOneConvex f → IsMorreyQuasiconvex f

/-- **Morrey's $2 \times 2$ Quasiconvexity Problem (periodic torus formulation)**:
Every finite-valued rank-one convex function `f : ℝ^{2×2} → ℝ` is periodic-quasiconvex on `[0, 1]²`. -/
def MorreyTwoByTwoPeriodicConjecture : Prop :=
  ∀ ⦃f : Mat2 → ℝ⦄, IsRankOneConvex f → IsPeriodicQuasiconvex f

theorem continuous_jacMat2 {φ : Vec2 → Vec2} (hφ : ContDiff ℝ 1 φ) :
    Continuous (jacMat2 φ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hci : ContDiff ℝ 1 (fun y : Vec2 => φ y i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff.comp hφ
  exact (hci.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- A continuous function `f : ℝ^{2×2} → ℝ` satisfies `IsPeriodicQuasiconvex f` whenever at every
base matrix `A` and every tolerance `ε > 0`, `f` admits a continuous periodic-quasiconvex global
minorant `Ψ ≤ f` satisfying `f A - ε ≤ Ψ A`. -/
theorem isPeriodicQuasiconvex_of_minorant_family {f : Mat2 → ℝ}
    (hf_cont : Continuous f)
    (hmin : ∀ (A : Mat2) {ε : ℝ}, 0 < ε →
      ∃ Ψ : Mat2 → ℝ, Continuous Ψ ∧ IsPeriodicQuasiconvex Ψ ∧
        (∀ X : Mat2, Ψ X ≤ f X) ∧ f A - ε ≤ Ψ A) :
    IsPeriodicQuasiconvex f := by
  intro A φ hφ hper
  have heq : unitSquare = Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i trivial⟩
  have hKcpt : IsCompact unitSquare := by
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hKmeas : MeasurableSet unitSquare := hKcpt.isClosed.measurableSet
  have hjac_cont : Continuous (fun x : Vec2 => A + jacMat2 φ x) :=
    continuous_const.add (continuous_jacMat2 hφ)
  have hf_int : IntegrableOn (fun x => f (A + jacMat2 φ x)) unitSquare :=
    (hf_cont.comp hjac_cont).continuousOn.integrableOn_compact hKcpt
  by_contra hlt
  have hε : 0 < f A - ∫ x in unitSquare, f (A + jacMat2 φ x) := by linarith
  rcases hmin A (half_pos hε) with ⟨Ψ, hΨ_cont, hΨ_qc, hΨ_le, hΨ_at⟩
  have hΨ_int : IntegrableOn (fun x => Ψ (A + jacMat2 φ x)) unitSquare :=
    (hΨ_cont.comp hjac_cont).continuousOn.integrableOn_compact hKcpt
  have hint_le : ∫ x in unitSquare, Ψ (A + jacMat2 φ x) ≤
      ∫ x in unitSquare, f (A + jacMat2 φ x) :=
    setIntegral_mono_on hΨ_int hf_int hKmeas fun x _ => hΨ_le (A + jacMat2 φ x)
  have hqc_A : Ψ A ≤ ∫ x in unitSquare, Ψ (A + jacMat2 φ x) := hΨ_qc A φ hφ hper
  linarith

/-- A continuous function `f : ℝ^{2×2} → ℝ` satisfies `IsMorreyQuasiconvex f` whenever at every
base matrix `A` and every tolerance `ε > 0`, `f` admits a continuous Morrey-quasiconvex global
minorant `Ψ ≤ f` satisfying `f A - ε ≤ Ψ A`. -/
theorem isMorreyQuasiconvex_of_minorant_family {f : Mat2 → ℝ}
    (hf_cont : Continuous f)
    (hmin : ∀ (A : Mat2) {ε : ℝ}, 0 < ε →
      ∃ Ψ : Mat2 → ℝ, Continuous Ψ ∧ IsMorreyQuasiconvex Ψ ∧
        (∀ X : Mat2, Ψ X ≤ f X) ∧ f A - ε ≤ Ψ A) :
    IsMorreyQuasiconvex f := by
  intro Ω A φ hopen hne0 hlt_top hφ hcs htsub
  have hvol_pos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos hne0 hlt_top
  have hjac_cont : Continuous (fun x : Vec2 => A + jacMat2 φ x) :=
    continuous_const.add (continuous_jacMat2 hφ)
  have hjac_zero_outside : ∀ x ∉ tsupport φ, jacMat2 φ x = 0 := by
    intro x hx
    have hopen_compl : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    have hev : φ =ᶠ[nhds x] 0 := by
      filter_upwards [hopen_compl.mem_nhds hx] with y hy
      by_contra hne
      exact hy (subset_tsupport φ hne)
    ext i j
    have hevi : (fun y : Vec2 => φ y i) =ᶠ[nhds x] (fun _ => (0 : ℝ)) :=
      hev.mono fun y hy => by simp [hy]
    simp [jacMat2, hevi.fderiv_eq]
  have hint_of_cont : ∀ {g : Mat2 → ℝ}, Continuous g →
      IntegrableOn (fun x => g (A + jacMat2 φ x)) Ω := by
    intro g hg
    have hdiff_int : IntegrableOn (fun x => g (A + jacMat2 φ x) - g A) Ω := by
      have hcs_diff : HasCompactSupport (fun x => g (A + jacMat2 φ x) - g A) := by
        apply HasCompactSupport.of_support_subset_isCompact hcs
        intro x hx
        by_contra hnot
        apply hx
        dsimp only
        rw [hjac_zero_outside x hnot, add_zero, sub_self]
      exact ((hg.comp hjac_cont).sub continuous_const).integrable_of_hasCompactSupport
        hcs_diff |>.integrableOn
    have hconst_int : IntegrableOn (fun _ : Vec2 => g A) Ω :=
      integrableOn_const (hs := hlt_top)
    convert hdiff_int.add hconst_int using 1
    ext x
    simp
  have hf_int : IntegrableOn (fun x => f (A + jacMat2 φ x)) Ω := hint_of_cont hf_cont
  by_contra hfail
  have hgap : 0 < (volume Ω).toReal * f A - ∫ x in Ω, f (A + jacMat2 φ x) := by linarith
  have hε : 0 < ((volume Ω).toReal * f A - ∫ x in Ω, f (A + jacMat2 φ x)) /
      (2 * (volume Ω).toReal) := div_pos hgap (by positivity)
  rcases hmin A hε with ⟨Ψ, hΨ_cont, hΨ_qc, hΨ_le, hΨ_at⟩
  have hΨ_int : IntegrableOn (fun x => Ψ (A + jacMat2 φ x)) Ω := hint_of_cont hΨ_cont
  have hint_le : ∫ x in Ω, Ψ (A + jacMat2 φ x) ≤ ∫ x in Ω, f (A + jacMat2 φ x) :=
    setIntegral_mono_on hΨ_int hf_int hopen.measurableSet fun x _ => hΨ_le (A + jacMat2 φ x)
  have hqc_A : (volume Ω).toReal * Ψ A ≤ ∫ x in Ω, Ψ (A + jacMat2 φ x) :=
    hΨ_qc Ω A φ hopen hne0 hlt_top hφ hcs htsub
  have hmul_at : (volume Ω).toReal * (f A -
      ((volume Ω).toReal * f A - ∫ x in Ω, f (A + jacMat2 φ x)) / (2 * (volume Ω).toReal)) ≤
      (volume Ω).toReal * Ψ A :=
    mul_le_mul_of_nonneg_left hΨ_at (le_of_lt hvol_pos)
  have hsimp : (volume Ω).toReal * (f A -
      ((volume Ω).toReal * f A - ∫ x in Ω, f (A + jacMat2 φ x)) / (2 * (volume Ω).toReal)) =
      (volume Ω).toReal * f A -
        ((volume Ω).toReal * f A - ∫ x in Ω, f (A + jacMat2 φ x)) / 2 := by
    have hne : (volume Ω).toReal ≠ 0 := ne_of_gt hvol_pos
    field_simp [hne]
  linarith

end TruthMines.MorreyTwoByTwo
