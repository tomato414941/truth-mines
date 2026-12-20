import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TruthMines.MorreyTwoByTwo.Basic
import TruthMines.MorreyTwoByTwo.Covariance
import TruthMines.MorreyTwoByTwo.Main

/-!
# Planar Null Lagrangians, Two-Sided $GL(2, \mathbb{R})$ Covariance, and Quasiconvexity Closure

This module establishes the fundamental analytic and covariance infrastructure for Morrey's
$2 \times 2$ quasiconvexity problem:

1. **Zero-Mean Jacobian Identities**: Both unit-periodic $C^1$ fields on `[0, 1]²` and compactly
   supported $C^1$ fields on open domains `Ω ⊆ ℝ²` have zero mean gradient.
2. **Convexity $\implies$ Quasiconvexity and Cone Closure**: Every globally convex function on
   `Mat2` is both periodic-quasiconvex and Morrey-quasiconvex (via Jensen's inequality), and both
   quasiconvexity classes are closed under nonnegative combinations and pointwise maxima of
   continuous integrands.
3. **Full Two-Sided $GL(2, \mathbb{R}) \times GL(2, \mathbb{R})$ Covariance**: `IsMorreyQuasiconvex`
   is invariant under right multiplication `A ↦ f (A * R)` for every invertible `R : Mat2`
   (`R.det ≠ 0`) via linear domain change of variables, yielding full two-sided
   `A ↦ f (L * A * R)` invariance.
4. **Planar Determinant Null-Lagrangian Theorem**: `∫ det(A + Dφ) = |Ω| det A` (and `= det A` on
   `[0, 1]²`) for every $C^1$ perturbation `φ`, proved via the divergence theorem on $C^2$ fields
   combined with smooth bump-convolution approximation.
-/

namespace TruthMines.MorreyTwoByTwo

open MeasureTheory Set Filter Matrix
open scoped Topology ENNReal Convolution ContDiff Matrix.Norms.Elementwise

theorem unitSquare_eq_Icc :
    unitSquare = Set.Icc (0 : Vec2) (fun _ => (1 : ℝ)) := by
  ext x
  constructor
  · intro hx
    exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
  · rintro ⟨h0, h1⟩ i
    exact ⟨h0 i, h1 i⟩

theorem isCompact_unitSquare : IsCompact unitSquare := by
  rw [unitSquare_eq_Icc]
  exact isCompact_Icc

theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  isCompact_unitSquare.isClosed.measurableSet

/-- Every coordinate entry of `jacMat2 φ` integrates to `0` over `unitSquare` for a unit-periodic
$C^1$ vector field `φ`. -/
theorem integral_jacMat2_unitSquare_entry_eq_zero {φ : Vec2 → Vec2}
    (hφ : ContDiff ℝ 1 φ) (hper : IsUnitPeriodic φ) (i j : Fin 2) :
    ∫ x in unitSquare, jacMat2 φ x i j = 0 := by
  rw [unitSquare_eq_Icc]
  have hci : ContDiff ℝ 1 (fun x : Vec2 => φ x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff.comp hφ
  let F : Fin 2 → Vec2 → ℝ := fun k x => if k = j then φ x i else 0
  let F' : Fin 2 → Vec2 → (Vec2 →L[ℝ] ℝ) :=
    fun k x => if k = j then fderiv ℝ (fun y => φ y i) x else 0
  have hle : (0 : Vec2) ≤ (fun _ => (1 : ℝ)) := fun _ => zero_le_one
  have Hc : ∀ k : Fin 2, ContinuousOn (F k) (Set.Icc (0 : Vec2) (fun _ => 1)) := by
    intro k
    by_cases hk : k = j
    · simp only [F, hk, ↓reduceIte]
      exact hci.continuous.continuousOn
    · simp only [F, hk, ↓reduceIte]
      exact continuousOn_const
  have Hd : ∀ x ∈ (Set.pi Set.univ fun k : Fin 2 => Set.Ioo ((0 : Vec2) k) 1) \ (∅ : Set Vec2),
      ∀ k : Fin 2, HasFDerivAt (F k) (F' k x) x := by
    intro x _ k
    by_cases hk : k = j
    · simp only [F, F', hk, ↓reduceIte]
      exact (hci.differentiable one_ne_zero x).hasFDerivAt
    · simp only [F, F', hk, ↓reduceIte]
      exact hasFDerivAt_const (0 : ℝ) x
  have hsum : ∀ x : Vec2,
      (∑ k : Fin 2, F' k x (Pi.single k 1)) = jacMat2 φ x i j := by
    intro x
    fin_cases j <;> simp [F', jacMat2, Fin.sum_univ_two]
  have hcont_div : Continuous (fun x : Vec2 => jacMat2 φ x i j) := by
    have hcont_jac := continuous_jacMat2 hφ
    have hproj : Continuous (fun M : Mat2 => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hproj.comp hcont_jac
  have Hi : IntegrableOn
      (fun x : Vec2 => ∑ k : Fin 2, F' k x (Pi.single k 1))
      (Set.Icc (0 : Vec2) (fun _ => 1)) := by
    simp_rw [hsum]
    exact hcont_div.continuousOn.integrableOn_compact isCompact_Icc
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (n := 1) (a := (0 : Vec2)) (b := fun _ => (1 : ℝ)) hle F F' ∅ Set.countable_empty Hc Hd Hi
  simp_rw [hsum] at hdiv
  rw [hdiv]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = j
  · subst hk
    have hface : ∀ y : Fin 1 → ℝ,
        F k (@Fin.insertNth 1 (fun _ => ℝ) k 1 y) =
          F k (@Fin.insertNth 1 (fun _ => ℝ) k 0 y) := by
      intro y
      simp only [F, ↓reduceIte]
      have hshift : @Fin.insertNth 1 (fun _ => ℝ) k (1 : ℝ) y =
          @Fin.insertNth 1 (fun _ => ℝ) k (0 : ℝ) y + Pi.single k 1 := by
        ext m
        by_cases hmk : m = k
        · subst hmk; simp
        · rcases Fin.exists_succAbove_eq hmk with ⟨l, rfl⟩
          simp
      rw [hshift, hper (@Fin.insertNth 1 (fun _ => ℝ) k (0 : ℝ) y) k]
    change (∫ y in Set.Icc ((0 : Vec2) ∘ k.succAbove) ((fun _ => (1 : ℝ)) ∘ k.succAbove),
        F k (@Fin.insertNth 1 (fun _ => ℝ) k 1 y)) -
      (∫ y in Set.Icc ((0 : Vec2) ∘ k.succAbove) ((fun _ => (1 : ℝ)) ∘ k.succAbove),
        F k (@Fin.insertNth 1 (fun _ => ℝ) k 0 y)) = 0
    simp_rw [hface, sub_self]
  · simp [F, hk]

theorem jacMat2_eq_zero_of_notMem_tsupport {φ : Vec2 → Vec2} {x : Vec2}
    (hx : x ∉ tsupport φ) : jacMat2 φ x = 0 := by
  have hopen_compl : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  have hev : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen_compl.mem_nhds hx] with y hy
    by_contra hne
    exact hy (subset_tsupport φ hne)
  ext i j
  have hevi : (fun y : Vec2 => φ y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
    hev.mono fun y hy => by simp [hy]
  simp [jacMat2, hevi.fderiv_eq]

/-- Every coordinate entry of `jacMat2 φ` integrates to `0` over `Ω` for a compactly supported
$C^1$ vector field `φ` with `tsupport φ ⊆ Ω`. -/
theorem integral_jacMat2_domain_entry_eq_zero {Ω : Set Vec2} {φ : Vec2 → Vec2}
    (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (htsub : tsupport φ ⊆ Ω)
    (i j : Fin 2) :
    ∫ x in Ω, jacMat2 φ x i j = 0 := by
  have hcont_entry : Continuous (fun x : Vec2 => jacMat2 φ x i j) := by
    have hproj : Continuous (fun M : Mat2 => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hproj.comp (continuous_jacMat2 hφ)
  have hcs_entry : HasCompactSupport (fun x : Vec2 => jacMat2 φ x i j) := by
    apply HasCompactSupport.of_support_subset_isCompact hcs
    intro x hx
    by_contra hnot
    exact hx (by simp [jacMat2_eq_zero_of_notMem_tsupport hnot])
  have hint_full : Integrable (fun x : Vec2 => jacMat2 φ x i j) :=
    hcont_entry.integrable_of_hasCompactSupport hcs_entry
  -- Reduce the integral over `Ω` to the full-space integral and then to a large box `[-R, R]²`.
  have heq_full : (∫ x in Ω, jacMat2 φ x i j) = ∫ x : Vec2, jacMat2 φ x i j := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hnot : x ∉ tsupport φ := fun hmem => hx (htsub hmem)
    simp [jacMat2_eq_zero_of_notMem_tsupport hnot]
  rw [heq_full]
  rcases hcs.isCompact.isBounded.subset_closedBall (0 : Vec2) with ⟨R, hsub_ball⟩
  set M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  let a : Vec2 := fun _ => -M
  let b : Vec2 := fun _ => M
  have hsub_Ioo : tsupport φ ⊆ Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (-M) M) := by
    intro x hx k _
    have hnorm : ‖x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball hx
    have hxk : |x k| ≤ R := (norm_le_pi_norm x k).trans hnorm
    have hlt : R < M := by
      dsimp [M]
      linarith [le_max_left R 0]
    rw [abs_le] at hxk
    exact ⟨by linarith, by linarith⟩
  have hsub_Icc : tsupport φ ⊆ Set.Icc a b := by
    intro x hx
    have h := hsub_Ioo hx
    exact ⟨fun k => le_of_lt (h k trivial).1, fun k => le_of_lt (h k trivial).2⟩
  have heq_box : (∫ x : Vec2, jacMat2 φ x i j) = ∫ x in Set.Icc a b, jacMat2 φ x i j := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hnot : x ∉ tsupport φ := fun hmem => hx (hsub_Icc hmem)
    simp [jacMat2_eq_zero_of_notMem_tsupport hnot]
  rw [heq_box]
  have hci : ContDiff ℝ 1 (fun x : Vec2 => φ x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff.comp hφ
  let F : Fin 2 → Vec2 → ℝ := fun k x => if k = j then φ x i else 0
  let F' : Fin 2 → Vec2 → (Vec2 →L[ℝ] ℝ) :=
    fun k x => if k = j then fderiv ℝ (fun y => φ y i) x else 0
  have hle : a ≤ b := fun _ => by dsimp [a, b]; linarith
  have Hc : ∀ k : Fin 2, ContinuousOn (F k) (Set.Icc a b) := by
    intro k
    by_cases hk : k = j
    · simp only [F, hk, ↓reduceIte]; exact hci.continuous.continuousOn
    · simp only [F, hk, ↓reduceIte]; exact continuousOn_const
  have Hd : ∀ x ∈ (Set.pi Set.univ fun k : Fin 2 => Set.Ioo (a k) (b k)) \ (∅ : Set Vec2),
      ∀ k : Fin 2, HasFDerivAt (F k) (F' k x) x := by
    intro x _ k
    by_cases hk : k = j
    · simp only [F, F', hk, ↓reduceIte]; exact (hci.differentiable one_ne_zero x).hasFDerivAt
    · simp only [F, F', hk, ↓reduceIte]; exact hasFDerivAt_const (0 : ℝ) x
  have hsum : ∀ x : Vec2,
      (∑ k : Fin 2, F' k x (Pi.single k 1)) = jacMat2 φ x i j := by
    intro x
    fin_cases j <;> simp [F', jacMat2, Fin.sum_univ_two]
  have Hi : IntegrableOn (fun x : Vec2 => ∑ k : Fin 2, F' k x (Pi.single k 1)) (Set.Icc a b) := by
    simp_rw [hsum]
    exact hint_full.integrableOn
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (n := 1) (a := a) (b := b) hle F F' ∅ Set.countable_empty Hc Hd Hi
  simp_rw [hsum] at hdiv
  rw [hdiv]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hfront_zero : ∀ y : Fin 1 → ℝ, F k (@Fin.insertNth 1 (fun _ => ℝ) k (b k) y) = 0 := by
    intro y
    by_cases hk : k = j
    · subst hk
      simp only [F, ↓reduceIte]
      have hnot : @Fin.insertNth 1 (fun _ => ℝ) k (b k) y ∉ tsupport φ := by
        intro hmem
        have hlt := (hsub_Ioo hmem k trivial).2
        simp [b, Fin.insertNth] at hlt
      have hzero : φ (@Fin.insertNth 1 (fun _ => ℝ) k (b k) y) = 0 := by
        by_contra hne
        exact hnot (subset_tsupport φ hne)
      rw [hzero]; rfl
    · simp [F, hk]
  have hback_zero : ∀ y : Fin 1 → ℝ, F k (@Fin.insertNth 1 (fun _ => ℝ) k (a k) y) = 0 := by
    intro y
    by_cases hk : k = j
    · subst hk
      simp only [F, ↓reduceIte]
      have hnot : @Fin.insertNth 1 (fun _ => ℝ) k (a k) y ∉ tsupport φ := by
        intro hmem
        have hlt := (hsub_Ioo hmem k trivial).1
        simp [a, Fin.insertNth] at hlt
      have hzero : φ (@Fin.insertNth 1 (fun _ => ℝ) k (a k) y) = 0 := by
        by_contra hne
        exact hnot (subset_tsupport φ hne)
      rw [hzero]; rfl
    · simp [F, hk]
  change (∫ y in Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
      F k (@Fin.insertNth 1 (fun _ => ℝ) k (b k) y)) -
    (∫ y in Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
      F k (@Fin.insertNth 1 (fun _ => ℝ) k (a k) y)) = 0
  simp_rw [hfront_zero, hback_zero, integral_zero, sub_self]

/-- Real `2 × 2` arrays `Fin 2 → Fin 2 → ℝ`, carrying Mathlib's standard `Pi` normed, Borel, and
finite-dimensional instances for Bochner integration and Jensen's inequality. -/
abbrev Arr22 : Type := Fin 2 → Fin 2 → ℝ

def evalArr22CLM (i j : Fin 2) : Arr22 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) i)

@[simp]
theorem evalArr22CLM_apply (i j : Fin 2) (M : Arr22) :
    evalArr22CLM i j M = M i j := rfl

theorem continuous_mat2_entry (i j : Fin 2) : Continuous (fun M : Mat2 => M i j) := by
  change Continuous ((fun row : Fin 2 → ℝ => row j) ∘ (fun M : Mat2 => M i))
  exact (continuous_apply j).comp (continuous_apply i)

theorem continuous_jacMat2_entry {φ : Vec2 → Vec2} (hφ : ContDiff ℝ 1 φ) (i j : Fin 2) :
    Continuous (fun x : Vec2 => jacMat2 φ x i j) :=
  (continuous_mat2_entry i j).comp (continuous_jacMat2 hφ)

theorem convexOn_arr22_of_mat2 {f : Mat2 → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun M : Arr22 => f (Matrix.of M)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  dsimp only
  have heq : Matrix.of (a • x + b • y) = a • Matrix.of x + b • Matrix.of y := by
    ext i j; rfl
  rw [heq]
  exact hf.2 trivial trivial ha hb hab

theorem continuous_of_convexOn_univ {f : Mat2 → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Continuous f := by
  have hg : ConvexOn ℝ Set.univ (fun M : Arr22 => f (Matrix.of M)) := convexOn_arr22_of_mat2 hf
  have hcont_g : Continuous (fun M : Arr22 => f (Matrix.of M)) := by
    have hc : ContinuousOn (fun M : Arr22 => f (Matrix.of M)) (interior (Set.univ : Set Arr22)) :=
      hg.continuousOn_interior
    simpa [interior_univ, continuousOn_univ] using hc
  have hcont_un : Continuous (fun A : Mat2 => (fun i j => A i j : Arr22)) :=
    continuous_pi fun i => continuous_pi fun j => continuous_mat2_entry i j
  exact hcont_g.comp hcont_un

theorem integrableOn_comp_add_jacMat2_domain {Ω : Set Vec2} {φ : Vec2 → Vec2} {g : Mat2 → ℝ}
    (hg : Continuous g) (A : Mat2) (hlt_top : volume Ω ≠ ⊤)
    (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) :
    IntegrableOn (fun x : Vec2 => g (A + jacMat2 φ x)) Ω := by
  have hjac_cont : Continuous (fun x : Vec2 => A + jacMat2 φ x) :=
    continuous_const.add (continuous_jacMat2 hφ)
  have hdiff_int : IntegrableOn (fun x => g (A + jacMat2 φ x) - g A) Ω := by
    have hcs_diff : HasCompactSupport (fun x => g (A + jacMat2 φ x) - g A) := by
      apply HasCompactSupport.of_support_subset_isCompact hcs
      intro x hx
      by_contra hnot
      apply hx
      dsimp only
      rw [jacMat2_eq_zero_of_notMem_tsupport hnot, add_zero, sub_self]
    exact ((hg.comp hjac_cont).sub continuous_const).integrable_of_hasCompactSupport
      hcs_diff |>.integrableOn
  have hconst_int : IntegrableOn (fun _ : Vec2 => g A) Ω :=
    integrableOn_const (hs := hlt_top)
  convert hdiff_int.add hconst_int using 1
  ext x
  simp

/-- Every globally convex function `f : ℝ^{2×2} → ℝ` is periodic-quasiconvex (Jensen's inequality). -/
theorem IsPeriodicQuasiconvex.of_convexOn {f : Mat2 → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsPeriodicQuasiconvex f := by
  have hf_cont : Continuous f := continuous_of_convexOn_univ hf
  have hg_cvx : ConvexOn ℝ Set.univ (fun M : Arr22 => f (Matrix.of M)) := convexOn_arr22_of_mat2 hf
  have hg_cont : Continuous (fun M : Arr22 => f (Matrix.of M)) := by
    have hc := hg_cvx.continuousOn_interior
    simpa [interior_univ, continuousOn_univ] using hc
  intro A φ hφ hper
  let Φ : Vec2 → Arr22 := fun x i j => (A + jacMat2 φ x) i j
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_mat2_entry i j).comp (continuous_const.add (continuous_jacMat2 hφ))
  have hfi : IntegrableOn Φ unitSquare :=
    hΦ_cont.continuousOn.integrableOn_compact isCompact_unitSquare
  have hgi : IntegrableOn ((fun M : Arr22 => f (Matrix.of M)) ∘ Φ) unitSquare :=
    (hg_cont.comp hΦ_cont).continuousOn.integrableOn_compact isCompact_unitSquare
  have h0 : volume unitSquare ≠ 0 := by rw [volume_unitSquare]; exact one_ne_zero
  have ht : volume unitSquare ≠ ⊤ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
  have hjensen := hg_cvx.map_set_average_le hg_cont.continuousOn isClosed_univ h0 ht
    (Eventually.of_forall fun _ => trivial) hfi hgi
  have havg_x : (⨍ x in unitSquare, Φ x) = (fun i j => A i j) := by
    rw [MeasureTheory.setAverage_eq, Measure.real_def, volume_unitSquare, ENNReal.toReal_one,
      inv_one, one_smul]
    ext i j
    have hcomm := (evalArr22CLM i j).integral_comp_comm hfi
    rw [evalArr22CLM_apply] at hcomm
    rw [← hcomm]
    change ∫ x in unitSquare, (A i j + jacMat2 φ x i j) = A i j
    have hc : IntegrableOn (fun _ : Vec2 => A i j) unitSquare := integrableOn_const (hs := ht)
    have hj : IntegrableOn (fun x : Vec2 => jacMat2 φ x i j) unitSquare :=
      (continuous_jacMat2_entry hφ i j).continuousOn.integrableOn_compact isCompact_unitSquare
    rw [integral_add hc hj, setIntegral_const, Measure.real_def, volume_unitSquare,
      ENNReal.toReal_one, one_smul, integral_jacMat2_unitSquare_entry_eq_zero hφ hper i j, add_zero]
  rw [havg_x, MeasureTheory.setAverage_eq, Measure.real_def, volume_unitSquare,
    ENNReal.toReal_one, inv_one, one_smul] at hjensen
  exact hjensen

/-- Every globally convex function `f : ℝ^{2×2} → ℝ` is Morrey-quasiconvex (Jensen's inequality). -/
theorem IsMorreyQuasiconvex.of_convexOn {f : Mat2 → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsMorreyQuasiconvex f := by
  have hf_cont : Continuous f := continuous_of_convexOn_univ hf
  have hg_cvx : ConvexOn ℝ Set.univ (fun M : Arr22 => f (Matrix.of M)) := convexOn_arr22_of_mat2 hf
  have hg_cont : Continuous (fun M : Arr22 => f (Matrix.of M)) := by
    have hc := hg_cvx.continuousOn_interior
    simpa [interior_univ, continuousOn_univ] using hc
  intro Ω A φ _ hne0 hlt_top hφ hcs htsub
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hne0 hlt_top
  let Φ : Vec2 → Arr22 := fun x i j => (A + jacMat2 φ x) i j
  have hfi : IntegrableOn Φ Ω := by
    have hdiff_int : IntegrableOn (fun x : Vec2 => (fun i j => jacMat2 φ x i j : Arr22)) Ω := by
      have hcs_j : HasCompactSupport (fun x : Vec2 => (fun i j => jacMat2 φ x i j : Arr22)) := by
        apply HasCompactSupport.of_support_subset_isCompact hcs
        intro x hx
        by_contra hnot
        apply hx
        ext i j
        simp [jacMat2_eq_zero_of_notMem_tsupport hnot]
      have hc_j : Continuous (fun x : Vec2 => (fun i j => jacMat2 φ x i j : Arr22)) :=
        continuous_pi fun i => continuous_pi fun j => continuous_jacMat2_entry hφ i j
      exact (hc_j.integrable_of_hasCompactSupport hcs_j).integrableOn
    have hconst_int : IntegrableOn (fun _ : Vec2 => (fun i j => A i j : Arr22)) Ω :=
      integrableOn_const (hs := hlt_top)
    convert hconst_int.add hdiff_int using 1
    ext x i j
    rfl
  have hgi : IntegrableOn ((fun M : Arr22 => f (Matrix.of M)) ∘ Φ) Ω :=
    integrableOn_comp_add_jacMat2_domain hf_cont A hlt_top hφ hcs
  have hjensen := hg_cvx.map_set_average_le hg_cont.continuousOn isClosed_univ hne0 hlt_top
    (Eventually.of_forall fun _ => trivial) hfi hgi
  have havg_x : (⨍ x in Ω, Φ x) = (fun i j => A i j) := by
    rw [MeasureTheory.setAverage_eq, Measure.real_def]
    ext i j
    simp only [Pi.smul_apply, smul_eq_mul]
    have hcomm := (evalArr22CLM i j).integral_comp_comm hfi
    rw [evalArr22CLM_apply] at hcomm
    rw [← hcomm]
    change (volume Ω).toReal⁻¹ * ∫ x in Ω, (A i j + jacMat2 φ x i j) = A i j
    have hc : IntegrableOn (fun _ : Vec2 => A i j) Ω := integrableOn_const (hs := hlt_top)
    have hj : IntegrableOn (fun x : Vec2 => jacMat2 φ x i j) Ω := by
      have hcs_j : HasCompactSupport (fun x : Vec2 => jacMat2 φ x i j) := by
        apply HasCompactSupport.of_support_subset_isCompact hcs
        intro x hx
        by_contra hnot
        exact hx (by simp [jacMat2_eq_zero_of_notMem_tsupport hnot])
      exact (continuous_jacMat2_entry hφ i j).integrable_of_hasCompactSupport hcs_j |>.integrableOn
    rw [integral_add hc hj, setIntegral_const, Measure.real_def, smul_eq_mul,
      integral_jacMat2_domain_entry_eq_zero hφ hcs htsub i j, add_zero,
      inv_mul_cancel_left₀ (ne_of_gt hvol_pos)]
  rw [havg_x, MeasureTheory.setAverage_eq, Measure.real_def, smul_eq_mul] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hvol_pos)
  rwa [mul_inv_cancel_left₀ (ne_of_gt hvol_pos)] at hmul

theorem IsPeriodicQuasiconvex.smul {f : Mat2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsPeriodicQuasiconvex f) :
    IsPeriodicQuasiconvex (fun A => c * f A) := by
  intro A φ hφ hper
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hf A φ hφ hper) hc

theorem IsMorreyQuasiconvex.smul {f : Mat2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsMorreyQuasiconvex f) :
    IsMorreyQuasiconvex (fun A => c * f A) := by
  intro Ω A φ hopen hne0 hlt_top hφ hcs htsub
  rw [integral_const_mul, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf Ω A φ hopen hne0 hlt_top hφ hcs htsub) hc

theorem IsPeriodicQuasiconvex.add {f g : Mat2 → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsPeriodicQuasiconvex f) (hg : IsPeriodicQuasiconvex g) :
    IsPeriodicQuasiconvex (fun A => f A + g A) := by
  intro A φ hφ hper
  have hjac_cont : Continuous (fun x : Vec2 => A + jacMat2 φ x) :=
    continuous_const.add (continuous_jacMat2 hφ)
  have hfi : IntegrableOn (fun x => f (A + jacMat2 φ x)) unitSquare :=
    (hf_cont.comp hjac_cont).continuousOn.integrableOn_compact isCompact_unitSquare
  have hgi : IntegrableOn (fun x => g (A + jacMat2 φ x)) unitSquare :=
    (hg_cont.comp hjac_cont).continuousOn.integrableOn_compact isCompact_unitSquare
  rw [integral_add hfi hgi]
  exact add_le_add (hf A φ hφ hper) (hg A φ hφ hper)

theorem IsMorreyQuasiconvex.add {f g : Mat2 → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsMorreyQuasiconvex f) (hg : IsMorreyQuasiconvex g) :
    IsMorreyQuasiconvex (fun A => f A + g A) := by
  intro Ω A φ hopen hne0 hlt_top hφ hcs htsub
  have hfi := integrableOn_comp_add_jacMat2_domain hf_cont A hlt_top hφ hcs
  have hgi := integrableOn_comp_add_jacMat2_domain hg_cont A hlt_top hφ hcs
  rw [mul_add, integral_add hfi hgi]
  exact add_le_add
    (hf Ω A φ hopen hne0 hlt_top hφ hcs htsub)
    (hg Ω A φ hopen hne0 hlt_top hφ hcs htsub)

theorem IsPeriodicQuasiconvex.sup_max {f g : Mat2 → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsPeriodicQuasiconvex f) (hg : IsPeriodicQuasiconvex g) :
    IsPeriodicQuasiconvex (fun A => max (f A) (g A)) := by
  intro A φ hφ hper
  have hjac_cont : Continuous (fun x : Vec2 => A + jacMat2 φ x) :=
    continuous_const.add (continuous_jacMat2 hφ)
  have hfi : IntegrableOn (fun x => f (A + jacMat2 φ x)) unitSquare :=
    (hf_cont.comp hjac_cont).continuousOn.integrableOn_compact isCompact_unitSquare
  have hgi : IntegrableOn (fun x => g (A + jacMat2 φ x)) unitSquare :=
    (hg_cont.comp hjac_cont).continuousOn.integrableOn_compact isCompact_unitSquare
  have hmi : IntegrableOn (fun x => max (f (A + jacMat2 φ x)) (g (A + jacMat2 φ x))) unitSquare :=
    ((hf_cont.max hg_cont).comp hjac_cont).continuousOn.integrableOn_compact isCompact_unitSquare
  refine max_le ?_ ?_
  · exact (hf A φ hφ hper).trans
      (setIntegral_mono_on hfi hmi measurableSet_unitSquare fun x _ => le_max_left _ _)
  · exact (hg A φ hφ hper).trans
      (setIntegral_mono_on hgi hmi measurableSet_unitSquare fun x _ => le_max_right _ _)

theorem IsMorreyQuasiconvex.sup_max {f g : Mat2 → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsMorreyQuasiconvex f) (hg : IsMorreyQuasiconvex g) :
    IsMorreyQuasiconvex (fun A => max (f A) (g A)) := by
  intro Ω A φ hopen hne0 hlt_top hφ hcs htsub
  have hvol_nn : 0 ≤ (volume Ω).toReal := ENNReal.toReal_nonneg
  have hfi := integrableOn_comp_add_jacMat2_domain hf_cont A hlt_top hφ hcs
  have hgi := integrableOn_comp_add_jacMat2_domain hg_cont A hlt_top hφ hcs
  have hmi := integrableOn_comp_add_jacMat2_domain (hf_cont.max hg_cont) A hlt_top hφ hcs
  rw [mul_max_of_nonneg _ _ hvol_nn]
  refine max_le ?_ ?_
  · exact (hf Ω A φ hopen hne0 hlt_top hφ hcs htsub).trans
      (setIntegral_mono_on hfi hmi hopen.measurableSet fun x _ => le_max_left _ _)
  · exact (hg Ω A φ hopen hne0 hlt_top hφ hcs htsub).trans
      (setIntegral_mono_on hgi hmi hopen.measurableSet fun x _ => le_max_right _ _)

/-- Continuous linear map `y ↦ R.mulVec y` on `Vec2`. -/
noncomputable def mulVecCLM2 (R : Mat2) : Vec2 →L[ℝ] Vec2 :=
  (Matrix.toLin' R).toContinuousLinearMap

@[simp]
theorem mulVecCLM2_apply (R : Mat2) (y : Vec2) :
    mulVecCLM2 R y = R.mulVec y := rfl

theorem det_mulVecCLM2 (R : Mat2) :
    (mulVecCLM2 R).det = R.det := by
  change LinearMap.det (Matrix.toLin' R) = R.det
  exact LinearMap.det_toLin' R

/-- Chain rule for right linear domain transformations: `D(y ↦ φ(R y))(y) = Dφ(R y) · R`. -/
theorem jacMat2_comp_mulVec_right (R : Mat2) {φ : Vec2 → Vec2} {y : Vec2}
    (hφ : DifferentiableAt ℝ φ (R.mulVec y)) :
    jacMat2 (fun z : Vec2 => φ (R.mulVec z)) y = jacMat2 φ (R.mulVec y) * R := by
  ext i j
  have hφi : DifferentiableAt ℝ (fun w : Vec2 => φ w i) (R.mulVec y) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).differentiableAt).comp
      (R.mulVec y) hφ
  have hcomp : HasFDerivAt (fun z : Vec2 => φ (R.mulVec z) i)
      ((fderiv ℝ (fun w : Vec2 => φ w i) (R.mulVec y)).comp (mulVecCLM2 R)) y :=
    hφi.hasFDerivAt.comp y (mulVecCLM2 R).hasFDerivAt
  have hvec : R.mulVec (Pi.single j (1 : ℝ)) =
      R 0 j • (Pi.single 0 (1 : ℝ) : Vec2) + R 1 j • (Pi.single 1 (1 : ℝ) : Vec2) := by
    ext k
    fin_cases k <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [jacMat2, Matrix.of_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    mulVecCLM2_apply, hvec, map_add, map_smul, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Right multiplication `A ↦ f (A * R)` preserves `IsMorreyQuasiconvex` for every invertible
`2 × 2` matrix `R` (`R.det ≠ 0`). -/
theorem IsMorreyQuasiconvex.comp_mul_right_of_det_ne_zero {f : Mat2 → ℝ}
    (hf : IsMorreyQuasiconvex f) {R : Mat2} (hR : R.det ≠ 0) :
    IsMorreyQuasiconvex (fun A => f (A * R)) := by
  have hdet_lin : LinearMap.det (Matrix.toLin' R) ≠ 0 := by rwa [LinearMap.det_toLin']
  let eR : Vec2 ≃L[ℝ] Vec2 := ((Matrix.toLin' R).equivOfDetNeZero hdet_lin).toContinuousLinearEquiv
  have heR_apply : ∀ y : Vec2, eR y = R.mulVec y := fun _ => rfl
  have heR_coe : (eR : Vec2 →L[ℝ] Vec2) = mulVecCLM2 R := by ext y i; rfl
  have habs_pos : 0 < |R.det| := abs_pos.mpr hR
  intro Ω A φ hopen hne0 hlt_top hφ hcs htsub
  let Ω' : Set Vec2 := eR ⁻¹' Ω
  have himg : eR '' Ω' = Ω := eR.image_preimage Ω
  have hopen' : IsOpen Ω' := hopen.preimage eR.continuous
  have hvol_rel : volume Ω = ENNReal.ofReal |R.det| * volume Ω' := by
    calc volume Ω = volume (eR '' Ω') := by rw [himg]
      _ = ENNReal.ofReal |LinearMap.det (eR : Vec2 →ₗ[ℝ] Vec2)| * volume Ω' :=
          Measure.addHaar_image_continuousLinearEquiv volume eR Ω'
      _ = ENNReal.ofReal |R.det| * volume Ω' := by
          have hd : LinearMap.det (eR : Vec2 →ₗ[ℝ] Vec2) = R.det := LinearMap.det_toLin' R
          rw [hd]
  have hofReal_ne0 : ENNReal.ofReal |R.det| ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr habs_pos
  have hofReal_ne_top : ENNReal.ofReal |R.det| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hne0' : volume Ω' ≠ 0 := by
    intro h0
    apply hne0
    rw [hvol_rel, h0, mul_zero]
  have hlt_top' : volume Ω' ≠ ⊤ := by
    intro htop
    apply hlt_top
    rw [hvol_rel, htop, ENNReal.mul_top hofReal_ne0]
  let ψ : Vec2 → Vec2 := φ ∘ eR
  have hψ_diff : ContDiff ℝ 1 ψ := hφ.comp eR.contDiff
  have hψ_cs : HasCompactSupport ψ := hcs.comp_homeomorph eR.toHomeomorph
  have hψ_tsub : tsupport ψ ⊆ Ω' := by
    have hclosed : IsClosed (eR ⁻¹' tsupport φ) := (isClosed_tsupport φ).preimage eR.continuous
    have hsub_sup : Function.support ψ ⊆ eR ⁻¹' tsupport φ :=
      fun z hz => subset_tsupport φ hz
    exact (closure_minimal hsub_sup hclosed).trans (Set.preimage_mono htsub)
  have hqc := hf Ω' (A * R) ψ hopen' hne0' hlt_top' hψ_diff hψ_cs hψ_tsub
  have hjac_ψ : ∀ y : Vec2, A * R + jacMat2 ψ y = (A + jacMat2 φ (eR y)) * R := by
    intro y
    have hdiff_at : DifferentiableAt ℝ φ (R.mulVec y) :=
      (hφ.differentiable one_ne_zero) (R.mulVec y)
    change A * R + jacMat2 (fun z => φ (R.mulVec z)) y = (A + jacMat2 φ (R.mulVec y)) * R
    rw [jacMat2_comp_mulVec_right R hdiff_at, Matrix.add_mul]
  simp_rw [hjac_ψ] at hqc
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (s := Ω') (f := eR) (f' := fun _ => (eR : Vec2 →L[ℝ] Vec2))
    hopen'.measurableSet
    (fun y _ => (eR : Vec2 →L[ℝ] Vec2).hasFDerivAt.hasFDerivWithinAt)
    eR.injective.injOn
    (fun x : Vec2 => f ((A + jacMat2 φ x) * R))
  rw [himg] at hchg
  simp only [heR_coe, det_mulVecCLM2, smul_eq_mul, integral_const_mul] at hchg
  have htoReal : (volume Ω).toReal = |R.det| * (volume Ω').toReal := by
    rw [hvol_rel, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt habs_pos)]
  rw [htoReal, hchg, mul_assoc]
  exact mul_le_mul_of_nonneg_left hqc (le_of_lt habs_pos)

/-- If `R.det = 0`, then `(X - Y) * R` always has determinant `0` (hence rank at most one), so any
rank-one convex function `f` becomes globally convex after right-multiplying its argument by `R`. -/
theorem convexOn_comp_mul_right_of_det_eq_zero {f : Mat2 → ℝ}
    (hf : IsRankOneConvex f) {R : Mat2} (hR : R.det = 0) :
    ConvexOn ℝ Set.univ (fun A => f (A * R)) := by
  refine ⟨convex_univ, ?_⟩
  intro A _ B _ a b ha hb hab
  dsimp only
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha1 : a ≤ 1 := by linarith
  have hrank : IsRankOne (A * R - B * R) := by
    rw [isRankOne_iff_det_eq_zero, ← Matrix.sub_mul, Matrix.det_mul, hR, mul_zero]
  have hseg : (a • A + (1 - a) • B) * R = a • (A * R) + (1 - a) • (B * R) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
  rw [hseg]
  simpa [smul_eq_mul] using hf hrank ha ha1

/-- Full unrestricted two-sided matrix multiplication covariance: if `f : ℝ^{2×2} → ℝ` is both
rank-one convex and Morrey-quasiconvex, then `A ↦ f (L * A * R)` is Morrey-quasiconvex for **every**
pair of `2 × 2` matrices `L, R` (invertible or singular). -/
theorem IsMorreyQuasiconvex.comp_mul_left_right_of_isRankOneConvex {f : Mat2 → ℝ}
    (hrc : IsRankOneConvex f) (hqc : IsMorreyQuasiconvex f) (L R : Mat2) :
    IsMorreyQuasiconvex (fun A => f (L * A * R)) := by
  by_cases hR : R.det = 0
  · have hrc_L : IsRankOneConvex (fun B => f (L * B)) := by
      simpa only [Matrix.mul_one] using hrc.comp_mul_left_right L 1
    have hcvx : ConvexOn ℝ Set.univ (fun A => f (L * (A * R))) :=
      convexOn_comp_mul_right_of_det_eq_zero hrc_L hR
    simpa only [Matrix.mul_assoc] using IsMorreyQuasiconvex.of_convexOn hcvx
  · have hqc_R : IsMorreyQuasiconvex (fun B => f (B * R)) :=
      hqc.comp_mul_right_of_det_ne_zero hR
    simpa only [Matrix.mul_assoc] using hqc_R.comp_mul_left L

/-! ### Planar Determinant Null-Lagrangian Identity -/

/-- Auxiliary $C^2$ divergence-theorem formula for `∫_{[a, b]} det(Dψ(x)) dx` via the vector field
`V(x) = (ψ₀(x) ∂₁ψ₁(x), -ψ₀(x) ∂₀ψ₁(x))` and Schwarz symmetry of second derivatives. -/
theorem integral_det_jacMat2_box_of_contDiff_two {ψ : Vec2 → Vec2}
    (hψ : ContDiff ℝ 2 ψ) {a b : Vec2} (hle : a ≤ b) :
    (∫ x in Set.Icc a b, (jacMat2 ψ x).det) =
      ((∫ y in Set.Icc (a ∘ (0 : Fin 2).succAbove) (b ∘ (0 : Fin 2).succAbove),
          ψ (@Fin.insertNth 1 (fun _ => ℝ) 0 (b 0) y) 0 *
            jacMat2 ψ (@Fin.insertNth 1 (fun _ => ℝ) 0 (b 0) y) 1 1) -
        (∫ y in Set.Icc (a ∘ (0 : Fin 2).succAbove) (b ∘ (0 : Fin 2).succAbove),
          ψ (@Fin.insertNth 1 (fun _ => ℝ) 0 (a 0) y) 0 *
            jacMat2 ψ (@Fin.insertNth 1 (fun _ => ℝ) 0 (a 0) y) 1 1)) +
      ((∫ y in Set.Icc (a ∘ (1 : Fin 2).succAbove) (b ∘ (1 : Fin 2).succAbove),
          -(ψ (@Fin.insertNth 1 (fun _ => ℝ) 1 (b 1) y) 0 *
            jacMat2 ψ (@Fin.insertNth 1 (fun _ => ℝ) 1 (b 1) y) 1 0)) -
        (∫ y in Set.Icc (a ∘ (1 : Fin 2).succAbove) (b ∘ (1 : Fin 2).succAbove),
          -(ψ (@Fin.insertNth 1 (fun _ => ℝ) 1 (a 1) y) 0 *
            jacMat2 ψ (@Fin.insertNth 1 (fun _ => ℝ) 1 (a 1) y) 1 0))) := by
  have hψ0 : ContDiff ℝ 2 (fun x : Vec2 => ψ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.comp hψ
  have hψ1 : ContDiff ℝ 2 (fun x : Vec2 => ψ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.comp hψ
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  let g1 : Fin 2 → Vec2 → ℝ := fun j x => jacMat2 ψ x 1 j
  let g1' : Fin 2 → Vec2 → (Vec2 →L[ℝ] ℝ) := fun j x =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).comp
      (fderiv ℝ (fderiv ℝ (fun y : Vec2 => ψ y 1)) x)
  have hdg1 : ∀ (j : Fin 2) (x : Vec2), HasFDerivAt (g1 j) (g1' j x) x := by
    intro j x
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun y : Vec2 => ψ y 1)) x :=
      (hψ1.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp x hd2.hasFDerivAt
  let V : Fin 2 → Vec2 → ℝ := fun k x =>
    if k = 0 then ψ x 0 * g1 1 x else -(ψ x 0 * g1 0 x)
  let V' : Fin 2 → Vec2 → (Vec2 →L[ℝ] ℝ) := fun k x =>
    if k = 0 then
      ψ x 0 • g1' 1 x + g1 1 x • fderiv ℝ (fun y : Vec2 => ψ y 0) x
    else
      -(ψ x 0 • g1' 0 x + g1 0 x • fderiv ℝ (fun y : Vec2 => ψ y 0) x)
  have Hc : ∀ k : Fin 2, ContinuousOn (V k) (Set.Icc a b) := by
    intro k
    fin_cases k
    · change ContinuousOn (fun x => ψ x 0 * jacMat2 ψ x 1 1) (Set.Icc a b)
      exact (hψ0.continuous.mul (continuous_jacMat2_entry hψ_c1 1 1)).continuousOn
    · change ContinuousOn (fun x => -(ψ x 0 * jacMat2 ψ x 1 0)) (Set.Icc a b)
      exact (hψ0.continuous.mul (continuous_jacMat2_entry hψ_c1 1 0)).neg.continuousOn
  have Hd : ∀ x ∈ (Set.pi Set.univ fun k : Fin 2 => Set.Ioo (a k) (b k)) \ (∅ : Set Vec2),
      ∀ k : Fin 2, HasFDerivAt (V k) (V' k x) x := by
    intro x _ k
    have hd0 : HasFDerivAt (fun y : Vec2 => ψ y 0) (fderiv ℝ (fun y : Vec2 => ψ y 0) x) x :=
      ((hψ0.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    fin_cases k
    · change HasFDerivAt (fun y => ψ y 0 * g1 1 y)
        (ψ x 0 • g1' 1 x + g1 1 x • fderiv ℝ (fun y : Vec2 => ψ y 0) x) x
      exact hd0.mul (hdg1 1 x)
    · change HasFDerivAt (fun y => -(ψ y 0 * g1 0 y))
        (-(ψ x 0 • g1' 0 x + g1 0 x • fderiv ℝ (fun y : Vec2 => ψ y 0) x)) x
      exact (hd0.mul (hdg1 0 x)).neg
  have hsum : ∀ x : Vec2,
      (∑ k : Fin 2, V' k x (Pi.single k 1)) = (jacMat2 ψ x).det := by
    intro x
    have hsymm : fderiv ℝ (fderiv ℝ (fun y : Vec2 => ψ y 1)) x (Pi.single 0 1) (Pi.single 1 1) =
        fderiv ℝ (fderiv ℝ (fun y : Vec2 => ψ y 1)) x (Pi.single 1 1) (Pi.single 0 1) :=
      (hψ1.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (Pi.single 0 1) (Pi.single 1 1)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [Fin.sum_univ_two, det_mat2]
    simp only [V', g1, g1', jacMat2, Matrix.of_apply, h10, ↓reduceIte, _root_.add_apply,
      _root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    linarith [congrArg (fun t => ψ x 0 * t) hsymm]
  have hdet_cont : Continuous (fun x : Vec2 => (jacMat2 ψ x).det) := by
    simp_rw [det_mat2]
    exact ((continuous_jacMat2_entry hψ_c1 0 0).mul (continuous_jacMat2_entry hψ_c1 1 1)).sub
      ((continuous_jacMat2_entry hψ_c1 0 1).mul (continuous_jacMat2_entry hψ_c1 1 0))
  have Hi : IntegrableOn (fun x : Vec2 => ∑ k : Fin 2, V' k x (Pi.single k 1)) (Set.Icc a b) := by
    simp_rw [hsum]
    exact hdet_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (n := 1) (a := a) (b := b) hle V V' ∅ Set.countable_empty Hc Hd Hi
  simp_rw [hsum] at hdiv
  rw [hdiv, Fin.sum_univ_two]
  rfl

/-- Componentwise normed bump mollification of a planar vector field `g : ℝ² → ℝ²`. -/
noncomputable def bumpMollify2 (ρ : ContDiffBump (0 : Vec2)) (g : Vec2 → Vec2) : Vec2 → Vec2 :=
  fun x i => (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => g y i)) x

theorem contDiff_two_bumpMollify2 (ρ : ContDiffBump (0 : Vec2)) {g : Vec2 → Vec2}
    (hg : Continuous g) :
    ContDiff ℝ 2 (bumpMollify2 ρ g) := by
  rw [contDiff_pi]
  intro i
  have hgi : Continuous (fun y : Vec2 => g y i) := (continuous_apply i).comp hg
  have hsmooth : ContDiff ℝ ∞ (fun x => bumpMollify2 ρ g x i) :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.contDiff_normed hgi.locallyIntegrable
  exact hsmooth.of_le (by simp)

theorem jacMat2_bumpMollify2_eq_convolution (ρ : ContDiffBump (0 : Vec2)) {g : Vec2 → Vec2}
    (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g) (x : Vec2) (i j : Fin 2) :
    jacMat2 (bumpMollify2 ρ g) x i j =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => jacMat2 g y i j)) x := by
  have hgi : ContDiff ℝ 1 (fun y : Vec2 => g y i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff.comp hg
  have hcgi : HasCompactSupport (fun y : Vec2 => g y i) := by
    apply HasCompactSupport.of_support_subset_isCompact hcg
    intro y hy
    by_contra hnot
    have hzero : g y = 0 := by
      by_contra hne
      exact hnot (subset_tsupport g hne)
    exact hy (by simp [hzero])
  have hρ_loc : LocallyIntegrable (ρ.normed (volume : Measure Vec2)) (volume : Measure Vec2) :=
    (ρ.contDiff_normed (n := (1 : ℕ∞)) (μ := (volume : Measure Vec2))).continuous.locallyIntegrable
  have hfd := hcgi.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    hρ_loc hgi x
  have hcg_fd : HasCompactSupport (fderiv ℝ (fun y : Vec2 => g y i)) := hcgi.fderiv ℝ
  have hc_fd : Continuous (fderiv ℝ (fun y : Vec2 => g y i)) := hgi.continuous_fderiv one_ne_zero
  have heq_fn : (fun z : Vec2 => bumpMollify2 ρ g z i) =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => g y i) := rfl
  dsimp only [jacMat2, Matrix.of_apply]
  rw [heq_fn, hfd.fderiv]
  exact convolution_precompR_apply (L := ContinuousLinearMap.lsmul ℝ ℝ)
    hρ_loc hcg_fd hc_fd x (Pi.single j 1)

/-- Standard shrinking bump sequence `ρ_n` on `ℝ²` with `rOut = 1 / (n + 3) ≤ 1 / 3`. -/
noncomputable def stdBumpSeq2 (n : ℕ) : ContDiffBump (0 : Vec2) where
  rIn := 1 / (2 * ((n : ℝ) + 3))
  rOut := 1 / ((n : ℝ) + 3)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hpos]
    linarith

theorem stdBumpSeq2_rOut_le (n : ℕ) : (stdBumpSeq2 n).rOut ≤ 1 / 3 := by
  dsimp [stdBumpSeq2]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

theorem tendsto_stdBumpSeq2_rOut :
    Tendsto (fun n : ℕ => (stdBumpSeq2 n).rOut) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
  refine h.congr fun n => ?_
  dsimp [stdBumpSeq2, Function.comp]
  push_cast
  ring

/-- Dominated convergence of `∫_{[a, b]} det(D(ρ_n ⋆ g))` to `∫_{[a, b]} det(Dg)` for any
compactly supported $C^1$ planar field `g`. -/
theorem tendsto_integral_det_jacMat2_bumpMollify2_box {g : Vec2 → Vec2}
    (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g) (a b : Vec2) :
    Tendsto (fun n : ℕ => ∫ x in Set.Icc a b, (jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x).det)
      atTop (𝓝 (∫ x in Set.Icc a b, (jacMat2 g x).det)) := by
  have hcs_entry : ∀ i j : Fin 2, HasCompactSupport (fun y : Vec2 => jacMat2 g y i j) := by
    intro i j
    apply HasCompactSupport.of_support_subset_isCompact hcg
    intro y hy
    by_contra hnot
    exact hy (by simp [jacMat2_eq_zero_of_notMem_tsupport hnot])
  obtain ⟨C00, hC00⟩ := (hcs_entry 0 0).exists_bound_of_continuous (continuous_jacMat2_entry hg 0 0)
  obtain ⟨C01, hC01⟩ := (hcs_entry 0 1).exists_bound_of_continuous (continuous_jacMat2_entry hg 0 1)
  obtain ⟨C10, hC10⟩ := (hcs_entry 1 0).exists_bound_of_continuous (continuous_jacMat2_entry hg 1 0)
  obtain ⟨C11, hC11⟩ := (hcs_entry 1 1).exists_bound_of_continuous (continuous_jacMat2_entry hg 1 1)
  set C : ℝ := max (max (max C00 C01) (max C10 C11)) 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC_entry : ∀ (y : Vec2) (i j : Fin 2), |jacMat2 g y i j| ≤ C := by
    intro y i j
    fin_cases i <;> fin_cases j
    · exact (Real.norm_eq_abs _ ▸ hC00 y).trans
        ((le_max_left C00 C01).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (Real.norm_eq_abs _ ▸ hC01 y).trans
        ((le_max_right C00 C01).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (Real.norm_eq_abs _ ▸ hC10 y).trans
        ((le_max_left C10 C11).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · exact (Real.norm_eq_abs _ ▸ hC11 y).trans
        ((le_max_right C10 C11).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hmoll_bound : ∀ (n : ℕ) (x : Vec2) (i j : Fin 2),
      |jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x i j| ≤ 3 * C := by
    intro n x i j
    rw [jacMat2_bumpMollify2_eq_convolution (stdBumpSeq2 n) hg hcg x i j]
    have hdist : dist ((stdBumpSeq2 n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => jacMat2 g y i j) <| x) (jacMat2 g x i j) ≤ 2 * C := by
      apply (stdBumpSeq2 n).dist_normed_convolution_le
        (continuous_jacMat2_entry hg i j).aestronglyMeasurable
      intro y _
      rw [Real.dist_eq]
      calc |jacMat2 g y i j - jacMat2 g x i j|
          ≤ |jacMat2 g y i j| + |jacMat2 g x i j| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC_entry y i j) (hC_entry x i j)
        _ = 2 * C := by ring
    rw [Real.dist_eq] at hdist
    have hx := hC_entry x i j
    linarith [abs_sub_abs_le_abs_sub
      (((stdBumpSeq2 n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y => jacMat2 g y i j) x) (jacMat2 g x i j)]
  apply MeasureTheory.tendsto_integral_of_dominated_convergence
    (bound := fun _ : Vec2 => 2 * (3 * C) ^ 2)
  · intro n
    have hψ_c1 : ContDiff ℝ 1 (bumpMollify2 (stdBumpSeq2 n) g) :=
      (contDiff_two_bumpMollify2 (stdBumpSeq2 n) hg.continuous).of_le (by norm_num)
    have hcont : Continuous (fun x : Vec2 => (jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x).det) := by
      simp_rw [det_mat2]
      exact ((continuous_jacMat2_entry hψ_c1 0 0).mul (continuous_jacMat2_entry hψ_c1 1 1)).sub
        ((continuous_jacMat2_entry hψ_c1 0 1).mul (continuous_jacMat2_entry hψ_c1 1 0))
    exact hcont.aestronglyMeasurable
  · exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, det_mat2]
    have b00 := hmoll_bound n x 0 0
    have b01 := hmoll_bound n x 0 1
    have b10 := hmoll_bound n x 1 0
    have b11 := hmoll_bound n x 1 1
    calc |jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 0 0 *
            jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 1 1 -
          jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 0 1 *
            jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 1 0|
        ≤ |jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 0 0 *
            jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 1 1| +
          |jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 0 1 *
            jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 1 0| := abs_sub _ _
      _ = |jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 0 0| *
            |jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 1 1| +
          |jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 0 1| *
            |jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x 1 0| := by rw [abs_mul, abs_mul]
      _ ≤ (3 * C) * (3 * C) + (3 * C) * (3 * C) :=
          add_le_add (mul_le_mul b00 b11 (abs_nonneg _) (by positivity))
            (mul_le_mul b01 b10 (abs_nonneg _) (by positivity))
      _ = 2 * (3 * C) ^ 2 := by ring
  · filter_upwards with x
    have ht : ∀ i j : Fin 2,
        Tendsto (fun n : ℕ => jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x i j)
          atTop (𝓝 (jacMat2 g x i j)) := by
      intro i j
      simp_rw [jacMat2_bumpMollify2_eq_convolution _ hg hcg x i j]
      exact ContDiffBump.convolution_tendsto_right_of_continuous
        tendsto_stdBumpSeq2_rOut (continuous_jacMat2_entry hg i j) x
    simp_rw [det_mat2]
    exact ((ht 0 0).mul (ht 1 1)).sub ((ht 0 1).mul (ht 1 0))

/-- For any compactly supported $C^1$ planar map `φ` with `tsupport φ ⊆ Ω`,
`∫_Ω det(Dφ(x)) dx = 0`. -/
theorem integral_det_jacMat2_domain_eq_zero {Ω : Set Vec2} {φ : Vec2 → Vec2}
    (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (htsub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, (jacMat2 φ x).det = 0 := by
  have heq_full : (∫ x in Ω, (jacMat2 φ x).det) = ∫ x : Vec2, (jacMat2 φ x).det := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hnot : x ∉ tsupport φ := fun hmem => hx (htsub hmem)
    simp [jacMat2_eq_zero_of_notMem_tsupport hnot]
  rw [heq_full]
  rcases hcs.isCompact.isBounded.subset_closedBall (0 : Vec2) with ⟨R, hsub_ball⟩
  set M : ℝ := max R 0 + 1
  let a : Vec2 := fun _ => -(M + 1)
  let b : Vec2 := fun _ => M + 1
  have hle : a ≤ b := fun _ => by dsimp [a, b, M]; linarith [le_max_right R 0]
  have hsub_M : ∀ x ∈ tsupport φ, ∀ k : Fin 2, |x k| < M := by
    intro x hx k
    have hnorm : ‖x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball hx
    have hxk : |x k| ≤ R := (norm_le_pi_norm x k).trans hnorm
    dsimp [M]
    linarith [le_max_left R 0]
  have hsub_Icc : tsupport φ ⊆ Set.Icc a b := by
    intro x hx
    constructor <;> intro k
    · have h := (abs_lt.mp (hsub_M x hx k)).1; dsimp [a]; linarith
    · have h := (abs_lt.mp (hsub_M x hx k)).2; dsimp [b]; linarith
  have heq_box : (∫ x : Vec2, (jacMat2 φ x).det) = ∫ x in Set.Icc a b, (jacMat2 φ x).det := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hnot : x ∉ tsupport φ := fun hmem => hx (hsub_Icc hmem)
    simp [jacMat2_eq_zero_of_notMem_tsupport hnot]
  rw [heq_box]
  have hseq_zero : ∀ n : ℕ,
      (∫ x in Set.Icc a b, (jacMat2 (bumpMollify2 (stdBumpSeq2 n) φ) x).det) = 0 := by
    intro n
    rw [integral_det_jacMat2_box_of_contDiff_two
      (contDiff_two_bumpMollify2 (stdBumpSeq2 n) hφ.continuous) hle]
    have hvanish : ∀ (k : Fin 2) (c : ℝ), |c| = M + 1 →
        ∀ y : Fin 1 → ℝ, bumpMollify2 (stdBumpSeq2 n) φ (@Fin.insertNth 1 (fun _ => ℝ) k c y) 0 = 0 := by
      intro k c hc y
      let x₀ : Vec2 := @Fin.insertNth 1 (fun _ => ℝ) k c y
      have hx0_out : ∀ z ∈ Metric.ball x₀ (stdBumpSeq2 n).rOut, φ z 0 = 0 := by
        intro z hz
        have hdist : ‖z - x₀‖ < 1 / 3 := by
          have hr := stdBumpSeq2_rOut_le n
          rw [Metric.mem_ball, dist_eq_norm] at hz
          linarith
        have hzk : |z k - x₀ k| ≤ ‖z - x₀‖ := by
          simpa [Pi.sub_apply] using norm_le_pi_norm (z - x₀) k
        have hx0k : x₀ k = c := by simp [x₀]
        have habs_z : M < |z k| := by
          have h1 : |x₀ k| - |z k| ≤ |z k - x₀ k| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
          rw [hx0k, hc] at h1
          rw [hx0k] at hzk
          linarith
        have hnot : z ∉ tsupport φ := by
          intro hmem
          linarith [hsub_M z hmem k]
        have hzero : φ z = 0 := by
          by_contra hne
          exact hnot (subset_tsupport φ hne)
        simp [hzero]
      have hx0_self : φ x₀ 0 = 0 :=
        hx0_out x₀ (Metric.mem_ball_self (stdBumpSeq2 n).rOut_pos)
      dsimp [bumpMollify2]
      rw [ContDiffBump.normed_convolution_eq_right]
      · exact hx0_self
      · intro z hz; rw [hx0_out z hz, hx0_self]
    have hM1 : |M + 1| = M + 1 := abs_of_pos (by dsimp [M]; linarith [le_max_right R 0])
    have hM2 : |-(M + 1)| = M + 1 := by rw [abs_neg, hM1]
    simp_rw [hvanish 0 (b 0) hM1, hvanish 0 (a 0) hM2, hvanish 1 (b 1) hM1, hvanish 1 (a 1) hM2,
      zero_mul, neg_zero, integral_zero, sub_self, add_zero]
  have htend := tendsto_integral_det_jacMat2_bumpMollify2_box hφ hcs a b
  simp_rw [hseq_zero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

theorem jacMat2_periodic {φ : Vec2 → Vec2} (hper : IsUnitPeriodic φ) (x : Vec2) (k : Fin 2) :
    jacMat2 φ (x + Pi.single k 1) = jacMat2 φ x := by
  ext i j
  dsimp only [jacMat2, Matrix.of_apply]
  have hfn : (fun y : Vec2 => φ (y + Pi.single k 1) i) = (fun y : Vec2 => φ y i) := by
    ext y
    rw [hper y k]
  have htr : fderiv ℝ (fun y : Vec2 => φ (y + Pi.single k 1) i) x =
      fderiv ℝ (fun y : Vec2 => φ y i) (x + Pi.single k 1) :=
    fderiv_comp_add_right (f := fun y : Vec2 => φ y i) (Pi.single k (1 : ℝ))
  rw [← htr, hfn]

/-- For any unit-periodic $C^1$ planar map `φ`, `∫_{[0, 1]²} det(Dφ(x)) dx = 0`. -/
theorem integral_det_jacMat2_unitSquare_eq_zero {φ : Vec2 → Vec2}
    (hφ : ContDiff ℝ 1 φ) (hper : IsUnitPeriodic φ) :
    ∫ x in unitSquare, (jacMat2 φ x).det = 0 := by
  rw [unitSquare_eq_Icc]
  let χ : ContDiffBump (0 : Vec2) := ⟨4, 5, by norm_num, by norm_num⟩
  let g : Vec2 → Vec2 := fun x => (χ x) • φ x
  have hχ_c1 : ContDiff ℝ 1 (χ : Vec2 → ℝ) := χ.contDiff (n := (1 : ℕ∞))
  have hg_c1 : ContDiff ℝ 1 g := hχ_c1.smul hφ
  have hcg : HasCompactSupport g := χ.hasCompactSupport.smul_right
  have hg_eq_on_ball : ∀ z : Vec2, ‖z‖ < 4 → g z = φ z ∧ jacMat2 g z = jacMat2 φ z := by
    intro z hz
    have hopen_b : IsOpen (Metric.ball (0 : Vec2) 4) := Metric.isOpen_ball
    have hz_mem : z ∈ Metric.ball (0 : Vec2) 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hev : g =ᶠ[𝓝 z] φ := by
      filter_upwards [hopen_b.mem_nhds hz_mem] with w hw
      have hw_cb : w ∈ Metric.closedBall (0 : Vec2) χ.rIn :=
        Metric.ball_subset_closedBall hw
      dsimp [g]
      rw [χ.one_of_mem_closedBall hw_cb, one_smul]
    refine ⟨hev.eq_of_nhds, ?_⟩
    ext i j
    have hevi : (fun y : Vec2 => g y i) =ᶠ[𝓝 z] (fun y : Vec2 => φ y i) :=
      hev.mono fun y hy => congrFun hy i
    simp [jacMat2, hevi.fderiv_eq]
  have hbox_eq : (∫ x in Set.Icc (0 : Vec2) (fun _ => 1), (jacMat2 φ x).det) =
      ∫ x in Set.Icc (0 : Vec2) (fun _ => 1), (jacMat2 g x).det := by
    refine setIntegral_congr_fun isCompact_Icc.isClosed.measurableSet fun x hx => ?_
    have hnorm : ‖x‖ < 4 := by
      have hle1 : ‖x‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro m
        have hxm0 : (0 : ℝ) ≤ x m := hx.1 m
        have hxm1 : x m ≤ 1 := hx.2 m
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, hxm1⟩
      linarith
    rw [(hg_eq_on_ball x hnorm).2]
  rw [hbox_eq]
  have hle01 : (0 : Vec2) ≤ (fun _ => (1 : ℝ)) := fun _ => zero_le_one
  have hseq_zero : ∀ n : ℕ,
      (∫ x in Set.Icc (0 : Vec2) (fun _ => 1),
        (jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) x).det) = 0 := by
    intro n
    rw [integral_det_jacMat2_box_of_contDiff_two
      (contDiff_two_bumpMollify2 (stdBumpSeq2 n) hg_c1.continuous) hle01]
    have hface_eq : ∀ (k : Fin 2) (y : Fin 1 → ℝ),
        y ∈ Set.Icc ((0 : Vec2) ∘ k.succAbove) ((fun _ => (1 : ℝ)) ∘ k.succAbove) →
        bumpMollify2 (stdBumpSeq2 n) g (@Fin.insertNth 1 (fun _ => ℝ) k 1 y) 0 =
          bumpMollify2 (stdBumpSeq2 n) g (@Fin.insertNth 1 (fun _ => ℝ) k 0 y) 0 ∧
        ∀ j : Fin 2,
          jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) (@Fin.insertNth 1 (fun _ => ℝ) k 1 y) 1 j =
            jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) (@Fin.insertNth 1 (fun _ => ℝ) k 0 y) 1 j := by
      intro k y hy
      let x₀ : Vec2 := @Fin.insertNth 1 (fun _ => ℝ) k 0 y
      let x₁ : Vec2 := @Fin.insertNth 1 (fun _ => ℝ) k 1 y
      have hshift : x₁ = x₀ + Pi.single k 1 := by
        ext m
        by_cases hmk : m = k
        · subst hmk; simp [x₀, x₁]
        · rcases Fin.exists_succAbove_eq hmk with ⟨l, rfl⟩
          simp [x₀, x₁]
      have hx0_norm : ‖x₀‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro m
        rw [Real.norm_eq_abs, abs_le]
        by_cases hmk : m = k
        · subst hmk; simp [x₀]
        · rcases Fin.exists_succAbove_eq hmk with ⟨l, rfl⟩
          have hl0 : 0 ≤ y l := hy.1 l
          have hl1 : y l ≤ 1 := hy.2 l
          simp only [x₀, Fin.insertNth_apply_succAbove]
          exact ⟨by linarith, hl1⟩
      have hx1_norm : ‖x₁‖ ≤ 2 := by
        have hsingle : ‖(Pi.single k (1 : ℝ) : Vec2)‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro m
          by_cases hmk : m = k
          · subst hmk; simp
          · simp [Pi.single_eq_of_ne hmk]
        rw [hshift]
        calc ‖x₀ + Pi.single k 1‖ ≤ ‖x₀‖ + ‖(Pi.single k (1 : ℝ) : Vec2)‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add hx0_norm hsingle
          _ = 2 := by norm_num
      have hball_t : ∀ t : Vec2, (stdBumpSeq2 n).normed volume t ≠ 0 →
          ‖x₀ - t‖ < 4 ∧ ‖x₁ - t‖ < 4 := by
        intro t ht
        have ht_supp : t ∈ Function.support ((stdBumpSeq2 n).normed volume) := ht
        rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at ht_supp
        have ht_lt : ‖t‖ < 1 / 3 := lt_of_lt_of_le ht_supp (stdBumpSeq2_rOut_le n)
        constructor
        · calc ‖x₀ - t‖ ≤ ‖x₀‖ + ‖t‖ := norm_sub_le _ _
            _ < 1 + 1 / 3 := add_lt_add_of_le_of_lt hx0_norm ht_lt
            _ < 4 := by norm_num
        · calc ‖x₁ - t‖ ≤ ‖x₁‖ + ‖t‖ := norm_sub_le _ _
            _ < 2 + 1 / 3 := add_lt_add_of_le_of_lt hx1_norm ht_lt
            _ < 4 := by norm_num
      constructor
      · dsimp [bumpMollify2]
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
        congr 1; ext t
        by_cases ht : (stdBumpSeq2 n).normed volume t = 0
        · simp [ht]
        · obtain ⟨hb0, hb1⟩ := hball_t t ht
          have hsub_shift : x₁ - t = (x₀ - t) + Pi.single k 1 := by rw [hshift]; abel
          rw [(hg_eq_on_ball (x₁ - t) hb1).1, (hg_eq_on_ball (x₀ - t) hb0).1,
            hsub_shift, hper (x₀ - t) k]
      · intro j
        rw [jacMat2_bumpMollify2_eq_convolution (stdBumpSeq2 n) hg_c1 hcg x₁ 1 j,
          jacMat2_bumpMollify2_eq_convolution (stdBumpSeq2 n) hg_c1 hcg x₀ 1 j]
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
        congr 1; ext t
        by_cases ht : (stdBumpSeq2 n).normed volume t = 0
        · simp [ht]
        · obtain ⟨hb0, hb1⟩ := hball_t t ht
          have hsub_shift : x₁ - t = (x₀ - t) + Pi.single k 1 := by rw [hshift]; abel
          rw [(hg_eq_on_ball (x₁ - t) hb1).2, (hg_eq_on_ball (x₀ - t) hb0).2,
            hsub_shift, jacMat2_periodic hper (x₀ - t) k]
    have h0_eq :
        (∫ y in Set.Icc ((0 : Vec2) ∘ (0 : Fin 2).succAbove) ((fun _ => 1) ∘ (0 : Fin 2).succAbove),
          bumpMollify2 (stdBumpSeq2 n) g (@Fin.insertNth 1 (fun _ => ℝ) 0 1 y) 0 *
            jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) (@Fin.insertNth 1 (fun _ => ℝ) 0 1 y) 1 1) =
        (∫ y in Set.Icc ((0 : Vec2) ∘ (0 : Fin 2).succAbove) ((fun _ => 1) ∘ (0 : Fin 2).succAbove),
          bumpMollify2 (stdBumpSeq2 n) g (@Fin.insertNth 1 (fun _ => ℝ) 0 0 y) 0 *
            jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) (@Fin.insertNth 1 (fun _ => ℝ) 0 0 y) 1 1) := by
      refine setIntegral_congr_fun isCompact_Icc.isClosed.measurableSet fun y hy => ?_
      rw [(hface_eq 0 y hy).1, (hface_eq 0 y hy).2 1]
    have h1_eq :
        (∫ y in Set.Icc ((0 : Vec2) ∘ (1 : Fin 2).succAbove) ((fun _ => 1) ∘ (1 : Fin 2).succAbove),
          -(bumpMollify2 (stdBumpSeq2 n) g (@Fin.insertNth 1 (fun _ => ℝ) 1 1 y) 0 *
            jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) (@Fin.insertNth 1 (fun _ => ℝ) 1 1 y) 1 0)) =
        (∫ y in Set.Icc ((0 : Vec2) ∘ (1 : Fin 2).succAbove) ((fun _ => 1) ∘ (1 : Fin 2).succAbove),
          -(bumpMollify2 (stdBumpSeq2 n) g (@Fin.insertNth 1 (fun _ => ℝ) 1 0 y) 0 *
            jacMat2 (bumpMollify2 (stdBumpSeq2 n) g) (@Fin.insertNth 1 (fun _ => ℝ) 1 0 y) 1 0)) := by
      refine setIntegral_congr_fun isCompact_Icc.isClosed.measurableSet fun y hy => ?_
      rw [(hface_eq 1 y hy).1, (hface_eq 1 y hy).2 0]
    have hz0 : ((0 : Vec2) 0) = (0 : ℝ) := rfl
    have hz1 : ((0 : Vec2) 1) = (0 : ℝ) := rfl
    rw [hz0, hz1]
    linarith [h0_eq, h1_eq]
  have htend := tendsto_integral_det_jacMat2_bumpMollify2_box hg_c1 hcg (0 : Vec2) (fun _ => 1)
  simp_rw [hseq_zero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

theorem det_add_mat2 (A M : Mat2) :
    (A + M).det = A.det + (A 0 0 * M 1 1 + A 1 1 * M 0 0 - A 0 1 * M 1 0 - A 1 0 * M 0 1) + M.det := by
  rw [det_mat2, det_mat2, det_mat2]
  simp [Matrix.add_apply]
  ring

/-- **Planar Determinant Null-Lagrangian Theorem (Periodic Form)**:
`∫_{[0, 1]²} det(A + Dφ(x)) dx = det A` for every unit-periodic $C^1$ map `φ`. -/
theorem integral_det_add_jacMat2_unitSquare (A : Mat2) {φ : Vec2 → Vec2}
    (hφ : ContDiff ℝ 1 φ) (hper : IsUnitPeriodic φ) :
    ∫ x in unitSquare, (A + jacMat2 φ x).det = A.det := by
  simp_rw [det_add_mat2 A]
  have ht : volume unitSquare ≠ ⊤ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
  have hconst : IntegrableOn (fun _ : Vec2 => A.det) unitSquare := integrableOn_const (hs := ht)
  have hj : ∀ i j : Fin 2, IntegrableOn (fun x : Vec2 => jacMat2 φ x i j) unitSquare :=
    fun i j => (continuous_jacMat2_entry hφ i j).continuousOn.integrableOn_compact isCompact_unitSquare
  have hlin : IntegrableOn (fun x : Vec2 =>
      A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1) unitSquare :=
    ((((hj 1 1).const_mul _).add ((hj 0 0).const_mul _)).sub ((hj 1 0).const_mul _)).sub
      ((hj 0 1).const_mul _)
  have hdet_int : IntegrableOn (fun x : Vec2 => (jacMat2 φ x).det) unitSquare := by
    simp_rw [det_mat2]
    exact (((continuous_jacMat2_entry hφ 0 0).mul (continuous_jacMat2_entry hφ 1 1)).sub
      ((continuous_jacMat2_entry hφ 0 1).mul (continuous_jacMat2_entry hφ 1 0))).continuousOn.integrableOn_compact
      isCompact_unitSquare
  have hadd1 : (∫ x in unitSquare,
      (A.det + (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1) + (jacMat2 φ x).det)) =
      (∫ x in unitSquare, (A.det + (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1))) +
      (∫ x in unitSquare, (jacMat2 φ x).det) :=
    integral_add (hconst.add hlin) hdet_int
  have hadd2 : (∫ x in unitSquare,
      (A.det + (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1))) =
      (∫ _ in unitSquare, A.det) +
      (∫ x in unitSquare, (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1)) :=
    integral_add hconst hlin
  rw [hadd1, hadd2, integral_det_jacMat2_unitSquare_eq_zero hφ hper, add_zero,
    setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, one_smul]
  have hlin_zero : (∫ x in unitSquare,
      (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1)) = 0 := by
    have hs1 : (∫ x in unitSquare,
        (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
          A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1)) =
        (∫ x in unitSquare,
          (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 - A 0 1 * jacMat2 φ x 1 0)) -
        (∫ x in unitSquare, A 1 0 * jacMat2 φ x 0 1) :=
      integral_sub
        ((((hj 1 1).const_mul (A 0 0)).add ((hj 0 0).const_mul (A 1 1))).sub ((hj 1 0).const_mul (A 0 1)))
        ((hj 0 1).const_mul (A 1 0))
    have hs2 : (∫ x in unitSquare,
        (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 - A 0 1 * jacMat2 φ x 1 0)) =
        (∫ x in unitSquare, (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0)) -
        (∫ x in unitSquare, A 0 1 * jacMat2 φ x 1 0) :=
      integral_sub
        (((hj 1 1).const_mul (A 0 0)).add ((hj 0 0).const_mul (A 1 1)))
        ((hj 1 0).const_mul (A 0 1))
    have ha3 : (∫ x in unitSquare, (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0)) =
        (∫ x in unitSquare, A 0 0 * jacMat2 φ x 1 1) +
        (∫ x in unitSquare, A 1 1 * jacMat2 φ x 0 0) :=
      integral_add ((hj 1 1).const_mul (A 0 0)) ((hj 0 0).const_mul (A 1 1))
    rw [hs1, hs2, ha3,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_jacMat2_unitSquare_entry_eq_zero hφ hper 1 1,
      integral_jacMat2_unitSquare_entry_eq_zero hφ hper 0 0,
      integral_jacMat2_unitSquare_entry_eq_zero hφ hper 1 0,
      integral_jacMat2_unitSquare_entry_eq_zero hφ hper 0 1]
    ring
  rw [hlin_zero, add_zero]

/-- **Planar Determinant Null-Lagrangian Theorem (Zero-Boundary Domain Form)**:
`∫_Ω det(A + Dφ(x)) dx = |Ω| · det A` for every compactly supported $C^1$ map `φ` with
`tsupport φ ⊆ Ω`. -/
theorem integral_det_add_jacMat2_domain {Ω : Set Vec2} (A : Mat2) {φ : Vec2 → Vec2}
    (hlt_top : volume Ω ≠ ⊤) (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    (htsub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, (A + jacMat2 φ x).det = (volume Ω).toReal * A.det := by
  simp_rw [det_add_mat2 A]
  have hconst : IntegrableOn (fun _ : Vec2 => A.det) Ω := integrableOn_const (hs := hlt_top)
  have hj : ∀ i j : Fin 2, IntegrableOn (fun x : Vec2 => jacMat2 φ x i j) Ω := by
    intro i j
    have hcs_j : HasCompactSupport (fun x : Vec2 => jacMat2 φ x i j) := by
      apply HasCompactSupport.of_support_subset_isCompact hcs
      intro x hx
      by_contra hnot
      exact hx (by simp [jacMat2_eq_zero_of_notMem_tsupport hnot])
    exact (continuous_jacMat2_entry hφ i j).integrable_of_hasCompactSupport hcs_j |>.integrableOn
  have hlin : IntegrableOn (fun x : Vec2 =>
      A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1) Ω :=
    ((((hj 1 1).const_mul _).add ((hj 0 0).const_mul _)).sub ((hj 1 0).const_mul _)).sub
      ((hj 0 1).const_mul _)
  have hdet_int : IntegrableOn (fun x : Vec2 => (jacMat2 φ x).det) Ω := by
    have hcs_d : HasCompactSupport (fun x : Vec2 => (jacMat2 φ x).det) := by
      apply HasCompactSupport.of_support_subset_isCompact hcs
      intro x hx
      by_contra hnot
      exact hx (by simp [jacMat2_eq_zero_of_notMem_tsupport hnot])
    have hcd : Continuous (fun x : Vec2 => (jacMat2 φ x).det) := by
      simp_rw [det_mat2]
      exact ((continuous_jacMat2_entry hφ 0 0).mul (continuous_jacMat2_entry hφ 1 1)).sub
        ((continuous_jacMat2_entry hφ 0 1).mul (continuous_jacMat2_entry hφ 1 0))
    exact (hcd.integrable_of_hasCompactSupport hcs_d).integrableOn
  have hadd1 : (∫ x in Ω,
      (A.det + (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1) + (jacMat2 φ x).det)) =
      (∫ x in Ω, (A.det + (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1))) +
      (∫ x in Ω, (jacMat2 φ x).det) :=
    integral_add (hconst.add hlin) hdet_int
  have hadd2 : (∫ x in Ω,
      (A.det + (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1))) =
      (∫ _ in Ω, A.det) +
      (∫ x in Ω, (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1)) :=
    integral_add hconst hlin
  rw [hadd1, hadd2, integral_det_jacMat2_domain_eq_zero hφ hcs htsub, add_zero,
    setIntegral_const, Measure.real_def, smul_eq_mul]
  have hlin_zero : (∫ x in Ω,
      (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
        A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1)) = 0 := by
    have hs1 : (∫ x in Ω,
        (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 -
          A 0 1 * jacMat2 φ x 1 0 - A 1 0 * jacMat2 φ x 0 1)) =
        (∫ x in Ω,
          (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 - A 0 1 * jacMat2 φ x 1 0)) -
        (∫ x in Ω, A 1 0 * jacMat2 φ x 0 1) :=
      integral_sub
        ((((hj 1 1).const_mul (A 0 0)).add ((hj 0 0).const_mul (A 1 1))).sub ((hj 1 0).const_mul (A 0 1)))
        ((hj 0 1).const_mul (A 1 0))
    have hs2 : (∫ x in Ω,
        (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0 - A 0 1 * jacMat2 φ x 1 0)) =
        (∫ x in Ω, (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0)) -
        (∫ x in Ω, A 0 1 * jacMat2 φ x 1 0) :=
      integral_sub
        (((hj 1 1).const_mul (A 0 0)).add ((hj 0 0).const_mul (A 1 1)))
        ((hj 1 0).const_mul (A 0 1))
    have ha3 : (∫ x in Ω, (A 0 0 * jacMat2 φ x 1 1 + A 1 1 * jacMat2 φ x 0 0)) =
        (∫ x in Ω, A 0 0 * jacMat2 φ x 1 1) +
        (∫ x in Ω, A 1 1 * jacMat2 φ x 0 0) :=
      integral_add ((hj 1 1).const_mul (A 0 0)) ((hj 0 0).const_mul (A 1 1))
    rw [hs1, hs2, ha3,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_jacMat2_domain_entry_eq_zero hφ hcs htsub 1 1,
      integral_jacMat2_domain_entry_eq_zero hφ hcs htsub 0 0,
      integral_jacMat2_domain_entry_eq_zero hφ hcs htsub 1 0,
      integral_jacMat2_domain_entry_eq_zero hφ hcs htsub 0 1]
    ring
  rw [hlin_zero, add_zero]

theorem isPeriodicQuasiconvex_det : IsPeriodicQuasiconvex (fun A : Mat2 => A.det) := by
  intro A φ hφ hper
  rw [integral_det_add_jacMat2_unitSquare A hφ hper]

theorem isPeriodicQuasiconvex_neg_det : IsPeriodicQuasiconvex (fun A : Mat2 => -A.det) := by
  intro A φ hφ hper
  rw [integral_neg, integral_det_add_jacMat2_unitSquare A hφ hper]

theorem isMorreyQuasiconvex_det : IsMorreyQuasiconvex (fun A : Mat2 => A.det) := by
  intro Ω A φ _ _ hlt_top hφ hcs htsub
  rw [integral_det_add_jacMat2_domain A hlt_top hφ hcs htsub]

theorem isMorreyQuasiconvex_neg_det : IsMorreyQuasiconvex (fun A : Mat2 => -A.det) := by
  intro Ω A φ _ _ hlt_top hφ hcs htsub
  rw [mul_neg, integral_neg, integral_det_add_jacMat2_domain A hlt_top hφ hcs htsub]

end TruthMines.MorreyTwoByTwo
