module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.ProlateRegularity
public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! # Interior rectangle exhaustion for ordinary Cartesian divergences -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-- Closed orbit rectangle `[a₁, b₁] × [a₂, b₂]` in `OrbitPlane = ℝ × ℝ`. -/
def orbitRect (a₁ b₁ a₂ b₂ : ℝ) : Set OrbitPlane :=
  Icc a₁ b₁ ×ˢ Icc a₂ b₂

/-- Boundary normal flux integral of a 2D weighted vector field `(w 0 * F 0, w 1 * F 1)`
around the shrunk compact subrectangle `[a₁ + δ, b₁ - δ] × [a₂ + δ, b₂ - δ]`. -/
def shrunkRectBoundaryFlux
    (a₁ b₁ a₂ b₂ : ℝ) (w F : Fin 2 → OrbitPlane → ℝ) (δ : ℝ) : ℝ :=
  (∫ y in (a₂ + δ)..(b₂ - δ),
    (w 0 (b₁ - δ, y) * F 0 (b₁ - δ, y) - w 0 (a₁ + δ, y) * F 0 (a₁ + δ, y))) +
  (∫ x in (a₁ + δ)..(b₁ - δ),
    (w 1 (x, b₂ - δ) * F 1 (x, b₂ - δ) - w 1 (x, a₂ + δ) * F 1 (x, a₂ + δ)))

abbrev dxConformal (f : OrbitPlane → ℝ) := directional (directions 0) f
abbrev dyConformal (f : OrbitPlane → ℝ) := directional (directions 1) f
theorem orbitRect_isCompact (a₁ b₁ a₂ b₂ : ℝ) : IsCompact (orbitRect a₁ b₁ a₂ b₂) :=
  isCompact_Icc.prod isCompact_Icc

theorem orbitRect_measurableSet (a₁ b₁ a₂ b₂ : ℝ) : MeasurableSet (orbitRect a₁ b₁ a₂ b₂) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem hasDerivAt_slice_first {G : OrbitPlane → ℝ} {x y : ℝ}
    (hG : DifferentiableAt ℝ G (x, y)) :
    HasDerivAt (fun t : ℝ => G (t, y)) (dxConformal G (x, y)) x := by
  have hp : HasDerivAt (fun t : ℝ => (t, y)) (1, (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hc := hG.hasFDerivAt.comp_hasDerivAt x hp
  exact hc

theorem hasDerivAt_slice_second {G : OrbitPlane → ℝ} {x y : ℝ}
    (hG : DifferentiableAt ℝ G (x, y)) :
    HasDerivAt (fun t : ℝ => G (x, t)) (dyConformal G (x, y)) y := by
  have hp : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hc := hG.hasFDerivAt.comp_hasDerivAt y hp
  exact hc

theorem contDiffOn_dxConformal {k : ℕ} {U : Set OrbitPlane} (hO : IsOpen U)
    {G : OrbitPlane → ℝ} (hG : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G U) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (dxConformal G) U := by
  intro p hp
  have hc : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G p := hG.contDiffAt (hO.mem_nhds hp)
  have hf : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ G) p :=
    hc.fderiv_right (m := k) (by norm_cast)
  exact ((ContinuousLinearMap.apply ℝ ℝ (directions 0)).contDiff.contDiffAt.comp p hf).contDiffWithinAt

theorem contDiffOn_dyConformal {k : ℕ} {U : Set OrbitPlane} (hO : IsOpen U)
    {G : OrbitPlane → ℝ} (hG : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G U) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (dyConformal G) U := by
  intro p hp
  have hc : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G p := hG.contDiffAt (hO.mem_nhds hp)
  have hf : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ G) p :=
    hc.fderiv_right (m := k) (by norm_cast)
  exact ((ContinuousLinearMap.apply ℝ ℝ (directions 1)).contDiff.contDiffAt.comp p hf).contDiffWithinAt

/-- Integral of `∂_x G` over `[a₁, b₁] × [a₂, b₂]` equals `∫_{a₂}^{b₂} (G(b₁, y) - G(a₁, y)) dy`. -/
theorem rect_integral_dxConformal_eq_boundary
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {G : OrbitPlane → ℝ} (hG : ContDiffOn ℝ 1 G U) :
    (∫ p in orbitRect a₁ b₁ a₂ b₂, dxConformal G p) =
      ∫ y in a₂..b₂, (G (b₁, y) - G (a₁, y)) := by
  have hdx_cont : ContinuousOn (dxConformal G) (orbitRect a₁ b₁ a₂ b₂) :=
    (contDiffOn_dxConformal (k := 0) hO hG).continuousOn.mono hSub
  have hint_set : IntegrableOn (dxConformal G) (orbitRect a₁ b₁ a₂ b₂) volume :=
    hdx_cont.integrableOn_compact (orbitRect_isCompact a₁ b₁ a₂ b₂)
  let indG : OrbitPlane → ℝ := (orbitRect a₁ b₁ a₂ b₂).indicator (dxConformal G)
  have hint_ind : Integrable indG volume :=
    (integrable_indicator_iff (orbitRect_measurableSet a₁ b₁ a₂ b₂)).mpr hint_set
  rw [← integral_indicator (orbitRect_measurableSet a₁ b₁ a₂ b₂)]
  change (∫ p : OrbitPlane, indG p) = _
  rw [Measure.volume_eq_prod ℝ ℝ] at hint_ind ⊢
  rw [integral_prod_symm indG hint_ind]
  have houter : (∫ y : ℝ, ∫ x : ℝ, indG (x, y)) =
      ∫ y : ℝ, (Icc a₂ b₂).indicator (fun y => ∫ x in Icc a₁ b₁, dxConformal G (x, y)) y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ Icc a₂ b₂
    · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [indG, orbitRect]
      by_cases hx : x ∈ Icc a₁ b₁
      · have hxy : (x, y) ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := ⟨hx, hy⟩
        rw [indicator_of_mem hxy, indicator_of_mem hx]
      · have hnxy : (x, y) ∉ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := fun h => hx h.1
        rw [indicator_of_notMem hnxy, indicator_of_notMem hx]
    · rw [indicator_of_notMem hy]
      have hzero : (fun x : ℝ => indG (x, y)) = fun _ : ℝ => (0 : ℝ) := by
        funext x; dsimp only [indG, orbitRect]
        have hnxy : (x, y) ∉ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := fun h => hy h.2
        rw [indicator_of_notMem hnxy]
      rw [hzero]
      simp
  rw [houter, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h₂]
  refine intervalIntegral.integral_congr fun y hy => ?_
  have hyIcc : y ∈ Icc a₂ b₂ := by rwa [uIcc_of_le h₂] at hy
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h₁]
  have hderiv : ∀ x ∈ uIcc a₁ b₁,
      HasDerivAt (fun t : ℝ => G (t, y)) (dxConformal G (x, y)) x := by
    intro x hx
    have hxIcc : x ∈ Icc a₁ b₁ := by rwa [uIcc_of_le h₁] at hx
    have hmem : (x, y) ∈ U := hSub ⟨hxIcc, hyIcc⟩
    exact hasDerivAt_slice_first ((hG.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by decide))
  have hslice_cont : ContinuousOn (fun x : ℝ => dxConformal G (x, y)) (uIcc a₁ b₁) := by
    rw [uIcc_of_le h₁]
    exact hdx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx, hyIcc⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hslice_cont.intervalIntegrable)

/-- Integral of `∂_y G` over `[a₁, b₁] × [a₂, b₂]` equals `∫_{a₁}^{b₁} (G(x, b₂) - G(x, a₂)) dx`. -/
theorem rect_integral_dyConformal_eq_boundary
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {G : OrbitPlane → ℝ} (hG : ContDiffOn ℝ 1 G U) :
    (∫ p in orbitRect a₁ b₁ a₂ b₂, dyConformal G p) =
      ∫ x in a₁..b₁, (G (x, b₂) - G (x, a₂)) := by
  have hdy_cont : ContinuousOn (dyConformal G) (orbitRect a₁ b₁ a₂ b₂) :=
    (contDiffOn_dyConformal (k := 0) hO hG).continuousOn.mono hSub
  have hint : IntegrableOn (dyConformal G) (orbitRect a₁ b₁ a₂ b₂) volume :=
    hdy_cont.integrableOn_compact (orbitRect_isCompact a₁ b₁ a₂ b₂)
  unfold orbitRect at hint ⊢
  rw [Measure.volume_eq_prod ℝ ℝ] at hint ⊢
  rw [setIntegral_prod (dyConformal G) hint, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h₁]
  refine intervalIntegral.integral_congr fun x hx => ?_
  have hxIcc : x ∈ Icc a₁ b₁ := by rwa [uIcc_of_le h₁] at hx
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h₂]
  have hderiv : ∀ y ∈ uIcc a₂ b₂,
      HasDerivAt (fun t : ℝ => G (x, t)) (dyConformal G (x, y)) y := by
    intro y hy
    have hyIcc : y ∈ Icc a₂ b₂ := by rwa [uIcc_of_le h₂] at hy
    have hmem : (x, y) ∈ U := hSub ⟨hxIcc, hyIcc⟩
    exact hasDerivAt_slice_second ((hG.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by decide))
  have hslice_cont : ContinuousOn (fun y : ℝ => dyConformal G (x, y)) (uIcc a₂ b₂) := by
    rw [uIcc_of_le h₂]
    exact hdy_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hxIcc, hy⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hslice_cont.intervalIntegrable)

/-- Any continuous nonnegative function on `[a₁, b₁] × [a₂, b₂]` (`a₁ < b₁`, `a₂ < b₂`)
whose integral over the rectangle vanishes is identically zero at every point of
the closed rectangle (including the boundary). -/
theorem nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {H : OrbitPlane → ℝ}
    (hCont : ContinuousOn H (orbitRect a₁ b₁ a₂ b₂))
    (hNonneg : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, 0 ≤ H p)
    (hInt : (∫ p in orbitRect a₁ b₁ a₂ b₂, H p) = 0) :
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, H p = 0 := by
  have hint : IntegrableOn H (orbitRect a₁ b₁ a₂ b₂) volume :=
    hCont.integrableOn_compact (orbitRect_isCompact a₁ b₁ a₂ b₂)
  have hae : H =ᵐ[volume.restrict (orbitRect a₁ b₁ a₂ b₂)] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hint).mp hInt
    exact (ae_restrict_iff' (orbitRect_measurableSet a₁ b₁ a₂ b₂)).mpr
      (Filter.Eventually.of_forall hNonneg)
  intro p hp
  by_contra hne
  have hpos : 0 < H p := lt_of_le_of_ne (hNonneg p hp) (Ne.symm hne)
  rcases Metric.continuousWithinAt_iff.mp (hCont p hp) (H p / 2) (half_pos hpos) with
    ⟨ε, hε, hball⟩
  let δ₁ : ℝ := min ((b₁ - a₁) / 3) (ε / 3)
  let δ₂ : ℝ := min ((b₂ - a₂) / 3) (ε / 3)
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hδ₂ : 0 < δ₂ := lt_min (by linarith) (by linarith)
  let qx : ℝ := if p.1 ≤ (a₁ + b₁) / 2 then p.1 + δ₁ else p.1 - δ₁
  let qy : ℝ := if p.2 ≤ (a₂ + b₂) / 2 then p.2 + δ₂ else p.2 - δ₂
  let W : Set OrbitPlane := Metric.ball p ε ∩ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
  have hWopen : IsOpen W := Metric.isOpen_ball.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hWsub : W ⊆ orbitRect a₁ b₁ a₂ b₂ := fun q hq =>
    ⟨Ioo_subset_Icc_self hq.2.1, Ioo_subset_Icc_self hq.2.2⟩
  have hWne : W.Nonempty := by
    refine ⟨(qx, qy), ?_, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · dsimp only [qx, Real.dist_eq]
        split_ifs <;> simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_of_pos hδ₁,
          abs_neg] <;> linarith [min_le_right ((b₁ - a₁) / 3) (ε / 3)]
      · dsimp only [qy, Real.dist_eq]
        split_ifs <;> simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_of_pos hδ₂,
          abs_neg] <;> linarith [min_le_right ((b₂ - a₂) / 3) (ε / 3)]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · dsimp only [qx]; split_ifs with h
        · linarith [hp.1.1]
        · linarith [min_le_left ((b₁ - a₁) / 3) (ε / 3)]
      · dsimp only [qx]; split_ifs with h
        · linarith [min_le_left ((b₁ - a₁) / 3) (ε / 3)]
        · linarith [hp.1.2]
      · dsimp only [qy]; split_ifs with h
        · linarith [hp.2.1]
        · linarith [min_le_left ((b₂ - a₂) / 3) (ε / 3)]
      · dsimp only [qy]; split_ifs with h
        · linarith [min_le_left ((b₂ - a₂) / 3) (ε / 3)]
        · linarith [hp.2.2]
  have hWmeas : 0 < volume W := hWopen.measure_pos volume hWne
  have haeW : ∀ᵐ q ∂volume, q ∈ W → H q = 0 := by
    have h1 := (ae_restrict_iff' (orbitRect_measurableSet a₁ b₁ a₂ b₂)).mp hae
    filter_upwards [h1] with q hq hqW
    exact hq (hWsub hqW)
  have hzero_exists : ∃ q ∈ W, H q = 0 := by
    by_contra hall
    push Not at hall
    have hsub : W ⊆ {q | ¬(q ∈ W → H q = 0)} := fun q hqW himp => hall q hqW (himp hqW)
    have hnull : volume {q | ¬(q ∈ W → H q = 0)} = 0 := ae_iff.mp haeW
    exact hWmeas.ne' (measure_mono_null hsub hnull)
  rcases hzero_exists with ⟨q, hqW, hHq0⟩
  have hdist := hball (hWsub hqW) (Metric.mem_ball.mp hqW.1)
  rw [Real.dist_eq, hHq0, zero_sub, abs_neg, abs_of_pos hpos] at hdist
  linarith

/-- 2D Divergence Theorem on `[a₁ + δ, b₁ - δ] × [a₂ + δ, b₂ - δ]` with explicit boundary flux. -/
theorem shrunkRect_weightedDivergence_integral_eq_flux
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (hδ₀ : 0 < δ) (h₁ : a₁ + δ ≤ b₁ - δ) (h₂ : a₂ + δ ≤ b₂ - δ)
    {w F : Fin 2 → OrbitPlane → ℝ}
    (hwF₀ : ContDiffOn ℝ 1 (fun p => w 0 p * F 0 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hwF₁ : ContDiffOn ℝ 1 (fun p => w 1 p * F 1 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) :
    (∫ p in orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ),
      weightedDivergence directions w F p) =
      shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F δ := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hSub : orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ) ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  let G₀ : OrbitPlane → ℝ := fun p => w 0 p * F 0 p
  let G₁ : OrbitPlane → ℝ := fun p => w 1 p * F 1 p
  have hdiv_eq : ∀ p : OrbitPlane,
      weightedDivergence directions w F p = dxConformal G₀ p + dyConformal G₁ p := by
    intro p; unfold weightedDivergence dxConformal dyConformal G₀ G₁; rw [Fin.sum_univ_two]; rfl
  have hi₀ : IntegrableOn (dxConformal G₀) (orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)) volume :=
    ((contDiffOn_dxConformal (k := 0) hO hwF₀).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact _ _ _ _)
  have hi₁ : IntegrableOn (dyConformal G₁) (orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)) volume :=
    ((contDiffOn_dyConformal (k := 0) hO hwF₁).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact _ _ _ _)
  simp_rw [hdiv_eq]
  rw [integral_add hi₀ hi₁,
    rect_integral_dxConformal_eq_boundary h₁ h₂ hO hSub hwF₀,
    rect_integral_dyConformal_eq_boundary h₁ h₂ hO hSub hwF₁]
  rfl

/-- Exhaustion vanishing principle on `(a₁, b₁) × (a₂, b₂)`:
Any continuous nonnegative divergence `weightedDivergence directions w F ≥ 0` on
`Ioo a₁ b₁ ×ˢ Ioo a₂ b₂` whose shrunk-rectangle boundary flux tends to `0` along `δ → 0⁺`
vanishes identically at every interior point `p ∈ (a₁, b₁) × (a₂, b₂)`. -/
theorem nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    {a₁ b₁ a₂ b₂ : ℝ}
    {w F : Fin 2 → OrbitPlane → ℝ}
    (hwF₀ : ContDiffOn ℝ 1 (fun p => w 0 p * F 0 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hwF₁ : ContDiffOn ℝ 1 (fun p => w 1 p * F 1 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hNonneg : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 ≤ weightedDivergence directions w F p)
    (hFlux : Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F) (𝓝[>] 0) (𝓝 0)) :
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, weightedDivergence directions w F p = 0 := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let H : OrbitPlane → ℝ := weightedDivergence directions w F
  have hH_cont : ContinuousOn H U := by
    have hdiv_eq : H = fun p =>
        dxConformal (fun q => w 0 q * F 0 q) p + dyConformal (fun q => w 1 q * F 1 q) p := by
      funext p; unfold H weightedDivergence dxConformal dyConformal; rw [Fin.sum_univ_two]; rfl
    rw [hdiv_eq]
    exact (contDiffOn_dxConformal (k := 0) hO hwF₀).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO hwF₁).continuousOn
  intro p hp
  let δ₀ : ℝ := min (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)) / 2
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    have hx1 : 0 < p.1 - a₁ := sub_pos.mpr hp.1.1
    have hx2 : 0 < b₁ - p.1 := sub_pos.mpr hp.1.2
    have hy1 : 0 < p.2 - a₂ := sub_pos.mpr hp.2.1
    have hy2 : 0 < b₂ - p.2 := sub_pos.mpr hp.2.2
    exact half_pos (lt_min (lt_min hx1 hx2) (lt_min hy1 hy2))
  have hδ₀_le_x1 : 2 * δ₀ ≤ p.1 - a₁ := by
    dsimp only [δ₀]
    linarith [min_le_left (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_left (p.1 - a₁) (b₁ - p.1)]
  have hδ₀_le_x2 : 2 * δ₀ ≤ b₁ - p.1 := by
    dsimp only [δ₀]
    linarith [min_le_left (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_right (p.1 - a₁) (b₁ - p.1)]
  have hδ₀_le_y1 : 2 * δ₀ ≤ p.2 - a₂ := by
    dsimp only [δ₀]
    linarith [min_le_right (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_left (p.2 - a₂) (b₂ - p.2)]
  have hδ₀_le_y2 : 2 * δ₀ ≤ b₂ - p.2 := by
    dsimp only [δ₀]
    linarith [min_le_right (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_right (p.2 - a₂) (b₂ - p.2)]
  let R₀ := orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀)
  have h₁₀ : a₁ + δ₀ < b₁ - δ₀ := by linarith
  have h₂₀ : a₂ + δ₀ < b₂ - δ₀ := by linarith
  have hpR₀ : p ∈ R₀ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hR₀_sub : R₀ ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hIntR₀_zero : (∫ q in R₀, H q) = 0 := by
    have hnn : 0 ≤ ∫ q in R₀, H q :=
      setIntegral_nonneg (orbitRect_measurableSet _ _ _ _) (fun q hq => hNonneg q (hR₀_sub hq))
    refine le_antisymm ?_ hnn
    by_contra hpos
    push Not at hpos
    rcases Metric.tendsto_nhds.mp hFlux ((∫ q in R₀, H q) / 2) (half_pos hpos) with hEv
    have hEv' := eventually_nhdsWithin_iff.mp hEv
    rcases Metric.eventually_nhds_iff.mp hEv' with ⟨η, hη, hBall⟩
    let δ : ℝ := min δ₀ (η / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hη)
    have hδ_le : δ ≤ δ₀ := min_le_left _ _
    have hδ_dist : dist δ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      linarith [min_le_right δ₀ (η / 2)]
    have hFlux_lt := hBall hδ_dist hδ_pos
    rw [Real.dist_eq, sub_zero] at hFlux_lt
    let Rδ := orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)
    have hR₀_sub_Rδ : R₀ ⊆ Rδ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hRδ_sub : Rδ ⊆ U := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hRδ_int : IntegrableOn H Rδ volume :=
      (hH_cont.mono hRδ_sub).integrableOn_compact (orbitRect_isCompact _ _ _ _)
    have hmono : (∫ q in R₀, H q) ≤ ∫ q in Rδ, H q := by
      refine setIntegral_mono_set hRδ_int ?_ hR₀_sub_Rδ.eventuallyLE
      exact (ae_restrict_iff' (orbitRect_measurableSet _ _ _ _)).mpr
        (Filter.Eventually.of_forall fun q hq => hNonneg q (hRδ_sub hq))
    have hdiv_eq := shrunkRect_weightedDivergence_integral_eq_flux hδ_pos
      (by linarith) (by linarith) hwF₀ hwF₁
    change (∫ q in Rδ, H q) = shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F δ at hdiv_eq
    rw [hdiv_eq] at hmono
    have habs := le_abs_self (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F δ)
    linarith
  exact nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero h₁₀ h₂₀
    (hH_cont.mono hR₀_sub) (fun q hq => hNonneg q (hR₀_sub hq)) hIntR₀_zero p hpR₀


end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
