module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.Foliation
public import TruthMines.Results.VacuumOpticalContinuation.BaseSign

/-! # A positive supply for a moving causal cutoff -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

open NullOptics
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)
  (r : Past g D)
local notation "J" => current g D hs ht r.observer
local notation "μ" => chartMeasure g.toPseudoRiemannianMetric r.chart

variable (A : CausalLevel r)

def weight (f : M → ℝ) (a : ℝ) := f * sealedWeight r a

theorem supported (f : M → ℝ) (a : ℝ) : tsupport (weight r f a) ⊆ tsupport (sealedWeight r a) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro p hp
  by_contra h
  exact hp (by simp [weight,image_eq_zero_of_notMem_tsupport h])

variable [T2Space M]

theorem weight_smooth {f : M → ℝ} (hf : ContMDiffOn I₄ 𝓘(ℝ,ℝ) ∞ f r.domain)
    {a : ℝ} (ha : 0 < a) : ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ (weight r f a) := by
  intro p
  by_cases hp : p ∈ r.domain
  · exact ((hf p hp).contMDiffAt (r.domain_open.mem_nhds hp)).mul (sealedWeight_smooth r ha p)
  · have hu := (supported r f a).trans (sealedWeight_compact r ha).2
    exact contMDiffAt_const.congr_of_eventuallyEq (locally_zero (mt (@hu p) hp))

theorem expand_weight {f : M → ℝ} {p : M} (df : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) f p)
    {a : ℝ} (ha : 0 < a) :
    expansion D (weight r f a • J) p =
      f p * expansion D (sealedWeight r a • J) p + sealedWeight r a p * mvfderiv I₄ f p (J p) := by
  have dj := (current_smooth g D hs ht _ r.smooth_T p).mdifferentiableAt (by simp)
  have dc := (sealedWeight_smooth r ha p).mdifferentiableAt (by simp)
  unfold weight
  rw [expansion_smul D (df.mul dc) dj, expansion_smul D dc dj, mvfderiv_mul df dc]
  simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]
  ring

def surfaceCost (a : ℝ) (p : M) := sealedWeight r a p * mvfderiv I₄ A.a p (J p)

include hc in
theorem surfaceCost_cont {a : ℝ} (ha : 0 < a) :
    ContinuousOn (surfaceCost hs ht r A a) r.domain := by
  have dj := current_smooth g D hs ht _ r.smooth_T
  have h1 := continuous_expansion hc ht (X := weight r A.a a • J)
    ((weight_smooth r A.smooth ha).smul_section dj)
  have h2 := continuous_expansion hc ht (X := sealedWeight r a • J) ((sealedWeight_smooth r ha).smul_section dj)
  refine (h1.continuousOn.sub (A.smooth.continuousOn.mul h2.continuousOn)).congr ?_
  intro p hp
  have df := ((A.smooth p hp).contMDiffAt (r.domain_open.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [Pi.sub_apply,Pi.mul_apply,expand_weight hs ht r df ha, add_sub_cancel_left]
  rfl

def supply (a b : ℝ) (p : M) :=
  expansion D (weight r (ramp b ∘ A.a) a • J) p + baseCost hs ht r p

omit [T2Space M] in
theorem ramp_smooth_level (b : ℝ) :
    ContMDiffOn I₄ 𝓘(ℝ,ℝ) ∞ (ramp b ∘ A.a) r.domain :=
  (ramp_smooth b).contMDiff.comp_contMDiffOn A.smooth

include hc in
theorem supply_cont {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Continuous (supply hs ht r A a b) := by
  have dj := current_smooth g D hs ht _ r.smooth_T
  have dw := weight_smooth r (ramp_smooth_level r A b) ha
  exact (continuous_expansion hc ht (X := weight r (ramp b ∘ A.a) a • J) (dw.smul_section dj)).add
    (continuous_directional hc ht r.smooth_φ dj).abs

private theorem priced {x y z w : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y+z)
    (hz : 0 ≤ z) : w ≤ x*y+w+z := by
  linarith only [mul_nonneg hx hy,mul_le_of_le_one_left hz hx']

include hc hr in
theorem supply_ge {a : ℝ} (ha : 0 < a) (b : ℝ) {p : M} (hp : p ∈ r.domain) :
    deriv (ramp b) (A.a p) * surfaceCost hs ht r A a p ≤ supply hs ht r A a b p := by
  have df := ((A.smooth p hp).contMDiffAt (r.domain_open.mem_nhds hp)).mdifferentiableAt (by simp)
  have dr := ((ramp_smooth b).contMDiff (A.a p)).mdifferentiableAt (by simp)
  have chain : mvfderiv I₄ (ramp b ∘ A.a) p (J p) =
      mvfderiv I₄ A.a p (J p) * deriv (ramp b) (A.a p) := by
    rw [mvfderiv_comp_apply p dr df]
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (ramp b) (A.a p) (mvfderiv I₄ A.a p (J p)) = _
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (ramp b) (A.a p) (mvfderiv I₄ A.a p (J p)) = _
    rw [fderiv_eq_smul_deriv, smul_eq_mul]
  unfold supply surfaceCost
  rw [expand_weight hs ht r (dr.comp p df) ha, chain, mul_comm (deriv _ _), mul_assoc]
  exact priced (ramp_range b (A.a p)).1 (ramp_range b (A.a p)).2
    (base_sign hs ht hc hr r ha p) (abs_nonneg _)

include hc hr in
theorem supply_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : M) :
    0 ≤ supply hs ht r A a b p := by
  by_cases hp : p ∈ r.domain
  · obtain ⟨w,hw,he⟩ := A.causal p hp
    refine le_trans ?_ (supply_ge hs ht hc hr r A ha b hp)
    unfold surfaceCost
    rw [he, (sealedWeight_local r a hp).eq_of_nhds]
    exact mul_nonneg (ramp_mono hb).deriv_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (r.φ_range p).1 (ramp_range _ _).1) (r.h_range p hp).1.le)
      (outgoing hs ht hc hr r hp w hw))
  · have dw := weight_smooth r (ramp_smooth_level r A b) ha
    have hu := (supported r (ramp b ∘ A.a) a).trans (sealedWeight_compact r ha).2
    unfold supply
    rw [expansion_vanishes D dw (current_smooth g D hs ht _ r.smooth_T) (mt (@hu p) hp),zero_add]
    exact abs_nonneg _

variable [MeasurableSpace M] [BorelSpace M]

include hc in
theorem supply_total {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (supply hs ht r A a b) μ ∧
    (∫ p, supply hs ht r A a b p ∂μ) = ∫ p, baseCost hs ht r p ∂μ := by
  let f := weight r (ramp b ∘ A.a) a
  have dw := weight_smooth r (ramp_smooth_level r A b) ha
  have dj := current_smooth g D hs ht _ r.smooth_T
  have su := supported r (ramp b ∘ A.a) a
  have hu : tsupport f ⊆ r.chart.source := (su.trans (sealedWeight_compact r ha).2).trans r.in_chart
  have hk : HasCompactSupport f := (sealedWeight_compact r ha).1.isCompact.of_isClosed_subset
    (isClosed_tsupport _) su
  have hi := integrable_divergence hc ht r.chart_ok dw dj hk hu
  have hk' := baseCost_integrable hs ht hc r
  have hX := support_times f J
  refine ⟨hi.add hk', ?_⟩
  unfold supply
  rw [integral_add hi hk', integral_divergence hc ht r.chart_ok
    (X := f • J) (dw.smul_section dj)
    (hk.isCompact.of_isClosed_subset (isClosed_tsupport _) hX) (hX.trans hu),zero_add]

end TruthMines.Results.VacuumOpticalContinuation
