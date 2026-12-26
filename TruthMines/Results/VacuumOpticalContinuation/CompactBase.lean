module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.Stress
public import TruthMines.Results.VacuumSimilarityRigidity.CompactDivergence

/-! # A compact truncation for a general one-sided multiplier -/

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
  (r : Past g D) {p : M}
local notation "J" => current g D hs ht r.observer
local notation "T" => r.observer
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht

/-- The weight may be critical. The truncation is independent of its
derivative and only uses the separate escape function s. -/
def sealedWeight (a : ℝ) : M → ℝ :=
  r.domain.indicator ((r.φ * (ramp a ∘ r.s)) * r.h)

theorem sealedWeight_local (a : ℝ) {p : M} (hp : p ∈ r.domain) :
    sealedWeight r a =ᶠ[𝓝 p] (r.φ * (ramp a ∘ r.s)) * r.h :=
  (r.domain_open.eventually_mem hp).mono fun _ h => Set.indicator_of_mem h _

theorem sealedWeight_compact [T2Space M] {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (sealedWeight r a) ∧ tsupport (sealedWeight r a) ⊆ r.domain := by
  obtain ⟨K, hk, hu, hk'⟩ := r.truncate a ha
  have hs : tsupport (sealedWeight r a) ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro p hp
    change sealedWeight r a p ≠ 0 at hp
    by_cases h : p ∈ r.domain
    · rw [(sealedWeight_local r a h).eq_of_nhds, Pi.mul_apply, Pi.mul_apply, Function.comp_apply] at hp
      apply hk' p h
      · exact (r.φ_range p).1.lt_of_ne (fun e => hp (by rw [← e,zero_mul,zero_mul]))
      · by_contra! hlt
        exact hp (by rw [ramp_zero ha hlt.le, mul_zero, zero_mul])
    · exact (hp (Set.indicator_of_notMem h _)).elim
  exact ⟨hk.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hu⟩

theorem sealedWeight_smooth [T2Space M] {a : ℝ} (ha : 0 < a) :
    ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ (sealedWeight r a) := by
  intro p
  by_cases hp : p ∈ r.domain
  · have nh := r.domain_open.mem_nhds hp
    have ds := (r.smooth_s p hp).contMDiffAt nh
    have dh := (r.smooth_h p hp).contMDiffAt nh
    have df := ((ramp_smooth a).contMDiff (r.s p)).comp p ds
    exact (((r.smooth_φ p).mul df).mul dh).congr_of_eventuallyEq (sealedWeight_local r a hp)
  · have h := mt (@(sealedWeight_compact r ha).2 p) hp
    exact contMDiffAt_const.congr_of_eventuallyEq (locally_zero h)

/-- Cost of the past transition only, independent of the level being probed. -/
def baseCost (x : M) := |mvfderiv I₄ r.φ x (J x)|

theorem positive_floor {K : Set M} (hk : IsCompact K) (hu : K ⊆ r.domain) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ K, 2*a ≤ r.s p := by
  rcases K.eq_empty_or_nonempty with he | hn
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨x, hx, le⟩ := hk.exists_isMinOn hn (r.smooth_s.continuousOn.mono hu)
  refine ⟨r.s x / 2, half_pos (r.s_pos x (hu hx)), ?_⟩
  intro p hp
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact le hp

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]
local notation "μ" => chartMeasure g.toPseudoRiemannianMetric r.chart

include hc in
theorem baseCost_integrable : Integrable (baseCost hs ht r) μ := by
  have hcst := (continuous_directional hc ht r.smooth_φ
    (current_smooth g D hs ht _ r.smooth_T)).abs
  have hsub : tsupport (baseCost hs ht r) ⊆ tsupport (fun p => 1 - r.φ p) := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro p hp
    by_contra h
    have hf : r.φ =ᶠ[𝓝 p] fun _ => 1 := by
      filter_upwards [locally_zero h] with q hq
      exact (sub_eq_zero.mp hq).symm
    apply hp
    unfold baseCost
    rw [same_deriv hf, mvfderiv_const]
    simp
  exact chartMeasure_integrable_of_hasCompactSupport _ r.chart_ok hcst
    (r.base_compact.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub)
    (hsub.trans r.base_in_chart)

end TruthMines.Results.VacuumOpticalContinuation
