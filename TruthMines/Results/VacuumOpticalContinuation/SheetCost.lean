module

public import TruthMines.Results.VacuumOpticalContinuation.FluxSupply
public import TruthMines.Results.VacuumOpticalContinuation.Sampling
public import TruthMines.Results.VacuumOpticalContinuation.Segment
public import TruthMines.Results.VacuumOpticalContinuation.Statement.Foliation
public import TruthMines.Results.VacuumOpticalContinuation.Slab
public import TruthMines.Results.VacuumOpticalContinuation.ChartSupply

/-! # An exact slice bound in a characteristic chart -/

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

theorem compact_face (d : ℝ) : IsCompact (face d) :=
  (tile_compact d).prod isCompact_Icc

theorem compact_slab (b d : ℝ) : IsCompact (slab b d) :=
  isCompact_Icc.prod (compact_face d)

namespace Sheet

variable {r} {d : ℝ} (s : Sheet r d)

theorem inside {u : Label} (hu : u ∈ face d) : ((0,u) : Param) ∈ slab s.width d :=
  ⟨⟨le_rfl,s.pos.le⟩,hu⟩

theorem pt_cont : ContinuousOn s.pt (slab s.width d) :=
  s.e.continuousOn_symm.comp (f := s.pack) s.pack.continuous.continuousOn
    (fun _ hz => s.covers _ hz)

theorem vol_cont : ContinuousOn s.vol (slab s.width d) := by
  apply (chartVolumeDensity_contDiffOn g.toPseudoRiemannianMetric s.atlas).continuousOn.comp
    (f := s.pack) s.pack.continuous.continuousOn
  rw [flat_target]
  exact fun _ hz => s.covers _ hz

theorem vol_nonneg (z : Param) : 0 ≤ s.vol z := chartVolumeDensity_nonneg _ _ _

theorem cont_center : ContinuousOn (fun u => s.pt (0,u)) (face d) :=
  s.pt_cont.comp (f := fun u => (0,u)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hu => s.inside hu)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem pullback_bound {b : ℝ} (hb : b ≤ s.width)
    {f : M → ℝ} (hf : Continuous f) (hn : ∀ p, 0 ≤ f p) (hi : Integrable f μ) :
    (∫ z in slab b d, s.vol z * f (s.pt z)) ≤ ∫ p, f p ∂μ := by
  let K := s.pack '' slab b d
  have sub : slab b d ⊆ slab s.width d :=
    Set.prod_mono (Icc_subset_Icc_right hb) Subset.rfl
  have k : IsCompact K := (compact_slab b d).image s.pack.continuous
  have ht : K ⊆ s.e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact s.covers z (sub hz)
  have hu : s.e.symm '' K ⊆ r.chart.source := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact r.in_chart (s.domain z (sub hz))
  have hp := chart_compact_upper g.toPseudoRiemannianMetric r.chart_ok s.atlas k ht hu hf hn hi
  unfold K at hp
  rw [s.mp.setIntegral_image_emb s.pack.toMeasurableEquiv.measurableEmbedding] at hp
  exact hp

include hc hr in
theorem cost_le {a : ℝ} (ha : 0 < a) :
    (∫ u in face d, s.vol (0,u) * surfaceCost hs ht r s.phase a (s.pt (0,u))) ≤
      ∫ p, baseCost hs ht r p ∂μ := by
  let F (z : Param) := s.vol z * surfaceCost hs ht r s.phase a (s.pt z)
  have cf : ContinuousOn F (slab s.width d) := s.vol_cont.mul
    ((surfaceCost_cont hs ht hc r s.phase ha).comp (f := s.pt) s.pt_cont
      fun _ hz => s.domain _ hz)
  refine slice_value (F := F) (compact_face d) s.pos cf ?_
  intro b hb hw
  let P := supply hs ht r s.phase a b
  have cp : Continuous P := supply_cont hs ht hc r s.phase ha b
  have np : ∀ p, 0 ≤ P p := supply_pos hs ht hc hr r s.phase ha hb
  obtain ⟨hi,he⟩ := supply_total hs ht hc r s.phase ha b
  refine le_trans ?_ ((s.pullback_bound hw cp np hi).trans_eq he)
  have sub : slab (2*b) d ⊆ slab s.width d :=
    Set.prod_mono (Icc_subset_Icc_right hw) Subset.rfl
  have kl := compact_slab (2*b) d
  have c1 : ContinuousOn (fun z : Param => deriv (ramp b) z.1 * F z) (slab (2*b) d) :=
    ((ramp_deriv_cont b).comp continuous_fst).continuousOn.mul (cf.mono sub)
  have c2 : ContinuousOn (fun z => s.vol z * P (s.pt z)) (slab (2*b) d) :=
    (s.vol_cont.mono sub).mul (cp.comp_continuousOn (s.pt_cont.mono sub))
  refine setIntegral_mono_on (c1.integrableOn_compact kl) (c2.integrableOn_compact kl)
    kl.measurableSet ?_
  intro z hz
  have h := supply_ge hs ht hc hr r s.phase ha b (s.domain z (sub hz))
  rw [s.level z (sub hz)] at h
  unfold F
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (s.vol_nonneg z)

end Sheet

end TruthMines.Results.VacuumOpticalContinuation
