/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.BaseWilson
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Finset Set Filter
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
set_option maxRecDepth 4096
noncomputable section

def FinitePositiveSupport (j : Fin 4) (k : ℤ) (F : Config→ℂ) : Prop :=
  ∃ S : Finset LinkZ4, (∀ e∈S,k≤e.1 j) ∧ DependsOn F S

theorem finitePositive_translate (k d : ℤ) {F : Config→ℂ} (hF : FinitePositiveSupport 0 k F) :
    FinitePositiveSupport 0 (k+d) (fun U=>F (translate d U)) := by
  obtain ⟨S,hS,hdep⟩ := hF
  refine ⟨S.image (timeLink d),?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    have := hS a ha
    simp [timeLink,timeSite]
    omega
  · intro U V hUV
    apply hdep
    intro e he
    exact hUV (timeLink d e) (Finset.mem_image.mpr ⟨e,he,rfl⟩)

theorem gaugeInvariant_translate {F : Config→ℂ} (hF : GaugeInvariant F) (d : ℤ) :
    GaugeInvariant (fun U=>F (translate d U)) := by
  intro g U
  change F (translate d (gaugeTransformZ4 g U))=_
  rw [translate_gauge,hF]

theorem finitePositive_perm (σ : Equiv.Perm (Fin 4)) (j : Fin 4) (k : ℤ) {F : Config→ℂ}
    (hF : FinitePositiveSupport j k F) :
    FinitePositiveSupport (σ j) k (fun U=>F (permuteConfig σ U)) := by
  obtain ⟨S,hS,hdep⟩ := hF
  let f : LinkZ4→LinkZ4 := fun e=>(permuteSite σ e.1,σ e.2)
  refine ⟨S.image f,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    simpa [f,permuteSite] using hS a ha
  · intro U V hUV
    apply hdep
    intro e he
    exact hUV (f e) (Finset.mem_image.mpr ⟨e,he,rfl⟩)

theorem gaugeInvariant_perm (σ : Equiv.Perm (Fin 4)) {F : Config→ℂ} (hF : GaugeInvariant F) :
    GaugeInvariant (fun U=>F (permuteConfig σ U)) := by
  intro g U
  have he : permuteConfig σ (gaugeTransformZ4 g U)=
      gaugeTransformZ4 (fun x=>g (permuteSite σ x)) (permuteConfig σ U) := by
    funext e
    simp only [permuteConfig,gaugeTransformZ4]
    have hu : shiftSiteZ4 (permuteSite σ e.1) (σ e.2)=permuteSite σ (shiftSiteZ4 e.1 e.2) := by
      funext q
      simp only [shiftSiteZ4,permuteSite,Function.update_apply]
      by_cases h : q=σ e.2
      · subst q; simp
      · have hn : σ.symm q≠e.2 := fun he=>h ((Equiv.symm_apply_eq σ).mp he)
        simp [h,hn]
    rw [hu]
  change F (permuteConfig σ (gaugeTransformZ4 g U))=_
  rw [he,hF]

def reflectedForm (ν : ProbabilityMeasure Config) (j : Fin 4) (k : ℤ)
    (F : C(Config,ℂ)) : ℂ :=
  ∫ U,star (F (blockReflection j k U))*F U ∂ν.toMeasure

theorem base_link_zero_nonneg {β : ℝ} (hβ : 0≤β) {μ : ProbabilityMeasure Config}
    (hμ : IsEvenTimePeriodicLimit 2 β μ) (F : C(Config,ℂ)) (hF : GaugeInvariant F)
    (hs : FinitePositiveSupport 0 0 F) : 0≤(reflectedForm μ 0 0 F).re := by
  obtain ⟨S,hS,hdep⟩ := hs
  let b := S.sup (fun e=> (e.1 0).toNat)
  have hb : DependsOnWindow 0 b F := by
    intro U V huv
    apply hdep
    intro e he
    apply huv e (hS e he)
    have ht := Finset.le_sup (f:=fun e=>(e.1 0).toNat) he
    have h0 := hS e he
    omega
  let G : futureObservables (SUN 2) := ⟨F,hF,b,hb⟩
  have hp := limit_link_oneStep_nonneg hμ hβ G
  unfold reflectedForm
  let Q := fun U=>star (F (blockReflection 0 0 U))*F U
  have hc : Continuous Q := ((F.continuous.comp (continuous_blockReflection 0 0)).star).mul F.continuous
  have htrans := limit_preserves_translate hμ 1
  have he : (∫ U,Q U ∂μ.toMeasure)=∫ U,Q (translate 1 U) ∂μ.toMeasure := by
    exact (htrans.integral_comp' Q).symm
  change 0≤(∫ U,Q U ∂μ.toMeasure).re
  rw [he]
  have hθ (U : Config) : blockReflection 0 0 (translate 1 U)=reflection U := by
    rw [blockReflection_zero_axis,translate_add,neg_add_cancel,translate_zero]
  simpa [Q,hθ,G] using hp

theorem base_link_time_nonneg {β : ℝ} (hβ : 0≤β) {μ : ProbabilityMeasure Config}
    (hμ : IsEvenTimePeriodicLimit 2 β μ) (k : ℤ) (F : C(Config,ℂ)) (hF : GaugeInvariant F)
    (hs : FinitePositiveSupport 0 k F) : 0≤(reflectedForm μ 0 k F).re := by
  let G : C(Config,ℂ) := ⟨F ∘ translate (-k),F.continuous.comp (continuous_translate _)⟩
  have hGs : FinitePositiveSupport 0 0 G := by
    simpa [G,Function.comp_def] using finitePositive_translate k (-k) hs
  have hGg := gaugeInvariant_translate hF (-k)
  have hp := base_link_zero_nonneg hβ hμ G hGg hGs
  unfold reflectedForm at hp ⊢
  let Q := fun U=>star (G (blockReflection 0 0 U))*G U
  have hc : Continuous Q := (G.continuous.comp (continuous_blockReflection 0 0)).star.mul G.continuous
  have ht := limit_preserves_translate hμ k
  have he : (∫ U,Q U ∂μ.toMeasure)=∫ U,Q (translate k U) ∂μ.toMeasure := by
    exact (ht.integral_comp' Q).symm
  change 0≤(∫ U,Q U ∂μ.toMeasure).re at hp
  rw [he] at hp
  simpa [Q,G,Function.comp_def,← blockReflection_translate,translate_add,neg_add_cancel,translate_zero] using hp

theorem base_link_all_axes_nonneg {R : ℕ} {β : ℝ} (hβ : 0≤β)
    {μ : ProbabilityMeasure Config} {φ : ℕ→ℕ}
    (hlim : Tendsto (fun n=>periodicWilsonLaw R (φ n) β) atTop (𝓝 μ))
    (hμ : IsEvenTimePeriodicLimit 2 β μ) (j : Fin 4) (k : ℤ)
    (F : C(Config,ℂ)) (hF : GaugeInvariant F) (hs : FinitePositiveSupport j k F) :
    0≤(reflectedForm μ j k F).re := by
  let σ := Equiv.swap j 0
  let G : C(Config,ℂ) := ⟨F ∘ permuteConfig σ,F.continuous.comp (continuous_permuteConfig σ)⟩
  have hGs : FinitePositiveSupport 0 k G := by
    simpa [G,σ,Function.comp_def] using finitePositive_perm σ j k hs
  have hGg := gaugeInvariant_perm σ hF
  have hp := base_link_time_nonneg hβ hμ k G hGg hGs
  have hσ : σ j=0 := Equiv.swap_apply_left _ _
  have hpσ := cubicLimit_perm_preserving hlim σ
  let Q := fun U=>star (F (blockReflection j k U))*F U
  have hc : Continuous Q := (F.continuous.comp (continuous_blockReflection j k)).star.mul F.continuous
  have he : (∫ U,Q U ∂μ.toMeasure)=∫ U,Q (permuteConfig σ U) ∂μ.toMeasure := by
    calc
      _ = ∫ U,Q U ∂μ.toMeasure.map (permuteConfig σ) := by rw [hpσ.map_eq]
      _ = _ := integral_map hpσ.measurable.aemeasurable hc.aestronglyMeasurable
  change 0≤(∫ U,Q U ∂μ.toMeasure).re
  rw [he]
  have hθ (U : Config) := blockReflection_permute σ j k U
  simp only [hσ] at hθ
  simpa [reflectedForm,Q,G,Function.comp_def,← hθ] using hp

theorem reflectedForm_im_zero (ν : ProbabilityMeasure Config) (j : Fin 4) (k : ℤ)
    (hν : MeasurePreserving (blockReflection j k) ν.toMeasure ν.toMeasure)
    (F : C(Config,ℂ)) : (reflectedForm ν j k F).im=0 := by
  let Q := fun U=>star (F (blockReflection j k U))*F U
  have hc : Continuous Q := (F.continuous.comp (continuous_blockReflection j k)).star.mul F.continuous
  have hi : Integrable Q ν.toMeasure := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ U,Q U ∂ν.toMeasure)=∫ U,Q (blockReflection j k U) ∂ν.toMeasure := by
    calc
      _ = ∫ U,Q U ∂ν.toMeasure.map (blockReflection j k) := by rw [hν.map_eq]
      _ = _ := integral_map hν.measurable.aemeasurable hc.aestronglyMeasurable
  have hstar (U : Config) : Q (blockReflection j k U)=star (Q U) := by
    simp [Q,blockReflection_involutive j k U,mul_comm]
  simp_rw [hstar] at he
  simp only [Complex.star_def] at he
  rw [integral_conj] at he
  have h := congrArg Complex.im he
  change (∫ U,Q U ∂ν.toMeasure).im=0
  simp at h
  linarith

theorem halfspace_local_approx (j : Fin 4) (k : ℤ) (F : C(Config,ℂ))
    (hFg : GaugeInvariant F) (hFs : DependsOn F {e : LinkZ4 | k≤e.1 j})
    {ε : ℝ} (hε : 0<ε) :
    ∃ G : C(Config,ℂ),GaugeInvariant G ∧ FinitePositiveSupport j k G ∧ ∀ U,‖F U-G U‖≤ε := by
  classical
  obtain ⟨S,hS⟩ := LocalWilson.finite_control F hε
  let G : C(Config,ℂ) := ⟨localAverage (sunHaar 2) S F,continuous_localAverage _ _ F.continuous⟩
  have hG : GaugeInvariant G := gaugeInvariant_localAverage _ _ F.continuous hFg
  have hhalf : DependsOn G {e : LinkZ4 | k≤e.1 j} := by
    intro U V huv
    change (∫ W,F (S.piecewise U W) ∂Measure.infinitePi (fun _ : LinkZ4=>sunHaar 2))=
      ∫ W,F (S.piecewise V W) ∂Measure.infinitePi (fun _ : LinkZ4=>sunHaar 2)
    apply integral_congr_ae
    filter_upwards with W
    apply hFs
    intro e he
    by_cases hm : e∈S
    · simp [Finset.piecewise_eq_of_mem,hm,huv e he]
    · simp [Finset.piecewise_eq_of_notMem,hm]
  have hloc : DependsOn G (S.filter fun e=>k≤e.1 j) := by
    apply DependsOn.mono _ (dependsOn_inter (dependsOn_localAverage _ _ _) hhalf)
    intro e he
    exact Finset.mem_filter.mpr he
  refine ⟨G,hG,⟨_,fun e he=>(Finset.mem_filter.mp he).2,hloc⟩,?_⟩
  intro U
  let P := Measure.infinitePi (fun _ : LinkZ4=>sunHaar 2)
  have hp : Continuous (fun W : Config=>S.piecewise U W) := by
    apply continuous_pi
    intro e
    by_cases he : e∈S
    · simpa [Finset.piecewise_eq_of_mem,he] using (continuous_const : Continuous fun _ : Config=>U e)
    · simpa [Finset.piecewise_eq_of_notMem,he] using (continuous_apply e : Continuous fun W : Config=>W e)
  have hi : Integrable (fun W : Config=>F (S.piecewise U W)) P :=
    (F.continuous.comp hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ‖F U-∫ W,F (S.piecewise U W) ∂P‖≤ε
  rw [← show (∫ _ : Config,F U ∂P)=F U by simp [P],← integral_sub (integrable_const _) hi]
  simpa [P] using norm_integral_le_of_norm_le_const (μ:=P)
    (f:=fun W=>F U-F (S.piecewise U W)) (C:=ε)
    (Eventually.of_forall fun W=>(hS U (S.piecewise U W) (fun e he=>by simp [Finset.piecewise_eq_of_mem,he])).le)

theorem full_reflection_positive_of_finite (ν : ProbabilityMeasure Config) (j : Fin 4) (k : ℤ)
    (hν : MeasurePreserving (blockReflection j k) ν.toMeasure ν.toMeasure)
    (hfin : ∀ F : C(Config,ℂ),GaugeInvariant F→FinitePositiveSupport j k F→
      0≤(reflectedForm ν j k F).re) :
    PhysicalReflectionPositiveAt ν j k := by
  intro F hFg hFs
  change (reflectedForm ν j k F).im=0 ∧ 0≤(reflectedForm ν j k F).re
  refine ⟨reflectedForm_im_zero ν j k hν F,?_⟩
  obtain ⟨G,hG⟩ : ∃ G : ℕ→C(Config,ℂ),∀ n,
      GaugeInvariant (G n) ∧ FinitePositiveSupport j k (G n) ∧
        ∀ U,‖F U-G n U‖≤1/((n:ℝ)+1) :=
    ⟨fun n=>Classical.choose (halfspace_local_approx j k F hFg hFs
      (show 0<1/((n:ℝ)+1) by positivity)),fun n=>Classical.choose_spec
        (halfspace_local_approx j k F hFg hFs (show 0<1/((n:ℝ)+1) by positivity))⟩
  have hnorm (n : ℕ) : ‖F-G n‖≤1/((n:ℝ)+1) :=
    (ContinuousMap.norm_le (F-G n) (by positivity)).mpr (hG n).2.2
  have hGlim : Tendsto G atTop (𝓝 F) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have he : (fun n=>dist (G n) F)=(fun n=>‖F-G n‖) := by funext n; rw [dist_comm,dist_eq_norm]
    rw [he]
    exact squeeze_zero (fun _=>norm_nonneg _) hnorm tendsto_one_div_add_atTop_nhds_zero_nat
  have hCont : Continuous (fun H : C(Config,ℂ)=>reflectedForm ν j k H) := by
    let T : C(Config,ℂ)→L[ℂ] C(Config,ℂ) :=
      ContinuousMap.compCLM ℂ ℂ ⟨blockReflection j k,continuous_blockReflection j k⟩
    let L : C(Config,ℂ)→ℂ := fun Q=>∫ U,Q U ∂ν.toMeasure
    have hL : Continuous L := by
      apply LipschitzWith.continuous (K:=1)
      apply LipschitzWith.of_dist_le_mul
      intro f g
      simp only [L,NNReal.coe_one,one_mul,dist_eq_norm]
      rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      simpa using norm_integral_le_of_norm_le_const (μ:=ν.toMeasure)
        (f:=fun U=>f U-g U) (C:=‖f-g‖)
        (Eventually.of_forall fun U=>(f-g).norm_coe_le_norm U)
    exact hL.comp ((T.continuous.star).mul continuous_id)
  exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hCont.continuousAt.tendsto.comp hGlim))
    (Eventually.of_forall fun n=>hfin _ (hG n).1 (hG n).2.1)

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
