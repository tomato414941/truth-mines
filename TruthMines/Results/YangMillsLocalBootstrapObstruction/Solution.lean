/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.Statement
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.BaseGauge
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.PerturbedReflection
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.Correlations
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.ReferenceDecay
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.BaseCovariance
import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.StrongCoupling

namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Filter Set Finset
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open Hidden
set_option maxRecDepth 4096
noncomputable section

private theorem limit_preserving {ι : Type*} {l : Filter ι} [l.NeBot]
    {ν : ProbabilityMeasure Config} {P : ι→ProbabilityMeasure Config}
    (h : Tendsto P l (𝓝 ν)) (θ : Config→Config) (hc : Continuous θ)
    (hp : ∀ i,MeasurePreserving θ (P i).toMeasure (P i).toMeasure) :
    MeasurePreserving θ ν.toMeasure ν.toMeasure := by
  refine ⟨hc.measurable,?_⟩
  have ht := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp h
  have he (i : ι) : (P i).map θ=P i := Subtype.ext (hp i).map_eq
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (ht.congr fun i=>he i) h)

private theorem sameLocalData_of_formula (R : ℕ) {β : ℝ} (μ ν : ProbabilityMeasure Config)
    (hν : LocalFormula hiddenLaw field R (β:=β) μ ν) : SameLocalData R μ ν := by
  intro S x hx F hF
  have hi (P : ProbabilityMeasure Config) : Integrable F P.toMeasure :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · have hr (P : ProbabilityMeasure Config) : (∫ U,(F U).re ∂P.toMeasure)=(∫ U,F U ∂P.toMeasure).re := integral_re (hi P)
    rw [← hr μ,← hr ν]
    exact (localFormula_real_same hiddenLaw field R μ ν hν field_mean_zero S x hx
      ⟨fun U=>(F U).re,Complex.continuous_re.comp F.continuous⟩
      (fun U V h=>congrArg Complex.re (hF h))).symm
  · have hr (P : ProbabilityMeasure Config) : (∫ U,(F U).im ∂P.toMeasure)=(∫ U,F U ∂P.toMeasure).im := integral_im (hi P)
    rw [← hr μ,← hr ν]
    exact (localFormula_real_same hiddenLaw field R μ ν hν field_mean_zero S x hx
      ⟨fun U=>(F U).im,Complex.continuous_im.comp F.continuous⟩
      (fun U V h=>congrArg Complex.im (hF h))).symm

private theorem blockPerturbed_reflection (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (μ ν : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (hlim : Tendsto (perturbedFiniteLaw hiddenLaw field field_measurable field_bound R hβ μ hμ)
      atTop (𝓝 ν)) (j : Fin 4) (k : ℤ)
    (hθ : MeasurePreserving (blockReflection j ((period R j:ℤ)*k)) μ.toMeasure μ.toMeasure)
    (hbase : ∀ F : C(Config,ℂ),GaugeInvariant F→FinitePositiveSupport j ((period R j:ℤ)*k) F→
      0≤(reflectedForm μ j ((period R j:ℤ)*k) F).re) :
    ν.toMeasure.map (blockReflection j ((period R j:ℤ)*k))=ν.toMeasure ∧
      PhysicalReflectionPositiveAt ν j ((period R j:ℤ)*k) := by
  let P := perturbedFiniteLaw hiddenLaw field field_measurable field_bound R hβ μ hμ
  let q := (period R j:ℤ)*k
  have hsym := hlim.comp (symmetricMarks_cofinal j k)
  have hp (T : Finset SiteZ4) : MeasurePreserving (blockReflection j q)
      (P (symmetricMarks j k T)).toMeasure (P (symmetricMarks j k T)).toMeasure :=
    perturbation_preserving R hβ μ hμ (symmetricMarks j k T) _ (continuous_blockReflection j q) hθ
      (fun U=>by rw [density_reflect,symmetricMarks_survives])
  have hν := limit_preserving hsym _ (continuous_blockReflection j q) hp
  refine ⟨hν.map_eq,full_reflection_positive_of_finite ν j q hν (fun F hg hs=>?_ )⟩
  let Q : C(Config,ℝ) := ⟨fun U=>(star (F (blockReflection j q U))*F U).re,
    Complex.continuous_re.comp ((F.continuous.comp (continuous_blockReflection j q)).star.mul F.continuous)⟩
  have H (ω : ProbabilityMeasure Config) : (reflectedForm ω j q F).re=∫ U,Q U ∂ω.toMeasure :=
    (Complex.reCLM.integral_comp_comm
      (((F.continuous.comp (continuous_blockReflection j q)).star.mul F.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
  rw [H]
  apply ge_of_tendsto ((ProbabilityMeasure.continuous_integral_continuousMap Q).continuousAt.tendsto.comp hsym)
  apply Eventually.of_forall
  intro T
  change 0≤∫ U,Q U ∂(P (symmetricMarks j k T)).toMeasure
  rw [← H]
  let S := (symmetricMarks j k T).filter (fun z=>k≤z j)
  have he : symmetricMarks j k T=S.image (reflectBlock j k)∪S :=
    symmetricMarks_split j k _ (symmetricMarks_survives j k T)
  change 0≤(reflectedForm (P (symmetricMarks j k T)) j q F).re
  rw [he]
  exact perturbed_complex_nonneg R hβ μ hμ j k S (fun z hz=>(mem_filter.mp hz).2) hθ hbase F hg hs

private theorem mark_zero_translate (R : ℕ) (m : ℕ) :
    (mark R (timeSite m 0)).1=timeSite ((m:ℤ)*period R 0) (markBase R) := by
  have h:=congrArg Prod.fst (timeLink_mark R (m:ℤ) 0)
  have h0 : (mark R 0).1=markBase R := by funext j; simp [mark]
  simpa [timeLink,h0] using h.symm

private theorem two_mark_bounds (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (μ ν : ProbabilityMeasure Config)
    (hμ : IsEvenTimePeriodicLimit 2 β μ)
    (hGibbs : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (hν : LocalFormula hiddenLaw field R (β:=β) μ ν) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧
      ∀ m : ℕ,1≤m→
        let x:=markBase R
        let y:=timeSite ((m:ℤ)*period R 0) x
        let d:=((m:ℝ)+1)*((m:ℝ)+2)
        c/d≤connected ν (plaquette x 1 2) (plaquette y 1 2) ∧
        c/d≤connected ν (innovation β x) (innovation β y) ∧
        connected ν (innovation β x) (innovation β y)≤C/d ∧
        connected ν (plaquette x 1 2) (plaquette y 1 2)-
          connected μ (plaquette x 1 2) (plaquette y 1 2)=connected ν (innovation β x) (innovation β y) := by
  let a := (1/2:ℝ)*Real.exp (-12*β)*haarVariance
  have ha : 0<a := by dsimp [a]; positivity [haarVariance_pos]
  refine ⟨a^2/6,2/3,by positivity,by norm_num,?_⟩
  intro m hm
  let z : SiteZ4 := 0
  let w := timeSite (m:ℤ) z
  have hz2 : Even (z 2) := by simp [z]
  have hw2 : Even (w 2) := by simp [w,z,timeSite]
  have ht : z 0<w 0 := by simp [w,z,timeSite]; omega
  have hzw : z≠w := fun h=>lt_irrefl _ (h ▸ ht)
  have hc : column z=column w := by funext i; simp [column,z,w,timeSite,Fin.succ_ne_zero]
  have hR := raw_and_innovation_covariance R hβ μ ν hGibbs hν hzw
  let d := ((m:ℝ)+1)*((m:ℝ)+2)
  have hd : 0<d := by dsimp [d]; positivity
  have hM := hiddenMoment_pair_bounds z w hc ht
  have hlag : (w 0-z 0).toNat=m := by simp [w,z,timeSite]
  dsimp only at hM
  rw [hlag] at hM
  change (2/3:ℝ)/d≤hiddenMoment hiddenLaw field {z,w} ∧ hiddenMoment hiddenLaw field {z,w}≤(8/3:ℝ)/d at hM
  have hI : Integrable (fun U=>response R β z U*response R β w U) μ.toMeasure :=
    ((response_continuous R hβ z).mul (response_continuous R hβ w)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : a^2≤∫ U,response R β z U*response R β w U ∂μ.toMeasure := by
    have h := integral_mono (integrable_const (a^2)) hI (fun U=>by
      rw [pow_two]
      exact mul_le_mul (response_lower R hβ z hz2 U) (response_lower R hβ w hw2 U) ha.le (response_nonneg R hβ z U))
    simpa using h
  have hi2 : (∫ U,response R β z U*response R β w U ∂μ.toMeasure)≤1 := by
    have h := integral_mono hI (integrable_const (1:ℝ)) (fun U=>by
      simpa using mul_le_mul (response_le_one R hβ z U) (response_le_one R hβ w U)
        (response_nonneg R hβ w U) (by norm_num : (0:ℝ)≤1))
    simpa using h
  have hlow : a^2/6/d≤connected ν (Bc R hβ z) (Bc R hβ w) := by
    rw [hR.2]
    have h := mul_le_mul hM.1 hi1 (sq_nonneg a) (le_trans (by positivity : 0≤(2/3:ℝ)/d) hM.1)
    calc
      _=(1/4:ℝ)*((2/3:ℝ)/d)*a^2 := by ring
      _≤_ := by nlinarith
  have hupp : connected ν (Bc R hβ z) (Bc R hβ w)≤(2/3:ℝ)/d := by
    rw [hR.2]
    have h := mul_le_mul hM.2 hi2 ((sq_nonneg a).trans hi1) (by positivity : 0≤(8/3:ℝ)/d)
    calc
      _≤(1/4:ℝ)*((8/3:ℝ)/d)*1 := by nlinarith
      _=_ := by ring
  have hx : (mark R z).1=markBase R := by funext i; simp [mark,z]
  have hy : (mark R w).1=timeSite ((m:ℤ)*period R 0) (markBase R) := mark_zero_translate R m
  have hWz : (Wc R z : Config→ℝ)=plaquette (markBase R) 1 2 := by
    funext U; rw [show Wc R z U=markedPlaquette R z U from rfl,markedPlaquette_positive_eq R z hz2,hx]
  have hWw : (Wc R w : Config→ℝ)=plaquette (timeSite ((m:ℤ)*period R 0) (markBase R)) 1 2 := by
    funext U; rw [show Wc R w U=markedPlaquette R w U from rfl,markedPlaquette_positive_eq R w hw2,hy]
  have hB (t : SiteZ4) (ht : Even (t 2)) :
      (Bc R hβ t : Config→ℝ)=innovation β (mark R t).1 := by
    funext U
    change 2*((markedPlaquette R t U-referenceMean R β t U)/2)=_
    rw [markedPlaquette_positive_eq R t ht,referenceMean_positive_eq R β t ht]
    unfold innovation; ring
  have hbase : 0≤connected μ (Wc R z) (Wc R w) := by
    rw [hWz,hWw]
    exact base_plaquette_covariance_nonneg hβ hμ (markBase R) (m*period R 0)
  have hraw : a^2/6/d≤connected ν (Wc R z) (Wc R w) := by linarith [hR.1,hR.2,hlow,hbase]
  have hexact : connected ν (Wc R z) (Wc R w)-connected μ (Wc R z) (Wc R w)=
      connected ν (Bc R hβ z) (Bc R hβ w) := by linarith [hR.1,hR.2]
  rw [hWz,hWw] at hraw hexact
  rw [hB z hz2,hB w hw2,hx,hy] at hlow hupp hexact
  exact ⟨hraw,hlow,hupp,hexact⟩

set_option maxHeartbeats 1000000 in
private theorem strong_raw_upper (R : ℕ) {β : ℝ} (hβ : 0≤β) (hsmall : 18*Real.tanh β<1)
    (μ ν : ProbabilityMeasure Config)
    (hGibbs : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (hν : LocalFormula hiddenLaw field R (β:=β) μ ν) :
    ∃ C : ℝ,∀ m : ℕ,1≤m→
      connected ν (plaquette (markBase R) 1 2)
        (plaquette (timeSite ((m:ℤ)*period R 0) (markBase R)) 1 2)≤
          C/(((m:ℝ)+1)*((m:ℝ)+2)) := by
  let q := 18*Real.tanh β
  have hq0 : 0≤q := wilson_rate_nonneg hβ
  have hlim : Tendsto (fun m : ℕ=>(((m:ℝ)+1)*((m:ℝ)+2))*q^m) atTop (𝓝 0) := by
    have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0 hsmall
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hsmall
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hsmall
    convert (h2.add (h1.const_mul 3)).add (h0.const_mul 2) using 1
    · funext m; ring
    · ring
  obtain ⟨B,hB⟩ := hlim.bddAbove_range
  refine ⟨1296*B+2/3,?_⟩
  intro m hm
  let z : SiteZ4 := 0
  let w := timeSite (m:ℤ) z
  have hzw : z≠w := by intro he; have :=congrFun he 0; simp [z,w,timeSite] at this; omega
  have ht : z 0<w 0 := by simp [z,w,timeSite]; omega
  have hc : column z=column w := by funext i; simp [column,z,w,timeSite,Fin.succ_ne_zero]
  have hz2 : Even (z 2) := by simp [z]
  have hw2 : Even (w 2) := by simp [z,w,timeSite]
  have hx : (mark R z).1=markBase R := by funext i; simp [mark,z]
  have hy : (mark R w).1=timeSite ((m:ℤ)*period R 0) (markBase R) := mark_zero_translate R m
  have hWz : (Wc R z : Config→ℝ)=plaquette (markBase R) 1 2 := by
    funext U; rw [show Wc R z U=markedPlaquette R z U from rfl,markedPlaquette_positive_eq R z hz2,hx]
  have hWw : (Wc R w : Config→ℝ)=plaquette (timeSite ((m:ℤ)*period R 0) (markBase R)) 1 2 := by
    funext U; rw [show Wc R w U=markedPlaquette R w U from rfl,markedPlaquette_positive_eq R w hw2,hy]
  let b := (markBase R) 0+1
  have hS (e : LinkZ4) (he : e∈nearLinks (mark R w)) : b+(m:ℤ)≤e.1 0 := by
    have h := (abs_le.mp ((mem_nearLinks _ _).mp he 0)).1
    rw [hy] at h
    simp [timeSite] at h
    have hp := period_large R 0
    dsimp [b]
    nlinarith
  have hT (e : LinkZ4) (he : e∈nearLinks (mark R z)) : e.1 0≤b := by
    have h := (abs_le.mp ((mem_nearLinks _ _).mp he 0)).2
    rw [hx] at h
    dsimp [b]; omega
  have h := covariance_relative_bound hβ hsmall.le μ hGibbs (Wc R w) (Wc R z)
    (markedPlaquette_dependsOn R w) (markedPlaquette_dependsOn R z) b m hS hT
    (abs_markedPlaquette_le_one R w) (abs_markedPlaquette_le_one R z)
  have hcard : (nearLinks (mark R w)).card≤324 := by
    unfold nearLinks
    exact Finset.card_image_le.trans (by norm_num)
  have hbase : connected μ (Wc R z) (Wc R w)≤1296*q^m := by
    rw [show connected μ (Wc R z) (Wc R w)=connected μ (Wc R w) (Wc R z) by
      unfold connected; simp [mul_comm]]
    have hc' : ((nearLinks (mark R w)).card:ℝ)≤324 := by exact_mod_cast hcard
    have hcardmul : (4:ℝ)*1^2*(nearLinks (mark R w)).card≤(4:ℝ)*324 := by
      rw [one_pow,mul_one]
      exact mul_le_mul_of_nonneg_left hc' (by norm_num)
    calc
      _ ≤ |connected μ (Wc R w) (Wc R z)| := le_abs_self _
      _ ≤ 4*1^2*(nearLinks (mark R w)).card*q^m := h
      _ ≤ (4*324)*q^m := mul_le_mul_of_nonneg_right hcardmul (pow_nonneg hq0 m)
      _ = _ := by rw [show (4:ℝ)*324=1296 by norm_num]
  have hR := raw_and_innovation_covariance R hβ μ ν hGibbs hν hzw
  let d := ((m:ℝ)+1)*((m:ℝ)+2)
  have hd : 0<d := by dsimp [d]; positivity
  have hM := (hiddenMoment_pair_bounds z w hc ht).2
  have hlag : (w 0-z 0).toNat=m := by simp [w,z,timeSite]
  rw [hlag] at hM
  change hiddenMoment hiddenLaw field {z,w}≤(8/3:ℝ)/d at hM
  have hI : Integrable (fun U=>response R β z U*response R β w U) μ.toMeasure :=
    ((response_continuous R hβ z).mul (response_continuous R hβ w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi : (∫ U,response R β z U*response R β w U ∂μ.toMeasure)≤1 := by
    have h := integral_mono hI (integrable_const (1:ℝ)) (fun U=>by
      simpa only [one_mul] using mul_le_mul (response_le_one R hβ z U) (response_le_one R hβ w U)
        (response_nonneg R hβ w U) (by norm_num : (0:ℝ)≤1))
    simpa using h
  have hi0 : 0≤∫ U,response R β z U*response R β w U ∂μ.toMeasure :=
    integral_nonneg (fun U=>mul_nonneg (response_nonneg R hβ z U) (response_nonneg R hβ w U))
  have hp := mul_le_mul hM hi hi0 (by positivity : 0≤(8/3:ℝ)/d)
  have hB' : d*q^m≤B := hB ⟨m,rfl⟩
  have hh : q^m≤B/d := (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact hB')
  change connected ν (plaquette (markBase R) 1 2)
    (plaquette (timeSite ((m:ℤ)*period R 0) (markBase R)) 1 2)≤_
  rw [← hWz,← hWw,hR.1]
  have he : (1/4:ℝ)*hiddenMoment hiddenLaw field {z,w}*
      (∫ U,response R β z U*response R β w U ∂μ.toMeasure)≤(2/3:ℝ)/d := by
    calc
      _ = (1/4:ℝ)*(hiddenMoment hiddenLaw field {z,w}*
        (∫ U,response R β z U*response R β w U ∂μ.toMeasure)) := by ring
      _ ≤ (1/4:ℝ)*((8/3:ℝ)/d*1) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ 1296*q^m+(2/3:ℝ)/d := add_le_add hbase he
    _ ≤ 1296*(B/d)+(2/3:ℝ)/d := add_le_add
      (mul_le_mul_of_nonneg_left hh (show 0≤(1296:ℝ) by norm_num)) le_rfl
    _ = _ := by ring


public theorem main : Claim.main := by
  intro R β hβ
  obtain ⟨μ,φ,hφ,hlim,hcluster,hμ⟩ := exists_cubicWilsonLimit R β
  have hGibbs := isSingleSiteGibbs_of_isEvenTimePeriodicLimit hμ
  obtain ⟨ν,hνlim,hν⟩ := exists_perturbedLimit hiddenLaw field field_measurable field_bound R hβ μ hGibbs
  have hμg := cubicLimit_gaugeLaw hφ hlim
  have hνg : GaugeInvariantLaw ν := by
    intro g
    have hg : MeasurePreserving (gaugeTransformZ4 g) μ.toMeasure μ.toMeasure :=
      ⟨(continuous_gaugeTransform g).measurable,hμg g⟩
    exact (limit_preserving hνlim _ (continuous_gaugeTransform g) (fun T=>
      perturbation_preserving R hβ μ hGibbs T _ (continuous_gaugeTransform g) hg
        (density_gauge R β T g))).map_eq
  refine ⟨μ,ν,hcluster,hμg,hνg,sameLocalData_of_formula R μ ν hν,?_,?_,?_,
    two_mark_bounds R hβ μ ν hμ hGibbs hν⟩
  · intro j k
    exact blockPerturbed_reflection R hβ μ ν hGibbs hνlim j k
      (cubicLimit_blockReflection_preserving hlim hμ j ((period R j:ℤ)*k))
      (fun F hg hs=>base_link_all_axes_nonneg hβ hlim hμ j ((period R j:ℤ)*k) F hg hs)
  · intro hcl
    apply full_clustering_of_local
    intro S T F G hF hG
    exact local_temporalClustering R hβ hν (limit_preserves_translate hμ) hcl F G hF hG
  · intro hsmall
    have hμcl : TimeClustering μ (period R 0) := full_clustering_of_local μ _ (fun S T F G hF hG=>
      local_reference_clustering hβ hsmall μ hGibbs (period R 0) (by have :=period_large R 0; omega) F G hF hG)
    exact ⟨full_clustering_of_local ν _ (fun S T F G hF hG=>
      local_temporalClustering R hβ hν (limit_preserves_translate hμ) hμcl F G hF hG),
      strong_raw_upper R hβ hsmall μ ν hGibbs hν⟩

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
