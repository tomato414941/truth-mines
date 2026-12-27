/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.PerturbationLimit
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.HiddenDecay
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.MarkTransforms
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction
open MeasureTheory Finset Set Filter
open scoped BigOperators Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open Hidden
set_option maxRecDepth 4096
noncomputable section

theorem touchedMarks_near (R : ℕ) (z : SiteZ4) :
    touchedMarks R (nearLinks (mark R z))={z} := by
  ext w
  simp [mark_mem_near_iff]

theorem local_mean_one_mark {R : ℕ} {β : ℝ} {μ ν : ProbabilityMeasure Config}
    (hν : LocalFormula hiddenLaw field R (β:=β) μ ν) (z : SiteZ4) (F : C(Config,ℝ))
    (hF : DependsOn F (nearLinks (mark R z))) :
    (∫ U,F U ∂ν.toMeasure)=∫ U,F U ∂μ.toMeasure := by
  rw [hν _ F hF,touchedMarks_near,show ({z}:Finset SiteZ4)=insert z ∅ by simp,
    Finset.sum_powerset_insert (by simp)]
  simp [markProduct,hiddenMoment_singleton,field_mean_zero]

theorem local_pair_moment {R : ℕ} {β : ℝ} {μ ν : ProbabilityMeasure Config}
    (hν : LocalFormula hiddenLaw field R (β:=β) μ ν)
    {z w : SiteZ4} (hzw : z≠w) (F G : C(Config,ℝ))
    (hF : DependsOn F (nearLinks (mark R z))) (hG : DependsOn G (nearLinks (mark R w))) :
    (∫ U,F U*G U ∂ν.toMeasure)=
      (∫ U,F U*G U ∂μ.toMeasure)+(1/4:ℝ)*hiddenMoment hiddenLaw field {z,w}*
        (∫ U,F U*G U*markedTilt R β z U*markedTilt R β w U ∂μ.toMeasure) := by
  let T := nearLinks (mark R z)∪nearLinks (mark R w)
  have hdep : DependsOn (F*G) T := by
    intro U V huv
    simp only [ContinuousMap.mul_apply]
    rw [hF (fun e he=>huv e (mem_union_left _ he)),hG (fun e he=>huv e (mem_union_right _ he))]
  have he := hν T (F*G) hdep
  rw [show touchedMarks R T=insert z (insert w ∅) by simp [T,touchedMarks_union,touchedMarks_near],
    Finset.sum_powerset_insert (by simpa using hzw),
    Finset.sum_powerset_insert (by simp : w∉(∅:Finset SiteZ4)),
    Finset.sum_powerset_insert (by simp : w∉(∅:Finset SiteZ4))] at he
  simp [ContinuousMap.mul_apply,markProduct,hiddenMoment_singleton,field_mean_zero,hzw] at he
  convert he using 1
  ring_nf

theorem local_siteAverage_dependsOn (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) (F : C(Config,ℝ))
    (hF : DependsOn F (nearLinks (mark R z))) :
    DependsOn (siteAverage (sunHaar 2) (linkEnergy β) (mark R z) F) (nearLinks (mark R z)) := by
  apply DependsOn.mono _ (dependsOn_siteAverage (ν:=sunHaar 2)
    (finiteRangeInteraction_linkEnergy (N:=2) hβ).dependsOn (mark R z) hF)
  intro e he
  simp only [Finset.mem_coe,Finset.mem_erase,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and] at he
  rcases he.2 with he | ⟨k,rfl⟩
  · exact he
  · exact (mem_nearLinks _ _).mpr fun j=>abs_coord_linkNeighbour_sub_le _ _ j

theorem integral_resample_two (R : ℕ) {β : ℝ} (hβ : 0≤β) (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    {z w : SiteZ4} (hzw : z≠w) (F G : C(Config,ℝ))
    (hF : DependsOn F (nearLinks (mark R z))) (hG : DependsOn G (nearLinks (mark R w))) :
    (∫ U,F U*G U ∂μ.toMeasure)=
      ∫ U,siteAverage (sunHaar 2) (linkEnergy β) (mark R z) F U*
        siteAverage (sunHaar 2) (linkEnergy β) (mark R w) G U ∂μ.toMeasure := by
  let Z := nearLinks (mark R z)
  let W := nearLinks (mark R w)
  let A := siteAverage (sunHaar 2) (linkEnergy β) (mark R z) F
  let B := siteAverage (sunHaar 2) (linkEnergy β) (mark R w) G
  have hdep : ∀ (P Q : Config→ℝ),DependsOn P Z→DependsOn Q W→
      DependsOn (fun U=>P U*Q U) (Z∪W : Finset LinkZ4) := by
    intro P Q hp hq U V huv
    change P U*Q U=P V*Q V
    rw [hp (fun e he=>huv e (mem_union_left _ he)),hq (fun e he=>huv e (mem_union_right _ he))]
  have hother : ∀ (P : Config→ℝ),DependsOn P Z→∀ U a,P (Function.update U (mark R w) a)=P U := by
    intro P hp U a
    apply hp
    intro e he
    have hn : e≠mark R w := fun h=>hzw ((mark_mem_near_iff R z w).mp (h ▸ (Finset.mem_coe.mp he))).symm
    exact Function.update_of_ne hn _ _
  have hother' : ∀ U a,G (Function.update U (mark R z) a)=G U := by
    intro U a
    apply hG
    intro e he
    have hn : e≠mark R z := fun h=>hzw ((mark_mem_near_iff R w z).mp (h ▸ (Finset.mem_coe.mp he)))
    exact Function.update_of_ne hn _ _
  have hA : Continuous A := continuous_siteAverage ((finiteRangeInteraction_linkEnergy (N:=2) hβ).continuous _) F.continuous
  have hAd : DependsOn A Z := local_siteAverage_dependsOn R hβ z F hF
  have h1 := hμ (mark R z) (fun U=>F U*G U) (F.continuous.mul G.continuous) ⟨_,hdep F G hF hG⟩
  change (∫ U,siteAverage (sunHaar 2) (linkEnergy β) (mark R z) (fun U=>F U*G U) U ∂μ.toMeasure)=_ at h1
  simp_rw [siteAverage_mul_of_update_eq _ _ _ _ (G:=G) hother'] at h1
  have h2 := hμ (mark R w) (fun U=>G U*A U) (G.continuous.mul hA) ⟨Z∪W,by
    simpa only [mul_comm (G _) (A _)] using hdep A G hAd hG⟩
  change (∫ U,siteAverage (sunHaar 2) (linkEnergy β) (mark R w) (fun U=>G U*A U) U ∂μ.toMeasure)=_ at h2
  simp_rw [siteAverage_mul_of_update_eq _ _ _ _ (G:=A) (hother A hAd)] at h2
  rw [← h1]
  change (∫ U,A U*G U ∂μ.toMeasure)=∫ U,A U*B U ∂μ.toMeasure
  simpa [A,B,mul_comm] using h2.symm

def Wc (R : ℕ) (z : SiteZ4) : C(Config,ℝ) :=
  ⟨markedPlaquette R z,continuous_markedPlaquette R z⟩

def hc (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) : C(Config,ℝ) :=
  ⟨markedTilt R β z,continuous_markedTilt R hβ z⟩

def Bc (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) : C(Config,ℝ) :=
  ⟨fun U=>2*markedTilt R β z U,continuous_const.mul (continuous_markedTilt R hβ z)⟩

theorem local_mul_dependsOn {F G : C(Config,ℝ)} {S : Finset LinkZ4}
    (hF : DependsOn F S) (hG : DependsOn G S) : DependsOn (F*G) S := by
  intro U V he
  simp only [ContinuousMap.mul_apply]
  rw [hF he,hG he]

theorem Bc_dependsOn (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) :
    DependsOn (Bc R hβ z) (nearLinks (mark R z)) := by
  intro U V he
  simp [Bc,hc,markedTilt_dependsOn R hβ z he]

theorem siteAverage_Bc_zero (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) (U : Config) :
    siteAverage (sunHaar 2) (linkEnergy β) (mark R z) (Bc R hβ z) U=0 := by
  change (∫ a,2*markedTilt R β z (Function.update U (mark R z) a)
      ∂conditionalLaw R β z U)=0
  rw [integral_const_mul]
  change 2*siteAverage (sunHaar 2) (linkEnergy β) (mark R z) (markedTilt R β z) U=0
  rw [markedTilt_centered R hβ,mul_zero]

theorem siteAverage_Bc_hc_eq_response (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) (U : Config) :
    siteAverage (sunHaar 2) (linkEnergy β) (mark R z) (Bc R hβ z*hc R hβ z) U=response R β z U := by
  letI := conditionalLaw_probability R hβ z U
  let h := fun a : SUN 2=>markedTilt R β z (Function.update U (mark R z) a)
  let W := fun a : SUN 2=>markedPlaquette R z (Function.update U (mark R z) a)
  let q := referenceMean R β z U
  have hh : Integrable h (conditionalLaw R β z U) := ((continuous_markedTilt R hβ z).comp
    (continuous_update_right U _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWh : Integrable (fun a=>W a*h a) (conditionalLaw R β z U) :=
    (((continuous_markedPlaquette R z).mul (continuous_markedTilt R hβ z)).comp
      (continuous_update_right U _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : ∫ a,h a ∂conditionalLaw R β z U=0 := markedTilt_centered R hβ z U
  change (∫ a,2*h a*h a ∂conditionalLaw R β z U)=∫ a,W a*h a ∂conditionalLaw R β z U
  rw [show (fun a=>2*h a*h a)=(fun a=>W a*h a-q*h a) by
    funext a; unfold h W q; simp only [markedTilt,referenceMean_update_self]; ring,
    integral_sub hWh (hh.const_mul _),integral_const_mul,h0,mul_zero,sub_zero]

theorem raw_and_innovation_covariance (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (μ ν : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (hν : LocalFormula hiddenLaw field R (β:=β) μ ν)
    {z w : SiteZ4} (hzw : z≠w) :
    let excess := (1/4:ℝ)*hiddenMoment hiddenLaw field {z,w}*
      (∫ U,response R β z U*response R β w U ∂μ.toMeasure)
    connected ν (Wc R z) (Wc R w)=connected μ (Wc R z) (Wc R w)+excess ∧
      connected ν (Bc R hβ z) (Bc R hβ w)=excess := by
  let A := Wc R z
  let B := Wc R w
  let X := Bc R hβ z
  let Y := Bc R hβ w
  have hA : DependsOn A (nearLinks (mark R z)) := markedPlaquette_dependsOn R z
  have hB : DependsOn B (nearLinks (mark R w)) := markedPlaquette_dependsOn R w
  have hX := Bc_dependsOn R hβ z
  have hY := Bc_dependsOn R hβ w
  have hhz := markedTilt_dependsOn R hβ z
  have hhw := markedTilt_dependsOn R hβ w
  have hpair (P Q : C(Config,ℝ)) (hp : DependsOn P (nearLinks (mark R z)))
      (hq : DependsOn Q (nearLinks (mark R w))) :
      (∫ U,P U*Q U*markedTilt R β z U*markedTilt R β w U ∂μ.toMeasure)=
        ∫ U,siteAverage (sunHaar 2) (linkEnergy β) (mark R z) (P*hc R hβ z) U*
          siteAverage (sunHaar 2) (linkEnergy β) (mark R w) (Q*hc R hβ w) U ∂μ.toMeasure := by
    rw [← integral_resample_two R hβ μ hμ hzw _ _ (local_mul_dependsOn hp hhz) (local_mul_dependsOn hq hhw)]
    apply integral_congr_ae
    filter_upwards with U
    change P U*Q U*markedTilt R β z U*markedTilt R β w U=
      (P U*markedTilt R β z U)*(Q U*markedTilt R β w U)
    ring
  have hzero (a : SiteZ4) : ∫ U,Bc R hβ a U ∂μ.toMeasure=0 := by
    have h := hμ (mark R a) (Bc R hβ a) (Bc R hβ a).continuous ⟨_,Bc_dependsOn R hβ a⟩
    change (∫ U,siteAverage (sunHaar 2) (linkEnergy β) (mark R a) (Bc R hβ a) U ∂μ.toMeasure)=_ at h
    simpa [siteAverage_Bc_zero R hβ] using h.symm
  change connected ν A B=connected μ A B+_ ∧ connected ν X Y=_
  constructor
  · unfold connected
    rw [local_pair_moment hν hzw A B hA hB,hpair A B hA hB,
      local_mean_one_mark hν z A hA,local_mean_one_mark hν w B hB]
    change _+_*(∫ U,response R β z U*response R β w U ∂μ.toMeasure)-_ = _
    ring
  · unfold connected
    rw [local_pair_moment hν hzw X Y hX hY,hpair X Y hX hY,
      local_mean_one_mark hν z X hX,local_mean_one_mark hν w Y hY,
      hzero z,hzero w,integral_resample_two R hβ μ hμ hzw X Y hX hY]
    dsimp only [X,Y]
    simp_rw [siteAverage_Bc_zero R hβ,siteAverage_Bc_hc_eq_response R hβ]
    simp

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
