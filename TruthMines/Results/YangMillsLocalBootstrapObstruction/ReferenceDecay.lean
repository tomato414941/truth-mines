/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.Clustering
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.BaseWilson
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Positivity
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction
open MeasureTheory Finset Set Filter
open scoped Topology BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
set_option maxRecDepth 4096
noncomputable section

theorem wilson_rate_nonneg {β : ℝ} (hβ : 0≤β) : 0≤18*Real.tanh β := by
  have h := (finiteRangeInteraction_linkEnergy (N:=2) hβ).rate_nonneg
  norm_num at h
  exact mul_nonneg (by norm_num) h

theorem covariance_relative_bound {β : ℝ} (hβ : 0≤β) (hsmall : 18*Real.tanh β≤1)
    (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (F G : C(Config,ℝ)) {S T : Finset LinkZ4} (hF : DependsOn F S) (hG : DependsOn G T)
    (b : ℤ) (n : ℕ) (hS : ∀ e∈S,b+(n:ℤ)≤e.1 0) (hT : ∀ e∈T,e.1 0≤b)
    {M : ℝ} (hfM : ∀ U,|F U|≤M) (hgM : ∀ U,|G U|≤M) :
    |connected μ F G|≤4*M^2*S.card*(18*Real.tanh β)^n := by
  have hq0 : 0≤18*Real.tanh β := wilson_rate_nonneg hβ
  have hM : 0≤M := (abs_nonneg _).trans (hfM 1)
  have hd : OscillationBound F fun _=>2*M := by
    intro e U t
    have h1:=abs_le.mp (hfM (Function.update U e t))
    have h2:=abs_le.mp (hfM U)
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  have hc : (Fintype.card ((Fin 3×Bool)×Fin 3):ℝ)=18 := by norm_num
  have h := hμ.abs_covariance_le (finiteRangeInteraction_linkEnergy hβ)
    (by rwa [hc]) (D:=fun e=>(e.1 0-b).toNat)
    (fun e k=>by have :=abs_le.mp (abs_coord_linkNeighbour_sub_le e k 0); omega)
    F.continuous G.continuous hF hG (fun e he=>by have :=hT e he; omega) hgM hd
  rw [hc] at h
  apply h.trans
  calc
    _≤2*M*∑ _e∈S,(18*Real.tanh β)^n*(2*M) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he=>?_) (by linarith)
      apply mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hsmall _) (by linarith)
      have :=hS e he
      omega
    _=_ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

theorem local_reference_clustering {β : ℝ} (hβ : 0≤β) (hsmall : 18*Real.tanh β<1)
    (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (p : ℕ) (hp : 0<p) {S T : Finset LinkZ4} (F G : C(Config,ℝ))
    (hF : DependsOn F S) (hG : DependsOn G T) :
    Tendsto (fun n : ℕ=>connected μ F (fun U=>G (translate ((n:ℤ)*p) U))) atTop (𝓝 0) := by
  let b : ℤ := ((S.sup fun e=>(e.1 0).natAbs:ℕ):ℤ)
  let c : ℤ := ((T.sup fun e=>(e.1 0).natAbs:ℕ):ℤ)
  let M : ℝ := ‖F‖+‖G‖
  have hF' (U : Config) : |F U|≤M := by
    rw [← Real.norm_eq_abs]
    exact (F.norm_coe_le_norm U).trans (by dsimp [M]; linarith [norm_nonneg F,norm_nonneg G])
  have hG' (U : Config) : |G U|≤M := by
    rw [← Real.norm_eq_abs]
    exact (G.norm_coe_le_norm U).trans (by dsimp [M]; linarith [norm_nonneg F,norm_nonneg G])
  have hS (e : LinkZ4) (he : e∈S) : e.1 0≤b := by
    have :=Finset.le_sup (f:=fun e=>(e.1 0).natAbs) he
    dsimp [b]; omega
  have hT (e : LinkZ4) (he : e∈T) : -c≤e.1 0 := by
    have :=Finset.le_sup (f:=fun e=>(e.1 0).natAbs) he
    dsimp [c]; omega
  have hbound : ∀ᶠ n : ℕ in atTop,
      |connected μ F (fun U=>G (translate ((n:ℤ)*p) U))|≤
        4*M^2*T.card*(18*Real.tanh β)^((n:ℤ)-b-c).toNat := by
    filter_upwards [eventually_ge_atTop (b+c).toNat] with n hn
    let D := (n:ℤ)*p
    let H : C(Config,ℝ) := ⟨G ∘ translate D,G.continuous.comp (continuous_translate _)⟩
    have hHD := translated_local_dep hG D
    have hh (e : LinkZ4) (he : e∈T.image (timeLink D)) : b+(((n:ℤ)-b-c).toNat:ℤ)≤e.1 0 := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      have ht :=hT a ha
      have hp' : (n:ℤ)≤D := by dsimp [D]; nlinarith
      change b+(((n:ℤ)-b-c).toNat:ℤ)≤timeSite D a.1 0
      simp [timeSite]
      omega
    have h := covariance_relative_bound hβ hsmall.le μ hμ H F hHD hF b _ hh hS
      (fun U=>hG' (translate D U)) hF'
    rw [Finset.card_image_of_injective _ (timeLink_injective D)] at h
    simpa [connected,H,D,Function.comp_def,mul_comm] using h
  have hq0 : 0≤18*Real.tanh β := wilson_rate_nonneg hβ
  have hpow : Tendsto (fun n : ℕ=>(18*Real.tanh β)^((n:ℤ)-b-c).toNat) atTop (𝓝 0) := by
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hsmall).comp
    exact tendsto_atTop_atTop.mpr fun m=>⟨(m+b+c).toNat,fun n hn=>by omega⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq,sub_zero]
  exact squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) hbound
    (by simpa using (tendsto_const_nhds.mul hpow))

theorem connected_approx_bound (μ : ProbabilityMeasure Config) (F G F' G' : C(Config,ℝ))
    {ε B : ℝ} (he : 0≤ε) (hB : 0≤B)
    (hf : ∀ U,|F U-F' U|≤ε) (hg : ∀ U,|G U-G' U|≤ε)
    (hF' : ∀ U,|F' U|≤B) (hG : ∀ U,|G U|≤B) :
    |connected μ F G-connected μ F' G'|≤4*B*ε := by
  have hInt (H : C(Config,ℝ)) := H.continuous.integrable_of_hasCompactSupport (μ:=μ.toMeasure)
    (HasCompactSupport.of_compactSpace _)
  have h1 : |(∫ U,F U*G U ∂μ.toMeasure)-(∫ U,F' U*G' U ∂μ.toMeasure)|≤2*B*ε := by
    have hFG : Integrable (fun U=>F U*G U) μ.toMeasure := hInt (F*G)
    have hFG' : Integrable (fun U=>F' U*G' U) μ.toMeasure := hInt (F'*G')
    rw [← integral_sub hFG hFG',← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ:=μ.toMeasure)
      (f:=fun U=>F U*G U-F' U*G' U) (C:=2*B*ε)
      (Eventually.of_forall fun U=>by
        rw [Real.norm_eq_abs,show F U*G U-F' U*G' U=(F U-F' U)*G U+F' U*(G U-G' U) by ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul]
        nlinarith [mul_le_mul (hf U) (hG U) (abs_nonneg _) he,mul_le_mul (hF' U) (hg U) (abs_nonneg _) hB])
  have h2 := integral_approx_le μ F F' ε hf
  have h3 := integral_approx_le μ G G' ε hg
  have h4 : |∫ U,F' U ∂μ.toMeasure|≤B := by
    simpa [← Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=μ.toMeasure)
      (f:=F') (C:=B) (Eventually.of_forall fun U=>by simpa [Real.norm_eq_abs] using hF' U)
  have h5 : |∫ U,G U ∂μ.toMeasure|≤B := by
    simpa [← Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=μ.toMeasure)
      (f:=G) (C:=B) (Eventually.of_forall fun U=>by simpa [Real.norm_eq_abs] using hG U)
  let a := ∫ U,F U ∂μ.toMeasure
  let b := ∫ U,G U ∂μ.toMeasure
  let c := ∫ U,F' U ∂μ.toMeasure
  let d := ∫ U,G' U ∂μ.toMeasure
  have h6 : |a*b-c*d|≤2*B*ε := by
    rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul h2 h5 (abs_nonneg _) he) (mul_le_mul h4 h3 (abs_nonneg _) hB)).trans (by ring_nf; rfl)
  unfold connected
  change |(∫ U,F U*G U ∂μ.toMeasure)-a*b-((∫ U,F' U*G' U ∂μ.toMeasure)-c*d)|≤_
  rw [show (∫ U,F U*G U ∂μ.toMeasure)-a*b-((∫ U,F' U*G' U ∂μ.toMeasure)-c*d)=
      ((∫ U,F U*G U ∂μ.toMeasure)-(∫ U,F' U*G' U ∂μ.toMeasure))-(a*b-c*d) by ring]
  have htri := abs_sub_le ((∫ U,F U*G U ∂μ.toMeasure)-(∫ U,F' U*G' U ∂μ.toMeasure)) 0 (a*b-c*d)
  simp only [sub_zero,zero_sub,abs_neg] at htri
  exact (htri.trans (add_le_add h1 h6)).trans (by ring_nf; rfl)

theorem full_clustering_of_local (μ : ProbabilityMeasure Config) (p : ℕ)
    (h : ∀ (S T : Finset LinkZ4) (F G : C(Config,ℝ)),DependsOn F S→DependsOn G T→
      Tendsto (fun n : ℕ=>connected μ F (fun U=>G (translate ((n:ℤ)*p) U))) atTop (𝓝 0)) :
    TimeClustering μ p := by
  intro F G
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let B := ‖F‖+‖G‖+1
  have hB : 0<B := by dsimp [B]; positivity
  let δ := min 1 (ε/(8*B))
  have hd : 0<δ := lt_min (by norm_num) (div_pos he (by positivity))
  obtain ⟨S,F',hF',heF⟩ := real_local_approx F hd
  obtain ⟨T,G',hG',heG⟩ := real_local_approx G hd
  have hF'' (U : Config) : |F' U|≤B := by
    have h := abs_sub_le (F' U) (F U) 0
    simp only [sub_zero,abs_sub_comm (F' U)] at h
    have h2 : |F U|≤‖F‖ := by simpa [Real.norm_eq_abs] using F.norm_coe_le_norm U
    have h3 : δ≤1 := min_le_left _ _
    dsimp [B]
    linarith [heF U,norm_nonneg G]
  have hG'' (U : Config) : |G U|≤B := by
    rw [← Real.norm_eq_abs]
    exact (G.norm_coe_le_norm U).trans (by dsimp [B]; linarith [norm_nonneg F])
  filter_upwards [(Metric.tendsto_nhds.mp (h S T F' G' hF' hG')) (ε/2) (half_pos he)] with n hn
  rw [Real.dist_eq,sub_zero] at hn ⊢
  let D := (n:ℤ)*p
  let H : C(Config,ℝ) := ⟨G ∘ translate D,G.continuous.comp (continuous_translate _)⟩
  let H' : C(Config,ℝ) := ⟨G' ∘ translate D,G'.continuous.comp (continuous_translate _)⟩
  have hdiff := connected_approx_bound μ F H F' H' hd.le hB.le heF
    (fun U=>heG (translate D U)) hF'' (fun U=>hG'' (translate D U))
  have hz : 4*B*δ≤ε/2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (ε/(8*B))) (show 0≤4*B by positivity)
    change 4*B*δ≤_ at h
    have hn : 8*B≠0 := by positivity
    field_simp at h
    nlinarith
  have htriangle := abs_sub_le (connected μ F H) (connected μ F' H') 0
  simp only [sub_zero] at htriangle
  change |connected μ F H|<ε
  change |connected μ F' H'|<ε/2 at hn
  linarith

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
