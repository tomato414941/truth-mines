/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.MarkTransforms
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Positivity
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction
open MeasureTheory Filter Finset
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
set_option maxRecDepth 4096
noncomputable section

def plaquetteC (x : SiteZ4) : C(Config,ℝ) :=
  ⟨plaquette x 1 2,continuous_halfTrace.comp (continuous_rectangleHolonomyZ4 1 2 1 1 x)⟩

theorem plaquetteC_gauge (x : SiteZ4) (g : SiteZ4→SUN 2) (U : Config) :
    plaquetteC x (gaugeTransformZ4 g U)=plaquetteC x U := by
  let f : Incident.Face (x,1) := (⟨2,by decide⟩,false)
  have h := Incident.gauge_cost f g U
  change 1-(infinitePlaquetteHolonomy (gaugeTransformZ4 g U) x 1 2).1.trace.re/2=
    1-(infinitePlaquetteHolonomy U x 1 2).1.trace.re/2 at h
  change plaquette x 1 2 (gaugeTransformZ4 g U)=plaquette x 1 2 U
  rw [plaquette_eq_holonomy,plaquette_eq_holonomy]
  unfold halfTrace
  linarith

def plaquetteLinks (x : SiteZ4) : Finset LinkZ4 :=
  {(x,1),(shiftSiteZ4 x 1,2),(shiftSiteZ4 x 2,1),(x,2)}

theorem plaquetteC_dependsOn (x : SiteZ4) : DependsOn (plaquetteC x) (plaquetteLinks x) := by
  intro U V h
  change plaquette x 1 2 U=plaquette x 1 2 V
  rw [plaquette_eq_holonomy,plaquette_eq_holonomy]
  unfold infinitePlaquetteHolonomy
  rw [h (x,1) (by simp [plaquetteLinks]),h (shiftSiteZ4 x 1,2) (by simp [plaquetteLinks]),
    h (shiftSiteZ4 x 2,1) (by simp [plaquetteLinks]),h (x,2) (by simp [plaquetteLinks])]

theorem plaquetteC_translate (x : SiteZ4) (d : ℤ) (U : Config) :
    plaquetteC x (translate d U)=plaquetteC (timeSite d x) U := by
  change plaquette x 1 2 (translate d U)=plaquette (timeSite d x) 1 2 U
  rw [plaquette_eq_holonomy,plaquette_eq_holonomy,infinitePlaquetteHolonomy_translate]

theorem plaquetteLinks_time (x : SiteZ4) : ∀ e∈plaquetteLinks x,e.1 0=x 0 ∧ e.2≠0 := by
  intro e he
  simp only [plaquetteLinks,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [shiftSiteZ4,Function.update_of_ne]

theorem plaquetteC_site_invariant (x : SiteZ4) (hx : x 0=0) (U : Config) :
    plaquetteC x (reflection U)=plaquetteC x U := by
  apply plaquetteC_dependsOn
  intro e he
  have hh := plaquetteLinks_time x e he
  have hs : reflectSite e.1=e.1 := by
    funext i
    by_cases h : i=0
    · subst i; simp [reflectSite,hh.1,hx]
    · simp [reflectSite,Function.update_of_ne h]
  simp [reflection,hh.2,hs]

/-- Nonnegative ordinary centered spatial plaquette covariance at every
integer time separation, from both of the genuine Wilson OS forms. -/
theorem base_plaquette_covariance_nonneg {β : ℝ} (hβ : 0≤β) {μ : ProbabilityMeasure Config}
    (hμ : IsEvenTimePeriodicLimit 2 β μ) (x : SiteZ4) (r : ℕ) :
    0≤connected μ (plaquetteC x) (plaquetteC (timeSite r x)) := by
  let y := timeSite (-(x 0)) x
  have hy : y 0=0 := by simp [y,timeSite]
  have hx : timeSite (x 0) y=x := by simp [y,timeSite_add,timeSite_zero]
  let c := ∫ U,plaquetteC y U ∂μ.toMeasure
  let F : C(Config,ℝ) := plaquetteC y-ContinuousMap.const _ c
  let Fc : C(Config,ℂ) := ⟨fun U=>(F U:ℂ),Complex.continuous_ofReal.comp F.continuous⟩
  have hFg : GaugeInvariant Fc := by
    intro g U; change (↑(plaquetteC y (gaugeTransformZ4 g U)-c):ℂ)=_
    rw [plaquetteC_gauge]
    rfl
  have hwin : DependsOnWindow 0 0 Fc := by
    intro U V hUV
    apply congrArg (fun v : ℝ=>(v-c:ℂ))
    apply plaquetteC_dependsOn
    intro e he
    have h := plaquetteLinks_time y e he
    exact hUV e (by rw [h.1,hy]) (by rw [h.1,hy])
  have href (U : Config) : F (reflection U)=F U := by
    simp [F,plaquetteC_site_invariant y hy]
  have hpos (m : ℕ) (b : Bool) :
      0≤∫ U,F (translate (-(m:ℤ)) U)*F (translate ((m:ℤ)+(if b then 1 else 0)) U) ∂μ.toMeasure := by
    let G : C(Config,ℂ) := Fc.comp ⟨translate m,continuous_translate _⟩
    have hGg : GaugeInvariant G := by
      intro g U; change Fc (translate m (gaugeTransformZ4 g U))=_
      rw [translate_gauge,hFg]; rfl
    let H : futureObservables (SUN 2) := ⟨G,hGg,m,
      (hwin.translate m).enlarge (by omega) (by omega)⟩
    have hG (U : Config) : G (reflection U)=(F (translate (-(m:ℤ)) U):ℂ) := by
      change (↑(F (translate m (reflection U))):ℂ)=_
      rw [translate_reflection,href]
    cases b
    · have h := limit_site_nonneg hμ H
      change 0≤(∫ U,star (G (reflection U))*G U ∂μ.toMeasure).re at h
      simp_rw [hG,Complex.star_def,Complex.conj_ofReal] at h
      simpa [G,Fc,← Complex.ofReal_mul,← integral_complex_ofReal] using h
    · have h := limit_link_oneStep_nonneg hμ hβ H
      change 0≤(∫ U,star (G (reflection U))*G (translate 1 U) ∂μ.toMeasure).re at h
      simp_rw [hG,Complex.star_def,Complex.conj_ofReal] at h
      simpa [G,Fc,translate_add,← Complex.ofReal_mul,← integral_complex_ofReal] using h
  obtain ⟨m,hm⟩ := Nat.even_or_odd' r
  have hcov (b : Bool) (hb : r=2*m+(if b then 1 else 0)) : 0≤connected μ (plaquetteC x) (plaquetteC (timeSite r x)) := by
    have h := hpos m b
    let Q := fun U=>F (translate (-(m:ℤ)) U)*F (translate ((m:ℤ)+(if b then 1 else 0)) U)
    have hQ : Continuous Q := (F.continuous.comp (continuous_translate _)).mul (F.continuous.comp (continuous_translate _))
    have ht := limit_preserves_translate hμ ((x 0)+(m:ℤ))
    have he : (∫ U,Q U ∂μ.toMeasure)=∫ U,Q (translate ((x 0)+(m:ℤ)) U) ∂μ.toMeasure := by
      rw [← ht.map_eq,integral_map ht.measurable.aemeasurable hQ.aestronglyMeasurable]
    change 0≤∫ U,Q U ∂μ.toMeasure at h
    rw [he] at h
    have h1 : -(m:ℤ)+(x 0+(m:ℤ))=x 0 := by omega
    have h2 : (m:ℤ)+(if b then 1 else 0)+(x 0+(m:ℤ))=(r:ℤ)+x 0 := by
      cases b <;> simp at hb ⊢ <;> omega
    simp only [Q,translate_add,h1,h2,F,ContinuousMap.sub_apply,ContinuousMap.const_apply,
      plaquetteC_translate,hx,timeSite_add] at h
    have h2' : timeSite ((r:ℤ)+x 0) y=timeSite r x := by rw [← timeSite_add,hx]
    rw [h2'] at h
    have hm1 : (∫ U,plaquetteC x U ∂μ.toMeasure)=c := by
      rw [← hx]
      simp_rw [← plaquetteC_translate]
      rw [← integral_map (limit_preserves_translate hμ (x 0)).measurable.aemeasurable
        (plaquetteC y).continuous.aestronglyMeasurable,(limit_preserves_translate hμ (x 0)).map_eq]
    have hm2 : (∫ U,plaquetteC (timeSite r x) U ∂μ.toMeasure)=c := by
      simp_rw [← plaquetteC_translate]
      rw [← integral_map (limit_preserves_translate hμ (r:ℤ)).measurable.aemeasurable
        (plaquetteC x).continuous.aestronglyMeasurable,(limit_preserves_translate hμ (r:ℤ)).map_eq,hm1]
    have hI (P : C(Config,ℝ)) := P.continuous.integrable_of_hasCompactSupport (μ:=μ.toMeasure)
      (HasCompactSupport.of_compactSpace _)
    rw [show (fun U=>(plaquetteC x U-c)*(plaquetteC (timeSite r x) U-c))=
      (fun U=>(plaquetteC x U*plaquetteC (timeSite r x) U-c*plaquetteC x U-c*plaquetteC (timeSite r x) U)+c^2) by
      funext U;ring,
      integral_add ((hI (plaquetteC x*plaquetteC (timeSite r x))).sub ((hI (plaquetteC x)).const_mul _)
        |>.sub ((hI (plaquetteC (timeSite r x))).const_mul _)) (integrable_const _)] at h
    simp_rw [integral_sub,integral_const_mul,hm1,hm2] at h
    simp only [integral_const,probReal_univ,one_smul] at h
    unfold connected
    rw [hm1,hm2]
    nlinarith
  rcases hm with he | ho
  · exact hcov false (by simpa using he)
  · exact hcov true (by simpa using ho)

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
