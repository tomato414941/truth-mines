/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.BaseWilson
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction
open MeasureTheory Finset Filter Set
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
set_option maxRecDepth 4096
noncomputable section

theorem continuous_gaugeTransform (g : SiteZ4→SUN 2) : Continuous (gaugeTransformZ4 g : Config→Config) :=
  continuous_pi fun e=>(continuous_const.mul (continuous_apply e)).mul continuous_const

def vertices (S : Finset LinkZ4) : Finset SiteZ4 :=
  (S.image Prod.fst)∪(S.image (fun e=>shiftSiteZ4 e.1 e.2))

theorem periodicLiftSite_eventually_injOn {R : ℕ} {φ : ℕ→ℕ} (hφ : StrictMono φ)
    (V : Finset SiteZ4) :
    ∀ᶠ n in atTop,Set.InjOn (periodicLiftSite (TorusSize R (φ n))) (V : Set SiteZ4) := by
  let B := V.sup (fun x=>Finset.univ.sup fun j : Fin 4=>(x j).natAbs)
  have hB (x : SiteZ4) (hx : x∈V) (j : Fin 4) : (x j).natAbs≤B :=
    (Finset.le_sup (f:=fun j : Fin 4=>(x j).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun x=>Finset.univ.sup fun j : Fin 4=>(x j).natAbs) hx)
  filter_upwards [((torusSide_tendsto R).comp hφ.tendsto_atTop).eventually_ge_atTop (2*B+1)] with n hn
  intro x hx y hy he
  funext j
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x j) (y j) (torusSide R (φ n))).mp
    (congrFun he j)
  have hlt : (y j-x j).natAbs < (torusSide R (φ n) : ℤ).natAbs := by
    simp
    have hn' : 2*B+1≤torusSide R (φ n) := hn
    have :=hB x hx j
    have :=hB y hy j
    omega
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)).symm

theorem cubicLimit_gaugeLaw {R : ℕ} {β : ℝ} {μ : ProbabilityMeasure Config}
    {φ : ℕ→ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun n=>periodicWilsonLaw R (φ n) β) atTop (𝓝 μ)) :
    GaugeInvariantLaw μ := by
  classical
  intro g
  have hg := continuous_gaugeTransform g
  let ν := μ.map (gaugeTransformZ4 g)
  have hν : ν=μ := by
    apply probability_ext_local
    intro S F hF
    change ∫ U,F U ∂μ.toMeasure.map (gaugeTransformZ4 g)=_
    rw [integral_map hg.aemeasurable F.continuous.aestronglyMeasurable]
    let G : C(Config,ℝ) := ⟨F ∘ gaugeTransformZ4 g,F.continuous.comp hg⟩
    have hG := (ProbabilityMeasure.continuous_integral_continuousMap G).continuousAt.tendsto.comp hlim
    have hF' := (ProbabilityMeasure.continuous_integral_continuousMap F).continuousAt.tendsto.comp hlim
    have he : ∀ᶠ n in atTop,(∫ U,G U ∂(periodicWilsonLaw R (φ n) β).toMeasure)=
        ∫ U,F U ∂(periodicWilsonLaw R (φ n) β).toMeasure := by
      filter_upwards [periodicLiftSite_eventually_injOn hφ (vertices S)] with n hn
      let L := TorusSize R (φ n)
      let g' : Site4D L→SUN 2 := fun y=>if h : ∃ x∈vertices S,periodicLiftSite L x=y then g h.choose else 1
      have hg' (x : SiteZ4) (hx : x∈vertices S) : g' (periodicLiftSite L x)=g x := by
        unfold g'
        have h : ∃ y∈vertices S,periodicLiftSite L y=periodicLiftSite L x := ⟨x,hx,rfl⟩
        rw [dif_pos h,hn h.choose_spec.1 hx h.choose_spec.2]
      rw [periodicWilsonLaw_eq,integral_wilsonPeriodicProbMeasure β G.continuous,
        integral_wilsonPeriodicProbMeasure β F.continuous]
      have hsame (U : GaugeConfig 2 L) : G (periodicLiftConfig U)=F (periodicLiftConfig (gaugeTransform g' U)) := by
        apply hF
        intro e he
        change gaugeTransformZ4 g (periodicLiftConfig U) e=periodicLiftConfig (gaugeTransform g' U) e
        rw [← gauge_lift]
        simp only [gaugeTransformZ4,Function.comp_apply,hg' e.1 (mem_union_left _ (mem_image.mpr ⟨e,he,rfl⟩)),
          hg' (shiftSiteZ4 e.1 e.2) (mem_union_right _ (mem_image.mpr ⟨e,he,rfl⟩))]
      simp_rw [hsame]
      rw [← integral_wilsonMeasure,← integral_wilsonMeasure]
      have hm := measurePreserving_gaugeTransform_wilsonMeasure β g'
      calc
        _ = ∫ U,F (periodicLiftConfig U) ∂(wilsonMeasure 2 L β).map (gaugeTransform g') :=
          (integral_map hm.measurable.aemeasurable
            (f:=fun U : GaugeConfig 2 L=>F (periodicLiftConfig U))
            (F.continuous.comp continuous_periodicLiftConfig).aestronglyMeasurable).symm
        _ = _ := by rw [hm.map_eq]
    exact tendsto_nhds_unique (hG.congr' he) hF'
  exact congrArg ProbabilityMeasure.toMeasure hν

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
