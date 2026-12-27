/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.MarkCovariance
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Finset Set Filter
open scoped Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

set_option maxRecDepth 4096
noncomputable section

private theorem chosenFace_reflect (R : ℕ) (j : Fin 4) (k : ℤ) (z : SiteZ4) :
    faceReflection j ((period R j:ℤ)*k) (mark R z) (chosenFace R z)=
      chosenFace R (reflectBlock j k z) := by
  apply Prod.ext
  · rfl
  · change (if (2:Fin 4)=j then !(decide (¬ Even (z 2))) else decide (¬ Even (z 2)))=
      decide (¬ Even ((reflectBlock j k z) 2))
    by_cases hj : (2:Fin 4)=j
    · subst j
      simp only [if_true,reflectBlock,Function.update_self]
      have he : Even (2*k-1-z 2) ↔ ¬ Even (z 2) := by
        rw [Int.even_iff,Int.even_iff]
        omega
      by_cases h : Even (z 2) <;> simp [he,h]
    · simp [hj,reflectBlock,Function.update_of_ne hj]

theorem markedPlaquette_reflect (R : ℕ) (j : Fin 4) (k : ℤ) (z : SiteZ4) (U : Config) :
    markedPlaquette R z (blockReflection j ((period R j:ℤ)*k) U)=
      markedPlaquette R (reflectBlock j k z) U := by
  unfold markedPlaquette
  rw [incidentCost_reflect,chosenFace_reflect]
  congr 1
  exact congrArg (fun x : SiteZ4=>Incident.cost (x,1) (chosenFace R (reflectBlock j k z)) U)
    (congrArg Prod.fst (reflectionPartner_mark R j k z))

private theorem siteAverage_real_div (H : LinkZ4→Config→ℝ) (l : LinkZ4) (F : Config→ℝ)
    (U : Config) :
    siteAverage (sunHaar 2) H l F U=
      (∫ a,F (Function.update U l a)*Real.exp (H l (Function.update U l a)) ∂sunHaar 2)/
        (∫ a,Real.exp (H l (Function.update U l a)) ∂sunHaar 2) := by
  unfold siteAverage
  rw [integral_tilted,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun a=>?_ )
  change Real.exp _/_*F _=F _*Real.exp _/_
  ring

theorem referenceMean_reflect (R : ℕ) (β : ℝ) (j : Fin 4) (k : ℤ) (z : SiteZ4) (U : Config) :
    referenceMean R β z (blockReflection j ((period R j:ℤ)*k) U)=
      referenceMean R β (reflectBlock j k z) U := by
  let l := mark R z
  let w := reflectBlock j k z
  let q := (period R j:ℤ)*k
  have hl : reflectionPartner j q l=mark R w := reflectionPartner_mark R j k z
  have hll : reflectionPartner j q (mark R w)=l := by rw [← hl,reflectionPartner_involutive]
  have hu (a : SUN 2) : blockReflection j q (Function.update U (mark R w) a)=
      Function.update (blockReflection j q U) l (if l.2=j then a⁻¹ else a) := by
    rw [blockReflection_update,hll]
    rfl
  have hW (a : SUN 2) : markedPlaquette R z
      (Function.update (blockReflection j q U) l (if l.2=j then a⁻¹ else a))=
      markedPlaquette R w (Function.update U (mark R w) a) := by
    rw [← hu,markedPlaquette_reflect]
  have hE (a : SUN 2) : linkEnergy β l
      (Function.update (blockReflection j q U) l (if l.2=j then a⁻¹ else a))=
      linkEnergy β (mark R w) (Function.update U (mark R w) a) := by
    rw [← hu,linkEnergy_reflect,hl]
  unfold referenceMean
  rw [siteAverage_real_div,siteAverage_real_div]
  change (∫ a,markedPlaquette R z (Function.update (blockReflection j q U) l a)*
      Real.exp (linkEnergy β l (Function.update (blockReflection j q U) l a)) ∂sunHaar 2)/
    (∫ a,Real.exp (linkEnergy β l (Function.update (blockReflection j q U) l a)) ∂sunHaar 2)=_
  by_cases hj : l.2=j
  · rw [← integral_inv_eq_self (fun a : SUN 2=>markedPlaquette R z
        (Function.update (blockReflection j q U) l a)*
        Real.exp (linkEnergy β l (Function.update (blockReflection j q U) l a))) (sunHaar 2),
      ← integral_inv_eq_self (fun a : SUN 2=>Real.exp
        (linkEnergy β l (Function.update (blockReflection j q U) l a))) (sunHaar 2)]
    simp only [hj,if_true] at hW hE
    simp [hW,hE,w]
  · simp only [hj,if_false] at hW hE
    simp [hW,hE,w]

theorem markedTilt_reflect (R : ℕ) (β : ℝ) (j : Fin 4) (k : ℤ) (z : SiteZ4) (U : Config) :
    markedTilt R β z (blockReflection j ((period R j:ℤ)*k) U)=
      markedTilt R β (reflectBlock j k z) U := by
  unfold markedTilt
  rw [markedPlaquette_reflect,referenceMean_reflect]

def timeLink (d : ℤ) (l : LinkZ4) : LinkZ4 := (timeSite d l.1,l.2)

theorem timeLink_injective (d : ℤ) : Function.Injective (timeLink d) := by
  intro a b h
  have he := congrArg (timeLink (-d)) h
  simpa only [timeLink,timeSite_add,neg_add_cancel,timeSite_zero,Prod.mk.eta] using he

theorem timeLink_mark (R : ℕ) (d : ℤ) (z : SiteZ4) :
    timeLink (d*period R 0) (mark R z)=mark R (timeSite d z) := by
  apply Prod.ext
  · funext j
    by_cases hj : j=0
    · subst j; simp [timeLink,timeSite,mark]; ring
    · simp [timeLink,timeSite,mark,Function.update_of_ne hj]
  · rfl

theorem translate_update (d : ℤ) (l : LinkZ4) (U : Config) (a : SUN 2) :
    translate d (Function.update U (timeLink d l) a)=Function.update (translate d U) l a := by
  funext e
  by_cases he : e=l
  · subst e; simp [translate,timeLink]
  · rw [Function.update_of_ne he]
    change Function.update U (timeLink d l) a (timeLink d e)=U (timeLink d e)
    exact Function.update_of_ne (fun h=>he (timeLink_injective d h)) _ _

theorem infinitePlaquetteHolonomy_translate (d : ℤ) (U : Config) (x : SiteZ4) (i j : Fin 4) :
    infinitePlaquetteHolonomy (translate d U) x i j=infinitePlaquetteHolonomy U (timeSite d x) i j := by
  simp [infinitePlaquetteHolonomy,translate,timeSite_shiftSiteZ4]

private theorem face_anchor_translate (d : ℤ) (l : LinkZ4) (f : Incident.Face l) :
    timeSite d (Incident.anchor l f)=Incident.anchor (timeLink d l) (show Incident.Face (timeLink d l) from f) := by
  rcases f with ⟨i,b⟩
  cases b
  · rfl
  · funext q
    simp only [Incident.anchor,timeLink,Prod.fst,Prod.snd,if_true,timeSite,Function.update_apply]
    split_ifs <;> try omega <;> simp_all <;> try omega
    rw [show (i : Fin 4)=0 by assumption]
    ring

theorem incidentCost_translate (d : ℤ) (l : LinkZ4) (f : Incident.Face l) (U : Config) :
    Incident.cost l f (translate d U)=Incident.cost (timeLink d l) f U := by
  unfold Incident.cost
  rw [infinitePlaquetteHolonomy_translate,face_anchor_translate]
  rfl

theorem linkEnergy_translate (β : ℝ) (d : ℤ) (l : LinkZ4) (U : Config) :
    linkEnergy β l (translate d U)=linkEnergy β (timeLink d l) U := by
  unfold linkEnergy
  simp_rw [incidentCost_translate]
  rfl

theorem markedPlaquette_translate (R : ℕ) (d : ℤ) (z : SiteZ4) (U : Config) :
    markedPlaquette R z (translate (d*period R 0) U)=markedPlaquette R (timeSite d z) U := by
  unfold markedPlaquette
  rw [incidentCost_translate]
  have h : chosenFace R (timeSite d z)=chosenFace R z := by
    apply Prod.ext
    · rfl
    · simp [chosenFace,timeSite,Function.update_of_ne (by decide : (2:Fin 4)≠0)]
  rw [h]
  congr 1
  exact congrArg (fun x : SiteZ4=>Incident.cost (x,1) (chosenFace R z) U)
    (congrArg Prod.fst (timeLink_mark R d z))

theorem referenceMean_translate (R : ℕ) (β : ℝ) (d : ℤ) (z : SiteZ4) (U : Config) :
    referenceMean R β z (translate (d*period R 0) U)=referenceMean R β (timeSite d z) U := by
  unfold referenceMean
  rw [siteAverage_real_div,siteAverage_real_div]
  simp_rw [← translate_update,markedPlaquette_translate,linkEnergy_translate,timeLink_mark]

theorem markedTilt_translate (R : ℕ) (β : ℝ) (d : ℤ) (z : SiteZ4) (U : Config) :
    markedTilt R β z (translate (d*period R 0) U)=markedTilt R β (timeSite d z) U := by
  unfold markedTilt
  rw [markedPlaquette_translate,referenceMean_translate]

theorem plaquette_eq_holonomy (x : SiteZ4) (i j : Fin 4) (U : Config) :
    plaquette x i j U=halfTrace (infinitePlaquetteHolonomy U x i j) := by
  simp [plaquette,rectangleHolonomyZ4,straightHolonomyZ4,infinitePlaquetteHolonomy,shiftSiteZ4]

theorem markedPlaquette_positive_eq (R : ℕ) (z : SiteZ4) (hz : Even (z 2)) (U : Config) :
    markedPlaquette R z U=plaquette (mark R z).1 1 2 U := by
  have ha : Incident.anchor (mark R z) (chosenFace R z)=(mark R z).1 := by
    simp [Incident.anchor,chosenFace,hz]
  unfold markedPlaquette Incident.cost
  rw [ha,plaquette_eq_holonomy]
  change 1-(1-(infinitePlaquetteHolonomy U (mark R z).1 1 2).1.trace.re/2)=_
  unfold halfTrace
  ring

private theorem plaquette_swap_trace (U : Config) (x : SiteZ4) (i j : Fin 4) :
    (infinitePlaquetteHolonomy U x i j).1.trace.re=(infinitePlaquetteHolonomy U x j i).1.trace.re := by
  rw [← re_trace_sun_inv (infinitePlaquetteHolonomy U x j i)]
  congr 2
  unfold infinitePlaquetteHolonomy
  group

theorem incidentCost_eq_trace (x : SiteZ4) (f : Incident.Face (x,1)) (U : Config) :
    Incident.cost (x,1) f U=1-plaquette (Incident.anchor (x,1) f) 1 f.1.val U := by
  unfold Incident.cost
  rw [plaquette_eq_holonomy]
  unfold halfTrace Incident.lo Incident.hi
  change 1-(infinitePlaquetteHolonomy U _ (min 1 f.1.val) (max 1 f.1.val)).1.trace.re/2=_
  rcases le_total (1:Fin 4) f.1.val with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,plaquette_swap_trace]

theorem linkEnergy_incidentTrace (β : ℝ) (x : SiteZ4) (U : Config) :
    linkEnergy β (x,1) U = -6*β+β*incidentTrace x U := by
  unfold linkEnergy incidentTrace
  simp_rw [incidentCost_eq_trace]
  rw [Finset.sum_sub_distrib]
  have hc : Fintype.card (Incident.Face (x,1))=6 := by
    rw [Fintype.card_congr ((finSuccAboveEquiv (1:Fin 4)).prodCongr (Equiv.refl Bool)).symm]
    decide
  simp only [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,one_mul,Nat.cast_ofNat]
  have he : (∑ f : Incident.Face (x,1),plaquette (Incident.anchor (x,1) f) 1 f.1.val U)=
      ∑ j∈(Finset.univ.erase (1:Fin 4)),(plaquette x 1 j U+plaquette (Function.update x j (x j-1)) 1 j U) := by
    rw [Fintype.sum_prod_type]
    simp only [Incident.anchor,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
    rw [Finset.sum_subtype (p:=fun j : Fin 4=>j≠1) _ (by simp)]
    exact Finset.sum_congr rfl (fun (j : {j : Fin 4 // j≠1}) _=>add_comm
      (plaquette (Function.update x j (x j-1)) 1 j U) (plaquette x 1 j U))
  rw [he]
  ring

theorem referenceMean_positive_eq (R : ℕ) (β : ℝ) (z : SiteZ4) (hz : Even (z 2)) (U : Config) :
    referenceMean R β z U=conditionalMean β (mark R z).1 U := by
  unfold referenceMean
  rw [siteAverage_real_div]
  change (∫ a,markedPlaquette R z (Function.update U ((mark R z).1,1) a)*
      Real.exp (linkEnergy β ((mark R z).1,1) (Function.update U ((mark R z).1,1) a)) ∂sunHaar 2)/
    (∫ a,Real.exp (linkEnergy β ((mark R z).1,1) (Function.update U ((mark R z).1,1) a)) ∂sunHaar 2)=_
  simp_rw [markedPlaquette_positive_eq R z hz,linkEnergy_incidentTrace,Real.exp_add]
  unfold conditionalMean
  have he : (fun a : SUN 2=>plaquette (mark R z).1 1 2 (Function.update U ((mark R z).1,1) a)*
      (Real.exp (-6*β)*Real.exp (β*incidentTrace (mark R z).1 (Function.update U ((mark R z).1,1) a))))=
      (fun a=>Real.exp (-6*β)*(Real.exp (β*incidentTrace (mark R z).1
        (Function.update U ((mark R z).1,1) a))*plaquette (mark R z).1 1 2
          (Function.update U ((mark R z).1,1) a))) := by funext a; ring
  rw [he,integral_const_mul,integral_const_mul,mul_div_mul_left _ _ (Real.exp_pos _).ne']

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
