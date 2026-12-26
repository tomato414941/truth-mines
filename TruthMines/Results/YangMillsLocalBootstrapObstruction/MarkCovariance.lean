/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.ConditionalResponse
import Mathlib.Tactic

/-! Reflection of the actual oriented links and incident plaquettes.
The chosen side alternates with the transverse coarse coordinate so the
whole residual, including its Gibbs mean, transforms covariantly. -/

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Finset Set
open scoped Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

set_option maxRecDepth 4096
noncomputable section

def reflectedAnchor (j : Fin 4) (k : ℤ) (x : SiteZ4) (i d : Fin 4) : SiteZ4 :=
  Function.update x j (2*k-1-x j-(if i=j ∨ d=j then 1 else 0))

theorem reflectionPartner_involutive (j : Fin 4) (k : ℤ) :
    Function.Involutive (reflectionPartner j k) := by
  intro e
  apply Prod.ext
  · funext i
    by_cases hi : i=j
    · subst i; simp only [reflectionPartner,Function.update_self]; ring
    · simp [reflectionPartner,Function.update_of_ne hi]
  · rfl

theorem blockReflection_involutive (j : Fin 4) (k : ℤ) :
    Function.Involutive (blockReflection j k) := by
  intro U
  funext e
  have h : reflectionPartner j k (reflectionPartner j k e)=e :=
    reflectionPartner_involutive j k e
  change (if e.2=j then
      (if e.2=j then (U (reflectionPartner j k (reflectionPartner j k e)))⁻¹
       else U (reflectionPartner j k (reflectionPartner j k e)))⁻¹
    else (if e.2=j then (U (reflectionPartner j k (reflectionPartner j k e)))⁻¹
       else U (reflectionPartner j k (reflectionPartner j k e))))=U e
  rw [h]
  split_ifs <;> simp

theorem continuous_blockReflection (j : Fin 4) (k : ℤ) :
    Continuous (blockReflection j k) := by
  apply continuous_pi
  intro e
  unfold blockReflection
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

theorem blockReflection_update (j : Fin 4) (k : ℤ) (l : LinkZ4) (U : Config) (a : SUN 2) :
    blockReflection j k (Function.update U l a)=
      Function.update (blockReflection j k U) (reflectionPartner j k l)
        (if l.2=j then a⁻¹ else a) := by
  funext e
  by_cases he : e=reflectionPartner j k l
  · subst e
    have h := reflectionPartner_involutive j k l
    change (if l.2=j then
      (Function.update U l a (reflectionPartner j k (reflectionPartner j k l)))⁻¹
      else Function.update U l a (reflectionPartner j k (reflectionPartner j k l)))=_
    rw [h,Function.update_self,Function.update_self]
  · have hn : reflectionPartner j k e≠l := by
      intro h
      apply he
      rw [← h,reflectionPartner_involutive j k]
    rw [Function.update_of_ne he]
    change (if e.2=j then (Function.update U l a (reflectionPartner j k e))⁻¹
      else Function.update U l a (reflectionPartner j k e))=_
    rw [Function.update_of_ne hn]
    rfl

private theorem partner_plaquette_first (j : Fin 4) (k : ℤ) (x : SiteZ4) (i d : Fin 4)
    (hid : i≠d) :
    reflectionPartner j k (x,i)=
      (if d=j then shiftSiteZ4 (reflectedAnchor j k x i d) d else reflectedAnchor j k x i d,i) := by
  apply Prod.ext
  · funext q
    by_cases hi : i=j <;> by_cases hd : d=j <;> by_cases hq : q=j
    all_goals try subst j
    all_goals simp [reflectionPartner,reflectedAnchor,shiftSiteZ4,hi,hd,hq,Function.update_of_ne] at *
    all_goals omega
  · rfl

private theorem partner_plaquette_second (j : Fin 4) (k : ℤ) (x : SiteZ4) (i d : Fin 4)
    (hid : i≠d) :
    reflectionPartner j k (shiftSiteZ4 x i,d)=
      (if i=j then reflectedAnchor j k x i d else shiftSiteZ4 (reflectedAnchor j k x i d) i,d) := by
  apply Prod.ext
  · funext q
    by_cases hi : i=j <;> by_cases hd : d=j <;> by_cases hq : q=j <;> by_cases hqi : q=i
    all_goals try subst j
    all_goals simp [reflectionPartner,reflectedAnchor,shiftSiteZ4,hi,hd,hq,hqi,
      Function.update_of_ne] at *
    all_goals omega
  · rfl

private theorem reflectedAnchor_swap (j : Fin 4) (k : ℤ) (x : SiteZ4) (i d : Fin 4) :
    reflectedAnchor j k x i d=reflectedAnchor j k x d i := by
  simp only [reflectedAnchor,or_comm]

private theorem cyclicTraceSUN (A B : SUN 2) :
    (A*B).1.trace.re=(B*A).1.trace.re := by
  change (A.1*B.1).trace.re=(B.1*A.1).trace.re
  rw [Matrix.trace_mul_comm]

theorem plaquetteTrace_reflect (j : Fin 4) (k : ℤ) (x : SiteZ4) (i d : Fin 4)
    (hid : i≠d) (U : Config) :
    (infinitePlaquetteHolonomy (blockReflection j k U) x i d).1.trace.re=
      (infinitePlaquetteHolonomy U (reflectedAnchor j k x i d) i d).1.trace.re := by
  unfold infinitePlaquetteHolonomy
  let y := reflectedAnchor j k x i d
  have h0 := partner_plaquette_first j k x i d hid
  have h1 := partner_plaquette_second j k x i d hid
  have h2 := partner_plaquette_second j k x d i hid.symm
  have h3 := partner_plaquette_first j k x d i hid.symm
  rw [← reflectedAnchor_swap j k x i d] at h2 h3
  change (blockReflection j k U (x,i)*blockReflection j k U (shiftSiteZ4 x i,d)*
    (blockReflection j k U (shiftSiteZ4 x d,i))⁻¹*
    (blockReflection j k U (x,d))⁻¹).1.trace.re=_
  simp only [blockReflection,← reflectionPartner]
  rw [h0,h1,h2,h3]
  by_cases hi : i=j <;> by_cases hd : d=j
  · exact False.elim (hid (hi.trans hd.symm))
  · simp only [hi,hd,if_true,if_false,inv_inv]
    change ((U (y,i))⁻¹*U (y,d)*U (shiftSiteZ4 y d,i)*(U (shiftSiteZ4 y i,d))⁻¹).1.trace.re=_
    rw [show (U (y,i))⁻¹*U (y,d)*U (shiftSiteZ4 y d,i)*(U (shiftSiteZ4 y i,d))⁻¹=
      (U (y,i))⁻¹*(U (y,d)*U (shiftSiteZ4 y d,i)*(U (shiftSiteZ4 y i,d))⁻¹) by group,
      cyclicTraceSUN]
    rw [show U (y,d)*U (shiftSiteZ4 y d,i)*(U (shiftSiteZ4 y i,d))⁻¹*(U (y,i))⁻¹=
      (U (y,i)*U (shiftSiteZ4 y i,d)*(U (shiftSiteZ4 y d,i))⁻¹*(U (y,d))⁻¹)⁻¹ by group,
      re_trace_sun_inv]
  · simp only [hi,hd,if_true,if_false,inv_inv]
    change (U (shiftSiteZ4 y d,i)*(U (shiftSiteZ4 y i,d))⁻¹*(U (y,i))⁻¹*U (y,d)).1.trace.re=_
    rw [cyclicTraceSUN]
    rw [show U (y,d)*(U (shiftSiteZ4 y d,i)*(U (shiftSiteZ4 y i,d))⁻¹*(U (y,i))⁻¹)=
      (U (y,i)*U (shiftSiteZ4 y i,d)*(U (shiftSiteZ4 y d,i))⁻¹*(U (y,d))⁻¹)⁻¹ by group,
      re_trace_sun_inv]
  · simp [hi,hd]

def faceReflection (j : Fin 4) (k : ℤ) (l : LinkZ4) :
    Incident.Face l ≃ Incident.Face (reflectionPartner j k l) where
  toFun f := (f.1,if f.1.val=j then !f.2 else f.2)
  invFun f := (f.1,if f.1.val=j then !f.2 else f.2)
  left_inv := by intro f; rcases f with ⟨d,b⟩; by_cases h : d.val=j <;> simp [h]
  right_inv := by intro f; rcases f with ⟨d,b⟩; by_cases h : d.val=j <;> simp [h]

private theorem face_anchor_reflect (j : Fin 4) (k : ℤ) (l : LinkZ4) (f : Incident.Face l) :
    reflectedAnchor j k (Incident.anchor l f) (Incident.lo l f) (Incident.hi l f)=
      Incident.anchor (reflectionPartner j k l) (faceReflection j k l f) := by
  have hmin : Incident.lo l f=j ∨ Incident.hi l f=j ↔ l.2=j ∨ f.1.val=j := by
    unfold Incident.lo Incident.hi
    rcases le_total l.2 f.1.val with h | h
    · simp [min_eq_left h,max_eq_right h]
    · simp [min_eq_right h,max_eq_left h,or_comm]
  unfold reflectedAnchor
  simp only [hmin]
  funext q
  rcases f with ⟨d,b⟩
  cases b <;> by_cases hj : j=l.2 <;> by_cases hd : d.val=j <;>
    by_cases hq : q=j <;> by_cases hqd : q=d.val
  all_goals try have hne := d.property
  all_goals simp [Incident.anchor,reflectionPartner,faceReflection,hj,hj.symm,hd,hq,hqd,
    Function.update_of_ne] at *
  all_goals omega

theorem incidentCost_reflect (j : Fin 4) (k : ℤ) (l : LinkZ4) (f : Incident.Face l) (U : Config) :
    Incident.cost l f (blockReflection j k U)=
      Incident.cost (reflectionPartner j k l) (faceReflection j k l f) U := by
  unfold Incident.cost
  rw [plaquetteTrace_reflect j k _ _ _ (ne_of_lt (Incident.ordered l f)),face_anchor_reflect]
  rfl

theorem linkEnergy_reflect (β : ℝ) (j : Fin 4) (k : ℤ) (l : LinkZ4) (U : Config) :
    linkEnergy β l (blockReflection j k U)=linkEnergy β (reflectionPartner j k l) U := by
  unfold linkEnergy
  simp_rw [incidentCost_reflect]
  rw [Equiv.sum_comp (faceReflection j k l)]

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
