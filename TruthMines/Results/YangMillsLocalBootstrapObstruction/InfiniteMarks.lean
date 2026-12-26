/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.Statement
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SingleLinkGibbs
import Mathlib.Tactic

/-! Sparse actual infinite links and Wilson-reference residuals. The native
single-site Gibbs equation of the periodic Wilson limits will be used
directly, so no duplicate finite-volume conditional measure is needed. -/

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Set Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
set_option maxRecDepth 4096

noncomputable section

def mark (R : ℕ) (z : SiteZ4) : LinkZ4 :=
  (fun j => markBase R j+(period R j : ℤ)*z j,1)

theorem period_large (R : ℕ) (j : Fin 4) : R+8≤period R j := by
  by_cases hj : j=1 <;> simp [period,hj] <;> omega

theorem center_bounds (R : ℕ) (j : Fin 4) :
    3≤markBase R j ∧ markBase R j+3<(period R j : ℤ) := by
  by_cases hj : j=1 <;> simp [markBase,period,hj] <;> omega

theorem center_reflection (R : ℕ) (j : Fin 4) :
    2*markBase R j+1+(if (1:Fin 4)=j then 1 else 0)=(period R j : ℤ) := by
  by_cases hj : j=1
  · subst j; norm_num [markBase,period]; omega
  · have hn : (1 : Fin 4) ≠ j := Ne.symm hj
    simp only [markBase,period,if_neg hj,if_neg hn]
    omega

/-- Distinct sparse links cannot occur in a common width-R box, and
in particular cannot share an incident Wilson face. -/
theorem mark_close_eq (R : ℕ) (z w : SiteZ4) {D : ℤ}
    (hD : ∀ j,D<(period R j : ℤ))
    (h : ∀ j,|(mark R z).1 j-(mark R w).1 j|≤D) : z=w := by
  funext j
  by_contra he
  have hd : 1≤|z j-w j| := by
    rcases le_total (z j-w j) 0 with hh | hh
    · rw [abs_of_nonpos hh]; omega
    · rw [abs_of_nonneg hh]; omega
  have hm := h j
  change |markBase R j+(period R j : ℤ)*z j-
    (markBase R j+(period R j : ℤ)*w j)|≤D at hm
  rw [show markBase R j+(period R j : ℤ)*z j-
    (markBase R j+(period R j : ℤ)*w j)=(period R j : ℤ)*(z j-w j) by ring,
    abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤period R j)] at hm
  have hi : (period R j : ℤ)≤(period R j : ℤ)*|z j-w j| := by
    exact le_mul_of_one_le_right (by positivity) hd
  exact (not_le_of_gt (hD j)) (hi.trans hm)

theorem mark_injective (R : ℕ) : Function.Injective (mark R) := by
  intro z w h
  refine mark_close_eq R z w (D := 0) (fun j => ?_) (fun j => by simp [h])
  have hp := period_large R j
  exact_mod_cast (by omega : 0<period R j)

theorem box_mark_unique (R : ℕ) (z w x : SiteZ4)
    (hz : ∀ j,x j≤(mark R z).1 j ∧ (mark R z).1 j≤x j+(R:ℤ))
    (hw : ∀ j,x j≤(mark R w).1 j ∧ (mark R w).1 j≤x j+(R:ℤ)) : z=w := by
  refine mark_close_eq R z w (D := R) (fun j => ?_) (fun j => ?_)
  · have hp := period_large R j
    exact_mod_cast (by omega : R<period R j)
  · exact abs_le.mpr (by have := hz j; have := hw j; omega)

def reflectBlock (j : Fin 4) (k : ℤ) (z : SiteZ4) : SiteZ4 :=
  Function.update z j (2*k-1-z j)

theorem reflectBlock_involutive (j : Fin 4) (k : ℤ) :
    Function.Involutive (reflectBlock j k) := by
  intro z; funext i
  by_cases h : i=j
  · subst i; simp [reflectBlock]
  · simp [reflectBlock,h]

def reflectionPartner (j : Fin 4) (k : ℤ) (e : LinkZ4) : LinkZ4 :=
  (Function.update e.1 j (2*k-1-e.1 j-(if e.2=j then 1 else 0)),e.2)

theorem reflectionPartner_mark (R : ℕ) (j : Fin 4) (k : ℤ) (z : SiteZ4) :
    reflectionPartner j ((period R j : ℤ)*k) (mark R z)=mark R (reflectBlock j k z) := by
  apply Prod.ext
  · funext i
    by_cases h : i=j
    · subst i
      simp only [reflectionPartner,mark,reflectBlock,Function.update_self]
      have h := center_reflection R j
      by_cases hj : (1:Fin 4)=j <;> simp [hj] at h ⊢ <;> linear_combination -h
    · simp [reflectionPartner,mark,reflectBlock,h]
  · rfl

/-- A finite box of all links at base-coordinate distance at most one
from an actual marked link. It contains every incident-plaquette link. -/
def nearLinks (e : LinkZ4) : Finset LinkZ4 :=
  Finset.univ.image fun a : (Fin 4 → Fin 3) × Fin 4 =>
    ((fun j => e.1 j+(a.1 j : ℤ)-1),a.2)

theorem mem_nearLinks (e f : LinkZ4) :
    f∈nearLinks e ↔ ∀ j,|f.1 j-e.1 j|≤1 := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    intro j
    change |e.1 j+(a.1 j : ℤ)-1-e.1 j|≤1
    exact abs_le.mpr (by have := (a.1 j).isLt; omega)
  · intro h
    let a : Fin 4→Fin 3 := fun j =>
      ⟨(f.1 j-e.1 j+1).toNat,by have := abs_le.mp (h j); omega⟩
    apply Finset.mem_image.mpr
    refine ⟨(a,f.2),Finset.mem_univ _,Prod.ext ?_ rfl⟩
    funext j
    have he := abs_le.mp (h j)
    change e.1 j+(((f.1 j-e.1 j+1).toNat:ℕ):ℤ)-1=f.1 j
    rw [Int.toNat_of_nonneg (by omega)]
    ring

theorem mark_mem_near_iff (R : ℕ) (z w : SiteZ4) :
    mark R w∈nearLinks (mark R z) ↔ w=z := by
  constructor
  · intro h
    apply mark_close_eq R w z (D := 1)
    · intro j; have hp := period_large R j
      exact_mod_cast (by omega : 1<period R j)
    · exact (mem_nearLinks _ _).mp h
  · rintro rfl
    exact (mem_nearLinks _ _).mpr (fun j => by simp)

theorem nearLinks_positive (R : ℕ) (j : Fin 4) (k : ℤ)
    (z : SiteZ4) (hz : k≤z j) {f : LinkZ4} (hf : f∈nearLinks (mark R z)) :
    (period R j : ℤ)*k≤f.1 j := by
  have he := (abs_le.mp ((mem_nearLinks _ _).mp hf j)).1
  change -1≤f.1 j-(markBase R j+(period R j : ℤ)*z j) at he
  have hc := (center_bounds R j).1
  have hm := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℤ)≤period R j)
  linarith

theorem nearLinks_negative (R : ℕ) (j : Fin 4) (k : ℤ)
    (z : SiteZ4) (hz : z j<k) {f : LinkZ4} (hf : f∈nearLinks (mark R z)) :
    f.1 j<(period R j : ℤ)*k := by
  have he := (abs_le.mp ((mem_nearLinks _ _).mp hf j)).2
  change f.1 j-(markBase R j+(period R j : ℤ)*z j)≤1 at he
  have hc := (center_bounds R j).2
  have hm := mul_le_mul_of_nonneg_left (show z j+1≤k by omega)
    (by positivity : (0:ℤ)≤period R j)
  rw [mul_add,mul_one] at hm
  linarith

/-- Use the positive or negative transverse spatial side according to
the parity of the coarse axis-2 coordinate. This choice is covariant
under every designated block-plane reflection. -/
def chosenFace (R : ℕ) (z : SiteZ4) : Incident.Face (mark R z) :=
  (⟨2,by change (2:Fin 4)≠1; decide⟩,decide (¬ Even (z 2)))

def markedPlaquette (R : ℕ) (z : SiteZ4) (U : Config) : ℝ :=
  1-Incident.cost (N := 2) (mark R z) (chosenFace R z) U

theorem continuous_markedPlaquette (R : ℕ) (z : SiteZ4) :
    Continuous (markedPlaquette R z) :=
  continuous_const.sub (Incident.continuous_cost _ _)

theorem gauge_markedPlaquette (R : ℕ) (z : SiteZ4) (g : SiteZ4 → SUN 2) (U : Config) :
    markedPlaquette R z (gaugeTransformZ4 g U)=markedPlaquette R z U := by
  unfold markedPlaquette
  rw [Incident.gauge_cost]

def referenceMean (R : ℕ) (β : ℝ) (z : SiteZ4) (U : Config) : ℝ :=
  siteAverage (sunHaar 2) (linkEnergy β) (mark R z) (markedPlaquette R z) U

def markedTilt (R : ℕ) (β : ℝ) (z : SiteZ4) (U : Config) : ℝ :=
  (markedPlaquette R z U-referenceMean R β z U)/2

theorem continuous_referenceMean (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) :
    Continuous (referenceMean R β z) :=
  continuous_siteAverage ((finiteRangeInteraction_linkEnergy (N := 2) hβ).continuous _)
    (continuous_markedPlaquette R z)

theorem continuous_markedTilt (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) :
    Continuous (markedTilt R β z) :=
  ((continuous_markedPlaquette R z).sub (continuous_referenceMean R hβ z)).div_const _

theorem markedPlaquette_dependsOn (R : ℕ) (z : SiteZ4) :
    DependsOn (markedPlaquette R z) (nearLinks (mark R z)) := by
  intro U V hUV
  have equal_at (e : LinkZ4) (h : ∀ j, |e.1 j-(mark R z).1 j|≤1) : U e=V e :=
    hUV e (by exact (mem_nearLinks _ _).mpr h)
  unfold markedPlaquette Incident.cost infinitePlaquetteHolonomy
  have hlo : Incident.lo (mark R z) (chosenFace R z)=1 := by rfl
  have hhi : Incident.hi (mark R z) (chosenFace R z)=2 := by rfl
  rw [hlo,hhi]
  let x := (mark R z).1
  let y := Incident.anchor (mark R z) (chosenFace R z)
  have hx : y=x ∨ y=Function.update x 2 (x 2-1) := by
    unfold y Incident.anchor chosenFace
    split_ifs <;> simp [x]
  have h0 : U (y,1)=V (y,1) := by
    apply equal_at
    intro j
    rcases hx with he | he <;> rw [he]
    · simp [x]
    · by_cases hj : j=2
      · subst j; simp [x]
      · simp [x,Function.update_of_ne hj]
  have h1 : U (shiftSiteZ4 y 1,2)=V (shiftSiteZ4 y 1,2) := by
    apply equal_at
    intro j
    rcases hx with he | he <;> rw [he] <;>
      by_cases h1' : j=1 <;> by_cases h2' : j=2 <;>
      simp [x,shiftSiteZ4,h1',h2'] at * <;> omega
  have h2 : U (shiftSiteZ4 y 2,1)=V (shiftSiteZ4 y 2,1) := by
    apply equal_at
    intro j
    rcases hx with he | he <;> rw [he] <;> by_cases h2' : j=2 <;>
      simp [x,shiftSiteZ4,h2'] <;> omega
  have h3 : U (y,2)=V (y,2) := by
    apply equal_at
    intro j
    rcases hx with he | he <;> rw [he]
    · simp [x]
    · by_cases hj : j=2
      · subst j; simp [x]
      · simp [x,Function.update_of_ne hj]
  change 1-(1-(U (y,1)*U (shiftSiteZ4 y 1,2)*(U (shiftSiteZ4 y 2,1))⁻¹*
    (U (y,2))⁻¹).1.trace.re/2)=_
  rw [h0,h1,h2,h3]
  rfl

theorem referenceMean_dependsOn (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) :
    DependsOn (referenceMean R β z) (nearLinks (mark R z)) := by
  have h := dependsOn_siteAverage (ν := sunHaar 2)
    (finiteRangeInteraction_linkEnergy (N := 2) hβ).dependsOn
    (mark R z) (markedPlaquette_dependsOn R z)
  apply DependsOn.mono _ h
  intro e he
  simp only [Finset.mem_coe,Finset.mem_erase,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and] at he
  rcases he.2 with he | ⟨k,rfl⟩
  · exact he
  · exact (mem_nearLinks _ _).mpr fun j => abs_coord_linkNeighbour_sub_le _ _ j

theorem markedTilt_dependsOn (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) :
    DependsOn (markedTilt R β z) (nearLinks (mark R z)) := by
  intro U V huv
  unfold markedTilt
  rw [markedPlaquette_dependsOn R z huv,referenceMean_dependsOn R hβ z huv]

private theorem dependsOn_update_outside {Y : Type*} {F : Config→Y}
    {S : Finset LinkZ4} (hF : DependsOn F S) {e : LinkZ4} (he : e∉S)
    (U : Config) (a : SUN 2) : F (Function.update U e a)=F U := by
  apply hF
  intro f hf
  have hfe : f≠e := fun h => he (h ▸ (Finset.mem_coe.mp hf))
  exact Function.update_of_ne hfe _ _

theorem markedTilt_update_other (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (z w : SiteZ4) (hzw : z≠w) (U : Config) (a : SUN 2) :
    markedTilt R β z (Function.update U (mark R w) a)=markedTilt R β z U :=
  dependsOn_update_outside (markedTilt_dependsOn R hβ z)
    (fun h => hzw ((mark_mem_near_iff R z w).mp h).symm) U a

theorem referenceMean_update_self (R : ℕ) (β : ℝ) (z : SiteZ4) (U : Config) (a : SUN 2) :
    referenceMean R β z (Function.update U (mark R z) a)=referenceMean R β z U :=
  siteAverage_update_self _ _ _ _ _ _

theorem abs_markedPlaquette_le_one (R : ℕ) (z : SiteZ4) (U : Config) :
    |markedPlaquette R z U|≤1 := by
  let g := infinitePlaquetteHolonomy U (Incident.anchor (mark R z) (chosenFace R z))
    (Incident.lo (mark R z) (chosenFace R z)) (Incident.hi (mark R z) (chosenFace R z))
  have hg := abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp g.prop).1)
  change |1-(1-g.1.trace.re/2)|≤1
  rw [show (1-(1-g.1.trace.re/2):ℝ)=g.1.trace.re/2 by ring,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  simpa using hg

def conditionalLaw (R : ℕ) (β : ℝ) (z : SiteZ4) (U : Config) : Measure (SUN 2) :=
  (sunHaar 2).tilted fun a => linkEnergy β (mark R z) (Function.update U (mark R z) a)

private theorem continuous_conditionalEnergy (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (z : SiteZ4) (U : Config) :
    Continuous (fun a : SUN 2 => linkEnergy β (mark R z) (Function.update U (mark R z) a)) :=
  ((finiteRangeInteraction_linkEnergy (N := 2) hβ).continuous _).comp
    (continuous_update_right U _)

theorem conditionalLaw_probability (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4)
    (U : Config) : IsProbabilityMeasure (conditionalLaw R β z U) :=
  isProbabilityMeasure_tilted ((Real.continuous_exp.comp
    (continuous_conditionalEnergy R hβ z U)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem abs_referenceMean_le_one (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) (U : Config) :
    |referenceMean R β z U|≤1 := by
  letI := conditionalLaw_probability R hβ z U
  change |∫ a,markedPlaquette R z (Function.update U (mark R z) a)
    ∂conditionalLaw R β z U|≤1
  have hc : Continuous (fun a => markedPlaquette R z (Function.update U (mark R z) a)) :=
    (continuous_markedPlaquette R z).comp (continuous_update_right U _)
  have hi := hc.integrable_of_hasCompactSupport (μ := conditionalLaw R β z U) (HasCompactSupport.of_compactSpace _)
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono hi.norm (integrable_const 1)
    (fun a => abs_markedPlaquette_le_one R z (Function.update U (mark R z) a))
  simpa using h

theorem abs_markedTilt_le_one (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) (U : Config) :
    |markedTilt R β z U|≤1 := by
  have h1 := abs_markedPlaquette_le_one R z U
  have h2 := abs_referenceMean_le_one R hβ z U
  rw [markedTilt,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h := abs_sub_le (markedPlaquette R z U) 0 (referenceMean R β z U)
  simp at h
  linarith

theorem markedTilt_centered (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) (U : Config) :
    siteAverage (sunHaar 2) (linkEnergy β) (mark R z) (markedTilt R β z) U=0 := by
  letI := conditionalLaw_probability R hβ z U
  have hF : Continuous (fun a => markedPlaquette R z (Function.update U (mark R z) a)) :=
    (continuous_markedPlaquette R z).comp (continuous_update_right U _)
  have hFi := hF.integrable_of_hasCompactSupport
    (μ := conditionalLaw R β z U) (HasCompactSupport.of_compactSpace _)
  change (∫ a, (markedPlaquette R z (Function.update U (mark R z) a)-
      referenceMean R β z (Function.update U (mark R z) a))/2
      ∂conditionalLaw R β z U)=0
  simp_rw [referenceMean_update_self]
  rw [integral_div,integral_sub hFi (integrable_const _),integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  change (referenceMean R β z U-referenceMean R β z U)/2=0
  ring

theorem linkEnergy_gauge (β : ℝ) (l : LinkZ4) (g : SiteZ4→SUN 2) (U : Config) :
    linkEnergy β l (gaugeTransformZ4 g U)=linkEnergy β l U := by
  simp [linkEnergy,Incident.gauge_cost]

theorem gauge_update_link (g : SiteZ4→SUN 2) (U : Config) (l : LinkZ4) (a : SUN 2) :
    gaugeTransformZ4 g (Function.update U l a)=
      Function.update (gaugeTransformZ4 g U) l
        (g l.1*a*(g (shiftSiteZ4 l.1 l.2))⁻¹) := by
  funext e
  by_cases he : e=l
  · subst e; simp [gaugeTransformZ4]
  · simp [gaugeTransformZ4,Function.update_of_ne he]

theorem gauge_referenceMean (R : ℕ) (β : ℝ) (z : SiteZ4) (g : SiteZ4→SUN 2)
    (U : Config) : referenceMean R β z (gaugeTransformZ4 g U)=referenceMean R β z U := by
  let l := mark R z
  let a := g l.1
  let b := (g (shiftSiteZ4 l.1 l.2))⁻¹
  unfold referenceMean
  simp only [siteAverage,integral_tilted,div_eq_inv_mul,smul_eq_mul,mul_assoc,integral_const_mul]
  rw [← integral_mul_right_eq_self
      (fun t : SUN 2 => Real.exp (linkEnergy β l (Function.update (gaugeTransformZ4 g U) l t))) b,
    ← integral_mul_left_eq_self
      (fun t : SUN 2 => Real.exp (linkEnergy β l (Function.update (gaugeTransformZ4 g U) l (t*b)))) a,
    ← integral_mul_right_eq_self
      (fun t : SUN 2 => Real.exp (linkEnergy β l (Function.update (gaugeTransformZ4 g U) l t)) *
        markedPlaquette R z (Function.update (gaugeTransformZ4 g U) l t)) b,
    ← integral_mul_left_eq_self
      (fun t : SUN 2 => Real.exp (linkEnergy β l (Function.update (gaugeTransformZ4 g U) l (t*b))) *
        markedPlaquette R z (Function.update (gaugeTransformZ4 g U) l (t*b))) a]
  simp only [a,b,← gauge_update_link,linkEnergy_gauge,gauge_markedPlaquette]
  rfl

theorem gauge_markedTilt (R : ℕ) (β : ℝ) (z : SiteZ4) (g : SiteZ4→SUN 2) (U : Config) :
    markedTilt R β z (gaugeTransformZ4 g U)=markedTilt R β z U := by
  unfold markedTilt
  rw [gauge_markedPlaquette,gauge_referenceMean]

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
