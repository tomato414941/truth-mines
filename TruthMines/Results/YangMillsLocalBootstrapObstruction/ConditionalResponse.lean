/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.InfiniteMarks
public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin
import Mathlib.Tactic

/-! The true Wilson conditional response of a sparse marked plaquette is
half its conditional variance. Uniform lower bounds hold at every finite
coupling by comparison with normalized SU(2) Haar measure. -/

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Finset Set
open scoped ENNReal Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

set_option maxRecDepth 4096
noncomputable section

def response (R : ℕ) (β : ℝ) (z : SiteZ4) (U : Config) : ℝ :=
  siteAverage (sunHaar 2) (linkEnergy β) (mark R z)
    (fun V=>markedPlaquette R z V*markedTilt R β z V) U

theorem response_continuous (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) :
    Continuous (response R β z) :=
  continuous_siteAverage ((finiteRangeInteraction_linkEnergy (N:=2) hβ).continuous _)
    ((continuous_markedPlaquette R z).mul (continuous_markedTilt R hβ z))

theorem response_dependsOn (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) :
    DependsOn (response R β z) (nearLinks (mark R z)) := by
  have hF : DependsOn (fun V=>markedPlaquette R z V*markedTilt R β z V) (nearLinks (mark R z)) := by
    intro U V hUV
    change markedPlaquette R z U*markedTilt R β z U=markedPlaquette R z V*markedTilt R β z V
    rw [markedPlaquette_dependsOn R z hUV,markedTilt_dependsOn R hβ z hUV]
  apply DependsOn.mono _ (dependsOn_siteAverage (ν:=sunHaar 2)
    (finiteRangeInteraction_linkEnergy (N:=2) hβ).dependsOn (mark R z) hF)
  intro e he
  simp only [Finset.mem_coe,Finset.mem_erase,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and] at he
  rcases he.2 with he | ⟨k,rfl⟩
  · exact he
  · exact (mem_nearLinks _ _).mpr fun j=>abs_coord_linkNeighbour_sub_le _ _ j

theorem response_update_self (R : ℕ) (β : ℝ) (z : SiteZ4) (U : Config) (a : SUN 2) :
    response R β z (Function.update U (mark R z) a)=response R β z U :=
  siteAverage_update_self _ _ _ _ _ _

theorem response_eq_variance (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) (U : Config) :
    response R β z U= (1/2:ℝ)*
      ∫ a, (markedPlaquette R z (Function.update U (mark R z) a)-referenceMean R β z U)^2
        ∂conditionalLaw R β z U := by
  letI := conditionalLaw_probability R hβ z U
  let F := fun a : SUN 2 => markedPlaquette R z (Function.update U (mark R z) a)
  let c := referenceMean R β z U
  have hcont : Continuous F := (continuous_markedPlaquette R z).comp (continuous_update_right U _)
  have hInt : Integrable F (conditionalLaw R β z U) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSq : Integrable (fun a=>F a^2) (conditionalLaw R β z U) :=
    (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMean : ∫ a,F a ∂conditionalLaw R β z U=c := rfl
  change (∫ a,F a*markedTilt R β z (Function.update U (mark R z) a)
        ∂conditionalLaw R β z U)=_
  simp_rw [markedTilt,referenceMean_update_self]
  change (∫ a,F a*((F a-c)/2) ∂conditionalLaw R β z U)=_
  have hl : (fun a=>F a*((F a-c)/2))=fun a=>(1/2:ℝ)*(F a^2-c*F a) := by funext a; ring
  have hr : (fun a=>(F a-c)^2)=fun a=>(F a^2-2*c*F a)+c^2 := by funext a; ring
  rw [hl,hr,integral_const_mul,integral_sub hSq (hInt.const_mul _),
    integral_add (f:=fun a=>F a^2-2*c*F a) (g:=fun _=>c^2) (hSq.sub (hInt.const_mul (2*c))) (integrable_const _),
    integral_sub hSq (hInt.const_mul _)]
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul,hMean]
  ring

theorem response_nonneg (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) (U : Config) :
    0≤response R β z U := by
  rw [response_eq_variance R hβ]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _=>sq_nonneg _)

theorem response_le_one (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) (U : Config) :
    response R β z U≤1 := by
  letI := conditionalLaw_probability R hβ z U
  change (∫ a,markedPlaquette R z (Function.update U (mark R z) a)*
    markedTilt R β z (Function.update U (mark R z) a)
    ∂conditionalLaw R β z U)≤1
  have hc := ((continuous_markedPlaquette R z).mul (continuous_markedTilt R hβ z)).comp
    (continuous_update_right U (mark R z))
  have hi := hc.integrable_of_hasCompactSupport (μ:=conditionalLaw R β z U) (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ _ : SUN 2, (1:ℝ) ∂conditionalLaw R β z U := by
      apply integral_mono hi (integrable_const _)
      intro a
      change markedPlaquette R z (Function.update U (mark R z) a)*
        markedTilt R β z (Function.update U (mark R z) a)≤1
      apply (le_abs_self _).trans
      rw [abs_mul]
      simpa using mul_le_mul (abs_markedPlaquette_le_one R z (Function.update U (mark R z) a))
        (abs_markedTilt_le_one R hβ z (Function.update U (mark R z) a))
        (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    _ = 1 := by simp

private theorem halfTrace_one : halfTrace (1:SUN 2)=1 := by
  norm_num [halfTrace,Matrix.trace]

private theorem halfTrace_center_mul (g : SUN 2) : halfTrace (su2NegOne*g)=-halfTrace g := by
  change (-(1:Matrix (Fin 2) (Fin 2) ℂ)*g.1).trace.re/2=_
  simp [halfTrace,neg_div]

private theorem integral_halfTrace_zero : ∫ g : SUN 2,halfTrace g ∂sunHaar 2=0 := by
  have h := integral_mul_left_eq_self (μ:=sunHaar 2) halfTrace su2NegOne
  simp_rw [halfTrace_center_mul] at h
  rw [integral_neg] at h
  linarith

def haarVariance : ℝ := ∫ g : SUN 2,halfTrace g^2 ∂sunHaar 2

theorem haarVariance_pos : 0<haarVariance := by
  apply integral_pos_of_integrable_nonneg_nonzero (x:=(1:SUN 2))
    (continuous_halfTrace.pow 2)
    ((continuous_halfTrace.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _=>sq_nonneg _)
  norm_num [halfTrace_one]

theorem integral_haar_square_shift (c : ℝ) :
    haarVariance≤∫ g : SUN 2,(halfTrace g-c)^2 ∂sunHaar 2 := by
  have h := continuous_halfTrace.integrable_of_hasCompactSupport (μ:=sunHaar 2)
    (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (fun g : SUN 2=>halfTrace g^2) (sunHaar 2) := (continuous_halfTrace.pow 2).integrable_of_hasCompactSupport (μ:=sunHaar 2)
    (HasCompactSupport.of_compactSpace _)
  rw [show (fun g : SUN 2 => (halfTrace g-c)^2)=
      (fun g => (halfTrace g^2-(2*c)*halfTrace g)+c^2) by funext g; ring,
    integral_add (f:=fun g : SUN 2=>halfTrace g^2-2*c*halfTrace g) (g:=fun _=>c^2) (hs.sub (h.const_mul (2*c))) (integrable_const _),
    integral_sub (f:=fun g : SUN 2=>halfTrace g^2) (g:=fun g=>2*c*halfTrace g) hs (h.const_mul _),integral_const_mul,integral_halfTrace_zero]
  simp only [integral_const,probReal_univ,one_smul,mul_zero,sub_zero]
  unfold haarVariance
  linarith [sq_nonneg c]

theorem linkEnergy_bounds {β : ℝ} (hβ : 0≤β) (l : LinkZ4) (U : Config) :
    -12*β≤linkEnergy β l U ∧ linkEnergy β l U≤0 := by
  have hb (a : Incident.Face l) : 0≤Incident.cost l a U ∧ Incident.cost l a U≤2 := by
    have hg := abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (infinitePlaquetteHolonomy U (Incident.anchor l a)
        (Incident.lo l a) (Incident.hi l a)).prop).1)
    have h := abs_le.mp hg
    unfold Incident.cost
    norm_num at h ⊢
    constructor <;> linarith
  have hc : Fintype.card (Incident.Face l)=6 := by
    rw [Fintype.card_congr ((finSuccAboveEquiv l.2).prodCongr (Equiv.refl Bool)).symm]
    decide
  have hu : (∑ a : Incident.Face l,Incident.cost l a U)≤12 := calc
    _ ≤ ∑ _ : Incident.Face l, (2:ℝ) := Finset.sum_le_sum (fun a _ => (hb a).2)
    _ = 12 := by simp [hc]; norm_num
  have hl : 0≤∑ a : Incident.Face l,Incident.cost l a U := Finset.sum_nonneg (fun a _=>(hb a).1)
  unfold linkEnergy
  constructor <;> nlinarith

/-- For the positive transverse plaquette the resampled marked link
appears exactly once, with all other factors fixed. -/
theorem markedPlaquette_update_positive (R : ℕ) (z : SiteZ4) (hz : Even (z 2)) (U : Config) :
    ∃ B : SUN 2, ∀ a : SUN 2,
      markedPlaquette R z (Function.update U (mark R z) a)=halfTrace (a*B) := by
  let x := (mark R z).1
  refine ⟨U (shiftSiteZ4 x 1,2)*(U (shiftSiteZ4 x 2,1))⁻¹*(U (x,2))⁻¹,?_⟩
  intro a
  have ha : Incident.anchor (mark R z) (chosenFace R z)=x := by
    simp [Incident.anchor,chosenFace,hz,x]
  have hlo : Incident.lo (mark R z) (chosenFace R z)=1 := rfl
  have hhi : Incident.hi (mark R z) (chosenFace R z)=2 := rfl
  have hne1 : (shiftSiteZ4 x 1, (2:Fin 4))≠mark R z := by
    intro h; have := congrArg Prod.snd h; change (2:Fin 4)=1 at this; omega
  have hne2 : (shiftSiteZ4 x 2, (1:Fin 4))≠mark R z := by
    intro h; have h' := congrArg (fun q : LinkZ4=>q.1 2) h
    change shiftSiteZ4 x 2 2=x 2 at h'
    simp [shiftSiteZ4] at h'
  have hne3 : (x, (2:Fin 4))≠mark R z := by
    intro h; have := congrArg Prod.snd h; change (2:Fin 4)=1 at this; omega
  unfold markedPlaquette Incident.cost
  rw [ha,hlo,hhi]
  unfold infinitePlaquetteHolonomy
  have hx : (x,(1:Fin 4))=mark R z := rfl
  rw [hx,Function.update_self,Function.update_of_ne hne1,Function.update_of_ne hne2,
    Function.update_of_ne hne3]
  simp only [mul_assoc,halfTrace]
  ring

theorem response_lower (R : ℕ) {β : ℝ} (hβ : 0≤β) (z : SiteZ4) (hz : Even (z 2))
    (U : Config) : (1/2:ℝ)*Real.exp (-12*β)*haarVariance≤response R β z U := by
  rw [response_eq_variance R hβ]
  let F := fun a : SUN 2 => (markedPlaquette R z (Function.update U (mark R z) a)-
    referenceMean R β z U)^2
  let E := fun a : SUN 2 => linkEnergy β (mark R z) (Function.update U (mark R z) a)
  have hE : Continuous E := ((finiteRangeInteraction_linkEnergy (N:=2) hβ).continuous _).comp
    (continuous_update_right U _)
  have hF : Continuous F := (((continuous_markedPlaquette R z).comp
    (continuous_update_right U _)).sub continuous_const).pow _
  have hInt := hF.integrable_of_hasCompactSupport (μ:=sunHaar 2) (HasCompactSupport.of_compactSpace _)
  have hExp := (Real.continuous_exp.comp hE).integrable_of_hasCompactSupport
    (μ:=sunHaar 2) (HasCompactSupport.of_compactSpace _)
  have hDen0 : 0<∫ a,Real.exp (E a) ∂sunHaar 2 := integral_exp_pos hExp
  have hDen1 : (∫ a,Real.exp (E a) ∂sunHaar 2)≤1 := calc
    _ ≤ ∫ _ : SUN 2,(1:ℝ) ∂sunHaar 2 := integral_mono hExp (integrable_const _) fun a=>
      Real.exp_le_one_iff.mpr (linkEnergy_bounds hβ _ _).2
    _ = 1 := by simp
  have hNum : Real.exp (-12*β)*(∫ a,F a ∂sunHaar 2)≤
      ∫ a,F a*Real.exp (E a) ∂sunHaar 2 := by
    rw [← integral_const_mul]
    apply integral_mono (hInt.const_mul _)
      ((hF.mul (Real.continuous_exp.comp hE)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro a
    change Real.exp (-12*β)*F a≤F a*Real.exp (E a)
    rw [mul_comm (Real.exp (-12*β))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (linkEnergy_bounds hβ _ _).1) (sq_nonneg _)
  have hHaar : haarVariance≤∫ a,F a ∂sunHaar 2 := by
    obtain ⟨B,hB⟩ := markedPlaquette_update_positive R z hz U
    unfold F
    simp_rw [hB]
    rw [integral_mul_right_eq_self (μ:=sunHaar 2) (fun a : SUN 2=>(halfTrace a-referenceMean R β z U)^2) B]
    exact integral_haar_square_shift _
  change (1/2:ℝ)*Real.exp (-12*β)*haarVariance≤
    (1/2:ℝ)*∫ a,F a ∂(sunHaar 2).tilted E
  have heq : (∫ a,F a ∂(sunHaar 2).tilted E)=
      (∫ a,F a*Real.exp (E a) ∂sunHaar 2)/(∫ a,Real.exp (E a) ∂sunHaar 2) := by
    rw [integral_tilted,← integral_div]
    refine integral_congr_ae (.of_forall fun a=>?_ )
    change Real.exp (E a)/_*F a=F a*Real.exp (E a)/_
    ring
  rw [heq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (le_div_iff₀ hDen0).mpr
  have hc : 0≤Real.exp (-12*β)*haarVariance := mul_nonneg (Real.exp_pos _).le haarVariance_pos.le
  exact (mul_le_of_le_one_right hc hDen1).trans
    ((mul_le_mul_of_nonneg_left hHaar (Real.exp_pos _).le).trans hNum)

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
