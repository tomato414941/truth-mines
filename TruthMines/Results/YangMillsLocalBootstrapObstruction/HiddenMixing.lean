/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.FieldReflection
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
open MeasureTheory Finset Filter
open scoped Topology BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
set_option maxRecDepth 4096
noncomputable section

private theorem oddEdges_move_root_right {a b : ℤ} (hab : a≤b) {T : Finset ℤ}
    (hT : ∀ t∈T,b≤t) :
    oddEdges a T=if Odd T.card then Ico a b∪oddEdges b T else oddEdges b T := by
  classical
  ext i
  rw [mem_oddEdges]
  by_cases hi : i<a
  · have h0 := edgeCount_zero (a:=a) (i:=i) (T:=T) (fun t ht he=>by
      have :=hT t ht; rw [mem_edgeInterval] at he; omega)
    have h1 : i∉oddEdges b T := fun he=>by have :=oddEdges_positive hT he; omega
    rw [h0]
    by_cases ho : Odd T.card <;> simp [ho,h1,Finset.mem_Ico,show ¬a≤i by omega]
  · by_cases hb : i<b
    · have hc : edgeCount a T i=T.card := edgeCount_full (fun t ht=>by
        have :=hT t ht; rw [mem_edgeInterval]; omega)
      have hn : i∉oddEdges b T := fun he=>by have :=oddEdges_positive hT he; omega
      by_cases ho : Odd T.card <;> simp [hc,ho,hn,Finset.mem_Ico,show a≤i by omega,hb]
    · have he : edgeCount a T i=edgeCount b T i := by
        unfold edgeCount
        congr 1
        ext t
        simp only [mem_filter,mem_edgeInterval]
        constructor <;> intro h <;> exact ⟨h.1,by have :=hT t h.1; omega⟩
      rw [he]
      by_cases ho : Odd T.card <;> simp [ho,mem_oddEdges,Finset.mem_Ico,hb]

private theorem oddEdges_move_root_card {a b : ℤ} (hab : a≤b) {T : Finset ℤ}
    (hT : ∀ t∈T,b≤t) :
    (oddEdges a T).card=(oddEdges b T).card+(if Odd T.card then (b-a).toNat else 0) := by
  rw [oddEdges_move_root_right hab hT]
  split_ifs
  · rw [card_union_of_disjoint,Int.card_Ico]
    · omega
    · exact Finset.disjoint_left.mpr fun i hi hj=>by
        have :=oddEdges_positive hT hj; rw [mem_Ico] at hi; omega
  · simp

/-- All finite spin monomials mix in time at each fixed rate strictly
below one. The only surviving odd-odd factor is the intervening gap. -/
theorem chainMoment_join_tendsto (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ<1) (T U : Finset ℤ) :
    Tendsto (fun n : ℕ=>monomialMean ρ (T∪U.image (fun t=>t+(n:ℤ)))) atTop
      (𝓝 (monomialMean ρ T*monomialMean ρ U)) := by
  classical
  let a : ℤ := (T.sup Int.natAbs:ℤ)+1
  let b : ℤ := -(U.sup Int.natAbs:ℤ)
  have hT : ∀ t∈T,t<a := by
    intro t ht; have :=Finset.le_sup (f:=Int.natAbs) ht; dsimp [a]; omega
  have hU : ∀ t∈U,b≤t := by
    intro t ht; have :=Finset.le_sup (f:=Int.natAbs) ht; dsimp [b]; omega
  have he (n : ℕ) (hn : a≤b+n) :
      monomialMean ρ (T∪U.image (fun t=>t+(n:ℤ)))=
      if Even (T.card+U.card) then
        ρ^((oddEdges a T).card+(oddEdges b U).card+
          (if Odd U.card then (b+n-a).toNat else 0))
      else 0 := by
    let V := U.image (fun t=>t+(n:ℤ))
    have hV : ∀ t∈V,b+n≤t := by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact add_le_add_right (hU u hu) _
    have hd : Disjoint T V := Finset.disjoint_left.mpr (fun t ht hv=>by have :=hT t ht; have :=hV t hv; omega)
    have hc : V.card=U.card := card_image_of_injective _ (fun _ _ h=>by omega)
    have ho : (oddEdges (b+n) V).card=(oddEdges b U).card := by
      rw [oddEdges_translate,card_image_of_injective _ (fun _ _ h=>by omega)]
    change monomialMean ρ (T∪V)=_
    rw [monomialMean_at ρ hρ0 hρ1.le _ a,card_union_of_disjoint hd,
      oddEdges_split_card hT (fun t ht=>hn.trans (hV t ht)),
      oddEdges_move_root_card hn hV,hc,ho,add_assoc]
  have hev : ∀ᶠ n : ℕ in atTop,a≤b+n := by
    filter_upwards [eventually_ge_atTop (a-b).toNat] with n hn
    omega
  have ht0 : Tendsto (fun n : ℕ=>ρ^((b+n-a).toNat)) atTop (𝓝 0) := by
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
    apply tendsto_atTop_atTop.mpr
    intro m
    exact ⟨(a-b+m).toNat,fun n hn=>by omega⟩
  rcases Nat.even_or_odd T.card with hTE | hTO <;>
    rcases Nat.even_or_odd U.card with hUE | hUO
  · apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    rw [he n hn,monomialMean_at ρ hρ0 hρ1.le T a,monomialMean_at ρ hρ0 hρ1.le U b]
    simp [(hTE.add hUE),hTE,hUE,Nat.not_odd_iff_even.mpr hUE,pow_add]
  · apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    rw [he n hn,monomialMean_at ρ hρ0 hρ1.le U b]
    simp [Nat.not_even_iff_odd.mpr (hTE.add_odd hUO),Nat.not_even_iff_odd.mpr hUO]
  · apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    rw [he n hn,monomialMean_at ρ hρ0 hρ1.le T a]
    simp [Nat.not_even_iff_odd.mpr (hTO.add_even hUE),Nat.not_even_iff_odd.mpr hTO]
  · rw [monomialMean_at ρ hρ0 hρ1.le T a,monomialMean_at ρ hρ0 hρ1.le U b]
    simp only [Nat.not_even_iff_odd.mpr hTO,Nat.not_even_iff_odd.mpr hUO,if_false,zero_mul]
    apply ((tendsto_const_nhds (x:=ρ^((oddEdges a T).card+(oddEdges b U).card))).mul ht0).congr'
    filter_upwards [hev] with n hn
    rw [he n hn]
    simp [hTO.add_odd hUO,hUO,pow_add]

theorem timeSite_injective (d : ℤ) : Function.Injective (timeSite d) := by
  intro a b he
  have h := congrArg (timeSite (-d)) he
  simpa [timeSite_add,timeSite_zero] using h

theorem shiftIndex_injective (d : ℤ) : Function.Injective (shiftIndex d) := by
  intro a b h
  exact Prod.ext (timeSite_injective d (congrArg Prod.fst h)) (congrArg Prod.snd h)

theorem layerIndex_shift (d : ℤ) (a : SpinIndex) : layerIndex (shiftIndex d a)=layerIndex a := by
  apply Prod.ext
  · funext i
    simp [layerIndex,shiftIndex,column,timeSite,Fin.succ_ne_zero]
  · rfl

theorem spinTimes_shift (d : ℤ) (S : Finset SpinIndex) (i : LayerIndex) :
    spinTimes (S.image (shiftIndex d)) i=(spinTimes S i).image (fun t=>t+d) :=
  spinTimes_image_generic S (shiftIndex d) id (fun t=>t+d) Function.injective_id
    (layerIndex_shift d) (fun a=>by simp [shiftIndex,timeSite]) i

theorem activeLayers_shift (d : ℤ) (S : Finset SpinIndex) :
    activeLayers (S.image (shiftIndex d))=activeLayers S := by
  simp [activeLayers,Finset.image_image,Function.comp_def,layerIndex_shift]

theorem spinMoment_shift (d : ℤ) (S : Finset SpinIndex) :
    spinMoment (S.image (shiftIndex d))=spinMoment S := by
  rw [spinMoment_factor _ _ Subset.rfl,activeLayers_shift,spinMoment_factor S _ Subset.rfl]
  exact Finset.prod_congr rfl fun i _=>by
    rw [spinTimes_shift,monomialMean_translate _ (layerRate_nonneg _) (layerRate_lt_one _).le]

theorem spinMoment_join_tendsto (S T : Finset SpinIndex) :
    Tendsto (fun n : ℕ=>spinMoment (S∪T.image (shiftIndex n))) atTop
      (𝓝 (spinMoment S*spinMoment T)) := by
  let I := activeLayers S∪activeLayers T
  have hI (n : ℕ) : activeLayers (S∪T.image (shiftIndex n))⊆I := by
    change (S∪T.image (shiftIndex n)).image layerIndex⊆_
    rw [Finset.image_union]
    change activeLayers S∪activeLayers (T.image (shiftIndex n))⊆_
    rw [activeLayers_shift]
  simp_rw [spinMoment_factor _ I (hI _),spinTimes_union,spinTimes_shift]
  rw [spinMoment_factor S I subset_union_left,spinMoment_factor T I subset_union_right,← Finset.prod_mul_distrib]
  exact tendsto_finset_prod _ (fun i _=>chainMoment_join_tendsto _ (layerRate_nonneg _) (layerRate_lt_one _) _ _)

theorem fieldMoment_shift (d : ℤ) (S : Finset SiteZ4) :
    hiddenMoment hiddenLaw field (S.image (timeSite d))=hiddenMoment hiddenLaw field S := by
  have hlim := fieldMoment_approx_tendsto (S.image (timeSite d))
  have he (n : ℕ) : hiddenMoment hiddenLaw (fieldApprox n) (S.image (timeSite d))=
      hiddenMoment hiddenLaw (fieldApprox n) S := by
    unfold hiddenMoment
    simp_rw [Finset.prod_image (f:=fun z=>fieldApprox n _ z) (timeSite_injective d).injOn,
      fieldApprox_expand _ _ _ _ (timeSite_injective d)]
    have hr (p : Seed) : (∏ z∈S,fieldApprox n p z)=
        ∑ f : LayerAssignment n S,assignmentWeight f*∏ a∈assignedSpins f,spinAt p a := by
      simpa using fieldApprox_expand n S p id Function.injective_id
    simp_rw [hr]
    rw [integral_finsetSum _ (fun f _=>(spin_product_integrable ((assignedSpins f).image (shiftIndex d))).const_mul _),
      integral_finsetSum _ (fun f _=>(spin_product_integrable (assignedSpins f)).const_mul _)]
    simp_rw [integral_const_mul,← spinMoment,spinMoment_shift]
  simp_rw [he] at hlim
  exact tendsto_nhds_unique hlim (fieldMoment_approx_tendsto S)

theorem eventually_disjoint_time (S T : Finset SiteZ4) :
    ∀ᶠ n : ℕ in atTop,Disjoint S (T.image (timeSite n)) := by
  let a := S.sup (fun z=> (z 0).natAbs)
  let b := T.sup (fun z=> (z 0).natAbs)
  filter_upwards [eventually_ge_atTop (a+b+1)] with n hn
  apply Finset.disjoint_left.mpr
  intro z hz ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  have h1 := Finset.le_sup (f:=fun z=>(z 0).natAbs) hz
  have h2 := Finset.le_sup (f:=fun z=>(z 0).natAbs) hw
  simp [timeSite] at h1
  dsimp [a,b] at hn
  omega

theorem fieldApprox_join_tendsto (l : ℕ) (S T : Finset SiteZ4) :
    Tendsto (fun n : ℕ=>hiddenMoment hiddenLaw (fieldApprox l) (S∪T.image (timeSite n))) atTop
      (𝓝 (hiddenMoment hiddenLaw (fieldApprox l) S*hiddenMoment hiddenLaw (fieldApprox l) T)) := by
  let C (n : ℕ) := ∑ f : LayerAssignment l S,∑ g : LayerAssignment l T,
    assignmentWeight f*assignmentWeight g*spinMoment (assignedSpins f∪(assignedSpins g).image (shiftIndex n))
  have hlim : Tendsto C atTop (𝓝 (∑ f : LayerAssignment l S,∑ g : LayerAssignment l T,
    assignmentWeight f*assignmentWeight g*(spinMoment (assignedSpins f)*spinMoment (assignedSpins g)))) :=
    tendsto_finset_sum _ (fun f _=>tendsto_finset_sum _ (fun g _=>tendsto_const_nhds.mul (spinMoment_join_tendsto _ _)))
  have hexpand (A : Finset SiteZ4) : hiddenMoment hiddenLaw (fieldApprox l) A=
      ∑ f : LayerAssignment l A,assignmentWeight f*spinMoment (assignedSpins f) := by
    unfold hiddenMoment
    have he (p : Seed) : (∏ z∈A,fieldApprox l p z)=
        ∑ f : LayerAssignment l A,assignmentWeight f*∏ a∈assignedSpins f,spinAt p a := by
      simpa using fieldApprox_expand l A p id Function.injective_id
    simp_rw [he]
    rw [integral_finsetSum _ (fun f _=>(spin_product_integrable (assignedSpins f)).const_mul _)]
    simp_rw [integral_const_mul,← spinMoment]
  have htarget : (∑ f : LayerAssignment l S,∑ g : LayerAssignment l T,
    assignmentWeight f*assignmentWeight g*(spinMoment (assignedSpins f)*spinMoment (assignedSpins g)))=
      hiddenMoment hiddenLaw (fieldApprox l) S*hiddenMoment hiddenLaw (fieldApprox l) T := by
    rw [hexpand S,hexpand T,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro g _
    ring
  rw [htarget] at hlim
  apply hlim.congr'
  filter_upwards [eventually_disjoint_time S T] with n hn
  unfold C hiddenMoment
  simp_rw [Finset.prod_union hn,Finset.prod_image (f:=fun z=>fieldApprox l _ z) (timeSite_injective n).injOn,
    fieldApprox_expand _ _ _ _ (timeSite_injective n)]
  have hLeft (p : Seed) : (∏ z∈S,fieldApprox l p z)=
      ∑ f : LayerAssignment l S,assignmentWeight f*∏ a∈assignedSpins f,spinAt p a := by
    simpa using fieldApprox_expand l S p id Function.injective_id
  simp_rw [hLeft,Finset.sum_mul,Finset.mul_sum]
  have hd (f : LayerAssignment l S) (g : LayerAssignment l T) :
      Disjoint (assignedSpins f) ((assignedSpins g).image (shiftIndex n)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb,he⟩ := mem_image.mp hb
    obtain ⟨w,_,rfl⟩ := mem_image.mp hb
    exact Finset.disjoint_left.mp hn z.property (mem_image.mpr ⟨w,w.property,congrArg Prod.fst he⟩)
  have he (p : Seed) (f : LayerAssignment l S) (g : LayerAssignment l T) :
    (assignmentWeight f*∏ a∈assignedSpins f,spinAt p a)*
      (assignmentWeight g*∏ a∈(assignedSpins g).image (shiftIndex n),spinAt p a)=
        (assignmentWeight f*assignmentWeight g)*∏ a∈(assignedSpins f∪(assignedSpins g).image (shiftIndex n)),spinAt p a := by
    rw [Finset.prod_union (hd f g)]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun f _=>integrable_finsetSum _ (fun g _=>
    (spin_product_integrable (assignedSpins f∪(assignedSpins g).image (shiftIndex n))).const_mul _))]
  simp_rw [integral_finsetSum _ (fun g _=>(spin_product_integrable
    (assignedSpins _∪(assignedSpins g).image (shiftIndex n))).const_mul _),integral_const_mul]
  rfl

theorem abs_hiddenMoment_le_one (ξ : Seed→SiteZ4→ℝ)
    (hξ : ∀ z,Measurable (fun p=>ξ p z)) (hb : ∀ p z,|ξ p z|≤1) (S : Finset SiteZ4) :
    |hiddenMoment hiddenLaw ξ S|≤1 := by
  rw [hiddenMoment,← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ:=hiddenLaw)
    (f:=fun p=>∏ z∈S,ξ p z) (C:=1)
    (Eventually.of_forall fun p=>by
      rw [Real.norm_eq_abs,Finset.abs_prod]
      calc
        _≤∏ _z∈S,(1:ℝ) := Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun z _=>hb p z)
        _=1 := by simp)

theorem fieldMoment_join_tendsto (S T : Finset SiteZ4) :
    Tendsto (fun n : ℕ=>hiddenMoment hiddenLaw field (S∪T.image (timeSite n))) atTop
      (𝓝 (hiddenMoment hiddenLaw field S*hiddenMoment hiddenLaw field T)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := S.card+T.card
  have hc : 0≤C := by positivity
  have ht : Tendsto (fun l=>C*tailWeight l) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul tailWeight_tendsto_zero
  obtain ⟨l,hl⟩ := (ht.eventually (gt_mem_nhds (show 0<ε/3 by positivity))).exists
  filter_upwards [(Metric.tendsto_nhds.mp (fieldApprox_join_tendsto l S T)) (ε/3) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  let U := S∪T.image (timeSite n)
  have hcard : (U.card:ℝ)≤C := by
    exact_mod_cast (Finset.card_union_le S (T.image (timeSite n))).trans
      (Nat.add_le_add_left Finset.card_image_le _)
  have h1 := (fieldMoment_approx_error l U).trans (mul_le_mul_of_nonneg_right hcard (tailWeight_nonneg _))
  have hS := fieldMoment_approx_error l S
  have hT := fieldMoment_approx_error l T
  have h2 : |hiddenMoment hiddenLaw (fieldApprox l) S*hiddenMoment hiddenLaw (fieldApprox l) T-
      hiddenMoment hiddenLaw field S*hiddenMoment hiddenLaw field T|≤C*tailWeight l := by
    rw [show hiddenMoment hiddenLaw (fieldApprox l) S*hiddenMoment hiddenLaw (fieldApprox l) T-
      hiddenMoment hiddenLaw field S*hiddenMoment hiddenLaw field T=
      hiddenMoment hiddenLaw (fieldApprox l) S*(hiddenMoment hiddenLaw (fieldApprox l) T-hiddenMoment hiddenLaw field T)+
      (hiddenMoment hiddenLaw (fieldApprox l) S-hiddenMoment hiddenLaw field S)*hiddenMoment hiddenLaw field T by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_sub_comm (hiddenMoment hiddenLaw (fieldApprox l) T),
      abs_sub_comm (hiddenMoment hiddenLaw (fieldApprox l) S)]
    have h3 := mul_le_mul (abs_hiddenMoment_le_one _ (fieldApprox_measurable l) (fieldApprox_bound l) S)
      hT (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    have h4 := mul_le_mul hS (abs_hiddenMoment_le_one _ field_measurable field_bound T)
      (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (tailWeight_nonneg _))
    dsimp [C]
    linarith
  have h3 := abs_sub_le (hiddenMoment hiddenLaw field U)
    (hiddenMoment hiddenLaw (fieldApprox l) U) (hiddenMoment hiddenLaw field S*hiddenMoment hiddenLaw field T)
  have h4 := abs_sub_le (hiddenMoment hiddenLaw (fieldApprox l) U)
    (hiddenMoment hiddenLaw (fieldApprox l) S*hiddenMoment hiddenLaw (fieldApprox l) T)
    (hiddenMoment hiddenLaw field S*hiddenMoment hiddenLaw field T)
  change |hiddenMoment hiddenLaw field U-_|<ε
  linarith

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
