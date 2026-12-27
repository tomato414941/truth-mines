/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.ChainSymmetry
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.AlgebraicTail
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.Perturbation
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden

open MeasureTheory Finset Filter
open scoped Topology BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

set_option maxRecDepth 4096
noncomputable section

abbrev Column := Fin 3→ℤ
abbrev LayerIndex := Column × ℕ
abbrev Seed := LayerIndex→ChainSeed
abbrev SpinIndex := SiteZ4 × ℕ

def column (z : SiteZ4) : Column := fun i=>z i.succ

def layerIndex (a : SpinIndex) : LayerIndex := (column a.1,a.2)

def hiddenLaw : Measure Seed := Measure.infinitePi (fun i : LayerIndex =>
  chainLaw (layerRate i.2) (layerRate_nonneg i.2) (layerRate_lt_one i.2).le)

instance : IsProbabilityMeasure hiddenLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun i : LayerIndex =>
    chainLaw (layerRate i.2) (layerRate_nonneg i.2) (layerRate_lt_one i.2).le)))

def spinAt (p : Seed) (a : SpinIndex) : ℝ :=
  sign (pathSpin (p (layerIndex a)) (a.1 0))

theorem measurable_spinAt (a : SpinIndex) : Measurable (fun p : Seed=>spinAt p a) :=
  (Measurable.of_discrete (f:=sign)).comp
    ((measurable_pathSpin (a.1 0)).comp (measurable_pi_apply _))

@[simp] theorem abs_spinAt (p : Seed) (a : SpinIndex) : |spinAt p a|=1 := abs_sign _

def hiddenTerm (p : Seed) (z : SiteZ4) (k : ℕ) : ℝ :=
  dyadicWeight k*spinAt p (z,k)

theorem summable_hiddenTerm (p : Seed) (z : SiteZ4) : Summable (hiddenTerm p z) := by
  apply Summable.of_norm_bounded summable_dyadicWeight
  intro k
  simp [hiddenTerm,Real.norm_eq_abs,abs_mul,abs_of_pos (dyadicWeight_pos k)]

def field (p : Seed) (z : SiteZ4) : ℝ := ∑' k,hiddenTerm p z k

def fieldApprox (n : ℕ) (p : Seed) (z : SiteZ4) : ℝ := ∑ k∈range n,hiddenTerm p z k

theorem field_measurable (z : SiteZ4) : Measurable (fun p : Seed => field p z) := by
  unfold field hiddenTerm
  exact Measurable.tsum (fun k=>measurable_const.mul (measurable_spinAt (z,k)))

theorem fieldApprox_measurable (n : ℕ) (z : SiteZ4) :
    Measurable (fun p : Seed=>fieldApprox n p z) := by
  unfold fieldApprox hiddenTerm
  exact Finset.measurable_sum _ (fun k _=>measurable_const.mul (measurable_spinAt (z,k)))

theorem field_bound (p : Seed) (z : SiteZ4) : |field p z|≤1 := by
  rw [← Real.norm_eq_abs,field,← tsum_dyadicWeight]
  apply norm_tsum_le_tsum_norm (summable_hiddenTerm p z).norm
    |>.trans
  apply Summable.tsum_le_tsum _ (summable_hiddenTerm p z).norm summable_dyadicWeight
  intro k
  simp [hiddenTerm,Real.norm_eq_abs,abs_mul,abs_of_pos (dyadicWeight_pos k)]

theorem fieldApprox_bound (n : ℕ) (p : Seed) (z : SiteZ4) : |fieldApprox n p z|≤1 := by
  unfold fieldApprox
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [hiddenTerm,abs_mul,abs_spinAt,mul_one,abs_of_pos (dyadicWeight_pos _)]
  rw [← tsum_dyadicWeight]
  exact summable_dyadicWeight.sum_le_tsum _ (fun k _=>(dyadicWeight_pos k).le)

theorem fieldApprox_tendsto (p : Seed) (z : SiteZ4) :
    Tendsto (fun n => fieldApprox n p z) atTop (𝓝 (field p z)) :=
  (summable_hiddenTerm p z).hasSum.tendsto_sum_nat

theorem fieldApprox_error (n : ℕ) (p : Seed) (z : SiteZ4) :
    |field p z-fieldApprox n p z|≤ ∑' k,dyadicWeight (k+n) := by
  have h := (summable_hiddenTerm p z).sum_add_tsum_nat_add n
  unfold field fieldApprox
  rw [← h]
  simp only [add_sub_cancel_left]
  have hs : Summable (fun k=>hiddenTerm p z (k+n)) :=
    (summable_nat_add_iff n).mpr (summable_hiddenTerm p z)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  exact Summable.tsum_le_tsum (fun k=>by
    simp [hiddenTerm,Real.norm_eq_abs,abs_mul,abs_of_pos (dyadicWeight_pos _)]) hs.norm
    ((summable_nat_add_iff n).mpr summable_dyadicWeight)

def spinTimes (S : Finset SpinIndex) (i : LayerIndex) : Finset ℤ :=
  (S.filter (fun a=>layerIndex a=i)).image (fun a=>a.1 0)

def activeLayers (S : Finset SpinIndex) : Finset LayerIndex := S.image layerIndex

theorem spinIndex_injective_in_fiber {a b : SpinIndex} (hi : layerIndex a=layerIndex b)
    (ht : a.1 0=b.1 0) : a=b := by
  apply Prod.ext
  · funext j
    refine Fin.cases ?_ (fun k=>?_) j
    · exact ht
    · exact congrFun (congrArg Prod.fst hi) k
  · exact congrArg (fun i : LayerIndex=>i.2) hi

theorem spinTimes_empty_of_notMem {S : Finset SpinIndex} {i : LayerIndex} (hi : i∉activeLayers S) :
    spinTimes S i=∅ := by
  apply Finset.image_eq_empty.mpr
  apply filter_eq_empty_iff.mpr
  intro a ha he
  exact hi (Finset.mem_image.mpr ⟨a,ha,he⟩)

theorem spin_fiber_product (p : Seed) (S : Finset SpinIndex) (i : LayerIndex) :
    (∏ a∈S.filter (fun a=>layerIndex a=i),spinAt p a)=chainMonomial (spinTimes S i) (p i) := by
  classical
  unfold chainMonomial spinTimes
  rw [prod_image]
  · apply Finset.prod_congr rfl
    intro a ha
    unfold spinAt
    rw [(mem_filter.mp ha).2]
  · intro a ha b hb he
    exact spinIndex_injective_in_fiber ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

theorem spin_product_factor (p : Seed) (S : Finset SpinIndex) (I : Finset LayerIndex)
    (hI : activeLayers S⊆I) :
    (∏ a∈S,spinAt p a)=∏ i∈I,chainMonomial (spinTimes S i) (p i) := by
  classical
  have hf : (∏ i∈I,∏ a∈S.filter (fun a=>layerIndex a=i),spinAt p a)=∏ a∈S,spinAt p a :=
    Finset.prod_fiberwise_of_maps_to (fun a ha=>hI (mem_image.mpr ⟨a,ha,rfl⟩)) _
  rw [← hf]
  exact Finset.prod_congr rfl fun i _=>spin_fiber_product p S i

theorem integral_spin_product (S : Finset SpinIndex) (I : Finset LayerIndex)
    (hI : activeLayers S⊆I) :
    ∫ p,∏ a∈S,spinAt p a ∂hiddenLaw=
      ∏ i∈I,monomialMean (layerRate i.2) (spinTimes S i) := by
  classical
  simp_rw [spin_product_factor _ S I hI]
  unfold hiddenLaw
  let f : (I→ChainSeed)→ℝ := fun q=>∏ i:I,chainMonomial (spinTimes S i) (q i)
  have hf (p : Seed) : (∏ i∈I,chainMonomial (spinTimes S i) (p i))=f (I.restrict p) := by
    exact (Finset.prod_coe_sort I (fun i=>chainMonomial (spinTimes S i) (p i))).symm
  simp_rw [hf]
  have hm : Measurable f := by
    unfold f
    exact Finset.measurable_prod _ (fun i _=>
      (measurable_chainMonomial _).comp (measurable_pi_apply i))
  rw [integral_restrict_infinitePi (μ:=fun i : LayerIndex=>
    chainLaw (layerRate i.2) (layerRate_nonneg i.2) (layerRate_lt_one i.2).le) hm.aestronglyMeasurable]
  unfold f
  rw [integral_fintype_prod_eq_prod]
  simp_rw [chainMoment _ (layerRate_nonneg _) (layerRate_lt_one _).le 0]
  unfold monomialMean
  exact Finset.prod_coe_sort I (fun i : LayerIndex=>if Even (spinTimes S i).card then (layerRate i.2)^(oddEdges 0 (spinTimes S i)).card else 0)

theorem spinMoment_singleton (a : SpinIndex) :
    ∫ p,spinAt p a ∂hiddenLaw=0 := by
  have h := integral_spin_product {a} {layerIndex a} (by simp [activeLayers])
  simpa [spinTimes,monomialMean,Finset.filter_singleton] using h

theorem spinMoment_pair_different {a b : SpinIndex} (hab : layerIndex a≠layerIndex b) :
    ∫ p,spinAt p a*spinAt p b ∂hiddenLaw=0 := by
  classical
  have hn : a≠b := fun h=>hab (congrArg layerIndex h)
  have h := integral_spin_product {a,b} {layerIndex a,layerIndex b} (by simp [activeLayers])
  simpa [spinTimes,monomialMean,Finset.filter_insert,Finset.filter_singleton,hab,Ne.symm hab,hn,Ne.symm hn] using h

theorem spinMoment_pair_same {a b : SpinIndex} (hi : layerIndex a=layerIndex b)
    (ht : a.1 0<b.1 0) :
    ∫ p,spinAt p a*spinAt p b ∂hiddenLaw=(layerRate a.2)^((b.1 0-a.1 0).toNat) := by
  classical
  have hn : a≠b := fun h=>lt_irrefl _ (h ▸ ht)
  have h := integral_spin_product {a,b} {layerIndex a} (by simp [activeLayers,hi])
  have he : spinTimes {a,b} (layerIndex a)={a.1 0,b.1 0} := by
    simp [spinTimes,Finset.filter_insert,Finset.filter_singleton,hi]
  have hodd : oddEdges (a.1 0) ({a.1 0,b.1 0}:Finset ℤ)=Ico (a.1 0) (b.1 0) := by
    ext i
    rw [mem_oddEdges]
    unfold edgeCount
    simp only [Finset.filter_insert,mem_edgeInterval]
    have hnone : ¬ ((a.1 0 ≤ i ∧ i<a.1 0) ∨ (a.1 0 ≤ i ∧ i<a.1 0)) := by omega
    simp only [hnone,if_false,Finset.filter_singleton]
    split_ifs with h'
    · simp [Finset.mem_Ico]; omega
    · simp [Finset.mem_Ico]; omega
  rw [Finset.prod_singleton,he,monomialMean_at _ (layerRate_nonneg _) (layerRate_lt_one _).le _ (a.1 0),hodd] at h
  have hc : ({a.1 0,b.1 0}:Finset ℤ).card=2 := by simp [ne_of_lt ht]
  rw [hc] at h
  simp only [even_two,if_true,Int.card_Ico] at h
  simpa [hn,layerIndex] using h

theorem fieldApprox_mean_zero (n : ℕ) (z : SiteZ4) :
    ∫ p,fieldApprox n p z ∂hiddenLaw=0 := by
  unfold fieldApprox hiddenTerm
  rw [integral_finsetSum _ (fun k _=>
    (Integrable.of_bound (measurable_spinAt (z,k)).aestronglyMeasurable 1
      (Eventually.of_forall fun p=>by simp [Real.norm_eq_abs])).const_mul _)]
  simp_rw [integral_const_mul,spinMoment_singleton,mul_zero]
  simp

theorem field_mean_zero (z : SiteZ4) : ∫ p,field p z ∂hiddenLaw=0 := by
  have hlim := tendsto_integral_of_dominated_convergence (bound:=fun _ : Seed=>(1:ℝ))
    (fun n=>(fieldApprox_measurable n z).aestronglyMeasurable)
    (integrable_const (μ:=hiddenLaw) (1:ℝ))
    (fun n=>Eventually.of_forall fun p=>by simpa [Real.norm_eq_abs] using fieldApprox_bound n p z)
    (Eventually.of_forall fun p=>fieldApprox_tendsto p z)
  simp_rw [fieldApprox_mean_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
