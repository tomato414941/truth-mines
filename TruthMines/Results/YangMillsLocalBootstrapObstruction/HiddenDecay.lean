/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.HiddenField
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden

open MeasureTheory Finset Filter
open scoped Topology BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
set_option maxRecDepth 4096
noncomputable section

private theorem integrable_spinAt (a : SpinIndex) :
    Integrable (fun p=>spinAt p a) hiddenLaw :=
  Integrable.of_bound (measurable_spinAt a).aestronglyMeasurable 1
    (Eventually.of_forall fun p=>by simp [Real.norm_eq_abs])

private theorem integrable_spinAt_mul (a b : SpinIndex) :
    Integrable (fun p=>spinAt p a*spinAt p b) hiddenLaw :=
  Integrable.of_bound ((measurable_spinAt a).mul (measurable_spinAt b)).aestronglyMeasurable 1
    (Eventually.of_forall fun p=>by simp [Real.norm_eq_abs,abs_mul])

theorem fieldApprox_pair (n : ℕ) (z w : SiteZ4) (hcol : column z=column w)
    (ht : z 0<w 0) :
    ∫ p,fieldApprox n p z*fieldApprox n p w ∂hiddenLaw=
      ∑ k∈range n,tailTerm ((w 0-z 0).toNat) k := by
  unfold fieldApprox hiddenTerm
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  have hI (k l : ℕ) : Integrable (fun p=>dyadicWeight k*spinAt p (z,k)*
      (dyadicWeight l*spinAt p (w,l))) hiddenLaw := by
    convert (integrable_spinAt_mul (z,k) (w,l)).const_mul (dyadicWeight k*dyadicWeight l) using 1
    funext p; ring
  rw [integral_finsetSum _ (fun k _=>integrable_finsetSum _ (fun l _=>hI k l))]
  simp_rw [integral_finsetSum _ (fun l _=>hI _ l)]
  have he (k l : ℕ) : (∫ p,dyadicWeight k*spinAt p (z,k)*(dyadicWeight l*spinAt p (w,l)) ∂hiddenLaw)=
      if k=l then tailTerm ((w 0-z 0).toNat) k else 0 := by
    rw [show (fun p=>dyadicWeight k*spinAt p (z,k)*(dyadicWeight l*spinAt p (w,l)))=
      (fun p=>(dyadicWeight k*dyadicWeight l)*(spinAt p (z,k)*spinAt p (w,l))) by funext p; ring,
      integral_const_mul]
    by_cases h : k=l
    · subst l
      rw [if_pos rfl,spinMoment_pair_same (a:=(z,k)) (b:=(w,k)) (by simp [layerIndex,hcol]) ht]
      unfold tailTerm
      ring
    · rw [if_neg h,spinMoment_pair_different (a:=(z,k)) (b:=(w,l)) (fun he=>h (congrArg (fun i : LayerIndex=>i.2) he)),mul_zero]
  simp_rw [he]
  exact Finset.sum_congr rfl (fun i hi=>by simp [Finset.sum_ite_eq',hi])

theorem field_pair (z w : SiteZ4) (hcol : column z=column w) (ht : z 0<w 0) :
    ∫ p,field p z*field p w ∂hiddenLaw=
      ∑' k,tailTerm ((w 0-z 0).toNat) k := by
  have hlim := tendsto_integral_of_dominated_convergence (μ:=hiddenLaw) (bound:=fun _ : Seed=>(1:ℝ))
    (fun n=>((fieldApprox_measurable n z).mul (fieldApprox_measurable n w)).aestronglyMeasurable)
    (integrable_const (1:ℝ))
    (fun n=>Eventually.of_forall fun p=>by
      change ‖fieldApprox n p z*fieldApprox n p w‖≤1
      rw [Real.norm_eq_abs,abs_mul]
      simpa using mul_le_mul (fieldApprox_bound n p z) (fieldApprox_bound n p w)
        (abs_nonneg _) (by norm_num : (0:ℝ)≤1))
    (Eventually.of_forall fun p=>(fieldApprox_tendsto p z).mul (fieldApprox_tendsto p w))
  change Tendsto (fun n=>∫ p,fieldApprox n p z*fieldApprox n p w ∂hiddenLaw) atTop
    (𝓝 (∫ p,field p z*field p w ∂hiddenLaw)) at hlim
  simp_rw [fieldApprox_pair _ z w hcol ht] at hlim
  exact tendsto_nhds_unique hlim (summable_tailTerm _).hasSum.tendsto_sum_nat

theorem hiddenMoment_pair_bounds (z w : SiteZ4) (hcol : column z=column w) (ht : z 0<w 0) :
    let m := (w 0-z 0).toNat
    let d := ((m:ℝ)+1)*((m:ℝ)+2)
    (2/3:ℝ)/d≤hiddenMoment hiddenLaw field {z,w} ∧
      hiddenMoment hiddenLaw field {z,w}≤(8/3:ℝ)/d := by
  have hn : z≠w := fun h=>lt_irrefl _ (h ▸ ht)
  have hne : z∉({w}:Finset SiteZ4) := by simpa using hn
  simp only [hiddenMoment,Finset.prod_insert hne,Finset.prod_singleton]
  rw [field_pair z w hcol ht]
  exact ⟨dyadicTail_lower _,dyadicTail_upper _⟩

theorem prod_sub_le_card_mul {ι : Type*} (S : Finset ι) (f g : ι→ℝ) (ε : ℝ)
    (he : 0≤ε) (hf : ∀ i∈S,|f i|≤1) (hg : ∀ i∈S,|g i|≤1)
    (hfg : ∀ i∈S,|f i-g i|≤ε) :
    |(∏ i∈S,f i)-(∏ i∈S,g i)|≤S.card*ε := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [he]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hgi := hg i (Finset.mem_insert_self _ _)
    have hI := ih (fun j hj=>hf _ (Finset.mem_insert_of_mem hj))
      (fun j hj=>hg _ (Finset.mem_insert_of_mem hj)) (fun j hj=>hfg _ (Finset.mem_insert_of_mem hj))
    have hprod : |∏ j∈S,g j|≤1 := by
      rw [Finset.abs_prod]
      calc
        _≤∏ _j∈S,(1:ℝ) := Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun j hj=>hg _ (Finset.mem_insert_of_mem hj))
        _=1 := by simp
    have hsplit : f i*(∏ j∈S,f j)-g i*(∏ j∈S,g j)=
      f i*((∏ j∈S,f j)-(∏ j∈S,g j))+(f i-g i)*(∏ j∈S,g j) := by ring
    rw [hsplit]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul hfi hI (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    have h2 := mul_le_mul (hfg i (Finset.mem_insert_self _ _)) hprod (abs_nonneg _) he
    linarith

def tailWeight (n : ℕ) : ℝ := ∑' k,dyadicWeight (k+n)

theorem tailWeight_nonneg (n : ℕ) : 0≤tailWeight n :=
  tsum_nonneg fun k=>(dyadicWeight_pos _).le

theorem tailWeight_tendsto_zero : Tendsto tailWeight atTop (𝓝 0) := by
  have h (n : ℕ) : tailWeight n=1-∑ k∈range n,dyadicWeight k := by
    have h := summable_dyadicWeight.sum_add_tsum_nat_add n
    rw [tsum_dyadicWeight] at h
    unfold tailWeight
    linarith
  change Tendsto (fun n=>tailWeight n) atTop (𝓝 0)
  simp_rw [h]
  simpa [tsum_dyadicWeight] using (tendsto_const_nhds (x:=(1:ℝ))).sub
    summable_dyadicWeight.hasSum.tendsto_sum_nat

theorem fieldMoment_approx_error (n : ℕ) (S : Finset SiteZ4) :
    |hiddenMoment hiddenLaw field S-hiddenMoment hiddenLaw (fieldApprox n) S|≤S.card*tailWeight n := by
  have h (p : Seed) := prod_sub_le_card_mul S (field p) (fieldApprox n p) (tailWeight n)
    (tailWeight_nonneg n) (fun z _=>field_bound p z) (fun z _=>fieldApprox_bound n p z)
    (fun z _=>fieldApprox_error n p z)
  unfold hiddenMoment
  rw [← integral_sub
    (integrable_hiddenProduct hiddenLaw field field_measurable field_bound S)
    (integrable_hiddenProduct hiddenLaw (fieldApprox n) (fieldApprox_measurable n) (fieldApprox_bound n) S),
    ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ:=hiddenLaw)
    (f:=fun p=> (∏ z∈S,field p z)-(∏ z∈S,fieldApprox n p z)) (C:=S.card*tailWeight n)
    (Eventually.of_forall fun p=>by simpa [Real.norm_eq_abs] using h p)

theorem fieldMoment_approx_tendsto (S : Finset SiteZ4) :
    Tendsto (fun n=>hiddenMoment hiddenLaw (fieldApprox n) S) atTop (𝓝 (hiddenMoment hiddenLaw field S)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _=>dist_nonneg) (fun n=>?_ )
    (by simpa using (tendsto_const_nhds (x:=(S.card:ℝ))).mul tailWeight_tendsto_zero)
  rw [Real.dist_eq,abs_sub_comm]
  exact fieldMoment_approx_error n S

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
