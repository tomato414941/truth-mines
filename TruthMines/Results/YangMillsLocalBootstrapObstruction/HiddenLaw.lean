/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.HiddenChain
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! An actual two-sided stationary spin chain, constructed from a uniform
spin at time zero and independent biased increments on all integer edges.
The moment formula below is obtained by re-rooting at an arbitrary time. -/

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden

open MeasureTheory Finset Filter
open scoped ENNReal BigOperators

noncomputable section

def spinPMF (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) : PMF Spin :=
  PMF.ofFintype (fun s => ENNReal.ofReal (incrementWeight ρ s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => incrementWeight_nonneg hρ0 hρ1 s),
      sum_incrementWeight]
    simp)

def spinLaw (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) : Measure Spin :=
  (spinPMF ρ hρ0 hρ1).toMeasure

instance (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) : IsProbabilityMeasure (spinLaw ρ hρ0 hρ1) :=
  inferInstanceAs (IsProbabilityMeasure (spinPMF ρ hρ0 hρ1).toMeasure)

theorem integral_spinLaw (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (f : Spin→ℝ) :
    ∫ s, f s ∂spinLaw ρ hρ0 hρ1 = ∑ s,incrementWeight ρ s*f s := by
  rw [spinLaw,PMF.integral_eq_sum]
  simp [spinPMF,ENNReal.toReal_ofReal,incrementWeight_nonneg hρ0 hρ1,smul_eq_mul]

abbrev uniformSpin : Measure Spin := spinLaw 0 (by norm_num) (by norm_num)

def incrementLaw (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) : Measure (ℤ→Spin) :=
  Measure.infinitePi (fun _ : ℤ => spinLaw ρ hρ0 hρ1)

instance (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) : IsProbabilityMeasure (incrementLaw ρ hρ0 hρ1) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℤ => spinLaw ρ hρ0 hρ1)))

abbrev ChainSeed := Spin × (ℤ→Spin)

def chainLaw (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) : Measure ChainSeed :=
  uniformSpin.prod (incrementLaw ρ hρ0 hρ1)

instance (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) : IsProbabilityMeasure (chainLaw ρ hρ0 hρ1) :=
  inferInstanceAs (IsProbabilityMeasure (uniformSpin.prod (incrementLaw ρ hρ0 hρ1)))

def offset (Y : ℤ→Spin) (t : ℤ) : Spin :=
  if 0≤t then ∑ i ∈ Ico 0 t, Y i else -(∑ i ∈ Ico t 0,Y i)

private theorem sum_edge_add (Y : ℤ→Spin) {a b c : ℤ} (hab : a≤b) (hbc : b≤c) :
    (∑ i ∈ Ico a b,Y i)+(∑ i ∈ Ico b c,Y i)=∑ i ∈ Ico a c,Y i := by
  rw [← Finset.sum_union (Ico_disjoint_Ico_consecutive a b c),
    Ico_union_Ico_eq_Ico hab hbc]

theorem offset_sub_of_le (Y : ℤ→Spin) {a b : ℤ} (hab : a≤b) :
    offset Y b-offset Y a=∑ i ∈ Ico a b,Y i := by
  by_cases ha : 0≤a
  · rw [offset,offset,if_pos (ha.trans hab),if_pos ha,← sum_edge_add Y ha hab]
    abel
  · by_cases hb : 0≤b
    · rw [offset,offset,if_pos hb,if_neg ha,← sum_edge_add Y (by omega : a≤0) hb]
      abel
    · rw [offset,offset,if_neg hb,if_neg ha,← sum_edge_add Y hab (by omega : b≤0)]
      abel

def pathSpin (p : ChainSeed) (t : ℤ) : Spin := p.1+offset p.2 t

def edgeInterval (a t : ℤ) : Finset ℤ := Ico (min a t) (max a t)

theorem pathSign_reroot (p : ChainSeed) (a t : ℤ) :
    sign (pathSpin p t)=sign (pathSpin p a)*
      ∏ i ∈ edgeInterval a t, sign (p.2 i) := by
  have hprod (S : Finset ℤ) : sign (∑ i ∈ S,p.2 i)=∏ i ∈ S,sign (p.2 i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [sum_insert hi,prod_insert hi,sign_add,ih]
  by_cases h : a≤t
  · rw [edgeInterval,min_eq_left h,max_eq_right h,← hprod,← offset_sub_of_le p.2 h,
      ← sign_add]
    congr 1
    unfold pathSpin
    abel
  · have h' : t≤a := by omega
    rw [edgeInterval,min_eq_right h',max_eq_left h',← hprod,← offset_sub_of_le p.2 h',
      ← sign_neg (offset p.2 a-offset p.2 t),← sign_add]
    congr 1
    unfold pathSpin
    abel

theorem measurable_pathSpin (t : ℤ) : Measurable (fun p : ChainSeed => pathSpin p t) := by
  unfold pathSpin offset
  split <;> fun_prop

def chainMonomial (T : Finset ℤ) (p : ChainSeed) : ℝ := ∏ t ∈ T,sign (pathSpin p t)

theorem measurable_chainMonomial (T : Finset ℤ) : Measurable (chainMonomial T) := by
  unfold chainMonomial
  exact Finset.measurable_prod _ (fun t _ =>
    (Measurable.of_discrete (f := sign)).comp (measurable_pathSpin t))

theorem abs_chainMonomial (T : Finset ℤ) (p : ChainSeed) :
    |chainMonomial T p|=1 := by
  simp [chainMonomial,Finset.abs_prod,abs_sign]

def edgeSupport (a : ℤ) (T : Finset ℤ) : Finset ℤ :=
  T.biUnion (edgeInterval a)

def edgeCount (a : ℤ) (T : Finset ℤ) (i : ℤ) : ℕ :=
  (T.filter (fun t => i ∈ edgeInterval a t)).card

def oddEdges (a : ℤ) (T : Finset ℤ) : Finset ℤ :=
  (edgeSupport a T).filter (fun i => Odd (edgeCount a T i))

theorem pathSign_pow (s : Spin) (n : ℕ) :
    sign s^n=if Even n then 1 else sign s := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · have he : Even n := ⟨k,hk⟩
    rw [if_pos he,hk, pow_add,← mul_pow,sign_sq,one_pow]
  · have hn : Odd n := ⟨k,hk⟩
    rw [if_neg (Nat.not_even_iff_odd.mpr hn),hk,pow_succ,pow_mul]
    simp [pow_two,sign_sq]

theorem chainMonomial_reroot (a : ℤ) (T : Finset ℤ) (p : ChainSeed) :
    chainMonomial T p=sign (pathSpin p a)^T.card*
      ∏ i ∈ oddEdges a T,sign (p.2 i) := by
  classical
  unfold chainMonomial
  rw [Finset.prod_congr rfl (fun t _ => pathSign_reroot p a t),prod_mul_distrib,prod_const]
  congr 1
  let S := edgeSupport a T
  have hsub (t : ℤ) (ht : t∈T) : edgeInterval a t ⊆ S :=
    fun i hi => mem_biUnion.mpr ⟨t,ht,hi⟩
  have hp (t : ℤ) (ht : t∈T) :
      (∏ i ∈ edgeInterval a t,sign (p.2 i))=
        ∏ i ∈ S, if i∈edgeInterval a t then sign (p.2 i) else 1 := by
    rw [← prod_filter]
    congr 1
    ext i
    simp only [mem_filter]
    exact ⟨fun hi=>⟨hsub t ht hi,hi⟩, And.right⟩
  rw [Finset.prod_congr rfl hp,Finset.prod_comm]
  have hq (i : ℤ) (_ : i∈S) :
      (∏ t ∈ T,if i∈edgeInterval a t then sign (p.2 i) else 1)=
        if Odd (edgeCount a T i) then sign (p.2 i) else 1 := by
    rw [← prod_filter,prod_const,← edgeCount,pathSign_pow]
    by_cases ho : Odd (edgeCount a T i)
    · simp only [if_pos ho,if_neg (Nat.not_even_iff_odd.mpr ho)]
    · simp only [if_neg ho,if_pos (Nat.not_odd_iff_even.mp ho)]
  rw [Finset.prod_congr rfl hq,← prod_filter]
  rfl

theorem integral_increment_product (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (S : Finset ℤ) :
    ∫ Y, ∏ i ∈ S, sign (Y i) ∂incrementLaw ρ hρ0 hρ1=ρ^S.card := by
  unfold incrementLaw
  rw [show (fun Y : ℤ→Spin => ∏ i ∈ S,sign (Y i))=
      (fun Y => ∏ i : S,sign ((S.restrict Y) i)) by
        funext Y
        exact (Finset.prod_coe_sort S (fun i => sign (Y i))).symm]
  let f : (S → Spin)→ℝ := fun Y=>∏ i,sign (Y i)
  change ∫ Y,f (S.restrict Y) ∂Measure.infinitePi (fun _ : ℤ => spinLaw ρ hρ0 hρ1)=_
  have hm : Measurable f := by
    unfold f
    exact Finset.measurable_prod _ (fun i _ =>
      (Measurable.of_discrete (f := sign)).comp (measurable_pi_apply i))
  rw [integral_restrict_infinitePi (μ := fun _ : ℤ => spinLaw ρ hρ0 hρ1) (s := S) (f := f) hm.aestronglyMeasurable]
  unfold f
  rw [integral_fintype_prod_eq_prod]
  simp [integral_spinLaw,sum_incrementWeight_sign]

theorem uniformShiftMoment (s : Spin) (n : ℕ) :
    ∫ t, sign (t+s)^n ∂uniformSpin= if Even n then 1 else 0 := by
  rw [integral_spinLaw]
  simp_rw [incrementWeight,zero_mul,add_zero]
  have hshift : (∑ t : Spin,(1/2:ℝ)*sign (t+s)^n)=∑ t : Spin,(1/2:ℝ)*sign t^n :=
    Equiv.sum_comp (Equiv.addRight s) (fun t : Spin => (1/2:ℝ)*sign t^n)
  rw [hshift]
  simp_rw [pathSign_pow]
  split_ifs with h
  · norm_num
  · rw [← Finset.mul_sum,sum_sign,mul_zero]

theorem chainMoment (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1)
    (a : ℤ) (T : Finset ℤ) :
    ∫ p,chainMonomial T p ∂chainLaw ρ hρ0 hρ1=
      if Even T.card then ρ^(oddEdges a T).card else 0 := by
  have hInt : Integrable (chainMonomial T) (chainLaw ρ hρ0 hρ1) :=
    Integrable.of_bound (measurable_chainMonomial T).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using
        (abs_chainMonomial T p).le)
  rw [chainLaw,integral_prod_symm _ hInt]
  simp_rw [chainMonomial_reroot a T]
  simp_rw [integral_mul_const,show ∀ (Y : ℤ→Spin) s, pathSpin (s,Y) a=s+offset Y a
    from fun _ _ => rfl,uniformShiftMoment]
  split_ifs with h
  · simpa [integral_increment_product] using
      integral_increment_product ρ hρ0 hρ1 (oddEdges a T)
  · simp

end

end TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
