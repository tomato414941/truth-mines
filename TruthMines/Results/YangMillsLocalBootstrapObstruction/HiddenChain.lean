/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Two-state path increments for the stationary hidden Markov chains.
The nearest-neighbor transition has a nonnegative rank-one feature
expansion. Open-path increments give its genuine finite-dimensional
probabilities and correlation identities. -/

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden

open Finset MeasureTheory Filter
open scoped BigOperators

noncomputable section

abbrev Spin := ZMod 2

def sign (s : Spin) : ℝ := if s=0 then 1 else -1

@[simp] theorem sign_zero : sign (0 : Spin)=1 := rfl

@[simp] theorem sign_one : sign (1 : Spin)=-1 := by norm_num [sign]

private theorem spin_cases (s : Spin) : s=0 ∨ s=1 := by
  fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem spin_univ : ({0,1} : Finset Spin)=Finset.univ := by
  ext s
  rcases spin_cases s with rfl | rfl <;> simp

theorem sign_add (s t : Spin) : sign (s+t)=sign s*sign t := by
  rcases spin_cases s with rfl | rfl <;> rcases spin_cases t with rfl | rfl <;>
    simp [show (1:Spin)+1=0 by decide]

theorem sign_neg (s : Spin) : sign (-s)=sign s := by
  rcases spin_cases s with rfl | rfl <;> simp [show -(1:Spin)=1 by decide]

theorem sign_sq (s : Spin) : sign s*sign s=1 := by
  rcases spin_cases s with rfl | rfl <;> simp

theorem abs_sign (s : Spin) : |sign s|=1 := by
  rcases spin_cases s with rfl | rfl <;> simp

theorem sum_sign : ∑ s : Spin,sign s=0 := by
  rw [← spin_univ]
  simp

def incrementWeight (ρ : ℝ) (s : Spin) : ℝ := (1+ρ*sign s)/2

def transition (ρ : ℝ) (s t : Spin) : ℝ := incrementWeight ρ (t-s)

theorem transition_eq (ρ : ℝ) (s t : Spin) :
    transition ρ s t=(1+ρ*sign s*sign t)/2 := by
  simp [transition,incrementWeight,sub_eq_add_neg,sign_add,sign_neg]
  ring

theorem incrementWeight_nonneg {ρ : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (s : Spin) :
    0 ≤ incrementWeight ρ s := by
  rcases spin_cases s with rfl | rfl <;> simp [incrementWeight] <;> linarith

theorem transition_nonneg {ρ : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (s t : Spin) :
    0≤transition ρ s t := incrementWeight_nonneg hρ0 hρ1 _

theorem transition_symm (ρ : ℝ) (s t : Spin) : transition ρ s t=transition ρ t s := by
  rw [transition_eq,transition_eq]; ring

theorem sum_incrementWeight (ρ : ℝ) : ∑ s : Spin,incrementWeight ρ s=1 := by
  simp only [incrementWeight,add_div,Finset.sum_add_distrib,← Finset.sum_div,
    ← mul_sum,sum_sign,mul_zero,zero_div,Finset.sum_const,Finset.card_univ]
  norm_num

theorem sum_incrementWeight_sign (ρ : ℝ) :
    ∑ s : Spin,incrementWeight ρ s*sign s=ρ := by
  rw [← spin_univ]
  simp [incrementWeight]
  ring

def partialSpinSum {n : ℕ} (y : Fin n → Spin) (m : ℕ) : Spin :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val<m),y i

@[simp] theorem prefix_zero {n : ℕ} (y : Fin n → Spin) : partialSpinSum y 0=0 := by
  simp [partialSpinSum]

theorem prefix_all {n : ℕ} (y : Fin n → Spin) : partialSpinSum y n=∑ i,y i := by
  simp [partialSpinSum,Fin.is_lt]

theorem prefix_succ {n m : ℕ} (y : Fin n → Spin) (hm : m<n) :
    partialSpinSum y (m+1)=partialSpinSum y m+y ⟨m,hm⟩ := by
  classical
  have h : Finset.univ.filter (fun i : Fin n => i.val<m+1) =
      insert ⟨m,hm⟩ (Finset.univ.filter (fun i : Fin n => i.val<m)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [partialSpinSum,h,Finset.sum_insert]
  · rw [partialSpinSum,add_comm]
  · simp

def increments {n : ℕ} (x : Fin (n+1) → Spin) (i : Fin n) : Spin :=
  x i.succ-x i.castSucc

theorem prefix_increments {n : ℕ} (x : Fin (n+1) → Spin)
    (m : ℕ) (hm : m≤n) :
    partialSpinSum (increments x) m=x ⟨m,by omega⟩-x 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prefix_succ _ (by omega),ih (by omega)]
    change x ⟨m,by omega⟩-x 0+(x ⟨m+1,by omega⟩-x ⟨m,by omega⟩)=x ⟨m+1,by omega⟩-x 0
    abel

/-- Initial spin and successive increments of an open path. -/
def incrementEquiv (n : ℕ) : (Fin (n+1) → Spin) ≃ Spin × (Fin n → Spin) where
  toFun x := (x 0,increments x)
  invFun p i := p.1+partialSpinSum p.2 i.val
  left_inv := by
    intro x
    funext i
    change x 0+partialSpinSum (increments x) i.val=x i
    rw [prefix_increments _ _ (by omega)]
    simp
  right_inv := by
    intro p
    apply Prod.ext
    · simp
    · funext i
      change (p.1+partialSpinSum p.2 (i.val+1))-(p.1+partialSpinSum p.2 i.val)=p.2 i
      rw [prefix_succ _ i.isLt]
      abel

private theorem sign_sum {n : ℕ} (y : Fin n → Spin) (S : Finset (Fin n)) :
    sign (∑ i ∈ S,y i)=∏ i ∈ S,sign (y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,sign_add,ih]

private theorem sum_independent (n : ℕ) (ρ : ℝ) (S : Finset (Fin n)) :
    ∑ y : Fin n → Spin,(∏ i,incrementWeight ρ (y i)) * sign (∑ i ∈ S,y i) =
      ρ^S.card := by
  classical
  have h (y : Fin n → Spin) :
      (∏ i,incrementWeight ρ (y i)) * sign (∑ i ∈ S,y i) =
      ∏ i,incrementWeight ρ (y i) * (if i∈S then sign (y i) else 1) := by
    rw [sign_sum,Finset.prod_mul_distrib,← Finset.prod_filter]
    simp
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i (t : Spin) => incrementWeight ρ t*(if i∈S then sign t else 1))]
  have he (i : Fin n) :
      (∑ t : Spin,incrementWeight ρ t*(if i∈S then sign t else 1)) =
      if i∈S then ρ else 1 := by
    by_cases hi : i∈S <;> simp [hi,sum_incrementWeight,sum_incrementWeight_sign]
  simp_rw [he]
  rw [← Finset.prod_filter]
  simp

private theorem sum_independent_one (n : ℕ) (ρ : ℝ) :
    ∑ y : Fin n → Spin,∏ i,incrementWeight ρ (y i)=1 := by
  simpa using sum_independent n ρ ∅

private theorem sum_independent_prefix (n : ℕ) (ρ : ℝ) (m : ℕ) (hm : m≤n) :
    ∑ y : Fin n → Spin,(∏ i,incrementWeight ρ (y i))*sign (partialSpinSum y m)=ρ^m := by
  have hcard : (Finset.univ.filter (fun i : Fin n => i.val<m)).card=m := by
    let f : Fin m → Fin n := fun i => ⟨i.val,i.isLt.trans_le hm⟩
    have hi : Function.Injective f := fun i j he => Fin.ext (congrArg (fun x : Fin n => x.val) he)
    have he : Finset.univ.filter (fun i : Fin n => i.val<m)=
        Finset.univ.image f := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
      · rintro ⟨j,hj⟩
        rw [← hj]
        exact j.isLt
    rw [he,Finset.card_image_of_injective _ hi]
    simp
  simpa only [partialSpinSum,hcard] using
    sum_independent n ρ (Finset.univ.filter (fun i : Fin n => i.val<m))

private theorem sum_independent_prefix_compl (n : ℕ) (ρ : ℝ) (m : ℕ) (hm : m≤n) :
    ∑ y : Fin n → Spin,(∏ i,incrementWeight ρ (y i))*
      (sign (partialSpinSum y m)*sign (partialSpinSum y n))=ρ^(n-m) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => i.val<m)
  have h (y : Fin n → Spin) : sign (partialSpinSum y m)*sign (partialSpinSum y n)=
      sign (∑ i ∈ Sᶜ,y i) := by
    rw [prefix_all,← Finset.sum_add_sum_compl S y,sign_add]
    change sign (∑ i ∈ S,y i)*(sign (∑ i ∈ S,y i)*_)=_
    rw [← mul_assoc,sign_sq,one_mul]
  simp_rw [h]
  have hcard : S.card=m := by
    let f : Fin m → Fin n := fun i => ⟨i.val,i.isLt.trans_le hm⟩
    have hi : Function.Injective f := fun i j he => Fin.ext (congrArg (fun x : Fin n => x.val) he)
    have he : S=Finset.univ.image f := by
      ext i
      simp only [S,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
      · rintro ⟨j,hj⟩; rw [← hj]; exact j.isLt
    rw [he,Finset.card_image_of_injective _ hi]
    simp
  simpa [Finset.card_compl,hcard] using sum_independent n ρ Sᶜ


end
end TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
