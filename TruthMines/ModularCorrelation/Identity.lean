module

public import TruthMines.ModularCorrelation.Expansion

/-!
# An exact identity on the agreement set
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {L M b m k D : ℕ} {K E Y : Type} [Field K]

def residues (m : ℕ) (A : Blocks k L) (i : Fin k) : ZMod m := (A i).card

def weightMod (m : ℕ) (A : Blocks k L) : ZMod m := ∑ i, residues m A i

def agreements (K : Type) [Field K] (x : Y → Blocks k L) (r : ZMod m) (y : Y) : K :=
  if weightMod m (x y) = r then 1 else 0

def mask (K : Type) [Field K] (t : Fin k → ZMod m) (i : Fin k) (r : ZMod m) : K :=
  if r = t i then 1 else 0

lemma sum_and_rest {s t : Fin k → ZMod m} (j : Fin k)
    (ht : ∑ i, s i = ∑ i, t i) (h : ∀ i, i ≠ j → s i = t i) : s = t := by
  rw [← add_sum_erase _ s (mem_univ j), ← add_sum_erase _ t (mem_univ j)] at ht
  have he : ∑ i ∈ univ.erase j, s i = ∑ i ∈ univ.erase j, t i :=
    sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  rw [he] at ht
  funext i
  by_cases hi : i = j
  · subst i
    exact add_right_cancel ht
  exact h i hi

lemma off_term (v : E → Word L → K) (x : Y → Blocks k L)
    (a : Rows k L M b m E) (j : Fin k) (y : Y) (t : Fin k → ZMod m)
    (ht : t ≠ residues m (x y)) :
    multiplier v x a j (mask K t) y * agreements K x (∑ i, t i) y = 0 := by
  by_cases he : weightMod m (x y) = ∑ i, t i
  · have hne : ∃ i, i ≠ j ∧ residues m (x y) i ≠ t i := by
      by_contra! h
      exact ht (sum_and_rest j he h).symm
    obtain ⟨i,hi,h⟩ := hne
    suffices multiplier v x a j (mask K t) y = 0 by rw [this,zero_mul]
    apply prod_eq_zero (mem_univ i)
    change ((x y i).card : ZMod m) ≠ t i at h
    simp [factor,hi,mask,h]
  simp [agreements,he]

lemma on_term (v : E → Word L → K) (x : Y → Blocks k L)
    (a : Rows k L M b m E) (j : Fin k) (y : Y) :
    flag K (mark (a j)) (residues m (x y) j) *
      (multiplier v x a j (mask K (residues m (x y))) y *
      agreements K x (weightMod m (x y)) y) = row v x a y := by
  simp only [agreements,ite_true,mul_one]
  unfold multiplier row
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i => vec v (a i) (x y i))
    (mem_univ j),← mul_assoc]
  congr 1
  · rw [mul_comm,vec_flag v (a j)]
    simp [factor,residues]
  apply prod_congr rfl
  intro i hi
  simp [factor,mask,residues,(mem_erase.mp hi).1]

variable [NeZero m]

lemma rewrite_row (v : E → Word L → K) (x : Y → Blocks k L)
    (a : Rows k L M b m E) (j : Fin k) :
    row v x a = ∑ t : Fin k → ZMod m, flag K (mark (a j)) (t j) •
      (fun y => multiplier v x a j (mask K t) y * agreements K x (∑ i, t i) y) := by
  funext y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single (residues m (x y))]
  · exact (on_term v x a j y).symm
  · intro t _ ht
    rw [off_term v x a j y t ht,mul_zero]
  · simp


end TruthMines.ModularCorrelation
