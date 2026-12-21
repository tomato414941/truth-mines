module

public import TruthMines.ModularCorrelation.Restriction
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Interpolation of a table on a single field value
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

open MvPolynomial

variable {n L k d : ℕ} {Y K : Type} [Field K] [Fintype K]
    {x : Y → Blocks k L} {w : Y → Word n}

lemma degree_pos (K : Type) [Field K] [Fintype K] (hd : 1 ≤ d) :
    1 ≤ (Fintype.card K - 1) * d := by
  have h : 1 < Fintype.card K := Fintype.one_lt_card
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

lemma individual_mem (h : Reads x w) (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ d)
    (a : K) [DecidableEq K] :
    (fun y => if value P (w y) = a then (1:K) else 0) ∈
      polySpace K x ((Fintype.card K - 1) * d) := by
  let Q : MvPolynomial (Fin n) K := 1 - (P - C a)^(Fintype.card K - 1)
  have hdeg : Q.totalDegree ≤ (Fintype.card K - 1) * d := by
    apply (totalDegree_sub _ _).trans
    rw [totalDegree_one, Nat.zero_max]
    exact (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((totalDegree_sub_C_le P a).trans hP))
  have he : (fun y => if value P (w y) = a then (1:K) else 0) =
      (fun y => value Q (w y)) := by
    funext y
    have h1 : 1 < Fintype.card K := Fintype.one_lt_card
    have he : value Q (w y) = 1 - (value P (w y) - a)^(Fintype.card K - 1) := by
      simp only [Q,value,map_sub,map_one,map_pow,eval_C]
    rw [he]
    by_cases ha : value P (w y) = a
    · simp [ha,zero_pow (show Fintype.card K - 1 ≠ 0 by omega)]
    rw [ite_eq_right ha,FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr ha),sub_self]
  rw [he]
  exact eval_mem h Q hdeg

lemma table_mem (h : Reads x w) (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ d)
    (f : K → K) : (fun y => f (value P (w y))) ∈
      polySpace K x ((Fintype.card K - 1) * d) := by
  classical
  have he : (fun y => f (value P (w y))) =
      ∑ a : K, f a • (fun y => if value P (w y) = a then (1:K) else 0) := by
    funext y
    simp [Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (individual_mem h P hP a)


end TruthMines.ModularCorrelation
