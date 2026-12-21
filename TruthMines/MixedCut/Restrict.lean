module

public import TruthMines.MixedCut.Split
public import TruthMines.MixedCut.Difference

/-!
# Restricting the two systems after a shift
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open MvPolynomial

variable {n k l p r d q : ℕ}

def cut (p : ℕ) (e : Split k l n) (B : Point l) (neg : Bool) (i : Fin n) : Poly k p :=
  Sum.elim (fun j => if neg then 1 + C (-1) * X j else X j)
    (fun j => C (if j ∈ B then 1 else 0)) (e.symm i)

theorem cut_degree [Fact p.Prime] (e : Split k l n) (B : Point l) (neg : Bool) (i : Fin n) :
    (cut p e B neg i).totalDegree ≤ 1 := by
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    cases neg
    · simp [cut]
    · simp only [cut, Equiv.symm_apply_apply, Sum.elim_inl, ↓reduceIte]
      exact (totalDegree_add _ _).trans
        (max_le (by simp) ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])))
  | inr j => simp only [cut, Equiv.symm_apply_apply, Sum.elim_inr, totalDegree_C]; decide

theorem cut_same_linear (e : Split k l n) (B : Point l) (i : Fin n) :
    (cut 2 e B false i - cut 2 e B true i).totalDegree = 0 := by
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    simp only [cut, Equiv.symm_apply_apply, Sum.elim_inl, Bool.false_eq_true,
      ↓reduceIte, show (-1:ZMod 2) = 1 by decide, map_one, one_mul]
    rw [show (X j : Poly k 2) - (1 + X j) = C (-1) by rw [map_neg, map_one]; ring]
    exact totalDegree_C _
  | inr j => simp [cut]

theorem cut_value (e : Split k l n) (B : Point l) (P : Poly n p) (A : Point k) (neg : Bool) :
    value (plug (cut p e B neg) P) A = value P (join e (if neg then Aᶜ else A) B) := by
  apply plug_value
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    cases neg <;> by_cases h : j ∈ A <;> simp [cut, value, h]
  | inr j => simp [cut, value]

theorem binary_restriction (e : Split k l n) (B : Point l)
    {P : Poly n 2} (hP : P.totalDegree ≤ r+1) :
    ∃ R : Poly k 2, R.totalDegree ≤ r ∧
      ∀ A, value R A = value P (join e A B) + value P (join e Aᶜ B) := by
  refine ⟨_, diff_plug (cut_degree e B false) (cut_degree e B true)
    (cut_same_linear e B) hP, ?_⟩
  intro A
  rw [show ∀ U V : Poly k 2, value (U-V) A = value U A - value V A by
    intros; simp [value], cut_value, cut_value]
  have h : ∀ y : ZMod 2, -y = y := by decide
  simp [sub_eq_add_neg, h]

theorem pair_restriction [Fact p.Prime] (e : Split k l n) (B : Point l)
    {Q : Fin q → Poly n p} (hQ : ∀ j, (Q j).totalDegree ≤ d) :
    ∃ (q' : ℕ) (R : Fin q' → Poly k p), (∀ j, (R j).totalDegree ≤ d) ∧
      ∀ A, vals R A = 0 ↔ vals Q (join e A B) = 0 ∧ vals Q (join e Aᶜ B) = 0 := by
  let L := fun (z : Bool × Fin q) => plug (cut p e B z.1) (Q z.2)
  let c := (Fintype.equivFin (Bool × Fin q)).symm
  refine ⟨_, L ∘ c, fun i => plug_degree (cut_degree _ _ _) (hQ _), ?_⟩
  intro A
  simp only [vals_zero, Function.comp_apply]
  have hh : (∀ i, value (L (c i)) A = 0) ↔ ∀ z, value (L z) A = 0 :=
    ⟨fun h z => by simpa using h (c.symm z), fun h i => h (c i)⟩
  rw [hh]
  simp [L, Prod.forall, Bool.forall_bool, cut_value]


end TruthMines.MixedCut
