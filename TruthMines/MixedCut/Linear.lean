module

public import TruthMines.MixedCut.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Counting linear combinations that miss a nonzero vector
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

variable {n k p d : ℕ}

def comb (a y : Fin k → ZMod p) : ZMod p := ∑ i, a i * y i

theorem comb_add (a b y : Fin k → ZMod p) :
    comb (a+b) y = comb a y + comb b y := by
  simp only [comb, Pi.add_apply, add_mul, sum_add_distrib]

theorem comb_onto [Fact p.Prime] {y : Fin k → ZMod p} (hy : y ≠ 0)
    (v : ZMod p) : ∃ b, comb b y = v := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  use fun j => if i = j then v / y i else 0
  simp [comb, ite_mul, div_mul_cancel₀ _ hi]

/-- The sum is over all choices of one row of the random matrix. -/
theorem comb_fiber [Fact p.Prime] {y : Fin k → ZMod p} (hy : y ≠ 0) :
    (∑ a, if comb a y = 0 then 1 else 0) * p = Fintype.card (Fin k → ZMod p) := by
  classical
  calc
    _ = ∑ _v : ZMod p, ∑ a, if comb a y = 0 then (1:ℕ) else 0 := by
      rw [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm]
    _ = ∑ v : ZMod p, ∑ a, if comb a y = v then (1:ℕ) else 0 := by
      refine sum_congr rfl fun v _ => ?_
      obtain ⟨b, hb⟩ := comb_onto hy v
      refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun a => ?_
      change (if comb a y = 0 then 1 else 0) = if comb (a + b) y = v then 1 else 0
      simp [comb_add, hb]
    _ = _ := by rw [sum_comm]; simp

/-- On any prescribed set of inputs giving nonzero vectors, choose
one linear combination that discards at least two thirds of them. -/
theorem good_row (M : Point n → Fin k → ZMod 3)
    (S : Finset (Point n)) (hS : ∀ x ∈ S, M x ≠ 0) :
    ∃ a, (S.filter fun x => comb a (M x) = 0).card * 3 ≤ S.card := by
  let f := fun a => (S.filter fun x => comb a (M x) = 0).card * 3
  have h : ∑ a, f a ≤ ∑ _a : Fin k → ZMod 3, S.card := by
    simp only [f, card_filter, sum_mul]
    rw [sum_comm]
    have h' : ∀ x ∈ S, (∑ a, (if comb a (M x) = 0 then 1 else 0) * 3) =
        Fintype.card (Fin k → ZMod 3) := by
      intro x hx
      rw [← sum_mul]
      exact comb_fiber (hS x hx)
    rw [sum_congr rfl h']
    simp [mul_comm]
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨a, ha⟩

open MvPolynomial

def linPoly (a : Fin k → ZMod p) (P : Fin k → Poly n p) : Poly n p :=
  ∑ i, C (a i) * P i

theorem linPoly_degree (a : Fin k → ZMod p) {P : Fin k → Poly n p}
    (h : ∀ i, (P i).totalDegree ≤ d) : (linPoly a P).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  simpa using h i

theorem linPoly_value (a : Fin k → ZMod p) (P : Fin k → Poly n p) (x : Point n) :
    value (linPoly a P) x = comb a (fun i => value (P i) x) := by
  simp [value, linPoly, comb]


end TruthMines.MixedCut
