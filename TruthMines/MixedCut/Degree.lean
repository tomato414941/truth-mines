module

public import TruthMines.MixedCut.Linear

/-!
# Substitution of affine forms and the degree drop for equal linear parts
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open MvPolynomial

variable {n m p r : ℕ}

/-- A degree-sensitive induction. Each multiplication step uses
one unit of the degree budget, including for nonmultilinear monomials. -/
theorem degree_induction {F : ℕ → Poly n p → Prop}
    (constant : ∀ r v, F r (C v))
    (add : ∀ r P Q, F r P → F r Q → F r (P+Q))
    (step : ∀ r P i, F r P → F (r+1) (P * X i))
    (P : Poly n p) (h : P.totalDegree ≤ r) : F r P := by
  classical
  have mon (v : Fin n →₀ ℕ) (a : ZMod p) :
      ∀ u, (v.sum fun _ e => e) ≤ u → F u (monomial v a) := by
    induction v using Finsupp.induction₂ with
    | zero =>
      intro u _
      exact constant u a
    | add_single i e v _ _ ih =>
      intro u hu
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index (by rfl)] at hu
      rw [monomial_add_single]
      have aux (b : ℕ) : ∀ t, (v.sum fun _ e => e) + b ≤ t →
          F t (monomial v a * X i ^ b) := by
        induction b with
        | zero =>
          intro t ht
          rw [pow_zero, mul_one]
          exact ih t (by simpa using ht)
        | succ b hb =>
          intro t ht
          cases t with
          | zero => omega
          | succ t =>
            rw [pow_succ, ← mul_assoc]
            exact step _ _ _ (hb t (by omega))
      exact aux _ _ hu
  rw [P.as_sum]
  apply Finset.sum_induction
  · exact add r
  · simpa using constant r 0
  · intro v hv
    exact mon _ _ _ ((le_totalDegree hv).trans h)

def plug (f : Fin n → Poly m p) : Poly n p →+* Poly m p := eval₂Hom C f

@[simp] theorem plug_C (f : Fin n → Poly m p) (a : ZMod p) : plug f (C a) = C a := by
  simp [plug]

@[simp] theorem plug_X (f : Fin n → Poly m p) (i : Fin n) : plug f (X i) = f i := by
  simp [plug]

theorem plug_value (f : Fin n → Poly m p) (P : Poly n p) (x : Point m)
    (y : Point n) (hf : ∀ i, value (f i) x = if i ∈ y then 1 else 0) :
    value (plug f P) x = value P y := by
  change eval _ (eval₂ C f P) = eval _ P
  rw [← eval_assoc]
  exact congrArg (fun a => eval a P) (funext hf)

theorem plug_degree {f : Fin n → Poly m p} (hf : ∀ i, (f i).totalDegree ≤ 1)
    {P : Poly n p} (h : P.totalDegree ≤ r) : (plug f P).totalDegree ≤ r := by
  refine degree_induction (F := fun u A => (plug f A).totalDegree ≤ u) ?_ ?_ ?_ P h
  · intro u v; simp
  · intro u A B ha hb
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le ha hb)
  · intro u A i ha
    rw [map_mul, plug_X]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add ha (hf i))


end TruthMines.MixedCut
