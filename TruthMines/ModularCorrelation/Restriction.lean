module

public import TruthMines.ModularCorrelation.Expansion
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Multilinear restriction of ordinary polynomials over a field
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {n L k D : ℕ} {Y K : Type} [Field K]

/-- Every original coordinate is constant or reads a bit of a block. -/
def Reads (x : Y → Blocks k L) (w : Y → Word n) : Prop :=
  ∀ i, (∃ b : Prop, ∀ y, i ∈ w y ↔ b) ∨
    (∃ j h, ∀ y, i ∈ w y ↔ h ∈ x y j)

def Term (x : Y → Blocks k L) (d : ℕ) (f : Y → K) : Prop :=
  ∃ (S : Blocks k L) (c : K), blockDegree S ≤ d ∧ ∀ y, f y = c * pattern K x S y

variable {x : Y → Blocks k L} {w : Y → Word n}

lemma term_const (c : K) : Term x D (fun _ => c) := by
  refine ⟨fun _ => ∅,c,by simp [blockDegree],fun y => ?_⟩
  simp [pattern,mono]

lemma term_coord (K : Type) [Field K] (h : Reads x w) (i : Fin n) (e : ℕ) :
    Term x e (fun y => (if i ∈ w y then (1 : K) else 0)^e) := by
  classical
  by_cases he : e = 0
  · simpa only [he,pow_zero] using term_const (x:=x) (D:=0) (1:K)
  rcases h i with ⟨b,hb⟩ | ⟨j,a,hj⟩
  · simp_rw [hb]
    exact term_const _
  let S (r : Fin k) : Word L := if r = j then {a} else ∅
  refine ⟨S,1,?_,fun y => ?_⟩
  · have h1 : blockDegree S = 1 := by
      unfold blockDegree
      rw [sum_eq_single j]
      · simp [S]
      · intro r _ hr
        simp [S,hr]
      · simp
    omega
  unfold pattern
  rw [prod_eq_single j]
  · by_cases ha : a ∈ x y j <;> simp [hj y,ha,S,mono,he]
  · intro r _ hr
    simp [S,hr,mono]
  · simp

lemma Term.mul {d d' : ℕ} {f g : Y → K} (h : Term x d f) (h' : Term x d' g) :
    Term x (d+d') (fun y => f y * g y) := by
  obtain ⟨S,c,hS,hc⟩ := h
  obtain ⟨T,a,hT,ha⟩ := h'
  refine ⟨fun i => S i ∪ T i,c*a,?_,fun y => ?_⟩
  · refine le_trans ?_ (Nat.add_le_add hS hT)
    simp only [blockDegree,← sum_add_distrib]
    exact sum_le_sum fun i _ => card_union_le _ _
  simp only [hc,ha,pattern,mono_union,prod_mul_distrib]
  ring

lemma term_prod (K : Type) [Field K] (h : Reads x w) (s : Finset (Fin n)) (u : Fin n → ℕ) :
    Term x (∑ i ∈ s, u i) (fun y => ∏ i ∈ s, (if i ∈ w y then (1:K) else 0)^(u i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,prod_empty]
    exact term_const _
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (term_coord K h i (u i)).mul ih

lemma eval_mem (h : Reads x w) (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ D) :
    (fun y => value P (w y)) ∈ polySpace K x D := by
  have he : (fun y => value P (w y)) =
      ∑ u ∈ P.support, (fun y => value (MvPolynomial.monomial u (P.coeff u)) (w y)) := by
    funext y
    unfold value
    conv => lhs; rw [P.as_sum,map_sum]
    rw [Finset.sum_apply]
  rw [he]
  refine Submodule.sum_mem _ (fun u hu => ?_)
  obtain ⟨S,c,hS,hc⟩ := term_prod K h u.support u
  have hle : blockDegree S ≤ D := hS.trans ((MvPolynomial.le_totalDegree hu).trans hP)
  have he' : (fun y => value (MvPolynomial.monomial u (P.coeff u)) (w y)) =
      (P.coeff u * c) • pattern K x S := by
    funext y
    simp only [value,MvPolynomial.eval_monomial,Finsupp.prod,Pi.smul_apply,smul_eq_mul]
    rw [mul_assoc]
    exact congrArg (P.coeff u * ·) (hc y)
  rw [he']
  exact Submodule.smul_mem _ _ (part_mem hle)


end TruthMines.ModularCorrelation
