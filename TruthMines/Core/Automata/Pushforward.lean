module

public import TruthMines.Core.Automata.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite automaton pushforward

For a word, sum weights along the fibers of its evaluation map.
A single semiring-parametric linear map gives both the real mass
transport and the rational Krylov variation operator. The same
functoriality, positivity, pullback-sum identity and conservation
lemmas apply to both.
-/

@[expose] public section

namespace TruthMines.Core.Automata

open scoped BigOperators
open Finset

namespace Automaton

variable {Q α R : Type*} [Fintype Q] [DecidableEq Q] [CommSemiring R]

/-- Linear pushforward on state weights over a commutative semiring, induced by word evaluation. -/
def pushMap (A : Automaton Q α) (w : List α) : (Q → R) →ₗ[R] (Q → R) where
  toFun z dst := ∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), z src
  map_add' zL zR := by
    ext dst
    simp [Finset.sum_add_distrib]
  map_smul' scalar z := by
    ext dst
    simp [smul_eq_mul, Finset.mul_sum]

/-- Equivalent indicator-sum expression for the pushforward at one state. -/
lemma pushMap_apply_eq_sum_ite (A : Automaton Q α) (w : List α) (p : Q → R) (j : Q) :
    A.pushMap w p j = ∑ x, if A.eval x w = j then p x else 0 := by
  change (∑ x ∈ Finset.univ.filter (fun x => A.eval x w = j), p x) = _
  rw [Finset.sum_filter]

@[simp]
lemma pushMap_nil (A : Automaton Q α) (z : Q → R) :
    A.pushMap [] z = z := by
  ext dst
  change (∑ src ∈ Finset.univ.filter (fun p : Q => p = dst), z src) = z dst
  rw [Finset.sum_eq_single dst]
  · intro other hMem hNe
    exact absurd (Finset.mem_filter.mp hMem).2 hNe
  · intro hNotIn
    simp at hNotIn

lemma pushMap_append (A : Automaton Q α) (firstWord secondWord : List α) (z : Q → R) :
    A.pushMap (firstWord ++ secondWord) z = A.pushMap secondWord (A.pushMap firstWord z) := by
  ext finalDst
  change (∑ src ∈ Finset.univ.filter (fun p => A.eval p (firstWord ++ secondWord) = finalDst),
      z src) =
    ∑ mid ∈ Finset.univ.filter (fun m => A.eval m secondWord = finalDst),
      ∑ src ∈ Finset.univ.filter (fun p => A.eval p firstWord = mid), z src
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext src
    simp [Automaton.eval_append]
  · intro midA _ midB _ hNe
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro src hInA hInB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hInA hInB
    exact hNe (hInA.symm.trans hInB)

lemma pushMap_nonneg [Preorder R] [AddLeftMono R] (A : Automaton Q α) {p : Q → R} (hp : ∀ x, 0 ≤ p x)
    (w : List α) (y : Q) :
    0 ≤ A.pushMap w p y :=
  Finset.sum_nonneg fun x _ => hp x

/-- Pushforward-preimage duality: summing `A.pushMap w p` over `F` equals summing `p` over
`A.preimage F w`. -/
lemma sum_pushMap_eq_sum_preimage (A : Automaton Q α) (p : Q → R) (w : List α) (F : Finset Q) :
    ∑ y ∈ F, A.pushMap w p y = ∑ x ∈ A.preimage F w, p x := by
  simp only [pushMap, LinearMap.coe_mk, AddHom.coe_mk, preimage, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- Total mass conservation under `A.pushMap w`. -/
lemma sum_univ_pushMap (A : Automaton Q α) (w : List α) (p : Q → R) :
    ∑ y : Q, A.pushMap w p y = ∑ x : Q, p x :=
  Finset.sum_fiberwise Finset.univ (fun x => A.eval x w) p

end Automaton

end TruthMines.Core.Automata
