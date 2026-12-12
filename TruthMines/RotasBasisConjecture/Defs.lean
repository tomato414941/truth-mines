import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Rota's Basis Conjecture

This module sets up the general matroid and linear-algebraic formulations of Rota's Basis
Conjecture (Rota 1989; Huang–Rota 1994) together with cyclic index arithmetic (`cycSub`) and the
circulant rectangular Rota band decomposition property (`HasCirculantBandDecomposition`) for
arbitrary abstract matroids `M : Matroid α`.

Note on generality: `MatroidRotasBasisProp` and `HasCirculantBandDecomposition` take injective
enumerations `B i : Fin n → α` of bases of `M` without requiring the sets `Set.range (B i)` to be
pairwise disjoint across distinct rows `i ≠ i'`; the classical disjoint-bases formulation of
Huang–Rota (1994) is the special case where the row ranges are pairwise disjoint.
-/

set_option autoImplicit false

namespace TruthMines.RotasBasisConjecture

/-- Given `n` matrices `B : Fin n → Matrix (Fin n) (Fin n) R` and row permutations
`π : Fin n → Equiv.Perm (Fin n)`, `colTransversalMatrix B π c` is the `n × n` matrix whose `i`-th
column is column `π i c` of `B i`. -/
def colTransversalMatrix {R : Type*} {n : ℕ}
    (B : Fin n → Matrix (Fin n) (Fin n) R)
    (π : Fin n → Equiv.Perm (Fin n)) (c : Fin n) : Matrix (Fin n) (Fin n) R :=
  fun r i => B i r (π i c)

/-- **Linear Rota's Basis Conjecture** in dimension `n` over a commutative ring `R`. -/
def LinearRotasBasisProp (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ B : Fin n → Matrix (Fin n) (Fin n) R,
    (∀ i : Fin n, IsUnit (B i).det) →
    ∃ π : Fin n → Equiv.Perm (Fin n),
      ∀ c : Fin n, IsUnit (colTransversalMatrix B π c).det

/-- **Matroid Rota's Basis Property** for `M : Matroid α` at rank `n` (allowing possibly
overlapping bases across distinct rows `i ≠ i'`). -/
def MatroidRotasBasisProp {α : Type*} (M : Matroid α) (n : ℕ) : Prop :=
  ∀ B : Fin n → Fin n → α,
    (∀ i : Fin n, Function.Injective (B i) ∧ M.IsBase (Set.range (B i))) →
    ∃ π : Fin n → Equiv.Perm (Fin n),
      ∀ c : Fin n,
        Function.Injective (fun i : Fin n => B i (π i c)) ∧
        M.IsBase (Set.range (fun i : Fin n => B i (π i c)))

/-- Cyclic subtraction `(j - s) mod (n + 1)` on `Fin (n + 1)`. -/
def cycSub {n : ℕ} (j : Fin (n + 1)) (s : ℕ) : Fin (n + 1) :=
  ⟨(j.1 + (n + 1) - s % (n + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Modular cancellation law `((j - m) + m) mod (n + 1) = j` for `cycSub`. -/
theorem cycSub_add_mod {n : ℕ} (x : Fin (n + 1)) (m : ℕ) :
    ((cycSub x m).1 + m) % (n + 1) = x.1 := by
  dsimp [cycSub]
  have hr : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
  rw [Nat.add_mod, Nat.mod_mod]
  have hcancel : (x.1 + (n + 1) - m % (n + 1)) % (n + 1) + m % (n + 1) ≡
      (x.1 + (n + 1) - m % (n + 1)) + m % (n + 1) [MOD (n + 1)] :=
    (Nat.mod_modEq _ (n + 1)).add_right _
  rw [hcancel]
  have hsum : x.1 + (n + 1) - m % (n + 1) + m % (n + 1) = x.1 + (n + 1) := by omega
  rw [hsum, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt x.2

/-- **Circulant Rectangular Rota Basis Property** of width `r` and cyclic length `n + 1` for
`N : Matroid α`: any `n + 1` injective enumerations of rank-`r` bases of `N` can be permuted row by
row so that all `n + 1` circulant diagonal windows `s ↦ A (cycSub j s) (π (cycSub j s) s)` are
injective enumerations of bases of `N`. -/
def HasCirculantBandDecomposition {α : Type*} (N : Matroid α) (r n : ℕ) : Prop :=
  ∀ A : Fin (n + 1) → Fin r → α,
    (∀ i : Fin (n + 1), Function.Injective (A i) ∧ N.IsBase (Set.range (A i))) →
    ∃ π : Fin (n + 1) → Equiv.Perm (Fin r),
      ∀ j : Fin (n + 1),
        Function.Injective (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)) ∧
        N.IsBase (Set.range (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)))

end TruthMines.RotasBasisConjecture
