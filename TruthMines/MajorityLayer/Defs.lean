module

public import TruthMines.MajorityLayer.Prices
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi

/-!
# Binary quadratic phases and mixed modular gates

The inputs are elements of the binary field. Quadratic functions can have
constant and linear terms. A phase may be supported on any affine subspace,
including the empty set. The mixed gate reads both residues and applies an
arbitrary three-valued output table. This includes negations, arbitrary
weights for the next gate, and both choices of the modular test.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

abbrev Bit := ZMod 2
abbrev Bits (n : ℕ) := Fin n → Bit

variable {K V : Type} [Field K] [AddCommGroup V] [Module Bit V]

/-- On a binary space, closure under ternary sums characterizes the affine
subspaces together with the empty set. -/
def Flat (p : V → Prop) : Prop :=
  ∀ x y z, p x → p y → p z → p (x + y + z)

/-- Vanishing third additive differences, expressed by a bilinear polar part. -/
def Quadratic (q : V → Bit) : Prop :=
  ∃ b : V →ₗ[Bit] V →ₗ[Bit] Bit, ∀ x y, q (x + y) = q x + q y + q 0 + b x y

def sign (K : Type) [Field K] (t : Bit) : K := if t = 0 then 1 else -1

noncomputable def mask (K : Type) [Field K] (p : V → Prop) (x : V) : K := by
  classical
  exact if p x then 1 else 0

/-- A weighted binary quadratic sign, optionally restricted to a flat. -/
def IsPhase (f : V → K) : Prop :=
  ∃ (p : V → Prop) (q : V → Bit) (a : K), Flat p ∧ Quadratic q ∧
    ∀ x, f x = a * mask K p x * sign K (q x)

/-- Zero terms allow padding to a given length. -/
def PhaseSum (s : ℕ) (f : V → K) : Prop :=
  ∃ g : Fin s → V → K, (∀ j, IsPhase (g j)) ∧ ∀ x, f x = ∑ j, g j x

variable {n : ℕ}

/-- Hamming weight in the binary-field convention. -/
def weight (x : Bits n) : ℕ := (Finset.univ.filter fun i => x i = 1).card

def layer (n w : ℕ) := Finset.univ.filter fun x : Bits n => weight x = w

noncomputable def hits (w : ℕ) (f : Bits n → K) : ℕ := by
  classical
  exact ((layer n w).filter fun x => f x ≠ 0).card

/-- A weighted sum of indicators of binary affine subspaces modulo three.
In particular an arbitrary conjunction of literals is one such indicator. -/
def FlatSum (s : ℕ) (p : V → ZMod 3) : Prop :=
  ∃ (u : Fin s → V → Prop) (c : Fin s → ZMod 3),
    (∀ j, Flat (u j)) ∧ ∀ x, p x = ∑ j, c j * mask (ZMod 3) (u j) x

/-- The middle modular gate. For a sum of binary conjunctions of fan-in
at most two, use its two CRT residues as q and p. The residues may also
be chosen independently, and the ternary one has no fan-in condition
on each of its bottom conjunctions. -/
def Mixed (s : ℕ) (g : V → ZMod 3) : Prop :=
  ∃ (q : V → Bit) (p : V → ZMod 3) (b : Bit → ZMod 3 → ZMod 3),
    Quadratic q ∧ FlatSum s p ∧ ∀ x, g x = b (q x) (p x)

/-- Apply any output table to a sum of mixed gates modulo three. -/
def Modular (s : ℕ) (f : V → ZMod 3) : Prop :=
  ∃ (g : Fin s → V → ZMod 3) (b : ZMod 3 → ZMod 3),
    (∀ j, Mixed s (g j)) ∧ ∀ x, f x = b (∑ j, g j x)

/-- An OR of nonzero tests or its negation. With unrestricted output tables
this includes an AND of zero tests. The width s bounds, separately, the
numbers of tests, mixed summands per test and flat summands per mixed gate. -/
def ComputesMajority (n s : ℕ) : Prop :=
  ∃ (upper : Bool) (f : Fin s → Bits n → ZMod 3), (∀ j, Modular s (f j)) ∧
    ∀ x, (∃ j, f j x ≠ 0) ↔ if upper then n ≤ 2 * weight x else 2 * weight x < n

end TruthMines.MajorityLayer
