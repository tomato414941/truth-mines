module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Finset.Prod

/-! Four squares on a set and discrepancy against polynomial phases. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

abbrev Quad (R : Type) := R × R × R × R

def squares {R : Type} [CommSemiring R] (v : Quad R) : R :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2

def box {R : Type} (A : Finset R) : Finset (Quad R) := A ×ˢ A ×ˢ A ×ˢ A

def interval (X : ℕ) := Icc 1 X

/-- Ordered representations with positive coordinates in the indicated set. -/
def reps (A : Finset ℕ) (M : ℕ) : ℕ := #{v ∈ box A | squares v = M}

/-- The linear and constant terms are unrestricted too. We measure angles in radians. -/
def SmallBias (A : Finset ℕ) (X d : ℕ) (ε : ℝ) : Prop :=
  ∀ P : Polynomial ℝ, P.natDegree ≤ d →
    ‖∑ x ∈ interval X, ((if x ∈ A then 1 else 0 : ℂ) - 1 / 2) *
      Complex.exp (P.eval (x : ℝ) * Complex.I)‖ ≤ ε * X

/-- The two-colouring, extended by zero. -/
def colour (A : Finset ℕ) (X x : ℕ) : ℝ :=
  if x ∈ interval X then (if x ∈ A then 1 else -1) else 0

def directions (X : ℕ) := Icc (-(X : ℤ)) X

def faces (h : ℤ) (f : ℕ → ℝ) (x : ℕ) := f x * f (x + h.natAbs)

/-- Sum over cubes with leftmost vertex x. A negative step traverses the same
two faces in reverse order, so its absolute value suffices for real weights. -/
def atVertex (X : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, x => f x
  | r + 1, f, x => ∑ h ∈ directions X, atVertex X r (faces h f) x

/-- Unnormalized real Gowers cube sum of order r on [X], including degeneracies.
For zero-extended f, only cubes contained in [X] contribute. -/
def cubes (X r : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ x ∈ interval X, atVertex X r f x

end TruthMines.FourSquares
