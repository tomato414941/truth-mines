module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import TruthMines.Core.Complexity.ACC.Circuit

/-!
# A mixed model for an OR cover of majority
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

abbrev Point (n : ℕ) := Finset (Fin n)
abbrev Poly (n p : ℕ) := MvPolynomial (Fin n) (ZMod p)

variable {n p m : ℕ}

def value (P : Poly n p) (x : Point n) : ZMod p :=
  MvPolynomial.eval (fun i => if i ∈ x then 1 else 0) P

/-- The statement of `ModularCorrelation.modular_correlation` at the field
with three elements, proved as `ternary_bound`. It uses unnormalized sums. -/
def TernaryBound : Prop :=
  ∀ {n m d : ℕ} [NeZero m], 2 ≤ m → (m : ZMod 3) ≠ 0 → 1 ≤ d →
    ∀ (P : Poly n 3), P.totalDegree ≤ d →
      ∀ (f : ZMod 3 → ℂ) (u : ZMod m → ℂ), (∀ a, ‖f a‖ ≤ 1) →
        (∀ a, ‖u a‖ ≤ 1) → (∑ a, u a = 0) →
        ‖∑ x : Point n, f (value P x) * u x.card‖ ≤
          2^n * (((m : ℝ)-1) * (31/32)^(n / (2*(16*m*(2*d))^2)))

/-- A gate selects one of two field elements according to whether all
the specified affine equations hold on its inputs. -/
def testGate {k l : ℕ} (A : Fin l → Fin k → ZMod 3) (c : Fin l → ZMod 3)
    (a b : ZMod 3) (f : Fin k → Point n → ZMod 3) (x : Point n) : ZMod 3 :=
  if ∀ i, c i + ∑ j, A i j * f j x = 0 then a else b

/-- Formula depth and size bounds, with unbounded fan-in.
Affine leaves are free of depth and count as one leaf. Each gate
can test any number of equations. This includes AND, OR, NOT and MOD 3. -/
inductive Three (n : ℕ) : ℕ → ℕ → (Point n → ZMod 3) → Prop
  | leaf (P : Poly n 3) (hp : P.totalDegree ≤ 1) : Three n 0 1 (value P)
  | node {h k l : ℕ} {s : Fin k → ℕ} {f : Fin k → Point n → ZMod 3}
      (hf : ∀ j, Three n h (s j) (f j)) (A : Fin l → Fin k → ZMod 3) (c : Fin l → ZMod 3)
      (a b : ZMod 3) : Three n (h+1) ((∑ j, s j)+1) (testGate A c a b f)
  | weaken {h h' s s' : ℕ} {f : Point n → ZMod 3}
      (hf : Three n h s f) (hh : h ≤ h') (hs : s ≤ s') : Three n h' s' f

/-- One term can use its own ternary formula and as many binary
polynomial equations as desired. A term accepts at a simultaneous zero. -/
def Mixed (n h s r : ℕ) (E : Point n → Prop) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Poly n 2) (g : Point n → ZMod 3),
    (∀ j, (P j).totalDegree ≤ r) ∧ Three n h s g ∧
    ∀ x, E x ↔ (∀ j, value (P j) x = 0) ∧ g x = 0

def Covers (n h s r w : ℕ) (E : Fin w → Point n → Prop) : Prop :=
  (∀ i, Mixed n h s r (E i)) ∧ ∀ x : Point n, (∃ i, E i x) ↔ n ≤ 2*x.card

/-- The Boolean input vector of a point. -/
def bits (x : Point n) : Fin n → Bool := fun i => decide (i ∈ x)

/-- A term whose ternary part is a circuit of the standard model: NOT gates
and unbounded AND, OR and MOD 3 gates with any accepting set, with reuse of
wires. The term accepts at a simultaneous zero of the binary polynomials on
which the circuit outputs true. Only the AND and OR gates are counted. -/
def CircuitTerm (n h s r : ℕ) (E : Point n → Prop) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Poly n 2) (C : Core.Complexity.ACC.Circuit 3 n),
    (∀ j, (P j).totalDegree ≤ r) ∧ C.depth ≤ h ∧ C.andOrCount ≤ s ∧
    ∀ x, E x ↔ (∀ j, value (P j) x = 0) ∧ C.eval (bits x) = true

def CircuitCovers (n h s r w : ℕ) (E : Fin w → Point n → Prop) : Prop :=
  (∀ i, CircuitTerm n h s r (E i)) ∧ ∀ x : Point n, (∃ i, E i x) ↔ n ≤ 2*x.card

/-- One unit of exponential decay after r binary differences.
This equals 1638400 times the square of 2^r times d. -/
def block (r d : ℕ) : ℕ := 1638400 * (2^r*d)^2

/-- Explicit size and degree regime. -/
structure Regime (n r d b : ℕ) : Prop where
  hd : 1 ≤ d
  room : (2*b+5) * (2 * block r d) ≤ n


end TruthMines.MixedCut
