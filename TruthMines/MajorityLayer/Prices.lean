module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite-site hypotheses for the majority layer bound

The external input is a single instance of the Euclidean price theorem and
its copying inequality. See the accompanying note for every specialization.
Sites in order are A = (144,17), B = (-144,17), A' = -A, B' = -B, O = (0,0).
We use the spectral point on this set of width 322, with unused sites
one-dimensional. The triangle price is raised to 322 to avoid fractional
powers. No existence assertion for these prices is made in this file.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype

variable {K : Type} [Field K]

abbrev Triangle (K : Type) := ∀ {A B C : Type}, (A → B → C → K) → ℝ

abbrev Rectangle (K : Type) := ∀ {A B D E : Type}, (A → B → D → E → K) → ℝ

/-- Two copies, with corresponding indices grouped. -/
def square {A B C : Type} (f : A → B → C → K) :
    A × A → B × B → C × C → K :=
  fun a b c => f a.1 b.1 c.1 * f a.2 b.2 c.2

/-- Contraction of two triangles at the origin. -/
def glue {A B D E C : Type} [Fintype C] (f : A → B → C → K) (g : D → E → C → K) :
    A → B → D → E → K :=
  fun a b d e => ∑ c, f a b c * g d e c

/-- Local images of two wires, AO and BO, and a common ABO label. -/
def triangleNet {I J L A B C : Type} [Fintype I] [Fintype J] [Fintype L]
    (x : I → J → A → K) (y : L → J → B → K) (z : I → L → J → C → K) :
    A → B → C → K :=
  fun a b c => ∑ i, ∑ l, ∑ j, x i j a * y l j b * z i l j c

/-- Local images of the wires AB, BA' and AB'. -/
def treeNet {I J L A B D E : Type} [Fintype I] [Fintype J] [Fintype L]
    (x : I → L → A → K) (y : I → J → B → K) (z : J → D → K) (w : L → E → K) :
    A → B → D → E → K :=
  fun a b d e => ∑ i, ∑ j, ∑ l, x i l a * y i j b * z j d * w l e

/-- Copy the common label of the first and third legs to the other two. -/
noncomputable def copyOdd {I A B D E : Type} (u : A → I)
    (f : A → B → D → E → K) : A → B × I → D → E × I → K := by
  classical
  exact fun a b d e => if b.2 = u a ∧ e.2 = u a then f a b.1 d e.1 else 0

/-- Copy the common label of the second and fourth legs to the other two. -/
noncomputable def copyEven {I A B D E : Type} (v : B → I)
    (f : A → B → D → E → K) : A × I → B → D × I → E → K := by
  classical
  exact fun a b d e => if a.2 = v b ∧ d.2 = v b then f a.1 b d.1 e else 0

/-- The only external assumptions. All inequalities apply to arbitrary
finite arrays, independently of any circuit, layer, phase or code. -/
structure PlanarLaws (T : Triangle K) (R : Rectangle K) : Prop where
  triangle_nonneg {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → K) : 0 ≤ T f
  rectangle_nonneg {A B D E : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    (f : A → B → D → E → K) : 0 ≤ R f
  square_eq {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → K) : T (square f) = T f ^ 2
  triangle_le {I J L A B C : Type} [Fintype I] [Fintype J] [Fintype L]
    [Fintype A] [Fintype B] [Fintype C]
    (x : I → J → A → K) (y : L → J → B → K) (z : I → L → J → C → K) :
    T (triangleNet x y z) ≤ ((card I : ℝ) * card L) ^ 145 * (card J : ℝ) ^ 289
  glue_le {A B D E C : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E] [Fintype C]
    (f : A → B → C → K) (g : D → E → C → K) :
    R (glue f g) ^ 322 ≤ T f * T g
  add_le {A B D E : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    (f g : A → B → D → E → K) : R (f + g) ≤ R f + R g
  sum_le {I A B D E : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    (f : I → A → B → D → E → K) : R (∑ i, f i) ≤ ∑ i, R (f i)
  tree_le {I J L A B D E : Type} [Fintype I] [Fintype J] [Fintype L]
    [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    (x : I → L → A → K) (y : I → J → B → K) (z : J → D → K) (w : L → E → K) :
    R (treeNet x y z w) ^ 322 ≤ (card I : ℝ) ^ 288 * ((card J : ℝ) * card L) ^ 34
  copy_odd_le {I A B D E : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    (u : A → I) (v : D → I) (f : A → B → D → E → K)
    (h : ∀ a b d e, f a b d e ≠ 0 → u a = v d) :
    R (copyOdd u f) ^ 322 ≤ R f ^ 322 * (card I : ℝ) ^ 32
  copy_even_le {I A B D E : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    (u : B → I) (v : E → I) (f : A → B → D → E → K)
    (h : ∀ a b d e, f a b d e ≠ 0 → u b = v e) :
    R (copyEven u f) ^ 322 ≤ R f ^ 322 * (card I : ℝ) ^ 32
  diagonal_le {I A B D E : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    (f : A → B → D → E → K) (a : I → A) (b : I → B) (d : I → D) (e : I → E)
    (h : ∀ i j l m, f (a i) (b j) (d l) (e m) ≠ 0 ↔ i = j ∧ i = l ∧ i = m) :
    (card I : ℝ) ≤ R f

/-- A finite consequence of the external Euclidean price and copying theorems. -/
def HasPlanarPrices (K : Type) [Field K] : Prop :=
  ∃ (T : Triangle K) (R : Rectangle K), PlanarLaws T R

end TruthMines.MajorityLayer
