module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-!
# Regular completion for Sidorenko's inequality

A simple bipartite pattern has equal-sized vertex classes, both indexed by V,
and an edge list E with endpoints l and r. The two classes are disjoint.
One may pad the smaller class with isolated vertices before applying the theorem.
-/

@[expose] public section

open Finset Fintype
open scoped Classical
noncomputable section
namespace RegularSidorenko

variable {X V E P : Type} [Fintype X] [Fintype V] [Fintype E] [Fintype P]

def part (μ : X → ℝ) (W : X → X → ℝ) (l r : E → V) (x y : V → X) : ℝ :=
  (∏ i, μ (x i) * μ (y i)) * ∏ e, W (x (l e)) (y (r e))

def density (μ : X → ℝ) (W : X → X → ℝ) (l r : E → V) : ℝ :=
  ∑ z : (V → X) × (V → X), part μ W l r z.1 z.2

def simple (l r : E → V) := Function.Injective fun e => (l e, r e)

/-- Testing with each singleton indicator recovers each vertex degree. -/
def regular (d : ℕ) (l : E → V) : Prop :=
  ∀ a : V → ℕ, ∑ e, a (l e) = d * ∑ v, a v

/-- The extra list p supplies the missing incidences on one side. -/
def fills (d : ℕ) (l : E → V) (p : P → V) : Prop :=
  ∀ a : V → ℕ, (∑ e, a (l e)) + ∑ j, a (p j) = d * ∑ v, a v

def unitSet (μ : X → ℝ) (d : ℕ) : Set (X → ℝ) :=
  {f | (∀ x, 0 ≤ f x) ∧ ∑ x, μ x * f x ^ d = 1}

def transfer (μ : X → ℝ) (W : X → X → ℝ) (d : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ y, μ y * W x y * f y ^ (d-1)

/-- Strict L^(d/(d-1)) to L^d hypercontractivity away from the constants,
with the nonnegative input written as f^(d-1). -/
def strictHC (μ : X → ℝ) (W : X → X → ℝ) (d : ℕ) : Prop :=
  ∀ f ∈ unitSet μ d, f ≠ 1 → ∑ x, μ x * transfer μ W d f x ^ d < 1

end RegularSidorenko
