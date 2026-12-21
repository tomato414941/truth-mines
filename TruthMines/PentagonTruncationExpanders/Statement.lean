module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Rat.Defs

public section

namespace TruthMines.PentagonTruncationExpanders

universe u v

open SimpleGraph

/-- A vertex-disjoint patch replacement with one specified physical link
per quotient edge. The patch of a quotient vertex is a connected fiber. -/
structure Replacement {V : Type u} {W : Type v} (H : SimpleGraph V) (G : SimpleGraph W) where
  owner : W → V
  port : H.Dart → W
  owner_port (e : H.Dart) : owner (port e) = e.fst
  link (e : H.Dart) : G.Adj (port e) (port e.symm)
  patch_connected (x : V) : (G.induce {w | owner w = x}).Connected
  link_complete (a b : W) : G.Adj a b →
    owner a = owner b ∨ ∃ e : H.Dart, port e = a ∧ port e.symm = b

namespace Replacement

variable {V : Type u} {W : Type v} {H : SimpleGraph V} {G : SimpleGraph W}

/-- Shorter and longer simple routes with increment one or two, both
inside the indicated patch. -/
def Flexible (I : Replacement H G) (e f : H.Dart) : Prop :=
  ∃ p q : G.Walk (I.port e) (I.port f),
    p.IsPath ∧ q.IsPath ∧
      (∀ w ∈ p.support, I.owner w = e.fst) ∧
      (∀ w ∈ q.support, I.owner w = e.fst) ∧
      (q.length = p.length + 1 ∨ q.length = p.length + 2)

/-- At any choice of three distinct incident quotient edges, some pair
can be used to switch lengths. A fixed pair need not be flexible. -/
def TripleFlexible (I : Replacement H G) : Prop :=
  ∀ e f g : H.Dart, e.fst = f.fst → e.fst = g.fst →
    e ≠ f → f ≠ g → e ≠ g →
    I.Flexible e f ∨ I.Flexible f g ∨ I.Flexible e g

def Bounded (I : Replacement H G) [DecidableEq V] [Fintype W] (B : ℕ) : Prop :=
  ∀ x, (Finset.univ.filter fun w : W => I.owner w = x).card ≤ B

end Replacement

/-- An outward oriented edge counts exactly once in an undirected cut. -/
def EdgeExpansion {V : Type u} (H : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] (α : ℚ) : Prop :=
  ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
    α * S.card ≤ ((Finset.univ.filter fun e : H.Dart =>
      e.fst ∈ S ∧ e.snd ∉ S).card : ℚ)

/-- Prescribed exact even lengths in triple-flexible replacements.
This is the target proposition, not a proved theorem. The volume
condition leaves space for disjoint tree pools and all connectors. -/
def TargetConjecture : Prop :=
  ∀ (V : Type u) (W : Type v) [Fintype V] [DecidableEq V] [Fintype W],
    ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (G : SimpleGraph W)
      (I : Replacement H G) (B Δ R q S : ℕ) (α : ℚ),
      let n := Fintype.card V
      let D := 2 * R
      let w := B * (D + 1)
      let K := 8 * w + 2 * B + 1
      let t := 1 + (2 * D + 1) * (1 + Δ * S)
      2 ≤ n → 2 ≤ B → 0 < Δ → 0 < R → 0 < α →
      (∀ x, H.degree x ≤ Δ) → EdgeExpansion H α →
      I.Bounded B → I.TripleFlexible →
      (n : ℚ) ≤ (1 + α / (4 * Δ)) ^ R →
      q % 2 = 0 → 2000 * w ^ 2 ≤ q →
      ((4096 * Δ * (D + 1) * (K + 1) * (4 * q) : ℕ) : ℚ) ≤ α * S →
      ((64 * Δ * (3 * K + 2) * t : ℕ) : ℚ) ≤ α * n →
      ∃ x : W, ∃ c : G.Walk x x, c.IsCycle ∧ c.length = q

end TruthMines.PentagonTruncationExpanders
