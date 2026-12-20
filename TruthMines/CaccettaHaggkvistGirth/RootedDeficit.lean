import TruthMines.CaccettaHaggkvistGirth.DigraphGirth
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The rooted four-cycle-free deficit problem

The target is stated, not assumed: no theorem in this file asserts the
universal inequality. Its equality construction and layer bookkeeping are
separate from the unfinished proof of the bound.
-/

set_option autoImplicit false

namespace TruthMines.CaccettaHaggkvistGirth
namespace Digraph

variable {V : Type*}

/-- Distinct vertices with no arc in either direction. -/
def nonAdjacentPair (D : Digraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x

/-- The underlying independence number is at most three. -/
def noIndependentFour (D : Digraph V) : Prop :=
  ∀ x y z t : V,
    D.nonAdjacentPair x y → D.nonAdjacentPair x z → D.nonAdjacentPair x t →
    D.nonAdjacentPair y z → D.nonAdjacentPair y t → ¬ D.nonAdjacentPair z t

/-- The out-neighborhood of the specified root contains no independent triple. -/
def noIndependentThreeOut (D : Digraph V) (a : V) : Prop :=
  ∀ x y z : V, D.Adj a x → D.Adj a y → D.Adj a z →
    D.nonAdjacentPair x y → D.nonAdjacentPair x z → ¬ D.nonAdjacentPair y z

variable [Fintype V] [DecidableEq V]

/-- Vertices at directed distance exactly two from the root. -/
def strictSecondOut (D : Digraph V) [DecidableRel D.Adj] (a : V) : Finset V :=
  ((D.outNeighbors a).biUnion D.outNeighbors) \ insert a (D.outNeighbors a)

@[simp] theorem mem_strictSecondOut {D : Digraph V} [DecidableRel D.Adj] {a z : V} :
    z ∈ D.strictSecondOut a ↔ (∃ u, D.Adj a u ∧ D.Adj u z) ∧ z ≠ a ∧ ¬ D.Adj a z := by
  simp [strictSecondOut, not_or, and_assoc]

/-- Natural multiplicity of a finite set of vertices. Taking every weight to
be one recovers ordinary vertex counts. -/
def mass (w : V → ℕ) (s : Finset V) : ℕ := ∑ v ∈ s, w v

/-- A neighbor's out-neighborhood splits between the first two strict layers
when the root edge does not lie in a digon. -/
theorem outNeighbors_subset_two_layers {D : Digraph V} [DecidableRel D.Adj] {a x : V}
    (hax : D.Adj a x) (hxa : ¬ D.Adj x a) :
    D.outNeighbors x ⊆ D.outNeighbors a ∪ D.strictSecondOut a := by
  intro y hy
  have hxy : D.Adj x y := mem_outNeighbors.mp hy
  by_cases hay : D.Adj a y
  · exact Finset.mem_union_left _ (mem_outNeighbors.mpr hay)
  · have hya : y ≠ a := fun h => hxa (h ▸ hxy)
    exact Finset.mem_union_right _ (mem_strictSecondOut.mpr ⟨⟨x, hax, hxy⟩, hya, hay⟩)

/-- A deficit in the strict second layer forces the same amount of first-layer
output at *every* first-layer vertex. No independence restriction is needed. -/
theorem deficit_le_internal_mass {D : Digraph V} [DecidableRel D.Adj]
    (w : V → ℕ) {a x : V} {d s : ℕ} (hax : D.Adj a x) (hxa : ¬ D.Adj x a)
    (hmin : d ≤ mass w (D.outNeighbors x)) (hdef : mass w (D.strictSecondOut a) + s ≤ d) :
    s ≤ mass w (D.outNeighbors x ∩ D.outNeighbors a) := by
  let T := D.outNeighbors x ∩ D.outNeighbors a
  let A := D.strictSecondOut a
  have hsub : D.outNeighbors x ⊆ T ∪ A := by
    intro y hy
    rcases Finset.mem_union.mp (outNeighbors_subset_two_layers hax hxa hy) with hy' | hy'
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hy'⟩)
    · exact Finset.mem_union_right _ hy'
  have hmono : mass w (D.outNeighbors x) ≤ mass w (T ∪ A) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hdis : Disjoint T A := by
    rw [Finset.disjoint_left]
    intro y hy hya
    exact (mem_strictSecondOut.mp hya).2.2 (mem_outNeighbors.mp (Finset.mem_inter.mp hy).2)
  have hsplit : mass w (T ∪ A) = mass w T + mass w A := Finset.sum_union hdis
  change mass w A + s ≤ d at hdef
  change s ≤ mass w T
  omega

end Digraph

/-- **Unproved draft target.** A four-cycle-free digraph of independence number
at most three, with a minimum-outweight root of local independence number at
most two and a positive strict-second-layer deficit s, has total weight at
least 4d + (16/5)s. Natural weights include the unweighted case. -/
def RootedFourCycleDeficitBound : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (w : V → ℕ) (a : V) (d s : ℕ),
    (∀ v, 0 < w v) → ¬ D.HasCycleAtMost 4 → D.noIndependentFour →
    D.noIndependentThreeOut a →
    (∀ v, d ≤ Digraph.mass w (D.outNeighbors v)) →
    Digraph.mass w (D.outNeighbors a) = d →
    Digraph.mass w (D.strictSecondOut a) + s = d → 0 < s →
    20 * d + 16 * s ≤ 5 * Digraph.mass w Finset.univ

end TruthMines.CaccettaHaggkvistGirth
