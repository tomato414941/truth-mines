module

public import TruthMines.Results.SymplecticTorus.Statement
import TruthMines.Results.SymplecticTorus.Example
import TruthMines.Results.SymplecticTorus.NoSector

/-!
# Low-degree rigidity for flat hyperkähler quotients

Proof guide for `lowDegrees`. The normal of an age-one fixed locus is a
quaternionic line. Call two such lines neighbors when the squared cosine
of their angle is one quarter.

1. `Scale`, `Angles`, `Twist`, `Cubic` and `Rigidity` use the action on the
   lattice to constrain pairs of lines. For order three, two integral
   isometries on a normal send a shortest vector to points whose squared
   distances from it sum to its squared length. One fixes it, giving a
   central cube on the plane. The pair tests for both parts of degree
   three leave one conjugacy class of involutions. A neighboring pair
   forces connectedness since the two displacements compose to the
   identity on the first normal.
2. `Contraction` through `Fixed` also handle the case when only an
   invariant three-form is given. Contraction with the Kähler bivector
   on one normal produces a nonzero centralizer-fixed covector.
3. `Circuit` through `Transport` use three pairwise neighboring lines.
   The square of the product of the three reflections centralizes the
   middle one. Equality in a sum of squares gives a common projected
   vector up to sign. This also excludes the other intermediate angles
   and forces all the returns to be scalar.
4. `Transfer` through `Minors` extend forms from the normal by summing
   pullbacks. The multiplier on restriction is the sum of squares of the
   return scalars. One more dimension comes from the connected sector.
   In the absence of sectors, `Intertwiner` through `NoSector` bound the
   space of invariant two-forms by six using the symmetric commutant.
5. `FixedDimension` and `UpperCubics` give upper bounds of four by
   displacement and contraction. In `Gain` the difference of two
   evaluations of an averaged wedge is strictly positive. Both
   summands of degree three are therefore nonzero quaternionic spaces.
6. `SumZero` through `Example` realize the reflective case by coordinate
   permutations on the sum-zero torus of three points of a flat
   four-dimensional real torus.
-/

namespace TruthMines.Results.SymplecticTorus

public theorem lowDegrees : Claim.lowDegrees := by
  refine ⟨?_, SumZero.attained⟩
  intro V G _ _ _ _ _ Λ _ _ A hn
  have ht := Action.detected hn
  refine ⟨?_, fun hs => (Action.no_sector hs).2, ?_⟩
  · by_cases hh : ∃ g x, A.sector g x
    · obtain ⟨g,x,hx⟩ := hh
      exact (Action.exact_dimensions ht hx).1
    · push Not at hh
      exact (Action.no_sector hh).1
  intro g x hx
  have hg : A.Mirror g := ⟨x, hx⟩
  obtain ⟨hi,hc,ha⟩ := Action.rigidity ht hg
  obtain ⟨_,h₂,hr⟩ := Action.exact_dimensions ht hx
  obtain ⟨hf,h₃,hu,hs⟩ := Action.third_dim ht hx
  exact ⟨⟨hi, fun y hy => hc _ _ hy hx, fun h y hy => ha h ⟨y,hy⟩⟩, Action.transport ht hg,
    h₂,hf,h₃,hu,hs,hr⟩

end TruthMines.Results.SymplecticTorus
