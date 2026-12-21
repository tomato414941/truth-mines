module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

public section

namespace TruthMines.PentagonTruncationExpanders

open Finset
open scoped BigOperators

section
variable {X L : Type*} [Fintype X] [Fintype L] [DecidableEq L]

/-- Per-level mass comparison bounds the costly prefixes, independently of
branching regularity. When descendants on a level are disjoint, S is the
whole tree order. -/
theorem heavy_prefix_mass (lev : X → L) (mass : X → ℕ) (S u : ℕ)
    (hLayer : ∀ i, (∑ x ∈ univ.filter (fun x => lev x = i), mass x) ≤ S) :
    (univ.filter (fun x => u < mass x)).card * (u + 1) ≤ Fintype.card L * S := by
  calc
    _ = ∑ _x ∈ univ.filter (fun x => u < mass x), (u + 1) := by simp
    _ ≤ ∑ x ∈ univ.filter (fun x => u < mass x), mass x := by
      exact sum_le_sum fun x hx => Nat.succ_le_of_lt (mem_filter.mp hx).2
    _ ≤ ∑ x : X, mass x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ = ∑ i : L, ∑ x ∈ univ.filter (fun x => lev x = i), mass x :=
      (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ ≤ ∑ _i : L, S := sum_le_sum fun i _ => hLayer i
    _ = _ := by simp
end

/-- Deleting vertices outside the protected prefix only removes the union
of at most one small descendant set for each deletion. -/
theorem reachable_mass_after_light_deletions {X : Type*} [DecidableEq X]
    (vertices blocked : Finset X) (desc : X → Finset X) (u : ℕ)
    (hSub : ∀ x ∈ blocked, desc x ⊆ vertices)
    (hLight : ∀ x ∈ blocked, (desc x).card ≤ u) :
    vertices.card ≤ (vertices \ blocked.biUnion desc).card + blocked.card * u := by
  have hd : blocked.biUnion desc ⊆ vertices := by
    intro x hx
    obtain ⟨b, hb, hx'⟩ := mem_biUnion.mp hx
    exact hSub b hb hx'
  have hb := card_biUnion_le_card_mul blocked desc u hLight
  rw [card_sdiff_of_subset hd]
  have := card_le_card hd
  omega

end TruthMines.PentagonTruncationExpanders
