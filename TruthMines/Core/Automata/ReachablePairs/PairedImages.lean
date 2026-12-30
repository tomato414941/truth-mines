module

public import TruthMines.Core.Automata.SubsetReset.NoTriple
public import TruthMines.Core.Combinatorics.PairedFiberAgreement.Fibers

/-!
# Images of short words

Let a short word `v` have minimum rank at its time scale, with only a small
possible further loss of rank on a longer scale. Under the no-triple hypothesis
we can pair the inputs in every double fiber of `v`. The images of short
extensions of `v` then satisfy both conditions of `Sparse`.

For the degree bound we first steer a doubled output to a chosen input, then
replay the extended word. This makes any specified point of its image a doubled
output, at the cost of omitting only a few points of that image.
-/

@[expose] public section

open TruthMines.Core.Automata
open Finset
open TruthMines.Core.Combinatorics.FiniteRelationCounting
open scoped Classical

open TruthMines.Core.Automata.SubsetReset

open TruthMines.Core.Combinatorics.PairedFiberAgreement

namespace TruthMines.Core.Automata.ReachablePairs

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

variable {A : Automaton Q α} {v : List α} {x : Q} {T : ℕ}

/-- If the maximum corank grows by only `r`, all the short extensions meet almost
every fiber, and all their vertices have small internal degree. -/
lemma sparse_extensions [Nonempty Q] (hsc : A.IsStronglyConnected)
    (h : NoTriple A T) {P t L r : ℕ} (ht : 2*L + Fintype.card Q + 3*P + t ≤ T)
    (hslow : A.maxCorankAtLength (2*L + Fintype.card Q + 2*P) ≤
      A.maxCorankAtLength L + r)
    (hv : v.length ≤ L) (hc : #(A.image univ v) + A.maxCorankAtLength L = Fintype.card Q)
    (hx : Doubled A v x) {m : Q → Q}
    (hf : ∀ a b, A.eval a v = A.eval b v → b = a ∨ b = m a)
    (u : List α) (hu : u.length ≤ 2*P) :
    Sparse (A.AreMergedWithin (t+P)) m (2*r) (A.image (A.image univ v) u) := by
  let R := A.image univ v
  let X := A.image R u
  have hrank (w : List α) (hw : w.length ≤ 2*L + Fintype.card Q + 2*P) :
      R.card ≤ #(A.image univ w) + r := by
    have := (A.corank_le_maxCorankAtLength hw).trans hslow
    change R.card + _ = _ at hc
    omega
  constructor
  · refine (missed_bound (h v (by omega)) hf X).trans (Nat.mul_le_mul_left 2 ?_)
    change R.card - #(A.image X v) ≤ r
    have hret := hrank ((v ++ u) ++ v) (by simp only [List.length_append]; omega)
    rw [A.image_append, A.image_append] at hret
    exact Nat.sub_le_iff_le_add'.mpr hret
  · intro y hy
    obtain ⟨z, _, hzy⟩ := A.mem_image.mp (show y ∈ A.image univ (v ++ u) by
      rwa [A.image_append])
    obtain ⟨b, hb, hxb⟩ := A.exists_word_le_pred_card hsc x z
    let w := (v ++ b) ++ (v ++ u)
    have hw : w.length ≤ 2*L + Fintype.card Q + 2*P := by
      simp only [w, List.length_append]
      omega
    have hd : Doubled A w y := by
      have hd' := (hx.append b).append (v ++ u)
      rwa [hxb, hzy] at hd'
    have hsub : bipartiteAbove (A.AreMergedWithin (t+P)) X y ⊆ X \ A.image univ w := by
      intro q hq
      obtain ⟨hq, he⟩ := (mem_bipartiteAbove _).mp hq
      exact mem_sdiff.mpr ⟨hq, fun hq' => h.no_third hd (by omega) hq' he⟩
    have hwX : A.image univ w ⊆ X := by
      have hi := A.image_univ_append_subset (v ++ b) (v ++ u)
      rwa [A.image_append univ v u] at hi
    apply (card_le_card hsub).trans
    rw [card_sdiff_of_subset hwX]
    have hX : X.card ≤ R.card := A.card_image_le R u
    have := hrank w hw
    omega

end TruthMines.Core.Automata.ReachablePairs
