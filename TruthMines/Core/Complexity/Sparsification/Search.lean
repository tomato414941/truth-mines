module

public import TruthMines.Core.Complexity.Sparsification.Theorem
public import Mathlib.Data.Nat.Choose.Basic

/-! Finite search for the IPZ priority rule, with a polynomial bound on
the number of candidate hearts. The search never enumerates all
subsets of the complete variable universe. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.Sparsification

universe u

open scoped BigOperators Classical
open Finset

variable {X : Type*} [DecidableEq X]

/-- The recorded tree is a legal execution of the finite candidate
search. At each leaf the candidate set is empty; at a branch the
selected candidate occurs in that set and has minimum priority. -/
noncomputable def Tree.candidateTrace {threshold : ℕ → ℕ} {F : ClauseFamily X}
    (k : ℕ) : Tree threshold F → Prop
  | .leaf f _ => candidates f threshold k = ∅
  | @Tree.branch _ _ _ f w _ h p =>
      (w.j, w.i, w.heart) ∈ candidates f threshold k ∧
      (∀ a ∈ candidates f threshold k,
        candidatePriority k (w.j, w.i, w.heart) ≤ candidatePriority k a) ∧
      h.candidateTrace k ∧ p.candidateTrace k

theorem Tree.candidateTrace_valid {threshold : ℕ → ℕ} {F : ClauseFamily X}
    (T : Tree threshold F) (hpos : ∀ i, 0 < threshold i) (k : ℕ)
    (hw : ∀ c ∈ F, c.card ≤ k) : T.candidateTrace k := by
  induction T with
  | leaf f hn =>
      apply not_nonempty_iff_eq_empty.mp
      exact fun h => hn ((candidates_nonempty_iff f threshold k hw hpos).mp h)
  | branch w hcw h p hh hp =>
      have childWidth (b : FlowerBranch) (c : Finset X) (hc : c ∈ w.child b) :
          c.card ≤ k := by
        rcases mem_union.mp (prune_subset _ hc) with hc | hc
        · exact hw c hc
        · obtain ⟨d, hd, hcd⟩ := w.added_proper_source (hpos _) b hc
          exact (card_le_card hcd.le).trans (hw d hd)
      refine ⟨w.mem_candidates (hpos _) k hw, ?_, hh (childWidth .heart),
        hp (childWidth .petals)⟩
      intro a ha
      have hw' := w.mem_candidates (hpos _) k hw
      have hwi := mem_range.mp (mem_product.mp (mem_product.mp (mem_filter.mp hw').1).2).1
      have hai := mem_range.mp (mem_product.mp (mem_product.mp (mem_filter.mp ha).1).2).1
      exact (candidatePriority_le_iff k (w.j,w.i,w.heart) a (by simpa using Nat.le_of_lt_succ hwi)
        (Nat.le_of_lt_succ hai)).mpr (hcw (flowerOfCandidate _ _ a (mem_filter.mp ha).2))



section Work

variable [Fintype X]

/-- Crude uniform polynomial bound on all current clause families of
width at most k, even before sparsification (duplicates are absent). -/
def familyBudget (X : Type*) [Fintype X] (k : ℕ) : ℕ :=
  (k + 1) * (Fintype.card X + 1) ^ k

theorem family_card_le (F : ClauseFamily X) (k : ℕ) (hw : ∀ c ∈ F, c.card ≤ k) :
    F.card ≤ familyBudget X k := by
  classical
  have hs : F ⊆ (range (k + 1)).biUnion (fun n => (univ : Finset X).powersetCard n) := by
    intro c hc
    exact mem_biUnion.mpr ⟨c.card, mem_range.mpr (Nat.lt_succ_of_le (hw c hc)),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ ∑ n ∈ range (k + 1), ((univ : Finset X).powersetCard n).card := card_biUnion_le
    _ ≤ ∑ _ ∈ range (k + 1), (Fintype.card X + 1) ^ k := by
      apply sum_le_sum
      intro n hn
      rw [card_powersetCard, card_univ]
      calc
        _ ≤ (Fintype.card X)^n := Nat.choose_le_pow _ _
        _ ≤ (Fintype.card X + 1)^n := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hn; omega)
    _ = _ := by simp [familyBudget]

/-- Count all candidate triples before validity filtering, including
the rejected candidates, so no search cost is hidden by filtering. -/
noncomputable def candidateSlots (F : ClauseFamily X) (k : ℕ) : ℕ :=
  ((range (k + 1)) ×ˢ ((range (k + 1)) ×ˢ candidateHearts F)).card

theorem candidateSlots_le (F : ClauseFamily X) (k : ℕ) (hw : ∀ c ∈ F, c.card ≤ k) :
    candidateSlots F k ≤ (k + 1) * (k + 1) * (familyBudget X k * 2 ^ k) := by
  unfold candidateSlots
  simp only [card_product, card_range]
  have hh := (candidateHearts_card F k hw).trans (Nat.mul_le_mul_right _ (family_card_le F k hw))
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)).trans_eq (by ring)

/-- A charged unit is a bounded-width set comparison or a clause
inspection. Budget both child prunings (each unpruned child has
at most 2*|F|+1 clauses), raw heart generation and pairwise de-duplication
(at most |F|*2^k raw hearts), and all candidate inspections and priority
comparisons, not merely a successful flower. -/
noncomputable def nodeSearchWork (F : ClauseFamily X) (k : ℕ) : ℕ :=
  16 * (F.card + 1) ^ 2 + (F.card * 2 ^ k + 1) ^ 2 +
    candidateSlots F k * (F.card + 2)

def nodeWorkBudget (X : Type*) [Fintype X] (k : ℕ) : ℕ :=
  16 * (familyBudget X k + 1)^2 + (familyBudget X k * 2^k + 1)^2 +
    ((k + 1) * (k + 1) * (familyBudget X k * 2^k)) * (familyBudget X k + 2)

theorem nodeSearchWork_le (F : ClauseFamily X) (k : ℕ) (hw : ∀ c ∈ F, c.card ≤ k) :
    nodeSearchWork F k ≤ nodeWorkBudget X k := by
  unfold nodeSearchWork nodeWorkBudget
  have hf := family_card_le F k hw
  have hc := candidateSlots_le F k hw
  gcongr

/-- Total combinatorial work of the selected tree is at most a
polynomial in the universe size, times its leaf bound. This counts
all local scans and comparisons, not just successful flowers. -/
theorem Tree.totalSearchWork_le {threshold : ℕ → ℕ} {F : ClauseFamily X}
    (T : Tree threshold F) (hpos : ∀ i, 0 < threshold i)
    (k : ℕ) (hw : ∀ p ∈ F, p.card ≤ k) :
    (T.nodeFamilies.map (fun G => nodeSearchWork G k)).sum ≤
      2 * T.leaves.length * nodeWorkBudget X k := by
  have hsum (L : List (ClauseFamily X)) (hL : ∀ G ∈ L, G ∈ T.nodeFamilies) :
      (L.map (fun G => nodeSearchWork G k)).sum ≤ L.length * nodeWorkBudget X k := by
    induction L with
    | nil => simp
    | cons G L ih =>
        have hG := nodeSearchWork_le G k (T.node_width hpos k hw (hL G List.mem_cons_self))
        have hR := ih (fun G hG => hL G (List.mem_cons_of_mem _ hG))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  exact (hsum T.nodeFamilies (fun _ h => h)).trans
    (Nat.mul_le_mul_right _ (T.nodes_le_leaves.trans (Nat.sub_le _ _)))


/-- Uniform quantitative tree bound and total charge for the actual
weak-flower search. The finite local search at each node is bounded
by nodeWorkBudget, and this is a polynomial for fixed k. -/
theorem ipz_tree_search_bound (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 1 < a ∧
      ∀ (X : Type u) [Fintype X] [DecidableEq X], ∀ F : ClauseFamily X,
        (∀ c ∈ F, c.card ≤ k) → (∀ c ∈ F, c.Nonempty) →
        ∃ T : Tree (thresholdFor a) (prune F),
          T.candidateTrace k ∧
          (T.leaves.length : ℝ) ≤ Real.exp (ε * Fintype.card X) ∧
          (((F.card + 1)^2 + (T.nodeFamilies.map (fun G => nodeSearchWork G k)).sum : ℕ) : ℝ) ≤
            3 * Real.exp (ε * Fintype.card X) * nodeWorkBudget X k := by
  obtain ⟨a, ha, z, hz, hz1, hr⟩ := exists_small_sparsification_rate k ε hε
  refine ⟨a, ha, ?_⟩
  intro X _ _ F hw hn
  have hpos := thresholdFor_pos (Nat.zero_lt_of_lt ha)
  let T := makeTree (thresholdFor a) hpos k (prune F) (prune_antichain _)
    (fun c hc => hw c (prune_subset _ hc))
  have hT : (T.leaves.length : ℝ) ≤ Real.exp (ε * Fintype.card X) :=
    (T.initial_card_le_exp ha F hw hn z hz hz1).trans (Real.exp_le_exp.mpr (by
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left hr.le (by positivity)))
  refine ⟨T, T.candidateTrace_valid hpos k (fun c hc => hw c (prune_subset _ hc)), hT, ?_⟩
  have h := T.totalSearchWork_le hpos k (fun c hc => hw c (prune_subset _ hc))
  have h' : ((T.nodeFamilies.map (fun G => nodeSearchWork G k)).sum : ℝ) ≤
      2 * (T.leaves.length : ℝ) * nodeWorkBudget X k := by exact_mod_cast h
  have hRoot : (((F.card + 1)^2 : ℕ) : ℝ) ≤ nodeWorkBudget X k := by
    exact_mod_cast (show (F.card + 1)^2 ≤ nodeWorkBudget X k from by
      unfold nodeWorkBudget
      have hF := family_card_le F k hw
      have hP : (F.card + 1)^2 ≤ (familyBudget X k + 1)^2 := by gcongr
      omega)
  have hE : 1 ≤ Real.exp (ε * Fintype.card X) := Real.one_le_exp (by positivity)
  rw [Nat.cast_add]
  calc
    _ ≤ ((nodeWorkBudget X k : ℕ) : ℝ) + 2 * Real.exp (ε * Fintype.card X) * nodeWorkBudget X k :=
      add_le_add hRoot (h'.trans (by gcongr))
    _ ≤ Real.exp (ε * Fintype.card X) * nodeWorkBudget X k +
          2 * Real.exp (ε * Fintype.card X) * nodeWorkBudget X k := by
      have hn : 0 ≤ (nodeWorkBudget X k : ℝ) := by positivity
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hE hn) (le_refl _)
    _ = _ := by ring

end Work

end TruthMines.Core.Complexity.Sparsification
