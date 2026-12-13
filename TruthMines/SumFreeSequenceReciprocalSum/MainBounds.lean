module

public import TruthMines.SumFreeSequenceReciprocalSum.GlobalTreeCert
public import TruthMines.SumFreeSequenceReciprocalSum.LiftingAndRestrictedBounds

/-!
# World-Record Upper Bounds on Erdős's Sum-Free Sequence Reciprocal Sum Constants

Combines the pure-kernel sharded branch-and-bound certificates (`GlobalTreeCert`,
`RestrictedTreeCert`), the difference-clique and centered `2A`-telescoping tail envelope
(`CliqueAndChainBounds`, `BranchAndBoundSoundness`, `GlobalSliceSoundness`), and the infinite
doubling tail completion (`LiftingAndRestrictedBounds`) to establish:

* **Global Sum-Free Reciprocal Constant (`a₁ ≥ 1`)**:
  `sumFreeReciprocalConstant ≤ 67 / 25 = 2.68` (`finsetReciprocalSum F < 67 / 25` for every
  finite positive sum-free set `F`), strictly improving Shi-Chun Yang
  (*Bull. Aust. Math. Soc.* 91(3), 2015, `< 2.8570`) by `0.177`, J. D. Wu (2014, `< 2.909`),
  Y.-G. Chen (2013, `< 3.007`), and E. Levine and J. O'Sullivan (1977, `< 4`).
* **Restricted Sum-Free Reciprocal Constant (`a₁ ≥ 2`)**:
  `sumFreeReciprocalConstantGe2 ≤ 43 / 20 = 2.15` (`finsetReciprocalSum F < 43 / 20` for every
  finite `a₁ ≥ 2` sum-free set `F`), strictly improving J. D. Wu (2014, `< 2.526`) by `0.376`.
* **Universal Summability, Finite Non-Attainment, and Finite-Supremum Equivalence**:
  Every positive sum-free set `A ⊆ ℕ⁺` has summable reciprocals bounded by `67 / 25`, no finite
  sum-free set attains `sumFreeReciprocalConstant`, and `sumFreeReciprocalConstant` coincides
  with the supremum over all finite positive sum-free sets.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-- **Global Finite Sum-Free Upper Bound**:
Every finite positive sum-free set `F : Finset ℕ` satisfies
`finsetReciprocalSum F < 67 / 25 = 2.68`. -/
theorem finsetReciprocalSum_lt_67_div_25
    {F : Finset ℕ} (hF : IsPositiveSumFreeFinset F) :
    finsetReciprocalSum F < (67 : ℝ) / 25 := by
  have hraw := finsetReciprocalSum_lt_global_target hF
  have hnum : (2680000000 : ℝ) / (certScale : ℝ) = (67 : ℝ) / 25 := by
    unfold certScale; norm_num
  rwa [hnum] at hraw

/-- Every positive sum-free set `A ⊆ ℕ⁺` (finite or infinite) has summable reciprocals bounded
above by `67 / 25 = 2.68`. -/
theorem summable_and_setReciprocalSum_le
    {A : Set ℕ} (hA : IsPositiveSumFreeSet A) :
    Summable (fun x : A => (1 : ℝ) / (x.1 : ℝ)) ∧
      setReciprocalSum A ≤ (67 : ℝ) / 25 :=
  summable_and_setReciprocalSum_le_of_finset_le fun _ hF =>
    le_of_lt (finsetReciprocalSum_lt_67_div_25 (hA.finset_subset hF))

/-- Every strictly increasing infinite sum-free sequence `a : ℕ → ℕ` satisfies
`seqReciprocalSum a ≤ 67 / 25 = 2.68`. -/
theorem seqReciprocalSum_le_67_div_25
    {a : ℕ → ℕ} (ha : IsSumFreeSequence a) :
    seqReciprocalSum a ≤ (67 : ℝ) / 25 := by
  rw [ha.seqReciprocalSum_eq_setReciprocalSum_range]
  exact (summable_and_setReciprocalSum_le ha.isPositiveSumFreeSet_range).2

private theorem globalReciprocalValues_nonempty :
    { r : ℝ | ∃ A : Set ℕ, IsPositiveSumFreeSet A ∧ r = setReciprocalSum A }.Nonempty := by
  refine ⟨setReciprocalSum (Set.range (fun k : ℕ => 2 ^ k)),
    Set.range (fun k : ℕ => 2 ^ k), isSumFreeSequence_two_pow.isPositiveSumFreeSet_range, rfl⟩

private theorem globalReciprocalValues_bddAbove :
    BddAbove { r : ℝ | ∃ A : Set ℕ, IsPositiveSumFreeSet A ∧ r = setReciprocalSum A } := by
  refine ⟨(67 : ℝ) / 25, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact (summable_and_setReciprocalSum_le hA).2

/-- **World-Record Global Sum-Free Reciprocal Constant Theorem (`R ≤ 67 / 25 = 2.68`)**:
Strictly improves Shi-Chun Yang (*Bull. Aust. Math. Soc.* 91(3), 2015, `< 2.8570`) by `0.177`,
J. D. Wu (2014, `< 2.909`), Y.-G. Chen (2013, `< 3.007`), and Levine–O'Sullivan (1977, `< 4`). -/
theorem sumFreeReciprocalConstant_le_67_div_25 :
    sumFreeReciprocalConstant ≤ (67 : ℝ) / 25 := by
  unfold sumFreeReciprocalConstant
  refine csSup_le globalReciprocalValues_nonempty ?_
  rintro _ ⟨A, hA, rfl⟩
  exact (summable_and_setReciprocalSum_le hA).2

/-- Strict rational corollaries `< 269 / 100 = 2.69` and `< 2857 / 1000 = 2.8570` (Yang 2015). -/
theorem sumFreeReciprocalConstant_lt_yang_2015 :
    sumFreeReciprocalConstant < (269 : ℝ) / 100 ∧
      sumFreeReciprocalConstant < (2857 : ℝ) / 1000 := by
  have h := sumFreeReciprocalConstant_le_67_div_25
  constructor <;> linarith

/-- Non-attainment by any finite set for `R`: every finite positive sum-free set `K` satisfies
`finsetReciprocalSum K < sumFreeReciprocalConstant`. -/
theorem finsetReciprocalSum_lt_sumFreeReciprocalConstant
    {K : Finset ℕ} (hK : IsPositiveSumFreeFinset K) :
    finsetReciprocalSum K < sumFreeReciprocalConstant := by
  have hcomp := (isPositiveSumFreeSet_sumFreeDoublingCompletion hK).1
  have hsum := (summable_and_setReciprocalSum_le hcomp).1
  have hlt := (finsetReciprocalSum_add_lt_sumFreeDoublingCompletion hsum).2
  have hle : setReciprocalSum (sumFreeDoublingCompletion K) ≤ sumFreeReciprocalConstant :=
    le_csSup globalReciprocalValues_bddAbove ⟨sumFreeDoublingCompletion K, hcomp, rfl⟩
  exact lt_of_lt_of_le hlt hle

/-- Equivalence of `sumFreeReciprocalConstant` with the supremum over all finite positive
sum-free sets `F : Finset ℕ`. -/
theorem sumFreeReciprocalConstant_eq_sSup_finset :
    sumFreeReciprocalConstant =
      sSup { r : ℝ | ∃ F : Finset ℕ, IsPositiveSumFreeFinset F ∧ r = finsetReciprocalSum F } := by
  classical
  let finVals := { r : ℝ | ∃ F : Finset ℕ, IsPositiveSumFreeFinset F ∧ r = finsetReciprocalSum F }
  have hfin_ne : finVals.Nonempty :=
    ⟨finsetReciprocalSum {2, 3}, {2, 3}, isPositiveSumFreeFinsetGe2_pair_two_three.1, rfl⟩
  have hfin_bdd : BddAbove finVals := by
    refine ⟨(67 : ℝ) / 25, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    exact le_of_lt (finsetReciprocalSum_lt_67_div_25 hF)
  apply le_antisymm
  · unfold sumFreeReciprocalConstant
    refine csSup_le globalReciprocalValues_nonempty ?_
    rintro _ ⟨A, hA, rfl⟩
    have hsum := (summable_and_setReciprocalSum_le hA).1
    refine hsum.tsum_le_of_sum_le fun u => ?_
    let F : Finset ℕ := u.image Subtype.val
    have hinj : Set.InjOn (Subtype.val : A → ℕ) (u : Set A) := fun _ _ _ _ h => Subtype.ext h
    have hF_sub : (F : Set ℕ) ⊆ A := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
    have hsum_eq : ∑ x ∈ u, (1 : ℝ) / (x.1 : ℝ) = finsetReciprocalSum F := by
      unfold finsetReciprocalSum; symm
      exact Finset.sum_image fun a ha b hb h => hinj ha hb h
    rw [hsum_eq]
    exact le_csSup hfin_bdd ⟨F, hA.finset_subset hF_sub, rfl⟩
  · refine csSup_le hfin_ne ?_
    rintro _ ⟨F, hF, rfl⟩
    exact le_of_lt (finsetReciprocalSum_lt_sumFreeReciprocalConstant hF)

end TruthMines.SumFreeSequenceReciprocalSum
