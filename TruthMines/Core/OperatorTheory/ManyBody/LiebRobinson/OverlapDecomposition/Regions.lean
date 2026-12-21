module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone.Kernel

@[expose] public section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

/-- Keep exactly those interaction terms contained in the specified region. -/
def restrictRegion (Φ : Interaction d a b) (S : Finset ι) : Interaction d a b where
  term Z r := if Z ⊆ S then Φ.term Z r else 0
  continuousOn_term := by
    intro Z
    by_cases h : Z ⊆ S
    · simpa only [ite_eq_left h] using Φ.continuousOn_term Z
    · simpa only [ite_eq_right h] using
        (continuousOn_const (c := (0 : SpinOp d)) (s := Icc a b))
  isHermitian_term := by
    intro Z r hr
    by_cases h : Z ⊆ S
    · simpa only [ite_eq_left h] using Φ.isHermitian_term Z r hr
    · simpa only [ite_eq_right h] using (Matrix.isHermitian_zero (n := SpinWord d) (α := ℂ))
  supported_term := by
    intro Z r hr
    by_cases h : Z ⊆ S
    · simpa only [ite_eq_left h] using Φ.supported_term Z r hr
    · simpa only [ite_eq_right h] using (supportedOn_zero (d := d) Z)

/-- The Hamiltonian of a restriction is the sum over the region's subsets. -/
theorem restrictRegion_hamiltonian (Φ : Interaction d a b) (S : Finset ι) (r : ℝ) :
    (restrictRegion Φ S).hamiltonian r = ∑ Z ∈ S.powerset, Φ.term Z r := by
  change (∑ Z ∈ (Finset.univ : Finset ι).powerset,
    if Z ⊆ S then Φ.term Z r else 0) = _
  rw [← Finset.sum_filter]
  congr 1
  ext Z
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]

theorem restrictRegion_pairStrength_le (Φ : Interaction d a b) (S : Finset ι)
    (i j : ι) (r : ℝ) : (restrictRegion Φ S).pairStrength i j r ≤ Φ.pairStrength i j r := by
  unfold Interaction.pairStrength
  apply Finset.sum_le_sum
  intro Z _
  by_cases h : Z ⊆ S
  · simp only [restrictRegion, ite_eq_left h, le_refl]
  · by_cases h' : i ∈ Z ∧ j ∈ Z <;> simp [restrictRegion, h, h']

/-- Term supports that meet both sides of a cut and lie in their union. -/
def boundarySupports (S T : Finset ι) : Finset (Finset ι) :=
  (S ∪ T).powerset.filter fun Z => ¬Z ⊆ S ∧ ¬Z ⊆ T

omit [Fintype ι] in
theorem mem_boundarySupports {S T Z : Finset ι} :
    Z ∈ boundarySupports S T ↔ Z ⊆ S ∪ T ∧ ¬Z ⊆ S ∧ ¬Z ⊆ T := by
  simp only [boundarySupports, Finset.mem_filter, Finset.mem_powerset]

/-- Supports remaining when the interaction restricted to the overlap is
subtracted from the restriction to the left region and the overlap. -/
def leftSupports (A B : Finset ι) : Finset (Finset ι) :=
  (A ∪ B).powerset.filter fun Z => ¬Z ⊆ B

theorem left_hamiltonian_difference (Φ : Interaction d a b) (A B : Finset ι) (r : ℝ) :
    (restrictRegion Φ (A ∪ B)).hamiltonian r - (restrictRegion Φ B).hamiltonian r =
      ∑ Z ∈ leftSupports A B, Φ.term Z r := by
  rw [restrictRegion_hamiltonian, restrictRegion_hamiltonian, leftSupports, Finset.sum_filter]
  have hfilter : (A ∪ B).powerset.filter (fun Z => Z ⊆ B) = B.powerset := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.trans Finset.subset_union_right, h⟩⟩
  have hsum : (∑ Z ∈ (A ∪ B).powerset, if Z ⊆ B then Φ.term Z r else 0) =
      ∑ Z ∈ B.powerset, Φ.term Z r := by
    rw [← Finset.sum_filter, hfilter]
  rw [← hsum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases h : Z ⊆ B <;> simp [h]

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition
