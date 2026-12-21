module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition.Regions

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MetricSpace ι]
  {d : ι → ℕ} {a b : ℝ}

/-- Unproved target proposition for Haah–Hastings–Kothari–Low, Lemma 6.
The comparison is for actual time-dependent local Schrödinger propagators;
only the interaction energy across the right cut contributes to the error. -/
noncomputable def PhysicalOverlapGoal (Φ : Interaction d a b) (G : SimpleGraph ι)
    [DecidableRel G.Adj] (D J₀ : ℝ) : Prop :=
  a ≤ b → (∀ i, 0 < d i) → 1 ≤ D → 0 ≤ J₀ →
  (∀ i, ((Finset.univ.filter (G.Adj i)).card : ℝ) ≤ D) →
  (∀ i j, G.Adj i j → dist i j ≤ 1) →
  (∀ r ∈ Icc a b, ∀ i, Φ.pairStrength i i r ≤ J₀) →
  (∀ r ∈ Icc a b, ∀ (Z : Finset ι) (i j : ι), i ∈ Z → j ∈ Z → i ≠ j →
      ¬G.Adj i j → Φ.term Z r = 0) →
  ∀ (A B C : Finset ι), Disjoint A B → Disjoint (A ∪ B) C →
    ∃ UAB UB UBC UABC : ℝ → ℝ → SpinOp d,
      IsPropagator (restrictRegion Φ (A ∪ B)) UAB ∧
      IsPropagator (restrictRegion Φ B) UB ∧
      IsPropagator (restrictRegion Φ (B ∪ C)) UBC ∧
      IsPropagator (restrictRegion Φ (A ∪ B ∪ C)) UABC ∧
      ∀ (t s : ℝ), t ∈ Icc a b → s ∈ Icc a b → s ≤ t →
        ∀ R : ℝ, 0 ≤ R → (∀ x ∈ A, ∀ y ∈ C, R ≤ dist x y) →
          let T := t - s
          ‖UAB t s * star (UB t s) * UBC t s - UABC t s‖ ≤
            (2 + (D + 1) * J₀ * T * Real.exp (24 * J₀ * D * Real.exp 1 * T)) *
              Real.exp (2 - R) *
                (∫ r in s..t, ∑ Z ∈ boundarySupports (A ∪ B) C, ‖Φ.term Z r‖)

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition
