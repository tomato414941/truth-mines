module

public import TruthMines.Results.ProjectiveChordalCompression.SymmetricParameter
public import TruthMines.Results.ProjectiveChordalCompression.HomogeneousImage
import Mathlib.Tactic

/-! One antipodal zero gives equality of the image barycentre and total mass,
with optional genuinely odd side conditions on the original test matrix. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

open scoped BigOperators MatrixOrder CStarAlgebra Matrix.Norms.L2Operator

/-- Unnormalized total ensemble mass of the matrix columns. -/
noncomputable def columnMass {k : ℕ} (A : Square k) : ℝ :=
  ∑ j, ‖column A j‖^2

noncomputable def columnImage {k m : ℕ} (g : UnitVector k → Coord m) (A : Square k) : Coord m :=
  ∑ j, homogeneousImage g (column A j)

theorem columnMass_continuous {k : ℕ} : Continuous (@columnMass k) :=
  continuous_finsetSum _ fun j _ => (column_continuous j).norm.pow 2

theorem columnImage_continuous {k m : ℕ} {g : UnitVector k → Coord m} (hg : Continuous g) :
    Continuous (columnImage g) :=
  continuous_finsetSum _ fun j _ => (homogeneousImage_continuous hg).comp (column_continuous j)

/-- The simultaneous constraints are imposed on one nonzero parameter. The
two positive parts are continuous, whereas eigenbases need not be continuous. -/
theorem equal_statistics {k : ℕ} [NeZero k] {J L : Type*} [Fintype J] [Nonempty J] [Fintype L]
    (hc : k*(k+1)/2 = Fintype.card (J ⊕ L) + 1)
    (W : Square k → J → ℝ) (hW : Continuous W)
    (G : Square k → L → ℝ) (hG : Continuous G)
    (hodd : ∀ T, IsSelfAdjoint T → G (-T) = -G T) :
    ∃ A : Square k, A ≠ 0 ∧ IsSelfAdjoint A ∧ W A⁺ = W A⁻ ∧ G A = 0 := by
  let F (T : Square k) : J ⊕ L → ℝ := Sum.elim (W T⁺ - W T⁻) (G T)
  have hp := positivePart_continuous (@symmetricParameter_continuous k)
    symmetricParameter_selfAdjoint
  have hn' := positivePart_continuous (@symmetricParameter_continuous k).neg
    (fun x => (symmetricParameter_selfAdjoint x).neg)
  have hn : Continuous (fun x : SymIndex k → ℝ => (symmetricParameter x)⁻) := by
    simpa only [Pi.neg_apply,CFC.posPart_neg] using hn'
  have hf : Continuous (fun x => F (symmetricParameter x)) := by
    apply continuous_pi
    intro j
    cases j with
    | inl j => exact (continuous_apply j).comp ((hW.comp hp).sub (hW.comp hn))
    | inr j => exact (continuous_apply j).comp (hG.comp symmetricParameter_continuous)
  obtain ⟨A,hA,hs,hf⟩ := symmetric_odd_zero hc F hf (by
    intro T ht
    funext j
    cases j with
    | inl j => simp [F,CFC.posPart_neg,CFC.negPart_neg]
    | inr j => exact congrFun (hodd T ht) j)
  refine ⟨A,hA,hs,funext fun j => sub_eq_zero.mp (congrFun hf (Sum.inl j)),?_⟩
  exact funext fun j => congrFun hf (Sum.inr j)

/-- Broadcast the real Euclidean target coordinates and the scalar mass in the
same family of test functions. -/
noncomputable def weightedStatistics {k m : ℕ} (g : UnitVector k → Coord m) (A : Square k) :
    Option (Fin m) → ℝ
  | none => columnMass A
  | some i => columnImage g A i

theorem weightedStatistics_continuous {k m : ℕ} {g : UnitVector k → Coord m} (hg : Continuous g) :
    Continuous (weightedStatistics g) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact columnMass_continuous
  | some i => exact (PiLp.continuous_apply 2 _ i).comp (columnImage_continuous hg)

end TruthMines.Results.ProjectiveChordalCompression
