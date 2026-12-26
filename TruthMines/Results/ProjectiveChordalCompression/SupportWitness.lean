module

public import TruthMines.Results.ProjectiveChordalCompression.ActiveColumns
public import TruthMines.Results.ProjectiveChordalCompression.ColumnRanks
public import TruthMines.Results.ProjectiveChordalCompression.RankBalance
import Mathlib.Tactic

/-! Use the actual positive and negative column dimensions in the finite
second moment bound. The pair extracted has maximum chordal distance. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

open scoped BigOperators InnerProductSpace MatrixOrder CStarAlgebra Classical

private theorem columnUnit_mem {k : ℕ} (A : Square k) (i : ActiveColumn A) :
    (columnUnit A i : Coord k) ∈ columnSpan A :=
  (columnSpan A).smul_mem _ (mem_columnSpan A i)

private theorem active_purity {k : ℕ} (A : Square k) (hA : A ≠ 0) :
    0 < Module.finrank ℝ (columnSpan A) ∧
    1 / (Module.finrank ℝ (columnSpan A) : ℝ) ≤
      ‖Moments.mean (columnWeight A) (fun i => projector (columnUnit A i))‖^2 := by
  have h := supporting_rank_mul_purity (columnSpan A) (columnUnit A) (columnUnit_mem A)
    (columnWeight A) (columnWeight_sum A hA)
  have hp : 0 < Module.finrank ℝ (columnSpan A) := by
    by_contra! hh
    have hz := Nat.eq_zero_of_le_zero hh
    norm_num [hz] at h
  exact ⟨hp,(div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr (by simpa only [mul_comm] using h)⟩

theorem support_witness {k m n : ℕ} (f : Lines k → Coord m)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (A : Square k) (hA : A ≠ 0) (hs : IsSelfAdjoint A)
    (hMass : columnMass A⁺ = columnMass A⁻)
    (hImage : columnImage (fun u => f (lineOf u)) A⁺ = columnImage (fun u => f (lineOf u)) A⁻)
    (hn : Module.finrank ℝ (columnSpan A⁺) + Module.finrank ℝ (columnSpan A⁻) ≤ n) :
    ∃ x y, dist x y^2 = 2 ∧ dist (f x) (f y)^2 ≤
      2 - (n : ℝ) / (((n/2 : ℕ) : ℝ) * (((n+1)/2 : ℕ) : ℝ)) := by
  classical
  obtain ⟨hp,hm⟩ := mass_collision_nonzero hA hs hMass
  have : Nonempty (ActiveColumn A⁺) := nonempty_activeColumn _ hp
  have : Nonempty (ActiveColumn A⁻) := nonempty_activeColumn _ hm
  let g := fun u : UnitVector k => f (lineOf u)
  have he : Moments.mean (columnWeight A⁺) (fun i => g (columnUnit A⁺ i)) =
      Moments.mean (columnWeight A⁻) (fun i => g (columnUnit A⁻ i)) := by
    rw [columnWeight_mean,columnWeight_mean,hMass,hImage]
  have ho (i : ActiveColumn A⁺) (j : ActiveColumn A⁻) :
      ⟪(columnUnit A⁺ i : Coord k),(columnUnit A⁻ j : Coord k)⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (columnUnit_mem _ i)
      (jordan_support_orthogonal A (columnUnit_mem _ j))
  obtain ⟨x,y,hxy,hb⟩ := orthogonal_collision_bound f hf _ _ (columnWeight_pos _ hp)
    (columnWeight_pos _ hm) (columnWeight_sum _ hp) (columnWeight_sum _ hm)
    (columnUnit A⁺) (columnUnit A⁻) ho he
  obtain ⟨hr₁,hu₁⟩ := active_purity _ hp
  obtain ⟨hr₂,hu₂⟩ := active_purity _ hm
  have hcost := reciprocal_rank_sum hr₁ hr₂ hn
  exact ⟨x,y,hxy,by linarith⟩

end TruthMines.Results.ProjectiveChordalCompression
