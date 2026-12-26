module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.Window

/-! # The two inverse-metric contractions as a sum of squares -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation

namespace Atlas

/-- Apply the columns of the adapted frame in both slots. -/
def inFrame (E B : Mat) (i j : Idx) : ℝ :=
  ∑ a, E a i * ∑ c, E c j * B a c

private theorem one_sum (E : Mat) (v w : Col) :
    ∑ a, ∑ b, (E * Eᵀ) a b * v a * w b =
      ∑ i, (∑ a, E a i*v a) * (∑ b, E b i*w b) := by
  simp only [mul_apply,transpose_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i a => ∑ b, E a i*v a*(E b i*w b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

theorem two_sum (E B : Mat) :
    ∑ a, ∑ b, ∑ c, ∑ d,
      (E * Eᵀ) a b * (E * Eᵀ) c d * B a c * B b d =
      ∑ i, ∑ j, inFrame E B i j ^ 2 := by
  let U (j a : Idx) := ∑ c, E c j * B a c
  have h (a b : Idx) : (∑ c, ∑ d,
      (E * Eᵀ) a b * (E * Eᵀ) c d * B a c * B b d) =
      ∑ j, (E * Eᵀ) a b * U j a * U j b := by
    calc
      _ = (E * Eᵀ) a b * (∑ c, ∑ d, (E * Eᵀ) c d * B a c * B b d) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by
        rw [one_sum]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ (U j a) (U j b)).symm
  simp_rw [h]
  have k (a : Idx) :
      (∑ b, ∑ j, (E * Eᵀ) a b * U j a * U j b) =
        ∑ j, ∑ b, (E * Eᵀ) a b * U j a * U j b := Finset.sum_comm
  simp_rw [k]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => inFrame E B i j ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_sum]
  simp only [sq]
  rfl

end Atlas

end TruthMines.Results.VacuumOpticalContinuation
