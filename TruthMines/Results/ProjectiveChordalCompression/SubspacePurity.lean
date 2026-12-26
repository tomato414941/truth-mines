module

public import TruthMines.Results.ProjectiveChordalCompression.CollidingEnsembles
import Mathlib.Tactic

/-! Purity in an arbitrary real subspace, by pairing against its orthogonal
projector. Only the actual supporting dimension, not the ensemble size, enters. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression

open scoped BigOperators InnerProductSpace

private noncomputable def basisUnit {k : ℕ} (U : Submodule ℝ (Coord k))
    (i : Fin (Module.finrank ℝ U)) : UnitVector k :=
  ⟨(stdOrthonormalBasis ℝ U i : U), by
    rw [Metric.mem_sphere,dist_zero_right]
    change ‖((stdOrthonormalBasis ℝ U) i : U)‖ = 1
    exact (stdOrthonormalBasis ℝ U).orthonormal.norm_eq_one i⟩

private noncomputable def frameProjector {k : ℕ} (U : Submodule ℝ (Coord k)) : Frobenius k :=
  ∑ i, projector (basisUnit U i)

private theorem projector_inner_frame {k : ℕ} (U : Submodule ℝ (Coord k)) (v : UnitVector k)
    (hv : (v : Coord k) ∈ U) : ⟪projector v, frameProjector U⟫_ℝ = 1 := by
  let v' : U := ⟨v,hv⟩
  simp only [frameProjector,inner_sum,projector_inner]
  change ∑ i, ⟪v', stdOrthonormalBasis ℝ U i⟫_ℝ ^ 2 = 1
  rw [(stdOrthonormalBasis ℝ U).sum_sq_inner_left]
  change ‖(v : Coord k)‖ ^ 2 = 1
  rw [unitVector_norm,one_pow]

private theorem frame_norm_sq {k : ℕ} (U : Submodule ℝ (Coord k)) :
    ‖frameProjector U‖^2 = (Module.finrank ℝ U : ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; unfold frameProjector
  rw [sum_inner]
  have hj (i : Fin (Module.finrank ℝ U)) : ⟪projector (basisUnit U i), frameProjector U⟫_ℝ = 1 :=
    projector_inner_frame U _ (stdOrthonormalBasis ℝ U i).property
  simp [hj]

/-- The mean projector of a probability ensemble supported on a (p)-plane has
squared Frobenius norm at least (1/p), stated without division at dimension zero. -/
theorem supporting_rank_mul_purity {k : ℕ} {ι : Type*} [Fintype ι]
    (U : Submodule ℝ (Coord k)) (u : ι → UnitVector k) (hu : ∀ i, (u i : Coord k) ∈ U)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    1 ≤ (Module.finrank ℝ U : ℝ) * ‖Moments.mean w (fun i => projector (u i))‖^2 := by
  let A := Moments.mean w (fun i => projector (u i))
  have hpair : ⟪A, frameProjector U⟫_ℝ = 1 := by
    simpa only [A,Moments.mean,sum_inner,real_inner_smul_left,projector_inner_frame U _ (hu _),
      mul_one] using hw
  have hcs := real_inner_le_norm A (frameProjector U)
  rw [hpair] at hcs
  have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hcs
  rw [← sq, ← sq, mul_pow,frame_norm_sq] at hsq
  simpa only [one_pow,mul_comm] using hsq

end TruthMines.Results.ProjectiveChordalCompression
