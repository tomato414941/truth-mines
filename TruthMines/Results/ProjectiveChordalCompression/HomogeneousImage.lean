module

public import TruthMines.Results.ProjectiveChordalCompression.CollidingEnsembles
import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-! The scaled image of a column, continuously extended across a zero column.
The quadratic weight is precisely its contribution to total ensemble mass. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

noncomputable def normalizedUnit {k : ℕ} (v : Coord k) (hv : v ≠ 0) : UnitVector k :=
  ⟨NormedSpace.normalize v, by
    simpa only [Metric.mem_sphere,dist_zero_right] using NormedSpace.norm_normalize hv⟩

open Classical in
noncomputable def homogeneousImage {k m : ℕ} (g : UnitVector k → Coord m)
    (v : Coord k) : Coord m :=
  if hv : v = 0 then 0 else ‖v‖ ^ 2 • g (normalizedUnit v hv)

theorem lineOf_continuous {k : ℕ} : Continuous (@lineOf k) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun ij =>
    ((PiLp.continuous_apply 2 _ ij.1).comp continuous_subtype_val).mul
    ((PiLp.continuous_apply 2 _ ij.2).comp continuous_subtype_val))

theorem homogeneousImage_continuous {k m : ℕ} {g : UnitVector k → Coord m}
    (hg : Continuous g) : Continuous (homogeneousImage g) := by
  classical
  let s : Set (Coord k) := {x | x ≠ 0}
  have hopen : IsOpen s := isOpen_ne_fun continuous_id continuous_const
  let n : s → UnitVector k := fun x => normalizedUnit x x.property
  have hnorm : Continuous n := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.norm.inv₀ fun x : s => norm_ne_zero_iff.mpr x.property).smul
      continuous_subtype_val)
  have haway : ContinuousOn (homogeneousImage g) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_subtype_val.norm.pow 2).smul (hg.comp hnorm)).congr
      (fun x : s => by
        change ‖(x : Coord k)‖^2 • g (normalizedUnit x x.property) = homogeneousImage g x
        rw [homogeneousImage, dite_eq_right (show (x : Coord k) ≠ 0 from x.property)])
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨M,hM⟩ := (isCompact_range hg).isBounded.exists_norm_le
    have hzero : homogeneousImage g 0 = 0 := by simp [homogeneousImage]
    rw [ContinuousAt,hzero]
    apply squeeze_zero_norm (a := fun x : Coord k => ‖x‖^2 * M)
    · intro x
      by_cases h : x = 0
      · simp [h,hzero]
      · rw [homogeneousImage, dite_eq_right h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hM _ ⟨_,rfl⟩) (sq_nonneg _)
    · have ht : ContinuousAt (fun x : Coord k => ‖x‖^2*M) 0 :=
        ((continuous_norm.pow 2).mul continuous_const).continuousAt
      simpa using ht.tendsto
  · exact (haway x (show x ∈ s from hx)).continuousAt (hopen.mem_nhds hx)

end TruthMines.Results.ProjectiveChordalCompression
