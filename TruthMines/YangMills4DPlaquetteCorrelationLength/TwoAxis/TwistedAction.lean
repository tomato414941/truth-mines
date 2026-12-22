module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Core.MeasureTheory.GaugeTheory.GaugeTransform

/-!
# The `SU(2)` Wilson action with 't Hooft flux

On the periodic lattice `∏ ZMod (L μ)` the plaquettes in the `(2,3)` plane at the corner
`x 2 = -1`, `x 3 = -1` are multiplied by the center element `-1`.  This is one unit of 't Hooft
flux through the torus in the directions `2, 3`.  A second flux `k : ZMod 2` through the directions
`0, 1` is inserted in the same way.  The partition function `twistedPartition` averages over `k`,
which projects to states without electric flux in direction `1`.

Conventions follow 't Hooft, *Nucl. Phys. B* **153** (1979) 141.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory

/-- The nontrivial center element of `SU(2)`. -/
def negOne : SUN 2 := ⟨-1, by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, by simp [Matrix.det_neg]⟩
  rw [Matrix.mem_unitaryGroup_iff]
  simp⟩

@[simp] theorem negOne_val : (negOne : SUN 2).1 = -1 := rfl

theorem negOne_mul_val (U : SUN 2) : (negOne * U).1 = -U.1 := by
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * U.1 = _
  simp

theorem negOne_comm (U : SUN 2) : negOne * U = U * negOne := by
  apply Subtype.ext
  rw [negOne_mul_val]
  change _ = U.1 * (-1 : Matrix (Fin 2) (Fin 2) ℂ)
  simp

@[simp] theorem negOne_mul_negOne : negOne * negOne = 1 := by
  apply Subtype.ext
  rw [negOne_mul_val]
  simp

/-- The center element with charge `k`. -/
def center (k : ZMod 2) : SUN 2 := if k = 0 then 1 else negOne

@[simp] theorem center_zero : center 0 = 1 := rfl

@[simp] theorem center_one : center 1 = negOne := rfl

theorem center_cases (k : ZMod 2) : center k = 1 ∨ center k = negOne := by
  unfold center; split_ifs <;> simp

theorem zmod_two_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by
  revert k; decide

theorem center_add (k l : ZMod 2) : center (k + l) = center k * center l := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod_two_cases k with rfl | rfl <;> rcases zmod_two_cases l with rfl | rfl <;> simp [h]

theorem center_comm (k : ZMod 2) (U : SUN 2) : center k * U = U * center k := by
  rcases center_cases k with h | h <;> rw [h]
  · simp
  · exact negOne_comm U

@[simp] theorem center_mul_self (k : ZMod 2) : center k * center k = 1 := by
  rcases center_cases k with h | h <;> simp [h]

theorem center_conj (k : ZMod 2) (U : SUN 2) : center k * U * center k = U := by
  rw [center_comm, mul_assoc, center_mul_self, mul_one]

@[simp] theorem center_inv (k : ZMod 2) : (center k)⁻¹ = center k :=
  inv_eq_of_mul_eq_one_left (center_mul_self k)

variable {L : Fin 4 → ℕ}

/-- The center element assigned to a plaquette: one unit of flux through the directions `2, 3` and
`k` units through the directions `0, 1`. -/
def plaquetteTwist (k : ZMod 2) (p : Plaquette4D L) : SUN 2 :=
  center ((if p.1.2 = (2, 3) ∧ p.1.1 2 = -1 ∧ p.1.1 3 = -1 then 1 else 0) +
    (if p.1.2 = (0, 1) ∧ p.1.1 0 = -1 ∧ p.1.1 1 = -1 then k else 0))

variable [∀ μ, NeZero (L μ)]

/-- The Wilson action with flux, without the coupling. -/
noncomputable def twistedAction (k : ZMod 2) (U : GaugeConfig 2 L) : ℝ :=
  ∑ p : Plaquette4D L, (1 - (plaquetteTwist k p * plaquetteHolonomy U p).1.trace.re / 2)

/-- The partition function with flux `1` through the directions `2, 3` and `k` through `0, 1`. -/
noncomputable def fluxPartition (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (k : ZMod 2) (β : ℝ) : ℝ :=
  ∫ U : GaugeConfig 2 L, Real.exp (-(β * twistedAction k U)) ∂(configHaar 2 L)

/-- The partition function with one unit of flux through the directions `2, 3`, projected to zero
electric flux in direction `1`. -/
noncomputable def twistedPartition (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  (fluxPartition L 0 β + fluxPartition L 1 β) / 2

omit [∀ μ, NeZero (L μ)] in
theorem twistDefect_nonneg (k : ZMod 2) (U : GaugeConfig 2 L) (p : Plaquette4D L) :
    0 ≤ 1 - (plaquetteTwist k p * plaquetteHolonomy U p).1.trace.re / 2 := by
  have h : (plaquetteTwist k p * plaquetteHolonomy U p).1.trace.re ≤ 2 :=
    (re_trace_le_dim_of_mem_unitaryGroup (plaquetteTwist k p * plaquetteHolonomy U p).2.1).trans_eq
      Nat.cast_ofNat
  linarith

theorem twistedAction_nonneg (k : ZMod 2) (U : GaugeConfig 2 L) : 0 ≤ twistedAction k U :=
  Finset.sum_nonneg fun p _ => twistDefect_nonneg k U p

theorem continuous_trace_re : Continuous fun U : SUN 2 => U.1.trace.re := by
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)
  exact (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)

theorem continuous_twistedAction (k : ZMod 2) : Continuous (twistedAction (L := L) k) :=
  continuous_finsetSum _ fun p _ => continuous_const.sub
    ((continuous_trace_re.comp (continuous_const.mul (continuous_plaquetteHolonomy p))).div_const _)

theorem integrable_exp_twistedAction (k : ZMod 2) (β : ℝ) :
    Integrable (fun U : GaugeConfig 2 L => Real.exp (-(β * twistedAction k U)))
      (configHaar 2 L) :=
  (Real.continuous_exp.comp
    (continuous_const.mul (continuous_twistedAction k)).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem fluxPartition_pos (k : ZMod 2) (β : ℝ) : 0 < fluxPartition L k β :=
  integral_exp_pos (integrable_exp_twistedAction k β)

theorem twistedPartition_pos (β : ℝ) : 0 < twistedPartition L β :=
  half_pos (add_pos (fluxPartition_pos 0 β) (fluxPartition_pos 1 β))

theorem twistedAction_gaugeTransform (k : ZMod 2) (g : Site4D L → SUN 2) (U : GaugeConfig 2 L) :
    twistedAction k (gaugeTransform g U) = twistedAction k U := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaquetteHolonomy_gaugeTransform]
  have h : plaquetteTwist k p * (g p.1.1 * plaquetteHolonomy U p * (g p.1.1)⁻¹) =
      g p.1.1 * (plaquetteTwist k p * plaquetteHolonomy U p) * (g p.1.1)⁻¹ := by
    unfold plaquetteTwist
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, center_comm]
  rw [h]
  congr 3
  change ((g p.1.1).1 * (plaquetteTwist k p * plaquetteHolonomy U p).1 *
    ((g p.1.1)⁻¹).1).trace = _
  rw [Matrix.trace_mul_cycle]
  change (((g p.1.1)⁻¹ * g p.1.1).1 * (plaquetteTwist k p * plaquetteHolonomy U p).1).trace = _
  rw [inv_mul_cancel, OneMemClass.coe_one, Matrix.one_mul]

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
