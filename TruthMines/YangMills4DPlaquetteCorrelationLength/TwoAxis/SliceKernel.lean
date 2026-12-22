module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransferKernel
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.KernelTrace
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.TwistedAction

/-!
# The slice kernel of the Wilson action with 't Hooft flux

The kernel between two time slices with one unit of flux through the spatial directions `1, 2`,
averaged over spatial gauge transformations and over the center transformation in the spatial
direction `0`.  It has a positive expansion, so its closed paths are sums of powers of nonnegative
eigenvalues.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

variable {S : Fin 3 → ℕ}

/-- Sites of a time slice. -/
abbrev SliceSite (S : Fin 3 → ℕ) := (j : Fin 3) → ZMod (S j)

/-- Link fields on a time slice. -/
abbrev Slice (S : Fin 3 → ℕ) := SliceSite S × Fin 3 → SUN 2

/-- Shift of a slice site by one unit in direction `j`. -/
def sliceShift (y : SliceSite S) (j : Fin 3) : SliceSite S := Function.update y j (y j + 1)

/-- Holonomy of a spatial plaquette. -/
def sliceHolonomy (V : Slice S) (y : SliceSite S) (i j : Fin 3) : SUN 2 :=
  V (y, i) * V (sliceShift y i, j) * (V (sliceShift y j, i))⁻¹ * (V (y, j))⁻¹

/-- Flux through the spatial directions `1, 2`. -/
def sliceTwist (y : SliceSite S) (i j : Fin 3) : SUN 2 :=
  center (if (i, j) = (1, 2) ∧ y 1 = -1 ∧ y 2 = -1 then 1 else 0)

/-- Spatial gauge transformation of a slice. -/
def sliceGaugeAct (g : SliceSite S → SUN 2) (V : Slice S) : Slice S :=
  fun e => g e.1 * V e * (g (sliceShift e.1 e.2))⁻¹

/-- The center transformation of charge `k` in the spatial direction `0`. -/
def sliceCenter (k : ZMod 2) (V : Slice S) : Slice S :=
  fun e => center (if e.2 = 0 ∧ e.1 0 = -1 then k else 0) * V e

theorem sliceShift_comm (y : SliceSite S) (i j : Fin 3) :
    sliceShift (sliceShift y i) j = sliceShift (sliceShift y j) i := by
  by_cases h : i = j
  · subst h; rfl
  · unfold sliceShift
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
    exact Function.update_comm h _ _ y

theorem sliceGaugeAct_mul (g h : SliceSite S → SUN 2) (V : Slice S) :
    sliceGaugeAct (g * h) V = sliceGaugeAct g (sliceGaugeAct h V) := by
  funext e
  simp only [sliceGaugeAct, Pi.mul_apply, _root_.mul_inv_rev, mul_assoc]

theorem sliceCenter_gaugeAct (k : ZMod 2) (g : SliceSite S → SUN 2) (V : Slice S) :
    sliceCenter k (sliceGaugeAct g V) = sliceGaugeAct g (sliceCenter k V) := by
  funext e
  simp only [sliceCenter, sliceGaugeAct]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, center_comm _ (g e.1)]

theorem sliceCenter_add (k l : ZMod 2) (V : Slice S) :
    sliceCenter (k + l) V = sliceCenter k (sliceCenter l V) := by
  funext e
  simp only [sliceCenter]
  rw [← mul_assoc, ← center_add]
  congr 2
  split_ifs <;> simp

@[simp] theorem sliceCenter_zero (V : Slice S) : sliceCenter 0 V = V := by
  funext e; simp [sliceCenter]

@[simp] theorem sliceCenter_self (k : ZMod 2) (V : Slice S) :
    sliceCenter k (sliceCenter k V) = V := by
  have h : ∀ k : ZMod 2, k + k = 0 := by decide
  rw [← sliceCenter_add, h, sliceCenter_zero]

theorem trace_conj (g U : SUN 2) : (g * U * g⁻¹).1.trace = U.1.trace := by
  change (g.1 * U.1 * (g⁻¹).1).trace = _
  rw [Matrix.trace_mul_cycle]
  change ((g⁻¹ * g).1 * U.1).trace = _
  rw [inv_mul_cancel, OneMemClass.coe_one, Matrix.one_mul]

theorem trace_inv_re (U : SUN 2) : (U⁻¹).1.trace.re = U.1.trace.re := by
  have h : (U⁻¹).1 = star U.1 := rfl
  rw [h, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

theorem sliceHolonomy_gaugeAct (g : SliceSite S → SUN 2) (V : Slice S) (y : SliceSite S)
    (i j : Fin 3) :
    sliceHolonomy (sliceGaugeAct g V) y i j = g y * sliceHolonomy V y i j * (g y)⁻¹ := by
  unfold sliceHolonomy sliceGaugeAct
  dsimp only
  rw [sliceShift_comm y j i]
  group

theorem sliceHolonomy_center (k : ZMod 2) (V : Slice S) (y : SliceSite S) {i j : Fin 3}
    (hij : i < j) : sliceHolonomy (sliceCenter k V) y i j = sliceHolonomy V y i j := by
  have hj : j ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero _)
  have hy : sliceShift y j 0 = y 0 := Function.update_of_ne (Ne.symm hj) _ _
  unfold sliceHolonomy sliceCenter
  dsimp only
  simp only [hj, false_and, ite_false, center_zero, one_mul, hy]
  set l := if i = 0 ∧ y 0 = -1 then k else 0
  rw [_root_.mul_inv_rev, center_inv]
  calc center l * V (y, i) * V (sliceShift y i, j) *
        ((V (sliceShift y j, i))⁻¹ * center l) * (V (y, j))⁻¹
      = center l * (V (y, i) * V (sliceShift y i, j) * (V (sliceShift y j, i))⁻¹) * center l *
          (V (y, j))⁻¹ := by simp only [mul_assoc]
    _ = _ := by rw [center_conj]

variable [∀ j, NeZero (S j)]

/-- The spatial action with flux through the directions `1, 2`. -/
noncomputable def sliceAction (V : Slice S) : ℝ :=
  ∑ q : {q : SliceSite S × Fin 3 × Fin 3 // q.2.1 < q.2.2},
    (1 - (sliceTwist q.1.1 q.1.2.1 q.1.2.2 *
      sliceHolonomy V q.1.1 q.1.2.1 q.1.2.2).1.trace.re / 2)

theorem sliceAction_gaugeAct (g : SliceSite S → SUN 2) (V : Slice S) :
    sliceAction (sliceGaugeAct g V) = sliceAction V := by
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sliceHolonomy_gaugeAct, ← mul_assoc, ← mul_assoc]
  unfold sliceTwist
  rw [center_comm, mul_assoc (g q.1.1), trace_conj]

theorem sliceAction_center (k : ZMod 2) (V : Slice S) :
    sliceAction (sliceCenter k V) = sliceAction V :=
  Finset.sum_congr rfl fun q _ => by rw [sliceHolonomy_center k V q.1.1 q.2]

theorem continuous_sliceAction : Continuous (sliceAction (S := S)) := by
  have h : ∀ (y : SliceSite S) (i j : Fin 3),
      Continuous fun V : Slice S => sliceHolonomy V y i j := fun y i j =>
    (((continuous_apply (y, i)).mul (continuous_apply (sliceShift y i, j))).mul
      (continuous_apply (sliceShift y j, i)).inv).mul (continuous_apply (y, j)).inv
  exact continuous_finsetSum _ fun q _ => continuous_const.sub
    ((continuous_trace_re.comp (continuous_const.mul (h _ _ _))).div_const _)

theorem wilsonKernelEnergy_gaugeAct (g : SliceSite S → SUN 2) (U V : Slice S) :
    wilsonKernelEnergy (sliceGaugeAct g U) (sliceGaugeAct g V) = wilsonKernelEnergy U V := by
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : sliceGaugeAct g U e * (sliceGaugeAct g V e)⁻¹ = g e.1 * (U e * (V e)⁻¹) * (g e.1)⁻¹ := by
    unfold sliceGaugeAct; group
  rw [h, trace_conj]

theorem wilsonKernelEnergy_center (k : ZMod 2) (U V : Slice S) :
    wilsonKernelEnergy (sliceCenter k U) (sliceCenter k V) = wilsonKernelEnergy U V := by
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : sliceCenter k U e * (sliceCenter k V e)⁻¹ = U e * (V e)⁻¹ := by
    unfold sliceCenter
    rw [_root_.mul_inv_rev, center_inv]
    calc _ = center (if e.2 = 0 ∧ e.1 0 = -1 then k else 0) * (U e * (V e)⁻¹) *
          center (if e.2 = 0 ∧ e.1 0 = -1 then k else 0) := by simp only [mul_assoc]
      _ = _ := center_conj _ _
  rw [h]

theorem continuous_wilsonKernelEnergy :
    Continuous fun p : Slice S × Slice S => wilsonKernelEnergy p.1 p.2 := by
  refine continuous_finsetSum _ fun e _ => continuous_const.sub ((continuous_trace_re.comp ?_).div_const _)
  exact ((continuous_apply e).comp continuous_fst).mul ((continuous_apply e).comp continuous_snd).inv

/-- The kernel in temporal gauge. -/
noncomputable def sliceKernel₀ (β : ℝ) (U V : Slice S) : ℝ :=
  Real.exp (-(β * (wilsonKernelEnergy U V + sliceAction U / 2 + sliceAction V / 2)))

theorem sliceKernel₀_gaugeAct (β : ℝ) (g : SliceSite S → SUN 2) (U V : Slice S) :
    sliceKernel₀ β (sliceGaugeAct g U) (sliceGaugeAct g V) = sliceKernel₀ β U V := by
  unfold sliceKernel₀
  rw [wilsonKernelEnergy_gaugeAct, sliceAction_gaugeAct, sliceAction_gaugeAct]

theorem sliceKernel₀_center (β : ℝ) (k : ZMod 2) (U V : Slice S) :
    sliceKernel₀ β (sliceCenter k U) (sliceCenter k V) = sliceKernel₀ β U V := by
  unfold sliceKernel₀
  rw [wilsonKernelEnergy_center, sliceAction_center, sliceAction_center]

theorem positiveExpansion_sliceKernel₀ {β : ℝ} (hβ : 0 ≤ β) :
    PositiveExpansion.{0, 0} fun U V : Slice S => (sliceKernel₀ β U V : ℂ) := by
  let M : C(Slice S, ℂ) := ⟨fun V => (Real.exp (-(β * (sliceAction V / 2))) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sliceAction.div_const 2)).neg)⟩
  obtain ⟨W, a, b, ha, hs, -, hb⟩ := wilsonKernelSquareExpansion hβ M
  refine PositiveExpansion.of_summable a b ha hs fun U V => ?_
  convert hb U V using 1
  change _ = (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) *
    ((Real.exp (-(β * (sliceAction U / 2))) : ℂ) * star (Real.exp (-(β * (sliceAction V / 2))) : ℂ))
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
  unfold sliceKernel₀
  congr 2
  ring

/-- Product Haar measure on gauge transformations of a slice. -/
noncomputable abbrev sliceVertexHaar (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] :
    Measure (SliceSite S → SUN 2) := Measure.pi fun _ => sunHaar 2

/-- The kernel averaged over gauge transformations. -/
noncomputable def sliceKernel₁ (β : ℝ) (U V : Slice S) : ℝ :=
  ∫ g, sliceKernel₀ β U (sliceGaugeAct g V) ∂(sliceVertexHaar S)

theorem sliceKernel₁_center (β : ℝ) (k : ZMod 2) (U V : Slice S) :
    sliceKernel₁ β (sliceCenter k U) (sliceCenter k V) = sliceKernel₁ β U V := by
  unfold sliceKernel₁
  simp only [← sliceCenter_gaugeAct, sliceKernel₀_center]

omit [∀ j, NeZero (S j)] in
theorem continuous_sliceGaugeAct :
    Continuous fun p : (SliceSite S → SUN 2) × Slice S => sliceGaugeAct p.1 p.2 :=
  continuous_pi fun e => (((continuous_apply e.1).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul
      ((continuous_apply (sliceShift e.1 e.2)).comp continuous_fst).inv

omit [∀ j, NeZero (S j)] in
theorem continuous_sliceCenter (k : ZMod 2) : Continuous (sliceCenter (S := S) k) :=
  continuous_pi fun e => continuous_const.mul (continuous_apply e)

theorem positiveExpansion_sliceKernel₁ {β : ℝ} (hβ : 0 ≤ β) :
    PositiveExpansion.{0, 0} fun U V : Slice S => (sliceKernel₁ β U V : ℂ) := by
  have h := (positiveExpansion_sliceKernel₀ (S := S) hβ).groupAverage (sliceVertexHaar S)
    ⟨fun p => sliceGaugeAct p.1 p.2, continuous_sliceGaugeAct⟩
    (fun g h U => sliceGaugeAct_mul g h U)
    (fun g U V => congrArg _ (sliceKernel₀_gaugeAct β g U V))
  convert h using 3 with U V
  exact integral_ofReal.symm

/-- The kernel projected to zero electric flux in the spatial direction `0`. -/
noncomputable def sliceKernel (β : ℝ) (U V : Slice S) : ℝ :=
  (sliceKernel₁ β U V + sliceKernel₁ β U (sliceCenter 1 V)) / 2

theorem positiveExpansion_sliceKernel {β : ℝ} (hβ : 0 ≤ β) :
    PositiveExpansion.{0, 0} fun U V : Slice S => (sliceKernel β U V : ℂ) := by
  have h := (positiveExpansion_sliceKernel₁ (S := S) hβ).involution
    ⟨sliceCenter 1, continuous_sliceCenter 1⟩ (fun U => sliceCenter_self 1 U)
    (fun U V => congrArg _ (sliceKernel₁_center β 1 U V))
  convert h using 3 with U V
  unfold sliceKernel
  push_cast
  rfl

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
