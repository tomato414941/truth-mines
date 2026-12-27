-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealCyclicGroupHaar4
public import TruthMines.Results.GL4BeyondEndoscopy.WeilShellCutoff4

/-! # Equivariant polynomial centralizer coordinate for actual Cartan cosets

The inverse group matrix followed by the Cartan evaluation matrix determines
the coefficient of the first-vector cyclic-frame factorization. Its behavior
under subgroup multiplication is proved on the entire chart, not merely for
one representative. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ

/-- The inverse centralizer factor B in g = P B⁻¹, realized in the native
polynomial commutant. -/
def centralizerFirstVector4 (d : V4) (g : RealGL4) : M4 :=
  companionCentralizerLinear4 d (fun i => g⁻¹.val i 0)

private theorem commute_inverse_matrix4 (u : RealGL4) (d : V4)
    (h : Commute u.val (companionMatrix4 d)) : Commute u⁻¹.val (companionMatrix4 d) := by
  change u⁻¹.val * companionMatrix4 d = companionMatrix4 d * u⁻¹.val
  calc
    _ = ((u⁻¹.val * companionMatrix4 d) * u.val) * u⁻¹.val := by
      rw [Matrix.mul_assoc, u.val_inv,Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_assoc u⁻¹.val,← h.eq,← Matrix.mul_assoc,u.inv_val,Matrix.one_mul]

/-- Exact right-equivariance of the inverse commutant factor. -/
theorem centralizerFirstVector_mul4 (d : V4) (g u : RealGL4)
    (hu : Commute u.val (companionMatrix4 d)) :
    centralizerFirstVector4 d (g*u) = u⁻¹.val * centralizerFirstVector4 d g := by
  apply companionCentralizer_eq_of_col4 d
  · exact companionCentralizerLinear4_commutes d _
  · exact (commute_inverse_matrix4 u d hu).mul_left (companionCentralizerLinear4_commutes d _)
  · intro i
    rw [centralizerFirstVector4,companionCentralizerLinear4_col,_root_.mul_inv_rev]
    change (u⁻¹.val * g⁻¹.val) i 0 = _
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [centralizerFirstVector4,companionCentralizerLinear4_col]

private theorem firstVector_det_ne_zero_mul_iff4 (d : V4) (g u : RealGL4)
    (hu : Commute u.val (companionMatrix4 d)) :
    (centralizerFirstVector4 d (g*u)).det ≠ 0 ↔ (centralizerFirstVector4 d g).det ≠ 0 := by
  rw [centralizerFirstVector_mul4 d g u hu,Matrix.det_mul,mul_ne_zero_iff]
  simp [(u⁻¹).det_ne_zero]

/-- The invariant open chart in the original left-Cartan coordinates. -/
def cartanProductChartDomain4 (d : V4) (S : RealGL4) : Set RealGL4 :=
  {g | (centralizerFirstVector4 d (g⁻¹*S)).det ≠ 0}

private theorem continuous_centralizerFirstVector4 (d : V4) :
    Continuous (centralizerFirstVector4 d) := by
  apply (companionCentralizerLinear4 d).toContinuousLinearMap.continuous.comp
  exact continuous_pi fun i => (continuous_apply 0).comp ((continuous_apply i).comp
    ((realGL_chart 4).continuous.comp continuous_inv))

private theorem isOpen_cartanProductChartDomain4 (d : V4) (S : RealGL4) :
    IsOpen (cartanProductChartDomain4 d S) :=
  isOpen_ne_fun ((continuous_centralizerFirstVector4 d).comp
    (continuous_inv.mul continuous_const)).matrix_det continuous_const

/-- Full measure for the left-Cartan chart, from the full measure of the
right-centralizer chart and actual group inversion/right translation. -/
theorem ae_cartanProductChartDomain4 (d : V4) (S : RealGL4) :
    ∀ᵐ g : RealGL4 ∂realGLWeighted 4, g ∈ cartanProductChartDomain4 d S := by
  let : IsMulRightInvariant (realGLHaar 4) := realGLHaar_rightInvariant 4
  have hm := (measurePreserving_mul_right (realGLHaar 4) S).comp (realGLHaar_inv_measurePreserving 4)
  have he := hm.quasiMeasurePreserving.ae (ae_centralizerProductRange4 d)
  suffices hh : ∀ᵐ g : RealGL4 ∂realGLHaar 4, g ∈ cartanProductChartDomain4 d S by
    exact (ae_le_iff_absolutelyContinuous.mpr realGLWeighted_ac_Haar4) hh
  filter_upwards [he] with g hg
  exact hg.2

variable (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
variable (hcomm : ∀ u : H, Commute (S⁻¹*u.val*S).val (companionMatrix4 d))
variable (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H)

include hcomm in
/-- Invariance of the actual chart under subgroup multiplication. -/
theorem cartanProductChartDomain_stable4 (u : H) (g : RealGL4) :
    u.val*g ∈ cartanProductChartDomain4 d S ↔ g ∈ cartanProductChartDomain4 d S := by
  let v := S⁻¹*u.val⁻¹*S
  have hv : v = (S⁻¹*u.val*S)⁻¹ := by group
  have hvc : Commute v.val (companionMatrix4 d) := by
    rw [hv]
    exact commute_inverse_matrix4 _ _ (hcomm u)
  change (centralizerFirstVector4 d ((u.val*g)⁻¹*S)).det ≠ 0 ↔
    (centralizerFirstVector4 d (g⁻¹*S)).det ≠ 0
  rw [show (u.val*g)⁻¹*S = (g⁻¹*S)*v by dsimp [v]; group]
  exact firstVector_det_ne_zero_mul_iff4 d _ _ hvc

/-- The actual group-valued centralizer coordinate on the full-measure chart,
extended by the identity only on its exceptional complement. -/
def cartanCentralizerCoordinate4 (g : RealGL4) : H :=
  if hg : g ∈ cartanProductChartDomain4 d S then
    let B := Matrix.GeneralLinearGroup.mkOfDetNeZero (centralizerFirstVector4 d (g⁻¹*S)) hg
    ⟨S*B*S⁻¹,hmem B (companionCentralizerLinear4_commutes d _)⟩
  else 1

include hmem in
private theorem cartanCentralizerCoordinate_val4 (g : RealGL4)
    (hg : g ∈ cartanProductChartDomain4 d S) :
    (cartanCentralizerCoordinate4 H d S hmem g).val.val =
      S.val * centralizerFirstVector4 d (g⁻¹*S) * S⁻¹.val := by
  rw [cartanCentralizerCoordinate4,dif_pos hg]
  rfl

include hmem in
/-- Measurability of the genuine group-valued polynomial coordinate. -/
theorem measurable_cartanCentralizerCoordinate4 :
    Measurable (cartanCentralizerCoordinate4 H d S hmem) := by
  have hm : Measurable (fun g => (cartanCentralizerCoordinate4 H d S hmem g).val.val) := by
    have hf : Continuous (fun g : RealGL4 => S.val * centralizerFirstVector4 d (g⁻¹*S) * S⁻¹.val) :=
      (continuous_const.mul ((continuous_centralizerFirstVector4 d).comp
        (continuous_inv.mul continuous_const))).mul continuous_const
    have he : (fun g => (cartanCentralizerCoordinate4 H d S hmem g).val.val) =
        fun g => if g ∈ cartanProductChartDomain4 d S then S.val * centralizerFirstVector4 d (g⁻¹*S) * S⁻¹.val else 1 := by
      funext g
      by_cases hg : g ∈ cartanProductChartDomain4 d S
      · rw [if_pos hg,cartanCentralizerCoordinate_val4 H d S hmem g hg]
      · rw [if_neg hg,cartanCentralizerCoordinate4,dif_neg hg]
        rfl
    rw [he]
    exact Measurable.ite (isOpen_cartanProductChartDomain4 d S).measurableSet hf.measurable measurable_const
  have hv : Measurable (fun g => (cartanCentralizerCoordinate4 H d S hmem g).val) :=
    (realGL_chart 4).measurableEmbedding.measurable_comp_iff.mp hm
  exact hv.subtype_mk

include hcomm hmem in
/-- Equivariance in the chart required by the actual Weil shell formula. -/
theorem cartanCentralizerCoordinate_mul4 (u : H) (g : RealGL4)
    (hg : g ∈ cartanProductChartDomain4 d S) :
    cartanCentralizerCoordinate4 H d S hmem (u.val*g) = u*cartanCentralizerCoordinate4 H d S hmem g := by
  have hgu := (cartanProductChartDomain_stable4 H d S hcomm u g).mpr hg
  apply Subtype.ext
  apply Units.ext
  change (cartanCentralizerCoordinate4 H d S hmem (u.val*g)).val.val =
    u.val.val * (cartanCentralizerCoordinate4 H d S hmem g).val.val
  rw [cartanCentralizerCoordinate_val4 H d S hmem _ hgu,cartanCentralizerCoordinate_val4 H d S hmem _ hg]
  let v := S⁻¹*u.val⁻¹*S
  have hv : v⁻¹ = S⁻¹*u.val*S := by dsimp [v]; group
  have hvc : Commute v.val (companionMatrix4 d) := by
    have hv' : v = (S⁻¹*u.val*S)⁻¹ := by group
    rw [hv']
    exact commute_inverse_matrix4 _ _ (hcomm u)
  rw [show (u.val*g)⁻¹*S = (g⁻¹*S)*v by dsimp [v]; group,
    centralizerFirstVector_mul4 d _ _ hvc,hv]
  change S.val * ((S⁻¹.val * u.val.val * S.val) * centralizerFirstVector4 d (g⁻¹*S)) * S⁻¹.val = _
  have hS := S.val_inv
  calc
    _ = (S.val*S⁻¹.val)*u.val.val*S.val*centralizerFirstVector4 d (g⁻¹*S)*S⁻¹.val := by noncomm_ring
    _ = _ := by rw [hS,Matrix.one_mul]; noncomm_ring

end TruthMines.Results.GL4BeyondEndoscopy
