module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.Readings
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Angular sampling for the transverse derivative -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

theorem tile_compact (p : ℝ) : IsCompact (tile p) := isCompact_Icc.prod isCompact_Icc

theorem tile_zero {p : ℝ} (hp : 0 ≤ p) : (0 : Angle) ∈ tile p :=
  ⟨⟨le_rfl,hp⟩,⟨le_rfl,hp⟩⟩

theorem tile_mono {p d : ℝ} (hp : p ≤ d) : tile p ⊆ tile d :=
  Set.prod_mono (Icc_subset_Icc_right hp) (Icc_subset_Icc_right hp)

theorem tile_smul {p d a : ℝ} (ha : 0 ≤ a) (had : a*p ≤ d) {x : Angle}
    (hx : x ∈ tile p) : a • x ∈ tile d :=
  ⟨⟨mul_nonneg ha hx.1.1,(mul_le_mul_of_nonneg_left hx.1.2 ha).trans had⟩,
   ⟨mul_nonneg ha hx.2.1,(mul_le_mul_of_nonneg_left hx.2.2 ha).trans had⟩⟩

theorem tile_area {p : ℝ} (hp : 0 ≤ p) : volume.real (tile p) = p^2 := by
  change ((volume : Measure ℝ).prod volume (Icc 0 p ×ˢ Icc 0 p)).toReal = p^2
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  change volume.real (Icc 0 p) * volume.real (Icc 0 p) = _
  rw [Real.volume_real_Icc, sub_zero, max_eq_left hp, sq]

theorem angular_dilate {p d a B : ℝ} {G : Angle → ℝ}
    (cg : ContinuousOn G (tile d)) (ng : ∀ x ∈ tile d, 0 ≤ G x)
    (hb : (∫ x in tile d, G x) ≤ B) (ha : 1 ≤ a) (had : a*p ≤ d) :
    IntegrableOn (fun x => G (a • x)) (tile p) ∧ (∫ x in tile p, G (a • x)) ≤ B := by
  have h : 0 < a := zero_lt_one.trans_le ha
  have hg : IntegrableOn G (tile d) := cg.integrableOn_compact (tile_compact d)
  have hs : a • tile p ⊆ tile d := by
    rintro _ ⟨x,hx,rfl⟩
    exact tile_smul h.le had hx
  constructor
  · exact (cg.comp (f := fun x => a • x) (continuous_const_smul a).continuousOn
      (fun _ hx => tile_smul h.le had hx)).integrableOn_compact (tile_compact p)
  have _inst : (volume : Measure Angle).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  rw [Measure.setIntegral_comp_smul_of_pos volume G (tile p) h, smul_eq_mul]
  have hG : 0 ≤ᵐ[volume.restrict (tile d)] G := by
    filter_upwards [ae_restrict_mem (tile_compact d).measurableSet] with x hx
    exact ng x hx
  have hi := (setIntegral_mono_set hg hG (Eventually.of_forall hs)).trans hb
  exact (mul_le_of_le_one_left (setIntegral_nonneg ((tile_compact p).image (continuous_const_smul a : Continuous (fun x : Angle => a • x))).measurableSet (fun x hx => ng x (hs hx)))
    (inv_le_one_of_one_le₀ (one_le_pow₀ ha))).trans hi

/-- Three collinear samples of simultaneously small ray energy.  No modulus
of continuity of the curvature in the angular variables enters the estimate. -/
theorem sample_three {p d b : ℝ} {G : Angle → ℝ}
    (cg : ContinuousOn G (tile d)) (ng : ∀ x ∈ tile d, 0 ≤ G x)
    (hb : (∫ x in tile d, G x) ≤ b^2) (hp : 0 < p) (hd : 3*p ≤ d) :
    ∃ x ∈ tile p, p^2 * G x ≤ 3*b^2 ∧ p^2 * G ((2 : ℝ) • x) ≤ 3*b^2 ∧
      p^2 * G ((3 : ℝ) • x) ≤ 3*b^2 := by
  let H (x : Angle) := G x + G ((2 : ℝ) • x) + G ((3 : ℝ) • x)
  have c : ContinuousOn H (tile p) := by
    have k (a : ℝ) (ha : 0 ≤ a) (had : a*p ≤ d) :
        ContinuousOn (fun x => G (a • x)) (tile p) :=
      cg.comp (f := fun x => a • x) (continuous_const_smul a).continuousOn
        fun _ hx => tile_smul ha had hx
    exact ((cg.mono (tile_mono (by linarith))).add
      (k 2 (by norm_num) (by linarith))).add (k 3 (by norm_num) hd)
  obtain ⟨x,hx,hmin⟩ := (tile_compact p).exists_isMinOn ⟨0, tile_zero hp.le⟩ c
  have h1 : IntegrableOn G (tile p) ∧ (∫ y in tile p, G y) ≤ b^2 := by
    simpa using angular_dilate (p := p) cg ng hb (a := 1) le_rfl (by linarith)
  obtain ⟨i2,b2⟩ := angular_dilate (p := p) cg ng hb (a := 2) (by norm_num) (by linarith)
  obtain ⟨i3,b3⟩ := angular_dilate (p := p) cg ng hb (a := 3) (by norm_num) hd
  have t : p^2 * H x ≤ 3*b^2 := by
    have ic : IntegrableOn (fun _ => H x) (tile p) :=
      continuousOn_const.integrableOn_compact (tile_compact p)
    have im : IntegrableOn H (tile p) := (h1.1.add i2).add i3
    have j := setIntegral_mono_on ic im (tile_compact p).measurableSet (fun y hy => hmin hy)
    rw [setIntegral_const, tile_area hp.le, smul_eq_mul] at j
    refine j.trans ?_
    unfold H
    have i12 : IntegrableOn (fun y => G y + G ((2 : ℝ) • y)) (tile p) := h1.1.add i2
    rw [integral_add i12 i3, integral_add h1.1 i2]
    linarith only [h1.2,b2,b3]
  have n1 := ng x (tile_mono (by linarith : p ≤ d) hx)
  have n2 := ng _ (tile_smul (by norm_num : (0:ℝ) ≤ 2) (by linarith : 2*p ≤ d) hx)
  have n3 := ng _ (tile_smul (by norm_num : (0:ℝ) ≤ 3) hd hx)
  refine ⟨x,hx,?_,?_,?_⟩ <;>
    exact (mul_le_mul_of_nonneg_left (by unfold H; linarith) (sq_nonneg p)).trans t

end TruthMines.Results.VacuumOpticalContinuation
