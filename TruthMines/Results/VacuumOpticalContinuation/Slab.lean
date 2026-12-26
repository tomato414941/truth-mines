module

public import TruthMines.Results.VacuumSimilarityRigidity.CompactDivergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Testing a thin slab with an exact unit-mass derivative -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace TruthMines.Results.VacuumOpticalContinuation

open TruthMines.Results.VacuumSimilarityRigidity

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasureSpace Y] [BorelSpace Y] [IsFiniteMeasureOnCompacts (volume : Measure Y)]
  {s : Set X} {t : Set Y}

theorem compact_average (hs : IsCompact s) (ht : IsCompact t) {f : X × Y → ℝ}
    (hf : ContinuousOn f (s ×ˢ t)) :
    ContinuousOn (fun x => ∫ y in t, f (x,y)) s := by
  obtain ⟨C,hc⟩ := (hs.prod ht).exists_bound_of_continuousOn hf
  refine continuousOn_of_dominated (F := fun x y => f (x,y)) (bound := fun _ => C) (μ := volume.restrict t) ?_ ?_
    (show IntegrableOn (fun _ => C) t (volume : Measure Y) from continuousOn_const.integrableOn_compact ht) ?_
  · intro x hx
    exact (hf.comp (f := fun y => (x,y)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hx,hy⟩)).aestronglyMeasurable ht.measurableSet
  · intro x hx
    filter_upwards [ae_restrict_mem ht.measurableSet] with y hy
    exact hc (x,y) ⟨hx,hy⟩
  filter_upwards [ae_restrict_mem ht.measurableSet] with y hy
  exact hf.comp (f := fun x => (x,y)) (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx => ⟨hx,hy⟩

theorem ramp_deriv_cont (b : ℝ) : Continuous (deriv (ramp b)) :=
  (ramp_smooth b).continuous_deriv (by simp)

theorem ramp_mass {b : ℝ} (hb : 0 < b) :
    (∫ x in Icc 0 (2*b), deriv (ramp b) x) = 1 := by
  have h : 0 ≤ 2*b := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ((ramp_smooth b).differentiable (by simp) x).hasDerivAt)
      ((ramp_deriv_cont b).intervalIntegrable _ _),
    ramp_zero hb hb.le,ramp_one hb le_rfl,sub_zero]

theorem face_value {d B : ℝ} {G : ℝ → ℝ} (hd : 0 < d)
    (cg : ContinuousOn G (Icc 0 d))
    (h : ∀ b, 0 < b → 2*b ≤ d → (∫ x in Icc 0 (2*b), deriv (ramp b) x * G x) ≤ B) :
    G 0 ≤ B := by
  by_contra! hn
  obtain ⟨a,ha,hg⟩ := exists_between hn
  have ht : 0 ∈ Icc 0 d := ⟨le_rfl,hd.le⟩
  obtain ⟨δ,hδ,he⟩ := Metric.continuousWithinAt_iff.mp (cg _ ht) (G 0 - a) (by linarith)
  let b := min δ d / 4
  have hb : 0 < b := by unfold b;positivity
  have hl : 2*b ≤ d := by unfold b;linarith [min_le_right δ d]
  have hs : 2*b < δ := by unfold b;linarith [min_le_left δ d]
  have cs : ContinuousOn (deriv (ramp b)) (Icc 0 (2*b)) := (ramp_deriv_cont _).continuousOn
  have sub : Icc 0 (2*b) ⊆ Icc 0 d := Icc_subset_Icc_right hl
  have he' : (∫ x in Icc 0 (2*b), deriv (ramp b) x * a) ≤
      ∫ x in Icc 0 (2*b), deriv (ramp b) x * G x := by
    refine setIntegral_mono_on ((cs.mul continuousOn_const).integrableOn_compact isCompact_Icc)
      ((cs.mul (cg.mono sub)).integrableOn_compact isCompact_Icc) measurableSet_Icc ?_
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (ramp_mono hb).deriv_nonneg
    have hu := he (sub hx) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1];exact hx.2.trans_lt hs)
    rw [Real.dist_eq,abs_lt] at hu
    linarith
  rw [integral_mul_const,ramp_mass hb,one_mul] at he'
  exact ha.not_ge (he'.trans (h b hb hl))

/-- A slab bound for every positive thickness controls the actual slice,
without an almost-everywhere exception in the level parameter. -/
theorem slice_value [SFinite (volume : Measure Y)] {d B : ℝ} {F : ℝ × Y → ℝ} (ht : IsCompact t)
    (hd : 0 < d) (hf : ContinuousOn F (Icc 0 d ×ˢ t))
    (pay : ∀ b, 0 < b → 2*b ≤ d →
      (∫ z in Icc 0 (2*b) ×ˢ t, deriv (ramp b) z.1 * F z) ≤ B) :
    (∫ y in t, F (0,y)) ≤ B := by
  refine face_value (G := fun x => ∫ y in t, F (x,y)) hd
    (compact_average isCompact_Icc ht hf) ?_
  intro b hb hu
  let P (z : ℝ × Y) := deriv (ramp b) z.1 * F z
  have sub : Icc 0 (2*b) ×ˢ t ⊆ Icc 0 d ×ˢ t :=
    Set.prod_mono (Icc_subset_Icc_right hu) Subset.rfl
  have cp : ContinuousOn P (Icc 0 (2*b) ×ˢ t) :=
    ((ramp_deriv_cont b).comp continuous_fst).continuousOn.mul (hf.mono sub)
  have hp : IntegrableOn P (Icc 0 (2*b) ×ˢ t) ((volume : Measure ℝ).prod volume) :=
    cp.integrableOn_compact (isCompact_Icc.prod ht)
  refine le_trans (le_of_eq ?_) (pay b hb hu)
  change _ = ∫ z in Icc 0 (2*b) ×ˢ t, P z
  rw [show (volume : Measure (ℝ × Y)) = (volume : Measure ℝ).prod volume from rfl,
    setIntegral_prod P hp]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    (integral_const_mul (deriv (ramp b) x) (fun y => F (x,y))).symm

end TruthMines.Results.VacuumOpticalContinuation
