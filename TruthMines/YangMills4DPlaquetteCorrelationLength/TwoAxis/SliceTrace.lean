module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.SliceKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart

/-!
# The partition function with 't Hooft flux as a trace

The four-dimensional integral `twistedPartition L β` equals the integral of `sliceKernel β` over
closed paths of length `L 0`.  Hence it is a sum of `L 0`-th powers of nonnegative numbers that do
not depend on `L 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

variable {L : Fin 4 → ℕ}

/-- The extents of a time slice. -/
abbrev sliceExtents (L : Fin 4 → ℕ) : Fin 3 → ℕ := fun j => L j.succ

/-- A site is a time and a site of the slice. -/
def siteEquiv (L : Fin 4 → ℕ) : Site4D L ≃ ZMod (L 0) × SliceSite (sliceExtents L) where
  toFun x := (x 0, fun j => x j.succ)
  invFun q := Fin.cons q.1 q.2
  left_inv x := Fin.cons_self_tail x
  right_inv _ := rfl

theorem siteEquiv_shift_zero (x : Site4D L) :
    siteEquiv L (shiftSite x 0) = (x 0 + 1, fun j : Fin 3 => x j.succ) := by
  have h0 : shiftSite x 0 0 = x 0 + 1 := by simp [shiftSite]
  have h1 : ∀ j : Fin 3, shiftSite x 0 j.succ = x j.succ := fun j => by
    unfold shiftSite; exact Function.update_of_ne (Fin.succ_ne_zero j) _ _
  exact Prod.ext h0 (funext h1)

theorem siteEquiv_shift_succ (x : Site4D L) (j : Fin 3) :
    siteEquiv L (shiftSite x j.succ) =
      (x 0, sliceShift (S := sliceExtents L) (fun i : Fin 3 => x i.succ) j) := by
  have h0 : shiftSite x j.succ 0 = x 0 := by
    unfold shiftSite; exact Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
  have h1 : ∀ i : Fin 3, shiftSite x j.succ i.succ =
      sliceShift (S := sliceExtents L) (fun i : Fin 3 => x i.succ) j i := fun i => by
    unfold shiftSite sliceShift
    by_cases h : i = j
    · subst h; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne (fun h' => h (Fin.succ_injective _ h'))]
  exact Prod.ext h0 (funext h1)

/-- Glue temporal links `W t y` and spatial links `V t (y, j)` to a lattice gauge field. -/
def glue (q : (ZMod (L 0) → SliceSite (sliceExtents L) → SUN 2) ×
    (ZMod (L 0) → Slice (sliceExtents L))) : GaugeConfig 2 L :=
  fun e => Fin.cases (motive := fun _ => SUN 2) (q.1 (siteEquiv L e.1).1 (siteEquiv L e.1).2)
    (fun j => q.2 (siteEquiv L e.1).1 ((siteEquiv L e.1).2, j)) e.2

/-- Links are temporal or spatial. -/
def linkEquiv (L : Fin 4 → ℕ) :
    (ZMod (L 0) × SliceSite (sliceExtents L)) ⊕
      (ZMod (L 0) × (SliceSite (sliceExtents L) × Fin 3)) ≃ Link4D L where
  toFun := Sum.elim (fun q => ((siteEquiv L).symm q, 0))
    (fun q => ((siteEquiv L).symm (q.1, q.2.1), q.2.2.succ))
  invFun e := Fin.cases (motive := fun _ => _) (Sum.inl (siteEquiv L e.1))
    (fun j => Sum.inr ((siteEquiv L e.1).1, ((siteEquiv L e.1).2, j))) e.2
  left_inv q := by rcases q with q | q <;> rfl
  right_inv e := by
    obtain ⟨x, μ⟩ := e
    refine Fin.cases ?_ (fun j => ?_) μ
    · exact Prod.ext ((siteEquiv L).symm_apply_apply x) rfl
    · exact Prod.ext ((siteEquiv L).symm_apply_apply x) rfl

variable [∀ μ, NeZero (L μ)]

instance (j : Fin 3) : NeZero (sliceExtents L j) := inferInstanceAs (NeZero (L j.succ))

/-- Product Haar measure on a slice. -/
noncomputable abbrev sliceHaar (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] : Measure (Slice S) :=
  Measure.pi fun _ => sunHaar 2

theorem measurePreserving_glue :
    MeasurePreserving (glue (L := L))
      ((Measure.pi fun _ => sliceVertexHaar (sliceExtents L)).prod
        (Measure.pi fun _ => sliceHaar (sliceExtents L))) (configHaar 2 L) := by
  have h1 := (measurePreserving_curry_pi
    (ι := ZMod (L 0)) (κ := SliceSite (sliceExtents L)) (fun _ => sunHaar 2)).symm
  have h2 := (measurePreserving_curry_pi
    (ι := ZMod (L 0)) (κ := SliceSite (sliceExtents L) × Fin 3) (fun _ => sunHaar 2)).symm
  have h3 := (measurePreserving_sumPiEquivProdPi (X := fun _ :
    (ZMod (L 0) × SliceSite (sliceExtents L)) ⊕
      (ZMod (L 0) × (SliceSite (sliceExtents L) × Fin 3)) => SUN 2) (fun _ => sunHaar 2)).symm
  have h4 := measurePreserving_piCongrLeft (α := fun _ : Link4D L => SUN 2)
    (fun _ => sunHaar 2) (linkEquiv L)
  have h := h4.comp (h3.comp (h1.prod h2))
  unfold configHaar
  convert h using 1
  funext q e
  obtain ⟨e, rfl⟩ := (linkEquiv L).surjective e
  simp only [Function.comp_apply]
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rcases e with e | e <;> rfl

/-- Sums over ordered pairs of directions split off direction `0`. -/
theorem sum_plaquette (F : Site4D L → Fin 4 → Fin 4 → ℝ) :
    ∑ p : Plaquette4D L, F p.1.1 p.1.2.1 p.1.2.2 =
      ∑ x : Site4D L, (∑ j : Fin 3, F x 0 j.succ +
        ∑ i : Fin 3, ∑ j : Fin 3, if i < j then F x i.succ j.succ else 0) := by
  have h : ∑ p : Plaquette4D L, F p.1.1 p.1.2.1 p.1.2.2 =
      ∑ q : Site4D L × Fin 4 × Fin 4, if q.2.1 < q.2.2 then F q.1 q.2.1 q.2.2 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (p := fun q : Site4D L × Fin 4 × Fin 4 => q.2.1 < q.2.2)
      (fun q => by simp) fun q => F q.1 q.2.1 q.2.2).symm
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp

theorem sum_slicePlaquette {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
    (F : SliceSite S → Fin 3 → Fin 3 → ℝ) :
    ∑ q : {q : SliceSite S × Fin 3 × Fin 3 // q.2.1 < q.2.2}, F q.1.1 q.1.2.1 q.1.2.2 =
      ∑ y : SliceSite S, ∑ i : Fin 3, ∑ j : Fin 3, if i < j then F y i j else 0 := by
  have h : ∑ q : {q : SliceSite S × Fin 3 × Fin 3 // q.2.1 < q.2.2}, F q.1.1 q.1.2.1 q.1.2.2 =
      ∑ q : SliceSite S × Fin 3 × Fin 3, if q.2.1 < q.2.2 then F q.1 q.2.1 q.2.2 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (p := fun q : SliceSite S × Fin 3 × Fin 3 => q.2.1 < q.2.2)
      (fun q => by simp) fun q => F q.1 q.2.1 q.2.2).symm
  rw [h, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _

/-- The charge of the center transformation between the times `t` and `t + 1`. -/
def seam (k : ZMod 2) (t : ZMod (L 0)) : ZMod 2 := if t = -1 then k else 0

theorem twistedAction_glue (k : ZMod 2) (W : ZMod (L 0) → SliceSite (sliceExtents L) → SUN 2)
    (V : ZMod (L 0) → Slice (sliceExtents L)) :
    twistedAction k (glue (W, V)) = ∑ t : ZMod (L 0),
      (wilsonKernelEnergy (V t) (sliceCenter (seam (L := L) k t) (sliceGaugeAct (W t) (V (t + 1)))) +
        sliceAction (V t)) := by
  let c : Site4D L → Fin 4 → Fin 4 → SUN 2 := fun x μ ν =>
    center ((if (μ, ν) = (2, 3) ∧ x 2 = -1 ∧ x 3 = -1 then 1 else 0) +
      (if (μ, ν) = (0, 1) ∧ x 0 = -1 ∧ x 1 = -1 then k else 0))
  let F : Site4D L → Fin 4 → Fin 4 → ℝ := fun x μ ν =>
    1 - (c x μ ν * (glue (W, V) (x, μ) * glue (W, V) (shiftSite x μ, ν) *
      (glue (W, V) (shiftSite x ν, μ))⁻¹ * (glue (W, V) (x, ν))⁻¹)).1.trace.re / 2
  refine (sum_plaquette F).trans ?_
  rw [← Equiv.sum_comp (siteEquiv L).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · unfold wilsonKernelEnergy
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
    set x := (siteEquiv L).symm (t, y)
    have hx : siteEquiv L x = (t, y) := (siteEquiv L).apply_symm_apply _
    have g1 : glue (W, V) (x, 0) = W t y := by
      change W (siteEquiv L x).1 (siteEquiv L x).2 = _; rw [hx]
    have g2 : glue (W, V) (shiftSite x 0, j.succ) = V (t + 1) (y, j) := by
      change V (siteEquiv L (shiftSite x 0)).1 ((siteEquiv L (shiftSite x 0)).2, j) = _
      rw [siteEquiv_shift_zero]; rfl
    have g3 : glue (W, V) (shiftSite x j.succ, 0) = W t (sliceShift y j) := by
      change W (siteEquiv L (shiftSite x j.succ)).1 (siteEquiv L (shiftSite x j.succ)).2 = _
      rw [siteEquiv_shift_succ]; rfl
    have g4 : glue (W, V) (x, j.succ) = V t (y, j) := by
      change V (siteEquiv L x).1 ((siteEquiv L x).2, j) = _; rw [hx]
    have g5 : c x 0 j.succ = center (if j = 0 ∧ y 0 = -1 then seam (L := L) k t else 0) := by
      change center (_ + _) = _
      congr 1
      have e0 : x 0 = t := rfl
      have e1 : x 1 = y 0 := rfl
      rw [e0, e1]
      unfold seam
      fin_cases j
      · by_cases h1 : t = -1 <;> by_cases h2 : y 0 = -1 <;> simp [h1, h2]
      · simp
      · simp
    change 1 - (c x 0 j.succ * _).1.trace.re / 2 = _
    rw [g1, g2, g3, g4, g5, ← trace_inv_re (V t (y, j) * _), _root_.mul_inv_rev, inv_inv]
    simp only [sliceCenter, sliceGaugeAct, mul_assoc, Nat.cast_ofNat]
  · unfold sliceAction
    rw [sum_slicePlaquette (fun y i j => 1 - (sliceTwist y i j *
      sliceHolonomy (V t) y i j).1.trace.re / 2)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · set x := (siteEquiv L).symm (t, y)
      have g1 : ∀ j : Fin 3, glue (W, V) (x, j.succ) = V t (y, j) := fun j => by
        change V (siteEquiv L x).1 ((siteEquiv L x).2, j) = _
        rw [(siteEquiv L).apply_symm_apply (t, y)]
      have g2 : ∀ i j : Fin 3, glue (W, V) (shiftSite x i.succ, j.succ) =
          V t (sliceShift y i, j) := fun i j => by
        change V (siteEquiv L (shiftSite x i.succ)).1 ((siteEquiv L (shiftSite x i.succ)).2, j) = _
        rw [siteEquiv_shift_succ]; rfl
      have g5 : c x i.succ j.succ = sliceTwist y i j := by
        change center (_ + _) = center _
        congr 1
        have e2 : x 2 = y 1 := rfl
        have e3 : x 3 = y 2 := rfl
        rw [e2, e3]
        fin_cases i <;> fin_cases j <;> simp
      change 1 - (c x i.succ j.succ * _).1.trace.re / 2 = _
      rw [g1, g1, g2, g2, g5]
      rfl
    · rfl

theorem exp_twistedAction_glue (β : ℝ) (k : ZMod 2)
    (W : ZMod (L 0) → SliceSite (sliceExtents L) → SUN 2)
    (V : ZMod (L 0) → Slice (sliceExtents L)) :
    Real.exp (-(β * twistedAction k (glue (W, V)))) = ∏ t : ZMod (L 0),
      sliceKernel₀ β (V t) (sliceGaugeAct (W t) (sliceCenter (seam (L := L) k t) (V (t + 1)))) := by
  unfold sliceKernel₀
  rw [← Real.exp_sum, twistedAction_glue]
  congr 1
  simp only [sliceAction_gaugeAct, sliceAction_center, sliceCenter_gaugeAct]
  have h : ∑ t : ZMod (L 0), sliceAction (V (t + 1)) = ∑ t : ZMod (L 0), sliceAction (V t) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (L 0))) fun t => sliceAction (V t)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, h]
  ring

omit [∀ μ, NeZero (L μ)] in
theorem continuous_glue : Continuous (glue (L := L)) := by
  refine continuous_pi fun e => ?_
  obtain ⟨x, μ⟩ := e
  refine Fin.cases ?_ (fun j => ?_) μ
  · exact (continuous_apply (siteEquiv L x).2).comp
      ((continuous_apply (siteEquiv L x).1).comp continuous_fst)
  · exact (continuous_apply ((siteEquiv L x).2, j)).comp
      ((continuous_apply (siteEquiv L x).1).comp continuous_snd)

theorem fluxPartition_eq_closedPath (k : ZMod 2) (β : ℝ) :
    fluxPartition L k β = ∫ V : ZMod (L 0) → Slice (sliceExtents L),
      ∏ t, sliceKernel₁ β (V t) (sliceCenter (seam (L := L) k t) (V (t + 1)))
        ∂(Measure.pi fun _ => sliceHaar (sliceExtents L)) := by
  unfold fluxPartition
  have hc : Continuous fun U : GaugeConfig 2 L => Real.exp (-(β * twistedAction k U)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_twistedAction k)).neg
  rw [← measurePreserving_glue.map_eq, integral_map measurePreserving_glue.measurable.aemeasurable
    hc.aestronglyMeasurable]
  refine (integral_prod_symm _ ((hc.comp continuous_glue).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [Function.comp_apply, exp_twistedAction_glue]
  exact integral_fintype_prod_eq_prod (fun t g => sliceKernel₀ β (V t)
    (sliceGaugeAct g (sliceCenter (seam (L := L) k t) (V (t + 1)))))

section Average

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]

theorem continuous_sliceKernel₀ (β : ℝ) :
    Continuous fun p : Slice S × Slice S => sliceKernel₀ β p.1 p.2 := by
  have h1 : Continuous fun p : Slice S × Slice S => sliceAction p.1 :=
    continuous_sliceAction.comp continuous_fst
  have h2 : Continuous fun p : Slice S × Slice S => sliceAction p.2 :=
    continuous_sliceAction.comp continuous_snd
  exact Real.continuous_exp.comp (continuous_const.mul ((continuous_wilsonKernelEnergy.add
    (h1.div_const 2)).add (h2.div_const 2))).neg

theorem continuous_sliceKernel₁ (β : ℝ) :
    Continuous fun p : Slice S × Slice S => sliceKernel₁ β p.1 p.2 := by
  have h1 : Continuous fun q : (Slice S × Slice S) × (SliceSite S → SUN 2) =>
      (q.2, q.1.2) := continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  have h2 : Continuous fun q : (Slice S × Slice S) × (SliceSite S → SUN 2) =>
      sliceGaugeAct q.2 q.1.2 := continuous_sliceGaugeAct.comp h1
  have h3 : Continuous fun q : (Slice S × Slice S) × (SliceSite S → SUN 2) =>
      (q.1.1, sliceGaugeAct q.2 q.1.2) := (continuous_fst.comp continuous_fst).prodMk h2
  have h4 : Continuous fun q : (Slice S × Slice S) × (SliceSite S → SUN 2) =>
      sliceKernel₀ β q.1.1 (sliceGaugeAct q.2 q.1.2) := by
    have h := (continuous_sliceKernel₀ β).comp h3
    exact h
  have h := continuous_parametric_integral_of_continuous (μ := sliceVertexHaar S)
    (f := fun (p : Slice S × Slice S) g => sliceKernel₀ β p.1 (sliceGaugeAct g p.2)) h4
    isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

theorem measurePreserving_sliceCenter (k : ZMod 2) :
    MeasurePreserving (sliceCenter (S := S) k) (sliceHaar S) (sliceHaar S) := by
  have h : ∀ c : SliceSite S × Fin 3 → SUN 2,
      MeasurePreserving (fun (V : Slice S) e => c e * V e) (sliceHaar S) (sliceHaar S) := fun c =>
    measurePreserving_pi (fun _ => sunHaar 2) (fun _ => sunHaar 2)
      (f := fun e (U : SUN 2) => c e * U) fun e => measurePreserving_mul_left (sunHaar 2) (c e)
  exact h fun e => center (if e.2 = 0 ∧ e.1 0 = -1 then k else 0)

variable {T : ℕ} [NeZero T]

theorem continuous_prod_sliceKernel₁ (β : ℝ) (κ : ZMod T → ZMod 2) :
    Continuous fun V : ZMod T → Slice S =>
      ∏ t, sliceKernel₁ β (V t) (sliceCenter (κ t) (V (t + 1))) := by
  have h0 : ∀ t : ZMod T, Continuous fun V : ZMod T → Slice S => V t := fun t => continuous_apply t
  have h1 : ∀ t : ZMod T, Continuous fun V : ZMod T → Slice S => sliceCenter (κ t) (V (t + 1)) :=
    fun t => (continuous_sliceCenter (κ t)).comp (h0 (t + 1))
  have h2 : ∀ t : ZMod T, Continuous fun V : ZMod T → Slice S =>
      sliceKernel₁ β (V t) (sliceCenter (κ t) (V (t + 1))) := fun t => by
    have h := (continuous_sliceKernel₁ β).comp ((h0 t).prodMk (h1 t))
    exact h
  exact continuous_finsetProd _ fun t _ => h2 t

/-- Closed paths with a center transformation of charge `κ t` between the times `t` and `t + 1`. -/
noncomputable def chargedPath (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (β : ℝ)
    (κ : ZMod T → ZMod 2) : ℝ :=
  ∫ V : ZMod T → Slice S, ∏ t, sliceKernel₁ β (V t) (sliceCenter (κ t) (V (t + 1)))
    ∂(Measure.pi fun _ => sliceHaar S)

theorem chargedPath_shift (β : ℝ) (κ m : ZMod T → ZMod 2) :
    chargedPath S β (fun t => m t + κ t + m (t + 1)) = chargedPath S β κ := by
  have h : MeasurePreserving (fun (V : ZMod T → Slice S) t => sliceCenter (m t) (V t))
      (Measure.pi fun _ => sliceHaar S) (Measure.pi fun _ => sliceHaar S) :=
    measurePreserving_pi (fun _ : ZMod T => sliceHaar S) (fun _ => sliceHaar S)
      (f := fun t => sliceCenter (m t)) fun t => measurePreserving_sliceCenter (m t)
  have h1 : chargedPath S β κ = ∫ V : ZMod T → Slice S, ∏ t, sliceKernel₁ β
      (sliceCenter (m t) (V t)) (sliceCenter (κ t) (sliceCenter (m (t + 1)) (V (t + 1))))
      ∂(Measure.pi fun _ => sliceHaar S) := by
    unfold chargedPath
    conv_lhs => rw [← h.map_eq]
    exact integral_map h.measurable.aemeasurable
      (continuous_prod_sliceKernel₁ β κ).aestronglyMeasurable
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => Finset.prod_congr rfl fun t _ => ?_)
  rw [← sliceKernel₁_center β (m t) (sliceCenter (m t) (V t)), sliceCenter_self,
    sliceCenter_add, sliceCenter_add]

theorem sum_range_zmod (κ : ZMod T → ZMod 2) :
    ∑ i ∈ Finset.range T, κ (i : ZMod T) = ∑ t, κ t :=
  Finset.sum_nbij' (fun i => (i : ZMod T)) (fun t => t.val) (fun _ _ => Finset.mem_univ _)
    (fun t _ => Finset.mem_range.mpr t.val_lt)
    (fun _ hi => ZMod.val_natCast_of_lt (Finset.mem_range.mp hi))
    (fun t _ => ZMod.natCast_zmod_val t) (fun _ _ => rfl)

theorem chargedPath_eq_seam (β : ℝ) (κ : ZMod T → ZMod 2) :
    chargedPath S β κ = chargedPath S β (fun t : ZMod T => if t = -1 then ∑ s, κ s else 0) := by
  have h2 : ∀ k : ZMod 2, k + k = 0 := by decide
  rw [← chargedPath_shift β κ fun t => ∑ i ∈ Finset.range t.val, κ (i : ZMod T)]
  congr 1
  funext t
  have hstep : ∑ i ∈ Finset.range t.val, κ (i : ZMod T) + κ t =
      ∑ i ∈ Finset.range (t.val + 1), κ (i : ZMod T) := by
    rw [Finset.sum_range_succ, ZMod.natCast_zmod_val]
  rw [hstep]
  have hT := NeZero.pos T
  by_cases ht : t.val + 1 = T
  · have h1 : t + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add, ht, ZMod.natCast_self]
    rw [ite_eq_left (eq_neg_of_add_eq_zero_left h1), h1, ZMod.val_zero, Finset.sum_range_zero, add_zero,
      ht, sum_range_zmod]
  · have hlt : t.val + 1 < T := lt_of_le_of_ne t.val_lt ht
    have h1 : (t + 1).val = t.val + 1 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add]
      exact ZMod.val_natCast_of_lt hlt
    rw [h1, h2, ite_eq_right]
    rintro rfl
    rw [neg_add_cancel, ZMod.val_zero] at h1
    omega

theorem sum_charge (g : ZMod 2 → ℝ) :
    ∑ κ : ZMod T → ZMod 2, g (∑ t, κ t) = 2 ^ T * ((g 0 + g 1) / 2) := by
  have h1 : ∑ κ : ZMod T → ZMod 2, g (∑ t, κ t) = ∑ κ : ZMod T → ZMod 2, g (∑ t, κ t + 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single (0 : ZMod T) (1 : ZMod 2)))]
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1
    simp only [Equiv.coe_addRight, Pi.add_apply, Finset.sum_add_distrib]
    congr 1
    exact Fintype.sum_pi_single' (0 : ZMod T) (1 : ZMod 2)
  have h2 : ∀ k : ZMod 2, g k + g (k + 1) = g 0 + g 1 := fun k => by
    rcases zmod_two_cases k with rfl | rfl
    · simp
    · rw [show (1 + 1 : ZMod 2) = 0 by decide, add_comm]
  have h3 : ∑ κ : ZMod T → ZMod 2, g (∑ t, κ t) + ∑ κ : ZMod T → ZMod 2, g (∑ t, κ t) =
      2 ^ T * (g 0 + g 1) := by
    nth_rw 2 [h1]
    rw [← Finset.sum_add_distrib]
    simp only [h2, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, ZMod.card]
    push_cast
    ring
  linarith

/-- Projecting every step to zero electric flux is the same as averaging over the charge of one
seam. -/
theorem closedPath_sliceKernel (β : ℝ) :
    ∫ V : ZMod T → Slice S, ∏ t, sliceKernel β (V t) (V (t + 1))
        ∂(Measure.pi fun _ => sliceHaar S) =
      (chargedPath S β (fun _ : ZMod T => 0) +
        chargedPath S β (fun t : ZMod T => if t = -1 then 1 else 0)) / 2 := by
  have h1 : ∀ V : ZMod T → Slice S, ∏ t, sliceKernel β (V t) (V (t + 1)) =
      (2 ^ T)⁻¹ * ∑ κ : ZMod T → ZMod 2,
        ∏ t, sliceKernel₁ β (V t) (sliceCenter (κ t) (V (t + 1))) := by
    intro V
    have h : ∀ t, sliceKernel β (V t) (V (t + 1)) =
        2⁻¹ * ∑ k : ZMod 2, sliceKernel₁ β (V t) (sliceCenter k (V (t + 1))) := by
      intro t
      rw [show ∑ k : ZMod 2, sliceKernel₁ β (V t) (sliceCenter k (V (t + 1))) =
        sliceKernel₁ β (V t) (sliceCenter 0 (V (t + 1))) +
          sliceKernel₁ β (V t) (sliceCenter 1 (V (t + 1))) from Fin.sum_univ_two _]
      unfold sliceKernel
      rw [sliceCenter_zero]
      ring
    simp only [h]
    rw [Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp
  simp only [h1]
  rw [integral_const_mul, integral_finsetSum _ fun κ _ =>
    (continuous_prod_sliceKernel₁ β κ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  have h2 : ∀ κ : ZMod T → ZMod 2, (∫ V : ZMod T → Slice S,
      ∏ t, sliceKernel₁ β (V t) (sliceCenter (κ t) (V (t + 1)))
        ∂(Measure.pi fun _ => sliceHaar S)) =
      chargedPath S β (fun t : ZMod T => if t = -1 then ∑ s, κ s else 0) :=
    fun κ => chargedPath_eq_seam β κ
  simp only [h2]
  rw [sum_charge (T := T) fun k => chargedPath S β (fun t : ZMod T => if t = -1 then k else 0),
    inv_mul_cancel_left₀ (by positivity)]
  simp

end Average

theorem closedPath_eq_twistedPartition (β : ℝ) :
    ∫ V : ZMod (L 0) → Slice (sliceExtents L), ∏ t, sliceKernel β (V t) (V (t + 1))
        ∂(Measure.pi fun _ => sliceHaar (sliceExtents L)) = twistedPartition L β := by
  have h : ∀ k, fluxPartition L k β = chargedPath (sliceExtents L) β (seam (L := L) k) := fun k =>
    fluxPartition_eq_closedPath k β
  have h0 : seam (L := L) 0 = fun _ => 0 := funext fun t => ite_self _
  have h1 : seam (L := L) 1 = fun t => if t = -1 then 1 else 0 := rfl
  rw [closedPath_sliceKernel, twistedPartition, h, h, h0, h1]

/-- **Trace formula with flux.**  For fixed extents of the slice the partition functions with flux
are the power sums of one family of nonnegative numbers. -/
theorem exists_eigenvalues_twistedPartition (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] {β : ℝ}
    (hβ : 0 ≤ β) :
    ∃ (ι : Type) (ev : ι → ℝ), (∀ j, 0 ≤ ev j) ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)], sliceExtents L = S →
        HasSum (fun j => ev j ^ L 0) (twistedPartition L β) := by
  obtain ⟨ι, ev, hev, h⟩ := (positiveExpansion_sliceKernel (S := S) hβ).exists_eigenvalues
    (sliceHaar S)
  have h' : ∀ (T : ℕ) [NeZero T], HasSum (fun j => ev j ^ T)
      (∫ V : ZMod T → Slice S, ∏ t, sliceKernel β (V t) (V (t + 1))
        ∂(Measure.pi fun _ => sliceHaar S)) := by
    intro T _
    have h1 := h T
    simp only [← Complex.ofReal_prod] at h1
    have h2 := (integral_ofReal (𝕜 := ℂ) (μ := Measure.pi fun _ : ZMod T => sliceHaar S)
      (f := fun V : ZMod T → Slice S => ∏ t, sliceKernel β (V t) (V (t + 1))))
    refine Complex.hasSum_ofReal.mp ?_
    convert h1 using 1
    exact h2.symm
  refine ⟨ι, ev, hev, fun L _ hL => ?_⟩
  subst hL
  rw [← closedPath_eq_twistedPartition]
  exact h' (L 0)

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
