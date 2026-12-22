module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.OrbitAverage
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.PauliChart

/-!
# Linearization at the flat field

In exponential coordinates `y / t` around `flatField` the twisted action times `t²` converges to a
quarter of the squared lattice curl of `y`, and gauge transformations act by a lattice gradient.
Parallel transport by `flatField` only changes signs of the Pauli components.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open Filter Topology Matrix TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory

/-- `A t = 1 + X / t + o(1 / t)`. -/
def HasTangent (A : ℝ → SUN 2) (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Tendsto (fun t : ℝ => (t : ℂ) • ((A t).1 - 1)) atTop (𝓝 X)

theorem HasTangent.tendsto_one {A : ℝ → SUN 2} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasTangent A X) : Tendsto (fun t => (A t).1) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    rwa [Complex.ofReal_zero] at h2
  have h3 := (h1.smul h).const_add 1
  rw [zero_smul, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one, one_smul,
    add_sub_cancel]

theorem HasTangent.mul {A B : ℝ → SUN 2} {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : HasTangent A X) (hB : HasTangent B Y) : HasTangent (fun t => A t * B t) (X + Y) := by
  have h := (Filter.Tendsto.mul hA hB.tendsto_one).add hB
  rw [mul_one] at h
  refine h.congr fun t => ?_
  change _ = (t : ℂ) • ((A t).1 * (B t).1 - 1)
  rw [smul_mul_assoc, ← smul_add, sub_mul, one_mul, sub_add_sub_cancel]

theorem HasTangent.inv {A : ℝ → SUN 2} {X : Matrix (Fin 2) (Fin 2) ℂ} (hA : HasTangent A X) :
    HasTangent (fun t => (A t)⁻¹) Xᴴ := by
  have h := (continuous_id.matrix_conjTranspose.tendsto X).comp hA
  refine h.congr fun t => ?_
  change ((t : ℂ) • ((A t).1 - 1))ᴴ = (t : ℂ) • ((A t).1ᴴ - 1)
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one]
  congr 1
  exact Complex.conj_ofReal t

theorem HasTangent.conj {A : ℝ → SUN 2} {X : Matrix (Fin 2) (Fin 2) ℂ} (hA : HasTangent A X)
    (g : SUN 2) : HasTangent (fun t => g * A t * g⁻¹) (g.1 * X * (g⁻¹).1) := by
  have h := (hA.const_mul g.1).mul_const (g⁻¹).1
  refine h.congr fun t => ?_
  change _ = (t : ℂ) • (g.1 * (A t).1 * (g⁻¹).1 - 1)
  have h1 : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, h1]

theorem HasTangent.tendsto_sd {A : ℝ → SUN 2} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasTangent A X) :
    Tendsto (fun t => t ^ 2 * sd (A t) 1 ^ 2) atTop (𝓝 (hsNormSq X)) := by
  have hc : Continuous fun X : Matrix (Fin 2) (Fin 2) ℂ => hsNormSq X := by
    have h1 : ∀ i j, Continuous fun X : Matrix (Fin 2) (Fin 2) ℂ => ‖X i j‖ ^ 2 := fun i j =>
      ((continuous_id.matrix_elem i j).norm).pow 2
    simp only [hsNormSq_two]
    exact ((h1 0 0).add (h1 0 1)).add ((h1 1 0).add (h1 1 1))
  refine ((hc.tendsto X).comp h).congr fun t => ?_
  change hsNormSq ((t : ℂ) • ((A t).1 - 1)) = _
  rw [hsNormSq_smul, sd, hs_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

theorem hasTangent_pauliExp (y : Fin 3 → ℝ) :
    HasTangent (fun t => pauliExp (t⁻¹ • y)) (Complex.I • pauliAlg y) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have h1 := hasDerivAt_unitaryExpCurve_entry 1 (pauliAlg y) i j 0
  have h2 := (hasDerivAt_iff_tendsto_slope.mp h1).comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono _ fun _ h => ne_of_gt h))
  have h3 : unitaryExpCurve 1 (pauliAlg y) 0 = 1 := by simp [unitaryExpCurve, unitaryExp]
  rw [h3, one_mul] at h2
  refine h2.congr fun t => ?_
  rw [Function.comp_apply, slope_def_module, h3, sub_zero, inv_inv]
  change _ = (t : ℂ) * ((pauliExp (t⁻¹ • y)).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  rw [pauliExp_smul_val, unitaryExpCurve, one_mul, Complex.real_smul]

variable {L : Fin 4 → ℕ}

/-- The sign of a Pauli component under transport along a link by `flatField`. -/
def seamSign (x : Site4D L) (μ : Fin 4) (c : Fin 3) : ℝ :=
  if x μ = -1 then (![![1, 1, 1], ![1, 1, 1], ![-1, -1, 1], ![-1, 1, -1]] : Fin 4 → Fin 3 → ℝ) μ c
  else 1

theorem flatField_conj (x : Site4D L) (μ : Fin 4) (y : Fin 3 → ℝ) :
    (flatField L (x, μ)).1 * pauliAlg y * ((flatField L (x, μ))⁻¹).1 =
      pauliAlg fun c => seamSign x μ c * y c := by
  change (flatField L (x, μ)).1 * pauliAlg y * (flatField L (x, μ)).1ᴴ = _
  have hcases : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by decide
  unfold flatField seamSign
  dsimp only
  split_ifs with h
  · rcases hcases μ with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.cons_val, OneMemClass.coe_one, qI_val, qJ_val, pauliAlg] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring_nf
  · simp [pauliAlg]

/-- Covariant shift by one site. -/
def transport (μ : Fin 4) (f : Site4D L → Fin 3 → ℝ) : Site4D L → Fin 3 → ℝ :=
  fun x c => seamSign x μ c * f (shiftSite x μ) c

/-- The covariant lattice curl. -/
def latticeCurl (a : Link4D L → Fin 3 → ℝ) (p : Plaquette4D L) : Fin 3 → ℝ := fun c =>
  a (p.1.1, p.1.2.1) c + transport p.1.2.1 (fun x => a (x, p.1.2.2)) p.1.1 c -
    transport p.1.2.2 (fun x => a (x, p.1.2.1)) p.1.1 c - a (p.1.1, p.1.2.2) c

/-- The first-order action of a gauge transformation, a covariant lattice gradient. -/
def gaugeShift (φ : Site4D L → Fin 3 → ℝ) (e : Link4D L) : Fin 3 → ℝ :=
  φ e.1 - transport e.2 φ e.1

/-- The field with exponential coordinates `y / t` around `flatField`. -/
noncomputable def nearFlat (y : Link4D L → Fin 3 → ℝ) (t : ℝ) : GaugeConfig 2 L := fun e =>
  pauliExp (t⁻¹ • y e) * flatField L e

theorem hsNormSq_I_smul_pauliAlg (y : Fin 3 → ℝ) :
    hsNormSq (Complex.I • pauliAlg y) = ∑ c, y c ^ 2 := by
  rw [hsNormSq_smul, hsNormSq_pauliAlg, Complex.norm_I, one_pow, one_mul]

theorem conjTranspose_I_smul_pauliAlg (y : Fin 3 → ℝ) :
    (Complex.I • pauliAlg y)ᴴ = Complex.I • pauliAlg (-y) := by
  have h : pauliAlg (-y) = -pauliAlg y := by
    have h1 := pauliAlg_smul (-1) y
    rwa [neg_one_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h1
  rw [conjTranspose_smul, (pauliAlg_isHermitian y).eq, h, smul_neg]
  change (starRingEnd ℂ) Complex.I • _ = _
  rw [Complex.conj_I, neg_smul]

theorem flat_conj_tangent (x : Site4D L) (μ : Fin 4) (y : Fin 3 → ℝ) :
    (flatField L (x, μ)).1 * (Complex.I • pauliAlg y) * ((flatField L (x, μ))⁻¹).1 =
      Complex.I • pauliAlg fun c => seamSign x μ c * y c := by
  rw [mul_smul_comm, smul_mul_assoc, flatField_conj]

theorem twist_mul_flat (p : Plaquette4D L) :
    plaquetteTwist 0 p * (flatField L (p.1.1, p.1.2.1) *
      flatField L (shiftSite p.1.1 p.1.2.1, p.1.2.2) *
        (flatField L (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹) = flatField L (p.1.1, p.1.2.2) := by
  obtain ⟨⟨x, μ, ν⟩, hμν⟩ := p
  have hne : μ ≠ ν := ne_of_lt hμν
  have h1 : flatField L (shiftSite x μ, ν) = flatField L (x, ν) := by
    simp only [flatField, shiftSite, Function.update_of_ne hne.symm]
  have h2 : flatField L (shiftSite x ν, μ) = flatField L (x, μ) := by
    simp only [flatField, shiftSite, Function.update_of_ne hne]
  dsimp only
  rw [h1, h2]
  have hcases : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by decide
  have hIJ : negOne * (qI * qJ * qI⁻¹) = qJ := by
    rw [qI_mul_qJ, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, negOne_mul_negOne,
      one_mul]
  unfold plaquetteTwist flatField
  dsimp only
  rcases hcases μ with rfl | rfl | rfl | rfl <;> rcases hcases ν with rfl | rfl | rfl | rfl <;>
    split_ifs <;> simp_all

theorem hasTangent_plaquette (y : Link4D L → Fin 3 → ℝ) (p : Plaquette4D L) :
    HasTangent (fun t => plaquetteTwist 0 p * plaquetteHolonomy (nearFlat y t) p)
      (Complex.I • pauliAlg (latticeCurl y p)) := by
  have hF := twist_mul_flat p
  have h1 := hasTangent_pauliExp (y (p.1.1, p.1.2.1))
  have h2 := (hasTangent_pauliExp (y (shiftSite p.1.1 p.1.2.1, p.1.2.2))).conj
    (flatField L (p.1.1, p.1.2.1))
  have h3 := ((hasTangent_pauliExp (y (shiftSite p.1.1 p.1.2.2, p.1.2.1))).inv).conj
    (flatField L (p.1.1, p.1.2.2))
  have h4 := (hasTangent_pauliExp (y (p.1.1, p.1.2.2))).inv
  have h := ((h1.mul h2).mul h3).mul h4
  rw [conjTranspose_I_smul_pauliAlg, conjTranspose_I_smul_pauliAlg, flat_conj_tangent,
    flat_conj_tangent, ← smul_add, ← smul_add, ← smul_add, ← pauliAlg_add, ← pauliAlg_add,
    ← pauliAlg_add] at h
  have e1 : (y (p.1.1, p.1.2.1) + (fun c => seamSign p.1.1 p.1.2.1 c *
      y (shiftSite p.1.1 p.1.2.1, p.1.2.2) c) + (fun c => seamSign p.1.1 p.1.2.2 c *
        (-y (shiftSite p.1.1 p.1.2.2, p.1.2.1)) c) + -y (p.1.1, p.1.2.2)) = latticeCurl y p := by
    funext c
    simp only [latticeCurl, transport, Pi.add_apply, Pi.neg_apply]
    ring
  rw [e1] at h
  refine Tendsto.congr (fun t => ?_) h
  congr 3
  change _ = plaquetteTwist 0 p * (_ * _ * (_ * _) * (_ * _)⁻¹ * (_ * _)⁻¹)
  beta_reduce
  have hc : ∀ g, plaquetteTwist 0 p * g = g * plaquetteTwist 0 p := fun g => center_comm _ g
  generalize flatField L (p.1.1, p.1.2.1) = F1 at hF ⊢
  generalize flatField L (shiftSite p.1.1 p.1.2.1, p.1.2.2) = F2 at hF ⊢
  generalize flatField L (shiftSite p.1.1 p.1.2.2, p.1.2.1) = F3 at hF ⊢
  generalize flatField L (p.1.1, p.1.2.2) = F4 at hF ⊢
  generalize plaquetteTwist 0 p = w at hF hc ⊢
  generalize pauliExp (t⁻¹ • y (p.1.1, p.1.2.1)) = E1
  generalize pauliExp (t⁻¹ • y (shiftSite p.1.1 p.1.2.1, p.1.2.2)) = E2
  generalize pauliExp (t⁻¹ • y (shiftSite p.1.1 p.1.2.2, p.1.2.1)) = E3
  generalize pauliExp (t⁻¹ • y (p.1.1, p.1.2.2)) = E4
  subst hF
  have hw : ∀ g : SUN 2, w * g * w⁻¹ = g := fun g => by rw [hc, mul_inv_cancel_right]
  have e2 : w * (F1 * F2 * F3⁻¹) * E3⁻¹ * (w * (F1 * F2 * F3⁻¹))⁻¹ =
      w * (F1 * F2 * F3⁻¹ * E3⁻¹ * (F1 * F2 * F3⁻¹)⁻¹) * w⁻¹ := by group
  have e3 : w * (E1 * F1 * (E2 * F2) * (E3 * F3)⁻¹ * (E4 * (w * (F1 * F2 * F3⁻¹)))⁻¹) =
      w * (E1 * F1 * E2 * F2 * F3⁻¹ * E3⁻¹ * (F1 * F2 * F3⁻¹)⁻¹) * w⁻¹ * E4⁻¹ := by group
  rw [e2, e3, hw, hw]
  group

variable [∀ μ, NeZero (L μ)]

theorem tendsto_twistedAction (y : Link4D L → Fin 3 → ℝ) :
    Tendsto (fun t => t ^ 2 * twistedAction 0 (nearFlat y t)) atTop
      (𝓝 (∑ p, ∑ c, latticeCurl y p c ^ 2 / 4)) := by
  have h : ∀ p : Plaquette4D L, Tendsto (fun t : ℝ => t ^ 2 *
      (1 - (plaquetteTwist 0 p * plaquetteHolonomy (nearFlat y t) p).1.trace.re / 2)) atTop
        (𝓝 (∑ c, latticeCurl y p c ^ 2 / 4)) := by
    intro p
    have h1 := (hasTangent_plaquette y p).tendsto_sd.div_const 4
    rw [hsNormSq_I_smul_pauliAlg, Finset.sum_div] at h1
    refine h1.congr fun t => ?_
    rw [sd_sq_one]
    ring
  refine (tendsto_finsetSum Finset.univ fun p _ => h p).congr fun t => ?_
  rw [twistedAction, Finset.mul_sum]

theorem tendsto_flatDev_gaugeTransform (y : Link4D L → Fin 3 → ℝ) (φ : Site4D L → Fin 3 → ℝ) :
    Tendsto (fun t => t ^ 2 * flatDev (gaugeTransform (fun x => pauliExp (t⁻¹ • φ x))
      (nearFlat y t))) atTop (𝓝 (∑ e, ∑ c, (y e c + gaugeShift φ e c) ^ 2)) := by
  have h : ∀ e : Link4D L, Tendsto (fun t : ℝ => t ^ 2 * sd (gaugeTransform
      (fun x => pauliExp (t⁻¹ • φ x)) (nearFlat y t) e) (flatField L e) ^ 2) atTop
        (𝓝 (∑ c, (y e c + gaugeShift φ e c) ^ 2)) := by
    intro e
    have h1 := (hasTangent_pauliExp (φ e.1)).mul (hasTangent_pauliExp (y e))
    have h2 := ((hasTangent_pauliExp (φ (shiftSite e.1 e.2))).inv).conj (flatField L (e.1, e.2))
    have h3 := h1.mul h2
    rw [conjTranspose_I_smul_pauliAlg, flat_conj_tangent, ← smul_add, ← smul_add, ← pauliAlg_add,
      ← pauliAlg_add] at h3
    have h4 := h3.tendsto_sd
    rw [hsNormSq_I_smul_pauliAlg] at h4
    have e1 : (∑ c, (φ e.1 + y e + fun c => seamSign e.1 e.2 c *
        (-φ (shiftSite e.1 e.2)) c) c ^ 2) = ∑ c, (y e c + gaugeShift φ e c) ^ 2 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [gaugeShift, transport, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [e1] at h4
    refine h4.congr fun t => ?_
    congr 2
    rw [← sd_mul_right _ _ (flatField L (e.1, e.2)), one_mul]
    congr 1
    simp only [gaugeTransform, nearFlat]
    group
  refine (tendsto_finsetSum Finset.univ fun e _ => h e).congr fun t => ?_
  rw [flatDev, Finset.mul_sum]

theorem flatDev_mul_flatField (V : GaugeConfig 2 L) :
    flatDev (fun e => V e * flatField L e) = ∑ e, sd (V e) 1 ^ 2 := by
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := sd_mul_right (V e) 1 (flatField L e)
  rw [one_mul] at h
  rw [h]

theorem sq_mul_flatDev_nearFlat_le (y : Link4D L → Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * flatDev (nearFlat y t) ≤ ∑ e, ∑ c, y e c ^ 2 := by
  unfold nearFlat
  rw [flatDev_mul_flatField fun e => pauliExp (t⁻¹ • y e), Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  refine (mul_le_mul_of_nonneg_left (sd_pauliExp_le _) (sq_nonneg t)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
