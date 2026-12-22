module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.Criterion
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.AxisExchange
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.GaussianValue
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.DeterminantRatio

/-!
# Weak-coupling mass gap on two long and two short directions with flux

Consider four-dimensional `SU(2)` lattice Yang--Mills theory with the Wilson action on a box
`a × b × ℓ₂ × ℓ₃` with one unit of 't Hooft flux through the short directions, averaged over the two
fluxes through the first two directions that are seen by the transfer matrix.  For fixed `ℓ₂, ℓ₃` and
all large `β` the transfer matrix in the first direction has a simple largest eigenvalue and a gap
that is bounded from below uniformly in `b` and in `β`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Filter Topology TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal

/-- The constant per lattice site in the weak-coupling limit. -/
noncomputable def weakConst : ℝ := ((haarConst * colorGauss) ^ 3).toReal

theorem ofReal_weakConst : ENNReal.ofReal weakConst = (haarConst * colorGauss) ^ 3 :=
  ENNReal.ofReal_toReal (ENNReal.pow_ne_top (ENNReal.mul_ne_top haarConst_ne_top colorGauss_ne_top))

theorem weakConst_pos : 0 < weakConst := by
  rw [← ENNReal.ofReal_pos, ofReal_weakConst]
  exact pos_iff_ne_zero.mpr (pow_ne_zero 3 (mul_ne_zero haarConst_ne_zero colorGauss_ne_zero))

/-- **Weak-coupling limit of the partition function with flux.** -/
theorem tendsto_twistedPartition_det (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Tendsto (fun t : ℝ => t ^ (9 * Fintype.card (Site4D L)) * twistedPartition L (t ^ 2)) atTop
      (𝓝 (weakConst ^ Fintype.card (Site4D L) / LinearMap.det (covLaplacian L))) := by
  have hc := coercivity_pos (L := L)
  have hD := det_covLaplacian_pos (L := L)
  have hη : 0 < 1 / (2 * coercivity L) := by positivity
  have h := tendsto_twistedPartition hη (L := L) (by field_simp; exact le_rfl)
  have h1 : haarConst ^ (3 * Fintype.card (Site4D L)) *
      gaussianPartition L (1 / (2 * coercivity L)) =
        ENNReal.ofReal (weakConst ^ Fintype.card (Site4D L) /
          LinearMap.det (covLaplacian L)) := by
    rw [gaussianPartition_eq hη, ENNReal.ofReal_div_of_pos hD, ENNReal.ofReal_pow weakConst_pos.le,
      ofReal_weakConst, ← pow_mul, mul_pow, mul_div_assoc]
  rw [h1] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  rw [ENNReal.toReal_ofReal (div_nonneg (pow_nonneg weakConst_pos.le _) hD.le)] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg ht _) (twistedPartition_pos _).le)

theorem twistedPartition_congr {L L' : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (L' μ)]
    (h : L = L') (β : ℝ) : twistedPartition L β = twistedPartition L' β := by
  subst h
  rfl

instance neZero_box (a b ℓ₂ ℓ₃ : ℕ) [NeZero a] [NeZero b] [NeZero ℓ₂] [NeZero ℓ₃] (μ : Fin 4) :
    NeZero (![a, b, ℓ₂, ℓ₃] μ) := by
  fin_cases μ <;> assumption

instance neZero_slice (b ℓ₂ ℓ₃ : ℕ) [NeZero b] [NeZero ℓ₂] [NeZero ℓ₃] (j : Fin 3) :
    NeZero (![b, ℓ₂, ℓ₃] j) := by
  fin_cases j <;> assumption

theorem card_site_box (a b ℓ₂ ℓ₃ : ℕ) [NeZero a] [NeZero b] [NeZero ℓ₂] [NeZero ℓ₃] :
    Fintype.card (Site4D ![a, b, ℓ₂, ℓ₃]) = a * b * ℓ₂ * ℓ₃ := by
  rw [Fintype.card_pi, Fin.prod_univ_four]
  simp only [ZMod.card]
  rfl

theorem card_slice_box (b ℓ₂ ℓ₃ : ℕ) [NeZero b] [NeZero ℓ₂] [NeZero ℓ₃] :
    Fintype.card (SliceSite ![b, ℓ₂, ℓ₃] × Fin 3) = b * ℓ₂ * ℓ₃ * 3 := by
  rw [Fintype.card_prod, Fintype.card_pi, Fin.prod_univ_three, Fintype.card_fin]
  simp only [ZMod.card]
  rfl

theorem sliceExtents_box (a b ℓ₂ ℓ₃ : ℕ) : sliceExtents ![a, b, ℓ₂, ℓ₃] = ![b, ℓ₂, ℓ₃] := rfl

variable (ℓ₂ ℓ₃ : ℕ) [NeZero ℓ₂] [NeZero ℓ₃]

/-- At one size the criterion holds for all large `β`. -/
theorem exists_criterion_weak_coupling : ∃ (n : ℕ) (_ : NeZero n) (β₁ : ℝ), Even n ∧ 0 < β₁ ∧
    ∀ β, β₁ ≤ β → twistedPartition ![n, 2 * n, ℓ₂, ℓ₃] β ^ 2 ≤
      (1 + 1 / 500) * twistedPartition ![2 * n, 2 * n, ℓ₂, ℓ₃] β := by
  have h2 : (0 : ℝ) < ℓ₂ := Nat.cast_pos.mpr (NeZero.pos _)
  have hr : 1 < 1 + √(4 / ((ℓ₂ : ℝ) ^ 2 + (ℓ₃ : ℝ) ^ 2)) := by
    have : 0 < √(4 / ((ℓ₂ : ℝ) ^ 2 + (ℓ₃ : ℝ) ^ 2)) := Real.sqrt_pos.mpr (by positivity)
    linarith
  obtain ⟨n, hn, hev, hprod⟩ := exists_prod_cycleFactor_le hr (ε := 1 / 1000) (by norm_num)
    (2 * ℓ₂ * ℓ₃ * 3)
  have hn0 : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z, hz, hdet⟩ := exists_det_covLaplacian ![2 * n, ℓ₂, ℓ₃]
  have hd1 : LinearMap.det (covLaplacian ![n, 2 * n, ℓ₂, ℓ₃]) = ∏ j, cycleFactor n (z j) :=
    hdet _ (sliceExtents_box _ _ _ _)
  have hd2 : LinearMap.det (covLaplacian ![2 * n, 2 * n, ℓ₂, ℓ₃]) =
      ∏ j, cycleFactor (2 * n) (z j) := hdet _ (sliceExtents_box _ _ _ _)
  have hratio := hprod z (by rw [card_slice_box]; ring) hz
  rw [← hd1, ← hd2] at hratio
  have hp1 := det_covLaplacian_pos (L := ![n, 2 * n, ℓ₂, ℓ₃])
  have hp2 := det_covLaplacian_pos (L := ![2 * n, 2 * n, ℓ₂, ℓ₃])
  have t1 := (tendsto_twistedPartition_det ![n, 2 * n, ℓ₂, ℓ₃]).pow 2
  have t2 := (tendsto_twistedPartition_det ![2 * n, 2 * n, ℓ₂, ℓ₃]).const_mul (1 + 1 / 500)
  have hV : Fintype.card (Site4D ![2 * n, 2 * n, ℓ₂, ℓ₃]) =
      2 * Fintype.card (Site4D ![n, 2 * n, ℓ₂, ℓ₃]) := by
    rw [card_site_box, card_site_box]; ring
  rw [hV] at t2
  generalize Fintype.card (Site4D ![n, 2 * n, ℓ₂, ℓ₃]) = V at t1 t2
  generalize LinearMap.det (covLaplacian ![n, 2 * n, ℓ₂, ℓ₃]) = d₁ at t1 hratio hp1
  generalize LinearMap.det (covLaplacian ![2 * n, 2 * n, ℓ₂, ℓ₃]) = d₂ at t2 hratio hp2
  have hw : 0 < weakConst ^ (2 * V) := pow_pos weakConst_pos _
  have hlt : (weakConst ^ V / d₁) ^ 2 < (1 + 1 / 500) * (weakConst ^ (2 * V) / d₂) := by
    rw [div_pow, ← pow_mul, mul_comm V 2, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) hp2]
    have h3 : 0 < weakConst ^ (2 * V) * d₁ ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hratio hw.le
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp (t1.eventually_lt t2 hlt)
  have hT1 : (0 : ℝ) < max T 1 := lt_max_of_lt_right one_pos
  refine ⟨n, hn0, max T 1 ^ 2, hev, by positivity, fun β hβ => ?_⟩
  have hs : max T 1 ≤ √β := Real.le_sqrt_of_sq_le hβ
  have hs0 : 0 < √β := hT1.trans_le hs
  have h5 := hT (√β) ((le_max_left _ _).trans hs)
  rw [Real.sq_sqrt (Real.sqrt_pos.mp hs0).le] at h5
  have hpow : 0 < √β ^ (9 * (2 * V)) := pow_pos hs0 _
  have h6 : √β ^ (9 * (2 * V)) = (√β ^ (9 * V)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  refine le_of_mul_le_mul_left ?_ hpow
  calc √β ^ (9 * (2 * V)) * twistedPartition ![n, 2 * n, ℓ₂, ℓ₃] β ^ 2
      = (√β ^ (9 * V) * twistedPartition ![n, 2 * n, ℓ₂, ℓ₃] β) ^ 2 := by rw [h6, mul_pow]
    _ ≤ _ := h5.le
    _ = _ := by ring

/-- **Weak-coupling mass gap at fixed short extents.**  There are a length `n` and a coupling `β₁`,
depending only on the short extents `ℓ₂, ℓ₃`, such that for all `β ≥ β₁` and every length `b ≥ 2 n`
the partition functions `twistedPartition ![a, b, ℓ₂, ℓ₃] β` are the traces `∑ i, ev i ^ a` of a
nonnegative spectrum whose largest element is simple and exceeds all others by a factor of at least
`exp ((9 / 10) / n)`. -/
theorem exists_gap_weak_coupling : ∃ (n : ℕ) (β₁ : ℝ), 0 < n ∧ 0 < β₁ ∧
    ∀ β, β₁ ≤ β → ∀ (b : ℕ) [NeZero b], 2 * n ≤ b →
      ∃ (ι : Type) (ev : ι → ℝ) (top : ι), (∀ i, 0 ≤ ev i) ∧ 0 < ev top ∧
        (∀ i, i ≠ top → ev i ≤ Real.exp (-(9 / 10) / n) * ev top) ∧
          ∀ (a : ℕ) [NeZero a],
            HasSum (fun i => ev i ^ a) (twistedPartition ![a, b, ℓ₂, ℓ₃] β) := by
  obtain ⟨n, hn, β₁, hev, hβ₁, hcrit⟩ := exists_criterion_weak_coupling ℓ₂ ℓ₃
  refine ⟨n, β₁, NeZero.pos n, hβ₁, fun β hβ b hb0 hb => ?_⟩
  have hβ0 : 0 ≤ β := hβ₁.le.trans hβ
  have hex : ∀ c : ℕ, ∃ (ι : Type) (ev : ι → ℝ), (∀ i, 0 ≤ ev i) ∧ ∀ [NeZero c],
      ∀ (a : ℕ) [NeZero a], HasSum (fun i => ev i ^ a) (twistedPartition ![a, c, ℓ₂, ℓ₃] β) := by
    intro c
    by_cases hc : c = 0
    · exact ⟨Unit, fun _ => 0, fun _ => le_rfl, fun {h} => absurd hc h.ne⟩
    · have : NeZero c := ⟨hc⟩
      obtain ⟨ι, ev, h0, h⟩ := exists_eigenvalues_twistedPartition ![c, ℓ₂, ℓ₃] hβ0
      exact ⟨ι, ev, h0, fun a _ => h ![a, c, ℓ₂, ℓ₃] (sliceExtents_box _ _ _ _)⟩
  choose ι ev h0 hsum using hex
  let F : TraceFamily ι :=
    { ev := ev
      Z := fun a c => if h : 0 < a ∧ 0 < c then
        have : NeZero a := ⟨h.1.ne'⟩
        have : NeZero c := ⟨h.2.ne'⟩
        twistedPartition ![a, c, ℓ₂, ℓ₃] β else 0
      ev_nonneg := h0
      hasSum := fun {a c} ha hc => by
        have : NeZero a := ⟨ha.ne'⟩
        have : NeZero c := ⟨hc.ne'⟩
        rw [dite_eq_left ⟨ha, hc⟩]
        exact hsum c a
      Z_pos := fun {a c} ha hc => by
        have : NeZero a := ⟨ha.ne'⟩
        have : NeZero c := ⟨hc.ne'⟩
        rw [dite_eq_left ⟨ha, hc⟩]
        exact twistedPartition_pos β
      symm := fun {a c} ha hc => by
        have : NeZero a := ⟨ha.ne'⟩
        have : NeZero c := ⟨hc.ne'⟩
        rw [dite_eq_left ⟨ha, hc⟩, dite_eq_left ⟨hc, ha⟩, ← twistedPartition_flip]
        refine twistedPartition_congr ?_ β
        funext μ
        fin_cases μ <;> rfl }
  have hZ : ∀ (a c : ℕ) [NeZero a] [NeZero c], F.Z a c = twistedPartition ![a, c, ℓ₂, ℓ₃] β :=
    fun a c _ _ => dite_eq_left ⟨NeZero.pos a, NeZero.pos c⟩
  have hF : F.Z n (2 * n) ^ 2 ≤ (1 + 1 / 500) * F.Z (2 * n) (2 * n) := by
    rw [hZ, hZ]
    exact hcrit β hβ
  obtain ⟨top, htop, hgap⟩ := F.exists_isTop_forall_ne_le (NeZero.pos n) hev hF hb
  exact ⟨ι b, ev b, top, h0 b, htop.1, hgap, fun a _ => hsum b a⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
