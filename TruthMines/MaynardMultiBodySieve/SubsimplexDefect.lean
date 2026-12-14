import TruthMines.TwinPrimeActiveTubeBounds.ActiveTubeReduction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Telescoping Sub-Simplex Defect Hierarchy for the Maynard–Tao Functional

This module establishes the exact homogeneous sub-simplex defect functional
`subsimplexDefect N k f` (`D_{k+1, N+1}(f)`) on the `(k + 1)`-dimensional standard simplex
`R_{k+1}`, proves the all-dimension Polymath8b Corollary 6.4 bound
`M_{N+1} ≤ ((N + 1) / N) log (N + 1)` directly in multiplication form (with zero boundary
division singularity), and proves the exact one-coordinate telescoping slice identity
`subsimplexDefect_step_eq` together with the full `L^2` coercivity transfer theorem
`standardMaynardConstant_le_of_subsimplexDefect`:

* Every lower bound `subsimplexDefect N m g ≥ γ · I_{m+1}(g)` (`0 ≤ γ`, `m ≤ N`) on continuous
  functions on a lower-dimensional simplex `R_{m+1}` propagates monotonically through every higher
  simplex up to `R_{N+1}` with strictly favorable collar weight
  `1 + ((N - m) / (m + 1)) (1 - ∑ t_j) ≥ 1`, and extends by `L^2` density and `L^2`-boundedness of
  the marginal fiber operators to all admissible `L^2(R_{N+1})` test functions, forcing
  $$M_{N+1} \;\le\; \frac{N + 1}{N} \log (N + 1) \;-\; \gamma.$$

This forms the exact dimensional-reduction upper-bound engine for our campaign on Polymath8b's
`M_{53} ≷ 4` threshold problem (`arXiv:1407.4897`, Footnote 2 and Corollary 6.4).
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
open TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.MaynardMultiBodySieve

/-! ## Section 1: Non-dependent `Fin.insertNth` helpers, parametric compact integrals, and outer-slice Fubini -/

private lemma insertNth_real_same {n : ℕ} (i : Fin (n + 1)) (u : ℝ) (s : Fin n → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) i u s i = u :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i u s

private lemma insertNth_real_succAbove {n : ℕ} (i : Fin (n + 1)) (u : ℝ) (s : Fin n → ℝ)
    (j : Fin n) :
    Fin.insertNth (α := fun _ => ℝ) i u s (i.succAbove j) = s j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i u s j

/-- Parametric continuity of `w ↦ ∫ x in K, G (w, x)` when `G : ℝ × α → ℝ` is continuous and `K` is
compact and measurable with finite volume. -/
private lemma continuous_setIntegral_prod_compact {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_meas : MeasurableSet K)
    {G : ℝ × (Fin n → ℝ) → ℝ} (hG : Continuous G) :
    Continuous (fun w : ℝ => ∫ x in K, G (w, x)) := by
  refine continuous_iff_continuousAt.mpr (fun w₀ => ?_)
  let B_ball := Metric.closedBall w₀ 1
  have hBK : IsCompact (B_ball ×ˢ K) := (isCompact_closedBall w₀ 1).prod hK_comp
  rcases hBK.exists_bound_of_continuousOn hG.continuousOn with ⟨C_b, hC_b⟩
  refine continuousAt_of_dominated
    (bound := fun _ => C_b)
    (Filter.Eventually.of_forall (fun w =>
      (hG.comp (Continuous.prodMk_right w)).aestronglyMeasurable))
    (Filter.eventually_iff_exists_mem.mpr ⟨B_ball, Metric.closedBall_mem_nhds w₀ zero_lt_one,
      fun w hw => by
        rw [ae_restrict_iff' hK_meas]
        exact Filter.Eventually.of_forall (fun s hs => hC_b (w, s) ⟨hw, hs⟩)⟩)
    (integrableOn_const (hs := hK_comp.measure_lt_top.ne))
    (Filter.Eventually.of_forall (fun s =>
      (hG.comp (Continuous.prodMk_left s)).continuousAt))

/-- Continuity of `(w, x) ↦ ℓ.insertNth w ((1 - w) • x)` on `ℝ × (Fin (k + 1) → ℝ)`. -/
private lemma continuous_insertNth_rescaled {k : ℕ} (ℓ : Fin (k + 2)) :
    Continuous (fun p : ℝ × (Fin (k + 1) → ℝ) =>
      Fin.insertNth (α := fun _ => ℝ) ℓ p.1 (fun j => (1 - p.1) * p.2 j)) := by
  refine continuous_pi (fun r => ?_)
  rcases eq_or_ne r ℓ with rfl | hr
  · simp_rw [insertNth_real_same]
    exact continuous_fst
  · obtain ⟨r₁, hsr₁⟩ := Fin.exists_succAbove_eq hr
    rw [← hsr₁]
    simp_rw [insertNth_real_succAbove]
    exact (continuous_const.sub continuous_fst).mul
      ((continuous_apply (A := fun _ => ℝ) r₁).comp continuous_snd)

/-- Slicing `scale • R_{k+1}` by its `ℓ`-th coordinate `w ∈ [0, scale]` on the outside and
the remaining `k` coordinates `z ∈ (scale - w) • R_k` on the inside. -/
theorem setIntegral_dilatedSimplex_eq_outer_slice {k : ℕ} {scale : ℝ} (hscale : 0 ≤ scale)
    (ℓ : Fin (k + 1)) (G : (Fin (k + 1) → ℝ) → ℝ)
    (hInt : IntegrableOn G (dilatedSimplex (k + 1) scale) volume) :
    ∫ t in dilatedSimplex (k + 1) scale, G t =
      ∫ w in (0 : ℝ)..scale,
        ∫ z in dilatedSimplex k (scale - w), G (ℓ.insertNth w z) := by
  let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) ℓ
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) ℓ
  let T : Set (ℝ × (Fin k → ℝ)) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) scale ∧ p.2 ∈ dilatedSimplex k (scale - p.1)}
  have hsymm_eq : ∀ p : ℝ × (Fin k → ℝ), e.symm p = ℓ.insertNth p.1 p.2 := fun _ => rfl
  have hmem_T_iff : ∀ (w : ℝ) (z : Fin k → ℝ),
      (w, z) ∈ T ↔ ℓ.insertNth w z ∈ dilatedSimplex (k + 1) scale := by
    intro w z
    rw [insertNth_mem_dilatedSimplex_iff]
    change (w ∈ Set.Icc (0 : ℝ) scale ∧ z ∈ dilatedSimplex k (scale - w)) ↔ _
    simp only [Set.mem_Icc, dilatedSimplex]
    constructor
    · rintro ⟨⟨hw0, _⟩, hz0, hzs⟩
      exact ⟨⟨hw0, hz0⟩, by linarith⟩
    · rintro ⟨⟨hw0, hz0⟩, hsum⟩
      have hzs_nonneg : 0 ≤ ∑ j : Fin k, z j := Finset.sum_nonneg (fun j _ => hz0 j)
      exact ⟨⟨hw0, by linarith⟩, hz0, by linarith⟩
  have hpre : e ⁻¹' T = dilatedSimplex (k + 1) scale := by
    ext t
    have hrt : ℓ.insertNth (e t).1 (e t).2 = t := by
      rw [← hsymm_eq (e t), e.symm_apply_apply]
    change (e t ∈ T) ↔ t ∈ dilatedSimplex (k + 1) scale
    conv_rhs => rw [← hrt]
    exact hmem_T_iff (e t).1 (e t).2
  have hG_comp : ((fun p : ℝ × (Fin k → ℝ) => G (e.symm p)) ∘ e) = G := by
    funext t; simp [Function.comp]
  have htrans : ∫ t in dilatedSimplex (k + 1) scale, G t =
      ∫ p in T, G (e.symm p) := by
    conv_lhs => rw [← hpre, ← hG_comp]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => G (e.symm p)) T
  rw [htrans]
  have hT_meas : MeasurableSet T := by
    have hw0 : MeasurableSet {p : ℝ × (Fin k → ℝ) | (0 : ℝ) ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have hws : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.1 ≤ scale} :=
      measurableSet_le measurable_fst measurable_const
    have hz0 : MeasurableSet {p : ℝ × (Fin k → ℝ) | ∀ j : Fin k, 0 ≤ p.2 j} := by
      have : {p : ℝ × (Fin k → ℝ) | ∀ j : Fin k, 0 ≤ p.2 j} =
          ⋂ j : Fin k, {p : ℝ × (Fin k → ℝ) | 0 ≤ p.2 j} := by
        ext p; simp
      rw [this]
      exact MeasurableSet.iInter (fun j =>
        measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd))
    have hzs : MeasurableSet {p : ℝ × (Fin k → ℝ) | ∑ j : Fin k, p.2 j ≤ scale - p.1} :=
      measurableSet_le
        (Finset.measurable_sum Finset.univ (fun j _ => (measurable_pi_apply j).comp measurable_snd))
        (measurable_const.sub measurable_fst)
    have hTeq : T = ({p : ℝ × (Fin k → ℝ) | (0 : ℝ) ≤ p.1} ∩
        {p : ℝ × (Fin k → ℝ) | p.1 ≤ scale}) ∩
        ({p : ℝ × (Fin k → ℝ) | ∀ j : Fin k, 0 ≤ p.2 j} ∩
          {p : ℝ × (Fin k → ℝ) | ∑ j : Fin k, p.2 j ≤ scale - p.1}) := by
      ext p; simp [T, Set.Icc, dilatedSimplex]
    rw [hTeq]
    exact (hw0.inter hws).inter (hz0.inter hzs)
  have hIntT : IntegrableOn (fun p : ℝ × (Fin k → ℝ) => G (e.symm p)) T volume := by
    rw [← hpre, ← hG_comp] at hInt
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp hInt
  have hInd : Integrable (T.indicator (fun p : ℝ × (Fin k → ℝ) => G (e.symm p)))
      (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using (integrable_indicator_iff hT_meas).mpr hIntT
  rw [← integral_indicator hT_meas]
  change ∫ p : ℝ × (Fin k → ℝ), T.indicator (fun p => G (e.symm p)) p ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod _ hInd]
  rw [intervalIntegral.integral_of_le hscale, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
  dsimp only
  by_cases hw : w ∈ Set.Icc (0 : ℝ) scale
  · rw [Set.indicator_of_mem hw, ← integral_indicator (measurableSet_dilatedSimplex k (scale - w))]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    dsimp only
    by_cases hz : z ∈ dilatedSimplex k (scale - w)
    · have hm : (w, z) ∈ T := ⟨hw, hz⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hz, hsymm_eq]
    · have hm : (w, z) ∉ T := fun h => hz h.2
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hz]
  · rw [Set.indicator_of_notMem hw]
    have hzero : (fun z : Fin k → ℝ => T.indicator (fun p => G (e.symm p)) (w, z)) = fun _ => 0 := by
      ext z
      have hm : (w, z) ∉ T := fun h => hw h.1
      exact Set.indicator_of_notMem hm (fun p => G (e.symm p))
    simp [hzero]

/-! ## Section 2: Exact 1D Polymath fiber defect and All-Dimension Polymath8b Corollary 6.4 -/

/-- Exact 1D logarithmic integral `∫_0^L (L / N + u)⁻¹ du = log (N + 1)` for `N ≥ 1` and `L > 0`. -/
lemma intervalIntegral_inv_div_add {N : ℕ} (hN : 1 ≤ N) {L : ℝ} (hL : 0 < L) :
    (∫ u in (0 : ℝ)..L, (L / (N : ℝ) + u)⁻¹) = Real.log ((N : ℝ) + 1) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  have hLN : 0 < L / (N : ℝ) := div_pos hL hNR
  let H : ℝ → ℝ := fun u => Real.log (L / (N : ℝ) + u)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L, HasDerivAt H ((L / (N : ℝ) + u)⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le hL.le] at hu
    have hpos : 0 < L / (N : ℝ) + u := by linarith [hu.1]
    convert ((hasDerivAt_id' u).const_add (L / (N : ℝ))).log hpos.ne' using 1
    ring
  have hcont : ContinuousOn (fun u : ℝ => (L / (N : ℝ) + u)⁻¹) (Set.Icc (0 : ℝ) L) :=
    (continuousOn_const.add continuousOn_id).inv₀ (fun u hu => ne_of_gt (by dsimp; linarith [hu.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hL.le)]
  dsimp [H]
  rw [add_zero, ← Real.log_div (by linarith) hLN.ne']
  congr 1
  field_simp [hL.ne', hNR.ne']
  ring

/-- **1D Multiplication-Form Polymath Fiber Inequality**:
For every `N ≥ 1`, every `L ≥ 0`, and every square-integrable and integrable `g` on `[0, L]`,
`(∫_0^L g(u) du)^2 ≤ log(N + 1) · ∫_0^L (L / N + u) g(u)^2 du` (holding cleanly at `L = 0` as well
as `L > 0` with zero division singularity). -/
theorem oneDim_polymath_fiber_le {N : ℕ} (hN : 1 ≤ N) {L : ℝ} (hL : 0 ≤ L)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 L)
    (hg2 : IntervalIntegrable (fun u => (g u) ^ 2) volume 0 L) :
    (∫ u in (0 : ℝ)..L, g u) ^ 2 ≤
      Real.log ((N : ℝ) + 1) * ∫ u in (0 : ℝ)..L, (L / (N : ℝ) + u) * (g u) ^ 2 := by
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · simp
  · have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
    have hLN : 0 < L / (N : ℝ) := div_pos hLpos hNR
    let w : ℝ → ℝ := fun u => (L / (N : ℝ) + u)⁻¹
    have hw_pos : ∀ u ∈ Set.Icc (0 : ℝ) L, 0 < w u := fun u hu =>
      inv_pos.mpr (by linarith [hu.1])
    have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) L) :=
      (continuousOn_const.add continuousOn_id).inv₀ (fun u hu => ne_of_gt (by dsimp; linarith [hu.1]))
    have hw_int : IntervalIntegrable w volume 0 L := hw_cont.intervalIntegrable_of_Icc hL
    have hdiv_eq : (fun u : ℝ => (g u) ^ 2 / w u) = fun u => (L / (N : ℝ) + u) * (g u) ^ 2 := by
      ext u; dsimp [w]; rw [div_inv_eq_mul, mul_comm]
    have hprod_int : IntervalIntegrable (fun u => (L / (N : ℝ) + u) * (g u) ^ 2) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL] at hg2 ⊢
      have hmeas : AEStronglyMeasurable (fun u : ℝ => (L / (N : ℝ) + u) * (g u) ^ 2)
          (volume.restrict (Set.Ioc 0 L)) :=
        ((continuous_const.add continuous_id).aestronglyMeasurable).mul hg2.aestronglyMeasurable
      refine Integrable.mono' (hg2.const_mul (L / (N : ℝ) + L)) hmeas ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with u hu
      have hu1 : 0 ≤ L / (N : ℝ) + u := by linarith [hu.1]
      have hu2 : L / (N : ℝ) + u ≤ L / (N : ℝ) + L := by linarith [hu.2]
      rw [Real.norm_of_nonneg (mul_nonneg hu1 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)
    have hfg_int : IntervalIntegrable (fun u => (g u) ^ 2 / w u) volume 0 L := by
      rwa [hdiv_eq]
    have hcs := sq_intervalIntegral_le_mul_intervalIntegral_div hL hg hw_int hfg_int hw_pos
    rw [hdiv_eq, intervalIntegral_inv_div_add hN hLpos] at hcs
    exact hcs

/-- The `(k + 1)`-dimensional homogeneous Polymath weight
`W_{N, k}(x) = log(N + 1) · (((k + 1) + (N - k) ∑_j x_j) / N)` on `R_{k+1}`. -/
noncomputable def polymathWeight (N k : ℕ) (x : Fin (k + 1) → ℝ) : ℝ :=
  Real.log ((N : ℝ) + 1) *
    (((k : ℝ) + 1 + ((N : ℝ) - (k : ℝ)) * ∑ j : Fin (k + 1), x j) / (N : ℝ))

/-- The exact homogeneous sub-simplex defect functional `D_{k+1, N+1}(f)` on `R_{k+1}`:
`∫_{R_{k+1}} W_{N, k}(x) f(x)^2 dx - ∑_{i=0}^k J_i(f)`. -/
noncomputable def subsimplexDefect (N k : ℕ) (f : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  (∫ x in standardSimplex (k + 1), polymathWeight N k x * (f x) ^ 2) -
    totalStandardMarginalEnergy f

lemma continuous_polymathWeight (N k : ℕ) : Continuous (polymathWeight N k) := by
  unfold polymathWeight
  exact continuous_const.mul
    ((continuous_const.add (continuous_const.mul
      (continuous_finsetSum Finset.univ (fun j _ => continuous_apply j)))).div_const _)

lemma polymathWeight_self_eq {N : ℕ} (hN : 1 ≤ N) (t : Fin (N + 1) → ℝ) :
    polymathWeight N N t = (((N : ℝ) + 1) / (N : ℝ)) * Real.log ((N : ℝ) + 1) := by
  unfold polymathWeight
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hNR]
  ring

lemma subsimplexDefect_self_eq {N : ℕ} (hN : 1 ≤ N) (F : (Fin (N + 1) → ℝ) → ℝ) :
    subsimplexDefect N N F =
      (((N : ℝ) + 1) / (N : ℝ)) * Real.log ((N : ℝ) + 1) *
        standardSimplexEnergy (N + 1) F - totalStandardMarginalEnergy F := by
  unfold subsimplexDefect standardSimplexEnergy simplexEnergy standardSimplex
  have hcongr : (∫ x in dilatedSimplex (N + 1) 1, polymathWeight N N x * (F x) ^ 2) =
      (((N : ℝ) + 1) / (N : ℝ)) * Real.log ((N : ℝ) + 1) *
        ∫ x in dilatedSimplex (N + 1) 1, (F x) ^ 2 := by
    simp_rw [polymathWeight_self_eq hN]
    exact integral_const_mul _ _
  rw [hcongr]

lemma sum_deletedSum_eq {m : ℕ} (t : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), deletedSum i t = (m : ℝ) * ∑ i : Fin (m + 1), t i := by
  have h1 : ∀ i : Fin (m + 1), deletedSum i t = (∑ j : Fin (m + 1), t j) - t i := by
    intro i
    have h := sum_eq_add_deletedSum i t
    linarith
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma sum_polymath_fiber_weights_eq {N : ℕ} (hN : 1 ≤ N) (t : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), ((1 - deletedSum i t) / (N : ℝ) + t i) = ((N : ℝ) + 1) / (N : ℝ) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_del := sum_deletedSum_eq t
  have hmul : (N : ℝ) * ∑ i : Fin (N + 1), ((1 - deletedSum i t) / (N : ℝ) + t i) =
      (N : ℝ) + 1 := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin (N + 1),
        (N : ℝ) * ((1 - deletedSum i t) / (N : ℝ) + t i) =
          1 - deletedSum i t + (N : ℝ) * t i := fun i => by
      field_simp [hNR]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, hsum_del]
    ring
  exact (eq_div_iff hNR).mpr (by linarith)

/-- **Full-Dimension Sub-Simplex Defect Nonnegativity (`D_{N+1, N+1}(F) ≥ 0`)**:
For every `N ≥ 1` and every square-integrable and integrable `F` on `R_{N+1}`,
`0 ≤ subsimplexDefect N N F`. -/
theorem subsimplexDefect_self_nonneg {N : ℕ} (hN : 1 ≤ N)
    {F : (Fin (N + 1) → ℝ) → ℝ}
    (hF2 : IntegrableOn (fun t => (F t) ^ 2) (standardSimplex (N + 1)) volume)
    (hF1 : IntegrableOn F (standardSimplex (N + 1)) volume) :
    0 ≤ subsimplexDefect N N F := by
  rw [subsimplexDefect_self_eq hN F, sub_nonneg]
  unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy truncatedMarginalEnergy
    standardSimplexEnergy simplexEnergy
  simp only [sub_zero, add_zero]
  have hK := isCompact_standardSimplex (N + 1)
  have hw_int : ∀ i : Fin (N + 1),
      IntegrableOn (fun t => ((1 - deletedSum i t) / (N : ℝ) + t i) * (F t) ^ 2)
        (dilatedSimplex (N + 1) 1) volume := by
    intro i
    have hcont : Continuous (fun t : Fin (N + 1) → ℝ => (1 - deletedSum i t) / (N : ℝ) + t i) := by
      unfold deletedSum deletedCoord
      exact ((continuous_const.sub (continuous_finsetSum Finset.univ
        (fun j _ => continuous_apply (i.succAbove j)))).div_const _).add (continuous_apply i)
    exact hF2.continuousOn_mul hcont.continuousOn hK
  have hterm_le : ∀ i : Fin (N + 1),
      (∫ s in dilatedSimplex N 1, (marginalFiberIntegral 1 i F s) ^ 2) ≤
        Real.log ((N : ℝ) + 1) *
          ∫ t in dilatedSimplex (N + 1) 1,
            ((1 - deletedSum i t) / (N : ℝ) + t i) * (F t) ^ 2 := by
    intro i
    have htube_eq : activeTubeSet 1 1 i = dilatedSimplex (N + 1) 1 := by
      ext t
      simp only [activeTubeSet, Set.mem_sep_iff, and_iff_left_iff_imp]
      intro ht
      have hsum := ht.2
      have hti := ht.1 i
      rw [sum_eq_add_deletedSum i t] at hsum
      linarith
    rw [setIntegral_dilatedSimplex_eq_iterated 1 i _ (hw_int i), ← integral_const_mul]
    have hF_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i (G := F)
      (by rwa [htube_eq])
    have hF2_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
      (G := fun t => (F t) ^ 2) (by rwa [htube_eq])
    have hw_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
      (G := fun t => ((1 - deletedSum i t) / (N : ℝ) + t i) * (F t) ^ 2)
      (by rw [htube_eq]; exact hw_int i)
    have hae : ∀ᵐ s ∂(volume.restrict (dilatedSimplex N 1)),
        (marginalFiberIntegral 1 i F s) ^ 2 ≤
          Real.log ((N : ℝ) + 1) *
            ∫ u in (0 : ℝ)..(1 - ∑ j : Fin N, s j),
              (((1 - deletedSum i (Fin.insertNth (α := fun _ => ℝ) i u s)) / (N : ℝ) +
                (Fin.insertNth (α := fun _ => ℝ) i u s) i) *
                (F (i.insertNth u s)) ^ 2) := by
      have hae1 := hF_fub.1
      have hae2 := hF2_fub.1
      rw [ae_restrict_iff' (measurableSet_dilatedSimplex N 1)] at hae1 hae2 ⊢
      filter_upwards [hae1, hae2] with s hFi hF2i hs
      have hL : 0 ≤ 1 - ∑ j : Fin N, s j := by have := hs.2; linarith
      have h1d := oneDim_polymath_fiber_le hN hL (hFi hs) (hF2i hs)
      unfold marginalFiberIntegral
      refine h1d.trans_eq ?_
      congr 1
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      rw [deletedSum_insertNth, insertNth_real_same]
    have hsq_meas : AEStronglyMeasurable (fun s => (marginalFiberIntegral 1 i F s) ^ 2)
        (volume.restrict (dilatedSimplex N 1)) :=
      (continuous_pow 2).comp_aestronglyMeasurable hF_fub.2.aestronglyMeasurable
    have hRHS_int : IntegrableOn
        (fun s => Real.log ((N : ℝ) + 1) *
          ∫ u in (0 : ℝ)..(1 - ∑ j : Fin N, s j),
            (((1 - deletedSum i (Fin.insertNth (α := fun _ => ℝ) i u s)) / (N : ℝ) +
              (Fin.insertNth (α := fun _ => ℝ) i u s) i) *
              (F (i.insertNth u s)) ^ 2))
        (dilatedSimplex N 1) volume := hw_fub.2.const_mul _
    have hsq_int : IntegrableOn (fun s => (marginalFiberIntegral 1 i F s) ^ 2)
        (dilatedSimplex N 1) volume := by
      refine Integrable.mono' hRHS_int hsq_meas ?_
      filter_upwards [hae] with s hs_le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs_le
    exact integral_mono_ae hsq_int hRHS_int hae
  calc ∑ i : Fin (N + 1), ∫ s in dilatedSimplex N 1, (marginalFiberIntegral 1 i F s) ^ 2
      ≤ ∑ i : Fin (N + 1), Real.log ((N : ℝ) + 1) *
          ∫ t in dilatedSimplex (N + 1) 1,
            ((1 - deletedSum i t) / (N : ℝ) + t i) * (F t) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hterm_le i)
    _ = Real.log ((N : ℝ) + 1) *
          ∫ t in dilatedSimplex (N + 1) 1,
            ∑ i : Fin (N + 1), ((1 - deletedSum i t) / (N : ℝ) + t i) * (F t) ^ 2 := by
        rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun i _ => hw_int i)]
    _ = (((N : ℝ) + 1) / (N : ℝ)) * Real.log ((N : ℝ) + 1) *
          ∫ t in dilatedSimplex (N + 1) 1, (F t) ^ 2 := by
        have hcongr : (∫ t in dilatedSimplex (N + 1) 1,
            ∑ i : Fin (N + 1), ((1 - deletedSum i t) / (N : ℝ) + t i) * (F t) ^ 2) =
            (((N : ℝ) + 1) / (N : ℝ)) * ∫ t in dilatedSimplex (N + 1) 1, (F t) ^ 2 := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_dilatedSimplex (N + 1) 1) (fun t _ => ?_)
          rw [← Finset.sum_mul, sum_polymath_fiber_weights_eq hN t]
        rw [hcongr]
        ring

/-- **All-Dimension Polymath8b Corollary 6.4 (`M_{N+1} ≤ ((N + 1) / N) log (N + 1)`)**:
For every `N ≥ 1`, the `(N + 1)`-dimensional standard Maynard–Tao variational constant
`standardMaynardConstant N` is at most `((N + 1) / N) * log (N + 1)`. -/
theorem standardMaynardConstant_le_polymath {N : ℕ} (hN : 1 ≤ N) :
    standardMaynardConstant N ≤ (((N : ℝ) + 1) / (N : ℝ)) * Real.log ((N : ℝ) + 1) := by
  rcases exists_admissibleSimplexTest N zero_lt_one with ⟨F₀, hF₀⟩
  unfold standardMaynardConstant
  refine csSup_le ⟨_, ⟨F₀, hF₀, rfl⟩⟩ ?_
  rintro r ⟨F, ⟨hF2, hF1, hFpos⟩, rfl⟩
  have hFpos' : 0 < standardSimplexEnergy (N + 1) F := hFpos
  rw [div_le_iff₀ hFpos']
  have hdef := subsimplexDefect_self_nonneg hN hF2 hF1
  rw [subsimplexDefect_self_eq hN F] at hdef
  linarith

/-! ## Section 3: Exact one-coordinate sub-simplex telescoping identity and coercivity transfer -/

/-- Rescaled `(k + 1)`-dimensional sub-simplex slice of `f : (Fin (k + 2) → ℝ) → ℝ` along
outer coordinate `ℓ : Fin (k + 2)` at height `w`:
`subsimplexSlice ℓ w f x = f (ℓ.insertNth w ((1 - w) • x))`. -/
def subsimplexSlice {k : ℕ} (ℓ : Fin (k + 2)) (w : ℝ)
    (f : (Fin (k + 2) → ℝ) → ℝ) (x : Fin (k + 1) → ℝ) : ℝ :=
  f (Fin.insertNth (α := fun _ => ℝ) ℓ w (fun j => (1 - w) * x j))

/-- Pointwise algebraic telescoping of the homogeneous Polymath weights across the `k + 2`
coordinate-deletion slices of `R_{k+2}`. -/
lemma polymathWeight_telescoping_sum (N k : ℕ) (hN : 1 ≤ N) (y : Fin (k + 2) → ℝ) :
    ((1 : ℝ) / ((k : ℝ) + 1)) *
      ∑ ℓ : Fin (k + 2),
        Real.log ((N : ℝ) + 1) *
          ((((k : ℝ) + 1) * (1 - y ℓ) + ((N : ℝ) - (k : ℝ)) * deletedSum ℓ y) / (N : ℝ)) =
      polymathWeight N (k + 1) y := by
  unfold polymathWeight
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hdel := sum_deletedSum_eq y
  have hsum : ∑ ℓ : Fin (k + 2),
      Real.log ((N : ℝ) + 1) *
        ((((k : ℝ) + 1) * (1 - y ℓ) + ((N : ℝ) - (k : ℝ)) * deletedSum ℓ y) / (N : ℝ)) =
      (Real.log ((N : ℝ) + 1) / (N : ℝ)) *
        (((k : ℝ) + 1) * (∑ ℓ : Fin (k + 2), (1 - y ℓ)) +
          ((N : ℝ) - (k : ℝ)) * ∑ ℓ : Fin (k + 2), deletedSum ℓ y) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    ring
  rw [hsum, hdel]
  have h1my : ∑ ℓ : Fin (k + 2), (1 - y ℓ) = ((k : ℝ) + 2) - ∑ ℓ : Fin (k + 2), y ℓ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [h1my]
  push_cast
  field_simp [hNR, hk1]
  ring

/-- Pointwise rescaled weight relation connecting `polymathWeight N k` on `R_{k+1}` to the
unrescaled slice `(1 - w) • R_{k+1}` for `w < 1`. -/
lemma polymathWeight_rescaled_eq (N k : ℕ) {w : ℝ} (hw : w < 1) (z : Fin (k + 1) → ℝ) :
    (1 - w) * polymathWeight N k (fun j => z j / (1 - w)) =
      Real.log ((N : ℝ) + 1) *
        ((((k : ℝ) + 1) * (1 - w) + ((N : ℝ) - (k : ℝ)) * ∑ j : Fin (k + 1), z j) / (N : ℝ)) := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.ne'
  unfold polymathWeight
  have hdiv : ∀ (S : Finset (Fin (k + 1))),
      ∑ j ∈ S, z j / (1 - w) = (∑ j ∈ S, z j) / (1 - w) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
        change (0 : ℝ) = (0 : ℝ) / (1 - w)
        rw [zero_div]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, add_div]
  rw [hdiv Finset.univ]
  field_simp [h1w]

/-- **Sub-Simplex Collar Weight Lower Bound**:
On `R_{k+2}`, averaging `1 - y_ℓ` across `ℓ : Fin (k + 2)` and dividing by `k + 1` yields
`1 + (1 - ∑ y_ℓ) / (k + 1) ≥ 1`. -/
lemma collar_average_ge_one {k : ℕ} {y : Fin (k + 2) → ℝ} (hy : y ∈ standardSimplex (k + 2)) :
    (1 : ℝ) ≤ ((1 : ℝ) / ((k : ℝ) + 1)) * ∑ ℓ : Fin (k + 2), (1 - y ℓ) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum : ∑ ℓ : Fin (k + 2), (1 - y ℓ) = ((k : ℝ) + 2) - ∑ ℓ : Fin (k + 2), y ℓ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hsum, one_div, le_inv_mul_iff₀ hk1]
  have hy_le : ∑ ℓ : Fin (k + 2), y ℓ ≤ 1 := hy.2
  linarith

/-- Continuity of `w ↦ truncatedMarginalEnergy 0 j (subsimplexSlice ℓ w f)` when `f` is continuous. -/
private lemma continuous_marginalEnergy_subsimplexSlice {k : ℕ}
    (ℓ : Fin (k + 2)) (j : Fin (k + 1)) {f : (Fin (k + 2) → ℝ) → ℝ}
    (hf_cont : Continuous f) :
    Continuous (fun w : ℝ => truncatedMarginalEnergy 0 j (subsimplexSlice ℓ w f)) := by
  unfold truncatedMarginalEnergy marginalFiberIntegral subsimplexSlice
  simp only [sub_zero, add_zero]
  let g₂ : (ℝ × (Fin k → ℝ)) → ℝ → ℝ :=
    fun p u => f (Fin.insertNth (α := fun _ => ℝ) ℓ p.1
      (fun q => (1 - p.1) * (Fin.insertNth (α := fun _ => ℝ) j u p.2) q))
  have hpar2 : Continuous (Function.uncurry g₂) := by
    have hins_j : Continuous (fun p : (ℝ × (Fin k → ℝ)) × ℝ =>
        Fin.insertNth (α := fun _ => ℝ) j p.2 p.1.2) := by
      refine continuous_pi (fun r₁ => ?_)
      rcases eq_or_ne r₁ j with rfl | hr₁j
      · simp_rw [insertNth_real_same]
        exact continuous_snd
      · obtain ⟨r₂, hsr₂⟩ := Fin.exists_succAbove_eq hr₁j
        rw [← hsr₂]
        simp_rw [insertNth_real_succAbove]
        exact (continuous_apply (A := fun _ => ℝ) r₂).comp (continuous_snd.comp continuous_fst)
    exact hf_cont.comp ((continuous_insertNth_rescaled ℓ).comp
      ((continuous_fst.comp continuous_fst).prodMk hins_j))
  have hup2 : Continuous (fun p : ℝ × (Fin k → ℝ) => 1 - ∑ q : Fin k, p.2 q) :=
    continuous_const.sub
      (continuous_finsetSum Finset.univ (fun q _ => (continuous_apply q).comp continuous_snd))
  have hfib_cont : Continuous (fun p : ℝ × (Fin k → ℝ) =>
      (∫ u in (0 : ℝ)..(1 - ∑ q : Fin k, p.2 q), g₂ p u) ^ 2) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := (0 : ℝ)) hpar2 hup2).pow 2
  exact continuous_setIntegral_prod_compact
    (isCompact_dilatedSimplex k zero_le_one) (measurableSet_dilatedSimplex k 1) hfib_cont

/-- Integrating a single-index marginal energy `standardMarginalEnergy (ℓ.succAbove j) f` on
`R_{k+2}` splits via `setIntegral_dilatedSimplex_eq_outer_slice` and simplex rescaling into the
weighted `w`-integral of `standardMarginalEnergy j (subsimplexSlice ℓ w f)` on `R_{k+1}`. -/
theorem standardMarginalEnergy_succAbove_eq_slice {k : ℕ}
    (ℓ : Fin (k + 2)) (j : Fin (k + 1)) {f : (Fin (k + 2) → ℝ) → ℝ}
    (hf_cont : Continuous f) :
    standardMarginalEnergy (ℓ.succAbove j) f =
      ∫ w in (0 : ℝ)..(1 : ℝ),
        (1 - w) ^ (k + 2) * standardMarginalEnergy j (subsimplexSlice ℓ w f) := by
  unfold standardMarginalEnergy truncatedMarginalEnergy
  simp only [sub_zero, add_zero]
  let i : Fin (k + 2) := ℓ.succAbove j
  have hne : ℓ ≠ i := (Fin.succAbove_ne ℓ j).symm
  obtain ⟨ℓ', hsucc⟩ := Fin.exists_succAbove_eq hne
  have hM_cont : Continuous (fun s : Fin (k + 1) → ℝ => (marginalFiberIntegral 1 i f s) ^ 2) := by
    unfold marginalFiberIntegral
    let g₁ : (Fin (k + 1) → ℝ) → ℝ → ℝ :=
      fun s u => f (Fin.insertNth (α := fun _ => ℝ) i u s)
    have hpar : Continuous (Function.uncurry g₁) := by
      refine hf_cont.comp (continuous_pi (fun r => ?_))
      rcases eq_or_ne r i with rfl | hr
      · simp_rw [insertNth_real_same]
        exact continuous_snd
      · obtain ⟨r', hsr⟩ := Fin.exists_succAbove_eq hr
        rw [← hsr]
        simp_rw [insertNth_real_succAbove]
        exact (continuous_apply (A := fun _ => ℝ) r').comp continuous_fst
    have hupper : Continuous (fun s : Fin (k + 1) → ℝ => 1 - ∑ r : Fin (k + 1), s r) :=
      continuous_const.sub (continuous_finsetSum Finset.univ (fun r _ => continuous_apply r))
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := (0 : ℝ)) hpar hupper).pow 2
  have hM_int : IntegrableOn (fun s : Fin (k + 1) → ℝ => (marginalFiberIntegral 1 i f s) ^ 2)
      (dilatedSimplex (k + 1) 1) volume :=
    hM_cont.continuousOn.integrableOn_compact (isCompact_dilatedSimplex (k + 1) zero_le_one)
  rw [setIntegral_dilatedSimplex_eq_outer_slice zero_le_one ℓ' _ hM_int]
  refine intervalIntegral.integral_congr (fun w hw => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hw
  rcases eq_or_lt_of_le hw.2 with rfl | hw_lt
  · have hpow : (1 - (1 : ℝ)) ^ (k + 2) = 0 := by simp
    rw [hpow, zero_mul, sub_self]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun z hz => ?_)
    have hz_zero : ∀ r : Fin k, z r = 0 := by
      intro r
      have hle : z r ≤ ∑ q : Fin k, z q :=
        Finset.single_le_sum (fun q _ => hz.1 q) (Finset.mem_univ r)
      linarith [hz.1 r, hz.2]
    have hsum_s : ∑ q : Fin (k + 1), (ℓ'.insertNth 1 z) q = 1 := by
      rw [sum_eq_add_deletedSum ℓ', insertNth_real_same, deletedSum, deletedCoord_insertNth]
      simp [hz_zero]
    unfold marginalFiberIntegral
    rw [hsum_s, sub_self, intervalIntegral.integral_same, zero_pow (by norm_num)]
  · have h1w : 0 < 1 - w := sub_pos.mpr hw_lt
    have hcongr_z : (∫ z in dilatedSimplex k (1 - w),
          (marginalFiberIntegral 1 i f (ℓ'.insertNth w z)) ^ 2) =
        ∫ z in dilatedSimplex k (1 - w),
          ((1 - w) * marginalFiberIntegral 1 j (subsimplexSlice ℓ w f)
            (fun r => z r / (1 - w))) ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_dilatedSimplex k (1 - w)) (fun z _ => ?_)
      congr 1
      unfold marginalFiberIntegral subsimplexSlice
      have hsum_ins : 1 - ∑ q : Fin (k + 1), (ℓ'.insertNth w z) q =
          (1 - w) * (1 - ∑ r : Fin k, z r / (1 - w)) := by
        rw [sum_eq_add_deletedSum ℓ', insertNth_real_same, deletedSum, deletedCoord_insertNth,
          ← Finset.sum_div]
        field_simp [h1w.ne']
        ring
      rw [hsum_ins]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ => f (i.insertNth u (ℓ'.insertNth w z))) h1w.ne'
        (a := (0 : ℝ)) (b := 1 - ∑ r : Fin k, z r / (1 - w))
      simp only [smul_eq_mul, mul_zero] at hcomp
      have hscale_int : (∫ u in (0 : ℝ)..((1 - w) * (1 - ∑ r : Fin k, z r / (1 - w))),
            f (i.insertNth u (ℓ'.insertNth w z))) =
          (1 - w) * ∫ v in (0 : ℝ)..(1 - ∑ r : Fin k, z r / (1 - w)),
            f (i.insertNth ((1 - w) * v) (ℓ'.insertNth w z)) := by
        calc (∫ u in (0 : ℝ)..((1 - w) * (1 - ∑ r : Fin k, z r / (1 - w))),
              f (i.insertNth u (ℓ'.insertNth w z)))
            = (1 - w) * ((1 - w)⁻¹ * ∫ u in (0 : ℝ)..((1 - w) * (1 - ∑ r : Fin k, z r / (1 - w))),
                f (i.insertNth u (ℓ'.insertNth w z))) := by
              rw [← mul_assoc, mul_inv_cancel₀ h1w.ne', one_mul]
          _ = (1 - w) * ∫ v in (0 : ℝ)..(1 - ∑ r : Fin k, z r / (1 - w)),
                f (i.insertNth ((1 - w) * v) (ℓ'.insertNth w z)) := by
              rw [← hcomp]
      rw [hscale_int]
      congr 1
      refine intervalIntegral.integral_congr (fun v _ => ?_)
      congr 1
      ext p
      rcases eq_or_ne p ℓ with rfl | hpℓ
      · rw [insertNth_real_same]
        conv_lhs => rw [← hsucc]
        rw [insertNth_real_succAbove, insertNth_real_same]
      · obtain ⟨p₁, hsp₁⟩ := Fin.exists_succAbove_eq hpℓ
        conv_rhs => rw [← hsp₁]
        rw [insertNth_real_succAbove]
        rcases eq_or_ne p₁ j with rfl | hp₁j
        · rw [insertNth_real_same]
          have hp_eq_i : p = i := hsp₁.symm
          rw [hp_eq_i, insertNth_real_same]
        · obtain ⟨p₂, hsp₂⟩ := Fin.exists_succAbove_eq hp₁j
          have hrhs_val : (Fin.insertNth (α := fun _ => ℝ) j v (fun r => z r / (1 - w))) p₁ =
              z p₂ / (1 - w) := by
            rw [← hsp₂, insertNth_real_succAbove]
          rw [hrhs_val, mul_div_cancel₀ _ h1w.ne']
          have hp_ne_i : p ≠ i := by
            rw [← hsp₁]; intro h; exact hp₁j (Fin.succAbove_right_injective h)
          obtain ⟨q₁, hsq₁⟩ := Fin.exists_succAbove_eq hp_ne_i
          conv_lhs => rw [← hsq₁]
          rw [insertNth_real_succAbove]
          have hq₁_ne : q₁ ≠ ℓ' := by
            intro h; apply hpℓ; rw [← hsq₁, h, hsucc]
          obtain ⟨q₂, hsq₂⟩ := Fin.exists_succAbove_eq hq₁_ne
          rw [← hsq₂, insertNth_real_succAbove]
          congr 1
          have hord1 : (i.succAbove (ℓ'.succAbove q₂) : Fin (k + 2)) =
              ℓ.succAbove (j.succAbove p₂) := by
            rw [hsq₂, hsq₁, hsp₂, hsp₁]
          apply Fin.ext
          have hi_def : i = ℓ.succAbove j := rfl
          have hℓ_def : i.succAbove ℓ' = ℓ := hsucc
          have hv1 := congr_arg Fin.val hord1
          have hvℓ := congr_arg Fin.val hℓ_def
          simp only [hi_def, Fin.succAbove, Fin.lt_def, apply_ite Fin.val,
            Fin.val_castSucc, Fin.val_succ] at hv1 hvℓ
          split_ifs at hv1 hvℓ <;> omega
    rw [hcongr_z]
    have hpull : (∫ z in dilatedSimplex k (1 - w),
          ((1 - w) * marginalFiberIntegral 1 j (subsimplexSlice ℓ w f)
            (fun r => z r / (1 - w))) ^ 2) =
        (1 - w) ^ 2 * ∫ z in dilatedSimplex k (1 - w),
          (marginalFiberIntegral 1 j (subsimplexSlice ℓ w f) (fun r => z r / (1 - w))) ^ 2 := by
      simp_rw [mul_pow]
      exact integral_const_mul _ _
    rw [hpull, setIntegral_dilatedSimplex_div_of_pos k h1w
      (fun x => (marginalFiberIntegral 1 j (subsimplexSlice ℓ w f) x) ^ 2)]
    unfold standardSimplex
    ring

/-- Double-sum counting identity: summing `g (ℓ.succAbove j)` over all `ℓ : Fin (k + 2)` and
`j : Fin (k + 1)` hits every index `i : Fin (k + 2)` exactly `k + 1` times. -/
lemma sum_succAbove_eq_mul {k : ℕ} (g : Fin (k + 2) → ℝ) :
    (∑ ℓ : Fin (k + 2), ∑ j : Fin (k + 1), g (ℓ.succAbove j)) =
      ((k : ℝ) + 1) * ∑ i : Fin (k + 2), g i := by
  have hrow : ∀ ℓ : Fin (k + 2),
      (∑ j : Fin (k + 1), g (ℓ.succAbove j)) = (∑ i : Fin (k + 2), g i) - g ℓ := by
    intro ℓ
    have h := Fin.sum_univ_succAbove g ℓ
    linarith
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Exact One-Coordinate Sub-Simplex Telescoping Identity**:
For every `N ≥ 1`, every `k : ℕ`, and every continuous `f : (Fin (k + 2) → ℝ) → ℝ`,
$$D_{k+2, N+1}(f) = \frac{1}{k + 1} \sum_{\ell=0}^{k+1} \int_0^1 (1 - w)^{k + 2} D_{k+1, N+1}(\text{subsimplexSlice } \ell \, w \, f) \, dw.$$ -/
theorem subsimplexDefect_step_eq {N k : ℕ} (hN : 1 ≤ N)
    {f : (Fin (k + 2) → ℝ) → ℝ} (hf_cont : Continuous f) :
    subsimplexDefect N (k + 1) f =
      ((1 : ℝ) / ((k : ℝ) + 1)) *
        ∑ ℓ : Fin (k + 2),
          ∫ w in (0 : ℝ)..(1 : ℝ),
            (1 - w) ^ (k + 2) * subsimplexDefect N k (subsimplexSlice ℓ w f) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold subsimplexDefect
  have hmarg : totalStandardMarginalEnergy f =
      ((1 : ℝ) / ((k : ℝ) + 1)) *
        ∑ ℓ : Fin (k + 2),
          ∫ w in (0 : ℝ)..(1 : ℝ),
            (1 - w) ^ (k + 2) * totalStandardMarginalEnergy (subsimplexSlice ℓ w f) := by
    unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy
    have hcount := sum_succAbove_eq_mul (k := k) (fun i => standardMarginalEnergy i f)
    have hdiv : ∑ i : Fin (k + 2), standardMarginalEnergy i f =
        ((1 : ℝ) / ((k : ℝ) + 1)) *
          ∑ ℓ : Fin (k + 2), ∑ j : Fin (k + 1), standardMarginalEnergy (ℓ.succAbove j) f := by
      rw [hcount]; field_simp [hk1]
    change ∑ i : Fin (k + 2), standardMarginalEnergy i f = _
    rw [hdiv]
    congr 1
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    simp_rw [standardMarginalEnergy_succAbove_eq_slice ℓ _ hf_cont]
    have hint_j : ∀ j : Fin (k + 1),
        IntervalIntegrable
          (fun w : ℝ => (1 - w) ^ (k + 2) * standardMarginalEnergy j (subsimplexSlice ℓ w f))
          volume 0 1 := fun j =>
      (((continuous_const.sub continuous_id).pow (k + 2)).mul
        (continuous_marginalEnergy_subsimplexSlice ℓ j hf_cont)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_finsetSum (fun j _ => hint_j j)]
    refine intervalIntegral.integral_congr (fun w _ => ?_)
    rw [Finset.mul_sum]
    rfl
  have hweight : (∫ y in standardSimplex (k + 2), polymathWeight N (k + 1) y * (f y) ^ 2) =
      ((1 : ℝ) / ((k : ℝ) + 1)) *
        ∑ ℓ : Fin (k + 2),
          ∫ w in (0 : ℝ)..(1 : ℝ),
            (1 - w) ^ (k + 2) *
              ∫ x in standardSimplex (k + 1),
                polymathWeight N k x * (subsimplexSlice ℓ w f x) ^ 2 := by
    have hK2 := isCompact_standardSimplex (k + 2)
    have hslice_int : ∀ ℓ : Fin (k + 2),
        IntegrableOn
          (fun y : Fin (k + 2) → ℝ =>
            Real.log ((N : ℝ) + 1) *
              ((((k : ℝ) + 1) * (1 - y ℓ) + ((N : ℝ) - (k : ℝ)) * deletedSum ℓ y) / (N : ℝ)) *
                (f y) ^ 2)
          (standardSimplex (k + 2)) volume := by
      intro ℓ
      have hc : Continuous (fun y : Fin (k + 2) → ℝ =>
          Real.log ((N : ℝ) + 1) *
            ((((k : ℝ) + 1) * (1 - y ℓ) + ((N : ℝ) - (k : ℝ)) * deletedSum ℓ y) / (N : ℝ)) *
              (f y) ^ 2) := by
        unfold deletedSum deletedCoord
        exact (continuous_const.mul
          (((continuous_const.mul (continuous_const.sub (continuous_apply ℓ))).add
            (continuous_const.mul (continuous_finsetSum Finset.univ
              (fun j _ => continuous_apply (ℓ.succAbove j))))).div_const _)).mul (hf_cont.pow 2)
      exact hc.continuousOn.integrableOn_compact hK2
    have hpt : (∫ y in standardSimplex (k + 2), polymathWeight N (k + 1) y * (f y) ^ 2) =
        ((1 : ℝ) / ((k : ℝ) + 1)) *
          ∑ ℓ : Fin (k + 2),
            ∫ y in standardSimplex (k + 2),
              Real.log ((N : ℝ) + 1) *
                ((((k : ℝ) + 1) * (1 - y ℓ) + ((N : ℝ) - (k : ℝ)) * deletedSum ℓ y) / (N : ℝ)) *
                  (f y) ^ 2 := by
      rw [← integral_finsetSum Finset.univ (fun ℓ _ => hslice_int ℓ), ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_standardSimplex (k + 2)) (fun y _ => ?_)
      rw [← polymathWeight_telescoping_sum N k hN y, mul_assoc, Finset.sum_mul]
    rw [hpt]
    congr 1
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    unfold standardSimplex at hslice_int ⊢
    rw [setIntegral_dilatedSimplex_eq_outer_slice zero_le_one ℓ _ (hslice_int ℓ)]
    refine intervalIntegral.integral_congr (fun w hw => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hw
    rcases eq_or_lt_of_le hw.2 with rfl | hw_lt
    · have hpow : (1 - (1 : ℝ)) ^ (k + 2) = 0 := by simp
      rw [hpow, zero_mul, sub_self]
      refine setIntegral_eq_zero_of_forall_eq_zero (fun z hz => ?_)
      have hz_zero : ∀ r : Fin (k + 1), z r = 0 := by
        intro r
        have hle : z r ≤ ∑ q : Fin (k + 1), z q :=
          Finset.single_le_sum (fun q _ => hz.1 q) (Finset.mem_univ r)
        linarith [hz.1 r, hz.2]
      change Real.log ((N : ℝ) + 1) *
          ((((k : ℝ) + 1) * (1 - (Fin.insertNth (α := fun _ => ℝ) ℓ 1 z) ℓ) +
            ((N : ℝ) - (k : ℝ)) * deletedSum ℓ (Fin.insertNth (α := fun _ => ℝ) ℓ 1 z)) / (N : ℝ)) *
          (f (ℓ.insertNth 1 z)) ^ 2 = 0
      rw [insertNth_real_same, deletedSum_insertNth]
      simp [hz_zero]
    · have h1w : 0 < 1 - w := sub_pos.mpr hw_lt
      have hcongr_z : (∫ z in dilatedSimplex (k + 1) (1 - w),
            Real.log ((N : ℝ) + 1) *
              ((((k : ℝ) + 1) * (1 - (Fin.insertNth (α := fun _ => ℝ) ℓ w z) ℓ) +
                ((N : ℝ) - (k : ℝ)) * deletedSum ℓ (Fin.insertNth (α := fun _ => ℝ) ℓ w z)) / (N : ℝ)) *
              (f (ℓ.insertNth w z)) ^ 2) =
          (1 - w) * ∫ z in dilatedSimplex (k + 1) (1 - w),
            polymathWeight N k (fun j => z j / (1 - w)) *
              (subsimplexSlice ℓ w f (fun j => z j / (1 - w))) ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_dilatedSimplex (k + 1) (1 - w)) (fun z _ => ?_)
        rw [insertNth_real_same, deletedSum_insertNth, ← mul_assoc,
          polymathWeight_rescaled_eq N k hw_lt z]
        congr 1
        unfold subsimplexSlice
        congr 1
        have harg : ℓ.insertNth w z =
            Fin.insertNth (α := fun _ => ℝ) ℓ w (fun j => (1 - w) * (z j / (1 - w))) := by
          congr 1
          ext j
          exact (mul_div_cancel₀ (z j) h1w.ne').symm
        rw [harg]
      rw [hcongr_z, setIntegral_dilatedSimplex_div_of_pos (k + 1) h1w
        (fun x => polymathWeight N k x * (subsimplexSlice ℓ w f x) ^ 2)]
      unfold standardSimplex
      ring
  rw [hweight, hmarg, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  have hint_w1 : IntervalIntegrable
      (fun w : ℝ => (1 - w) ^ (k + 2) *
        ∫ x in standardSimplex (k + 1), polymathWeight N k x * (subsimplexSlice ℓ w f x) ^ 2)
      volume 0 1 := by
    have hg_cont : Continuous
        (fun p : ℝ × (Fin (k + 1) → ℝ) =>
          polymathWeight N k p.2 * (f (ℓ.insertNth p.1 (fun j => (1 - p.1) * p.2 j))) ^ 2) :=
      ((continuous_polymathWeight N k).comp continuous_snd).mul
        ((hf_cont.comp (continuous_insertNth_rescaled ℓ)).pow 2)
    have hset_c := continuous_setIntegral_prod_compact
      (isCompact_standardSimplex (k + 1)) (measurableSet_standardSimplex (k + 1)) hg_cont
    exact (((continuous_const.sub continuous_id).pow (k + 2)).mul hset_c).intervalIntegrable 0 1
  have hint_w2 : IntervalIntegrable
      (fun w : ℝ => (1 - w) ^ (k + 2) * totalStandardMarginalEnergy (subsimplexSlice ℓ w f))
      volume 0 1 := by
    unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy
    exact (((continuous_const.sub continuous_id).pow (k + 2)).mul
      (continuous_finsetSum Finset.univ (fun j _ =>
        continuous_marginalEnergy_subsimplexSlice ℓ j hf_cont))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hint_w1 hint_w2]
  refine intervalIntegral.integral_congr (fun w _ => ?_)
  ring

/-- **One-Step Sub-Simplex Coercivity Propagation**:
If `γ ≥ 0` bounds `subsimplexDefect N k g ≥ γ · I_{k+1}(g)` for every continuous `g` on `R_{k+1}`,
then `subsimplexDefect N (k + 1) f ≥ γ · I_{k+2}(f)` for every continuous `f` on `R_{k+2}`. -/
theorem subsimplexDefect_coercivity_step {N k : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 ≤ γ)
    (hstep : ∀ g : (Fin (k + 1) → ℝ) → ℝ, Continuous g →
      γ * standardSimplexEnergy (k + 1) g ≤ subsimplexDefect N k g) :
    ∀ f : (Fin (k + 2) → ℝ) → ℝ, Continuous f →
      γ * standardSimplexEnergy (k + 2) f ≤ subsimplexDefect N (k + 1) f := by
  intro f hf_cont
  have hslice_cont : ∀ (ℓ : Fin (k + 2)) (w : ℝ), Continuous (subsimplexSlice ℓ w f) := by
    intro ℓ w
    exact hf_cont.comp ((continuous_insertNth_rescaled ℓ).comp (Continuous.prodMk_right w))
  have henergy_slice : ∀ ℓ : Fin (k + 2),
      (∫ y in standardSimplex (k + 2), (1 - y ℓ) * (f y) ^ 2) =
        ∫ w in (0 : ℝ)..(1 : ℝ),
          (1 - w) ^ (k + 2) * standardSimplexEnergy (k + 1) (subsimplexSlice ℓ w f) := by
    intro ℓ
    have hc : Continuous (fun y : Fin (k + 2) → ℝ => (1 - y ℓ) * (f y) ^ 2) :=
      (continuous_const.sub (continuous_apply ℓ)).mul (hf_cont.pow 2)
    unfold standardSimplex
    rw [setIntegral_dilatedSimplex_eq_outer_slice zero_le_one ℓ _
      (hc.continuousOn.integrableOn_compact (isCompact_dilatedSimplex (k + 2) zero_le_one))]
    refine intervalIntegral.integral_congr (fun w hw => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hw
    rcases eq_or_lt_of_le hw.2 with rfl | hw_lt
    · simp
    · have h1w : 0 < 1 - w := sub_pos.mpr hw_lt
      have hcongr_z : (∫ z in dilatedSimplex (k + 1) (1 - w),
            (1 - (Fin.insertNth (α := fun _ => ℝ) ℓ w z) ℓ) * (f (ℓ.insertNth w z)) ^ 2) =
          (1 - w) * ∫ z in dilatedSimplex (k + 1) (1 - w),
            (subsimplexSlice ℓ w f (fun j => z j / (1 - w))) ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_dilatedSimplex (k + 1) (1 - w)) (fun z _ => ?_)
        rw [insertNth_real_same]
        congr 1
        unfold subsimplexSlice
        congr 1
        have harg : ℓ.insertNth w z =
            Fin.insertNth (α := fun _ => ℝ) ℓ w (fun j => (1 - w) * (z j / (1 - w))) := by
          congr 1
          ext j
          exact (mul_div_cancel₀ (z j) h1w.ne').symm
        rw [harg]
      rw [hcongr_z, setIntegral_dilatedSimplex_div_of_pos (k + 1) h1w
        (fun x => (subsimplexSlice ℓ w f x) ^ 2)]
      unfold standardSimplexEnergy simplexEnergy standardSimplex
      ring
  rw [subsimplexDefect_step_eq hN hf_cont]
  have hk1_pos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  have hterm_ge : ∀ ℓ : Fin (k + 2),
      γ * (∫ y in standardSimplex (k + 2), (1 - y ℓ) * (f y) ^ 2) ≤
        ∫ w in (0 : ℝ)..(1 : ℝ),
          (1 - w) ^ (k + 2) * subsimplexDefect N k (subsimplexSlice ℓ w f) := by
    intro ℓ
    rw [henergy_slice ℓ, ← intervalIntegral.integral_const_mul]
    have hintL : IntervalIntegrable
        (fun w : ℝ => γ * ((1 - w) ^ (k + 2) * standardSimplexEnergy (k + 1) (subsimplexSlice ℓ w f)))
        volume 0 1 := by
      have hg_cont : Continuous
          (fun p : ℝ × (Fin (k + 1) → ℝ) =>
            (f (ℓ.insertNth p.1 (fun j => (1 - p.1) * p.2 j))) ^ 2) :=
        (hf_cont.comp (continuous_insertNth_rescaled ℓ)).pow 2
      have hset_c : Continuous (fun w : ℝ => standardSimplexEnergy (k + 1) (subsimplexSlice ℓ w f)) :=
        continuous_setIntegral_prod_compact
          (isCompact_dilatedSimplex (k + 1) zero_le_one) (measurableSet_dilatedSimplex (k + 1) 1) hg_cont
      exact (continuous_const.mul (((continuous_const.sub continuous_id).pow (k + 2)).mul hset_c)).intervalIntegrable 0 1
    have hintR : IntervalIntegrable
        (fun w : ℝ => (1 - w) ^ (k + 2) * subsimplexDefect N k (subsimplexSlice ℓ w f))
        volume 0 1 := by
      unfold subsimplexDefect
      simp_rw [mul_sub]
      refine IntervalIntegrable.sub ?_ ?_
      · have hg_cont : Continuous
            (fun p : ℝ × (Fin (k + 1) → ℝ) =>
              polymathWeight N k p.2 * (f (ℓ.insertNth p.1 (fun j => (1 - p.1) * p.2 j))) ^ 2) :=
          ((continuous_polymathWeight N k).comp continuous_snd).mul
            ((hf_cont.comp (continuous_insertNth_rescaled ℓ)).pow 2)
        have hset_c := continuous_setIntegral_prod_compact
          (isCompact_standardSimplex (k + 1)) (measurableSet_standardSimplex (k + 1)) hg_cont
        exact (((continuous_const.sub continuous_id).pow (k + 2)).mul hset_c).intervalIntegrable 0 1
      · unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy
        exact (((continuous_const.sub continuous_id).pow (k + 2)).mul
          (continuous_finsetSum Finset.univ (fun j _ =>
            continuous_marginalEnergy_subsimplexSlice ℓ j hf_cont))).intervalIntegrable 0 1
    refine intervalIntegral.integral_mono_on zero_le_one hintL hintR (fun w hw => ?_)
    have hpow_nonneg : 0 ≤ (1 - w) ^ (k + 2) := pow_nonneg (by linarith [hw.2]) (k + 2)
    have hst := hstep (subsimplexSlice ℓ w f) (hslice_cont ℓ w)
    calc γ * ((1 - w) ^ (k + 2) * standardSimplexEnergy (k + 1) (subsimplexSlice ℓ w f))
        = (1 - w) ^ (k + 2) * (γ * standardSimplexEnergy (k + 1) (subsimplexSlice ℓ w f)) := by ring
      _ ≤ (1 - w) ^ (k + 2) * subsimplexDefect N k (subsimplexSlice ℓ w f) :=
          mul_le_mul_of_nonneg_left hst hpow_nonneg
  have hsum_ge : ((1 : ℝ) / ((k : ℝ) + 1)) *
      ∑ ℓ : Fin (k + 2), γ * (∫ y in standardSimplex (k + 2), (1 - y ℓ) * (f y) ^ 2) ≤
      ((1 : ℝ) / ((k : ℝ) + 1)) *
        ∑ ℓ : Fin (k + 2),
          ∫ w in (0 : ℝ)..(1 : ℝ),
            (1 - w) ^ (k + 2) * subsimplexDefect N k (subsimplexSlice ℓ w f) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ℓ _ => hterm_ge ℓ)) hk1_pos.le
  refine le_trans ?_ hsum_ge
  have h1my_int : ∀ ℓ : Fin (k + 2),
      IntegrableOn (fun y : Fin (k + 2) → ℝ => (1 - y ℓ) * (f y) ^ 2)
        (standardSimplex (k + 2)) volume := fun ℓ =>
    ((continuous_const.sub (continuous_apply ℓ)).mul (hf_cont.pow 2)).continuousOn.integrableOn_compact
      (isCompact_standardSimplex (k + 2))
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun ℓ _ => h1my_int ℓ),
    ← mul_assoc, mul_comm ((1 : ℝ) / ((k : ℝ) + 1)) γ]
  unfold standardSimplexEnergy simplexEnergy standardSimplex
  have hf2_int : IntegrableOn (fun y : Fin (k + 2) → ℝ => (f y) ^ 2)
      (dilatedSimplex (k + 2) 1) volume :=
    (hf_cont.pow 2).continuousOn.integrableOn_compact (isCompact_dilatedSimplex (k + 2) zero_le_one)
  rw [mul_assoc, ← integral_const_mul ((1 : ℝ) / ((k : ℝ) + 1))]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  refine setIntegral_mono_on hf2_int
    ((integrable_finsetSum Finset.univ (fun ℓ _ => h1my_int ℓ)).const_mul _)
    (measurableSet_dilatedSimplex (k + 2) 1) (fun y hy => ?_)
  have hmul : (((1 : ℝ) / ((k : ℝ) + 1)) * ∑ ℓ : Fin (k + 2), (1 - y ℓ)) * (f y) ^ 2 =
      ((1 : ℝ) / ((k : ℝ) + 1)) * ∑ ℓ : Fin (k + 2), (1 - y ℓ) * (f y) ^ 2 := by
    rw [mul_assoc, Finset.sum_mul]
  rw [← hmul]
  exact le_mul_of_one_le_left (sq_nonneg _) (collar_average_ge_one hy)

/-- **Multi-Step Sub-Simplex Coercivity Transfer on Continuous Test Functions (`R_{m+1} → R_{N+1}`)**:
Any lower bound `subsimplexDefect N m g ≥ γ · I_{m+1}(g)` (`0 ≤ γ`, `m ≤ N`) on continuous functions
on `R_{m+1}` transfers to every continuous test function `F` on `R_{N+1}`, yielding
`totalStandardMarginalEnergy F ≤ (((N + 1) / N) * log (N + 1) - γ) * standardSimplexEnergy (N + 1) F`. -/
theorem totalStandardMarginalEnergy_le_of_subsimplexDefect {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hlow : ∀ g : (Fin (m + 1) → ℝ) → ℝ, Continuous g →
      γ * standardSimplexEnergy (m + 1) g ≤ subsimplexDefect N m g)
    {F : (Fin (N + 1) → ℝ) → ℝ} (hF_cont : Continuous F) :
    totalStandardMarginalEnergy F ≤
      ((((N : ℝ) + 1) / (N : ℝ)) * Real.log ((N : ℝ) + 1) - γ) *
        standardSimplexEnergy (N + 1) F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hind : ∀ (r : ℕ), r ≤ d →
      ∀ f : (Fin ((m + r) + 1) → ℝ) → ℝ, Continuous f →
        γ * standardSimplexEnergy ((m + r) + 1) f ≤ subsimplexDefect (m + d) (m + r) f := by
    intro r
    induction r with
    | zero =>
        intro _ f hf
        simpa using hlow f hf
    | succ r ih =>
        intro hr f hf
        exact subsimplexDefect_coercivity_step hN hγ (ih (by omega)) f hf
  have hF_def := hind d le_rfl F hF_cont
  rw [subsimplexDefect_self_eq hN F] at hF_def
  linarith

/-! ## Section 4: `L^2` Continuous-Approximation Bridge to `standardMaynardConstant N` -/

/-- Elementary Young inequality `(a + b)^2 ≤ (1 + δ) a^2 + (1 + 1 / δ) b^2` for `δ > 0`. -/
private lemma add_sq_le_one_add_mul {a b δ : ℝ} (hδ : 0 < δ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 := by
  have hprod : δ * ((1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 - (a + b) ^ 2) =
      (δ * a - b) ^ 2 := by
    field_simp [hδ.ne']
    ring
  have hnn : 0 ≤ δ * ((1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 - (a + b) ^ 2) := by
    rw [hprod]; exact sq_nonneg _
  have hsub : 0 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 - (a + b) ^ 2 :=
    nonneg_of_mul_nonneg_right hnn hδ
  linarith

/-- Every square-integrable and integrable function `F` on `standardSimplex (N + 1)` can be
approximated arbitrarily closely in `L^2(standardSimplex (N + 1))` by a globally continuous
function `g : (Fin (N + 1) → ℝ) → ℝ`. -/
lemma exists_continuous_sq_sub_le {N : ℕ} {F : (Fin (N + 1) → ℝ) → ℝ}
    (hF2 : IntegrableOn (fun t => (F t) ^ 2) (standardSimplex (N + 1)) volume)
    (hF1 : IntegrableOn F (standardSimplex (N + 1)) volume)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : (Fin (N + 1) → ℝ) → ℝ, Continuous g ∧
      standardSimplexEnergy (N + 1) (fun t => F t - g t) ≤ η := by
  let S := standardSimplex (N + 1)
  have hS : MeasurableSet S := measurableSet_standardSimplex (N + 1)
  let Fi : (Fin (N + 1) → ℝ) → ℝ := S.indicator F
  have hFi_meas : AEStronglyMeasurable Fi volume :=
    ((integrable_indicator_iff hS).mpr hF1).aestronglyMeasurable
  have hFi_sq : Integrable (fun t => (Fi t) ^ 2) volume := by
    have heq : (fun t => (Fi t) ^ 2) = S.indicator (fun t => (F t) ^ 2) := by
      ext t; by_cases ht : t ∈ S <;> simp [Fi, ht]
    rw [heq]
    exact (integrable_indicator_iff hS).mpr hF2
  have hMem : MemLp Fi 2 volume := (memLp_two_iff_integrable_sq hFi_meas).mpr hFi_sq
  let r : ℝ := Real.sqrt η
  have hr : 0 < r := Real.sqrt_pos.mpr hη
  have hε : ENNReal.ofReal r ≠ 0 := by positivity
  obtain ⟨g, _, hnorm, hg_cont, hg_mem⟩ :=
    hMem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤) hε
  refine ⟨g, hg_cont, ?_⟩
  have hsub_mem : MemLp (Fi - g) 2 volume := hMem.sub hg_mem
  have hsub_sq : Integrable (fun t => ((Fi - g) t) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hFi_meas.sub hg_cont.aestronglyMeasurable)).mp hsub_mem
  have heLp := hsub_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [heLp] at hnorm
  simp only [ENNReal.toReal_ofNat] at hnorm
  have hint_nn : 0 ≤ ∫ a : Fin (N + 1) → ℝ, ‖(Fi - g) a‖ ^ (2 : ℝ) :=
    integral_nonneg (fun a => Real.rpow_nonneg (norm_nonneg _) _)
  have hrpow_le : (∫ a : Fin (N + 1) → ℝ, ‖(Fi - g) a‖ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) ≤ r :=
    (ENNReal.ofReal_le_ofReal_iff hr.le).mp hnorm
  have hsq_le : ∫ a : Fin (N + 1) → ℝ, (Fi a - g a) ^ 2 ≤ η := by
    have heq_int : (∫ a : Fin (N + 1) → ℝ, ‖(Fi - g) a‖ ^ (2 : ℝ)) =
        ∫ a : Fin (N + 1) → ℝ, (Fi a - g a) ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
      change ‖Fi a - g a‖ ^ ((2 : ℕ) : ℝ) = (Fi a - g a) ^ 2
      rw [Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    rw [heq_int] at hrpow_le hint_nn
    have hsqrt_eq : (∫ a : Fin (N + 1) → ℝ, (Fi a - g a) ^ 2) ^ (2⁻¹ : ℝ) =
        Real.sqrt (∫ a : Fin (N + 1) → ℝ, (Fi a - g a) ^ 2) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [hsqrt_eq] at hrpow_le
    have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hrpow_le
    rwa [Real.mul_self_sqrt hint_nn, Real.mul_self_sqrt hη.le] at h1
  unfold standardSimplexEnergy simplexEnergy
  have hrest_le : (∫ t in S, (Fi t - g t) ^ 2) ≤ ∫ a : Fin (N + 1) → ℝ, (Fi a - g a) ^ 2 :=
    setIntegral_le_integral hsub_sq (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  have hcongr_S : (∫ t in S, (F t - g t) ^ 2) = ∫ t in S, (Fi t - g t) ^ 2 :=
    setIntegral_congr_fun hS (fun t ht => by simp [Fi, ht])
  exact (hcongr_S.trans_le hrest_le).trans hsq_le

/-- Young-type perturbation inequality for `totalStandardMarginalEnergy`: for `F, g` admissible/continuous
on `R_{N+1}` and any `δ > 0`,
`totalStandardMarginalEnergy F ≤ (1 + δ) * totalStandardMarginalEnergy g + (1 + 1 / δ) * totalStandardMarginalEnergy (F - g)`. -/
private lemma totalStandardMarginalEnergy_add_perturbation {N : ℕ} (hN : 1 ≤ N)
    {F g : (Fin (N + 1) → ℝ) → ℝ}
    (hF2 : IntegrableOn (fun t => (F t) ^ 2) (standardSimplex (N + 1)) volume)
    (hF1 : IntegrableOn F (standardSimplex (N + 1)) volume)
    (hg_cont : Continuous g) {δ : ℝ} (hδ : 0 < δ) :
    totalStandardMarginalEnergy F ≤
      (1 + δ) * totalStandardMarginalEnergy g +
        (1 + 1 / δ) * totalStandardMarginalEnergy (fun t => F t - g t) := by
  have hK := isCompact_standardSimplex (N + 1)
  have hg1 : IntegrableOn g (standardSimplex (N + 1)) volume :=
    hg_cont.continuousOn.integrableOn_compact hK
  have hg2 : IntegrableOn (fun t => (g t) ^ 2) (standardSimplex (N + 1)) volume :=
    (hg_cont.pow 2).continuousOn.integrableOn_compact hK
  have hdiff1 : IntegrableOn (fun t => F t - g t) (standardSimplex (N + 1)) volume := hF1.sub hg1
  have hdiff2 : IntegrableOn (fun t => (F t - g t) ^ 2) (standardSimplex (N + 1)) volume := by
    have hle : ∀ t, (F t - g t) ^ 2 ≤ 2 * (F t) ^ 2 + 2 * (g t) ^ 2 := fun t => by
      nlinarith [sq_nonneg (F t + g t)]
    refine Integrable.mono' ((hF2.const_mul 2).add (hg2.const_mul 2))
      ((continuous_pow 2).comp_aestronglyMeasurable hdiff1.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle t
  unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy truncatedMarginalEnergy
  simp only [sub_zero, add_zero]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have htube_eq : activeTubeSet 1 1 i = dilatedSimplex (N + 1) 1 := by
    ext t
    simp only [activeTubeSet, Set.mem_sep_iff, and_iff_left_iff_imp]
    intro ht
    have hsum := ht.2
    have hti := ht.1 i
    rw [sum_eq_add_deletedSum i t] at hsum
    linarith
  -- Both `g` and `F - g` have integrable squared marginal fiber integrals by `subsimplexDefect_self_nonneg`'s majorant:
  have hsq_int_of : ∀ (H : (Fin (N + 1) → ℝ) → ℝ),
      IntegrableOn (fun t => (H t) ^ 2) (dilatedSimplex (N + 1) 1) volume →
      IntegrableOn H (dilatedSimplex (N + 1) 1) volume →
      IntegrableOn (fun s => (marginalFiberIntegral 1 i H s) ^ 2) (dilatedSimplex N 1) volume := by
    intro H hH2 hH1
    have hw_cont : Continuous (fun t : Fin (N + 1) → ℝ => (1 - deletedSum i t) / (N : ℝ) + t i) := by
      unfold deletedSum deletedCoord
      exact ((continuous_const.sub (continuous_finsetSum Finset.univ
        (fun j _ => continuous_apply (i.succAbove j)))).div_const _).add (continuous_apply i)
    have hwH := hH2.continuousOn_mul hw_cont.continuousOn hK
    have hH_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i (G := H) (by rwa [htube_eq])
    have hH2_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
      (G := fun t => (H t) ^ 2) (by rwa [htube_eq])
    have hw_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
      (G := fun t => ((1 - deletedSum i t) / (N : ℝ) + t i) * (H t) ^ 2)
      (by rw [htube_eq]; exact hwH)
    refine Integrable.mono' (hw_fub.2.const_mul (Real.log ((N : ℝ) + 1)))
      ((continuous_pow 2).comp_aestronglyMeasurable hH_fub.2.aestronglyMeasurable) ?_
    have hae1 := hH_fub.1
    have hae2 := hH2_fub.1
    rw [ae_restrict_iff' (measurableSet_dilatedSimplex N 1)] at hae1 hae2 ⊢
    filter_upwards [hae1, hae2] with s hHi hH2i hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hL : 0 ≤ 1 - ∑ j : Fin N, s j := by have := hs.2; linarith
    refine (oneDim_polymath_fiber_le hN hL (hHi hs) (hH2i hs)).trans_eq ?_
    congr 1
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    rw [deletedSum_insertNth, insertNth_real_same]
  have hMF_sq := hsq_int_of F hF2 hF1
  have hMg_sq := hsq_int_of g hg2 hg1
  have hMd_sq := hsq_int_of (fun t => F t - g t) hdiff2 hdiff1
  have hg_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i (G := g) (by rwa [htube_eq])
  have hd_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
    (G := fun t => F t - g t) (by rwa [htube_eq])
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hMg_sq.const_mul _) (hMd_sq.const_mul _)]
  refine integral_mono_ae hMF_sq ((hMg_sq.const_mul _).add (hMd_sq.const_mul _)) ?_
  have haeg := hg_fub.1
  have haed := hd_fub.1
  change ∀ᵐ s ∂(volume.restrict (dilatedSimplex N 1)), _
  rw [ae_restrict_iff' (measurableSet_dilatedSimplex N 1)] at haeg haed ⊢
  filter_upwards [haeg, haed] with s hgi hdi hs
  have hlin : marginalFiberIntegral 1 i F s =
      marginalFiberIntegral 1 i g s + marginalFiberIntegral 1 i (fun t => F t - g t) s := by
    unfold marginalFiberIntegral
    rw [← intervalIntegral.integral_add (hgi hs) (hdi hs)]
    refine intervalIntegral.integral_congr (fun u _ => by ring)
  change (marginalFiberIntegral 1 i F s) ^ 2 ≤
    (1 + δ) * (marginalFiberIntegral 1 i g s) ^ 2 +
      (1 + 1 / δ) * (marginalFiberIntegral 1 i (fun t => F t - g t) s) ^ 2
  rw [hlin]
  exact add_sq_le_one_add_mul hδ

/-- **Full `L^2` Sub-Simplex Coercivity Transfer to `standardMaynardConstant N`**:
Any lower bound `subsimplexDefect N m g ≥ γ · I_{m+1}(g)` (`0 ≤ γ`, `m ≤ N`) on continuous functions
on `R_{m+1}` transfers to the full `L^2(R_{N+1})` Maynard–Tao variational constant:
$$M_{N+1} \;\le\; \frac{N + 1}{N} \log (N + 1) \;-\; \gamma.$$ -/
theorem standardMaynardConstant_le_of_subsimplexDefect {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hlow : ∀ g : (Fin (m + 1) → ℝ) → ℝ, Continuous g →
      γ * standardSimplexEnergy (m + 1) g ≤ subsimplexDefect N m g) :
    standardMaynardConstant N ≤
      (((N : ℝ) + 1) / (N : ℝ)) * Real.log ((N : ℝ) + 1) - γ := by
  let C_N : ℝ := (((N : ℝ) + 1) / (N : ℝ)) * Real.log ((N : ℝ) + 1)
  have hCN_pos : 0 ≤ C_N := by
    dsimp [C_N]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  rcases exists_admissibleSimplexTest N zero_lt_one with ⟨F₀, hF₀⟩
  -- First observe `0 ≤ C_N - γ` automatically via an `L^2`-close continuous witness `g₀`:
  have hCN_sub_nonneg : 0 ≤ C_N - γ := by
    obtain ⟨g₀, hg₀_cont, hg₀_err⟩ :=
      exists_continuous_sq_sub_le hF₀.1 hF₀.2.1 (half_pos (half_pos hF₀.2.2))
    have hg₀2 : IntegrableOn (fun t => (g₀ t) ^ 2) (standardSimplex (N + 1)) volume :=
      (hg₀_cont.pow 2).continuousOn.integrableOn_compact (isCompact_standardSimplex (N + 1))
    have hdiff2 : IntegrableOn (fun t => (F₀ t - g₀ t) ^ 2) (standardSimplex (N + 1)) volume := by
      refine Integrable.mono' ((hF₀.1.const_mul 2).add (hg₀2.const_mul 2))
        ((continuous_pow 2).comp_aestronglyMeasurable
          (hF₀.2.1.sub (hg₀_cont.continuousOn.integrableOn_compact
            (isCompact_standardSimplex (N + 1)))).aestronglyMeasurable) ?_
      filter_upwards with t
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (F₀ t + g₀ t)]
    have hF₀_le : standardSimplexEnergy (N + 1) F₀ ≤
        2 * standardSimplexEnergy (N + 1) g₀ +
          2 * standardSimplexEnergy (N + 1) (fun t => F₀ t - g₀ t) := by
      unfold standardSimplexEnergy simplexEnergy
      unfold standardSimplex at hg₀2 hdiff2
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hg₀2.const_mul _) (hdiff2.const_mul _)]
      exact integral_mono_ae hF₀.1 ((hg₀2.const_mul _).add (hdiff2.const_mul _))
        (Filter.Eventually.of_forall (fun t => by
          change (F₀ t) ^ 2 ≤ 2 * (g₀ t) ^ 2 + 2 * (F₀ t - g₀ t) ^ 2
          nlinarith [sq_nonneg (2 * g₀ t - F₀ t)]))
    have hIg₀_pos : 0 < standardSimplexEnergy (N + 1) g₀ := by
      have hIF₀ : 0 < standardSimplexEnergy (N + 1) F₀ := hF₀.2.2
      have hge : standardSimplexEnergy (N + 1) (fun t => F₀ t - g₀ t) ≤
          standardSimplexEnergy (N + 1) F₀ / 2 / 2 := hg₀_err
      linarith
    have h1 := totalStandardMarginalEnergy_le_of_subsimplexDefect hN hm hγ hlow hg₀_cont
    have hJ_nn : 0 ≤ totalStandardMarginalEnergy g₀ := by
      unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy truncatedMarginalEnergy
      exact Finset.sum_nonneg (fun _ _ => setIntegral_nonneg
        (measurableSet_dilatedSimplex N (1 - 0)) (fun _ _ => sq_nonneg _))
    exact nonneg_of_mul_nonneg_left (hJ_nn.trans h1) hIg₀_pos
  unfold standardMaynardConstant
  refine csSup_le ⟨_, ⟨F₀, hF₀, rfl⟩⟩ ?_
  rintro r ⟨F, ⟨hF2, hF1, hFpos⟩, rfl⟩
  have hFpos' : 0 < standardSimplexEnergy (N + 1) F := hFpos
  rw [div_le_iff₀ hFpos']
  -- Step 1: Fix `δ > 0`; send `L^2` approximation error `η → 0`:
  have hfor_delta : ∀ δ : ℝ, 0 < δ →
      totalStandardMarginalEnergy F ≤
        (1 + δ) ^ 2 * (C_N - γ) * standardSimplexEnergy (N + 1) F := by
    intro δ hδ
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    let K_err : ℝ := ((1 + δ) * (C_N - γ) + C_N) * (1 + 1 / δ) + 1
    have hK_pos : 0 < K_err := by positivity
    let η : ℝ := ε / K_err
    have hη : 0 < η := div_pos hε hK_pos
    obtain ⟨g, hg_cont, hg_err⟩ := exists_continuous_sq_sub_le hF2 hF1 hη
    have hg1 : IntegrableOn g (standardSimplex (N + 1)) volume :=
      hg_cont.continuousOn.integrableOn_compact (isCompact_standardSimplex (N + 1))
    have hg2 : IntegrableOn (fun t => (g t) ^ 2) (standardSimplex (N + 1)) volume :=
      (hg_cont.pow 2).continuousOn.integrableOn_compact (isCompact_standardSimplex (N + 1))
    have hdiff1 : IntegrableOn (fun t => F t - g t) (standardSimplex (N + 1)) volume := hF1.sub hg1
    have hdiff2 : IntegrableOn (fun t => (F t - g t) ^ 2) (standardSimplex (N + 1)) volume := by
      refine Integrable.mono' ((hF2.const_mul 2).add (hg2.const_mul 2))
        ((continuous_pow 2).comp_aestronglyMeasurable hdiff1.aestronglyMeasurable) ?_
      filter_upwards with t
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (F t + g t)]
    have hpert := totalStandardMarginalEnergy_add_perturbation hN hF2 hF1 hg_cont hδ
    have hg_bound := totalStandardMarginalEnergy_le_of_subsimplexDefect hN hm hγ hlow hg_cont
    have hd_def := subsimplexDefect_self_nonneg hN hdiff2 hdiff1
    rw [subsimplexDefect_self_eq hN] at hd_def
    have hd_bound : totalStandardMarginalEnergy (fun t => F t - g t) ≤
        C_N * standardSimplexEnergy (N + 1) (fun t => F t - g t) := by linarith
    have hIg_bound : standardSimplexEnergy (N + 1) g ≤
        (1 + δ) * standardSimplexEnergy (N + 1) F +
          (1 + 1 / δ) * standardSimplexEnergy (N + 1) (fun t => F t - g t) := by
      unfold standardSimplexEnergy simplexEnergy
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hF2.const_mul _) (hdiff2.const_mul _)]
      refine integral_mono_ae hg2 ((hF2.const_mul _).add (hdiff2.const_mul _))
        (Filter.Eventually.of_forall (fun t => ?_))
      have hgt : g t = F t + (g t - F t) := by ring
      have hsq_eq : (g t - F t) ^ 2 = (F t - g t) ^ 2 := by ring
      calc (g t) ^ 2 = (F t + (g t - F t)) ^ 2 := by rw [← hgt]
        _ ≤ (1 + δ) * (F t) ^ 2 + (1 + 1 / δ) * (g t - F t) ^ 2 := add_sq_le_one_add_mul hδ
        _ = (1 + δ) * (F t) ^ 2 + (1 + 1 / δ) * (F t - g t) ^ 2 := by rw [hsq_eq]
    have h1d_pos : 0 ≤ 1 + δ := by linarith
    have h1inv_pos : 0 ≤ 1 + 1 / δ := by positivity
    have hK_η : (((1 + δ) * (C_N - γ) + C_N) * (1 + 1 / δ)) * η ≤ ε := by
      have hleK : ((1 + δ) * (C_N - γ) + C_N) * (1 + 1 / δ) ≤ K_err := by
        dsimp [K_err]; linarith
      calc (((1 + δ) * (C_N - γ) + C_N) * (1 + 1 / δ)) * η
          ≤ K_err * η := mul_le_mul_of_nonneg_right hleK hη.le
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    have hstep1 : (1 + δ) * totalStandardMarginalEnergy g ≤
        (1 + δ) ^ 2 * (C_N - γ) * standardSimplexEnergy (N + 1) F +
          (1 + δ) * (C_N - γ) * (1 + 1 / δ) *
            standardSimplexEnergy (N + 1) (fun t => F t - g t) := by
      have ha : totalStandardMarginalEnergy g ≤
          (C_N - γ) * ((1 + δ) * standardSimplexEnergy (N + 1) F +
            (1 + 1 / δ) * standardSimplexEnergy (N + 1) (fun t => F t - g t)) :=
        hg_bound.trans (mul_le_mul_of_nonneg_left hIg_bound hCN_sub_nonneg)
      have hb := mul_le_mul_of_nonneg_left ha h1d_pos
      linarith
    have hstep2 : (1 + 1 / δ) * totalStandardMarginalEnergy (fun t => F t - g t) ≤
        C_N * (1 + 1 / δ) * standardSimplexEnergy (N + 1) (fun t => F t - g t) := by
      have hb := mul_le_mul_of_nonneg_left hd_bound h1inv_pos
      linarith
    have hstep3 : (((1 + δ) * (C_N - γ) + C_N) * (1 + 1 / δ)) *
        standardSimplexEnergy (N + 1) (fun t => F t - g t) ≤
        (((1 + δ) * (C_N - γ) + C_N) * (1 + 1 / δ)) * η :=
      mul_le_mul_of_nonneg_left hg_err (by positivity)
    linarith
  -- Step 2: Send `δ → 0^+`:
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let M_scale : ℝ := 3 * (C_N - γ) * standardSimplexEnergy (N + 1) F + 1
  have hM_pos : 0 < M_scale := by positivity
  let δ : ℝ := min 1 (ε / M_scale)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hM_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_div : δ ≤ ε / M_scale := min_le_right _ _
  have hsq_exp : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have hexcess : ((1 + δ) ^ 2 - 1) * (C_N - γ) * standardSimplexEnergy (N + 1) F ≤ ε := by
    have h1 : ((1 + δ) ^ 2 - 1) * (C_N - γ) * standardSimplexEnergy (N + 1) F ≤
        (3 * (C_N - γ) * standardSimplexEnergy (N + 1) F) * δ := by
      have hnn : 0 ≤ (C_N - γ) * standardSimplexEnergy (N + 1) F :=
        mul_nonneg hCN_sub_nonneg hFpos'.le
      nlinarith
    have h2 : (3 * (C_N - γ) * standardSimplexEnergy (N + 1) F) * δ ≤ M_scale * (ε / M_scale) := by
      calc (3 * (C_N - γ) * standardSimplexEnergy (N + 1) F) * δ
          ≤ M_scale * δ := mul_le_mul_of_nonneg_right (by dsimp [M_scale]; linarith) hδ_pos.le
        _ ≤ M_scale * (ε / M_scale) := mul_le_mul_of_nonneg_left hδ_le_div hM_pos.le
    rw [mul_div_cancel₀ ε hM_pos.ne'] at h2
    exact h1.trans h2
  have hd := hfor_delta δ hδ_pos
  linarith

/-! ## Section 5: Infinite-Dimensional Pointwise Dual-Weight Sub-Simplex Coercivity Engine -/

/-- Pointwise Cauchy–Schwarz dual-weight upper bound with an arbitrary continuous target weight
`W` on `standardSimplex (k + 1)`: if `G_i > 0` on `R_{k+1}`,
`∫_0^{1 - ∑ s} G_i(insertNth i u s) du ≤ M_i(s)` on `R_k`, and
`∑_i M_i(t_{-i}) / G_i(t) ≤ W(t)` on `R_{k+1}`, then every square-integrable and integrable `F`
on `R_{k+1}` satisfies `totalStandardMarginalEnergy F ≤ ∫_{R_{k+1}} W(t) F(t)^2 dt`. -/
theorem totalStandardMarginalEnergy_le_weighted {k : ℕ}
    {W : (Fin (k + 1) → ℝ) → ℝ}
    (G : Fin (k + 1) → (Fin (k + 1) → ℝ) → ℝ)
    (M : Fin (k + 1) → (Fin k → ℝ) → ℝ)
    (hW_cont : ContinuousOn W (standardSimplex (k + 1)))
    (hG_cont : ∀ i : Fin (k + 1), ContinuousOn (G i) (standardSimplex (k + 1)))
    (hG_pos : ∀ i : Fin (k + 1), ∀ t ∈ standardSimplex (k + 1), 0 < G i t)
    (hM_cont : ∀ i : Fin (k + 1), ContinuousOn (M i) (standardSimplex k))
    (hM_fiber : ∀ i : Fin (k + 1), ∀ s ∈ standardSimplex k,
      marginalFiberIntegral 1 i (G i) s ≤ M i s)
    (hpointwise : ∀ t ∈ standardSimplex (k + 1),
      ∑ i : Fin (k + 1), M i (deletedCoord i t) / G i t ≤ W t)
    {F : (Fin (k + 1) → ℝ) → ℝ}
    (hF2 : IntegrableOn (fun t => (F t) ^ 2) (standardSimplex (k + 1)) volume)
    (hF1 : IntegrableOn F (standardSimplex (k + 1)) volume) :
    totalStandardMarginalEnergy F ≤
      ∫ t in standardSimplex (k + 1), W t * (F t) ^ 2 := by
  unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy truncatedMarginalEnergy
    standardSimplex at *
  simp only [sub_zero, add_zero]
  have hK1 := isCompact_dilatedSimplex (k + 1) zero_le_one
  have hdel_maps : ∀ (i : Fin (k + 1)) {t : Fin (k + 1) → ℝ},
      t ∈ dilatedSimplex (k + 1) 1 → deletedCoord i t ∈ dilatedSimplex k 1 := by
    intro i t ht
    refine ⟨fun j => ht.1 (i.succAbove j), ?_⟩
    have hsum := ht.2
    have hti := ht.1 i
    rw [sum_eq_add_deletedSum i t] at hsum
    unfold deletedSum at hsum
    linarith
  have hMG_int : ∀ i : Fin (k + 1),
      IntegrableOn (fun t => (M i (deletedCoord i t) / G i t) * (F t) ^ 2)
        (dilatedSimplex (k + 1) 1) volume := by
    intro i
    have hdel_cont : Continuous (deletedCoord i) :=
      continuous_pi (fun j => continuous_apply (i.succAbove j))
    have hMc : ContinuousOn (fun t => M i (deletedCoord i t)) (dilatedSimplex (k + 1) 1) :=
      (hM_cont i).comp hdel_cont.continuousOn (fun t ht => hdel_maps i ht)
    have hM_comp_cont : ContinuousOn (fun t => M i (deletedCoord i t) / G i t)
        (dilatedSimplex (k + 1) 1) :=
      hMc.div (hG_cont i) (fun t ht => (hG_pos i t ht).ne')
    exact hF2.continuousOn_mul hM_comp_cont hK1
  have hterm_le : ∀ i : Fin (k + 1),
      (∫ s in dilatedSimplex k 1, (marginalFiberIntegral 1 i F s) ^ 2) ≤
        ∫ t in dilatedSimplex (k + 1) 1,
          (M i (deletedCoord i t) / G i t) * (F t) ^ 2 := by
    intro i
    have htube_eq : activeTubeSet 1 1 i = dilatedSimplex (k + 1) 1 := by
      ext t
      simp only [activeTubeSet, Set.mem_sep_iff, and_iff_left_iff_imp]
      exact fun ht => (hdel_maps i ht).2
    have hG_inv_cont : ContinuousOn (fun t => (G i t)⁻¹) (dilatedSimplex (k + 1) 1) :=
      (hG_cont i).inv₀ (fun t ht => (hG_pos i t ht).ne')
    have hF2_div_int : IntegrableOn (fun t => (F t) ^ 2 / G i t)
        (dilatedSimplex (k + 1) 1) volume := by
      have : (fun t => (F t) ^ 2 / G i t) = fun t => (G i t)⁻¹ * (F t) ^ 2 := by
        ext t; ring
      rw [this]
      exact hF2.continuousOn_mul hG_inv_cont hK1
    rw [setIntegral_dilatedSimplex_eq_iterated 1 i _ (hMG_int i)]
    have hF_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i (G := F)
      (by rwa [htube_eq])
    have hFG_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
      (G := fun t => (F t) ^ 2 / G i t) (by rwa [htube_eq])
    have hMG_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
      (G := fun t => (M i (deletedCoord i t) / G i t) * (F t) ^ 2)
      (by rw [htube_eq]; exact hMG_int i)
    have hae_bound : ∀ᵐ s ∂(volume.restrict (dilatedSimplex k 1)),
        (marginalFiberIntegral 1 i F s) ^ 2 ≤
          ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j),
            (M i (deletedCoord i (i.insertNth u s)) / G i (i.insertNth u s)) *
              (F (i.insertNth u s)) ^ 2 := by
      have hae_F := hF_fub.1
      have hae_FG := hFG_fub.1
      rw [ae_restrict_iff' (measurableSet_dilatedSimplex k 1)] at hae_F hae_FG ⊢
      filter_upwards [hae_F, hae_FG] with s hFi hFGi hs
      have hb : 0 ≤ 1 - ∑ j : Fin k, s j := by have := hs.2; linarith
      have hins_cont : Continuous (fun u : ℝ => i.insertNth (α := fun _ => ℝ) u s) :=
        continuous_insertNth_left i s
      have hGi_cont : ContinuousOn (fun u => G i (i.insertNth u s))
          (Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, s j)) :=
        (hG_cont i).comp hins_cont.continuousOn (fun u hu => by
          rw [insertNth_mem_dilatedSimplex_iff]
          exact ⟨⟨hu.1, hs.1⟩, by linarith [hu.2]⟩)
      have hGi_int : IntervalIntegrable (fun u => G i (i.insertNth u s))
          volume 0 (1 - ∑ j : Fin k, s j) :=
        hGi_cont.intervalIntegrable_of_Icc hb
      have hGi_pos : ∀ u ∈ Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, s j),
          0 < G i (i.insertNth u s) := fun u hu =>
        hG_pos i _ (by
          rw [insertNth_mem_dilatedSimplex_iff]
          exact ⟨⟨hu.1, hs.1⟩, by linarith [hu.2]⟩)
      have hcs := sq_intervalIntegral_le_mul_intervalIntegral_div hb (hFi hs) hGi_int (hFGi hs) hGi_pos
      have hD_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j),
          (F (i.insertNth u s)) ^ 2 / G i (i.insertNth u s) :=
        intervalIntegral.integral_nonneg hb (fun u hu =>
          div_nonneg (sq_nonneg _) (hGi_pos u hu).le)
      have hle_M := mul_le_mul_of_nonneg_right (hM_fiber i s hs) hD_nonneg
      have hrw : M i s * (∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j),
            (F (i.insertNth u s)) ^ 2 / G i (i.insertNth u s)) =
          ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j),
            (M i (deletedCoord i (i.insertNth u s)) / G i (i.insertNth u s)) *
              (F (i.insertNth u s)) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun u _ => ?_)
        rw [deletedCoord_insertNth]; ring
      unfold marginalFiberIntegral at hle_M ⊢
      linarith
    have hF_sq_meas : AEStronglyMeasurable (fun s => (marginalFiberIntegral 1 i F s) ^ 2)
        (volume.restrict (dilatedSimplex k 1)) :=
      (continuous_pow 2).comp_aestronglyMeasurable hF_fub.2.aestronglyMeasurable
    have hF_sq_int : IntegrableOn (fun s => (marginalFiberIntegral 1 i F s) ^ 2)
        (dilatedSimplex k 1) volume := by
      refine Integrable.mono' hMG_fub.2 hF_sq_meas ?_
      filter_upwards [hae_bound] with s hs_le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs_le
    exact integral_mono_ae hF_sq_int hMG_fub.2 hae_bound
  have hW_int : IntegrableOn (fun t => W t * (F t) ^ 2) (dilatedSimplex (k + 1) 1) volume :=
    hF2.continuousOn_mul hW_cont hK1
  calc ∑ i : Fin (k + 1), ∫ s in dilatedSimplex k 1, (marginalFiberIntegral 1 i F s) ^ 2
      ≤ ∑ i : Fin (k + 1), ∫ t in dilatedSimplex (k + 1) 1,
          (M i (deletedCoord i t) / G i t) * (F t) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hterm_le i)
    _ = ∫ t in dilatedSimplex (k + 1) 1,
          ∑ i : Fin (k + 1), (M i (deletedCoord i t) / G i t) * (F t) ^ 2 := by
        rw [← integral_finsetSum]
        exact fun i _ => hMG_int i
    _ ≤ ∫ t in dilatedSimplex (k + 1) 1, W t * (F t) ^ 2 := by
        refine setIntegral_mono_on
          (integrable_finsetSum Finset.univ (fun i _ => hMG_int i))
          hW_int
          (measurableSet_dilatedSimplex (k + 1) 1) (fun t ht => ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hpointwise t ht) (sq_nonneg _)

/-- **Infinite-Dimensional Dual-Weight Sub-Simplex Coercivity (Zero Out-of-Basis Error)**:
If positive dual weights `G_i` and fiber bounds `M_i` satisfy
`∑_{i=0}^m M_i(x_{-i}) / G_i(x) ≤ polymathWeight N m x - γ` pointwise on `R_{m+1}`, then
`γ · I_{m+1}(g) ≤ subsimplexDefect N m g` holds unconditionally for **every** square-integrable
and integrable `g` on `R_{m+1}`. -/
theorem subsimplexDefect_ge_of_dualWeights {N m : ℕ} {γ : ℝ}
    (G : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ)
    (M : Fin (m + 1) → (Fin m → ℝ) → ℝ)
    (hG_cont : ∀ i : Fin (m + 1), ContinuousOn (G i) (standardSimplex (m + 1)))
    (hG_pos : ∀ i : Fin (m + 1), ∀ x ∈ standardSimplex (m + 1), 0 < G i x)
    (hM_cont : ∀ i : Fin (m + 1), ContinuousOn (M i) (standardSimplex m))
    (hM_fiber : ∀ i : Fin (m + 1), ∀ s ∈ standardSimplex m,
      marginalFiberIntegral 1 i (G i) s ≤ M i s)
    (hpointwise : ∀ x ∈ standardSimplex (m + 1),
      ∑ i : Fin (m + 1), M i (deletedCoord i x) / G i x ≤ polymathWeight N m x - γ)
    {g : (Fin (m + 1) → ℝ) → ℝ}
    (hg2 : IntegrableOn (fun x => (g x) ^ 2) (standardSimplex (m + 1)) volume)
    (hg1 : IntegrableOn g (standardSimplex (m + 1)) volume) :
    γ * standardSimplexEnergy (m + 1) g ≤ subsimplexDefect N m g := by
  have hK := isCompact_standardSimplex (m + 1)
  have hW_cont : ContinuousOn (fun x => polymathWeight N m x - γ) (standardSimplex (m + 1)) :=
    ((continuous_polymathWeight N m).sub continuous_const).continuousOn
  have hle := totalStandardMarginalEnergy_le_weighted G M hW_cont hG_cont hG_pos hM_cont
    hM_fiber hpointwise hg2 hg1
  have hp_int : IntegrableOn (fun x => polymathWeight N m x * (g x) ^ 2)
      (standardSimplex (m + 1)) volume :=
    hg2.continuousOn_mul (continuous_polymathWeight N m).continuousOn hK
  have hc_int : IntegrableOn (fun x => γ * (g x) ^ 2) (standardSimplex (m + 1)) volume :=
    hg2.const_mul γ
  have hsplit : (∫ x in standardSimplex (m + 1), (polymathWeight N m x - γ) * (g x) ^ 2) =
      (∫ x in standardSimplex (m + 1), polymathWeight N m x * (g x) ^ 2) -
        γ * standardSimplexEnergy (m + 1) g := by
    have hfn : (fun x => (polymathWeight N m x - γ) * (g x) ^ 2) =
        fun x => polymathWeight N m x * (g x) ^ 2 - γ * (g x) ^ 2 := by
      ext x; ring
    rw [hfn, integral_sub hp_int hc_int, integral_const_mul]
    rfl
  rw [hsplit] at hle
  unfold subsimplexDefect
  linarith

/-- **End-to-End Sub-Simplex Dual-Weight Upper Bound on `M_{N+1}`**:
Pointwise dual weights on a lower-dimensional simplex `R_{m+1}` (`m ≤ N`) satisfying
`∑_{i=0}^m M_i(x_{-i}) / G_i(x) ≤ polymathWeight N m x - γ` (`0 ≤ γ`) transfer without any
finite-basis truncation gap to the full `L^2(R_{N+1})` supremum:
$$M_{N+1} \;\le\; \frac{N + 1}{N}\log(N + 1) \;-\; \gamma.$$ -/
theorem standardMaynardConstant_le_of_subsimplexDualWeights {N m : ℕ}
    (hN : 1 ≤ N) (hm : m ≤ N) {γ : ℝ} (hγ : 0 ≤ γ)
    (G : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ)
    (M : Fin (m + 1) → (Fin m → ℝ) → ℝ)
    (hG_cont : ∀ i : Fin (m + 1), ContinuousOn (G i) (standardSimplex (m + 1)))
    (hG_pos : ∀ i : Fin (m + 1), ∀ x ∈ standardSimplex (m + 1), 0 < G i x)
    (hM_cont : ∀ i : Fin (m + 1), ContinuousOn (M i) (standardSimplex m))
    (hM_fiber : ∀ i : Fin (m + 1), ∀ s ∈ standardSimplex m,
      marginalFiberIntegral 1 i (G i) s ≤ M i s)
    (hpointwise : ∀ x ∈ standardSimplex (m + 1),
      ∑ i : Fin (m + 1), M i (deletedCoord i x) / G i x ≤ polymathWeight N m x - γ) :
    standardMaynardConstant N ≤
      (((N : ℝ) + 1) / (N : ℝ)) * Real.log ((N : ℝ) + 1) - γ := by
  have hK := isCompact_standardSimplex (m + 1)
  refine standardMaynardConstant_le_of_subsimplexDefect hN hm hγ (fun g hg => ?_)
  exact subsimplexDefect_ge_of_dualWeights G M hG_cont hG_pos hM_cont hM_fiber hpointwise
    ((hg.pow 2).continuousOn.integrableOn_compact hK)
    (hg.continuousOn.integrableOn_compact hK)

end TruthMines.MaynardMultiBodySieve
