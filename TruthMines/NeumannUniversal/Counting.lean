import TruthMines.NeumannUniversal.Constants
import TruthMines.NeumannUniversal.Model
import TruthMines.NeumannUniversal.Spectral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Neumann counting above Kröger's constant

For every bounded measurable set in dimension `d = 2, …, 6` and every positive energy `Λ`, the
variational Neumann count below `Λ` is at least a fixed fraction of the Weyl term:
`11/20`, `23/50`, `2/5`, `37/100`, `1/3`. The fraction obtained from Kröger's bound on eigenvalue
sums (J. Funct. Anal. 106 (1992), 353–357) is `2/(d+2)`, that is
`1/2`, `2/5`, `1/3`, `2/7`, `1/4`.

The trial space is given explicitly in the min-max formulation, as in
`TruthMines.NeumannCount.neumann_quarter`. No boundary regularity, discreteness of the spectrum or
compact embedding is assumed.
-/

open MeasureTheory Set Metric Module
open scoped InnerProductSpace ComplexConjugate Real ContDiff Topology

noncomputable section
namespace TruthMines.NeumannUniversal

/-- There are `m` smooth functions such that every nonzero combination has positive mass on `Ω`
and Dirichlet energy strictly below `Λ` times its mass. -/
def HasTrialSpace {d : ℕ} (Ω : Set (Space d)) (Λ : ℝ) (m : ℕ) : Prop :=
  ∃ f : Fin m → Space d → ℂ, (∀ i, ContDiff ℝ ∞ (f i)) ∧
    ∀ c : Fin m → ℂ, c ≠ 0 →
      let u := fun x => ∑ i, c i * f i x
      IntegrableOn (fun x => ‖u x‖ ^ 2) Ω ∧
      (∀ j : Fin d, IntegrableOn
        (fun x => ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2) Ω) ∧
      0 < (∫ x in Ω, ‖u x‖ ^ 2) ∧
      (∫ x in Ω, ∑ j : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2) <
        Λ * ∫ x in Ω, ‖u x‖ ^ 2

namespace Setup

variable {n : ℕ} (S : Setup n)

lemma J_apply (v : S.V) : S.model.J v = S.comp none v.1 := rfl
lemma D_apply (a : Fin n) (v : S.V) : S.model.D a v = S.comp (some a) v.1 := rfl

lemma inner_V (v w : S.V) : ⟪v, w⟫_ℂ =
    ⟪S.model.J v, S.model.J w⟫_ℂ + ∑ a, ⟪S.model.D a v, S.model.D a w⟫_ℂ := by
  change ⟪v.1, w.1⟫_ℂ = _
  rw [PiLp.inner_apply, Fintype.sum_option]; rfl

lemma inner_smul_V (c : ℂ) (v w : S.V) : ⟪c • v, w⟫_ℂ = conj c * ⟪v, w⟫_ℂ :=
  inner_smul_left (𝕜 := ℂ) v w c

/-- The operator whose positive spectral part gives the modes below level one. -/
def op : S.V →L[ℂ] S.V :=
  let j : S.V →L[ℂ] S.L := S.comp none ∘L S.V.subtypeL
  ContinuousLinearMap.adjoint j ∘L j - (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ S.V

lemma op_inner (v w : S.V) :
    ⟪S.op v, w⟫_ℂ = ⟪S.model.J v, S.model.J w⟫_ℂ - (1 / 2 : ℂ) * ⟪v, w⟫_ℂ := by
  let j : S.V →L[ℂ] S.L := S.comp none ∘L S.V.subtypeL
  have h : S.op v = ContinuousLinearMap.adjoint j (j v) - (1 / 2 : ℂ) • v := rfl
  have h1 : ⟪ContinuousLinearMap.adjoint j (j v), w⟫_ℂ = ⟪j v, j w⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_left j w (j v)
  have h2 : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  rw [h, inner_sub_left, h1, inner_smul_V, h2]
  rfl

lemma op_form (v : S.V) : (⟪S.op v, v⟫_ℂ).re = -(S.model.B v v).re / 2 := by
  have h : ⟪S.op v, v⟫_ℂ = -(1 / 2 : ℂ) * S.model.B v v := by
    rw [op_inner, inner_V, WaveModel.B]; ring
  rw [h, show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  ring

lemma op_selfAdjoint : IsSelfAdjoint S.op := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change ⟪S.op v, w⟫_ℂ = ⟪v, S.op w⟫_ℂ
  have h2 : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  rw [← inner_conj_symm v, op_inner, op_inner, map_sub, map_mul, h2, inner_conj_symm,
    inner_conj_symm]

/-- Low modes from positive eigenvectors. -/
def modes {N : ℕ} {ψ : Fin N → S.V} {τ : Fin N → ℝ} (ho : Orthonormal ℂ ψ) (hτ : ∀ j, 0 < τ j)
    (he : ∀ j, S.op (ψ j) = (τ j : ℂ) • ψ j)
    (hh : ∀ w, (∀ j, ⟪ψ j, w⟫_ℂ = 0) → (⟪S.op w, w⟫_ℂ).re ≤ 0) : S.model.LowModes N :=
  have hJ : ∀ j v, ⟪S.model.J (ψ j), S.model.J v⟫_ℂ = ((τ j + 1 / 2 : ℝ) : ℂ) * ⟪ψ j, v⟫_ℂ :=
    fun j v => by
      have h := S.op_inner (ψ j) v
      rw [he, inner_smul_V, Complex.conj_ofReal] at h
      push_cast
      linear_combination -h
  have hp : ∀ j, 0 < τ j + 1 / 2 := fun j => by linarith [hτ j]
  { φ := fun j => (((Real.sqrt (τ j + 1 / 2))⁻¹ : ℝ) : ℂ) • ψ j
    μ := fun j => (τ j + 1 / 2)⁻¹ - 1
    orth := fun i j => by
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right, hJ,
        orthonormal_iff_ite.mp ho, Complex.conj_ofReal]
      split_ifs with h
      · subst h
        rw [mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1
        have h1 := Real.mul_self_sqrt (hp i).le
        rw [← mul_assoc, ← mul_inv, h1, inv_mul_cancel₀ (hp i).ne']
      · simp
    eig := fun j v => by
      have h1 : ∑ a, ⟪S.model.D a (ψ j), S.model.D a v⟫_ℂ =
          (((τ j + 1 / 2)⁻¹ - 1 : ℝ) : ℂ) * ⟪S.model.J (ψ j), S.model.J v⟫_ℂ := by
        have h2 := S.inner_V (ψ j) v
        have h3 : ((τ j + 1 / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hp j).ne'
        have h4 : ⟪ψ j, v⟫_ℂ = ((τ j + 1 / 2 : ℝ) : ℂ)⁻¹ * ⟪S.model.J (ψ j), S.model.J v⟫_ℂ := by
          rw [hJ, inv_mul_cancel_left₀ h3]
        rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one]
        linear_combination h4 - h2
      simp only [map_smul, inner_smul_left, ← Finset.mul_sum, h1]
      ring
    lt := fun j => by
      have h1 : (τ j + 1 / 2)⁻¹ < 2 := by
        rw [inv_lt_comm₀ (hp j) two_pos]; linarith [hτ j]
      linarith
    high := fun w hw => by
      have h1 := hh w fun j => by
        have h2 := hw j
        have h3 := (Real.sqrt_pos.mpr (hp j)).ne'
        rw [map_smul, inner_smul_left, hJ, Complex.conj_ofReal] at h2
        have h4 : ((τ j + 1 / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hp j).ne'
        have h5 : (((Real.sqrt (τ j + 1 / 2))⁻¹ : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast inv_ne_zero h3
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h5)).resolve_left h4
      rw [op_form] at h1
      linarith }

/-- Smooth functions in the form domain. -/
def smoothMap : smooth n →ₗ[ℂ] S.V :=
  S.jet.codRestrict S.V fun u => Submodule.le_topologicalClosure _ ⟨u, rfl⟩

lemma smoothMap_dense : DenseRange S.smoothMap := by
  intro v
  rw [closure_subtype]
  have h : ((↑) : S.V → S.G) '' range S.smoothMap = (LinearMap.range S.jet : Set S.G) := by
    ext g
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, rfl⟩
  rw [h]; exact v.2

lemma form_re (v : S.V) : (S.model.B v v).re =
    (∑ a, ‖S.model.D a v‖ ^ 2) - ‖S.model.J v‖ ^ 2 := by
  rw [WaveModel.B, Complex.sub_re, Complex.re_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  · exact inner_self_eq_norm_sq (𝕜 := ℂ) _

lemma form_continuous : Continuous fun v : S.V => (S.model.B v v).re := by
  simp_rw [form_re, J_apply, D_apply]
  have h : ∀ o, Continuous fun v : S.V => S.comp o v.1 := fun o =>
    (S.comp o).continuous.comp continuous_subtype_val
  exact (continuous_finsetSum _ fun a _ => (h _).norm.pow 2).sub ((h _).norm.pow 2)

/-- A strictly negative finite-dimensional space can be moved into the smooth functions. -/
lemma smooth_space {m : ℕ} {v : Fin m → S.V}
    (hv : ∀ c : Fin m → ℂ, c ≠ 0 → (S.model.B (∑ i, c i • v i) (∑ i, c i • v i)).re < 0) :
    ∃ F : Fin m → smooth n, ∀ c : Fin m → ℂ, c ≠ 0 →
      (S.model.B (S.smoothMap (∑ i, c i • F i)) (S.smoothMap (∑ i, c i • F i))).re < 0 := by
  let Φ : (Fin m → S.V) → (Fin m → ℂ) → S.V := fun w c => ∑ i, c i • w i
  have hΦ : Continuous fun z : (Fin m → S.V) × (Fin m → ℂ) => Φ z.1 z.2 := by
    simp only [Φ]; fun_prop
  have hev : ∀ᶠ w in 𝓝 v, ∀ c ∈ sphere (0 : Fin m → ℂ) 1,
      (S.model.B (Φ w c) (Φ w c)).re < 0 := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun c hc => ?_
    refine (S.form_continuous.comp hΦ).continuousAt.eventually_lt continuousAt_const ?_
    refine hv c ?_
    rintro rfl
    simp at hc
  have hd : DenseRange (Pi.map fun _ : Fin m => S.smoothMap) :=
    DenseRange.piMap fun _ => S.smoothMap_dense
  obtain ⟨F, hF⟩ := hd.exists_mem_open isOpen_interior ⟨v, mem_interior_iff_mem_nhds.mpr hev⟩
  have hF' := interior_subset hF
  refine ⟨F, fun c hc => ?_⟩
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1 := hF' (((‖c‖⁻¹ : ℝ) : ℂ) • c) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne'])
  have h2 : Φ (Pi.map (fun _ : Fin m => S.smoothMap) F) (((‖c‖⁻¹ : ℝ) : ℂ) • c) =
      ((‖c‖⁻¹ : ℝ) : ℂ) • S.smoothMap (∑ i, c i • F i) := by
    simp only [Φ, map_sum, map_smul, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul,
      Pi.map_apply]
  rw [h2, WaveModel.B_smul_left, WaveModel.B_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h1
  have h3 : 0 < ‖c‖⁻¹ := inv_pos.mpr hn
  by_contra h4
  exact absurd h1 (not_lt.mpr (mul_nonneg h3.le (mul_nonneg h3.le (not_lt.mp h4))))

lemma sq_integrable {f : Space n → ℂ} (hf : Continuous f) :
    IntegrableOn (fun x => ‖f x‖ ^ 2) S.Ω :=
  MemLp.integrable_norm_pow (p := 2) (by simpa using S.memLp hf) (by decide)

/-- Negative form values give trial functions below the level. -/
lemma trial_of_neg {m : ℕ} {F : Fin m → smooth n}
    (hF : ∀ c : Fin m → ℂ, c ≠ 0 →
      (S.model.B (S.smoothMap (∑ i, c i • F i)) (S.smoothMap (∑ i, c i • F i))).re < 0) :
    HasTrialSpace S.Ω (S.s ^ 2) m := by
  refine ⟨fun i => (F i).1, fun i => (F i).2, fun c hc => ?_⟩
  intro u
  set U : smooth n := ∑ i, c i • F i with hU
  have hu : u = U.1 := by
    funext x
    simp only [u, hU, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have h := hF c hc
  rw [← hU, form_re] at h
  have hJ : ‖S.model.J (S.smoothMap U)‖ ^ 2 = ∫ x in S.Ω, ‖U.1 x‖ ^ 2 :=
    S.norm_cls U.1 (smooth_cont U)
  have hD : ∀ a, ‖S.model.D a (S.smoothMap U)‖ ^ 2 =
      (S.s ^ 2)⁻¹ * ∫ x in S.Ω, ‖pd a U.1 x‖ ^ 2 := fun a => by
    change ‖((S.s⁻¹ : ℝ) : ℂ) • S.cls (pd a U.1) (pd_cont a U)‖ ^ 2 = _
    rw [norm_smul, mul_pow, norm_cls, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]
  simp_rw [hJ, hD] at h
  rw [← Finset.mul_sum, sub_neg] at h
  have hs : 0 < S.s ^ 2 := by have := S.s_pos; positivity
  have hE : 0 ≤ ∑ a, ∫ x in S.Ω, ‖pd a U.1 x‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _
  have hm : 0 < ∫ x in S.Ω, ‖U.1 x‖ ^ 2 := lt_of_le_of_lt (by positivity) h
  have hi : ∀ a : Fin n, IntegrableOn (fun x => ‖pd a U.1 x‖ ^ 2) S.Ω := fun a =>
    S.sq_integrable (pd_cont a U)
  rw [hu]
  refine ⟨S.sq_integrable (smooth_cont U), hi, hm, ?_⟩
  change ∫ x in S.Ω, ∑ j, ‖pd j U.1 x‖ ^ 2 < _
  rw [integral_finsetSum _ fun a _ => hi a]
  rwa [inv_mul_lt_iff₀ hs] at h

end Setup

/-- Count bound from any admissible certificate. -/
theorem trial_of_admissible {d k : ℕ} (hd : d ≠ 0) {Ω : Set (Space d)} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {Λ : ℝ} (hΛ : 0 < Λ) {ν θ α ρ : ℝ} (A : Admissible d ν θ α ρ)
    (hk : (k : ℝ) < value d ν θ α ρ *
      (volume.real Ω * volume.real (ball (0 : Space d) 1) * (Real.sqrt Λ / (2 * π)) ^ d)) :
    HasTrialSpace Ω Λ (k + 1) := by
  have hv : 0 < volume.real Ω := by
    refine lt_of_le_of_ne measureReal_nonneg fun h => ?_
    rw [← h] at hk
    simp only [zero_mul, mul_zero] at hk
    exact absurd hk (not_lt.mpr k.cast_nonneg)
  let S : Setup d := ⟨Ω, hΩ, hb, hv, Real.sqrt Λ, Real.sqrt_pos.mpr hΛ⟩
  have hs2 : S.s ^ 2 = Λ := Real.sq_sqrt hΛ.le
  by_cases h : ∀ W : Submodule ℂ S.V, FiniteDimensional ℂ W →
      (∀ v ∈ W, v ≠ 0 → 0 < (⟪S.op v, v⟫_ℂ).re) → finrank ℂ W ≤ k
  · exfalso
    obtain ⟨N, hN, ψ, τ, ho, hτ, he, hh⟩ := exists_eigenfamily S.op_selfAdjoint h
    have h1 := value_le hd (S.modes ho hτ he hh) S.calculus A
    have h2 : S.kap * N ≤ S.kap * k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hN) S.calculus.nonneg
    have h3 : 0 < volume.real Ω * (Real.sqrt Λ / (2 * π)) ^ d := by
      have := Real.sqrt_pos.mpr hΛ; positivity
    have h4 : S.kap * (volume.real Ω * (Real.sqrt Λ / (2 * π)) ^ d) = 1 := by
      have h5 := (Real.sqrt_pos.mpr hΛ).ne'
      change (volume.real Ω)⁻¹ * (2 * π / Real.sqrt Λ) ^ d * _ = 1
      rw [mul_mul_mul_comm, inv_mul_cancel₀ hv.ne', one_mul, ← mul_pow]
      have h6 : 2 * π / Real.sqrt Λ * (Real.sqrt Λ / (2 * π)) = 1 := by field_simp
      rw [h6, one_pow]
    have h5 := mul_le_mul_of_nonneg_right (h1.trans h2) h3.le
    have h6 : S.kap * k * (volume.real Ω * (Real.sqrt Λ / (2 * π)) ^ d) = k := by
      rw [mul_right_comm, h4, one_mul]
    rw [h6] at h5
    linarith
  · push Not at h
    obtain ⟨W, hW, hpos, hdim⟩ := h
    let b := finBasis ℂ W
    let v : Fin (k + 1) → S.V := fun i => (b (Fin.castLE hdim i) : W)
    have hli : LinearIndependent ℂ v := by
      have h1 := b.linearIndependent.comp _ (Fin.castLE_injective hdim)
      exact h1.map' W.subtype (Submodule.ker_subtype W)
    have hneg : ∀ c : Fin (k + 1) → ℂ, c ≠ 0 →
        (S.model.B (∑ i, c i • v i) (∑ i, c i • v i)).re < 0 := fun c hc => by
      have h1 : ∑ i, c i • v i ∈ W := Submodule.sum_mem _ fun i _ => W.smul_mem _ (b _).2
      have h2 : ∑ i, c i • v i ≠ 0 := fun h0 =>
        hc (funext fun i => Fintype.linearIndependent_iff.mp hli c h0 i)
      have h3 := hpos _ h1 h2
      rw [S.op_form] at h3
      linarith
    obtain ⟨F, hF⟩ := S.smooth_space hneg
    have h1 := S.trial_of_neg hF
    rwa [hs2] at h1

/-- The Weyl term `ω_d |Ω| (√Λ / 2π)^d`. -/
def weyl {d : ℕ} (Ω : Set (Space d)) (Λ : ℝ) : ℝ :=
  volume.real Ω * volume.real (ball (0 : Space d) 1) * (Real.sqrt Λ / (2 * π)) ^ d

lemma weyl_nonneg {d : ℕ} (Ω : Set (Space d)) (Λ : ℝ) : 0 ≤ weyl Ω Λ := by
  unfold weyl; positivity

section Dimensions

variable {k : ℕ} {Λ : ℝ}

/-- Dimension two: fraction `11/20`, compared with `1/2` from Kröger's bound. -/
theorem neumann_two {Ω : Set (Space 2)} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hΛ : 0 < Λ) (hk : (k : ℝ) < 11 / 20 * weyl Ω Λ) : HasTrialSpace Ω Λ (k + 1) :=
  trial_of_admissible two_ne_zero hΩ hb hΛ admissible_two
    (hk.trans_le (mul_le_mul_of_nonneg_right value_two (weyl_nonneg Ω Λ)))

/-- Dimension three: fraction `23/50`, compared with `2/5`. -/
theorem neumann_three {Ω : Set (Space 3)} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hΛ : 0 < Λ) (hk : (k : ℝ) < 23 / 50 * weyl Ω Λ) : HasTrialSpace Ω Λ (k + 1) :=
  trial_of_admissible three_ne_zero hΩ hb hΛ admissible_three
    (hk.trans_le (mul_le_mul_of_nonneg_right value_three (weyl_nonneg Ω Λ)))

/-- Dimension four: fraction `2/5`, compared with `1/3`. -/
theorem neumann_four {Ω : Set (Space 4)} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hΛ : 0 < Λ) (hk : (k : ℝ) < 2 / 5 * weyl Ω Λ) : HasTrialSpace Ω Λ (k + 1) :=
  trial_of_admissible four_ne_zero hΩ hb hΛ admissible_four
    (hk.trans_le (mul_le_mul_of_nonneg_right value_four (weyl_nonneg Ω Λ)))

/-- Dimension five: fraction `37/100`, compared with `2/7`. -/
theorem neumann_five {Ω : Set (Space 5)} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hΛ : 0 < Λ) (hk : (k : ℝ) < 37 / 100 * weyl Ω Λ) : HasTrialSpace Ω Λ (k + 1) :=
  trial_of_admissible (by norm_num) hΩ hb hΛ admissible_five
    (hk.trans_le (mul_le_mul_of_nonneg_right value_five (weyl_nonneg Ω Λ)))

/-- Dimension six: fraction `1/3`, compared with `1/4`. -/
theorem neumann_six {Ω : Set (Space 6)} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hΛ : 0 < Λ) (hk : (k : ℝ) < 1 / 3 * weyl Ω Λ) : HasTrialSpace Ω Λ (k + 1) :=
  trial_of_admissible (by norm_num) hΩ hb hΛ admissible_six
    (hk.trans_le (mul_le_mul_of_nonneg_right value_six (weyl_nonneg Ω Λ)))

lemma weyl_planar (Ω : Set (Space 2)) (hΛ : 0 ≤ Λ) :
    weyl Ω Λ = volume.real Ω * Λ / (4 * π) := by
  have h : volume.real (ball (0 : Space 2) 1) = π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  rw [weyl, h, div_pow, Real.sq_sqrt hΛ]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- The planar bound in explicit form: every integer below `(11/20) |Ω| Λ / (4π)` admits one more
smooth trial function. -/
theorem neumann_planar {Ω : Set (Space 2)} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hΛ : 0 < Λ) (hk : (k : ℝ) < 11 / 20 * (volume.real Ω * Λ / (4 * π))) :
    HasTrialSpace Ω Λ (k + 1) :=
  neumann_two hΩ hb hΛ (by rwa [weyl_planar Ω hΛ.le])

end Dimensions
end TruthMines.NeumannUniversal
