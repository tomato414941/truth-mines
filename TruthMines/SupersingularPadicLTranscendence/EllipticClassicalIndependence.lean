module

public import Mathlib.Analysis.Real.Pi.Bounds
public import TruthMines.SupersingularPadicLTranscendence.GeneralPrimeCentralInterpolation
public import TruthMines.SupersingularPadicLTranscendence.MahlerPluckerAndDerivations

/-!
# Classical Supersingular Elliptic `p`-Adic `L`-Pairs: Intrinsic Amice–Vélu Uniqueness,
  Algebraic Independence over `ℬ_p` and `ℬ_p(log_p(1 + X))`, and Exact Multi-Curve Transcendence
  Degrees `5` (`p ∈ {2, 3}`) and `2` (`p ≥ 5`)

Establishes §§3–4 of the functional transcendence program for classical Amice–Vélu / Vishik
supersingular `p`-adic `L`-functions of modular rational elliptic curves (`0 sorry`):

* `amice_velu_little_o_log_unique`: proves directly on `OpenUnitDiscSeries ℂ_[p]` (without
  Weierstrass preparation) that any open-disc analytic series satisfying `(1 - r) |F|_r → 0` as
  `r → 1⁻` and vanishing on `primRootSet p m ι` for all `m ≥ 0` is identically zero.
* `IsClassicalSupersingularLFunction`, `IsClassicalSupersingularLPair`, and
  `isClassicalSupersingularLFunction_unique`: intrinsic specification and uniqueness of classical
  supersingular `p`-adic `L`-functions purely via Amice–Vélu `o(log_p)` growth and twisted
  Hasse–Weil central values at primitive Dirichlet characters of conductor `p^{c(p) + n + 1}` with
  tame component `η`.
* `single_curve_classical_supersingular_transcendence`: existence, uniqueness, and algebraic
  independence of `(toMero L.1, toMero L.2)` over `BoundedMeromorphicField ℂ_[p]` for every prime
  `p`, every modular rational elliptic curve `W / ℚ` with good supersingular reduction at `p`,
  every tame character `η`, every `ι : ℂ →+* ℂ_[p]`, and every nonzero period `Ω ∈ ℂ`, remaining
  algebraically independent over `ℬ_p(log_p(1 + X))` when `apTrace W p ≠ 0` and dropping to exact
  relative transcendence degree `1` when `apTrace W p = 0`.
* `ClassicalSupersingularField`, `relDegree_classicalSupersingularField_le`, and exact multi-curve
  realizations (`= 5` at `p = 2` via `11a1` + `27a1`, `= 5` at `p = 3` via `26b1` + `32a1`, and
  `= 2` at every `p ≥ 5`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology Cardinal
open Filter PowerSeries IntermediateField WeierstrassCurve
open TruthMines.SprungChromaticConjectures

namespace TruthMines.SupersingularPadicLTranscendence

/-! ## Section 1: Intrinsic `o(log_p)` Open-Disc Uniqueness (`0 sorry`) -/

section IntrinsicAmiceVeluUniqueness

lemma discOmega_eq_discX_mul_prod_phiStepDisc {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p k : ℕ) :
    discOmega (K := K) p k =
      discX K * ∏ m ∈ Finset.range k, phiStepDisc (K := K) p m := by
  induction k with
  | zero =>
    unfold discOmega
    simp
  | succ k ih =>
    rw [← discOmega_mul_phiStepDisc, ih, Finset.prod_range_succ, mul_assoc]

/-- **Intrinsic `o(log_p)` Uniqueness on `OpenUnitDiscSeries ℂ_[p]`** (`0 sorry`, zero Weierstrass
preparation): any `F ∈ OpenUnitDiscSeries ℂ_[p]` satisfying `IsLittleOLogGrowth F` and vanishing on
`primRootSet p m ι` for all `m ≥ 0` is identically zero. -/
theorem amice_velu_little_o_log_unique {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {F : OpenUnitDiscSeries ℂ_[p]} (hgrowth : IsLittleOLogGrowth F)
    (hvanish : ∀ (m : ℕ) (z : ℂ_[p]) (hz : z ∈ primRootSet p m ι),
      evalDiscHom (mem_primRootSet_norm_lt_one ι hz) F = 0) :
    F = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := padicComplex_norm_p p
  obtain ⟨hinv0, hinv_lt_θ, hθ1⟩ := mahlerBaseTheta_bounds hp
  have hθ0 : 0 < mahlerBaseTheta p := hinv0.trans hinv_lt_θ
  have h0_not_mem : ∀ m : ℕ, (0 : ℂ_[p]) ∉ primRootSet p m ι := by
    intro m hmem
    have hprim := mem_primRootSet_isPrimitiveRoot ι hmem
    rw [add_zero] at hprim
    have h1 : p ^ (m + 1) = 1 := IsPrimitiveRoot.unique hprim IsPrimitiveRoot.one
    have hgt : 1 < p ^ (m + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
    omega
  have hdvd_omega : ∀ k : ℕ,
      ∃ Q : OpenUnitDiscSeries ℂ_[p],
        discX ℂ_[p] * F = discOmega (K := ℂ_[p]) p k * Q := by
    intro k
    let U : Finset ℂ_[p] := (Finset.range k).biUnion fun m ↦ primRootSet p m ι
    let S : Finset ℂ_[p] := insert 0 U
    have h0U : (0 : ℂ_[p]) ∉ U := by
      rw [Finset.mem_biUnion]
      rintro ⟨m, _, hm⟩
      exact h0_not_mem m hm
    have hS_norm : ∀ z ∈ S, ‖z‖ < 1 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzU
      · simp
      · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hzU
        exact mem_primRootSet_norm_lt_one ι hm
    have hS_prod :
        (∏ z ∈ S, (discX ℂ_[p] - discC z)) = discOmega (K := ℂ_[p]) p k := by
      dsimp [S]
      rw [Finset.prod_insert h0U, discC_zero, sub_zero]
      have hU_prod :
          (∏ z ∈ U, (discX ℂ_[p] - discC z)) =
            ∏ m ∈ Finset.range k, phiStepDisc (K := ℂ_[p]) p m := by
        dsimp [U]
        rw [Finset.prod_biUnion]
        · refine Finset.prod_congr rfl fun m _ ↦ ?_
          exact (phiStepDisc_eq_prod_primRootSet p m ι).symm
        · intro m₁ _ m₂ _ hne
          exact primRootSet_disjoint ι hne
      rw [hU_prod, ← discOmega_eq_discX_mul_prod_phiStepDisc]
    have hS_vanish : ∀ (z : ℂ_[p]) (hz : z ∈ S),
        evalDiscHom (hS_norm z hz) (discX ℂ_[p] * F) = 0 := by
      intro z hz
      rw [map_mul, evalDiscHom_X]
      rcases Finset.mem_insert.mp hz with rfl | hzU
      · rw [zero_mul]
      · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hzU
        have hev : evalDiscHom (hS_norm z hz) F =
            evalDiscHom (mem_primRootSet_norm_lt_one ι hm) F := rfl
        rw [hev, hvanish m z hm, mul_zero]
    have hdvd := prod_sub_discC_dvd_of_forall_eval_zero S hS_norm (discX ℂ_[p] * F) hS_vanish
    rwa [hS_prod] at hdvd
  let q : ℝ := max ((p : ℝ)⁻¹) (mahlerBaseTheta p ^ (p - 1))
  have hq0 : 0 ≤ q := le_trans hinv0.le (le_max_left _ _)
  have hq1 : q < 1 := by
    refine max_lt (hinv_lt_θ.trans hθ1) ?_
    exact pow_lt_one₀ hθ0.le hθ1 (Nat.sub_ne_zero_of_lt hp.one_lt)
  have hq_tend : Tendsto (fun N : ℕ ↦ q ^ N * mahlerBaseTheta p) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (mahlerBaseTheta p)
  have hp2_pos : 0 < ((p : ℝ)⁻¹) ^ 2 := pow_pos hinv0 2
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hq_tend.eventually (ge_mem_nhds hp2_pos))
  have hN₀_omega : discNorm (discOmega (K := ℂ_[p]) p N₀) (mahlerBaseTheta p) ≤ ((p : ℝ)⁻¹) ^ 2 :=
    (discNorm_discOmega_geometric_le hp hp_norm N₀ hθ0 hθ1).trans (hN₀ N₀ le_rfl)
  have hpow_le_one_sub : ∀ m : ℕ,
      ((p : ℝ)⁻¹) ^ m ≤ (1 - mahlerBaseTheta p)⁻¹ * (1 - mahlerRadius p m) := by
    intro m
    obtain ⟨hrm0, _, hrm1⟩ := mahlerRadius_bounds hp m
    have h1θ_pos : 0 < 1 - mahlerBaseTheta p := sub_pos.mpr hθ1
    have hgeom : 1 - mahlerBaseTheta p ≤ ((p ^ m : ℕ) : ℝ) * (1 - mahlerRadius p m) := by
      have hself := mahlerRadius_pow_self hp m
      have h1 : 1 - mahlerBaseTheta p =
          (1 - mahlerRadius p m) * ∑ i ∈ Finset.range (p ^ m), (mahlerRadius p m) ^ i := by
        calc 1 - mahlerBaseTheta p
            = 1 - mahlerRadius p m ^ p ^ m := by rw [← hself]
          _ = (1 - mahlerRadius p m) * ∑ i ∈ Finset.range (p ^ m), (mahlerRadius p m) ^ i := by
              linear_combination geom_sum_mul (mahlerRadius p m) (p ^ m)
      rw [h1, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hrm1.le)
      calc (∑ i ∈ Finset.range (p ^ m), (mahlerRadius p m) ^ i)
          ≤ ∑ _i ∈ Finset.range (p ^ m), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hrm0.le hrm1.le
        _ = ((p ^ m : ℕ) : ℝ) := by simp
    have hpm_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos m
    rw [inv_pow, ← Nat.cast_pow, inv_le_iff_one_le_mul₀' hpm_pos]
    calc (1 : ℝ) = (1 - mahlerBaseTheta p)⁻¹ * (1 - mahlerBaseTheta p) :=
          (inv_mul_cancel₀ h1θ_pos.ne').symm
      _ ≤ (1 - mahlerBaseTheta p)⁻¹ * (((p ^ m : ℕ) : ℝ) * (1 - mahlerRadius p m)) :=
          mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr h1θ_pos.le)
      _ = ((p ^ m : ℕ) : ℝ) * ((1 - mahlerBaseTheta p)⁻¹ * (1 - mahlerRadius p m)) := by ring
  have hrad_tend_one : Tendsto (fun m : ℕ ↦ mahlerRadius p m) atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hexp0 : Tendsto (fun m : ℕ ↦ (((p ^ m : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
        have hcongr : (fun m : ℕ ↦ (((p ^ m : ℕ) : ℝ)⁻¹)) = fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m := by
          ext m
          rw [Nat.cast_pow, inv_pow]
        rw [hcongr]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one hinv0.le (hinv_lt_θ.trans hθ1)
      have hrpow : Tendsto (fun m : ℕ ↦ (mahlerBaseTheta p) ^ (((p ^ m : ℕ) : ℝ)⁻¹))
          atTop (𝓝 ((mahlerBaseTheta p) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hθ0.ne').tendsto.comp hexp0
      rw [Real.rpow_zero] at hrpow
      exact hrpow
    · exact Filter.Eventually.of_forall fun m ↦ (mahlerRadius_bounds hp m).2.2
  have hseq_zero :
      Tendsto (fun t : ℕ ↦
        (((p : ℝ) ^ N₀) * (1 - mahlerBaseTheta p)⁻¹) *
          ((1 - mahlerRadius p (N₀ + t)) * discNorm F (mahlerRadius p (N₀ + t))))
        atTop (𝓝 0) := by
    have hshift : (fun t : ℕ ↦ N₀ + t) = fun t : ℕ ↦ t + N₀ := by
      ext t; exact add_comm N₀ t
    have hcomp : Tendsto (fun t : ℕ ↦
        (1 - mahlerRadius p (N₀ + t)) * discNorm F (mahlerRadius p (N₀ + t))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hshift] using
        (hgrowth.comp hrad_tend_one).comp (tendsto_add_atTop_nat N₀)
    simpa using hcomp.const_mul (((p : ℝ) ^ N₀) * (1 - mahlerBaseTheta p)⁻¹)
  have hbound_each : ∀ t : ℕ,
      (mahlerBaseTheta p) ^ 2 * discNorm F (mahlerBaseTheta p) ≤
        (((p : ℝ) ^ N₀) * (1 - mahlerBaseTheta p)⁻¹) *
          ((1 - mahlerRadius p (N₀ + t)) * discNorm F (mahlerRadius p (N₀ + t))) := by
    intro t
    let k := N₀ + t
    obtain ⟨Q, hQ⟩ := hdvd_omega k
    obtain ⟨hrk0, hθ_le_rk, hrk1⟩ := mahlerRadius_bounds hp k
    have hnorm_rk := congrArg (fun g ↦ discNorm g (mahlerRadius p k)) hQ
    rw [discNorm_mul _ _ hrk0 hrk1, discNorm_X hrk0 hrk1,
      discNorm_mul _ _ hrk0 hrk1,
      discNorm_discOmega_mahlerRadius hp hp_norm (le_rfl : k ≤ k),
      Nat.sub_self, mahlerRadius_zero] at hnorm_rk
    have hQ_θ_le :
        mahlerBaseTheta p * discNorm Q (mahlerBaseTheta p) ≤ discNorm F (mahlerRadius p k) := by
      calc mahlerBaseTheta p * discNorm Q (mahlerBaseTheta p)
          ≤ mahlerBaseTheta p * discNorm Q (mahlerRadius p k) :=
            mul_le_mul_of_nonneg_left (discNorm_mono Q hθ0 hθ_le_rk hrk1) hθ0.le
        _ = mahlerRadius p k * discNorm F (mahlerRadius p k) := hnorm_rk.symm
        _ ≤ 1 * discNorm F (mahlerRadius p k) :=
            mul_le_mul_of_nonneg_right hrk1.le (discNorm_nonneg F hrk0 hrk1)
        _ = discNorm F (mahlerRadius p k) := one_mul _
    have hnorm_θ := congrArg (fun g ↦ discNorm g (mahlerBaseTheta p)) hQ
    rw [discNorm_mul _ _ hθ0 hθ1, discNorm_X hθ0 hθ1, discNorm_mul _ _ hθ0 hθ1] at hnorm_θ
    have homega_le :
        discNorm (discOmega (K := ℂ_[p]) p k) (mahlerBaseTheta p) ≤
          ((p : ℝ) ^ N₀) * ((p : ℝ)⁻¹) ^ k := by
      have hp2 := discNorm_discOmega_phase2_le hp hp_norm hθ0 hθ1 hN₀_omega t
      have hinv_le : ((p : ℝ)⁻¹) ^ (t + 2) ≤ ((p : ℝ)⁻¹) ^ t :=
        pow_le_pow_of_le_one hinv0.le (hinv_lt_θ.trans hθ1).le (by omega)
      have heq : ((p : ℝ)⁻¹) ^ t = ((p : ℝ) ^ N₀) * ((p : ℝ)⁻¹) ^ (N₀ + t) := by
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        rw [pow_add, inv_pow, inv_pow]
        field_simp [hp_ne]
      dsimp [k]
      exact (hp2.trans hinv_le).trans_eq heq
    calc (mahlerBaseTheta p) ^ 2 * discNorm F (mahlerBaseTheta p)
        = mahlerBaseTheta p * (mahlerBaseTheta p * discNorm F (mahlerBaseTheta p)) := by ring
      _ = discNorm (discOmega (K := ℂ_[p]) p k) (mahlerBaseTheta p) *
            (mahlerBaseTheta p * discNorm Q (mahlerBaseTheta p)) := by
          rw [hnorm_θ]; ring
      _ ≤ (((p : ℝ) ^ N₀) * ((p : ℝ)⁻¹) ^ k) * discNorm F (mahlerRadius p k) :=
          mul_le_mul homega_le hQ_θ_le
            (mul_nonneg hθ0.le (discNorm_nonneg Q hθ0 hθ1))
            (mul_nonneg (pow_nonneg (by positivity) N₀) (pow_nonneg hinv0.le k))
      _ ≤ (((p : ℝ) ^ N₀) * ((1 - mahlerBaseTheta p)⁻¹ * (1 - mahlerRadius p k))) *
            discNorm F (mahlerRadius p k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpow_le_one_sub k) (pow_nonneg (by positivity) N₀))
            (discNorm_nonneg F hrk0 hrk1)
      _ = (((p : ℝ) ^ N₀) * (1 - mahlerBaseTheta p)⁻¹) *
            ((1 - mahlerRadius p k) * discNorm F (mahlerRadius p k)) := by ring
  have hle_zero : (mahlerBaseTheta p) ^ 2 * discNorm F (mahlerBaseTheta p) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hseq_zero (Filter.Eventually.of_forall hbound_each)
  have hge_zero : 0 ≤ (mahlerBaseTheta p) ^ 2 * discNorm F (mahlerBaseTheta p) :=
    mul_nonneg (pow_nonneg hθ0.le 2) (discNorm_nonneg F hθ0 hθ1)
  have hzero : discNorm F (mahlerBaseTheta p) = 0 :=
    (mul_eq_zero.mp (le_antisymm hle_zero hge_zero)).resolve_left (pow_ne_zero 2 hθ0.ne')
  exact (discNorm_eq_zero_iff F hθ0 hθ1).mp hzero

end IntrinsicAmiceVeluUniqueness

/-! ## Section 2: Classical Supersingular Elliptic `p`-Adic `L`-Pairs, Single-Curve Algebraic
    Independence, and Universal Multi-Curve Upper Bounds -/

section ClassicalEllipticSupersingularStatements

/-- Intrinsic classical Amice–Vélu / Vishik specification of the supersingular `p`-adic `L`-function
`L_p(W, α, η; X) ∈ OpenUnitDiscSeries ℂ_[p]` attached to a rational elliptic curve `W / ℚ`,
tame character `η : TameDelta p →* ℤ_[p]ˣ`, complex-to-`p`-adic embedding `ι : ℂ →+* ℂ_[p]`,
period `Ω : ℂ`, and Frobenius root `α ∈ ℂ_[p]`:
1. `o(log_p)` growth `(1 - r) |F|_r → 0` as `r → 1⁻`;
2. exact interpolation of `(α⁻¹)^{n + 1 + c(p)} ι((p^{c(p) + n + 1} / τ(χ⁻¹)) (L(W, χ̄, 1) / Ω))`
   at `X = ι(χ(1 + p^{c(p)})) - 1` for every `n ≥ 0` and every primitive Dirichlet character `χ`
   modulo `p^{c(p) + n + 1}` with tame component `η`. -/
def IsClassicalSupersingularLFunction (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p]) (Ω : ℂ) (α : ℂ_[p])
    (F : OpenUnitDiscSeries ℂ_[p]) : Prop :=
  IsLittleOLogGrowth F ∧
    ∀ (n : ℕ) (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))),
      χ.IsPrimitive → HasTameComponent p (n + 1) ι η χ →
        (∃ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an) ∧
        ∀ L_an : ℂ → ℂ, ContinuesTwistedCurveL W χ L_an →
          evalDiscHom (wildGen_eval_norm_lt_one p n ι χ) F =
            (α⁻¹) ^ (n + 1 + sprungCExp p) *
              ι ((((p ^ (sprungCExp p + (n + 1)) : ℕ) : ℂ) /
                gaussSum χ⁻¹ ZMod.stdAddChar) * (L_an 1 / Ω))

/-- Intrinsic classical specification of the pair `(L_α, L_β)` of supersingular `p`-adic
`L`-functions attached to the two Frobenius roots `(α, β)`. -/
def IsClassicalSupersingularLPair (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p]) (Ω : ℂ) (α β : ℂ_[p])
    (L : OpenUnitDiscSeries ℂ_[p] × OpenUnitDiscSeries ℂ_[p]) : Prop :=
  IsClassicalSupersingularLFunction W p η ι Ω α L.1 ∧
    IsClassicalSupersingularLFunction W p η ι Ω β L.2

/-- Intrinsic uniqueness (`0 sorry`) of any single classical supersingular `p`-adic `L`-function
`F` attached to `(W, p, η, ι, Ω, α)`. -/
theorem isClassicalSupersingularLFunction_unique
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    {η : TameDelta p →* ℤ_[p]ˣ} {ι : ℂ →+* ℂ_[p]} {Ω : ℂ} {α : ℂ_[p]}
    {F₁ F₂ : OpenUnitDiscSeries ℂ_[p]}
    (h₁ : IsClassicalSupersingularLFunction W p η ι Ω α F₁)
    (h₂ : IsClassicalSupersingularLFunction W p η ι Ω α F₂) :
    F₁ = F₂ := by
  have hp : p.Prime := Fact.out
  have hsub_zero : F₁ - F₂ = 0 := by
    refine amice_velu_little_o_log_unique ι (h₁.1.sub h₂.1) fun m z hz ↦ ?_
    let q := p ^ (m + 1)
    have hq_pos : 0 < q := pow_pos hp.pos (m + 1)
    let _ : NeZero q := ⟨hq_pos.ne'⟩
    have hprim_z : IsPrimitiveRoot (1 + z) q := mem_primRootSet_isPrimitiveRoot ι hz
    have hprim_std : IsPrimitiveRoot (ι (ZMod.stdAddChar (1 : ZMod q))) q :=
      (FrickeInterpolation.root_char (1 : ZMod q) isUnit_one).map_of_injective ι.injective
    obtain ⟨k, _, hk_eq⟩ := hprim_std.eq_pow_of_pow_eq_one hprim_z.pow_eq_one
    have hcop : k.Coprime q :=
      (hprim_std.pow_iff_coprime hq_pos k).mp (hk_eq.symm ▸ hprim_z)
    let v : ZMod q := (k : ZMod q)
    have hv_unit : IsUnit v := (ZMod.isUnit_iff_coprime k q).mpr hcop
    have hv_char : ι (ZMod.stdAddChar v) - 1 = z := by
      have hnsmul : v = k • (1 : ZMod q) := by simp [v]
      rw [hnsmul, AddChar.map_nsmul_eq_pow, map_pow, hk_eq]
      ring
    obtain ⟨χ, hmatch⟩ := GaussTwists.exists_match_tame p (m + 1) (tameComplexLift ι η) v
    have hχ_prim : χ.IsPrimitive := hmatch.primitive hv_unit
    have hχ_tame : HasTameComponent p (m + 1) ι η χ :=
      (hasTameComponent_iff_eq_tameComplexLift ι η χ).mpr hmatch.1
    obtain ⟨⟨L_an, hL_an⟩, hev₁⟩ := h₁.2 m χ hχ_prim hχ_tame
    have hev₂ := (h₂.2 m χ hχ_prim hχ_tame).2 L_an hL_an
    have hpt_eq :
        ι (χ ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + (m + 1))))) - 1 = z := by
      rw [hmatch.2, hv_char]
    have heval_congr : ∀ G : OpenUnitDiscSeries ℂ_[p],
        evalDiscHom (mem_primRootSet_norm_lt_one ι hz) G =
          evalDiscHom (wildGen_eval_norm_lt_one p m ι χ) G := by
      intro G
      change (∑' j : ℕ, coeff j G.1 * z ^ j) =
        ∑' j : ℕ, coeff j G.1 * (ι (χ _) - 1) ^ j
      rw [hpt_eq]
    rw [map_sub, heval_congr F₁, heval_congr F₂, hev₁ L_an hL_an, hev₂, sub_self]
  exact sub_eq_zero.mp hsub_zero

/-- Existence and distinctness (`0 sorry`) of the two Frobenius roots `α ≠ β` in `ℂ_[p]` for any
rational elliptic curve `W` with good reduction at `p` (since `a_p(W)^2 < 4 p`). -/
theorem exists_supersingular_frobenius_roots (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (hgood : HasGoodReductionAt W p) :
    (∃ α β : ℂ_[p],
      α + β = (apTrace W p : ℂ_[p]) ∧ α * β = (p : ℂ_[p]) ∧ α ≠ β) ∧
    ∀ α β : ℂ_[p],
      α + β = (apTrace W p : ℂ_[p]) → α * β = (p : ℂ_[p]) → α ≠ β := by
  have hlt : (apTrace W p) ^ 2 < 4 * (p : ℤ) := apTrace_sq_lt_four_mul_prime W p hgood
  have hdisc_ne : ((apTrace W p : ℂ_[p]) ^ 2 - 4 * (p : ℂ_[p])) ≠ 0 := by
    intro h0
    have hcast : (((apTrace W p) ^ 2 - 4 * (p : ℤ) : ℤ) : ℂ_[p]) = 0 := by
      push_cast; exact h0
    have hz : (apTrace W p) ^ 2 - 4 * (p : ℤ) = 0 := Int.cast_eq_zero.mp hcast
    omega
  have hall_ne : ∀ α β : ℂ_[p],
      α + β = (apTrace W p : ℂ_[p]) → α * β = (p : ℂ_[p]) → α ≠ β := by
    intro α β hsum hprod hEq
    apply hdisc_ne
    rw [← hsum, ← hprod, hEq]
    ring
  obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare ((apTrace W p : ℂ_[p]) ^ 2 - 4 * (p : ℂ_[p]))
  have h2_ne : (2 : ℂ_[p]) ≠ 0 := two_ne_zero
  let α : ℂ_[p] := ((apTrace W p : ℂ_[p]) + δ) / 2
  let β : ℂ_[p] := ((apTrace W p : ℂ_[p]) - δ) / 2
  have hsum : α + β = (apTrace W p : ℂ_[p]) := by
    dsimp [α, β]; field_simp [h2_ne]; ring
  have hprod : α * β = (p : ℂ_[p]) := by
    dsimp [α, β]
    have hsq : δ * δ = (apTrace W p : ℂ_[p]) ^ 2 - 4 * (p : ℂ_[p]) := hδ.symm
    field_simp [h2_ne]
    linear_combination -hsq
  exact ⟨⟨α, β, hsum, hprod, hall_ne α β hsum hprod⟩, hall_ne⟩

private lemma toMero_boundedPair_mem {p : ℕ} [Fact p.Prime] {V : CuspSigned.SeriesPair p}
    (hB : CuspSigned.Bounded V) :
    toMero (boundedPairFirstDisc hB) ∈ BoundedMeromorphicField ℂ_[p] ∧
    toMero (boundedPairSecondDisc hB) ∈ BoundedMeromorphicField ℂ_[p] := by
  constructor
  · rw [mem_boundedMeromorphicField_iff]
    exact ⟨⟨V.1, let ⟨M, hM⟩ := hB; ⟨M, fun n ↦ (hM n).1⟩⟩, 1, one_ne_zero, by simp [boundedPairFirstDisc, boundedToMeroAlgHom]⟩
  · rw [mem_boundedMeromorphicField_iff]
    exact ⟨⟨V.2, let ⟨M, hM⟩ := hB; ⟨M, fun n ↦ (hM n).2⟩⟩, 1, one_ne_zero, by simp [boundedPairSecondDisc, boundedToMeroAlgHom]⟩

private lemma toMero_boundedPair_ne_zero {p : ℕ} [Fact p.Prime] {V : CuspSigned.SeriesPair p}
    (hB : CuspSigned.Bounded V) (hV1 : V.1 ≠ 0) (hV2 : V.2 ≠ 0) :
    toMero (boundedPairFirstDisc hB) ≠ 0 ∧ toMero (boundedPairSecondDisc hB) ≠ 0 := by
  constructor
  · refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
    exact hV1 (congrArg Subtype.val h0)
  · refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
    exact hV2 (congrArg Subtype.val h0)

private lemma sprungRightMatrix_isUnit_det {p : ℕ} [Fact p.Prime] (a : ℤ)
    {α β : ℂ_[p]} (hprod : α * β = (p : ℂ_[p])) (hdiff : α ≠ β) :
    IsUnit (((sprungYtilde ℂ_[p] a) *
      (sprungConstMatrixInv ℂ_[p] p a) ^ sprungCExp p *
      !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]).det) := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hα_ne : α ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, mul_zero])
  rw [isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_mul, Matrix.det_pow]
  have hdetY : (sprungYtilde ℂ_[p] a).det = 1 := by
    simp [sprungYtilde, Matrix.det_fin_two]
  have hdetC : (sprungConstMatrixInv ℂ_[p] p a).det = (p : ℂ_[p])⁻¹ := by
    simp [sprungConstMatrixInv, Matrix.det_fin_two]
  have hdetE : (!![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]).det ≠ 0 := by
    have hd : (!![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]).det = -β⁻¹ + α⁻¹ := by
      simp [Matrix.det_fin_two]
    rw [hd]
    intro h0
    have hinv_eq : α⁻¹ = β⁻¹ := by linear_combination h0
    exact hdiff (inv_injective hinv_eq)
  rw [hdetY, one_mul, hdetC]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp_ne)) hdetE

private lemma adjoinSet_vecMul_invertible_const {p : ℕ} [Fact p.Prime]
    (u : Fin 2 → MeromorphicDiscField ℂ_[p])
    (M : Matrix (Fin 2) (Fin 2) ℂ_[p]) (hM : IsUnit M.det)
    (T : Set (MeromorphicDiscField ℂ_[p])) :
    (BoundedMeromorphicField ℂ_[p]).adjoinSet
        ({(u ᵥ* M.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 0,
          (u ᵥ* M.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 1} ∪ T) =
      (BoundedMeromorphicField ℂ_[p]).adjoinSet ({u 0, u 1} ∪ T) := by
  let B := BoundedMeromorphicField ℂ_[p]
  let ιK := algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p])
  let l := u ᵥ* M.map ιK
  have hscalar_mem : ∀ c : ℂ_[p], ιK c ∈ B := fun c ↦ B.algebraMap_mem c
  have hu_recover : u = l ᵥ* (M⁻¹).map ιK := by
    dsimp [l]
    rw [Matrix.vecMul_vecMul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← map_mul, Matrix.mul_nonsing_inv M hM, map_one, Matrix.vecMul_one]
  have hlin_mem : ∀ (w : Fin 2 → MeromorphicDiscField ℂ_[p])
      (N : Matrix (Fin 2) (Fin 2) ℂ_[p])
      (E : IntermediateField ℂ_[p] (MeromorphicDiscField ℂ_[p])),
      B ≤ E → w 0 ∈ E → w 1 ∈ E →
      (w ᵥ* N.map ιK) 0 ∈ E ∧ (w ᵥ* N.map ιK) 1 ∈ E := by
    intro w N E hBE hw0 hw1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
    exact ⟨add_mem (mul_mem hw0 (hBE (hscalar_mem _))) (mul_mem hw1 (hBE (hscalar_mem _))),
      add_mem (mul_mem hw0 (hBE (hscalar_mem _))) (mul_mem hw1 (hBE (hscalar_mem _)))⟩
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    have hu0 : u 0 ∈ B.adjoinSet ({u 0, u 1} ∪ T) :=
      IntermediateField.subset_adjoinSet B _ (by simp)
    have hu1 : u 1 ∈ B.adjoinSet ({u 0, u 1} ∪ T) :=
      IntermediateField.subset_adjoinSet B _ (by simp)
    obtain ⟨hl0, hl1⟩ := hlin_mem u M _ (IntermediateField.le_adjoinSet B _) hu0 hu1
    intro x hx
    rcases hx with (rfl | rfl) | hxT
    · exact hl0
    · exact hl1
    · exact IntermediateField.subset_adjoinSet B _ (Or.inr hxT)
  · rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    have hl0 : l 0 ∈ B.adjoinSet ({l 0, l 1} ∪ T) :=
      IntermediateField.subset_adjoinSet B _ (by simp)
    have hl1 : l 1 ∈ B.adjoinSet ({l 0, l 1} ∪ T) :=
      IntermediateField.subset_adjoinSet B _ (by simp)
    obtain ⟨hu0, hu1⟩ := hlin_mem l M⁻¹ _ (IntermediateField.le_adjoinSet B _) hl0 hl1
    rw [← hu_recover] at hu0 hu1
    intro x hx
    rcases hx with (rfl | rfl) | hxT
    · exact hu0
    · exact hu1
    · exact IntermediateField.subset_adjoinSet B _ (Or.inr hxT)

private lemma range_pair_eq {α : Type*} (a b : α) :
    Set.range ![a, b] = {a, b} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl h0.symm) (fun h1 ↦ Or.inr h1.symm),
    fun h ↦ h.elim (fun h0 ↦ Or.inl h0.symm) (fun h1 ↦ Or.inr h1.symm)⟩

private lemma range_quad_eq_union {α : Type*} (a b c d : α) :
    Set.range ![a, b, c, d] = ({a, b} : Set α) ∪ {c, d} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (h0 | h1 | h2 | h3)
    · exact Or.inl (Or.inl h0.symm)
    · exact Or.inl (Or.inr h1.symm)
    · exact Or.inr (Or.inl h2.symm)
    · exact Or.inr (Or.inr h3.symm)
  · rintro ((h0 | h1) | (h2 | h3))
    · exact Or.inl h0.symm
    · exact Or.inr (Or.inl h1.symm)
    · exact Or.inr (Or.inr (Or.inl h2.symm))
    · exact Or.inr (Or.inr (Or.inr h3.symm))

private lemma singleCurve_nonzeroTrace_algebraicIndependent
    {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹)
    (hp23 : p = 2 ∨ p = 3)
    {a : ℤ} (ha_pm : a = (p : ℤ) ∨ a = -(p : ℤ)) (ha : (p : ℤ) ∣ a)
    {v₀ v₁ l₀ l₁ : MeromorphicDiscField ℂ_[p]}
    (hv₀_mem : v₀ ∈ BoundedMeromorphicField ℂ_[p])
    (hv₁_mem : v₁ ∈ BoundedMeromorphicField ℂ_[p])
    (hv₀_ne : v₀ ≠ 0)
    (M_const : Matrix (Fin 2) (Fin 2) ℂ_[p]) (hM_unit : IsUnit M_const.det)
    (hl_eq : ![l₀, l₁] =
      (![v₀, v₁] ᵥ* (normLogMatrix ℂ_[p] p a hp hp_norm ha).map toMero) ᵥ*
        M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) :
    AlgebraicIndependent (BoundedMeromorphicField ℂ_[p])
      ![l₀, l₁, toMero (padicLogDisc ℂ_[p] hp hp_norm)] := by
  let B := BoundedMeromorphicField ℂ_[p]
  let S_norm := normLogMatrix ℂ_[p] p a hp hp_norm ha
  let u : Fin 2 → MeromorphicDiscField ℂ_[p] := ![v₀, v₁] ᵥ* S_norm.map toMero
  let logM := toMero (padicLogDisc ℂ_[p] hp hp_norm)
  have hai4 := normLogMatrix_entries_algebraicIndependent hp23 ha_pm ha
  have hdeg4 : B.relDegree (B.adjoinSet (Set.range (normLogEntries p a ha))) = 4 := by
    rw [IntermediateField.relDegree_adjoinSet_of_ai hai4]; simp
  let S₀₀ := toMero (S_norm 0 0)
  let S₀₁ := toMero (S_norm 0 1)
  let S₁₀ := toMero (S_norm 1 0)
  let S₁₁ := toMero (S_norm 1 1)
  have hne0 : normLogEntries p a ha 0 = S₀₀ := by simp [normLogEntries, S₀₀, S_norm]
  have hne1 : normLogEntries p a ha 1 = S₀₁ := by simp [normLogEntries, S₀₁, S_norm]
  have hne2 : normLogEntries p a ha 2 = S₁₀ := by simp [normLogEntries, S₁₀, S_norm]
  have hne3 : normLogEntries p a ha 3 = S₁₁ := by simp [normLogEntries, S₁₁, S_norm]
  have hu0_def : u 0 = v₀ * S₀₀ + v₁ * S₁₀ := by
    simp [u, S₀₀, S₁₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hu1_def : u 1 = v₀ * S₀₁ + v₁ * S₁₁ := by
    simp [u, S₀₁, S₁₁, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hu0_ne : u 0 ≠ 0 := by
    intro hu0_zero
    let P_lin : MvPolynomial (Fin 4) B :=
      MvPolynomial.C (⟨v₀, hv₀_mem⟩ : B) * MvPolynomial.X 0 +
        MvPolynomial.C (⟨v₁, hv₁_mem⟩ : B) * MvPolynomial.X 2
    have hP_eval : MvPolynomial.aeval (normLogEntries p a ha) P_lin = 0 := by
      dsimp [P_lin]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hne0, hne2]
      change v₀ * S₀₀ + v₁ * S₁₀ = 0
      rw [← hu0_def, hu0_zero]
    have hP0 : P_lin = 0 := (algebraicIndependent_iff.mp hai4) P_lin hP_eval
    have hcoeff := congrArg (MvPolynomial.eval ![(1 : B), 0, 0, 0]) hP0
    dsimp [P_lin] at hcoeff
    have hX0 : (![(1 : B), 0, 0, 0] : Fin 4 → B) 0 = 1 := rfl
    have hX2 : (![(1 : B), 0, 0, 0] : Fin 4 → B) 2 = 0 := rfl
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      hX0, hX2, mul_one, mul_zero, add_zero, map_zero] at hcoeff
    exact hv₀_ne (congrArg Subtype.val hcoeff)
  have hX_ne : toMero (discX ℂ_[p]) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
    have hc := congrArg (fun q : OpenUnitDiscSeries ℂ_[p] ↦ coeff 1 (q : ℂ_[p]⟦X⟧)) h0
    change coeff 1 (X : ℂ_[p]⟦X⟧) = 0 at hc
    simp at hc
  have hX_mem : toMero (discX ℂ_[p]) ∈ B := toMero_discX_mem_bounded ℂ_[p]
  have hdet_log : toMero (discX ℂ_[p]) * (S₀₀ * S₁₁ - S₀₁ * S₁₀) = logM := by
    have hd := congrArg (toMero (K := ℂ_[p]))
      (discX_mul_det_normLogMatrix_eq_padicLogDisc (K := ℂ_[p]) hp hp_norm ha)
    simpa [S_norm, S₀₀, S₀₁, S₁₀, S₁₁, logM, Matrix.det_fin_two, map_mul, map_sub] using hd
  have hS11_eq : S₁₁ = (u 0)⁻¹ * (u 1 * S₁₀ + v₀ * (toMero (discX ℂ_[p]))⁻¹ * logM) := by
    apply mul_left_cancel₀ hu0_ne
    have hX_inv : (toMero (discX ℂ_[p]))⁻¹ * toMero (discX ℂ_[p]) = 1 := inv_mul_cancel₀ hX_ne
    rw [← mul_assoc, mul_inv_cancel₀ hu0_ne, one_mul, ← hdet_log]
    calc u 0 * S₁₁
        = u 1 * S₁₀ + v₀ * (1 * (S₀₀ * S₁₁ - S₀₁ * S₁₀)) := by rw [hu0_def, hu1_def]; ring
      _ = u 1 * S₁₀ + v₀ * (toMero (discX ℂ_[p]))⁻¹ *
            (toMero (discX ℂ_[p]) * (S₀₀ * S₁₁ - S₀₁ * S₁₀)) := by
          rw [← hX_inv]; ring
  let f4 : Fin 4 → MeromorphicDiscField ℂ_[p] := ![l₀, l₁, logM, S₁₀]
  have hl0_eq : l₀ = (u ᵥ* M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 0 := by
    simpa [u, S_norm] using congrFun hl_eq 0
  have hl1_eq : l₁ = (u ᵥ* M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 1 := by
    simpa [u, S_norm] using congrFun hl_eq 1
  have hrange_eq :
      B.adjoinSet (Set.range f4) = B.adjoinSet ({u 0, u 1} ∪ {logM, S₁₀}) := by
    rw [range_quad_eq_union l₀ l₁ logM S₁₀, hl0_eq, hl1_eq]
    exact adjoinSet_vecMul_invertible_const u M_const hM_unit {logM, S₁₀}
  have hle4 : B.adjoinSet (Set.range (normLogEntries p a ha)) ≤ B.adjoinSet (Set.range f4) := by
    rw [hrange_eq, IntermediateField.adjoinSet_le_iff]
    let E4 := B.adjoinSet ({u 0, u 1} ∪ {logM, S₁₀})
    have hBE4 : B ≤ E4 := IntermediateField.le_adjoinSet B _
    have hu0_E : u 0 ∈ E4 := IntermediateField.subset_adjoinSet B _ (Or.inl (Or.inl rfl))
    have hu1_E : u 1 ∈ E4 := IntermediateField.subset_adjoinSet B _ (Or.inl (Or.inr rfl))
    have hlog_E : logM ∈ E4 := IntermediateField.subset_adjoinSet B _ (Or.inr (Or.inl rfl))
    have hS10_E : S₁₀ ∈ E4 := IntermediateField.subset_adjoinSet B _ (Or.inr (Or.inr rfl))
    have hS11_E : S₁₁ ∈ E4 := by
      rw [hS11_eq]
      exact mul_mem (inv_mem hu0_E) (add_mem (mul_mem hu1_E hS10_E)
        (mul_mem (mul_mem (hBE4 hv₀_mem) (inv_mem (hBE4 hX_mem))) hlog_E))
    have hS00_E : S₀₀ ∈ E4 := by
      have h1 : S₀₀ = v₀⁻¹ * (u 0 - v₁ * S₁₀) := by
        rw [hu0_def]
        have hsub : v₀ * S₀₀ + v₁ * S₁₀ - v₁ * S₁₀ = v₀ * S₀₀ := by ring
        rw [hsub, inv_mul_cancel_left₀ hv₀_ne]
      rw [h1]
      exact mul_mem (inv_mem (hBE4 hv₀_mem)) (sub_mem hu0_E (mul_mem (hBE4 hv₁_mem) hS10_E))
    have hS01_E : S₀₁ ∈ E4 := by
      have h1 : S₀₁ = v₀⁻¹ * (u 1 - v₁ * S₁₁) := by
        rw [hu1_def]
        have hsub : v₀ * S₀₁ + v₁ * S₁₁ - v₁ * S₁₁ = v₀ * S₀₁ := by ring
        rw [hsub, inv_mul_cancel_left₀ hv₀_ne]
      rw [h1]
      exact mul_mem (inv_mem (hBE4 hv₀_mem)) (sub_mem hu1_E (mul_mem (hBE4 hv₁_mem) hS11_E))
    refine ⟨hBE4, ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change normLogEntries p a ha 0 ∈ E4; rw [hne0]; exact hS00_E
    · change normLogEntries p a ha 1 ∈ E4; rw [hne1]; exact hS01_E
    · change normLogEntries p a ha 2 ∈ E4; rw [hne2]; exact hS10_E
    · change normLogEntries p a ha 3 ∈ E4; rw [hne3]; exact hS11_E
  have hai_f4 : AlgebraicIndependent B f4 := by
    refine IntermediateField.ai_of_le_relDegree ?_
    calc #(Fin 4) = 4 := by simp
      _ = B.relDegree (B.adjoinSet (Set.range (normLogEntries p a ha))) := hdeg4.symm
      _ ≤ B.relDegree (B.adjoinSet (Set.range f4)) := IntermediateField.relDegree_mono hle4
  have hcomp3 : f4 ∘ Fin.castSucc = ![l₀, l₁, logM] := by
    ext i; fin_cases i <;> rfl
  rw [← hcomp3]
  exact hai_f4.comp Fin.castSucc (Fin.castSucc_injective 3)

private lemma singleCurve_zeroTrace_adjoinSet_eq
    {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹)
    {a : ℤ} (hA0 : a = 0) (ha : (p : ℤ) ∣ a)
    {v₀ v₁ l₀ l₁ : MeromorphicDiscField ℂ_[p]}
    (hv₀_mem : v₀ ∈ BoundedMeromorphicField ℂ_[p])
    (hv₁_mem : v₁ ∈ BoundedMeromorphicField ℂ_[p])
    (hv₀_ne : v₀ ≠ 0) (hv₁_ne : v₁ ≠ 0)
    (M_const : Matrix (Fin 2) (Fin 2) ℂ_[p]) (hM_unit : IsUnit M_const.det)
    (hl_eq : ![l₀, l₁] =
      (![v₀, v₁] ᵥ* (normLogMatrix ℂ_[p] p a hp hp_norm ha).map toMero) ᵥ*
        M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) :
    (BoundedMeromorphicField ℂ_[p]).adjoinSet {l₀, l₁} =
      (BoundedMeromorphicField ℂ_[p]).adjoinSet
        {toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
          toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)} := by
  let B := BoundedMeromorphicField ℂ_[p]
  let s₁ := toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm)
  let s₂ := toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)
  let S_norm := normLogMatrix ℂ_[p] p a hp hp_norm ha
  let u : Fin 2 → MeromorphicDiscField ℂ_[p] := ![v₀, v₁] ᵥ* S_norm.map toMero
  have hS0 : S_norm = !![pollackPlusHalfLog ℂ_[p] p hp hp_norm, 0;
      0, pollackMinusHalfLog ℂ_[p] p hp hp_norm] := by
    dsimp [S_norm]
    subst hA0
    exact normLogMatrix_zero_trace hp hp_norm
  have hu0_eq : u 0 = v₀ * s₁ := by
    simp [u, hS0, s₁, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hu1_eq : u 1 = v₁ * s₂ := by
    simp [u, hS0, s₂, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hl0_eq : l₀ = (u ᵥ* M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 0 := by
    simpa [u, S_norm] using congrFun hl_eq 0
  have hl1_eq : l₁ = (u ᵥ* M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]))) 1 := by
    simpa [u, S_norm] using congrFun hl_eq 1
  have hstep1 : B.adjoinSet {l₀, l₁} = B.adjoinSet {u 0, u 1} := by
    have h1 := adjoinSet_vecMul_invertible_const u M_const hM_unit ∅
    rw [← hl0_eq, ← hl1_eq] at h1
    simpa using h1
  rw [hstep1]
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    intro x hx
    rcases hx with rfl | hx1
    · rw [hu0_eq]
      exact mul_mem (IntermediateField.le_adjoinSet B _ hv₀_mem)
        (IntermediateField.subset_adjoinSet B _ (Or.inl rfl))
    · rw [Set.mem_singleton_iff.mp hx1, hu1_eq]
      exact mul_mem (IntermediateField.le_adjoinSet B _ hv₁_mem)
        (IntermediateField.subset_adjoinSet B _ (Or.inr rfl))
  · rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    intro x hx
    rcases hx with rfl | hx1
    · have hs1 : s₁ = v₀⁻¹ * u 0 := by rw [hu0_eq, inv_mul_cancel_left₀ hv₀_ne]
      change s₁ ∈ B.adjoinSet {u 0, u 1}
      rw [hs1]
      exact mul_mem (inv_mem (IntermediateField.le_adjoinSet B _ hv₀_mem))
        (IntermediateField.subset_adjoinSet B _ (Or.inl rfl))
    · rw [Set.mem_singleton_iff.mp hx1]
      have hs2 : s₂ = v₁⁻¹ * u 1 := by rw [hu1_eq, inv_mul_cancel_left₀ hv₁_ne]
      change s₂ ∈ B.adjoinSet {u 0, u 1}
      rw [hs2]
      exact mul_mem (inv_mem (IntermediateField.le_adjoinSet B _ hv₁_mem))
        (IntermediateField.subset_adjoinSet B _ (Or.inr rfl))

/-- **Single-Curve Classical Supersingular `p`-Adic `L`-Pair Existence, Uniqueness, and Algebraic
Independence over `ℬ_p` and `ℬ_p(log_p(1 + X))`**:
for every prime `p`, every modular rational elliptic curve `W / ℚ` with good supersingular
reduction at `p`, every tame character `η : TameDelta p →* ℤ_[p]ˣ`, every embedding
`ι : ℂ →+* ℂ_[p]`, every nonzero period `Ω ∈ ℂ` (`Ω ≠ 0`), and the two Frobenius roots `α, β ∈ ℂ_[p]`
(`α + β = apTrace W p`, `α * β = p`), there exists a unique open-disc analytic pair `L = (L_α, L_β)`
satisfying `IsClassicalSupersingularLPair W p η ι Ω α β L`; moreover:
1. `(toMero L.1, toMero L.2)` are algebraically independent over `BoundedMeromorphicField ℂ_[p]`;
2. when `apTrace W p ≠ 0`, `(toMero L.1, toMero L.2, toMero (padicLogDisc ℂ_[p] ...))` are
   algebraically independent over `BoundedMeromorphicField ℂ_[p]` (so `(L_α, L_β)` remain
   algebraically independent over `ℬ_p(log_p(1 + X))`);
3. when `apTrace W p = 0`, `ℬ_p(log_p(1 + X))(L_α, L_β)` has exact transcendence degree `1` over
   `ℬ_p(log_p(1 + X))`. -/
theorem single_curve_classical_supersingular_transcendence
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (hss : HasGoodSupersingularReductionAt W p)
    (hmod : HasModularFormAwayFrom W p)
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p])
    {Ω : ℂ} (hΩ : Ω ≠ 0)
    {α β : ℂ_[p]} (hsum : α + β = (apTrace W p : ℂ_[p])) (hprod : α * β = (p : ℂ_[p])) :
    ∃ L : OpenUnitDiscSeries ℂ_[p] × OpenUnitDiscSeries ℂ_[p],
      IsClassicalSupersingularLPair W p η ι Ω α β L ∧
      (∀ L', IsClassicalSupersingularLPair W p η ι Ω α β L' → L' = L) ∧
      AlgebraicIndependent (BoundedMeromorphicField ℂ_[p]) ![toMero L.1, toMero L.2] ∧
      (apTrace W p ≠ 0 →
        AlgebraicIndependent (BoundedMeromorphicField ℂ_[p])
          ![toMero L.1, toMero L.2,
            toMero (padicLogDisc ℂ_[p] (Fact.out : p.Prime) (padicComplex_norm_p p))]) ∧
      (apTrace W p = 0 →
        let Blog := (BoundedMeromorphicField ℂ_[p]).adjoinSet
          {toMero (padicLogDisc ℂ_[p] (Fact.out : p.Prime) (padicComplex_norm_p p))}
        Blog.relDegree (Blog.adjoinSet {toMero L.1, toMero L.2}) = 1) := by
  let hp : p.Prime := Fact.out
  let hp_norm := padicComplex_norm_p p
  have hdiff : α ≠ β := (exists_supersingular_frobenius_roots W p hss.1).2 α β hsum hprod
  obtain ⟨V, hB, hV1, hV2, hinterp⟩ :=
    general_central_interpolation hss hmod η ι hΩ hsum hprod hdiff
  let S_log := sprungLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 α β
  let L_vec : Fin 2 → OpenUnitDiscSeries ℂ_[p] :=
    ![boundedPairFirstDisc hB, boundedPairSecondDisc hB] ᵥ* S_log
  let L : OpenUnitDiscSeries ℂ_[p] × OpenUnitDiscSeries ℂ_[p] := (L_vec 0, L_vec 1)
  have hLPair : IsClassicalSupersingularLPair W p η ι Ω α β L := by
    have hvec_eval : ∀ (n : ℕ)
        (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))),
        let hs := wildGen_eval_norm_lt_one p n ι χ
        ![evalDiscHom hs L.1, evalDiscHom hs L.2] =
          ![evalDiscHom hs (boundedPairFirstDisc hB),
              evalDiscHom hs (boundedPairSecondDisc hB)] ᵥ*
            S_log.map (evalDiscHom hs) := by
      intro n χ hs
      ext j
      fin_cases j <;>
        simp [L, L_vec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    constructor
    · refine ⟨isLittleOLogGrowth_bounded_vecMul_sprungLogMatrix p hss.2 hB α β 0,
        fun n χ hχ htame ↦ ?_⟩
      obtain ⟨hex, hall⟩ := hinterp n χ hχ htame
      refine ⟨hex, fun L_an hL_an ↦ ?_⟩
      simpa using congrFun ((hvec_eval n χ).trans (hall L_an hL_an)) 0
    · refine ⟨isLittleOLogGrowth_bounded_vecMul_sprungLogMatrix p hss.2 hB α β 1,
        fun n χ hχ htame ↦ ?_⟩
      obtain ⟨hex, hall⟩ := hinterp n χ hχ htame
      refine ⟨hex, fun L_an hL_an ↦ ?_⟩
      simpa using congrFun ((hvec_eval n χ).trans (hall L_an hL_an)) 1
  have hL_uniq : ∀ L', IsClassicalSupersingularLPair W p η ι Ω α β L' → L' = L := by
    intro L' hL'
    exact Prod.ext (isClassicalSupersingularLFunction_unique hL'.1 hLPair.1)
      (isClassicalSupersingularLFunction_unique hL'.2 hLPair.2)
  obtain ⟨hv₀_mem, hv₁_mem⟩ := toMero_boundedPair_mem hB
  obtain ⟨hv₀_ne, hv₁_ne⟩ := toMero_boundedPair_ne_zero hB hV1 hV2
  let M_const : Matrix (Fin 2) (Fin 2) ℂ_[p] :=
    (sprungYtilde ℂ_[p] (apTrace W p)) *
      (sprungConstMatrixInv ℂ_[p] p (apTrace W p)) ^ sprungCExp p *
      !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]
  have hM_unit : IsUnit M_const.det :=
    sprungRightMatrix_isUnit_det (apTrace W p) hprod hdiff
  have hl_eq :
      ![toMero L.1, toMero L.2] =
        (![toMero (boundedPairFirstDisc hB), toMero (boundedPairSecondDisc hB)] ᵥ*
          (normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2).map toMero) ᵥ*
          M_const.map (algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p])) := by
    have htoMero_C : ∀ c : ℂ_[p],
        toMero (discC c) = algebraMap ℂ_[p] (MeromorphicDiscField ℂ_[p]) c := fun c ↦
      (IsScalarTower.algebraMap_apply ℂ_[p] (OpenUnitDiscSeries ℂ_[p])
        (MeromorphicDiscField ℂ_[p]) c).symm
    ext j
    fin_cases j <;>
      simp [L, L_vec, S_log, sprungLogMatrix, M_const,
        Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, htoMero_C] <;>
      ring
  have hcase_nz : apTrace W p ≠ 0 →
      AlgebraicIndependent (BoundedMeromorphicField ℂ_[p])
        ![toMero L.1, toMero L.2, toMero (padicLogDisc ℂ_[p] hp hp_norm)] := by
    intro hA_ne
    have hclass := nonzero_supersingular_trace_classification W p hss hA_ne
    have hp23 : p = 2 ∨ p = 3 := by
      rcases hclass with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have ha_pm : apTrace W p = (p : ℤ) ∨ apTrace W p = -(p : ℤ) := by
      rcases hclass with ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · exact h2
      · exact h3
    exact singleCurve_nonzeroTrace_algebraicIndependent hp hp_norm hp23 ha_pm hss.2
      hv₀_mem hv₁_mem hv₀_ne M_const hM_unit hl_eq
  have hcase_zero_adjoin : apTrace W p = 0 →
      (BoundedMeromorphicField ℂ_[p]).adjoinSet {toMero L.1, toMero L.2} =
        (BoundedMeromorphicField ℂ_[p]).adjoinSet
          {toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
            toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)} :=
    fun hA0 ↦ singleCurve_zeroTrace_adjoinSet_eq hp hp_norm hA0 hss.2
      hv₀_mem hv₁_mem hv₀_ne hv₁_ne M_const hM_unit hl_eq
  have hai_pair : AlgebraicIndependent (BoundedMeromorphicField ℂ_[p]) ![toMero L.1, toMero L.2] := by
    by_cases hA : apTrace W p = 0
    · refine IntermediateField.ai_of_le_relDegree ?_
      rw [range_pair_eq (toMero L.1) (toMero L.2), hcase_zero_adjoin hA,
        relDegree_pollackHalfLogs_eq_two p]
      simp
    · have hcomp2 :
          ![toMero L.1, toMero L.2, toMero (padicLogDisc ℂ_[p] hp hp_norm)] ∘ Fin.castSucc =
            ![toMero L.1, toMero L.2] := by
        ext i; fin_cases i <;> rfl
      rw [← hcomp2]
      exact (hcase_nz hA).comp Fin.castSucc (Fin.castSucc_injective 2)
  have hcase_zero_deg : apTrace W p = 0 →
      let Blog := (BoundedMeromorphicField ℂ_[p]).adjoinSet
        {toMero (padicLogDisc ℂ_[p] hp hp_norm)}
      Blog.relDegree (Blog.adjoinSet {toMero L.1, toMero L.2}) = 1 := by
    intro hA0 Blog
    let B := BoundedMeromorphicField ℂ_[p]
    let s₁ := toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm)
    let s₂ := toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)
    have hB_eq := hcase_zero_adjoin hA0
    have hBlog_adjoin_eq : Blog.adjoinSet {toMero L.1, toMero L.2} = Blog.adjoinSet {s₁, s₂} := by
      have hB_le_Blog : B ≤ Blog := IntermediateField.le_adjoinSet B _
      refine le_antisymm ?_ ?_
      · rw [IntermediateField.adjoinSet_le_iff]
        refine ⟨IntermediateField.le_adjoinSet Blog _, ?_⟩
        have hsub : {toMero L.1, toMero L.2} ⊆ (B.adjoinSet {s₁, s₂} : Set _) :=
          hB_eq ▸ IntermediateField.subset_adjoinSet B _
        have hfield_le : B.adjoinSet {s₁, s₂} ≤ Blog.adjoinSet {s₁, s₂} := by
          rw [IntermediateField.adjoinSet_le_iff]
          exact ⟨hB_le_Blog.trans (IntermediateField.le_adjoinSet Blog _),
            IntermediateField.subset_adjoinSet Blog _⟩
        exact hsub.trans hfield_le
      · rw [IntermediateField.adjoinSet_le_iff]
        refine ⟨IntermediateField.le_adjoinSet Blog _, ?_⟩
        have hsub : {s₁, s₂} ⊆ (B.adjoinSet {toMero L.1, toMero L.2} : Set _) :=
          hB_eq.symm ▸ IntermediateField.subset_adjoinSet B _
        have hfield_le : B.adjoinSet {toMero L.1, toMero L.2} ≤
            Blog.adjoinSet {toMero L.1, toMero L.2} := by
          rw [IntermediateField.adjoinSet_le_iff]
          exact ⟨hB_le_Blog.trans (IntermediateField.le_adjoinSet Blog _),
            IntermediateField.subset_adjoinSet Blog _⟩
        exact hsub.trans hfield_le
    rw [hBlog_adjoin_eq]
    exact relDegree_pollackHalfLogs_over_padicLog_eq_one p
  exact ⟨L, hLPair, hL_uniq, hai_pair, hcase_nz, hcase_zero_deg⟩

/-- The set of all classical supersingular elliptic `p`-adic `L`-functions (in
`MeromorphicDiscField ℂ_[p]`) across all modular rational elliptic curves `W / ℚ` with good
supersingular reduction at `p`, all tame characters `η`, all nonzero periods `Ω`, and all
Frobenius roots `α`. -/
def classicalSupersingularSet (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    Set (MeromorphicDiscField ℂ_[p]) :=
  { x | ∃ (W : WeierstrassCurve ℚ) (_ : W.IsElliptic)
      (_ : HasGoodSupersingularReductionAt W p) (_ : HasModularFormAwayFrom W p)
      (η : TameDelta p →* ℤ_[p]ˣ) (Ω : ℂ) (_ : Ω ≠ 0)
      (α β : ℂ_[p]) (_ : α + β = (apTrace W p : ℂ_[p])) (_ : α * β = (p : ℂ_[p]))
      (F : OpenUnitDiscSeries ℂ_[p]),
      IsClassicalSupersingularLFunction W p η ι Ω α F ∧ x = toMero F }

/-- The universal classical supersingular elliptic `p`-adic `L`-field `ℱ_p(ι)` obtained by
adjoining `classicalSupersingularSet p ι` to `BoundedMeromorphicField ℂ_[p]`. -/
def ClassicalSupersingularField (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    IntermediateField ℂ_[p] (MeromorphicDiscField ℂ_[p]) :=
  (BoundedMeromorphicField ℂ_[p]).adjoinSet (classicalSupersingularSet p ι)

/-- **Unconditional Universal Multi-Curve Upper Bound**:
for every prime `p` and embedding `ι : ℂ →+* ℂ_[p]`, the universal classical supersingular field
`ClassicalSupersingularField p ι` has transcendence degree at most `5` over
`BoundedMeromorphicField ℂ_[p]` when `p ∈ {2, 3}`, and at most `2` when `p ≥ 5`. -/
theorem relDegree_classicalSupersingularField_le
    (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    let B := BoundedMeromorphicField ℂ_[p]
    ((p = 2 ∨ p = 3) → B.relDegree (ClassicalSupersingularField p ι) ≤ 5) ∧
    (5 ≤ p → B.relDegree (ClassicalSupersingularField p ι) ≤ 2) := by
  intro B
  have hp : p.Prime := Fact.out
  have hp_norm := padicComplex_norm_p p
  have hmem_span : ∀ {x : MeromorphicDiscField ℂ_[p]}, x ∈ classicalSupersingularSet p ι →
      ∀ E : IntermediateField ℂ_[p] (MeromorphicDiscField ℂ_[p]), B ≤ E →
      (∀ (W : WeierstrassCurve ℚ) [W.IsElliptic]
        (hss : HasGoodSupersingularReductionAt W p) (i j : Fin 2),
        toMero (normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 i j) ∈ E) →
      x ∈ E := by
    rintro x ⟨W, hEll, hss, hmod, η, Ω, hΩ, α, β, hsum, hprod, F, hF, rfl⟩ E hBE hS_mem
    let _ : W.IsElliptic := hEll
    have hdiff : α ≠ β := (exists_supersingular_frobenius_roots W p hss.1).2 α β hsum hprod
    obtain ⟨V, hB, _, _, hinterp⟩ :=
      general_central_interpolation hss hmod η ι hΩ hsum hprod hdiff
    let S_log := sprungLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 α β
    let F₀ : OpenUnitDiscSeries ℂ_[p] :=
      (![boundedPairFirstDisc hB, boundedPairSecondDisc hB] ᵥ* S_log) 0
    have hF₀ : IsClassicalSupersingularLFunction W p η ι Ω α F₀ := by
      refine ⟨isLittleOLogGrowth_bounded_vecMul_sprungLogMatrix p hss.2 hB α β 0,
        fun n χ hχ htame ↦ ?_⟩
      obtain ⟨hex, hall⟩ := hinterp n χ hχ htame
      refine ⟨hex, fun L_an hL_an ↦ ?_⟩
      have h0 := congrFun (hall L_an hL_an) 0
      simpa [F₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h0
    have hF_eq : F = F₀ := isClassicalSupersingularLFunction_unique hF hF₀
    rw [hF_eq]
    obtain ⟨hv₀_mem, hv₁_mem⟩ := toMero_boundedPair_mem hB
    have hC_mem : ∀ c : ℂ_[p], toMero (discC c) ∈ E := fun c ↦ hBE (B.algebraMap_mem c)
    dsimp [F₀, S_log, sprungLogMatrix]
    simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      map_add, map_mul]
    exact add_mem
      (mul_mem (hBE hv₀_mem)
        (add_mem (mul_mem (hS_mem W hss 0 0) (hC_mem _))
          (mul_mem (hS_mem W hss 0 1) (hC_mem _))))
      (mul_mem (hBE hv₁_mem)
        (add_mem (mul_mem (hS_mem W hss 1 0) (hC_mem _))
          (mul_mem (hS_mem W hss 1 1) (hC_mem _))))
  constructor
  · intro hp23
    let F₅ := B.adjoinSet (Set.range (sixLogEntries p (p : ℤ) (dvd_refl (p : ℤ))))
    have hle : ClassicalSupersingularField p ι ≤ F₅ := by
      rw [ClassicalSupersingularField, IntermediateField.adjoinSet_le_iff]
      refine ⟨IntermediateField.le_adjoinSet B _, fun x hx ↦
        hmem_span hx F₅ (IntermediateField.le_adjoinSet B _) ?_⟩
      intro W _ hss i j
      by_cases hA0 : apTrace W p = 0
      · have hcongr : normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 =
            normLogMatrix ℂ_[p] p 0 hp hp_norm (dvd_zero _) := by congr 1
        rw [hcongr, normLogMatrix_zero_trace]
        fin_cases i <;> fin_cases j
        · exact IntermediateField.subset_adjoinSet B _ ⟨4, rfl⟩
        · simp
        · simp
        · exact IntermediateField.subset_adjoinSet B _ ⟨5, rfl⟩
      · have ha_pm : apTrace W p = (p : ℤ) ∨ apTrace W p = -(p : ℤ) := by
          rcases nonzero_supersingular_trace_classification W p hss hA0 with
            ⟨rfl, h2⟩ | ⟨rfl, h3⟩
          · exact h2
          · exact h3
        rcases ha_pm with hpos | hneg
        · have hcongr : normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 =
              normLogMatrix ℂ_[p] p (p : ℤ) hp hp_norm (dvd_refl _) := by congr 1
          rw [hcongr]
          fin_cases i <;> fin_cases j
          · exact IntermediateField.subset_adjoinSet B _ ⟨0, rfl⟩
          · exact IntermediateField.subset_adjoinSet B _ ⟨1, rfl⟩
          · exact IntermediateField.subset_adjoinSet B _ ⟨2, rfl⟩
          · exact IntermediateField.subset_adjoinSet B _ ⟨3, rfl⟩
        · have hcongr : normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 =
              normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm (dvd_neg.mpr (dvd_refl (p : ℤ))) := by
            congr 1
          rw [hcongr]
          have hneg_mat := normLogMatrix_neg_trace (K := ℂ_[p]) hp hp_norm (dvd_refl (p : ℤ))
          let Sp := normLogMatrix ℂ_[p] p (p : ℤ) hp hp_norm (dvd_refl (p : ℤ))
          have he00 : normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm
              (dvd_neg.mpr (dvd_refl (p : ℤ))) 0 0 = Sp 0 0 := by
            rw [hneg_mat]; simp [Sp, Matrix.mul_apply, Fin.sum_univ_two, discC]
          have he01 : normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm
              (dvd_neg.mpr (dvd_refl (p : ℤ))) 0 1 = -Sp 0 1 := by
            rw [hneg_mat]; simp [Sp, Matrix.mul_apply, Fin.sum_univ_two, discC]; ring
          have he10 : normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm
              (dvd_neg.mpr (dvd_refl (p : ℤ))) 1 0 = -Sp 1 0 := by
            rw [hneg_mat]; simp [Sp, Matrix.mul_apply, Fin.sum_univ_two, discC]; ring
          have he11 : normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm
              (dvd_neg.mpr (dvd_refl (p : ℤ))) 1 1 = Sp 1 1 := by
            rw [hneg_mat]; simp [Sp, Matrix.mul_apply, Fin.sum_univ_two, discC]; ring
          fin_cases i <;> fin_cases j
          · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm _ 0 0) ∈ F₅
            rw [he00]
            exact IntermediateField.subset_adjoinSet B _ ⟨0, rfl⟩
          · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm _ 0 1) ∈ F₅
            rw [he01, map_neg]
            exact neg_mem (IntermediateField.subset_adjoinSet B _ ⟨1, rfl⟩)
          · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm _ 1 0) ∈ F₅
            rw [he10, map_neg]
            exact neg_mem (IntermediateField.subset_adjoinSet B _ ⟨2, rfl⟩)
          · change toMero (normLogMatrix ℂ_[p] p (-(p : ℤ)) hp hp_norm _ 1 1) ∈ F₅
            rw [he11]
            exact IntermediateField.subset_adjoinSet B _ ⟨3, rfl⟩
    calc B.relDegree (ClassicalSupersingularField p ι)
        ≤ B.relDegree F₅ := IntermediateField.relDegree_mono hle
      _ = 5 := relDegree_sixLogEntries_eq_five hp23 (Or.inl rfl) (dvd_refl _)
  · intro hp5
    let F₂ := B.adjoinSet {toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
      toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)}
    have hle : ClassicalSupersingularField p ι ≤ F₂ := by
      rw [ClassicalSupersingularField, IntermediateField.adjoinSet_le_iff]
      refine ⟨IntermediateField.le_adjoinSet B _, fun x hx ↦
        hmem_span hx F₂ (IntermediateField.le_adjoinSet B _) ?_⟩
      intro W _ hss i j
      have hA0 : apTrace W p = 0 := by
        by_contra hne
        rcases nonzero_supersingular_trace_classification W p hss hne with ⟨h2, _⟩ | ⟨h3, _⟩ <;>
          omega
      have hcongr : normLogMatrix ℂ_[p] p (apTrace W p) hp hp_norm hss.2 =
          normLogMatrix ℂ_[p] p 0 hp hp_norm (dvd_zero _) := by congr 1
      rw [hcongr, normLogMatrix_zero_trace]
      fin_cases i <;> fin_cases j
      · exact IntermediateField.subset_adjoinSet B _ (by simp)
      · simp
      · simp
      · exact IntermediateField.subset_adjoinSet B _ (by simp)
    calc B.relDegree (ClassicalSupersingularField p ι)
        ≤ B.relDegree F₂ := IntermediateField.relDegree_mono hle
      _ = 2 := relDegree_pollackHalfLogs_eq_two p

/-! ## Section 3: Explicit Integral Curve Reduction, `p ≥ 5` Exact Degree `2`, and Concrete
    Multi-Curve Realizations at `p = 2` (`11a1 + 27a1`) and `p = 3` (`26b1 + 32a1`) -/

/-- Cremona curve `11a1` (`y² - y = x³ - x² - 10 x - 20`, conductor `11`, `a₂ = -2`). -/
def curve11a1 : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := -10, a₆ := -20 }

/-- Cremona curve `27a1` (`y² + y = x³ - 7`, conductor `27`, CM by `ℤ[(1 + √-3)/2]`, `a₂ = 0`). -/
def curve27a1 : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := -7 }

/-- Cremona curve `26b1` (`y² + x y + y = x³ - x² - 3 x + 3`, conductor `26`, `a₃ = -3`). -/
def curve26b1 : WeierstrassCurve ℚ :=
  { a₁ := 1, a₂ := -1, a₃ := 1, a₄ := -3, a₆ := 3 }

/-- Cremona curve `32a1` (`y² = x³ - x`, conductor `32`, CM by `ℤ[i]`, `a₃ = 0`). -/
def curve32a1 : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }

lemma isElliptic_curve11a1 : curve11a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve11a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma isElliptic_curve27a1 : curve27a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve27a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma isElliptic_curve32a1 : curve32a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve32a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma isElliptic_curve26b1 : curve26b1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve26b1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

attribute [instance] isElliptic_curve11a1 isElliptic_curve27a1
  isElliptic_curve26b1 isElliptic_curve32a1

private lemma padicValuation_intCast_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hndvd : ¬ (p : ℤ) ∣ m) :
    ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]) (m : ℚ_[p]) = 1 := by
  have hu_mod : ((m : ZMod p) : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hres_ne : IsLocalRing.residue ℤ_[p] (m : ℤ_[p]) ≠ 0 := by
    intro h0
    apply hu_mod
    have hm := congrArg PadicInt.residueField h0
    simpa using hm
  have hunit : IsUnit (m : ℤ_[p]) := by
    by_contra hnu
    exact hres_ne ((IsLocalRing.residue_eq_zero_iff _).mpr hnu)
  have hmem : algebraMap ℤ_[p] ℚ_[p] (m : ℤ_[p]) ∈
      (IsUnit.submonoid ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) :=
    ⟨(m : ℤ_[p]), hunit, rfl⟩
  rw [← IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmem
  simpa using hmem

/-- Constructively decidable affine Weierstrass equation over `ZMod p` for an integral model
`W_Z : WeierstrassCurve ℤ`. -/
def zmodWeierstrassEq (W_Z : WeierstrassCurve ℤ) (p : ℕ) (xy : ZMod p × ZMod p) : Prop :=
  xy.2 ^ 2 + (W_Z.a₁ : ZMod p) * xy.1 * xy.2 + (W_Z.a₃ : ZMod p) * xy.2 =
    xy.1 ^ 3 + (W_Z.a₂ : ZMod p) * xy.1 ^ 2 + (W_Z.a₄ : ZMod p) * xy.1 + (W_Z.a₆ : ZMod p)

instance instDecidablePredZmodWeierstrassEq (W_Z : WeierstrassCurve ℤ) (p : ℕ) :
    DecidablePred (zmodWeierstrassEq W_Z p) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))

lemma integralCurve_goodReduction_and_apTrace (W_Z : WeierstrassCurve ℤ)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hW : W = W_Z.map (Int.castRingHom ℚ))
    (p : ℕ) [Fact p.Prime] (hndvd : ¬ (p : ℤ) ∣ W_Z.Δ) :
    HasGoodReductionAt W p ∧
    apTrace W p =
      (p : ℤ) -
        (((Finset.univ : Finset (ZMod p × ZMod p)).filter (zmodWeierstrassEq W_Z p)).card : ℤ) := by
  let W_Zp : WeierstrassCurve ℤ_[p] := W_Z.map (Int.castRingHom ℤ_[p])
  let W_p : WeierstrassCurve ℚ_[p] := W.baseChange ℚ_[p]
  have hbc : W_Zp.baseChange ℚ_[p] = W_p := by
    dsimp [W_Zp, W_p]
    rw [hW]
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hInt_Wp : W_p.IsIntegral ℤ_[p] := ⟨W_Zp, hbc.symm⟩
  let _ : W_p.IsIntegral ℤ_[p] := hInt_Wp
  let v := (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
  have hΔ_eq : W_p.Δ = (W_Z.Δ : ℚ_[p]) := by
    dsimp [W_p]; rw [hW]
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hvΔ : v W_p.Δ = 1 := by
    rw [hΔ_eq]
    exact padicValuation_intCast_eq_one_of_not_dvd hndvd
  have hΔ_ne : W_p.Δ ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hvΔ
    exact zero_ne_one hvΔ
  have hMin_Wp : W_p.IsMinimal ℤ_[p] := by
    rw [WeierstrassCurve.isMinimal_iff]
    refine ⟨by dsimp only; rw [one_smul]; exact hInt_Wp, fun C hIntC _ ↦ ?_⟩
    dsimp only at hIntC ⊢
    rw [one_smul, ← Subtype.coe_le_coe,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (C • W_p),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W_p, hvΔ]
    obtain ⟨I_C, hI_C⟩ := hIntC
    have hIM_C : algebraMap ℤ_[p] ℚ_[p] I_C.Δ = (C • W_p).Δ := by
      simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using
        (congrArg WeierstrassCurve.Δ hI_C).symm
    rw [← hIM_C, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  let _ : W_p.IsMinimal ℤ_[p] := hMin_Wp
  have hgood_Wp : W_p.HasGoodReduction ℤ_[p] := by
    rw [WeierstrassCurve.hasGoodReduction_iff]
    exact ⟨hMin_Wp, hvΔ⟩
  let C₀ := (W_p.exists_isMinimal ℤ_[p]).choose
  have hmin_def : C₀ • W_p = W_p.minimal ℤ_[p] := rfl
  obtain ⟨CR, hCR⟩ :=
    RationalEuler.dvr_exists_integral_variableChange_of_isMinimal ℤ_[p] hΔ_ne hmin_def
  have hCR_smul : CR.baseChange ℚ_[p] • W_p = W_p.minimal ℤ_[p] := by
    rw [hCR]; exact hmin_def
  obtain ⟨hcard_min, hgood_min, _, _⟩ :=
    RationalEuler.dvr_reduction_and_classes_of_integral_variableChange ℤ_[p] CR hCR_smul
  have hgoodAt : HasGoodReductionAt W p := hgood_min.mpr hgood_Wp
  refine ⟨hgoodAt, ?_⟩
  unfold apTrace
  change (p : ℤ) + 1 - (Nat.card ((W_p.minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point : ℤ) = _
  rw [hcard_min]
  have hIM_eq : W_p.integralModel ℤ_[p] = W_Zp := by
    ext
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₁ = (W_Zp.baseChange ℚ_[p]).a₁
      rw [WeierstrassCurve.integralModel_a₁_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₂ = (W_Zp.baseChange ℚ_[p]).a₂
      rw [WeierstrassCurve.integralModel_a₂_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₃ = (W_Zp.baseChange ℚ_[p]).a₃
      rw [WeierstrassCurve.integralModel_a₃_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₄ = (W_Zp.baseChange ℚ_[p]).a₄
      rw [WeierstrassCurve.integralModel_a₄_eq, hbc]
    · change algebraMap ℤ_[p] ℚ_[p] (W_p.integralModel ℤ_[p]).a₆ = (W_Zp.baseChange ℚ_[p]).a₆
      rw [WeierstrassCurve.integralModel_a₆_eq, hbc]
  let W_res := W_p.reduction ℤ_[p]
  let W_Fp := W_Z.map (Int.castRingHom (ZMod p))
  have hred_map : W_res.map PadicInt.residueField.toRingHom = W_Fp := by
    dsimp [W_res, W_Fp]
    unfold WeierstrassCurve.reduction
    rw [hIM_eq]
    dsimp [W_Zp]
    ext <;> simp [WeierstrassCurve.map]
  have hEll_res : W_res.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ_ne_mod : W_Fp.Δ ≠ 0 := by
      dsimp [W_Fp]
      rw [WeierstrassCurve.map_Δ, Int.coe_castRingHom]
      intro h0
      exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd W_Z.Δ p).mp h0)
    have hmap_Δ : PadicInt.residueField W_res.Δ = W_Fp.Δ := by
      rw [← hred_map, WeierstrassCurve.map_Δ]; rfl
    have hne_res : W_res.Δ ≠ 0 := fun h0 ↦ hΔ_ne_mod (by rw [← hmap_Δ, h0, map_zero])
    exact isUnit_iff_ne_zero.mpr hne_res
  let _ : W_res.IsElliptic := hEll_res
  rw [Nat.card_congr W_res.toAffine.pointEquiv]
  change (p : ℤ) + 1 -
      (Nat.card (Option {xy : IsLocalRing.ResidueField ℤ_[p] × IsLocalRing.ResidueField ℤ_[p] //
        W_res.toAffine.Equation xy.1 xy.2}) : ℤ) = _
  let eF : IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p := PadicInt.residueField
  have heq_iff : ∀ xy : IsLocalRing.ResidueField ℤ_[p] × IsLocalRing.ResidueField ℤ_[p],
      W_res.toAffine.Equation xy.1 xy.2 ↔ zmodWeierstrassEq W_Z p (eF xy.1, eF xy.2) := by
    intro xy
    have hfp : W_Fp.toAffine.Equation (eF xy.1) (eF xy.2) ↔
        zmodWeierstrassEq W_Z p (eF xy.1, eF xy.2) := by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [W_Fp, zmodWeierstrassEq, WeierstrassCurve.map]
      rfl
    rw [← hfp, ← hred_map, WeierstrassCurve.Affine.equation_iff,
      WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact ⟨fun h ↦ by simpa only [map_add, map_mul, map_pow] using congrArg eF h,
      fun h ↦ eF.injective (by simpa only [map_add, map_mul, map_pow] using h)⟩
  let eSub : {xy : IsLocalRing.ResidueField ℤ_[p] × IsLocalRing.ResidueField ℤ_[p] //
        W_res.toAffine.Equation xy.1 xy.2} ≃
      {xy : ZMod p × ZMod p // zmodWeierstrassEq W_Z p xy} :=
    Equiv.subtypeEquiv (eF.toEquiv.prodCongr eF.toEquiv) heq_iff
  rw [Nat.card_congr (Equiv.optionCongr eSub), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_subtype]
  push_cast
  ring

/-- **Exact Universal Multi-Curve Transcendence Degree `2` for All Primes `p ≥ 5`**:
for every prime `p ≥ 5`, every rational elliptic curve with good supersingular reduction at `p`
necessarily has `apTrace W p = 0`, and the existence of at least one modular rational elliptic
curve with good supersingular reduction at `p` (guaranteed unconditionally in particular by
`curve32a1` whenever `p % 4 = 3` and by `curve27a1` whenever `p % 3 = 2`, and for all `p ≥ 5` by
Waterhouse 1969 + Wiles/BCDT) yields exact transcendence degree
`(BoundedMeromorphicField ℂ_[p]).relDegree (ClassicalSupersingularField p ι) = 2`. -/
theorem multi_curve_classical_supersingular_degree_two_ge_five
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      HasGoodSupersingularReductionAt W p → apTrace W p = 0) ∧
    (p % 4 = 3 → HasGoodSupersingularReductionAt curve32a1 p) ∧
    (p % 3 = 2 → HasGoodSupersingularReductionAt curve27a1 p) ∧
    (∀ (ι : ℂ →+* ℂ_[p]),
      (∃ (W : WeierstrassCurve ℚ) (_ : W.IsElliptic),
        HasGoodSupersingularReductionAt W p ∧ HasModularFormAwayFrom W p) →
      (BoundedMeromorphicField ℂ_[p]).relDegree (ClassicalSupersingularField p ι) = 2) := by
  have hp : p.Prime := Fact.out
  have hp_norm := padicComplex_norm_p p
  have hall_trace_zero : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      HasGoodSupersingularReductionAt W p → apTrace W p = 0 := by
    intro W _ hss
    by_contra hne
    rcases nonzero_supersingular_trace_classification W p hss hne with ⟨h2, _⟩ | ⟨h3, _⟩ <;>
      omega
  have h32a1_ss : p % 4 = 3 → HasGoodSupersingularReductionAt curve32a1 p := by
    intro hmod4
    let W32_Z : WeierstrassCurve ℤ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }
    have hW32 : curve32a1 = W32_Z.map (Int.castRingHom ℚ) := by
      ext <;> simp [curve32a1, W32_Z, WeierstrassCurve.map]
    have hΔ32 : W32_Z.Δ = 64 := by
      norm_num [W32_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have hndvd32 : ¬ (p : ℤ) ∣ W32_Z.Δ := by
      rw [hΔ32]
      intro hdvd
      have hd_nat : p ∣ 64 := Int.natCast_dvd_natCast.mp hdvd
      have h64 : (64 : ℕ) = 2 ^ 6 := by decide
      rw [h64] at hd_nat
      have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hd_nat
      have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd2
      omega
    obtain ⟨hgood, hap_eq⟩ := integralCurve_goodReduction_and_apTrace W32_Z hW32 p hndvd32
    refine ⟨hgood, ?_⟩
    suffices hap0 : apTrace curve32a1 p = 0 by rw [hap0]; exact dvd_zero _
    rw [hap_eq]
    have heq_iff : ∀ xy : ZMod p × ZMod p,
        zmodWeierstrassEq W32_Z p xy ↔ xy.2 ^ 2 = xy.1 ^ 3 - xy.1 := by
      intro xy
      dsimp [zmodWeierstrassEq, W32_Z]
      simp [sub_eq_add_neg]
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      have hcast : ((2 : ℕ) : ZMod p) = (2 : ZMod p) := Nat.cast_ofNat
      rw [← hcast, ne_eq, ZMod.natCast_eq_zero_iff]
      intro hd; have := Nat.le_of_dvd (by decide) hd; omega
    let m4 : ℕ := p / 4
    have hp_decomp : p - 1 = 2 * (2 * m4 + 1) := by dsimp [m4]; omega
    have hnot_sq_neg1 : ¬ IsSquare (-1 : ZMod p) := by
      rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hr
      have hflt := ZMod.pow_card_sub_one_eq_one hr0
      rw [hp_decomp, pow_mul, sq, ← hr, Odd.neg_one_pow ⟨m4, rfl⟩] at hflt
      apply h2_ne
      linear_combination -hflt
    let fib (x : ZMod p) : Finset (ZMod p) :=
      Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 - x
    have hcard_pair : ∀ x : ZMod p, (fib x).card + (fib (-x)).card = 2 := by
      intro x
      let u : ZMod p := x ^ 3 - x
      have hneg_u : (-x) ^ 3 - (-x) = -u := by dsimp [u]; ring
      have hfib_sq : ∀ {c : ZMod p}, c ≠ 0 → IsSquare c →
          (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = c).card = 2 := by
        intro c hc0 ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 ↦ hc0 (by rw [hr, h0, mul_zero])
        have hne_neg : r ≠ -r := fun heq ↦ hr0 (mul_left_cancel₀ h2_ne (by
          calc (2 : ZMod p) * r = r + r := two_mul r
            _ = -r + r := by nth_rw 1 [heq]
            _ = 0 := neg_add_cancel r
            _ = 2 * 0 := (mul_zero 2).symm))
        have hset : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = c) = {r, -r} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, Finset.card_pair hne_neg]
      have hfib_nonsq : ∀ {c : ZMod p}, ¬ IsSquare c →
          (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = c).card = 0 := by
        intro c hns
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy
        exact hns ⟨y, by rw [← hy, sq]⟩
      by_cases hu0 : u = 0
      · have h0 : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = 0) = {0} := by
          ext y; simp
        dsimp [fib]
        change (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = u).card +
          (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (-x) ^ 3 - (-x)).card = 2
        rw [hneg_u, hu0, neg_zero, h0, Finset.card_singleton]
      · by_cases hsq_u : IsSquare u
        · have hns_negu : ¬ IsSquare (-u) := by
            rintro ⟨s, hs⟩
            obtain ⟨r, hr⟩ := hsq_u
            have hr0 : r ≠ 0 := fun h0 ↦ hu0 (by rw [hr, h0, mul_zero])
            apply hnot_sq_neg1
            refine ⟨s * r⁻¹, ?_⟩
            have hmul : (s * r⁻¹) * (s * r⁻¹) = (s * s) * (r * r)⁻¹ := by
              rw [mul_inv, mul_mul_mul_comm]
            rw [hmul, ← hs, ← hr, neg_mul, mul_inv_cancel₀ hu0]
          dsimp [fib]
          change (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = u).card +
            (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (-x) ^ 3 - (-x)).card = 2
          rw [hneg_u, hfib_sq hu0 hsq_u, hfib_nonsq hns_negu]
        · have hsq_negu : IsSquare (-u) := by
            have heuler_sq : (u ^ (2 * m4 + 1)) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm _ 2, ← hp_decomp]
              exact ZMod.pow_card_sub_one_eq_one hu0
            have hroot_alt : (u ^ (m4 + 1)) * (u ^ (m4 + 1)) = u * u ^ (2 * m4 + 1) := by
              rw [← pow_add, show (m4 + 1) + (m4 + 1) = 1 + (2 * m4 + 1) by omega, pow_add,
                pow_one]
            rcases sq_eq_one_iff.mp heuler_sq with hpos1 | hneg1
            · exfalso
              exact hsq_u ⟨u ^ (m4 + 1), by rw [hroot_alt, hpos1, mul_one]⟩
            · exact ⟨u ^ (m4 + 1), by rw [hroot_alt, hneg1, mul_neg, mul_one]⟩
          dsimp [fib]
          change (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = u).card +
            (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (-x) ^ 3 - (-x)).card = 2
          rw [hneg_u, hfib_nonsq hsq_u, hfib_sq (neg_ne_zero.mpr hu0) hsq_negu]
    have htotal_pts :
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter (zmodWeierstrassEq W32_Z p)).card = p := by
      have hsum_fib :
          ((Finset.univ : Finset (ZMod p × ZMod p)).filter (zmodWeierstrassEq W32_Z p)).card =
            ∑ x : ZMod p, (fib x).card := by
        simp only [fib, Finset.card_eq_sum_ones, Finset.sum_filter]
        have hcongr : (∑ xy : ZMod p × ZMod p, if zmodWeierstrassEq W32_Z p xy then 1 else 0) =
            ∑ xy : ZMod p × ZMod p, if xy.2 ^ 2 = xy.1 ^ 3 - xy.1 then 1 else 0 :=
          Finset.sum_congr rfl fun xy _ ↦ by simp [heq_iff xy]
        rw [hcongr]
        exact Fintype.sum_prod_type fun xy ↦ if xy.2 ^ 2 = xy.1 ^ 3 - xy.1 then 1 else 0
      rw [hsum_fib]
      have hdouble : 2 * ∑ x : ZMod p, (fib x).card = 2 * p := by
        calc 2 * ∑ x : ZMod p, (fib x).card
            = (∑ x : ZMod p, (fib x).card) + ∑ x : ZMod p, (fib (-x)).card := by
                rw [two_mul]
                congr 1
                exact Fintype.sum_equiv (Equiv.neg (ZMod p))
                  (fun x ↦ (fib x).card) (fun x ↦ (fib (-x)).card)
                  (fun x ↦ by simp [Equiv.neg_apply])
          _ = ∑ x : ZMod p, ((fib x).card + (fib (-x)).card) := Finset.sum_add_distrib.symm
          _ = ∑ _x : ZMod p, 2 := Finset.sum_congr rfl fun x _ ↦ hcard_pair x
          _ = 2 * p := by simp [ZMod.card, mul_comm]
      omega
    rw [htotal_pts, sub_self]
  have h27a1_ss : p % 3 = 2 → HasGoodSupersingularReductionAt curve27a1 p := by
    intro hmod3
    let W27_Z : WeierstrassCurve ℤ := { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := -7 }
    have hW27 : curve27a1 = W27_Z.map (Int.castRingHom ℚ) := by
      ext <;> simp [curve27a1, W27_Z, WeierstrassCurve.map]
    have hΔ27 : W27_Z.Δ = -19683 := by
      norm_num [W27_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have hndvd27 : ¬ (p : ℤ) ∣ W27_Z.Δ := by
      rw [hΔ27]
      intro hdvd
      have hd_pos : (p : ℤ) ∣ (19683 : ℤ) := dvd_neg.mp hdvd
      have hd_nat : p ∣ 19683 := Int.natCast_dvd_natCast.mp hd_pos
      have h19683 : (19683 : ℕ) = 3 ^ 9 := by decide
      rw [h19683] at hd_nat
      have hp_dvd3 : p ∣ 3 := hp.dvd_of_dvd_pow hd_nat
      have hp_le3 : p ≤ 3 := Nat.le_of_dvd (by decide) hp_dvd3
      omega
    obtain ⟨hgood, hap_eq⟩ := integralCurve_goodReduction_and_apTrace W27_Z hW27 p hndvd27
    refine ⟨hgood, ?_⟩
    suffices hap0 : apTrace curve27a1 p = 0 by rw [hap0]; exact dvd_zero _
    rw [hap_eq]
    let e_exp : ℕ := (2 * p - 1) / 3
    have hexp_eq : 3 * e_exp = (p - 1) * 2 + 1 := by
      dsimp [e_exp]; omega
    have hcube_inv : ∀ u : ZMod p, (u ^ e_exp) ^ 3 = u := by
      intro u
      rw [← pow_mul, mul_comm, hexp_eq, pow_add, pow_one, pow_mul]
      by_cases hu0 : u = 0
      · subst hu0; simp
      · rw [ZMod.pow_card_sub_one_eq_one hu0, one_pow, one_mul]
    have hcube_left : ∀ x : ZMod p, (x ^ 3) ^ e_exp = x := by
      intro x
      rw [← pow_mul, hexp_eq, pow_add, pow_one, pow_mul]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · rw [ZMod.pow_card_sub_one_eq_one hx0, one_pow, one_mul]
    let φ : ZMod p → {xy : ZMod p × ZMod p // zmodWeierstrassEq W27_Z p xy} :=
      fun y ↦ ⟨((y ^ 2 + y + 7) ^ e_exp, y), by
        dsimp [zmodWeierstrassEq, W27_Z]
        rw [hcube_inv (y ^ 2 + y + 7)]
        ring⟩
    let ψ : {xy : ZMod p × ZMod p // zmodWeierstrassEq W27_Z p xy} → ZMod p :=
      fun xy ↦ xy.1.2
    have hbij : Function.Bijective φ := by
      refine Function.bijective_iff_has_inverse.mpr ⟨ψ, fun y ↦ rfl, ?_⟩
      rintro ⟨⟨x, y⟩, hxy⟩
      apply Subtype.ext
      dsimp [zmodWeierstrassEq, W27_Z] at hxy
      have hx3 : x ^ 3 = y ^ 2 + y + 7 := by linear_combination -hxy
      dsimp [φ, ψ]
      rw [← hx3, hcube_left x]
    have htotal_pts :
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter (zmodWeierstrassEq W27_Z p)).card = p := by
      rw [← Fintype.card_subtype, ← Fintype.card_of_bijective hbij, ZMod.card]
    rw [htotal_pts, sub_self]
  refine ⟨hall_trace_zero, h32a1_ss, h27a1_ss, fun ι ⟨W, hEll, hss, hmod⟩ ↦ ?_⟩
  let _ : W.IsElliptic := hEll
  let B := BoundedMeromorphicField ℂ_[p]
  have hle2 : B.relDegree (ClassicalSupersingularField p ι) ≤ 2 :=
    (relDegree_classicalSupersingularField_le p ι).2 hp5
  obtain ⟨⟨α, β, hsum, hprod, _⟩, _⟩ := exists_supersingular_frobenius_roots W p hss.1
  obtain ⟨L, hLPair, _, hai_pair, _, _⟩ :=
    single_curve_classical_supersingular_transcendence hss hmod 1 ι one_ne_zero hsum hprod
  have hL1_mem : toMero L.1 ∈ ClassicalSupersingularField p ι :=
    IntermediateField.subset_adjoinSet B _
      ⟨W, hEll, hss, hmod, 1, 1, one_ne_zero, α, β, hsum, hprod, L.1, hLPair.1, rfl⟩
  have hL2_mem : toMero L.2 ∈ ClassicalSupersingularField p ι :=
    IntermediateField.subset_adjoinSet B _
      ⟨W, hEll, hss, (by exact hmod), 1, 1, one_ne_zero, β, α,
        by rw [add_comm]; exact hsum, by rw [mul_comm]; exact hprod, L.2, hLPair.2, rfl⟩
  have hsub_field : B.adjoinSet (Set.range ![toMero L.1, toMero L.2]) ≤
      ClassicalSupersingularField p ι := by
    rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hL1_mem
    · exact hL2_mem
  have hge2 : (2 : Cardinal) ≤ B.relDegree (ClassicalSupersingularField p ι) := by
    calc (2 : Cardinal) = #(Fin 2) := by simp
      _ = B.relDegree (B.adjoinSet (Set.range ![toMero L.1, toMero L.2])) :=
          (IntermediateField.relDegree_adjoinSet_of_ai hai_pair).symm
      _ ≤ B.relDegree (ClassicalSupersingularField p ι) :=
          IntermediateField.relDegree_mono hsub_field
  exact le_antisymm hle2 hge2

theorem multi_curve_classical_supersingular_degree_five_at_two :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    HasGoodSupersingularReductionAt curve11a1 2 ∧
    apTrace curve11a1 2 = -2 ∧
    HasGoodSupersingularReductionAt curve27a1 2 ∧
    apTrace curve27a1 2 = 0 ∧
    (∀ (w : ℂ) (f : FrickeForms.S2 11),
      FrickeInterpolation.Sign w → FrickeForms.Fricke f w →
      (∀ j : ℕ, j ≠ 0 →
        PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve11a1.LFunction j : ℂ)) →
      w = 1) ∧
    (∀ (ι : ℂ →+* ℂ_[2]),
      (∃ (w : ℂ) (f : FrickeForms.S2 11),
        FrickeInterpolation.Sign w ∧ FrickeForms.Fricke f w ∧
        ∀ j : ℕ, j ≠ 0 →
          PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve11a1.LFunction j : ℂ)) →
      HasModularFormAwayFrom curve27a1 2 →
      (BoundedMeromorphicField ℂ_[2]).relDegree (ClassicalSupersingularField 2 ι) = 5) := by
  sorry

theorem multi_curve_classical_supersingular_degree_five_at_three :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    HasGoodSupersingularReductionAt curve26b1 3 ∧
    apTrace curve26b1 3 = -3 ∧
    HasGoodSupersingularReductionAt curve32a1 3 ∧
    apTrace curve32a1 3 = 0 ∧
    (∀ (w : ℂ) (f : FrickeForms.S2 26),
      FrickeInterpolation.Sign w → FrickeForms.Fricke f w →
      (∀ j : ℕ, j ≠ 0 →
        PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve26b1.LFunction j : ℂ)) →
      w = 1) ∧
    (∀ (ι : ℂ →+* ℂ_[3]),
      (∃ (w : ℂ) (f : FrickeForms.S2 26),
        FrickeInterpolation.Sign w ∧ FrickeForms.Fricke f w ∧
        ∀ j : ℕ, j ≠ 0 →
          PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (curve26b1.LFunction j : ℂ)) →
      HasModularFormAwayFrom curve32a1 3 →
      (BoundedMeromorphicField ℂ_[3]).relDegree (ClassicalSupersingularField 3 ι) = 5) := by
  sorry

end ClassicalEllipticSupersingularStatements

end TruthMines.SupersingularPadicLTranscendence

end
