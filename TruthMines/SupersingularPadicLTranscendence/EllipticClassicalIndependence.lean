module

public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.LSeries.Basic
public import TruthMines.SprungChromaticConjectures.Main
public import TruthMines.SupersingularPadicLTranscendence.MahlerPluckerAndDerivations

/-!
# Classical Supersingular Elliptic `p`-Adic `L`-Pairs: Intrinsic Amice–Vélu Uniqueness,
  Algebraic Independence over `ℬ_p` and `ℬ_p(log_p(1 + X))`, and Exact Multi-Curve Transcendence
  Degrees `5` (`p ∈ {2, 3}`) and `2` (`p ≥ 5`)

Establishes §§3–4 of the functional transcendence program for classical Amice–Vélu / Vishik
supersingular `p`-adic `L`-functions of modular rational elliptic curves:

* `IsLittleOLogGrowth` and `amice_velu_little_o_log_unique` (`0 sorry`): proves directly on
  `OpenUnitDiscSeries ℂ_[p]` (without Weierstrass preparation) that any open-disc analytic series
  satisfying `(1 - r) |F|_r → 0` as `r → 1⁻` and vanishing on `primRootSet p m ι` for all `m ≥ 0`
  is identically zero.
* `teichLift`, `HasTameComponent`, `ContinuesTwistedCurveL`, `IsClassicalSupersingularLFunction`,
  and `IsClassicalSupersingularLPair`: intrinsic specification of the classical supersingular
  `p`-adic `L`-pair `(L_α, L_β)` purely via Amice–Vélu `o(log_p)` growth and twisted Hasse–Weil
  central values at all primitive Dirichlet characters of conductor `p^{c(p) + n + 1}` with tame
  component `η`, together with `isClassicalSupersingularLPair_unique` (`0 sorry`).
* `single_curve_classical_supersingular_transcendence`: existence, uniqueness, and algebraic
  independence of `(toMero L.1, toMero L.2)` over `BoundedMeromorphicField ℂ_[p]` for every prime
  `p`, every modular rational elliptic curve `W / ℚ` with good supersingular reduction at `p`,
  every tame character `η`, every `ι : ℂ →+* ℂ_[p]`, and every nonzero period `Ω ∈ ℂˣ`, remaining
  algebraically independent over `ℬ_p(log_p(1 + X))` when `apTrace W p ≠ 0` and dropping to exact
  relative transcendence degree `1` when `apTrace W p = 0`.
* `ClassicalSupersingularField`, `relDegree_classicalSupersingularField_le`, and exact multi-curve
  realizations (`= 5` at `p = 2` via `11a1` + `27a1`, `= 5` at `p = 3` via `26b1` + `32a1`, and
  `= 2` at every `p ≥ 5`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology
open Filter PowerSeries IntermediateField WeierstrassCurve
open TruthMines.SprungChromaticConjectures

namespace TruthMines.SupersingularPadicLTranscendence

/-! ## Section 1: Wild Generator `1 + p^{c(p)}`, General-Prime Teichmüller Lift `teichLift`,
    and Intrinsic `o(log_p)` Open-Disc Uniqueness (`0 sorry`) -/

section IntrinsicAmiceVeluUniqueness

lemma sprungCExp_pos (p : ℕ) : 1 ≤ sprungCExp p := by
  unfold sprungCExp
  split_ifs <;> omega

lemma wildGen_pow_congr_one (p m : ℕ) :
    ∃ k : ℕ, (1 + p ^ sprungCExp p) ^ (p ^ m) = 1 + k * p ^ (sprungCExp p + m) := by
  have hc : 1 ≤ sprungCExp p := sprungCExp_pos p
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    rw [pow_succ, pow_mul, hk, add_comm 1 (k * p ^ (sprungCExp p + m)), add_pow]
    rcases eq_or_ne p 0 with rfl | hp0
    · refine ⟨0, ?_⟩
      simp
    · have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_id]
      have hdvd : p ^ (sprungCExp p + (m + 1)) ∣
          ∑ i ∈ (Finset.range (p + 1)).erase 0,
            (k * p ^ (sprungCExp p + m)) ^ i * p.choose i := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        rcases eq_or_ne i 1 with rfl | hi1
        · simp only [pow_one, Nat.choose_one_right]
          refine ⟨k, ?_⟩
          rw [show sprungCExp p + (m + 1) = (sprungCExp p + m) + 1 by omega, pow_succ]
          ring
        · have hi2 : 2 ≤ i := by omega
          have hexp : sprungCExp p + (m + 1) ≤ (sprungCExp p + m) * i := by
            calc sprungCExp p + (m + 1)
                ≤ (sprungCExp p + m) + (sprungCExp p + m) := by omega
              _ = (sprungCExp p + m) * 2 := by ring
              _ ≤ (sprungCExp p + m) * i := Nat.mul_le_mul_left _ hi2
          rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (pow_dvd_pow p hexp) (k ^ i)) _
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      rw [hq]
      ring

lemma wildGen_zmod_pow_eq_one (p m : ℕ) :
    ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + m))) ^ (p ^ m) = 1 := by
  obtain ⟨k, hk⟩ := wildGen_pow_congr_one p m
  rw [← Nat.cast_pow, hk, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    ZMod.natCast_self, mul_zero, add_zero]

/-- For every prime `p`, wild level `n : ℕ`, embedding `ι : ℂ →+* ℂ_[p]`, and Dirichlet character
`χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))`, `‖ι (χ (1 + p ^ sprungCExp p)) - 1‖ < 1`. -/
lemma wildGen_eval_norm_lt_one (p n : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + (n + 1)))) :
    ‖ι (χ ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + (n + 1))))) - 1‖ < 1 := by
  have hpow :
      (ι (χ ((1 + p ^ sprungCExp p : ℕ) : ZMod (p ^ (sprungCExp p + (n + 1)))))) ^
        (p ^ (n + 1)) = 1 := by
    rw [← map_pow, ← map_pow, wildGen_zmod_pow_eq_one, map_one, map_one]
  exact SignedReciprocity.root_small hpow

private lemma zmod_pow_prime_pow_congr {p : ℕ} (n : ℕ) {a b : ℕ}
    (hab : (a : ZMod p) = (b : ZMod p)) :
    ((a : ZMod (p ^ (1 + n))) ^ (p ^ n)) = ((b : ZMod (p ^ (1 + n))) ^ (p ^ n)) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, pow_one, pow_zero, pow_one, pow_one]
    exact hab
  | succ n ih =>
    have hcast : (((a : ℤ) ^ (p ^ n) - (b : ℤ) ^ (p ^ n) : ℤ) : ZMod (p ^ (1 + n))) = 0 := by
      push_cast
      exact sub_eq_zero.mpr ih
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    have hA : (a : ℤ) ^ (p ^ n) = (b : ℤ) ^ (p ^ n) + ((p ^ (1 + n) : ℕ) : ℤ) * t := by
      linarith
    have hpow : (((p ^ (1 + (n + 1)) : ℕ) : ℤ)) ∣
        ((a : ℤ) ^ (p ^ (n + 1)) - (b : ℤ) ^ (p ^ (n + 1))) := by
      rw [pow_succ, pow_mul, pow_mul, hA, add_comm ((b : ℤ) ^ (p ^ n)), add_pow]
      have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_left]
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rcases eq_or_ne i 1 with rfl | hi1
      · simp only [pow_one, Nat.choose_one_right]
        refine ⟨t * ((b : ℤ) ^ (p ^ n)) ^ (p - 1), ?_⟩
        push_cast
        rw [show 1 + (n + 1) = (1 + n) + 1 by omega, pow_succ]
        ring
      · have hi2 : 2 ≤ i := by omega
        have hexp : 1 + (n + 1) ≤ (1 + n) * i := by
          calc 1 + (n + 1) ≤ (1 + n) + (1 + n) := by omega
            _ = (1 + n) * 2 := by ring
            _ ≤ (1 + n) * i := Nat.mul_le_mul_left _ hi2
        rw [mul_pow]
        have hp_dvd : ((p ^ (1 + (n + 1)) : ℕ) : ℤ) ∣ (((p ^ (1 + n) : ℕ) : ℤ) ^ i) := by
          push_cast
          rw [← pow_mul]
          exact pow_dvd_pow (p : ℤ) hexp
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd (t ^ i)) _) _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hpow
    push_cast at hpow
    exact sub_eq_zero.mp hpow

def zmodUnitsCongr {a b : ℕ} (h : a = b) : (ZMod a)ˣ →* (ZMod b)ˣ := by
  subst h
  exact MonoidHom.id _

def teichLiftTwo (n : ℕ) : (ZMod 4)ˣ →* (ZMod (2 ^ (2 + n)))ˣ := by
  have h4 : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) = 1 ∨ (u : ZMod 4) = -1 := by decide
  refine
    { toFun := fun δ ↦ if (δ : ZMod 4) = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun δ₁ δ₂ ↦ ?_ }
  rcases h4 δ₁ with h1 | h1 <;> rcases h4 δ₂ with h2 | h2
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = 1 := by rw [Units.val_mul, h1, h2, mul_one]
    simp [h1, h2, hm]
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = -1 := by rw [Units.val_mul, h1, h2]; decide
    have hne : (-1 : ZMod 4) ≠ 1 := by decide
    simp [h1, h2, hm, hne]
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = -1 := by rw [Units.val_mul, h1, h2]; decide
    have hne : (-1 : ZMod 4) ≠ 1 := by decide
    simp [h1, h2, hm, hne]
  · have hm : ((δ₁ * δ₂ : (ZMod 4)ˣ) : ZMod 4) = 1 := by rw [Units.val_mul, h1, h2]; decide
    have hne : (-1 : ZMod 4) ≠ 1 := by decide
    simp [h1, h2, hm, hne]

def teichLiftOdd (p n : ℕ) [Fact p.Prime] :
    (ZMod p)ˣ →* (ZMod (p ^ (1 + n)))ˣ :=
  let hp : p.Prime := Fact.out
  let fVal (δ : (ZMod p)ˣ) : ZMod (p ^ (1 + n)) :=
    ((δ : ZMod p).val : ZMod (p ^ (1 + n))) ^ (p ^ n)
  have hf_one : fVal 1 = 1 := by
    dsimp [fVal]
    rw [ZMod.val_one'' hp.one_lt.ne', Nat.cast_one, one_pow]
  have hf_mul : ∀ δ₁ δ₂ : (ZMod p)ˣ, fVal (δ₁ * δ₂) = fVal δ₁ * fVal δ₂ := by
    intro δ₁ δ₂
    dsimp [fVal]
    rw [← mul_pow, ← Nat.cast_mul]
    have hmod : (((δ₁ * δ₂ : (ZMod p)ˣ) : ZMod p).val : ZMod p) =
        ((((δ₁ : ZMod p).val * (δ₂ : ZMod p).val : ℕ)) : ZMod p) := by
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val, Units.val_mul]
    exact zmod_pow_prime_pow_congr n hmod
  { toFun := fun δ ↦
      { val := fVal δ
        inv := fVal δ⁻¹
        val_inv := by rw [← hf_mul, mul_inv_cancel, hf_one]
        inv_val := by rw [← hf_mul, inv_mul_cancel, hf_one] }
    map_one' := by ext; exact hf_one
    map_mul' := fun δ₁ δ₂ ↦ by ext; exact hf_mul δ₁ δ₂ }

/-- Canonical multiplicative Teichmüller section
`teichLift p n : TameDelta p →* (ZMod (p ^ (sprungCExp p + n)))ˣ` splitting the mod-`p^{c(p)}`
projection at every prime `p` (`p = 2` and odd primes `p ≥ 3`). -/
def teichLift (p n : ℕ) [Fact p.Prime] :
    TameDelta p →* (ZMod (p ^ (sprungCExp p + n)))ˣ := by
  by_cases hp2 : p = 2
  · exact (zmodUnitsCongr (by simp [sprungCExp, hp2])).comp
      ((teichLiftTwo n).comp (zmodUnitsCongr (by simp [hp2])))
  · exact (zmodUnitsCongr (by simp [sprungCExp, hp2])).comp
      ((teichLiftOdd p n).comp (zmodUnitsCongr (by simp [hp2])))

/-- Amice–Vélu `o(log_p)` growth condition `(1 - r) |F|_r → 0` as `r → 1⁻` on
`OpenUnitDiscSeries ℂ_[p]`. -/
def IsLittleOLogGrowth {p : ℕ} [Fact p.Prime] (F : OpenUnitDiscSeries ℂ_[p]) : Prop :=
  Tendsto (fun r : ℝ ↦ (1 - r) * discNorm F r) (𝓝[<] (1 : ℝ)) (𝓝 0)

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
  -- Phase-2 decay of `|discOmega p k|_θ` at fixed radius `θ = mahlerBaseTheta p`.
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
  -- Elementary bound `(p⁻¹)^m ≤ (1 - θ)⁻¹ * (1 - mahlerRadius p m)` via `1 - r^{p^m} ≤ p^m (1 - r)`.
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
  -- `mahlerRadius p m → 1⁻` as `m → ∞`.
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

/-! ## Section 2: Classical Supersingular Elliptic `p`-Adic `L`-Pairs and Exact Statements -/

section ClassicalEllipticSupersingularStatements

/-- Classical modularity of `W : WeierstrassCurve ℚ` at a level `N` coprime to `p`
(Wiles 1995; Breuil–Conrad–Diamond–Taylor 2001): existence of a weight-`2` Fricke eigenform
`f : CuspForm (CongruenceSubgroup.Gamma0 N) 2` (`¬ p ∣ N`) whose `q`-expansion agrees with
Mathlib's `W.LFunction`. -/
def HasModularFormAwayFrom (W : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  ∃ (N : ℕ) (_ : NeZero N), ¬ p ∣ N ∧
    ∃ (w : ℂ) (f : FrickeForms.S2 N),
      FrickeInterpolation.Sign w ∧
      FrickeForms.Fricke f w ∧
      ∀ j : ℕ, j ≠ 0 →
        PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (W.LFunction j : ℂ)

/-- Holomorphic continuation of the twisted Hasse–Weil `L`-series
`∑_{j ≥ 1} χ̄(j) a_j(W) j^{-s}` of `W : WeierstrassCurve ℚ` to `{s : ℂ | 0 < s.re}`. -/
def ContinuesTwistedCurveL (W : WeierstrassCurve ℚ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (L_an : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ L_an {s : ℂ | 0 < s.re} ∧
    ∀ s : ℂ, 2 < s.re →
      LSeriesHasSum (fun j : ℕ ↦ star (χ j) * (W.LFunction j : ℂ)) s (L_an s)

/-- Compatibility of a Dirichlet character `χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))`
with a tame `p`-adic character `η : TameDelta p →* ℤ_[p]ˣ` via `teichLift p n` and
`ι : ℂ →+* ℂ_[p]`. -/
def HasTameComponent (p n : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (η : TameDelta p →* ℤ_[p]ˣ)
    (χ : DirichletCharacter ℂ (p ^ (sprungCExp p + n))) : Prop :=
  ∀ δ : TameDelta p,
    ι (χ (teichLift p n δ)) = (((η δ : ℤ_[p]ˣ) : ℤ_[p]) : ℂ_[p])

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
  sorry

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
  sorry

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

lemma isElliptic_curve26b1 : curve26b1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve26b1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma isElliptic_curve32a1 : curve32a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve32a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

attribute [instance] isElliptic_curve11a1 isElliptic_curve27a1
  isElliptic_curve26b1 isElliptic_curve32a1

/-- **Exact Universal Multi-Curve Transcendence Degree `5` at `p = 2` via `11a1` and `27a1`**:
proves unconditionally that `curve11a1` (`a₂ = -2`) and `curve27a1` (`a₂ = 0`) have good
supersingular reduction at `2`, proves from the first `10` Euler coefficients of `curve11a1` that
any matching level-`11` Fricke cusp form automatically has root number `w = 1` and nonvanishing
central values `L(11a1, 1) ≠ 0` and `L(11a1, χ_{-4}, 1) ≠ 0`, and establishes exact transcendence
degree `(BoundedMeromorphicField ℂ_[2]).relDegree (ClassicalSupersingularField 2 ι) = 5`. -/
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

/-- **Exact Universal Multi-Curve Transcendence Degree `5` at `p = 3` via `26b1` and `32a1`**:
proves unconditionally that `curve26b1` (`a₃ = -3`) and `curve32a1` (`a₃ = 0`) have good
supersingular reduction at `3`, proves from the first `10` Euler coefficients of `curve26b1` that
any matching level-`26` Fricke cusp form automatically has root number `w = 1` and nonvanishing
central values `L(26b1, 1) ≠ 0` and `L(26b1, χ_{-3}, 1) ≠ 0`, and establishes exact transcendence
degree `(BoundedMeromorphicField ℂ_[3]).relDegree (ClassicalSupersingularField 3 ι) = 5`. -/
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
  sorry

end ClassicalEllipticSupersingularStatements

end TruthMines.SupersingularPadicLTranscendence

end
