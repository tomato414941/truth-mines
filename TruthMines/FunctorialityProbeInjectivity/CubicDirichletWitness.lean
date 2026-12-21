module

public import TruthMines.FunctorialityProbeInjectivity.Defs
public import TruthMines.FunctorialityProbeInjectivity.SchwarzReflection
public import TruthMines.Core.NumberTheory.Arith.Place.QBot
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Unconditional Non-Real Cubic Dirichlet Character Separation Witness (`mod 7`)

Constructs the genuine finite-order non-real cubic Dirichlet character `χ₇ : DirichletCharacter ℂ 7`
(`χ₇(3) = e^{2πi/3}`, `χ₇(2) = e^{4πi/3} ≠ conj(χ₇(2))`, `‖χ₇(p)‖ = 1` for all primes `p ≠ 7`,
common ramified set `badPrimes = {7}`), builds unconditional shift-normalized
`PairCorrelationKernel` instances for `χ₇` and its contragredient `χ₇⁻¹` with trivial probe `1`
and `omitted = {7}`, and proves both symmetric-test indistinguishability and small-support `(-δ, δ)`
single-probe oriented separation, as well as `|𝒫| = 0` vacuity establishing `|𝒫| = 1` minimality.
-/

@[expose] public section
noncomputable section

namespace TruthMines.FunctorialityProbeInjectivity

open Polynomial BigOperators NumberField Filter Set
open scoped Topology Classical LSeries.notation
open TruthMines.Core.NumberTheory.Arith

/-! ## 1. Explicit non-real cubic root of unity and mod-7 cubic Dirichlet character -/

/-- Primitive third root of unity `ω = -1/2 + i √3 / 2`. -/
def cubeRootUnity : ℂ :=
  (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

lemma cubeRootUnity_sq :
    cubeRootUnity ^ 2 = (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  unfold cubeRootUnity
  have hsq : (((Real.sqrt 3 : ℝ) : ℂ) ^ 2) = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    ((-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2
        = (1 / 4 : ℂ) - ((((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4) -
            ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
    _ = (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
          rw [hsq]
          ring

lemma cubeRootUnity_conj : starRingEnd ℂ cubeRootUnity = cubeRootUnity ^ 2 := by
  rw [cubeRootUnity_sq]
  unfold cubeRootUnity
  simp [map_ofNat]
  ring

lemma cubeRootUnity_pow_three : cubeRootUnity ^ 3 = 1 := by
  have hsq : (((Real.sqrt 3 : ℝ) : ℂ) ^ 2) = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    cubeRootUnity ^ 3 = cubeRootUnity ^ 2 * cubeRootUnity := by ring
    _ = ((-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
          ((-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [cubeRootUnity_sq, cubeRootUnity]
    _ = (1 / 4 : ℂ) + ((((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4) := by
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
    _ = 1 := by
          rw [hsq]
          ring

lemma cubeRootUnity_pow_four : cubeRootUnity ^ 4 = cubeRootUnity := by
  calc
    cubeRootUnity ^ 4 = cubeRootUnity ^ 3 * cubeRootUnity := by ring
    _ = cubeRootUnity := by rw [cubeRootUnity_pow_three, one_mul]

lemma cubeRootUnity_im : cubeRootUnity.im = Real.sqrt 3 / 2 := by
  unfold cubeRootUnity
  simp

lemma cubeRootUnity_sq_im : (cubeRootUnity ^ 2).im = -(Real.sqrt 3 / 2) := by
  rw [cubeRootUnity_sq]
  simp

lemma cubeRootUnity_ne_one : cubeRootUnity ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [cubeRootUnity_im, Complex.one_im] at him
  have hpos : 0 < Real.sqrt 3 / 2 := by positivity
  linarith

lemma cubeRootUnity_sq_ne_one : cubeRootUnity ^ 2 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [cubeRootUnity_sq_im, Complex.one_im] at him
  have hpos : 0 < Real.sqrt 3 / 2 := by positivity
  linarith

lemma cubeRootUnity_sq_ne_self : cubeRootUnity ^ 2 ≠ cubeRootUnity := by
  intro h
  have him := congrArg Complex.im h
  rw [cubeRootUnity_sq_im, cubeRootUnity_im] at him
  have hpos : 0 < Real.sqrt 3 / 2 := by positivity
  linarith

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Underlying map of the mod-7 cubic Dirichlet character (`3 ↦ ω`, `2 ≡ 3^2 ↦ ω^2`). -/
def cubicChar7Fun (x : ZMod 7) : ℂ :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => cubeRootUnity ^ 2
  | 3 => cubeRootUnity
  | 4 => cubeRootUnity
  | 5 => cubeRootUnity ^ 2
  | _ => 1

/-- Explicit non-real cubic Dirichlet character modulo `7`. -/
def cubicChar7 : DirichletCharacter ℂ 7 where
  toFun := cubicChar7Fun
  map_one' := rfl
  map_mul' x y := by
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    unfold cubicChar7Fun
    rw [ZMod.val_mul]
    interval_cases x.val <;> interval_cases y.val <;>
      (simp only [Nat.reduceMul, Nat.reduceMod]
       try ring_nf
       try rw [cubeRootUnity_pow_three]
       try rw [cubeRootUnity_pow_four])
  map_nonunit' a ha := by
    by_cases h0 : a = 0
    · subst h0; rfl
    · exact False.elim (ha (isUnit_iff_ne_zero.mpr h0))

lemma cubicChar7_apply (x : ZMod 7) : cubicChar7 x = cubicChar7Fun x := rfl

lemma cubicChar7_ne_one : cubicChar7 ≠ 1 := by
  intro h
  have h2 : cubicChar7 (2 : ZMod 7) = (1 : DirichletCharacter ℂ 7) (2 : ZMod 7) := by
    rw [h]
  have hu : IsUnit (2 : ZMod 7) := isUnit_iff_ne_zero.mpr (by decide)
  rw [MulChar.one_apply hu] at h2
  exact cubeRootUnity_sq_ne_one h2

lemma cubicChar7_pow_three : cubicChar7 ^ 3 = 1 := by
  refine DFunLike.ext _ _ fun x => ?_
  by_cases h0 : x = 0
  · subst h0
    rw [MulChar.map_zero, MulChar.map_zero]
  · have hu : IsUnit x := isUnit_iff_ne_zero.mpr h0
    rw [cubicChar7.pow_apply' (by decide : 3 ≠ 0) x, MulChar.one_apply hu, cubicChar7_apply]
    have hx := ZMod.val_lt x
    have hval0 : x.val ≠ 0 := fun hv => h0 ((ZMod.val_eq_zero x).mp hv)
    unfold cubicChar7Fun
    interval_cases x.val
    · contradiction
    · norm_num
    · calc (cubeRootUnity ^ 2) ^ 3 = (cubeRootUnity ^ 3) ^ 2 := by ring
        _ = 1 := by rw [cubeRootUnity_pow_three]; norm_num
    · exact cubeRootUnity_pow_three
    · exact cubeRootUnity_pow_three
    · calc (cubeRootUnity ^ 2) ^ 3 = (cubeRootUnity ^ 3) ^ 2 := by ring
        _ = 1 := by rw [cubeRootUnity_pow_three]; norm_num
    · norm_num

lemma cubicChar7_sq_eq_inv : cubicChar7 ^ 2 = cubicChar7⁻¹ := by
  symm
  refine inv_eq_of_mul_eq_one_left ?_
  rw [← pow_succ, cubicChar7_pow_three]

lemma cubicChar7_inv_apply (x : ZMod 7) :
    (cubicChar7⁻¹ : DirichletCharacter ℂ 7) x = starRingEnd ℂ (cubicChar7 x) := by
  rw [← cubicChar7_sq_eq_inv, cubicChar7.pow_apply' two_ne_zero x, cubicChar7_apply]
  have hx := ZMod.val_lt x
  unfold cubicChar7Fun
  interval_cases x.val
  · simp
  · simp
  · change (cubeRootUnity ^ 2) ^ 2 = starRingEnd ℂ (cubeRootUnity ^ 2)
    rw [map_pow, cubeRootUnity_conj]
  · change cubeRootUnity ^ 2 = starRingEnd ℂ cubeRootUnity
    rw [cubeRootUnity_conj]
  · change cubeRootUnity ^ 2 = starRingEnd ℂ cubeRootUnity
    rw [cubeRootUnity_conj]
  · change (cubeRootUnity ^ 2) ^ 2 = starRingEnd ℂ (cubeRootUnity ^ 2)
    rw [map_pow, cubeRootUnity_conj]
  · simp

lemma cubicChar7_inv_ne_one : (cubicChar7⁻¹ : DirichletCharacter ℂ 7) ≠ 1 := by
  intro h
  exact cubicChar7_ne_one (inv_eq_one.mp h)

lemma cubicChar7_sq_ne_one : cubicChar7 ^ 2 ≠ 1 := by
  rw [cubicChar7_sq_eq_inv]
  exact cubicChar7_inv_ne_one

lemma cubicChar7_inv_sq_ne_one : (cubicChar7⁻¹ : DirichletCharacter ℂ 7) ^ 2 ≠ 1 := by
  have hsq : (cubicChar7⁻¹ : DirichletCharacter ℂ 7) ^ 2 = cubicChar7 := by
    rw [← cubicChar7_sq_eq_inv, ← pow_mul]
    have h4 : 2 * 2 = 3 + 1 := rfl
    rw [h4, pow_succ, cubicChar7_pow_three, one_mul]
  rw [hsq]
  exact cubicChar7_ne_one

lemma cubicChar7_norm_eq_one_of_prime {p : ℕ} (hp : Nat.Prime p) (hp7 : p ≠ 7) :
    ‖cubicChar7 (p : ZMod 7)‖ = 1 := by
  have hne : (p : ZMod 7) ≠ 0 := by
    intro h0
    have hdvd : 7 ∣ p := (ZMod.natCast_eq_zero_iff p 7).mp h0
    have h7p : Nat.Prime 7 := by decide
    exact hp7 ((Nat.prime_dvd_prime_iff_eq h7p hp).mp hdvd).symm
  have hu : IsUnit (p : ZMod 7) := isUnit_iff_ne_zero.mpr hne
  simpa using cubicChar7.unit_norm_eq_one hu.unit

lemma cubicChar7_two_ne_inv_two :
    cubicChar7 (2 : ZMod 7) ≠ (cubicChar7⁻¹ : DirichletCharacter ℂ 7) (2 : ZMod 7) := by
  rw [cubicChar7_inv_apply, cubicChar7_apply]
  change cubeRootUnity ^ 2 ≠ starRingEnd ℂ (cubeRootUnity ^ 2)
  rw [map_pow, cubeRootUnity_conj]
  have h4 : (cubeRootUnity ^ 2) ^ 2 = cubeRootUnity ^ 4 := by ring
  rw [h4, cubeRootUnity_pow_four]
  exact cubeRootUnity_sq_ne_self

/-! ## 2. Rank-1 `GlobalSatakeFamily ℚ 1` for mod-7 Dirichlet characters -/

/-- Rank-1 unramified Satake family over `ℚ` outside `{7}` attached to `χ : DirichletCharacter ℂ 7`. -/
def dirichletSatakeFamily7 (χ : DirichletCharacter ℂ 7) : GlobalSatakeFamily ℚ 1 where
  badPrimes := {7}
  satake v _ := χ (v.resPrime.val : ZMod 7)
  norm_lt_sqrt v _ _ := by
    have h1 : ‖χ (v.resPrime.val : ZMod 7)‖ ≤ 1 := χ.norm_le_one _
    have hq : 1 < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm v
    have hsq : (1 : ℝ) < Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) := by
      rw [Real.lt_sqrt zero_le_one]
      exact_mod_cast hq
    exact lt_of_le_of_lt h1 hsq

lemma dirichletSatakeFamily7_contragredient :
    (dirichletSatakeFamily7 cubicChar7).contragredient =
      dirichletSatakeFamily7 (cubicChar7⁻¹) := by
  unfold dirichletSatakeFamily7 GlobalSatakeFamily.contragredient
  congr 1
  ext v i
  exact (cubicChar7_inv_apply (v.resPrime.val : ZMod 7)).symm

lemma exists_unique_pPlaces_rat {p : ℕ} (hp : Nat.Prime p) :
    ∃ v : FinPlace ℚ, pPlaces ℚ p = {v} ∧ v.resPrime.val = p ∧ v.f = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := FinPlace.resPrime_surjective (K := ℚ) ⟨p, hp⟩
  have hval : v.resPrime.val = p := congrArg Subtype.val hv
  have hinj := FinPlace.resPrime_injective (K := ℚ) (Module.finrank_self ℚ)
  have hf1 : v.f = 1 := (mul_eq_one.mp (v.deg_one (Module.finrank_self ℚ))).2
  refine ⟨v, ?_, hval, hf1⟩
  ext w
  rw [mem_pPlaces, Finset.mem_singleton]
  constructor
  · intro hw
    exact hinj (Subtype.ext (hw.trans hval.symm))
  · rintro rfl
    exact hval

lemma dirichletSatakeFamily7_groupedTrace (χ : DirichletCharacter ℂ 7)
    {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    groupedSatakeTrace (dirichletSatakeFamily7 χ) p k = (χ (p : ZMod 7)) ^ k := by
  obtain ⟨v, hv_set, hv_p, hv_f⟩ := exists_unique_pPlaces_rat hp
  unfold groupedSatakeTrace localSatakeTrace dirichletSatakeFamily7
  rw [hv_set, Finset.sum_singleton, hv_f]
  simp [hv_p]

lemma dirichletSatakeFamily7_inducedPoly (χ : DirichletCharacter ℂ 7)
    {p : ℕ} (hp : Nat.Prime p) :
    inducedSatakePoly (dirichletSatakeFamily7 χ) p =
      1 - Polynomial.C (χ (p : ZMod 7)) * Polynomial.X := by
  obtain ⟨v, hv_set, hv_p, hv_f⟩ := exists_unique_pPlaces_rat hp
  unfold inducedSatakePoly dirichletSatakeFamily7
  rw [hv_set, Finset.prod_singleton, hv_f]
  simp [hv_p]

lemma cubicSatakeFamily7_inducedPoly_two_ne_contragredient :
    inducedSatakePoly (dirichletSatakeFamily7 cubicChar7) 2 ≠
      inducedSatakePoly (dirichletSatakeFamily7 cubicChar7).contragredient 2 := by
  rw [dirichletSatakeFamily7_contragredient,
    dirichletSatakeFamily7_inducedPoly cubicChar7 Nat.prime_two,
    dirichletSatakeFamily7_inducedPoly (cubicChar7⁻¹) Nat.prime_two]
  intro heq
  have hev := congrArg (Polynomial.eval (1 : ℂ)) heq
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_one] at hev
  exact cubicChar7_two_ne_inv_two (by linear_combination -hev)

/-! ## 3A. Higher prime-power (`k ≥ 2`) correction and Dirichlet series on `Re(s) > 1` -/

def higherPowCorrTerm (χ : DirichletCharacter ℂ 7) (s : ℂ) (pk : ℕ × ℕ) : ℂ :=
  if Nat.Prime pk.1 ∧ pk.1 ≠ 7 ∧ 2 ≤ pk.2 then
    ((pk.2 - 1 : ℕ) : ℂ) * ((Real.log pk.1 : ℂ) ^ 2) * (χ (pk.1 : ZMod 7)) ^ pk.2 *
      ((pk.1 : ℂ) ^ (-(pk.2 : ℂ) * s))
  else 0

def higherPowCorrMajorant (pk : ℕ × ℕ) : ℝ :=
  if Nat.Prime pk.1 ∧ 2 ≤ pk.2 then
    64 * (pk.1 : ℝ) ^ (-(11 / 8 : ℝ)) * ((2 : ℝ) ^ (-(11 / 16 : ℝ))) ^ (pk.2 - 2)
  else 0

lemma summable_higherPowCorrMajorant : Summable higherPowCorrMajorant := by
  have hp_sum : Summable (fun p : ℕ => 64 * (p : ℝ) ^ (-(11 / 8 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(11 / 8 : ℝ) < -1)).mul_left 64
  have hlt1 : (2 : ℝ) ^ (-(11 / 16 : ℝ)) < 1 := by
    calc
      (2 : ℝ) ^ (-(11 / 16 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
      _ = 1 := Real.rpow_zero 2
  have hk_sum : Summable (fun j : ℕ => ((2 : ℝ) ^ (-(11 / 16 : ℝ))) ^ j) :=
    summable_geometric_of_lt_one (by positivity) hlt1
  have hprod : Summable (fun pj : ℕ × ℕ =>
      (64 * (pj.1 : ℝ) ^ (-(11 / 8 : ℝ))) * (((2 : ℝ) ^ (-(11 / 16 : ℝ))) ^ pj.2)) :=
    Summable.mul_of_nonneg hp_sum hk_sum
      (fun _ => by positivity) (fun _ => by positivity)
  let emb : ℕ × ℕ → ℕ × ℕ := fun pk => (pk.1, pk.2 - 2)
  have hinj : Set.InjOn emb {pk : ℕ × ℕ | Nat.Prime pk.1 ∧ 2 ≤ pk.2} := by
    rintro ⟨p₁, k₁⟩ ⟨_, hk₁⟩ ⟨p₂, k₂⟩ ⟨_, hk₂⟩ h
    have h1 : p₁ = p₂ := (Prod.mk.inj h).1
    have h2 : k₁ - 2 = k₂ - 2 := (Prod.mk.inj h).2
    exact Prod.ext h1 (by omega)
  refine summable_of_sum_le
    (c := ∑' pj : ℕ × ℕ, (64 * (pj.1 : ℝ) ^ (-(11 / 8 : ℝ))) *
      (((2 : ℝ) ^ (-(11 / 16 : ℝ))) ^ pj.2))
    (fun pk => by unfold higherPowCorrMajorant; split_ifs <;> positivity)
    (fun F => ?_)
  let F' := F.filter (fun pk : ℕ × ℕ => Nat.Prime pk.1 ∧ 2 ≤ pk.2)
  have hsum_eq : ∑ pk ∈ F, higherPowCorrMajorant pk =
      ∑ pk ∈ F', (64 * (pk.1 : ℝ) ^ (-(11 / 8 : ℝ))) *
        (((2 : ℝ) ^ (-(11 / 16 : ℝ))) ^ (pk.2 - 2)) := by
    dsimp [higherPowCorrMajorant, F']
    rw [Finset.sum_filter]
  have hinj' : Set.InjOn emb (F' : Set (ℕ × ℕ)) :=
    hinj.mono fun x hx => (Finset.mem_filter.mp hx).2
  rw [hsum_eq, ← Finset.sum_image (g := emb)
    (f := fun pj : ℕ × ℕ => (64 * (pj.1 : ℝ) ^ (-(11 / 8 : ℝ))) *
      (((2 : ℝ) ^ (-(11 / 16 : ℝ))) ^ pj.2)) hinj']
  exact hprod.sum_le_tsum (F'.image emb) (fun _ _ => by positivity)

lemma norm_higherPowCorrTerm_le (χ : DirichletCharacter ℂ 7) {s : ℂ} (hs : 15 / 16 ≤ s.re)
    (pk : ℕ × ℕ) :
    ‖higherPowCorrTerm χ s pk‖ ≤ higherPowCorrMajorant pk := by
  unfold higherPowCorrTerm
  by_cases hc : Nat.Prime pk.1 ∧ pk.1 ≠ 7 ∧ 2 ≤ pk.2
  · rw [ite_eq_left hc]
    rcases pk with ⟨p, k⟩
    dsimp only at hc ⊢
    rcases hc with ⟨hp, _, hk⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_ge_two : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by linarith
    let valX : ℝ := ((p ^ k : ℕ) : ℝ)
    have hX_eq : valX = (p : ℝ) ^ (k : ℝ) := by
      change ((p ^ k : ℕ) : ℝ) = (p : ℝ) ^ (k : ℝ)
      rw [Nat.cast_pow, Real.rpow_natCast]
    have hX_ge_one : 1 ≤ valX := by
      change (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ)
      exact_mod_cast Nat.one_le_pow k p hp.pos
    have hX_pos : 0 < valX := lt_of_lt_of_le zero_lt_one hX_ge_one
    have hklog_bd : ((k - 1 : ℕ) : ℝ) * (Real.log p) ^ 2 ≤ 64 * valX ^ (1 / 4 : ℝ) := by
      have hlogX : Real.log valX = (k : ℝ) * Real.log p := by
        change Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log p
        rw [Nat.cast_pow, Real.log_pow]
      have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hcast]
        nlinarith
      calc
        ((k - 1 : ℕ) : ℝ) * (Real.log p) ^ 2 ≤ (k : ℝ) ^ 2 * (Real.log p) ^ 2 :=
          mul_le_mul_of_nonneg_right hkm1 (sq_nonneg _)
        _ = (Real.log valX) ^ 2 := by rw [hlogX]; ring
        _ ≤ 64 * valX ^ (1 / 4 : ℝ) := log_sq_le_sixty_four_rpow_quarter hX_ge_one
    have hχ_bd : ‖(χ (p : ZMod 7)) ^ k‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _)
    have hcpow_bd : ‖(p : ℂ) ^ (-(k : ℂ) * s)‖ ≤ valX ^ (-(15 / 16 : ℝ)) := by
      have hcast_p : (p : ℂ) = ((p : ℝ) : ℂ) := rfl
      rw [hcast_p, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      have hre : (-(k : ℂ) * s).re = (k : ℝ) * (-s.re) := by simp
      rw [hre, Real.rpow_mul hp_pos.le, ← hX_eq]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge_one (by linarith)
    have hX_split : valX ^ (1 / 4 : ℝ) * valX ^ (-(15 / 16 : ℝ)) ≤
        (p : ℝ) ^ (-(11 / 8 : ℝ)) * (((2 : ℝ) ^ (-(11 / 16 : ℝ))) ^ (k - 2)) := by
      rw [← Real.rpow_add hX_pos]
      have hexp : (1 / 4 : ℝ) + -(15 / 16 : ℝ) = -(11 / 16 : ℝ) := by norm_num
      rw [hexp, hX_eq, ← Real.rpow_mul hp_pos.le]
      have hk_split : (k : ℝ) * (-(11 / 16 : ℝ)) =
          (-(11 / 8 : ℝ)) + (-(11 / 16 : ℝ)) * ((k - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk]
        push_cast
        ring
      rw [hk_split, Real.rpow_add hp_pos, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hp_pos.le _)
      refine pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _) ?_ (k - 2)
      exact Real.rpow_le_rpow_of_nonpos zero_lt_two hp_ge_two (by norm_num)
    have hmaj : higherPowCorrMajorant (p, k) =
        64 * (p : ℝ) ^ (-(11 / 8 : ℝ)) * (((2 : ℝ) ^ (-(11 / 16 : ℝ))) ^ (k - 2)) := by
      unfold higherPowCorrMajorant
      rw [ite_eq_left ⟨hp, hk⟩]
    rw [hmaj, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hp_ge_one)]
    have h1 : ((k - 1 : ℕ) : ℝ) * (Real.log p) ^ 2 * ‖(χ (p : ZMod 7)) ^ k‖ ≤
        (64 * valX ^ (1 / 4 : ℝ)) * 1 :=
      mul_le_mul hklog_bd hχ_bd (norm_nonneg _) (by positivity)
    have h2 : ((k - 1 : ℕ) : ℝ) * (Real.log p) ^ 2 * ‖(χ (p : ZMod 7)) ^ k‖ *
        ‖(p : ℂ) ^ (-(k : ℂ) * s)‖ ≤
        ((64 * valX ^ (1 / 4 : ℝ)) * 1) * valX ^ (-(15 / 16 : ℝ)) :=
      mul_le_mul h1 hcpow_bd (norm_nonneg _) (by positivity)
    calc
      ((k - 1 : ℕ) : ℝ) * (Real.log p) ^ 2 * ‖(χ (p : ZMod 7)) ^ k‖ *
          ‖(p : ℂ) ^ (-(k : ℂ) * s)‖
          ≤ 64 * (valX ^ (1 / 4 : ℝ) * valX ^ (-(15 / 16 : ℝ))) := by linarith
      _ ≤ 64 * ((p : ℝ) ^ (-(11 / 8 : ℝ)) * (((2 : ℝ) ^ (-(11 / 16 : ℝ))) ^ (k - 2))) :=
          mul_le_mul_of_nonneg_left hX_split (by norm_num)
      _ = 64 * (p : ℝ) ^ (-(11 / 8 : ℝ)) * (((2 : ℝ) ^ (-(11 / 16 : ℝ))) ^ (k - 2)) := by ring
  · rw [ite_eq_right hc, norm_zero]
    unfold higherPowCorrMajorant
    split_ifs <;> positivity

def higherPowCorr (χ : DirichletCharacter ℂ 7) (s : ℂ) : ℂ :=
  ∑' pk : ℕ × ℕ, higherPowCorrTerm χ s pk

lemma differentiableOn_higherPowCorr (χ : DirichletCharacter ℂ 7) :
    DifferentiableOn ℂ (higherPowCorr χ) {s : ℂ | 15 / 16 < s.re} := by
  refine Complex.differentiableOn_tsum_of_summable_norm summable_higherPowCorrMajorant
    (fun pk => ?_) (isOpen_lt continuous_const Complex.continuous_re)
    (fun pk s hs => norm_higherPowCorrTerm_le χ (le_of_lt hs) pk)
  unfold higherPowCorrTerm
  by_cases hc : Nat.Prime pk.1 ∧ pk.1 ≠ 7 ∧ 2 ≤ pk.2
  · simp only [ite_eq_left hc]
    have hp_ne : (pk.1 : ℂ) ≠ 0 := by exact_mod_cast hc.1.ne_zero
    have heq : (fun s : ℂ => ((pk.2 - 1 : ℕ) : ℂ) * ((Real.log pk.1 : ℂ) ^ 2) *
        (χ (pk.1 : ZMod 7)) ^ pk.2 * ((pk.1 : ℂ) ^ (-(pk.2 : ℂ) * s))) =
        (fun s : ℂ => ((pk.2 - 1 : ℕ) : ℂ) * ((Real.log pk.1 : ℂ) ^ 2) *
        (χ (pk.1 : ZMod 7)) ^ pk.2 * Complex.exp (Complex.log (pk.1 : ℂ) * (-(pk.2 : ℂ) * s))) := by
      ext s
      rw [Complex.cpow_def_of_ne_zero hp_ne]
    rw [heq]
    fun_prop
  · simp only [ite_eq_right hc]
    exact differentiableOn_const 0

lemma norm_higherPowCorr_le (χ : DirichletCharacter ℂ 7) {s : ℂ} (hs : 15 / 16 ≤ s.re) :
    ‖higherPowCorr χ s‖ ≤ ∑' pk : ℕ × ℕ, higherPowCorrMajorant pk := by
  have hsum_norm : Summable (fun pk => ‖higherPowCorrTerm χ s pk‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun pk => norm_higherPowCorrTerm_le χ hs pk) summable_higherPowCorrMajorant
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (Summable.tsum_le_tsum (fun pk => norm_higherPowCorrTerm_le χ hs pk)
      hsum_norm summable_higherPowCorrMajorant)

lemma deriv_logDeriv_LFunction_eq_LSeries (χ : DirichletCharacter ℂ 7) {s : ℂ} (hs : 1 < s.re) :
    deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s =
      L (LSeries.logMul (↗χ * ↗ArithmeticFunction.vonMangoldt)) s := by
  have hev : (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) =ᶠ[𝓝 s]
      (fun w : ℂ => - L (↗χ * ↗ArithmeticFunction.vonMangoldt) w) := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with w hw
    have hL_eq : χ.LFunction =ᶠ[𝓝 w] L ↗χ := by
      filter_upwards [hopen.mem_nhds hw] with z hz
      exact χ.LFunction_eq_LSeries hz
    rw [hL_eq.deriv.eq_of_nhds, χ.LFunction_eq_LSeries hw,
      DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hw]
    ring
  rw [hev.deriv.eq_of_nhds, deriv.fun_neg]
  let r : ℝ := (1 + s.re) / 2
  have hr1 : 1 < (r : ℂ).re := by simp [r]; linarith
  have hsum_r : LSeriesSummable (↗χ * ↗ArithmeticFunction.vonMangoldt) (r : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hr1
  have habs : LSeries.abscissaOfAbsConv (↗χ * ↗ArithmeticFunction.vonMangoldt) < s.re := by
    refine lt_of_le_of_lt hsum_r.abscissaOfAbsConv_le ?_
    simp [r]
    exact_mod_cast (by linarith : (1 + s.re) / 2 < s.re)
  rw [LSeries_deriv habs, neg_neg]

lemma kernelDirichlet_hasSum_of_LFunction (χ : DirichletCharacter ℂ 7) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun pk : ℕ × ℕ =>
      if Nat.Prime pk.1 ∧ pk.1 ∉ ({7} : Finset ℕ) ∧ 1 ≤ pk.2 then
        ((Real.log pk.1 : ℂ) ^ 2) * ((χ (pk.1 : ZMod 7)) ^ pk.2) *
          (starRingEnd ℂ (1 : ℂ)) ^ pk.2 *
          ((pk.1 : ℂ) ^ (-(pk.2 : ℂ) * s))
      else 0)
      ((deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s - higherPowCorr χ s) +
        (0 : ℂ) / (s - 1) ^ 2) := by
  let r : ℝ := (1 + s.re) / 2
  have hr1 : 1 < (r : ℂ).re := by simp [r]; linarith
  have hsum_r : LSeriesSummable (↗χ * ↗ArithmeticFunction.vonMangoldt) (r : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hr1
  have habs : LSeries.abscissaOfAbsConv (↗χ * ↗ArithmeticFunction.vonMangoldt) < s.re := by
    refine lt_of_le_of_lt hsum_r.abscissaOfAbsConv_le ?_
    simp [r]
    exact_mod_cast (by linarith : (1 + s.re) / 2 < s.re)
  have hL_summable : LSeriesSummable
      (LSeries.logMul (↗χ * ↗ArithmeticFunction.vonMangoldt)) s :=
    LSeriesSummable_logMul_of_lt_re habs
  have hL_hasSum : HasSum
      (LSeries.term (LSeries.logMul (↗χ * ↗ArithmeticFunction.vonMangoldt)) s)
      (deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s) := by
    rw [deriv_logDeriv_LFunction_eq_LSeries χ hs]
    exact hL_summable.hasSum
  let S_pp := {pk : ℕ × ℕ // Nat.Prime pk.1 ∧ 1 ≤ pk.2}
  let emb : S_pp → ℕ := fun u => u.1.1 ^ u.1.2
  have hemb_inj : Function.Injective emb := fun u v huv =>
    Subtype.ext (prime_pow_inj_pair u.2.1 u.2.2 v.2.1 v.2.2 huv)
  have hvanish_nonpp : ∀ n ∉ Set.range emb,
      LSeries.term (LSeries.logMul (↗χ * ↗ArithmeticFunction.vonMangoldt)) s n = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [LSeries.term_of_ne_zero hn0]
      have hnot_pp : ¬ IsPrimePow n := by
        intro hpp
        obtain ⟨p, k, hp, hk_pos, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
        exact hn ⟨⟨(p, k), hp, hk_pos⟩, hpk⟩
      have hΛ0 : ArithmeticFunction.vonMangoldt n = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot_pp
      simp [LSeries.logMul, hΛ0]
  have hpull := (Function.Injective.hasSum_iff hemb_inj hvanish_nonpp).mpr hL_hasSum
  let fullTerm : ℕ × ℕ → ℂ := fun pk =>
    if Nat.Prime pk.1 ∧ pk.1 ≠ 7 ∧ 1 ≤ pk.2 then
      (pk.2 : ℂ) * ((Real.log pk.1 : ℂ) ^ 2) * ((χ (pk.1 : ZMod 7)) ^ pk.2) *
        ((pk.1 : ℂ) ^ (-(pk.2 : ℂ) * s))
    else 0
  have hpull_eq : HasSum (fun u : S_pp => fullTerm u.1)
      (deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s) := by
    refine hpull.congr_fun fun u => ?_
    rcases u with ⟨⟨p, k⟩, hp, hk⟩
    dsimp [emb, fullTerm] at *
    have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    rw [LSeries.term_of_ne_zero hpk_ne]
    by_cases hp7 : p = 7
    · subst hp7
      have hc : ¬(Nat.Prime 7 ∧ (7 : ℕ) ≠ 7 ∧ 1 ≤ k) := by simp
      rw [ite_eq_right hc]
      dsimp [LSeries.logMul]
      have hχ7k : χ ((7 ^ k : ℕ) : ZMod 7) = 0 := by
        rw [Nat.cast_pow, map_pow, ZMod.natCast_self 7, MulChar.map_zero,
          zero_pow (by omega : k ≠ 0)]
      rw [hχ7k]
      ring
    · have hc : Nat.Prime p ∧ p ≠ 7 ∧ 1 ≤ k := ⟨hp, hp7, hk⟩
      rw [ite_eq_left hc]
      have hlog_pk : Complex.log ((p ^ k : ℕ) : ℂ) = (k : ℂ) * (Real.log p : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _),
          Nat.cast_pow, Real.log_pow]
        push_cast
        rfl
      have hlog_p : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
      have hΛ_pk : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hcpow_inv : (((p ^ k : ℕ) : ℂ) ^ s)⁻¹ = (p : ℂ) ^ (-(k : ℂ) * s) := by
        have hp_ne_c : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hpk_ne_c : ((p ^ k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpk_ne
        rw [Complex.cpow_def_of_ne_zero hpk_ne_c, Complex.cpow_def_of_ne_zero hp_ne_c,
          hlog_pk, hlog_p, ← Complex.exp_neg]
        congr 1
        ring
      dsimp [LSeries.logMul]
      rw [hlog_pk, Nat.cast_pow, map_pow, hΛ_pk, div_eq_mul_inv, hcpow_inv]
      ring
  have hfull_hasSum : HasSum fullTerm
      (deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s) := by
    refine (Function.Injective.hasSum_iff Subtype.val_injective ?_).mp hpull_eq
    intro pk hpk
    dsimp [fullTerm]
    have hc : ¬(Nat.Prime pk.1 ∧ pk.1 ≠ 7 ∧ 1 ≤ pk.2) := by
      rintro ⟨hp, _, hk⟩
      exact hpk ⟨⟨pk, hp, hk⟩, rfl⟩
    exact ite_eq_right hc
  have hcorr_summable : Summable (higherPowCorrTerm χ s) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun pk => norm_higherPowCorrTerm_le χ (by linarith : (15 / 16 : ℝ) ≤ s.re) pk)
      summable_higherPowCorrMajorant)
  have hcorr_hasSum : HasSum (higherPowCorrTerm χ s) (higherPowCorr χ s) :=
    hcorr_summable.hasSum
  replace hsub := hfull_hasSum.sub hcorr_hasSum
  have hrhs_eq : deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s - higherPowCorr χ s =
      (deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s - higherPowCorr χ s) +
        (0 : ℂ) / (s - 1) ^ 2 := by ring
  rw [hrhs_eq] at hsub
  refine hsub.congr_fun fun pk => ?_
  dsimp [fullTerm, higherPowCorrTerm]
  simp only [Finset.mem_singleton, map_one, one_pow, mul_one]
  by_cases hc1 : Nat.Prime pk.1 ∧ pk.1 ≠ 7 ∧ 1 ≤ pk.2
  · rw [ite_eq_left hc1]
    by_cases hk2 : 2 ≤ pk.2
    · have hc2 : Nat.Prime pk.1 ∧ pk.1 ≠ 7 ∧ 2 ≤ pk.2 := ⟨hc1.1, hc1.2.1, hk2⟩
      rw [ite_eq_left hc2, ite_eq_left hc1, Nat.cast_sub hc1.2.2, Nat.cast_one]
      ring
    · have hc2 : ¬(Nat.Prime pk.1 ∧ pk.1 ≠ 7 ∧ 2 ≤ pk.2) := fun h => hk2 h.2.2
      have hk_eq1 : pk.2 = 1 := by omega
      rw [ite_eq_right hc2, ite_eq_left hc1, hk_eq1]
      simp
  · have hc2 : ¬(Nat.Prime pk.1 ∧ pk.1 ≠ 7 ∧ 2 ≤ pk.2) := fun h =>
      hc1 ⟨h.1, h.2.1, by omega⟩
    rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc1, sub_zero]

/-! ## 3B. Mod-7 grouped series and `O(1 + ‖s‖)` vertical growth of `χ.LFunction` on `Re(s) > 9/16` -/

lemma sum_mod7_shift_eq_zero {χ : DirichletCharacter ℂ 7} (hχ : χ ≠ 1) :
    ∑ j : Fin 7, χ ((j.val + 1 : ℕ) : ZMod 7) = 0 := by
  have hinj : Function.Injective (fun j : Fin 7 => ((j.val + 1 : ℕ) : ZMod 7)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; revert hij; decide)
  have hbij : Function.Bijective (fun j : Fin 7 => ((j.val + 1 : ℕ) : ZMod 7)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  rw [Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)]
  exact MulChar.sum_eq_zero_of_ne_one hχ

def mod7Block (χ : DirichletCharacter ℂ 7) (s : ℂ) (m : ℕ) : ℂ :=
  ∑ j : Fin 7, χ ((j.val + 1 : ℕ) : ZMod 7) * (((7 * m + j.val + 1 : ℕ) : ℂ) ^ (-s))

lemma mod7Block_eq_sub {χ : DirichletCharacter ℂ 7} (hχ : χ ≠ 1) (s : ℂ) (m : ℕ) :
    mod7Block χ s m = ∑ j : Fin 7, χ ((j.val + 1 : ℕ) : ZMod 7) *
      ((((7 * m + j.val + 1 : ℕ) : ℂ) ^ (-s)) - (((7 * m + 1 : ℕ) : ℂ) ^ (-s))) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mod7_shift_eq_zero hχ,
    zero_mul, sub_zero]
  rfl

lemma norm_nat_cpow_sub_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {s : ℂ} (hs : 9 / 16 < s.re) :
    ‖(b : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤
      (‖s‖ * (a : ℝ) ^ (-(25 / 16 : ℝ))) * ((b : ℝ) - (a : ℝ)) := by
  let φ : ℝ → ℂ := fun t => Complex.exp ((-s) * (Real.log t : ℂ))
  have hφ_nat : ∀ n : ℕ, 1 ≤ n → φ (n : ℝ) = (n : ℂ) ^ (-s) := by
    intro n hn
    dsimp [φ]
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg n), mul_comm]
  rw [← hφ_nat b (le_trans ha hab), ← hφ_nat a ha]
  have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha_ge_one : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hderiv : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      HasDerivWithinAt φ (Complex.exp ((-s) * (Real.log t : ℂ)) * ((-s) * ((t⁻¹ : ℝ) : ℂ)))
        (Set.Icc (a : ℝ) (b : ℝ)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ha_ge_one.trans ht.1)
    have hd1 : HasDerivAt (fun u : ℝ => (Real.log u : ℂ)) ((t⁻¹ : ℝ) : ℂ) t := by
      have hlog := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log ht_pos.ne')
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine ((Complex.continuous_ofReal.tendsto (t⁻¹)).comp hlog).congr fun h => ?_
      dsimp
      push_cast
      rfl
    have hd2 : HasDerivAt (fun u : ℝ => (-s) * (Real.log u : ℂ))
        ((-s) * ((t⁻¹ : ℝ) : ℂ)) t := hd1.const_mul (-s)
    exact (hd2.cexp).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      ‖Complex.exp ((-s) * (Real.log t : ℂ)) * ((-s) * ((t⁻¹ : ℝ) : ℂ))‖ ≤
        ‖s‖ * (a : ℝ) ^ (-(25 / 16 : ℝ)) := by
    intro t ht
    have ht_ge_one : 1 ≤ t := ha_ge_one.trans ht.1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge_one
    rw [norm_mul, Complex.norm_exp, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hre : ((-s) * (Real.log t : ℂ)).re = -s.re * Real.log t := by simp
    have hexp_eq : Real.exp (-s.re * Real.log t) = t ^ (-s.re) := by
      rw [Real.rpow_def_of_pos ht_pos]
      ring_nf
    have hinv_eq : t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one t).symm
    rw [hre, hexp_eq, hinv_eq]
    have hcomb : t ^ (-s.re) * (‖s‖ * t ^ (-1 : ℝ)) = ‖s‖ * t ^ (-s.re + -1) := by
      rw [mul_left_comm, ← Real.rpow_add ht_pos]
    rw [hcomb]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    calc
      t ^ (-s.re + -1) ≤ t ^ (-(25 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge_one (by linarith)
      _ ≤ (a : ℝ) ^ (-(25 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one ha_ge_one) ht.1 (by norm_num)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (a : ℝ) (b : ℝ)) (left_mem_Icc.mpr hab_r) (right_mem_Icc.mpr hab_r)
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab_r)] at hmvt

lemma norm_mod7Block_le {χ : DirichletCharacter ℂ 7} (hχ : χ ≠ 1) {s : ℂ} (hs : 9 / 16 < s.re)
    (m : ℕ) :
    ‖mod7Block χ s m‖ ≤
      (if m = 0 then (7 : ℝ) else 0) + 42 * ‖s‖ * (m : ℝ) ^ (-(25 / 16 : ℝ)) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [ ↓reduceIte, Nat.cast_zero]
    have h0_nonneg : 0 ≤ 42 * ‖s‖ * (0 : ℝ) ^ (-(25 / 16 : ℝ)) := by positivity
    have hle7 : ‖mod7Block χ s 0‖ ≤ 7 := by
      unfold mod7Block
      refine (norm_sum_le _ _).trans ?_
      have hcard : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
      calc
        ∑ j : Fin 7, ‖χ ((j.val + 1 : ℕ) : ZMod 7) * (((7 * 0 + j.val + 1 : ℕ) : ℂ) ^ (-s))‖
            ≤ ∑ _j : Fin 7, (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul]
              have h1 : ‖χ ((j.val + 1 : ℕ) : ZMod 7)‖ ≤ 1 := χ.norm_le_one _
              have hj_pos : (0 : ℝ) < ((7 * 0 + j.val + 1 : ℕ) : ℝ) := by positivity
              have hj_ge1 : (1 : ℝ) ≤ ((7 * 0 + j.val + 1 : ℕ) : ℝ) :=
                by exact_mod_cast (by omega : 1 ≤ 7 * 0 + j.val + 1)
              have h2 : ‖(((7 * 0 + j.val + 1 : ℕ) : ℂ) ^ (-s))‖ ≤ 1 := by
                have hcast : ((7 * 0 + j.val + 1 : ℕ) : ℂ) =
                    (((7 * 0 + j.val + 1 : ℕ) : ℝ) : ℂ) := rfl
                rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hj_pos]
                calc
                  ((7 * 0 + j.val + 1 : ℕ) : ℝ) ^ ((-s).re)
                      ≤ ((7 * 0 + j.val + 1 : ℕ) : ℝ) ^ (0 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le hj_ge1 (by simp; linarith)
                  _ = 1 := Real.rpow_zero _
              calc
                ‖χ ((j.val + 1 : ℕ) : ZMod 7)‖ * ‖(((7 * 0 + j.val + 1 : ℕ) : ℂ) ^ (-s))‖
                    ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
        _ = 7 := by simp
    linarith
  · rw [ite_eq_right hm0, zero_add, mod7Block_eq_sub hχ s m]
    have hm1 : 1 ≤ m := by omega
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j : Fin 7, ‖χ ((j.val + 1 : ℕ) : ZMod 7) *
          ((((7 * m + j.val + 1 : ℕ) : ℂ) ^ (-s)) - (((7 * m + 1 : ℕ) : ℂ) ^ (-s)))‖
          ≤ ∑ _j : Fin 7, (6 * ‖s‖ * (m : ℝ) ^ (-(25 / 16 : ℝ))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            have h1 : ‖χ ((j.val + 1 : ℕ) : ZMod 7)‖ ≤ 1 := χ.norm_le_one _
            have hsub := norm_nat_cpow_sub_le (a := 7 * m + 1) (b := 7 * m + j.val + 1)
              (by omega) (by omega) hs
            have hm_le_a : (m : ℝ) ≤ ((7 * m + 1 : ℕ) : ℝ) :=
              by exact_mod_cast (by omega : m ≤ 7 * m + 1)
            have hrpow_le : ((7 * m + 1 : ℕ) : ℝ) ^ (-(25 / 16 : ℝ)) ≤
                (m : ℝ) ^ (-(25 / 16 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hm_le_a (by norm_num)
            have hdiff_le : ((7 * m + j.val + 1 : ℕ) : ℝ) - ((7 * m + 1 : ℕ) : ℝ) ≤ 6 := by
              have hj_lt : j.val < 7 := j.isLt
              have hj_le : (j.val : ℝ) ≤ 6 := by exact_mod_cast (by omega : j.val ≤ 6)
              push_cast
              linarith
            have h2 : ‖(((7 * m + j.val + 1 : ℕ) : ℂ) ^ (-s)) - (((7 * m + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
                6 * ‖s‖ * (m : ℝ) ^ (-(25 / 16 : ℝ)) := by
              calc
                ‖(((7 * m + j.val + 1 : ℕ) : ℂ) ^ (-s)) - (((7 * m + 1 : ℕ) : ℂ) ^ (-s))‖
                    ≤ (‖s‖ * ((7 * m + 1 : ℕ) : ℝ) ^ (-(25 / 16 : ℝ))) *
                        (((7 * m + j.val + 1 : ℕ) : ℝ) - ((7 * m + 1 : ℕ) : ℝ)) := hsub
                _ ≤ (‖s‖ * (m : ℝ) ^ (-(25 / 16 : ℝ))) * 6 := by
                      refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg s))
                        hdiff_le ?_ (by positivity)
                      have hle_ab : ((7 * m + 1 : ℕ) : ℝ) ≤ ((7 * m + j.val + 1 : ℕ) : ℝ) :=
                        by exact_mod_cast (by omega : 7 * m + 1 ≤ 7 * m + j.val + 1)
                      linarith
                _ = 6 * ‖s‖ * (m : ℝ) ^ (-(25 / 16 : ℝ)) := by ring
            calc
              ‖χ ((j.val + 1 : ℕ) : ZMod 7)‖ *
                  ‖(((7 * m + j.val + 1 : ℕ) : ℂ) ^ (-s)) - (((7 * m + 1 : ℕ) : ℂ) ^ (-s))‖
                  ≤ 1 * (6 * ‖s‖ * (m : ℝ) ^ (-(25 / 16 : ℝ))) :=
                    mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              _ = 6 * ‖s‖ * (m : ℝ) ^ (-(25 / 16 : ℝ)) := one_mul _
      _ = 42 * ‖s‖ * (m : ℝ) ^ (-(25 / 16 : ℝ)) := by
            simp
            ring

def mod7Series (χ : DirichletCharacter ℂ 7) (s : ℂ) : ℂ :=
  ∑' m : ℕ, mod7Block χ s m

lemma summable_mod7Majorant (B : ℝ) :
    Summable (fun m : ℕ => (if m = 0 then (7 : ℝ) else 0) +
      42 * B * (m : ℝ) ^ (-(25 / 16 : ℝ))) :=
  (hasSum_ite_eq (0 : ℕ) (7 : ℝ)).summable.add
    ((Real.summable_nat_rpow.mpr (by norm_num : -(25 / 16 : ℝ) < -1)).mul_left (42 * B))

lemma differentiableOn_mod7Series {χ : DirichletCharacter ℂ 7} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (mod7Series χ) {s : ℂ | 9 / 16 < s.re} := by
  have hU_open : IsOpen {s : ℂ | 9 / 16 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  intro s₀ hs₀
  let V : Set ℂ := {s : ℂ | 9 / 16 < s.re} ∩ Metric.ball s₀ 1
  have hV_open : IsOpen V := hU_open.inter Metric.isOpen_ball
  have hs₀V : s₀ ∈ V := ⟨hs₀, Metric.mem_ball_self zero_lt_one⟩
  have hdiffV : DifferentiableOn ℂ (mod7Series χ) V := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_mod7Majorant (‖s₀‖ + 1))
      (fun m => ?_) hV_open (fun m s hsV => ?_)
    · unfold mod7Block
      refine DifferentiableOn.fun_sum fun j _ => ?_
      have hn_ne : ((7 * m + j.val + 1 : ℕ) : ℂ) ≠ 0 :=
        by exact_mod_cast (by omega : 7 * m + j.val + 1 ≠ 0)
      have heq : (fun s : ℂ => χ ((j.val + 1 : ℕ) : ZMod 7) *
          (((7 * m + j.val + 1 : ℕ) : ℂ) ^ (-s))) =
          (fun s : ℂ => χ ((j.val + 1 : ℕ) : ZMod 7) *
            Complex.exp (Complex.log ((7 * m + j.val + 1 : ℕ) : ℂ) * (-s))) := by
        ext s
        rw [Complex.cpow_def_of_ne_zero hn_ne]
      rw [heq]
      fun_prop
    · have h1 := norm_mod7Block_le hχ hsV.1 m
      have hnorm_le : ‖s‖ ≤ ‖s₀‖ + 1 := by
        have hlt : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hsV.2
        have htri : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_le_norm_sub_add s s₀
        linarith
      have hmul : 42 * ‖s‖ * (m : ℝ) ^ (-(25 / 16 : ℝ)) ≤
          42 * (‖s₀‖ + 1) * (m : ℝ) ^ (-(25 / 16 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (by linarith) ?_
        exact Real.rpow_nonneg (Nat.cast_nonneg m) _
      linarith
  exact (hdiffV.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

lemma mod7Series_eq_LFunction_of_one_lt_re (χ : DirichletCharacter ℂ 7) {s : ℂ} (hs : 1 < s.re) :
    mod7Series χ s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  have hL : LSeriesSummable ↗χ s :=
    (DirichletCharacter.LSeriesSummable_iff (by decide : 7 ≠ 0) χ).mpr hs
  let f : ℕ → ℂ := LSeries.term ↗χ s
  let emb7 : ℕ × Fin 7 → ℕ := fun mj => 7 * mj.1 + mj.2.val + 1
  have hemb7_inj : Function.Injective emb7 := by
    rintro ⟨m₁, j₁, hj₁⟩ ⟨m₂, j₂, hj₂⟩ h
    dsimp [emb7] at h
    have hm : m₁ = m₂ := by omega
    have hj : j₁ = j₂ := by omega
    subst hm hj
    rfl
  have hvanish : ∀ n ∉ Set.range emb7, f n = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp [f]
    · exfalso
      refine hn ⟨((n - 1) / 7, ⟨(n - 1) % 7, Nat.mod_lt _ (by decide)⟩), ?_⟩
      dsimp [emb7]
      omega
  have hpull_hasSum : HasSum (fun mj : ℕ × Fin 7 => f (emb7 mj)) (L ↗χ s) :=
    (Function.Injective.hasSum_iff hemb7_inj hvanish).mpr hL.hasSum
  have hpull_sum : Summable (fun mj : ℕ × Fin 7 => f (emb7 mj)) := hpull_hasSum.summable
  rw [← hpull_hasSum.tsum_eq,
    Summable.tsum_prod' hpull_sum (fun m => (hasSum_fintype _).summable)]
  unfold mod7Series mod7Block
  refine tsum_congr fun m => ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [f, emb7]
  rw [LSeries.term_of_ne_zero (by omega : 7 * m + j.val + 1 ≠ 0)]
  have hzmod : ((7 * m + j.val + 1 : ℕ) : ZMod 7) = ((j.val + 1 : ℕ) : ZMod 7) := by
    push_cast
    rw [show (7 : ZMod 7) = 0 by decide]
    ring
  rw [hzmod, div_eq_mul_inv, ← Complex.cpow_neg]

lemma LFunction_linear_bound {χ : DirichletCharacter ℂ 7} (hχ : χ ≠ 1) :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ s : ℂ, 9 / 16 < s.re → ‖χ.LFunction s‖ ≤ C_L * (1 + ‖s‖) := by
  let U : Set ℂ := {s : ℂ | 9 / 16 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change (9 / 16 : ℝ) < (a • x + b • y).re
    change (9 / 16 : ℝ) < x.re at hx
    change (9 / 16 : ℝ) < y.re at hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have h1 : a * (9 / 16 : ℝ) < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * (9 / 16 : ℝ) ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have h2U : (2 : ℂ) ∈ U := by change (9 / 16 : ℝ) < (2 : ℂ).re; norm_num
  have hev : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] mod7Series χ := by
    have hopen1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2_1 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by change (1 : ℝ) < (2 : ℂ).re; norm_num
    filter_upwards [hopen1.mem_nhds h2_1] with s hs
    exact (mod7Series_eq_LFunction_of_one_lt_re χ hs).symm
  have heq_on : Set.EqOn χ.LFunction (mod7Series χ) U := by
    have hana1 : AnalyticOnNhd ℂ χ.LFunction U :=
      (χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open
    have hana2 : AnalyticOnNhd ℂ (mod7Series χ) U :=
      (differentiableOn_mod7Series hχ).analyticOnNhd hU_open
    exact hana1.eqOn_of_preconnected_of_eventuallyEq hana2 hU_conv.isPreconnected h2U hev
  let S_rpow : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(25 / 16 : ℝ))
  have hS_nonneg : 0 ≤ S_rpow := tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _
  let C_L : ℝ := 7 + 42 * S_rpow + 1
  refine ⟨C_L, by positivity, fun s hs => ?_⟩
  rw [heq_on hs]
  unfold mod7Series
  have hmaj_sum := summable_mod7Majorant ‖s‖
  have hnorm_sum : Summable (fun m : ℕ => ‖mod7Block χ s m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => norm_mod7Block_le hχ hs m) hmaj_sum
  have h1 : ‖∑' m : ℕ, mod7Block χ s m‖ ≤
      ∑' m : ℕ, ((if m = 0 then (7 : ℝ) else 0) + 42 * ‖s‖ * (m : ℝ) ^ (-(25 / 16 : ℝ))) :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans
      (Summable.tsum_le_tsum (fun m => norm_mod7Block_le hχ hs m) hnorm_sum hmaj_sum)
  have hs1 := (hasSum_ite_eq (0 : ℕ) (7 : ℝ))
  have hs2 := (Real.summable_nat_rpow.mpr (by norm_num : -(25 / 16 : ℝ) < -1)).mul_left (42 * ‖s‖)
  rw [Summable.tsum_add hs1.summable hs2, hs1.tsum_eq, tsum_mul_left] at h1
  dsimp [C_L, S_rpow] at h1 ⊢
  nlinarith [norm_nonneg s]

/-! ## 3C. Cauchy derivative bounds, quantitative de la Vallée Poussin bound, and kernel assembly -/

lemma LFunction_deriv_bounds_strip {χ : DirichletCharacter ℂ 7} (hχ : χ ≠ 1) :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 2 →
      ‖χ.LFunction w‖ ≤ C_D * (1 + ‖w‖) ∧
      ‖deriv χ.LFunction w‖ ≤ C_D * (1 + ‖w‖) ∧
      ‖deriv (deriv χ.LFunction) w‖ ≤ C_D * (1 + ‖w‖) := by
  obtain ⟨C_L, hCL_pos, hCL⟩ := LFunction_linear_bound hχ
  have hdiff : Differentiable ℂ χ.LFunction := χ.differentiable_LFunction hχ
  refine ⟨64 * C_L, by positivity, fun w hw1 _hw2 => ?_⟩
  have hsphere : ∀ z ∈ Metric.sphere w (1 / 4 : ℝ), ‖χ.LFunction z‖ ≤ 2 * C_L * (1 + ‖w‖) := by
    intro z hz
    have hdist : ‖z - w‖ = 1 / 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hz_re : 9 / 16 < z.re := by
      have hre_diff : w.re - z.re ≤ ‖z - w‖ := by
        have h1 : (w - z).re ≤ ‖w - z‖ := Complex.re_le_norm (w - z)
        rw [norm_sub_rev] at h1
        simpa using h1
      linarith
    have hznorm : 1 + ‖z‖ ≤ 2 * (1 + ‖w‖) := by
      have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := norm_le_norm_sub_add z w
      linarith [norm_nonneg w]
    calc
      ‖χ.LFunction z‖ ≤ C_L * (1 + ‖z‖) := hCL z hz_re
      _ ≤ C_L * (2 * (1 + ‖w‖)) := mul_le_mul_of_nonneg_left hznorm hCL_pos.le
      _ = 2 * C_L * (1 + ‖w‖) := by ring
  have h0 : ‖χ.LFunction w‖ ≤ 64 * C_L * (1 + ‖w‖) := by
    have h := hCL w (by linarith)
    nlinarith [norm_nonneg w]
  have h1 : ‖deriv χ.LFunction w‖ ≤ 64 * C_L * (1 + ‖w‖) := by
    have hc1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
      hdiff.diffContOnCl hsphere
    have hdiv : (2 * C_L * (1 + ‖w‖)) / (1 / 4 : ℝ) = 8 * C_L * (1 + ‖w‖) := by ring
    rw [hdiv] at hc1
    nlinarith [norm_nonneg w]
  have h2 : ‖deriv (deriv χ.LFunction) w‖ ≤ 64 * C_L * (1 + ‖w‖) := by
    have hc2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      (by norm_num : (0 : ℝ) < 1 / 4) hdiff.diffContOnCl hsphere
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hc2
    have hdiv : (Nat.factorial 2 : ℝ) * (2 * C_L * (1 + ‖w‖)) / (1 / 4 : ℝ) ^ 2 =
        64 * C_L * (1 + ‖w‖) := by norm_num; ring
    rwa [hdiv] at hc2
  exact ⟨h0, h1, h2⟩

lemma LFunctionTrivChar7_bound :
    ∃ M_triv : ℝ, 1 ≤ M_triv ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      ‖DirichletCharacter.LFunctionTrivChar 7 (1 + (x : ℂ))‖ ≤ M_triv / x := by
  let g : ℝ → ℝ := fun x => ‖DirichletCharacter.LFunctionTrivChar₁ 7 (1 + (x : ℂ))‖
  have hg_cont : Continuous g :=
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 7).continuous.comp
      (continuous_const.add Complex.continuous_ofReal)).norm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hg_cont.continuousOn
  let M_triv : ℝ := max 1 M₀
  refine ⟨M_triv, le_max_left 1 M₀, fun x hx0 hx1 => ?_⟩
  have hne1 : (1 : ℂ) + (x : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hupd : DirichletCharacter.LFunctionTrivChar₁ 7 (1 + (x : ℂ)) =
      (x : ℂ) * DirichletCharacter.LFunctionTrivChar 7 (1 + (x : ℂ)) := by
    unfold DirichletCharacter.LFunctionTrivChar₁
    rw [Function.update_of_ne hne1]
    ring
  have hg_le : g x ≤ M_triv := by
    have h1 := hM₀ x ⟨hx0.le, hx1⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_right 1 M₀)
  dsimp [g] at hg_le
  rw [hupd, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le] at hg_le
  exact (le_div_iff₀' hx0).mpr hg_le

lemma LFunction_lower_bound_strip {χ : DirichletCharacter ℂ 7} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1) :
    ∃ c_low : ℝ, 0 < c_low ∧ ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 →
      c_low / (1 + ‖s‖) ^ 8 ≤ ‖χ.LFunction s‖ ^ 2 := by
  obtain ⟨C_D, hCD_pos, hCD⟩ := LFunction_deriv_bounds_strip hχ
  obtain ⟨C_L2, hCL2_pos, hCL2⟩ := LFunction_linear_bound hχ2
  obtain ⟨M_triv, hM_ge1, hM_triv⟩ := LFunctionTrivChar7_bound
  have hM_pos : 0 < M_triv := lt_of_lt_of_le zero_lt_one hM_ge1
  let K_prod : ℝ := 4 * M_triv ^ 3 * C_L2
  have hK_pos : 0 < K_prod := by positivity
  have hprod_ineq : ∀ (x : ℝ), 0 < x → x ≤ 1 → ∀ y : ℝ,
      x ^ 3 ≤ (K_prod * (1 + |y|)) *
        ‖χ.LFunction (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by
    intro x hx0 hx1 y
    have hge1 := χ.norm_LFunction_product_ge_one hx0 y
    rw [norm_mul, norm_mul, norm_pow, norm_pow] at hge1
    have ht1 : ‖DirichletCharacter.LFunctionTrivChar 7 (1 + (x : ℂ))‖ ^ 3 ≤
        M_triv ^ 3 / x ^ 3 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM_triv x hx0 hx1) 3
    have ht2 : ‖(χ ^ 2).LFunction (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))‖ ≤
        4 * C_L2 * (1 + |y|) := by
      have hre2 : 9 / 16 < (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)).re := by simp; linarith
      have hnorm2 : 1 + ‖1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)‖ ≤ 4 * (1 + |y|) := by
        have htri1 : ‖1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)‖ ≤
            ‖(1 : ℂ)‖ + ‖(x : ℂ)‖ + ‖2 * Complex.I * (y : ℂ)‖ := by
          have ha1 := norm_add_le (1 + (x : ℂ)) (2 * Complex.I * (y : ℂ))
          have ha2 := norm_add_le (1 : ℂ) (x : ℂ)
          linarith
        have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
        have hny : ‖2 * Complex.I * (y : ℂ)‖ = 2 * |y| := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
        rw [norm_one, hnx, hny] at htri1
        linarith [abs_nonneg y]
      calc
        ‖(χ ^ 2).LFunction (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))‖
            ≤ C_L2 * (1 + ‖1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)‖) := hCL2 _ hre2
        _ ≤ C_L2 * (4 * (1 + |y|)) := mul_le_mul_of_nonneg_left hnorm2 hCL2_pos.le
        _ = 4 * C_L2 * (1 + |y|) := by ring
    have hcomb : (1 : ℝ) ≤ (M_triv ^ 3 / x ^ 3) *
        ‖χ.LFunction (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 * (4 * C_L2 * (1 + |y|)) := by
      have hstep1 : ‖DirichletCharacter.LFunctionTrivChar 7 (1 + (x : ℂ))‖ ^ 3 *
          ‖χ.LFunction (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 ≤
          (M_triv ^ 3 / x ^ 3) * ‖χ.LFunction (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 :=
        mul_le_mul_of_nonneg_right ht1 (by positivity)
      exact hge1.trans (mul_le_mul hstep1 ht2 (norm_nonneg _) (by positivity))
    have hx3_pos : 0 < x ^ 3 := pow_pos hx0 3
    have hmul := mul_le_mul_of_nonneg_left hcomb hx3_pos.le
    have hsimp : x ^ 3 * ((M_triv ^ 3 / x ^ 3) *
        ‖χ.LFunction (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 * (4 * C_L2 * (1 + |y|))) =
        (K_prod * (1 + |y|)) * ‖χ.LFunction (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 := by
      dsimp [K_prod]
      field_simp [hx3_pos.ne']
    rwa [mul_one, hsimp] at hmul
  let C_D' : ℝ := 3 * C_D
  have hCD'_pos : 0 < C_D' := by positivity
  let c₀ : ℝ := min 1 ((16 * C_D' ^ 4 * K_prod + 1)⁻¹)
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _
  have hc₀_small : (16 * C_D' ^ 4 * K_prod) * c₀ ≤ 1 := by
    have hle_inv : c₀ ≤ (16 * C_D' ^ 4 * K_prod + 1)⁻¹ := min_le_right _ _
    have hpos_den : 0 < 16 * C_D' ^ 4 * K_prod + 1 := by positivity
    calc
      (16 * C_D' ^ 4 * K_prod) * c₀
          ≤ (16 * C_D' ^ 4 * K_prod + 1) * (16 * C_D' ^ 4 * K_prod + 1)⁻¹ :=
            mul_le_mul (by linarith) hle_inv hc₀_pos.le hpos_den.le
      _ = 1 := mul_inv_cancel₀ hpos_den.ne'
  let c_4 : ℝ := c₀ ^ 3 / (16 * K_prod)
  have hc4_pos : 0 < c_4 := by positivity
  refine ⟨Real.sqrt c_4, Real.sqrt_pos.mpr hc4_pos, fun s hs1 hs2 => ?_⟩
  let T : ℝ := 1 + ‖s‖
  have hT_ge1 : 1 ≤ T := by dsimp [T]; linarith [norm_nonneg s]
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have him_le_T : 1 + |s.im| ≤ T := by
    dsimp [T]
    linarith [Complex.abs_im_le_norm s]
  let x₀ : ℝ := c₀ / T ^ 5
  have hx₀_pos : 0 < x₀ := div_pos hc₀_pos (pow_pos hT_pos 5)
  have hx₀_le1 : x₀ ≤ 1 :=
    (div_le_one (pow_pos hT_pos 5)).mpr (hc₀_le1.trans (one_le_pow₀ hT_ge1))
  have hs_decomp : ∀ u : ℝ, u = s.re → 1 + ((u - 1 : ℝ) : ℂ) + Complex.I * (s.im : ℂ) = s := by
    intro u hu
    apply Complex.ext <;> simp [hu]
  have hfourth : c_4 / T ^ 16 ≤ ‖χ.LFunction s‖ ^ 4 := by
    by_cases hcase : 1 + x₀ ≤ s.re
    · let x : ℝ := s.re - 1
      have hx0 : 0 < x := by dsimp [x]; linarith
      have hx1 : x ≤ 1 := by dsimp [x]; linarith
      have hxx₀ : x₀ ≤ x := by dsimp [x]; linarith
      have hp := hprod_ineq x hx0 hx1 s.im
      rw [hs_decomp s.re rfl] at hp
      have hp' : x₀ ^ 3 ≤ (K_prod * T) * ‖χ.LFunction s‖ ^ 4 := by
        calc
          x₀ ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hx₀_pos.le hxx₀ 3
          _ ≤ (K_prod * (1 + |s.im|)) * ‖χ.LFunction s‖ ^ 4 := hp
          _ ≤ (K_prod * T) * ‖χ.LFunction s‖ ^ 4 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left him_le_T hK_pos.le) (by positivity)
      have hx₀3 : x₀ ^ 3 / (K_prod * T) = (c₀ ^ 3 / K_prod) / T ^ 16 := by
        dsimp [x₀]
        field_simp [hT_pos.ne', hK_pos.ne']
      have hdiv_le : (c₀ ^ 3 / K_prod) / T ^ 16 ≤ ‖χ.LFunction s‖ ^ 4 := by
        rw [← hx₀3]
        exact (div_le_iff₀' (mul_pos hK_pos hT_pos)).mpr hp'
      calc
        c_4 / T ^ 16 ≤ (c₀ ^ 3 / K_prod) / T ^ 16 := by
          dsimp [c_4]
          gcongr
          linarith
        _ ≤ ‖χ.LFunction s‖ ^ 4 := hdiv_le
    · have hlt : s.re < 1 + x₀ := lt_of_not_ge hcase
      let s₁ : ℂ := 1 + (x₀ : ℂ) + Complex.I * (s.im : ℂ)
      have hp₁ : x₀ ^ 3 ≤ (K_prod * T) * ‖χ.LFunction s₁‖ ^ 4 := by
        calc
          x₀ ^ 3 ≤ (K_prod * (1 + |s.im|)) * ‖χ.LFunction s₁‖ ^ 4 :=
            hprod_ineq x₀ hx₀_pos hx₀_le1 s.im
          _ ≤ (K_prod * T) * ‖χ.LFunction s₁‖ ^ 4 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left him_le_T hK_pos.le) (by positivity)
      let ψ : ℝ → ℂ := fun u => χ.LFunction ((u : ℂ) + Complex.I * (s.im : ℂ))
      have hψ_s : ψ s.re = χ.LFunction s := by
        dsimp [ψ]
        congr 1
        apply Complex.ext <;> simp
      have hψ_s1 : ψ (1 + x₀) = χ.LFunction s₁ := by
        dsimp [ψ, s₁]
        push_cast
        rfl
      have hψ_deriv : ∀ u ∈ Set.Icc s.re (1 + x₀),
          HasDerivWithinAt ψ (deriv χ.LFunction ((u : ℂ) + Complex.I * (s.im : ℂ)))
            (Set.Icc s.re (1 + x₀)) u := by
        intro u _
        have hd_L : HasDerivAt χ.LFunction
            (deriv χ.LFunction ((u : ℂ) + Complex.I * (s.im : ℂ)))
            ((u : ℂ) + Complex.I * (s.im : ℂ)) :=
          (χ.differentiable_LFunction hχ _).hasDerivAt
        have hd_real : HasDerivAt ψ
            (deriv χ.LFunction ((u : ℂ) + Complex.I * (s.im : ℂ))) u := by
          rw [hasDerivAt_iff_tendsto_slope_zero] at hd_L ⊢
          have hmap : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · exact tendsto_nhdsWithin_of_tendsto_nhds
                (by simpa using Complex.continuous_ofReal.tendsto (0 : ℝ))
            · exact eventually_nhdsWithin_of_forall fun t ht => Complex.ofReal_ne_zero.mpr ht
          refine (hd_L.comp hmap).congr fun t => ?_
          dsimp [ψ]
          rw [Complex.ofReal_inv, Complex.ofReal_add, add_right_comm]
        exact hd_real.hasDerivWithinAt
      have hψ_bd : ∀ u ∈ Set.Icc s.re (1 + x₀),
          ‖deriv χ.LFunction ((u : ℂ) + Complex.I * (s.im : ℂ))‖ ≤ C_D' * T := by
        intro u hu
        have hu1 : 1 ≤ ((u : ℂ) + Complex.I * (s.im : ℂ)).re := by simp; linarith [hu.1]
        have hu2 : ((u : ℂ) + Complex.I * (s.im : ℂ)).re ≤ 2 := by simp; linarith [hu.2]
        have h1 := (hCD _ hu1 hu2).2.1
        have hnorm_u : 1 + ‖(u : ℂ) + Complex.I * (s.im : ℂ)‖ ≤ 3 * T := by
          have htri : ‖(u : ℂ) + Complex.I * (s.im : ℂ)‖ ≤ ‖(u : ℂ)‖ + ‖Complex.I * (s.im : ℂ)‖ :=
            norm_add_le _ _
          have hnu : ‖(u : ℂ)‖ = u := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.1])]
          have hnim : ‖Complex.I * (s.im : ℂ)‖ = |s.im| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [hnu, hnim] at htri
          dsimp [T]
          linarith [hu.2, Complex.abs_im_le_norm s, norm_nonneg s]
        calc
          ‖deriv χ.LFunction ((u : ℂ) + Complex.I * (s.im : ℂ))‖
              ≤ C_D * (1 + ‖(u : ℂ) + Complex.I * (s.im : ℂ)‖) := h1
          _ ≤ C_D * (3 * T) := mul_le_mul_of_nonneg_left hnorm_u hCD_pos.le
          _ = C_D' * T := by dsimp [C_D']; ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_deriv hψ_bd
        (convex_Icc s.re (1 + x₀)) (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
      rw [hψ_s1, hψ_s, Real.norm_of_nonneg (by linarith)] at hmvt
      have hdiff_le : ‖χ.LFunction s₁ - χ.LFunction s‖ ≤ C_D' * T * x₀ := by
        calc
          ‖χ.LFunction s₁ - χ.LFunction s‖ ≤ (C_D' * T) * (1 + x₀ - s.re) := hmvt
          _ ≤ (C_D' * T) * x₀ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = C_D' * T * x₀ := by ring
      have hpow4_cmp : (2 * ‖χ.LFunction s₁ - χ.LFunction s‖) ^ 4 ≤ ‖χ.LFunction s₁‖ ^ 4 := by
        have hmul_KT : (K_prod * T) * (2 * ‖χ.LFunction s₁ - χ.LFunction s‖) ^ 4 ≤
            (K_prod * T) * ‖χ.LFunction s₁‖ ^ 4 := by
          have h1 : (2 * ‖χ.LFunction s₁ - χ.LFunction s‖) ^ 4 ≤ (2 * (C_D' * T * x₀)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 4
          have h2 : (K_prod * T) * (2 * (C_D' * T * x₀)) ^ 4 =
              ((16 * C_D' ^ 4 * K_prod) * c₀) * x₀ ^ 3 := by
            have hTx₀ : T ^ 5 * x₀ = c₀ := mul_div_cancel₀ c₀ (pow_ne_zero 5 hT_pos.ne')
            calc
              (K_prod * T) * (2 * (C_D' * T * x₀)) ^ 4
                  = (16 * C_D' ^ 4 * K_prod) * (T ^ 5 * x₀) * x₀ ^ 3 := by ring
              _ = ((16 * C_D' ^ 4 * K_prod) * c₀) * x₀ ^ 3 := by rw [hTx₀]
          calc
            (K_prod * T) * (2 * ‖χ.LFunction s₁ - χ.LFunction s‖) ^ 4
                ≤ (K_prod * T) * (2 * (C_D' * T * x₀)) ^ 4 :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ((16 * C_D' ^ 4 * K_prod) * c₀) * x₀ ^ 3 := h2
            _ ≤ 1 * x₀ ^ 3 := mul_le_mul_of_nonneg_right hc₀_small (by positivity)
            _ = x₀ ^ 3 := one_mul _
            _ ≤ (K_prod * T) * ‖χ.LFunction s₁‖ ^ 4 := hp₁
        exact le_of_mul_le_mul_left hmul_KT (mul_pos hK_pos hT_pos)
      have htwo_le : 2 * ‖χ.LFunction s₁ - χ.LFunction s‖ ≤ ‖χ.LFunction s₁‖ :=
        (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by decide : 4 ≠ 0)).mp hpow4_cmp
      have hhalf_le : (1 / 2 : ℝ) * ‖χ.LFunction s₁‖ ≤ ‖χ.LFunction s‖ := by
        have htri : ‖χ.LFunction s₁‖ ≤ ‖χ.LFunction s₁ - χ.LFunction s‖ + ‖χ.LFunction s‖ :=
          norm_le_norm_sub_add (χ.LFunction s₁) (χ.LFunction s)
        linarith
      have hpow4_s : (1 / 16 : ℝ) * ‖χ.LFunction s₁‖ ^ 4 ≤ ‖χ.LFunction s‖ ^ 4 := by
        have h1 := pow_le_pow_left₀ (by positivity) hhalf_le 4
        linarith [show ((1 / 2 : ℝ) * ‖χ.LFunction s₁‖) ^ 4 =
          (1 / 16 : ℝ) * ‖χ.LFunction s₁‖ ^ 4 by ring]
      have hs1_bd : (c₀ ^ 3 / K_prod) / T ^ 16 ≤ ‖χ.LFunction s₁‖ ^ 4 := by
        have hx₀3 : x₀ ^ 3 / (K_prod * T) = (c₀ ^ 3 / K_prod) / T ^ 16 := by
          dsimp [x₀]
          field_simp [hT_pos.ne', hK_pos.ne']
        rw [← hx₀3]
        exact (div_le_iff₀' (mul_pos hK_pos hT_pos)).mpr hp₁
      calc
        c_4 / T ^ 16 = (1 / 16 : ℝ) * ((c₀ ^ 3 / K_prod) / T ^ 16) := by
          dsimp [c_4]
          ring
        _ ≤ (1 / 16 : ℝ) * ‖χ.LFunction s₁‖ ^ 4 :=
          mul_le_mul_of_nonneg_left hs1_bd (by norm_num)
        _ ≤ ‖χ.LFunction s‖ ^ 4 := hpow4_s
  have hsq_cmp : (Real.sqrt c_4 / T ^ 8) ^ 2 ≤ (‖χ.LFunction s‖ ^ 2) ^ 2 := by
    have hl : (Real.sqrt c_4 / T ^ 8) ^ 2 = c_4 / T ^ 16 := by
      rw [div_pow, Real.sq_sqrt hc4_pos.le]
      ring
    have hr : (‖χ.LFunction s‖ ^ 2) ^ 2 = ‖χ.LFunction s‖ ^ 4 := by ring
    rw [hl, hr]
    exact hfourth
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hsq_cmp

/-- Unconditional shift-normalized `PairCorrelationKernel` for a nontrivial non-quadratic mod-7
Dirichlet character `χ` (`χ ≠ 1`, `χ^2 ≠ 1`) with trivial probe `1` and `omitted = {7}`. -/
def dirichletPairCorrelationKernel7 (χ : DirichletCharacter ℂ 7)
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1) : PairCorrelationKernel :=
  PairCorrelationKernel.ofShiftNormalized
    ({7} : Finset ℕ)
    (fun p k => (χ (p : ZMod 7)) ^ k)
    ⟨1, zero_le_one, fun p k hp _ hk => by
      rw [one_mul, norm_pow]
      have h1 : ‖χ (p : ZMod 7)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _)
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
      have hk_pos : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
      exact h1.trans (Real.one_le_rpow hp1 hk_pos)⟩
    (fun _ => 1)
    (fun _ => by simp)
    0
    (fun s => deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s - higherPowCorr χ s)
    {s : ℂ | 15 / 16 < s.re ∧ χ.LFunction s ≠ 0}
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_ne_fun (χ.differentiable_LFunction hχ).continuous continuous_const))
    (fun s hs => by
      change 1 ≤ s.re at hs
      exact ⟨by linarith, DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs⟩)
    (by
      let U : Set ℂ := {s : ℂ | 15 / 16 < s.re ∧ χ.LFunction s ≠ 0}
      let V : Set ℂ := {w : ℂ | χ.LFunction w ≠ 0}
      have hL : Differentiable ℂ χ.LFunction := χ.differentiable_LFunction hχ
      have hV_open : IsOpen V := isOpen_ne_fun hL.continuous continuous_const
      have hL' : Differentiable ℂ (deriv χ.LFunction) := by
        intro w
        exact (AnalyticAt.deriv (hL.analyticAt w)).differentiableAt
      have hquot : DifferentiableOn ℂ (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) V :=
        hL'.differentiableOn.div hL.differentiableOn (fun _ hw => hw)
      have hquot_deriv : DifferentiableOn ℂ
          (deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w)) V := by
        intro w hw
        have hana : AnalyticAt ℂ (fun z : ℂ => deriv χ.LFunction z / χ.LFunction z) w :=
          (hquot.analyticOnNhd hV_open) w hw
        exact (AnalyticAt.deriv hana).differentiableAt.differentiableWithinAt
      exact (hquot_deriv.mono inter_subset_right).sub
        ((differentiableOn_higherPowCorr χ).mono inter_subset_left))
    (fun s hs => kernelDirichlet_hasSum_of_LFunction χ hs)
    (by
      obtain ⟨C_D, hCD_pos, hCD⟩ := LFunction_deriv_bounds_strip hχ
      obtain ⟨c_low, hclow_pos, hclow⟩ := LFunction_lower_bound_strip hχ hχ2
      let W_corr : ℝ := ∑' pk : ℕ × ℕ, higherPowCorrMajorant pk
      have hW_nonneg : 0 ≤ W_corr :=
        tsum_nonneg fun pk => by unfold higherPowCorrMajorant; split_ifs <;> positivity
      have hL : Differentiable ℂ χ.LFunction := χ.differentiable_LFunction hχ
      have hL' : Differentiable ℂ (deriv χ.LFunction) :=
        fun w => (AnalyticAt.deriv (hL.analyticAt w)).differentiableAt
      let C_tot : ℝ := (2 * C_D ^ 2) / c_low + W_corr + 1
      refine ⟨C_tot, 10, by positivity, fun s hs1 hs2 => ?_⟩
      let T : ℝ := 1 + ‖s‖
      have hT_ge1 : 1 ≤ T := by dsimp [T]; linarith [norm_nonneg s]
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
      have hs_ne0 : χ.LFunction s ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs1
      have hq_deriv : deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s =
          (deriv (deriv χ.LFunction) s * χ.LFunction s -
            deriv χ.LFunction s * deriv χ.LFunction s) / (χ.LFunction s) ^ 2 :=
        deriv_div (hL' s) (hL s) hs_ne0
      obtain ⟨hb0, hb1, hb2⟩ := hCD s hs1 hs2
      have hnum_le : ‖deriv (deriv χ.LFunction) s * χ.LFunction s -
          deriv χ.LFunction s * deriv χ.LFunction s‖ ≤ 2 * C_D ^ 2 * T ^ 2 := by
        have hp1 : ‖deriv (deriv χ.LFunction) s * χ.LFunction s‖ ≤ C_D ^ 2 * T ^ 2 := by
          rw [norm_mul]
          calc
            ‖deriv (deriv χ.LFunction) s‖ * ‖χ.LFunction s‖
                ≤ (C_D * T) * (C_D * T) := mul_le_mul hb2 hb0 (norm_nonneg _) (by positivity)
            _ = C_D ^ 2 * T ^ 2 := by ring
        have hp2 : ‖deriv χ.LFunction s * deriv χ.LFunction s‖ ≤ C_D ^ 2 * T ^ 2 := by
          rw [norm_mul]
          calc
            ‖deriv χ.LFunction s‖ * ‖deriv χ.LFunction s‖
                ≤ (C_D * T) * (C_D * T) := mul_le_mul hb1 hb1 (norm_nonneg _) (by positivity)
            _ = C_D ^ 2 * T ^ 2 := by ring
        calc
          ‖deriv (deriv χ.LFunction) s * χ.LFunction s -
              deriv χ.LFunction s * deriv χ.LFunction s‖
              ≤ ‖deriv (deriv χ.LFunction) s * χ.LFunction s‖ +
                  ‖deriv χ.LFunction s * deriv χ.LFunction s‖ := norm_sub_le _ _
          _ ≤ C_D ^ 2 * T ^ 2 + C_D ^ 2 * T ^ 2 := add_le_add hp1 hp2
          _ = 2 * C_D ^ 2 * T ^ 2 := by ring
      have hden_ge : c_low / T ^ 8 ≤ ‖(χ.LFunction s) ^ 2‖ := by
        rw [norm_pow]
        exact hclow s hs1 hs2
      have hden_pos : 0 < c_low / T ^ 8 := div_pos hclow_pos (pow_pos hT_pos 8)
      have hquot_le : ‖deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s‖ ≤
          ((2 * C_D ^ 2) / c_low) * T ^ 10 := by
        rw [hq_deriv, norm_div]
        calc
          ‖deriv (deriv χ.LFunction) s * χ.LFunction s -
              deriv χ.LFunction s * deriv χ.LFunction s‖ / ‖(χ.LFunction s) ^ 2‖
              ≤ (2 * C_D ^ 2 * T ^ 2) / (c_low / T ^ 8) :=
                div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
          _ = ((2 * C_D ^ 2) / c_low) * T ^ 10 := by
                field_simp [hclow_pos.ne', hT_pos.ne']
      have hcorr_le : ‖higherPowCorr χ s‖ ≤ W_corr * T ^ 10 := by
        have hc := norm_higherPowCorr_le χ (by linarith : (15 / 16 : ℝ) ≤ s.re)
        have hT10 : 1 ≤ T ^ 10 := one_le_pow₀ hT_ge1
        calc
          ‖higherPowCorr χ s‖ ≤ W_corr * 1 := by rw [mul_one]; exact hc
          _ ≤ W_corr * T ^ 10 := mul_le_mul_of_nonneg_left hT10 hW_nonneg
      have hsub := norm_sub_le
        (deriv (fun w : ℂ => deriv χ.LFunction w / χ.LFunction w) s) (higherPowCorr χ s)
      have h1_pos : 0 ≤ 1 * T ^ 10 := by positivity
      dsimp [C_tot, T] at *
      linarith)

/-! ## 4. Unconditional finite-order non-real character separation & `|𝒫| = 1` minimality -/

/-- Unconditional separation witness using the genuine non-real finite-order cubic Dirichlet
character `cubicChar7 : DirichletCharacter ℂ 7` (`badPrimes = {7}`, `‖χ₇(p)‖ = 1` for all `p ≠ 7`):
`π₇` and `π₇.contragredient` have distinct induced Satake polynomials at `p = 2 ∉ {7}`,
produce identical `(7.21)` symmetric real-test secondary pair-correlation functionals at all
orders `J`, and are separated by an admissible small-support `(-r, r)` real-test pair `(f̂, ĝ)`
for the single trivial probe `1` (for every `r > 0`). -/
theorem exists_nonreal_finite_order_contragredient_witness_proof :
    ∃ (π : GlobalSatakeFamily ℚ 1) (A₁ A₂ : PairCorrelationKernel),
      π.badPrimes = {7} ∧
      π.contragredient.badPrimes = {7} ∧
      (∀ p : ℕ, Nat.Prime p → p ∉ π.badPrimes →
        ∀ v ∈ pPlaces ℚ p, ‖π.satake v 0‖ = 1 ∧ (π.satake v 0) ^ 3 = 1) ∧
      A₁.omitted = {7} ∧
      A₂.omitted = {7} ∧
      A₁.probeChar = (fun _ => 1) ∧
      A₂.probeChar = (fun _ => 1) ∧
      A₁.overlapResidue = 0 ∧
      A₂.overlapResidue = 0 ∧
      (∀ p k : ℕ, Nat.Prime p → p ∉ A₁.omitted → 1 ≤ k →
        A₁.groupedCoeff p k = groupedSatakeTrace π p k ∧
        A₂.groupedCoeff p k = groupedSatakeTrace π.contragredient p k) ∧
      inducedSatakePoly π 2 ≠ inducedSatakePoly π.contragredient 2 ∧
      (∀ (r : ℝ) (fHat : ℝ → ℂ) (J : ℕ), IsAdmissibleRealTest r fHat →
        yeSecondaryFunctional (fun j => A₁.secondaryConst j) fHat fHat J =
          yeSecondaryFunctional (fun j => A₂.secondaryConst j) fHat fHat J) ∧
      (∀ r : ℝ, 0 < r →
        ∃ (fHat gHat : ℝ → ℂ) (J : ℕ),
          IsAdmissibleRealTest r fHat ∧ IsAdmissibleRealTest r gHat ∧
          yeSecondaryFunctional (fun j => A₁.secondaryConst j) fHat gHat J ≠
            yeSecondaryFunctional (fun j => A₂.secondaryConst j) fHat gHat J) := by
  let π := dirichletSatakeFamily7 cubicChar7
  let A₁ := dirichletPairCorrelationKernel7 cubicChar7 cubicChar7_ne_one cubicChar7_sq_ne_one
  let A₂ := dirichletPairCorrelationKernel7 (cubicChar7⁻¹)
    cubicChar7_inv_ne_one cubicChar7_inv_sq_ne_one
  have h_omitted : A₁.omitted = A₂.omitted := rfl
  have h_probe_eq : A₁.probeChar = A₂.probeChar := rfl
  have h_res : A₁.overlapResidue = A₂.overlapResidue := rfl
  have h_coeff : ∀ p k : ℕ, Nat.Prime p → p ∉ A₁.omitted → 1 ≤ k →
      A₁.groupedCoeff p k = groupedSatakeTrace π p k ∧
      A₂.groupedCoeff p k = groupedSatakeTrace π.contragredient p k := by
    intro p k hp _ _
    refine ⟨(dirichletSatakeFamily7_groupedTrace cubicChar7 hp k).symm, ?_⟩
    rw [dirichletSatakeFamily7_contragredient,
      dirichletSatakeFamily7_groupedTrace (cubicChar7⁻¹) hp k]
    rfl
  have h_contragred_coeff : ∀ p k : ℕ, A₂.groupedCoeff p k = starRingEnd ℂ (A₁.groupedCoeff p k) := by
    intro p k
    change ((cubicChar7⁻¹ : DirichletCharacter ℂ 7) (p : ZMod 7)) ^ k =
      starRingEnd ℂ ((cubicChar7 (p : ZMod 7)) ^ k)
    rw [map_pow, cubicChar7_inv_apply]
  obtain ⟨_, _, h_symm⟩ := symmetric_test_contragredient_obstruction_proof A₁ A₂
    h_omitted (fun _ => by simp [A₁, dirichletPairCorrelationKernel7, PairCorrelationKernel.ofShiftNormalized])
    h_probe_eq h_contragred_coeff (by simp [A₁, A₂, dirichletPairCorrelationKernel7, PairCorrelationKernel.ofShiftNormalized])
  refine ⟨π, A₁, A₂, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, h_coeff,
    cubicSatakeFamily7_inducedPoly_two_ne_contragredient, h_symm, ?_⟩
  · intro p hp hp7 v hv
    have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
    have hp_ne7 : p ≠ 7 := by simpa [π, dirichletSatakeFamily7] using hp7
    change ‖cubicChar7 (v.resPrime.val : ZMod 7)‖ = 1 ∧
      (cubicChar7 (v.resPrime.val : ZMod 7)) ^ 3 = 1
    rw [hvp]
    refine ⟨cubicChar7_norm_eq_one_of_prime hp hp_ne7, ?_⟩
    rw [← cubicChar7.pow_apply' (by decide : 3 ≠ 0), cubicChar7_pow_three]
    have hne : (p : ZMod 7) ≠ 0 := by
      intro h0
      have hdvd : 7 ∣ p := (ZMod.natCast_eq_zero_iff p 7).mp h0
      have h7p : Nat.Prime 7 := by decide
      exact hp_ne7 ((Nat.prime_dvd_prime_iff_eq h7p hp).mp hdvd).symm
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hne)
  · intro r hr
    by_contra h_all_eq
    push Not at h_all_eq
    have hinj := single_probe_oriented_satake_injectivity_proof π π.contragredient A₁ A₂ hr
      h_omitted subset_rfl subset_rfl
      (fun p k hp hnot hk => (h_coeff p k hp hnot hk).1)
      (fun p k hp hnot hk => (h_coeff p k hp hnot hk).2)
      h_probe_eq
      (fun _ _ _ => one_ne_zero)
      h_res
      h_all_eq
    exact cubicSatakeFamily7_inducedPoly_two_ne_contragredient
      (hinj 2 Nat.prime_two (by decide))

/-- Empty probe family (`|𝒫| = 0`, indexed by `Fin 0`) vacuity: with zero probe characters, all
indexed `(7.21)` pair-correlation observables agree vacuously between `π₇` and `π₇.contragredient`
despite `inducedSatakePoly π₇ 2 ≠ inducedSatakePoly π₇.contragredient 2`, confirming that a
singleton probe family (`|𝒫| = 1`) is the sharp minimal cardinality for Satake recovery. -/
theorem empty_probe_family_non_injectivity :
    ∃ (π₁ π₂ : GlobalSatakeFamily ℚ 1),
      π₁.badPrimes = {7} ∧ π₂.badPrimes = {7} ∧
      inducedSatakePoly π₁ 2 ≠ inducedSatakePoly π₂ 2 ∧
      ∀ (A₁ A₂ : Fin 0 → PairCorrelationKernel) (i : Fin 0),
        A₁ i = A₂ i := by
  exact ⟨dirichletSatakeFamily7 cubicChar7,
    (dirichletSatakeFamily7 cubicChar7).contragredient,
    rfl, rfl, cubicSatakeFamily7_inducedPoly_two_ne_contragredient,
    fun _ _ i => Fin.elim0 i⟩

end TruthMines.FunctorialityProbeInjectivity
