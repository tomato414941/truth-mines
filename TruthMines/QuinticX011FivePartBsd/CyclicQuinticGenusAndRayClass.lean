module

public import TruthMines.QuinticX011FivePartBsd.Defs
public import TruthMines.Core.NumberTheory.Arith.Prime.CyclicDensity
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Genus Theory, Discriminant, Total Realness, and Prime Splitting of `CyclicQuinticField ℓ`

For every prime `ℓ` with `ℓ % 5 = 1` and `ℓ ≠ 11` (hence `ℓ ≥ 31`), this module establishes:

1. `[CyclicQuinticField ℓ : ℚ] = 5`, `IsGalois ℚ (CyclicQuinticField ℓ)`, and cyclic order-`5`
   Galois group `Gal(CyclicQuinticField ℓ / ℚ)`.
2. `NumberField.IsTotallyReal (CyclicQuinticField ℓ)` with signature
   `(nrRealPlaces, nrComplexPlaces) = (5, 0)`.
3. Exact absolute discriminant `NumberField.discr (CyclicQuinticField ℓ) = (ℓ : ℤ) ^ 4`.
4. Unconditional genus-theory class-number non-divisibility
   `¬ (5 ∣ NumberField.classNumber (CyclicQuinticField ℓ))` via Hilbert's Theorem 90 and the
   principality of the unique ramified prime ideal above `ℓ`.
5. Splitting vs. inertness of `(11 : ℤ)` in `𝓞 (CyclicQuinticField ℓ)` governed by
   `ElevenSplitsInQuintic ℓ`, together with infinitude of both the inert-`11` family and the
   split-`11` (`modElevenLog5 ℓ ≠ 0`) family.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter Topology Polynomial NumberField IntermediateField
open IsDedekindDomain
open scoped Classical BigOperators ZMod

namespace TruthMines.QuinticX011FivePartBsd

/-! ## Section 1: Fifth-Power Subgroup `(ℤ/ℓℤ)ˣ^5` and Prime Cyclotomic Overfield `ℚ(ζ_ℓ)` -/

theorem ell_ge_eleven (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) : 11 ≤ ℓ := by
  have hp : ℓ.Prime := Fact.out
  have h2 := hp.two_le
  by_contra hlt
  interval_cases ℓ <;> revert hℓ5 hp <;> decide

theorem ell_ge_thirty_one (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) (hℓ11 : ℓ ≠ 11) :
    31 ≤ ℓ := by
  have hp : ℓ.Prime := Fact.out
  have h11 := ell_ge_eleven ℓ hℓ5
  by_contra hlt
  interval_cases ℓ <;> revert hℓ5 hℓ11 hp <;> decide

/-- Fifth-power endomorphism `u ↦ u ^ 5` on `(ZMod ℓ)ˣ`. -/
def fifthPowerEndo (ℓ : ℕ) : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ where
  toFun u := u ^ 5
  map_one' := one_pow 5
  map_mul' a b := mul_pow a b 5

theorem range_fifthPowerEndo (ℓ : ℕ) :
    (fifthPowerEndo ℓ).range = fifthPowerUnits ℓ := rfl

theorem neg_one_mem_fifthPowerUnits (ℓ : ℕ) :
    (-1 : (ZMod ℓ)ˣ) ∈ fifthPowerUnits ℓ :=
  ⟨-1, Units.ext (by
    change ((-1 : ZMod ℓ) ^ 5) = (-1 : ZMod ℓ)
    norm_num)⟩

theorem card_ker_fifthPowerEndo (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    Nat.card (fifthPowerEndo ℓ).ker = 5 := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hcardU : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : ℓ.Prime)]
  have hord : orderOf g = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  have h11 := ell_ge_eleven ℓ hℓ5
  have hdvd : 5 ∣ ℓ - 1 := by omega
  set m := (ℓ - 1) / 5
  have hm_pos : 0 < m := by omega
  have hm5 : m * 5 = ℓ - 1 := Nat.div_mul_cancel hdvd
  let e : ZMod 5 → (fifthPowerEndo ℓ).ker := fun j ↦
    ⟨g ^ (m * j.val), by
      change (g ^ (m * j.val)) ^ 5 = 1
      rw [← pow_mul, mul_right_comm, hm5, ← hord, pow_mul, pow_orderOf_eq_one, one_pow]⟩
  have he_bij : Function.Bijective e := by
    constructor
    · intro j₁ j₂ hj
      have hpow : g ^ (m * j₁.val) = g ^ (m * j₂.val) := congrArg Subtype.val hj
      have hlt₁ : m * j₁.val < orderOf g := by
        rw [hord, ← hm5]; exact Nat.mul_lt_mul_of_pos_left j₁.val_lt hm_pos
      have hlt₂ : m * j₂.val < orderOf g := by
        rw [hord, ← hm5]; exact Nat.mul_lt_mul_of_pos_left j₂.val_lt hm_pos
      have heq_mul : m * j₁.val = m * j₂.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : g ^ (m * j₂.val - m * j₁.val) = 1 := by
            apply mul_left_cancel (a := g ^ (m * j₁.val))
            rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hpow]
          have hd := orderOf_dvd_iff_pow_eq_one.mpr hsub
          have hpos : 0 < m * j₂.val - m * j₁.val := Nat.sub_pos_of_lt hlt
          exact absurd (Nat.le_of_dvd hpos hd)
            (not_le_of_gt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt₂))
        · have hsub : g ^ (m * j₁.val - m * j₂.val) = 1 := by
            apply mul_left_cancel (a := g ^ (m * j₂.val))
            rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hpow]
          have hd := orderOf_dvd_iff_pow_eq_one.mpr hsub
          have hpos : 0 < m * j₁.val - m * j₂.val := Nat.sub_pos_of_lt hgt
          exact absurd (Nat.le_of_dvd hpos hd)
            (not_le_of_gt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt₁))
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos heq_mul)
    · rintro ⟨u, hu⟩
      obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg u)
      have hk_mod : g ^ (k % (ℓ - 1)) = u := by rw [← hk, ← hord, pow_mod_orderOf]
      have hr_lt : k % (ℓ - 1) < ℓ - 1 := Nat.mod_lt k (by omega)
      have hdiv_ord : orderOf g ∣ (k % (ℓ - 1)) * 5 := by
        apply orderOf_dvd_iff_pow_eq_one.mpr
        rw [pow_mul, hk_mod]; exact hu
      have hr5 : (m * 5) ∣ (k % (ℓ - 1)) * 5 := by
        convert hdiv_ord using 1
        rw [hm5, hord]
      obtain ⟨j0, hj0⟩ := hr5
      have hmul5 : (k % (ℓ - 1)) * 5 = (m * j0) * 5 := by rw [hj0]; ring
      have hm_eq : k % (ℓ - 1) = m * j0 :=
        Nat.eq_of_mul_eq_mul_right (by decide : 0 < 5) hmul5
      have hj0_lt : j0 < 5 := by
        by_contra hge
        have : m * 5 ≤ m * j0 := Nat.mul_le_mul_left m (Nat.le_of_not_lt hge)
        omega
      refine ⟨(j0 : ZMod 5), Subtype.ext ?_⟩
      change g ^ (m * (j0 : ZMod 5).val) = u
      rwa [ZMod.val_natCast_of_lt hj0_lt, ← hm_eq]
  rw [← Nat.card_congr (Equiv.ofBijective e he_bij), Nat.card_eq_fintype_card, ZMod.card]

theorem card_fifthPowerUnits (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    Nat.card (fifthPowerUnits ℓ) = (ℓ - 1) / 5 := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hiso := QuotientGroup.quotientKerEquivRange (fifthPowerEndo ℓ)
  have hcard_range : Nat.card (fifthPowerUnits ℓ) =
      Nat.card ((ZMod ℓ)ˣ ⧸ (fifthPowerEndo ℓ).ker) := by
    rw [← range_fifthPowerEndo]
    exact (Nat.card_congr hiso.toEquiv).symm
  have hlag := Subgroup.card_mul_index (fifthPowerEndo ℓ).ker
  have hidx : (fifthPowerEndo ℓ).ker.index = Nat.card ((ZMod ℓ)ˣ ⧸ (fifthPowerEndo ℓ).ker) := rfl
  rw [hcard_range, ← hidx]
  have hcardU : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : ℓ.Prime)]
  rw [card_ker_fifthPowerEndo ℓ hℓ5, hcardU] at hlag
  omega

theorem index_fifthPowerUnits (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    (fifthPowerUnits ℓ).index = 5 := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hlag := Subgroup.card_mul_index (fifthPowerUnits ℓ)
  have hcardU : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : ℓ.Prime)]
  rw [card_fifthPowerUnits ℓ hℓ5, hcardU] at hlag
  have h11 := ell_ge_eleven ℓ hℓ5
  have hdvd : 5 ∣ ℓ - 1 := by omega
  have hm_pos : 0 < (ℓ - 1) / 5 := by omega
  have hm5 : ((ℓ - 1) / 5) * 5 = ℓ - 1 := Nat.div_mul_cancel hdvd
  exact Nat.eq_of_mul_eq_mul_left hm_pos (hlag.trans hm5.symm)

/-- The prime cyclotomic subfield `ℚ(ζ_ℓ) = ℚ⟮cycloRoot ℓ⟯ ⊂ ℂ`. -/
def CyclotomicPrimeField (ℓ : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({cycloRoot ℓ} : Set ℂ)

theorem isPrimitiveRoot_cycloRoot (ℓ : ℕ) [NeZero ℓ] :
    IsPrimitiveRoot (cycloRoot ℓ) ℓ :=
  Complex.isPrimitiveRoot_exp ℓ (NeZero.ne ℓ)

/-- Canonical primitive `ℓ`-th root of unity inside `CyclotomicPrimeField ℓ`. -/
def cycloRootSub (ℓ : ℕ) : CyclotomicPrimeField ℓ :=
  ⟨cycloRoot ℓ, IntermediateField.mem_adjoin_simple_self ℚ (cycloRoot ℓ)⟩

theorem isPrimitiveRoot_cycloRootSub (ℓ : ℕ) [NeZero ℓ] :
    IsPrimitiveRoot (cycloRootSub ℓ) ℓ :=
  IsPrimitiveRoot.coe_submonoidClass_iff.mp (isPrimitiveRoot_cycloRoot ℓ)

instance instIsCyclotomicExtensionPrime (ℓ : ℕ) [Fact ℓ.Prime] :
    IsCyclotomicExtension {ℓ} ℚ (CyclotomicPrimeField ℓ) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  change IsCyclotomicExtension {ℓ} ℚ (IntermediateField.adjoin ℚ {cycloRoot ℓ}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (isIntegral_cycloRoot ℓ).isAlgebraic]
  exact (isPrimitiveRoot_cycloRoot ℓ).adjoin_isCyclotomicExtension ℚ

instance instNumberFieldCyclotomicPrimeField (ℓ : ℕ) [Fact ℓ.Prime] :
    NumberField (CyclotomicPrimeField ℓ) :=
  IsCyclotomicExtension.numberField {ℓ} ℚ (CyclotomicPrimeField ℓ)

instance instIsGaloisCyclotomicPrimeField (ℓ : ℕ) [Fact ℓ.Prime] :
    IsGalois ℚ (CyclotomicPrimeField ℓ) :=
  IsCyclotomicExtension.isGalois {ℓ} ℚ (CyclotomicPrimeField ℓ)

theorem finrank_cyclotomicPrimeField (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank ℚ (CyclotomicPrimeField ℓ) = ℓ - 1 := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  rw [IsCyclotomicExtension.finrank (CyclotomicPrimeField ℓ)
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : ℓ.Prime).pos),
    Nat.totient_prime (Fact.out : ℓ.Prime)]

/-- Galois isomorphism `Gal(ℚ(ζ_ℓ) / ℚ) ≃* (ZMod ℓ)ˣ` sending `σ ↦ u` with `σ(ζ_ℓ) = ζ_ℓ^u`. -/
def cyclotomicPrimeGalEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    Gal((CyclotomicPrimeField ℓ) / ℚ) ≃* (ZMod ℓ)ˣ :=
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  IsCyclotomicExtension.autEquivPow (CyclotomicPrimeField ℓ)
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : ℓ.Prime).pos)

theorem cyclotomicPrimeGalEquiv_symm_apply_cycloRootSub (ℓ : ℕ) [Fact ℓ.Prime]
    (u : (ZMod ℓ)ˣ) :
    (cyclotomicPrimeGalEquiv ℓ).symm u (cycloRootSub ℓ) =
      cycloRootSub ℓ ^ (u : ZMod ℓ).val := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let hζ := IsCyclotomicExtension.zeta_spec ℓ ℚ (CyclotomicPrimeField ℓ)
  obtain ⟨m, _, hm⟩ := hζ.eq_pow_of_pow_eq_one (isPrimitiveRoot_cycloRootSub ℓ).pow_eq_one
  have hspec := hζ.autToPow_spec ℚ ((cyclotomicPrimeGalEquiv ℓ).symm u)
  have hpow : hζ.autToPow ℚ ((cyclotomicPrimeGalEquiv ℓ).symm u) = u :=
    (cyclotomicPrimeGalEquiv ℓ).apply_symm_apply u
  rw [hpow] at hspec
  rw [← hm, map_pow, ← hspec, ← pow_mul, mul_comm, pow_mul]
/-! ## Section 2: Degree `5`, Galois & Cyclic Group, Total Realness, and Discriminant `ℓ^4` -/

/-- The quintic Gauss period inside `CyclotomicPrimeField ℓ`. -/
def quinticGaussPeriodSub (ℓ : ℕ) : CyclotomicPrimeField ℓ :=
  if hℓ : ℓ = 0 then 0
  else
    letI : NeZero ℓ := ⟨hℓ⟩
    ∑ u : (ZMod ℓ)ˣ with u ∈ fifthPowerUnits ℓ, cycloRootSub ℓ ^ (u : ZMod ℓ).val

@[simp]
theorem coe_quinticGaussPeriodSub (ℓ : ℕ) :
    (quinticGaussPeriodSub ℓ : ℂ) = quinticGaussPeriod ℓ := by
  unfold quinticGaussPeriodSub quinticGaussPeriod
  split_ifs with hℓ
  · rfl
  · have : NeZero ℓ := ⟨hℓ⟩
    push_cast
    rfl

theorem quinticGaussPeriodSub_eq_sum (ℓ : ℕ) [Fact ℓ.Prime] :
    have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    quinticGaussPeriodSub ℓ =
      ∑ u : (ZMod ℓ)ˣ,
        if u ∈ fifthPowerUnits ℓ then cycloRootSub ℓ ^ (u : ZMod ℓ).val else 0 := by
  have hne : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have : NeZero ℓ := ⟨hne⟩
  unfold quinticGaussPeriodSub
  simp only [hne, ↓reduceDIte, Finset.sum_filter]

theorem cyclicQuinticField_le_cyclotomicPrimeField (ℓ : ℕ) :
    CyclicQuinticField ℓ ≤ CyclotomicPrimeField ℓ := by
  unfold CyclicQuinticField
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    ← coe_quinticGaussPeriodSub ℓ]
  exact (quinticGaussPeriodSub ℓ).prop

/-- Subgroup of `Gal(ℚ(ζ_ℓ) / ℚ)` corresponding to `fifthPowerUnits ℓ ≤ (ZMod ℓ)ˣ`. -/
def fifthPowerGalSubgroup (ℓ : ℕ) [Fact ℓ.Prime] :
    Subgroup Gal((CyclotomicPrimeField ℓ) / ℚ) :=
  (fifthPowerUnits ℓ).comap (cyclotomicPrimeGalEquiv ℓ).toMonoidHom

theorem card_fifthPowerGalSubgroup (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    Nat.card (fifthPowerGalSubgroup ℓ) = (ℓ - 1) / 5 := by
  let e : fifthPowerGalSubgroup ℓ ≃ fifthPowerUnits ℓ :=
    { toFun := fun g ↦ ⟨cyclotomicPrimeGalEquiv ℓ g.1, g.2⟩
      invFun := fun u ↦ ⟨(cyclotomicPrimeGalEquiv ℓ).symm u.1, by
        change cyclotomicPrimeGalEquiv ℓ ((cyclotomicPrimeGalEquiv ℓ).symm u.1) ∈ fifthPowerUnits ℓ
        rw [(cyclotomicPrimeGalEquiv ℓ).apply_symm_apply]
        exact u.2⟩
      left_inv := fun g ↦ Subtype.ext ((cyclotomicPrimeGalEquiv ℓ).symm_apply_apply g.1)
      right_inv := fun u ↦ Subtype.ext ((cyclotomicPrimeGalEquiv ℓ).apply_symm_apply u.1) }
  rw [Nat.card_congr e, card_fifthPowerUnits ℓ hℓ5]

instance normal_fifthPowerGalSubgroup (ℓ : ℕ) [Fact ℓ.Prime] :
    (fifthPowerGalSubgroup ℓ).Normal where
  conj_mem g hg h := by
    change cyclotomicPrimeGalEquiv ℓ (h * g * h⁻¹) ∈ fifthPowerUnits ℓ
    rw [map_mul, map_mul, map_inv, mul_comm (cyclotomicPrimeGalEquiv ℓ h),
      mul_assoc, mul_inv_cancel, mul_one]
    exact hg

private theorem pow_cycloRootSub_mul_val (ℓ : ℕ) [Fact ℓ.Prime] (v u : (ZMod ℓ)ˣ) :
    (cycloRootSub ℓ ^ (v : ZMod ℓ).val) ^ (u : ZMod ℓ).val =
      cycloRootSub ℓ ^ ((v * u : (ZMod ℓ)ˣ) : ZMod ℓ).val := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have h1 : cycloRootSub ℓ ^ ℓ = 1 := (isPrimitiveRoot_cycloRootSub ℓ).pow_eq_one
  rw [← pow_mul]
  have hval : ((v * u : (ZMod ℓ)ˣ) : ZMod ℓ).val =
      ((v : ZMod ℓ).val * (u : ZMod ℓ).val) % ℓ := by
    rw [Units.val_mul, ZMod.val_mul]
  have hdiv := Nat.mod_add_div ((v : ZMod ℓ).val * (u : ZMod ℓ).val) ℓ
  conv_lhs => rw [← hdiv, pow_add, pow_mul, h1, one_pow, mul_one, ← hval]

theorem cyclotomicPrimeGalEquiv_symm_apply_quinticGaussPeriodSub (ℓ : ℕ) [Fact ℓ.Prime]
    (v : (ZMod ℓ)ˣ) :
    have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    (cyclotomicPrimeGalEquiv ℓ).symm v (quinticGaussPeriodSub ℓ) =
      ∑ w : (ZMod ℓ)ˣ,
        if v⁻¹ * w ∈ fifthPowerUnits ℓ then cycloRootSub ℓ ^ (w : ZMod ℓ).val else 0 := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  rw [quinticGaussPeriodSub_eq_sum ℓ, map_sum]
  calc ∑ u : (ZMod ℓ)ˣ,
        (cyclotomicPrimeGalEquiv ℓ).symm v
          (if u ∈ fifthPowerUnits ℓ then cycloRootSub ℓ ^ (u : ZMod ℓ).val else 0)
      = ∑ u : (ZMod ℓ)ˣ,
          if u ∈ fifthPowerUnits ℓ then
            cycloRootSub ℓ ^ ((v * u : (ZMod ℓ)ˣ) : ZMod ℓ).val else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs
        · rw [map_pow, cyclotomicPrimeGalEquiv_symm_apply_cycloRootSub, pow_cycloRootSub_mul_val]
        · exact map_zero _
    _ = ∑ w : (ZMod ℓ)ˣ,
          if v⁻¹ * w ∈ fifthPowerUnits ℓ then cycloRootSub ℓ ^ (w : ZMod ℓ).val else 0 := by
        rw [← Equiv.sum_comp (Equiv.mulLeft v)
          (fun w ↦ if v⁻¹ * w ∈ fifthPowerUnits ℓ then
            cycloRootSub ℓ ^ (w : ZMod ℓ).val else 0)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp [Equiv.mulLeft]

theorem quinticGaussPeriodSub_mem_fixedField (ℓ : ℕ) [Fact ℓ.Prime] :
    quinticGaussPeriodSub ℓ ∈ IntermediateField.fixedField (fifthPowerGalSubgroup ℓ) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  set v := cyclotomicPrimeGalEquiv ℓ σ
  have hv : v ∈ fifthPowerUnits ℓ := hσ
  have hσ_eq : (cyclotomicPrimeGalEquiv ℓ).symm v = σ :=
    (cyclotomicPrimeGalEquiv ℓ).symm_apply_apply σ
  rw [← hσ_eq, cyclotomicPrimeGalEquiv_symm_apply_quinticGaussPeriodSub,
    quinticGaussPeriodSub_eq_sum ℓ]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hmem : (v⁻¹ * w ∈ fifthPowerUnits ℓ) ↔ (w ∈ fifthPowerUnits ℓ) :=
    (fifthPowerUnits ℓ).mul_mem_cancel_left ((fifthPowerUnits ℓ).inv_mem hv)
  simp [hmem]

private theorem val_neg_one_unit (ℓ : ℕ) [Fact ℓ.Prime] :
    have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    ((-1 : (ZMod ℓ)ˣ) : ZMod ℓ).val = ℓ - 1 := by
  have hp : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hp.ne_zero⟩
  change (-1 : ZMod ℓ).val = ℓ - 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  simp

private theorem unitOfCoprime_of_lt_sub_one (ℓ : ℕ) [Fact ℓ.Prime] {k : ℕ}
    (hk0 : k ≠ 0) (hk : k < ℓ - 1) :
    Nat.Coprime k ℓ := by
  have hp : ℓ.Prime := Fact.out
  refine (hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd
  omega

private def unitsCoeffNat (ℓ : ℕ) [Fact ℓ.Prime] (c : (ZMod ℓ)ˣ → ℚ) (k : ℕ) : ℚ :=
  if hk0 : k = 0 then -c (-1)
  else if hk : k < ℓ - 1 then
    c (ZMod.unitOfCoprime k (unitOfCoprime_of_lt_sub_one ℓ hk0 hk)) - c (-1)
  else 0

private theorem sum_erase_neg_one_units_cycloRootSub (ℓ : ℕ) [Fact ℓ.Prime]
    (c : (ZMod ℓ)ˣ → ℚ) :
    have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    ∑ u ∈ Finset.univ.erase (-1 : (ZMod ℓ)ˣ),
        (c u : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ (u : ZMod ℓ).val =
      ∑ k ∈ (Finset.range (ℓ - 1)).erase 0,
        ((unitsCoeffNat ℓ c k + c (-1) : ℚ) : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ k := by
  have hp : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hp.ne_zero⟩
  have hneg_val := val_neg_one_unit ℓ
  refine Finset.sum_bij
    (fun u _ ↦ (u : ZMod ℓ).val)
    (fun u hu ↦ by
      have hne_neg : u ≠ -1 := Finset.ne_of_mem_erase hu
      have hval_ne0 : (u : ZMod ℓ).val ≠ 0 := fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h0)
      have hval_lt : (u : ZMod ℓ).val < ℓ - 1 := by
        have hlt := (u : ZMod ℓ).val_lt
        have hne_last : (u : ZMod ℓ).val ≠ ℓ - 1 := fun heq ↦ hne_neg <| Units.ext <| by
          rw [← ZMod.natCast_zmod_val (u : ZMod ℓ), heq, ← hneg_val, ZMod.natCast_zmod_val]
        omega
      exact Finset.mem_erase.mpr ⟨hval_ne0, Finset.mem_range.mpr hval_lt⟩)
    (fun u₁ _ u₂ _ h12 ↦ Units.ext (by
      rw [← ZMod.natCast_zmod_val (u₁ : ZMod ℓ), h12, ZMod.natCast_zmod_val]))
    (fun k hk ↦ by
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hklt : k < ℓ - 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      let uk : (ZMod ℓ)ˣ := ZMod.unitOfCoprime k (unitOfCoprime_of_lt_sub_one ℓ hk0 hklt)
      have huk_val : (uk : ZMod ℓ).val = k := by
        change ((ZMod.unitOfCoprime k (unitOfCoprime_of_lt_sub_one ℓ hk0 hklt) :
          (ZMod ℓ)ˣ) : ZMod ℓ).val = k
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (by omega)]
      refine ⟨uk, Finset.mem_erase.mpr ⟨fun heq ↦ by rw [heq, hneg_val] at huk_val; omega,
        Finset.mem_univ _⟩, huk_val⟩)
    (fun u hu ↦ by
      have hne_neg : u ≠ -1 := Finset.ne_of_mem_erase hu
      have hval_ne0 : (u : ZMod ℓ).val ≠ 0 := fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h0)
      have hval_lt : (u : ZMod ℓ).val < ℓ - 1 := by
        have hlt := (u : ZMod ℓ).val_lt
        have hne_last : (u : ZMod ℓ).val ≠ ℓ - 1 := fun heq ↦ hne_neg <| Units.ext <| by
          rw [← ZMod.natCast_zmod_val (u : ZMod ℓ), heq, ← hneg_val, ZMod.natCast_zmod_val]
        omega
      dsimp [unitsCoeffNat]
      simp only [hval_ne0, ↓reduceDIte, hval_lt, sub_add_cancel]
      congr 2; congr 1; apply Units.ext; simp [ZMod.coe_unitOfCoprime])

/-- Linear independence of the `ℓ - 1` primitive `ℓ`-th roots `{ζ_ℓ^u : u ∈ (ZMod ℓ)ˣ}` over `ℚ`. -/
theorem units_pow_cycloRootSub_eq_zero_imp (ℓ : ℕ) [Fact ℓ.Prime]
    (c : (ZMod ℓ)ˣ → ℚ)
    (hsum :
      have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
      ∑ u : (ZMod ℓ)ˣ,
        (c u : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ (u : ZMod ℓ).val = 0) :
    ∀ u : (ZMod ℓ)ˣ, c u = 0 := by
  have hp : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hp.ne_zero⟩
  have hζ := isPrimitiveRoot_cycloRootSub ℓ
  let pb := hζ.powerBasis ℚ
  have hpb_dim : pb.dim = ℓ - 1 := by
    rw [IsPrimitiveRoot.powerBasis_dim, ← finrank_cyclotomicPrimeField ℓ]
    exact (PowerBasis.finrank pb).symm
  have hpow_last : cycloRootSub ℓ ^ (ℓ - 1) =
      -∑ k ∈ Finset.range (ℓ - 1), cycloRootSub ℓ ^ k := by
    have hgeom : ∑ k ∈ Finset.range ℓ, cycloRootSub ℓ ^ k = 0 := hζ.geom_sum_eq_zero hp.one_lt
    have hrange : Finset.range ℓ = Finset.range (ℓ - 1 + 1) := by rw [Nat.sub_add_cancel hp.pos]
    rw [hrange, Finset.sum_range_succ] at hgeom
    exact eq_neg_of_add_eq_zero_right hgeom
  have hneg_val := val_neg_one_unit ℓ
  let coeff : Fin pb.dim → ℚ := fun i ↦ unitsCoeffNat ℓ c i.val
  have hrel : ∑ i : Fin pb.dim, (coeff i : CyclotomicPrimeField ℓ) * pb.basis i = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun u : (ZMod ℓ)ˣ ↦ (c u : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ (u : ZMod ℓ).val)
      (Finset.mem_univ (-1 : (ZMod ℓ)ˣ))
    rw [hsum] at hsplit
    have h0_mem : 0 ∈ Finset.range (ℓ - 1) := Finset.mem_range.mpr (by have := hp.two_le; omega)
    calc ∑ i : Fin pb.dim, (coeff i : CyclotomicPrimeField ℓ) * pb.basis i
        = ∑ k ∈ Finset.range (ℓ - 1),
            (unitsCoeffNat ℓ c k : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ k := by
          have hbasis : ∑ i : Fin pb.dim, (coeff i : CyclotomicPrimeField ℓ) * pb.basis i =
              ∑ i : Fin pb.dim,
                (unitsCoeffNat ℓ c i.val : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ i.val := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hgen : pb.gen = cycloRootSub ℓ := hζ.powerBasis_gen ℚ
            rw [PowerBasis.coe_basis, hgen]
          rw [hbasis, Fin.sum_univ_eq_sum_range
            (fun k ↦ (unitsCoeffNat ℓ c k : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ k)
            pb.dim, hpb_dim]
      _ = (-(c (-1) : CyclotomicPrimeField ℓ)) * 1 +
            ∑ k ∈ (Finset.range (ℓ - 1)).erase 0,
              (unitsCoeffNat ℓ c k : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ k := by
          rw [← Finset.add_sum_erase _ _ h0_mem]; congr 1; simp [unitsCoeffNat]
      _ = (c (-1) : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ ((-1 : (ZMod ℓ)ˣ) : ZMod ℓ).val +
            ∑ u ∈ Finset.univ.erase (-1 : (ZMod ℓ)ˣ),
              (c u : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ (u : ZMod ℓ).val := by
          rw [hneg_val, hpow_last, sum_erase_neg_one_units_cycloRootSub ℓ c]
          rw [← Finset.add_sum_erase (Finset.range (ℓ - 1)) (fun k ↦ cycloRootSub ℓ ^ k) h0_mem,
            pow_zero]
          push_cast
          rw [mul_neg, mul_add, Finset.mul_sum]
          have hsum_split :
              ∑ x ∈ (Finset.range (ℓ - 1)).erase 0,
                ((unitsCoeffNat ℓ c x : CyclotomicPrimeField ℓ) +
                  (c (-1) : CyclotomicPrimeField ℓ)) * cycloRootSub ℓ ^ x =
              (∑ x ∈ (Finset.range (ℓ - 1)).erase 0,
                (unitsCoeffNat ℓ c x : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ x) +
              (∑ x ∈ (Finset.range (ℓ - 1)).erase 0,
                (c (-1) : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ x) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum_split]; ring
      _ = 0 := hsplit
  have hlin := linearIndependent_iff'.mp pb.basis.linearIndependent Finset.univ coeff
    (by simpa [Algebra.smul_def] using hrel)
  have hc_neg : c (-1) = 0 := by
    have h0lt : 0 < pb.dim := by rw [hpb_dim]; have := hp.two_le; omega
    simpa [coeff, unitsCoeffNat] using hlin ⟨0, h0lt⟩ (Finset.mem_univ _)
  intro u
  by_cases hu : u = -1
  · rwa [hu]
  · have hu_lt' : (u : ZMod ℓ).val < ℓ - 1 := by
      have hlt := (u : ZMod ℓ).val_lt
      have hne : (u : ZMod ℓ).val ≠ ℓ - 1 := fun heq ↦ hu <| Units.ext <| by
        rw [← ZMod.natCast_zmod_val (u : ZMod ℓ), heq, ← hneg_val, ZMod.natCast_zmod_val]
      omega
    have hu_ne0 : (u : ZMod ℓ).val ≠ 0 := fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h0)
    have hi := hlin ⟨(u : ZMod ℓ).val, by rwa [hpb_dim]⟩ (Finset.mem_univ _)
    dsimp [coeff, unitsCoeffNat] at hi
    simp only [hu_ne0, ↓reduceDIte, hu_lt', hc_neg, sub_zero] at hi
    have hu_eq : ZMod.unitOfCoprime (u : ZMod ℓ).val
        (unitOfCoprime_of_lt_sub_one ℓ hu_ne0 hu_lt') = u := by
      apply Units.ext; simp [ZMod.coe_unitOfCoprime]
    rwa [hu_eq] at hi

theorem quinticGaussPeriodSub_not_mem_bot (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    quinticGaussPeriodSub ℓ ∉ (⊥ : IntermediateField ℚ (CyclotomicPrimeField ℓ)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  intro hbot
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hbot
  have hnot_top : fifthPowerUnits ℓ ≠ ⊤ := by
    intro htop
    have := index_fifthPowerUnits ℓ hℓ5
    rw [htop, Subgroup.index_top] at this
    omega
  have hex_not : ∃ v : (ZMod ℓ)ˣ, v ∉ fifthPowerUnits ℓ := by
    by_contra hall
    push Not at hall
    apply hnot_top
    ext v
    simp [hall v]
  obtain ⟨v, hv⟩ := hex_not
  have hfix : (cyclotomicPrimeGalEquiv ℓ).symm v (quinticGaussPeriodSub ℓ) =
      quinticGaussPeriodSub ℓ := by
    rw [← hq]
    exact AlgEquiv.commutes _ q
  rw [cyclotomicPrimeGalEquiv_symm_apply_quinticGaussPeriodSub,
    quinticGaussPeriodSub_eq_sum ℓ] at hfix
  let c : (ZMod ℓ)ˣ → ℚ := fun w ↦
    (if v⁻¹ * w ∈ fifthPowerUnits ℓ then (1 : ℚ) else 0) -
      (if w ∈ fifthPowerUnits ℓ then (1 : ℚ) else 0)
  have hdiff : ∑ w : (ZMod ℓ)ˣ,
      (c w : CyclotomicPrimeField ℓ) * cycloRootSub ℓ ^ (w : ZMod ℓ).val = 0 := by
    have hsub := sub_eq_zero.mpr hfix
    rw [← Finset.sum_sub_distrib] at hsub
    convert hsub using 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp [c]
    split_ifs <;> simp
  have hall0 := units_pow_cycloRootSub_eq_zero_imp ℓ c hdiff v
  dsimp [c] at hall0
  simp [hv] at hall0

theorem finrank_fixedField_fifthPowerGalSubgroup (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    Module.finrank ℚ (IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)) = 5 := by
  set F := IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)
  have hmul := Module.finrank_mul_finrank ℚ F (CyclotomicPrimeField ℓ)
  rw [IntermediateField.finrank_fixedField_eq_card, card_fifthPowerGalSubgroup ℓ hℓ5,
    finrank_cyclotomicPrimeField ℓ] at hmul
  have h11 := ell_ge_eleven ℓ hℓ5
  have hdvd : 5 ∣ ℓ - 1 := by omega
  have hm_pos : 0 < (ℓ - 1) / 5 := by omega
  have hm5 : 5 * ((ℓ - 1) / 5) = ℓ - 1 := by rw [mul_comm]; exact Nat.div_mul_cancel hdvd
  exact Nat.eq_of_mul_eq_mul_right hm_pos (hmul.trans hm5.symm)

theorem adjoin_quinticGaussPeriodSub_eq_fixedField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    ℚ⟮quinticGaussPeriodSub ℓ⟯ = IntermediateField.fixedField (fifthPowerGalSubgroup ℓ) := by
  set F := IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)
  let ηF : F := ⟨quinticGaussPeriodSub ℓ, quinticGaussPeriodSub_mem_fixedField ℓ⟩
  let E_in_F : IntermediateField ℚ F := ℚ⟮ηF⟯
  have hmap : E_in_F.map F.val = ℚ⟮quinticGaussPeriodSub ℓ⟯ := by
    dsimp [E_in_F]
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hfin_F : Module.finrank ℚ F = 5 := finrank_fixedField_fifthPowerGalSubgroup ℓ hℓ5
  have : IsSimpleOrder (IntermediateField ℚ F) :=
    IntermediateField.isSimpleOrder_of_finrank_prime ℚ F (by rw [hfin_F]; decide)
  have htop : E_in_F = ⊤ := by
    rcases eq_bot_or_eq_top E_in_F with hbot | htop
    · exfalso
      apply quinticGaussPeriodSub_not_mem_bot ℓ hℓ5
      have hbot_map : E_in_F.map F.val = ⊥ := by
        rw [hbot]
        ext x
        simp [IntermediateField.mem_bot]
      rw [← hbot_map, hmap]
      exact IntermediateField.mem_adjoin_simple_self ℚ (quinticGaussPeriodSub ℓ)
    · exact htop
  rw [← hmap, htop]
  ext x
  constructor
  · rintro ⟨y, -, rfl⟩; exact y.prop
  · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩

/-- `ℚ`-algebra equivalence between `fixedField (fifthPowerGalSubgroup ℓ)` and `CyclicQuinticField ℓ`. -/
def fixedFieldEquivCyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    IntermediateField.fixedField (fifthPowerGalSubgroup ℓ) ≃ₐ[ℚ] CyclicQuinticField ℓ := by
  have hmap : (IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)).map
      (CyclotomicPrimeField ℓ).val = CyclicQuinticField ℓ := by
    rw [← adjoin_quinticGaussPeriodSub_eq_fixedField ℓ hℓ5, IntermediateField.adjoin_map,
      Set.image_singleton]
    change ℚ⟮(quinticGaussPeriodSub ℓ : ℂ)⟯ = CyclicQuinticField ℓ
    rw [coe_quinticGaussPeriodSub]
    rfl
  exact (IntermediateField.equivMap
    (IntermediateField.fixedField (fifthPowerGalSubgroup ℓ))
    (CyclotomicPrimeField ℓ).val).trans (IntermediateField.equivOfEq hmap)

theorem finrank_cyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    Module.finrank ℚ (CyclicQuinticField ℓ) = 5 := by
  rw [← (fixedFieldEquivCyclicQuinticField ℓ hℓ5).toLinearEquiv.finrank_eq]
  exact finrank_fixedField_fifthPowerGalSubgroup ℓ hℓ5

theorem isGalois_cyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    IsGalois ℚ (CyclicQuinticField ℓ) := by
  have : IsGalois ℚ (IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)) :=
    IsGalois.of_fixedField_normal_subgroup (fifthPowerGalSubgroup ℓ)
  exact IsGalois.of_algEquiv (fixedFieldEquivCyclicQuinticField ℓ hℓ5)

theorem card_gal_cyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    Nat.card Gal((CyclicQuinticField ℓ) / ℚ) = 5 := by
  have := isGalois_cyclicQuinticField ℓ hℓ5
  rw [IsGalois.card_aut_eq_finrank ℚ (CyclicQuinticField ℓ), finrank_cyclicQuinticField ℓ hℓ5]

theorem isCyclic_gal_cyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    IsCyclic Gal((CyclicQuinticField ℓ) / ℚ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact isCyclic_of_prime_card (card_gal_cyclicQuinticField ℓ hℓ5)

theorem conj_quinticGaussPeriod (ℓ : ℕ) [Fact ℓ.Prime] :
    starRingEnd ℂ (quinticGaussPeriod ℓ) = quinticGaussPeriod ℓ := by
  have hp : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hp.ne_zero⟩
  unfold quinticGaussPeriod
  simp only [hp.ne_zero, ↓reduceDIte, Finset.sum_filter, map_sum]
  have hconj_pow : ∀ u : (ZMod ℓ)ˣ,
      starRingEnd ℂ (cycloRoot ℓ ^ (u : ZMod ℓ).val) =
        cycloRoot ℓ ^ ((-u : (ZMod ℓ)ˣ) : ZMod ℓ).val := by
    intro u
    rw [map_pow]
    have hconj1 : starRingEnd ℂ (cycloRoot ℓ) = (cycloRoot ℓ)⁻¹ := by
      unfold cycloRoot
      rw [← Complex.exp_conj]
      have harg : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I / (ℓ : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I / (ℓ : ℂ)) := by
        simp [Complex.conj_I, neg_div, map_ofNat]
      rw [harg, Complex.exp_neg]
    rw [hconj1, inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    have hval : ((-u : (ZMod ℓ)ˣ) : ZMod ℓ).val = ℓ - (u : ZMod ℓ).val := by
      change (-(u : ZMod ℓ)).val = ℓ - (u : ZMod ℓ).val
      rw [ZMod.neg_val]
      simp [u.ne_zero]
    rw [hval, Nat.add_sub_of_le (u : ZMod ℓ).val_lt.le]
    exact cycloRoot_pow ℓ
  calc ∑ u : (ZMod ℓ)ˣ,
        (starRingEnd ℂ) (if u ∈ fifthPowerUnits ℓ then cycloRoot ℓ ^ (u : ZMod ℓ).val else 0)
      = ∑ u : (ZMod ℓ)ˣ,
          if u ∈ fifthPowerUnits ℓ then cycloRoot ℓ ^ ((-u : (ZMod ℓ)ˣ) : ZMod ℓ).val else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs
        · exact hconj_pow u
        · exact map_zero _
    _ = ∑ w : (ZMod ℓ)ˣ,
          if w ∈ fifthPowerUnits ℓ then cycloRoot ℓ ^ (w : ZMod ℓ).val else 0 := by
        rw [← Equiv.sum_comp (Equiv.neg (ZMod ℓ)ˣ)
          (fun w ↦ if w ∈ fifthPowerUnits ℓ then cycloRoot ℓ ^ (w : ZMod ℓ).val else 0)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hneg_mem : (-u ∈ fifthPowerUnits ℓ) ↔ (u ∈ fifthPowerUnits ℓ) := by
          rw [← neg_one_mul u]
          exact (fifthPowerUnits ℓ).mul_mem_cancel_left (neg_one_mem_fifthPowerUnits ℓ)
        simp [Equiv.neg, hneg_mem]

private def complexRealIntermediateField : IntermediateField ℚ ℂ where
  carrier := {z : ℂ | starRingEnd ℂ z = z}
  add_mem' {a b} ha hb := by change starRingEnd ℂ (a + b) = a + b; rw [map_add, ha, hb]
  zero_mem' := map_zero _
  mul_mem' {a b} ha hb := by change starRingEnd ℂ (a * b) = a * b; rw [map_mul, ha, hb]
  one_mem' := map_one _
  inv_mem' {a} ha := by change starRingEnd ℂ a⁻¹ = a⁻¹; rw [map_inv₀, ha]
  algebraMap_mem' q := by change starRingEnd ℂ (algebraMap ℚ ℂ q) = _; simp

theorem isTotallyReal_cyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    NumberField.IsTotallyReal (CyclicQuinticField ℓ) := by
  have := isGalois_cyclicQuinticField ℓ hℓ5
  have hle_real : CyclicQuinticField ℓ ≤ complexRealIntermediateField := by
    unfold CyclicQuinticField
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact conj_quinticGaussPeriod ℓ
  rw [NumberField.isTotallyReal_iff]
  intro w
  rw [InfinitePlace.isReal_iff]
  let φ := w.embedding
  let φ_alg : CyclicQuinticField ℓ →ₐ[ℚ] ℂ := φ.toRatAlgHom
  have hrange : φ_alg.fieldRange = CyclicQuinticField ℓ :=
    AlgHom.fieldRange_of_normal (E := CyclicQuinticField ℓ) φ_alg
  let σ : Gal((CyclicQuinticField ℓ) / ℚ) :=
    (AlgEquiv.ofInjectiveField φ_alg).trans (IntermediateField.equivOfEq hrange)
  ext x
  have hφx : φ x = (σ x : ℂ) := rfl
  rw [ComplexEmbedding.conjugate_coe_eq, hφx]
  exact hle_real (σ x).prop

theorem nrComplexPlaces_cyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    InfinitePlace.nrComplexPlaces (CyclicQuinticField ℓ) = 0 := by
  have := isTotallyReal_cyclicQuinticField ℓ hℓ5
  exact NumberField.nrComplexPlaces_eq_zero_iff.mpr inferInstance

theorem nrRealPlaces_cyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    InfinitePlace.nrRealPlaces (CyclicQuinticField ℓ) = 5 := by
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank (CyclicQuinticField ℓ)
  change InfinitePlace.nrRealPlaces (CyclicQuinticField ℓ) +
    2 * InfinitePlace.nrComplexPlaces (CyclicQuinticField ℓ) =
    Module.finrank ℚ (CyclicQuinticField ℓ) at hsum
  rw [nrComplexPlaces_cyclicQuinticField ℓ hℓ5, finrank_cyclicQuinticField ℓ hℓ5] at hsum
  omega
/-- Principal uniformizer `π_ℓ = ∏_{u ∈ ((ℤ/ℓℤ)ˣ)^5} (ζ_ℓ^u - 1)` inside `CyclotomicPrimeField ℓ`. -/
def quinticUniformizerSub (ℓ : ℕ) : CyclotomicPrimeField ℓ :=
  if hℓ : ℓ = 0 then 1
  else
    letI : NeZero ℓ := ⟨hℓ⟩
    ∏ u : (ZMod ℓ)ˣ, if u ∈ fifthPowerUnits ℓ then (cycloRootSub ℓ ^ (u : ZMod ℓ).val - 1) else 1

theorem quinticUniformizerSub_eq_prod (ℓ : ℕ) [Fact ℓ.Prime] :
    have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    quinticUniformizerSub ℓ =
      ∏ u : (ZMod ℓ)ˣ,
        if u ∈ fifthPowerUnits ℓ then (cycloRootSub ℓ ^ (u : ZMod ℓ).val - 1) else 1 := by
  have hne : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  unfold quinticUniformizerSub
  simp only [hne, ↓reduceDIte]

theorem quinticUniformizerSub_mem_fixedField (ℓ : ℕ) [Fact ℓ.Prime] :
    quinticUniformizerSub ℓ ∈ IntermediateField.fixedField (fifthPowerGalSubgroup ℓ) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  set v := cyclotomicPrimeGalEquiv ℓ σ
  have hv : v ∈ fifthPowerUnits ℓ := hσ
  have hσ_eq : (cyclotomicPrimeGalEquiv ℓ).symm v = σ :=
    (cyclotomicPrimeGalEquiv ℓ).symm_apply_apply σ
  rw [← hσ_eq, quinticUniformizerSub_eq_prod ℓ, map_prod]
  calc ∏ u : (ZMod ℓ)ˣ,
        (cyclotomicPrimeGalEquiv ℓ).symm v
          (if u ∈ fifthPowerUnits ℓ then cycloRootSub ℓ ^ (u : ZMod ℓ).val - 1 else 1)
      = ∏ u : (ZMod ℓ)ˣ,
          if u ∈ fifthPowerUnits ℓ then
            cycloRootSub ℓ ^ ((v * u : (ZMod ℓ)ˣ) : ZMod ℓ).val - 1 else 1 := by
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        split_ifs
        · rw [map_sub, map_one, map_pow, cyclotomicPrimeGalEquiv_symm_apply_cycloRootSub,
            pow_cycloRootSub_mul_val]
        · exact map_one _
    _ = ∏ w : (ZMod ℓ)ˣ,
          if w ∈ fifthPowerUnits ℓ then cycloRootSub ℓ ^ (w : ZMod ℓ).val - 1 else 1 := by
        rw [← Equiv.prod_comp (Equiv.mulLeft v)
          (fun w ↦ if w ∈ fifthPowerUnits ℓ then
            cycloRootSub ℓ ^ (w : ZMod ℓ).val - 1 else 1)]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        have hmem : (v * u ∈ fifthPowerUnits ℓ) ↔ (u ∈ fifthPowerUnits ℓ) :=
          (fifthPowerUnits ℓ).mul_mem_cancel_left hv
        simp [Equiv.mulLeft, hmem]

/-- Principal uniformizer `π_ℓ` in `CyclicQuinticField ℓ`. -/
def quinticUniformizer (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) : CyclicQuinticField ℓ :=
  fixedFieldEquivCyclicQuinticField ℓ hℓ5
    ⟨quinticUniformizerSub ℓ, quinticUniformizerSub_mem_fixedField ℓ⟩

theorem isIntegral_quinticUniformizer (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    IsIntegral ℤ (quinticUniformizer ℓ hℓ5) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hintL : IsIntegral ℤ (quinticUniformizerSub ℓ) := by
    rw [quinticUniformizerSub_eq_prod ℓ]
    refine IsIntegral.prod _ fun u _ ↦ ?_
    split_ifs
    · exact IsIntegral.sub (IsIntegral.pow
        ((isPrimitiveRoot_cycloRootSub ℓ).isIntegral (Fact.out : ℓ.Prime).pos) _) isIntegral_one
    · exact isIntegral_one
  let F := IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)
  have hintF : IsIntegral ℤ
      (⟨quinticUniformizerSub ℓ, quinticUniformizerSub_mem_fixedField ℓ⟩ : F) :=
    (isIntegral_algHom_iff F.val.toRingHom.toIntAlgHom F.val.injective).mp hintL
  exact hintF.map (fixedFieldEquivCyclicQuinticField ℓ hℓ5).toRingEquiv.toRingHom.toIntAlgHom

/-- Principal uniformizer `π_ℓ ∈ 𝓞 (CyclicQuinticField ℓ)` above `ℓ`. -/
def quinticUniformizerInt (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    𝓞 (CyclicQuinticField ℓ) :=
  ⟨quinticUniformizer ℓ hℓ5, isIntegral_quinticUniformizer ℓ hℓ5⟩

theorem norm_quinticUniformizerInt (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    Algebra.norm ℤ (quinticUniformizerInt ℓ hℓ5) = (ℓ : ℤ) := by
  have hp : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hp.ne_zero⟩
  have h11 := ell_ge_eleven ℓ hℓ5
  let F := IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)
  let xF : F := ⟨quinticUniformizerSub ℓ, quinticUniformizerSub_mem_fixedField ℓ⟩
  have hnorm_rat : ((Algebra.norm ℤ (quinticUniformizerInt ℓ hℓ5) : ℤ) : ℚ) =
      Algebra.norm ℚ (quinticUniformizer ℓ hℓ5) :=
    Algebra.coe_norm_int (quinticUniformizerInt ℓ hℓ5)
  have hnorm_equiv : Algebra.norm ℚ (quinticUniformizer ℓ hℓ5) = Algebra.norm ℚ xF :=
    Algebra.norm_eq_of_algEquiv (fixedFieldEquivCyclicQuinticField ℓ hℓ5) xF
  have hxF_eq : xF = Algebra.norm F (cycloRootSub ℓ - 1) := by
    apply Subtype.ext
    change quinticUniformizerSub ℓ = algebraMap F (CyclotomicPrimeField ℓ)
      (Algebra.norm F (cycloRootSub ℓ - 1))
    rw [Algebra.norm_eq_prod_automorphisms]
    have hfix : F.fixingSubgroup = fifthPowerGalSubgroup ℓ :=
      IntermediateField.fixingSubgroup_fixedField (fifthPowerGalSubgroup ℓ)
    let eSub : fifthPowerGalSubgroup ℓ ≃* fifthPowerUnits ℓ :=
      { toFun := fun g ↦ ⟨cyclotomicPrimeGalEquiv ℓ g.1, g.2⟩
        invFun := fun u ↦ ⟨(cyclotomicPrimeGalEquiv ℓ).symm u.1, by
          change cyclotomicPrimeGalEquiv ℓ ((cyclotomicPrimeGalEquiv ℓ).symm u.1) ∈
            fifthPowerUnits ℓ
          rw [(cyclotomicPrimeGalEquiv ℓ).apply_symm_apply]; exact u.2⟩
        left_inv := fun g ↦ Subtype.ext ((cyclotomicPrimeGalEquiv ℓ).symm_apply_apply g.1)
        right_inv := fun u ↦ Subtype.ext ((cyclotomicPrimeGalEquiv ℓ).apply_symm_apply u.1)
        map_mul' := fun a b ↦ Subtype.ext (map_mul (cyclotomicPrimeGalEquiv ℓ) a.1 b.1) }
    let eGal : Gal((CyclotomicPrimeField ℓ) / F) ≃* fifthPowerUnits ℓ :=
      F.fixingSubgroupEquiv.symm.trans ((MulEquiv.subgroupCongr hfix).trans eSub)
    rw [← eGal.symm.toEquiv.prod_comp, quinticUniformizerSub_eq_prod ℓ,
      Finset.prod_ite, Finset.prod_const_one, mul_one]
    symm
    refine Finset.prod_bij
      (fun (u : fifthPowerUnits ℓ) _ ↦ u.1)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ ↦ ?_)
    change ((cyclotomicPrimeGalEquiv ℓ).symm u.1) (cycloRootSub ℓ - 1) = _
    rw [map_sub, map_one, cyclotomicPrimeGalEquiv_symm_apply_cycloRootSub]
  have htrans : Algebra.norm ℚ xF = Algebra.norm ℚ (cycloRootSub ℓ - 1) := by
    rw [hxF_eq, Algebra.norm_norm]
  have hzeta_norm : Algebra.norm ℚ (cycloRootSub ℓ - 1) = (ℓ : ℚ) := by
    have hnormZ := (isPrimitiveRoot_cycloRootSub ℓ).norm_toInteger_sub_one_of_prime_ne_two'
      (by omega : ℓ ≠ 2)
    have hcoe := Algebra.coe_norm_int ((isPrimitiveRoot_cycloRootSub ℓ).toInteger - 1)
    rw [hnormZ] at hcoe
    have hsub_eq : (((isPrimitiveRoot_cycloRootSub ℓ).toInteger - 1 :
        𝓞 (CyclotomicPrimeField ℓ)) : CyclotomicPrimeField ℓ) = cycloRootSub ℓ - 1 := rfl
    rw [← hsub_eq]
    exact_mod_cast hcoe.symm
  exact_mod_cast hnorm_rat.trans (hnorm_equiv.trans (htrans.trans hzeta_norm))

theorem prime_quinticUniformizerInt (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    Prime (quinticUniformizerInt ℓ hℓ5) := by
  have hp : ℓ.Prime := Fact.out
  refine Ideal.prime_of_irreducible_absNorm_span (fun h0 ↦ ?_) ?_
  · have hnorm := norm_quinticUniformizerInt ℓ hℓ5
    rw [h0, Algebra.norm_zero] at hnorm
    exact hp.ne_zero (Int.ofNat_inj.mp hnorm.symm)
  · rw [Nat.irreducible_iff_prime, Ideal.absNorm_span_singleton,
      norm_quinticUniformizerInt ℓ hℓ5, Int.natAbs_natCast]
    exact Nat.prime_iff.mp hp
private theorem dvd_pow_sub_one_ring {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    x - 1 ∣ x ^ n - 1 :=
  ⟨∑ k ∈ Finset.range n, x ^ k, by rw [mul_comm, geom_sum_mul]⟩

private theorem associated_finset_prod {ι M : Type*} [CommMonoid M] (s : Finset ι)
    (f g : ι → M) (h : ∀ i ∈ s, Associated (f i) (g i)) :
    Associated (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a s)).mul_mul
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

private theorem associated_in_subring_of_overfield {K L : IntermediateField ℚ ℂ}
    [NumberField K] [NumberField L] {a b : 𝓞 K} {xL yL : 𝓞 L}
    (ha_ne : ((a : K) : ℂ) ≠ 0) (hb_ne : ((b : K) : ℂ) ≠ 0)
    (hax : ((xL : L) : ℂ) = ((a : K) : ℂ))
    (hby : ((yL : L) : ℂ) = ((b : K) : ℂ))
    (hassoc : Associated xL yL) :
    Associated a b := by
  obtain ⟨uL, huL⟩ := hassoc
  have huL_C : ((a : K) : ℂ) * (((uL : 𝓞 L) : L) : ℂ) = ((b : K) : ℂ) := by
    rw [← hax, ← hby]
    simpa using congrArg (fun z : 𝓞 L ↦ ((z : L) : ℂ)) huL
  have hu_coe : (((uL : 𝓞 L) : L) : ℂ) = ((b : K) : ℂ) / ((a : K) : ℂ) :=
    eq_div_of_mul_eq ha_ne (by rwa [mul_comm])
  have hu_inv_coe : (((↑(uL⁻¹) : 𝓞 L) : L) : ℂ) = ((a : K) : ℂ) / ((b : K) : ℂ) := by
    apply eq_div_of_mul_eq hb_ne
    have hc := congrArg (fun z : 𝓞 L ↦ ((z : L) : ℂ)) (Units.mul_inv uL)
    push_cast at hc
    rw [← huL_C, mul_comm _ (((a : K) : ℂ) * _), mul_assoc, hc, mul_one]
  let uK_val : K := (b : K) / (a : K)
  let vK_val : K := (a : K) / (b : K)
  let embC := K.val.toRingHom.toIntAlgHom
  have huK_int : IsIntegral ℤ uK_val := by
    rw [← isIntegral_algHom_iff embC K.val.injective]
    change IsIntegral ℤ (((b : K) : ℂ) / ((a : K) : ℂ))
    rw [← hu_coe]
    exact ((uL : 𝓞 L).isIntegral_coe).map L.val.toRingHom.toIntAlgHom
  have hvK_int : IsIntegral ℤ vK_val := by
    rw [← isIntegral_algHom_iff embC K.val.injective]
    change IsIntegral ℤ (((a : K) : ℂ) / ((b : K) : ℂ))
    rw [← hu_inv_coe]
    exact ((↑(uL⁻¹) : 𝓞 L).isIntegral_coe).map L.val.toRingHom.toIntAlgHom
  have ha_ne_K : (a : K) ≠ 0 := fun h ↦ ha_ne (congrArg Subtype.val h)
  have hb_ne_K : (b : K) ≠ 0 := fun h ↦ hb_ne (congrArg Subtype.val h)
  let uK : (𝓞 K)ˣ :=
    { val := ⟨uK_val, huK_int⟩
      inv := ⟨vK_val, hvK_int⟩
      val_inv := Subtype.ext (by
        change uK_val * vK_val = 1; dsimp [uK_val, vK_val]
        rw [div_mul_div_cancel₀ ha_ne_K, div_self hb_ne_K])
      inv_val := Subtype.ext (by
        change vK_val * uK_val = 1; dsimp [uK_val, vK_val]
        rw [div_mul_div_cancel₀ hb_ne_K, div_self ha_ne_K]) }
  refine ⟨uK, Subtype.ext ?_⟩
  change (a : K) * ((b : K) / (a : K)) = (b : K)
  exact mul_div_cancel₀ _ ha_ne_K

theorem associated_galRestrict_quinticUniformizerInt (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1)
    (σ : Gal((CyclicQuinticField ℓ) / ℚ)) :
    Associated (quinticUniformizerInt ℓ hℓ5)
      (galRestrict ℤ ℚ (CyclicQuinticField ℓ) (𝓞 (CyclicQuinticField ℓ)) σ
        (quinticUniformizerInt ℓ hℓ5)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let hζ := isPrimitiveRoot_cycloRootSub ℓ
  let ζint : 𝓞 (CyclotomicPrimeField ℓ) := hζ.toInteger
  have hassoc_L : ∀ u : (ZMod ℓ)ˣ, Associated (ζint - 1) (ζint ^ (u : ZMod ℓ).val - 1) := by
    intro u
    refine associated_of_dvd_dvd (dvd_pow_sub_one_ring ζint (u : ZMod ℓ).val) ?_
    have hw : (ζint ^ (u : ZMod ℓ).val) ^ ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ).val = ζint := by
      apply Subtype.ext
      change (cycloRootSub ℓ ^ (u : ZMod ℓ).val) ^ ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ).val = _
      rw [pow_cycloRootSub_mul_val, mul_inv_cancel, Units.val_one, ZMod.val_one, pow_one]
    conv_rhs => rw [← hw]
    exact dvd_pow_sub_one_ring (ζint ^ (u : ZMod ℓ).val) ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ).val
  let σF : Gal((IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)) / ℚ) :=
    (fixedFieldEquivCyclicQuinticField ℓ hℓ5).trans
      (σ.trans (fixedFieldEquivCyclicQuinticField ℓ hℓ5).symm)
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (CyclotomicPrimeField ℓ) σF
  let πL : 𝓞 (CyclotomicPrimeField ℓ) :=
    ∏ u : (ZMod ℓ)ˣ, if u ∈ fifthPowerUnits ℓ then (ζint ^ (u : ZMod ℓ).val - 1) else 1
  have hπL_coe : ((πL : CyclotomicPrimeField ℓ) : ℂ) =
      ((quinticUniformizer ℓ hℓ5 : CyclicQuinticField ℓ) : ℂ) := by
    change ((πL : CyclotomicPrimeField ℓ) : ℂ) = ((quinticUniformizerSub ℓ : _) : ℂ)
    congr 1; unfold πL; rw [quinticUniformizerSub_eq_prod ℓ]; push_cast
    refine Finset.prod_congr rfl fun u _ ↦ by split_ifs <;> rfl
  let τO := galRestrict ℤ ℚ (CyclotomicPrimeField ℓ) (𝓞 (CyclotomicPrimeField ℓ)) τ
  have hτπL_coe : ((τO πL : CyclotomicPrimeField ℓ) : ℂ) =
      (((galRestrict ℤ ℚ (CyclicQuinticField ℓ) (𝓞 (CyclicQuinticField ℓ)) σ
        (quinticUniformizerInt ℓ hℓ5) : 𝓞 (CyclicQuinticField ℓ)) :
          CyclicQuinticField ℓ) : ℂ) := by
    have h1 : ((τO πL : CyclotomicPrimeField ℓ) : ℂ) = (τ (πL : CyclotomicPrimeField ℓ) : ℂ) :=
      congrArg Subtype.val (algebraMap_galRestrictHom_apply ℤ ℚ (CyclotomicPrimeField ℓ)
        (𝓞 (CyclotomicPrimeField ℓ)) τ πL)
    rw [h1, (CyclotomicPrimeField ℓ).val.injective hπL_coe]
    let xF : IntermediateField.fixedField (fifthPowerGalSubgroup ℓ) :=
      ⟨quinticUniformizerSub ℓ, quinticUniformizerSub_mem_fixedField ℓ⟩
    have h3 : τ (xF : CyclotomicPrimeField ℓ) = ((σF xF : _) : CyclotomicPrimeField ℓ) := by
      have hcomm := AlgEquiv.restrictNormal_commutes τ
        (IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)) xF
      have hhom : τ.restrictNormal (IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)) = σF :=
        hτ
      rw [hhom] at hcomm; exact hcomm.symm
    change (τ (xF : CyclotomicPrimeField ℓ) : ℂ) = _; rw [h3]
    have hσF_eq : fixedFieldEquivCyclicQuinticField ℓ hℓ5 (σF xF) =
        σ (quinticUniformizer ℓ hℓ5) := by
      dsimp [σF, quinticUniformizer, xF]; rw [AlgEquiv.apply_symm_apply]
    change (fixedFieldEquivCyclicQuinticField ℓ hℓ5 (σF xF) : ℂ) = _
    rw [hσF_eq]
    exact (congrArg Subtype.val (algebraMap_galRestrictHom_apply ℤ ℚ (CyclicQuinticField ℓ)
      (𝓞 (CyclicQuinticField ℓ)) σ (quinticUniformizerInt ℓ hℓ5))).symm
  set v := cyclotomicPrimeGalEquiv ℓ τ
  have hassoc_πL : Associated πL (τO πL) := by
    have hτO_prod : τO πL = ∏ u : (ZMod ℓ)ˣ,
        if u ∈ fifthPowerUnits ℓ then (ζint ^ ((v * u : (ZMod ℓ)ˣ) : ZMod ℓ).val - 1) else 1 := by
      apply (IsFractionRing.injective (𝓞 (CyclotomicPrimeField ℓ)) (CyclotomicPrimeField ℓ))
      have hcoe_τ : algebraMap (𝓞 (CyclotomicPrimeField ℓ)) (CyclotomicPrimeField ℓ) (τO πL) =
          τ (πL : CyclotomicPrimeField ℓ) :=
        algebraMap_galRestrictHom_apply ℤ ℚ (CyclotomicPrimeField ℓ)
          (𝓞 (CyclotomicPrimeField ℓ)) τ πL
      rw [hcoe_τ, ← (cyclotomicPrimeGalEquiv ℓ).symm_apply_apply τ]
      unfold πL; push_cast; rw [map_prod]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      split_ifs
      · push_cast
        rw [map_sub, map_one, map_pow]
        change ((cyclotomicPrimeGalEquiv ℓ).symm ((cyclotomicPrimeGalEquiv ℓ) τ)
            (cycloRootSub ℓ)) ^ (u : ZMod ℓ).val - 1 =
          cycloRootSub ℓ ^ ((v * u : (ZMod ℓ)ˣ) : ZMod ℓ).val - 1
        rw [cyclotomicPrimeGalEquiv_symm_apply_cycloRootSub, pow_cycloRootSub_mul_val]
      · simp
    rw [hτO_prod]; unfold πL
    refine associated_finset_prod Finset.univ _ _ fun u _ ↦ ?_
    split_ifs
    · exact (hassoc_L u).symm.trans (hassoc_L (v * u))
    · exact Associated.refl 1
  set a := quinticUniformizerInt ℓ hℓ5
  set b := galRestrict ℤ ℚ (CyclicQuinticField ℓ) (𝓞 (CyclicQuinticField ℓ)) σ a
  exact associated_in_subring_of_overfield
    (fun h0 ↦ (prime_quinticUniformizerInt ℓ hℓ5).ne_zero (Subtype.ext (Subtype.ext h0)))
    (fun h0 ↦ (prime_quinticUniformizerInt ℓ hℓ5).ne_zero
      ((galRestrict ℤ ℚ (CyclicQuinticField ℓ) (𝓞 (CyclicQuinticField ℓ)) σ).injective
        ((Subtype.ext (Subtype.ext h0) : b = 0).trans (map_zero _).symm)))
    hπL_coe hτπL_coe hassoc_πL

theorem span_quinticUniformizerInt_pow_five (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    (Ideal.span {quinticUniformizerInt ℓ hℓ5}) ^ 5 =
      Ideal.span {(ℓ : 𝓞 (CyclicQuinticField ℓ))} := by
  have := isGalois_cyclicQuinticField ℓ hℓ5
  have hcard : Fintype.card Gal((CyclicQuinticField ℓ) / ℚ) = 5 := by
    rw [← Nat.card_eq_fintype_card, card_gal_cyclicQuinticField ℓ hℓ5]
  have hnorm_prod : ((ℓ : 𝓞 (CyclicQuinticField ℓ))) =
      ∏ σ : Gal((CyclicQuinticField ℓ) / ℚ),
        galRestrict ℤ ℚ (CyclicQuinticField ℓ) (𝓞 (CyclicQuinticField ℓ)) σ
          (quinticUniformizerInt ℓ hℓ5) := by
    apply (IsFractionRing.injective (𝓞 (CyclicQuinticField ℓ)) (CyclicQuinticField ℓ))
    have h1 := norm_quinticUniformizerInt ℓ hℓ5
    have h2 := Algebra.coe_norm_int (quinticUniformizerInt ℓ hℓ5)
    rw [h1] at h2
    have hLHS : algebraMap (𝓞 (CyclicQuinticField ℓ)) (CyclicQuinticField ℓ)
        (ℓ : 𝓞 (CyclicQuinticField ℓ)) =
        algebraMap ℚ (CyclicQuinticField ℓ) (ℓ : ℚ) := by
      simp
    rw [Int.cast_natCast] at h2
    rw [hLHS, h2, Algebra.norm_eq_prod_automorphisms, map_prod]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    exact (algebraMap_galRestrictHom_apply ℤ ℚ (CyclicQuinticField ℓ)
      (𝓞 (CyclicQuinticField ℓ)) σ (quinticUniformizerInt ℓ hℓ5)).symm
  have hassoc_prod : Associated (quinticUniformizerInt ℓ hℓ5 ^ 5)
      (ℓ : 𝓞 (CyclicQuinticField ℓ)) := by
    rw [hnorm_prod]
    have hpow : quinticUniformizerInt ℓ hℓ5 ^ 5 =
        ∏ _σ : Gal((CyclicQuinticField ℓ) / ℚ), quinticUniformizerInt ℓ hℓ5 := by
      rw [Finset.prod_const, Finset.card_univ, hcard]
    rw [hpow]
    exact associated_finset_prod Finset.univ _ _ fun σ _ ↦
      associated_galRestrict_quinticUniformizerInt ℓ hℓ5 σ
  rw [Ideal.span_singleton_pow]
  exact Ideal.span_singleton_eq_span_singleton.mpr hassoc_prod

theorem discr_cyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    NumberField.discr (CyclicQuinticField ℓ) = (ℓ : ℤ) ^ 4 := by
  have hp : ℓ.Prime := Fact.out
  have h11 := ell_ge_eleven ℓ hℓ5
  let F := IntermediateField.fixedField (fifthPowerGalSubgroup ℓ)
  have hdiscr_eq : NumberField.discr (CyclicQuinticField ℓ) = NumberField.discr F :=
    (NumberField.discr_eq_discr_of_algEquiv F (fixedFieldEquivCyclicQuinticField ℓ hℓ5)).symm
  have hdiscrL : (NumberField.discr (CyclotomicPrimeField ℓ)).natAbs = ℓ ^ (ℓ - 2) := by
    rw [IsCyclotomicExtension.Rat.discr_prime ℓ (CyclotomicPrimeField ℓ)]
    simp [Int.natAbs_mul, Int.natAbs_pow]
  have htower := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    F (𝓞 F) (CyclotomicPrimeField ℓ) (𝓞 (CyclotomicPrimeField ℓ))
  have hfin_FL : Module.finrank F (CyclotomicPrimeField ℓ) = (ℓ - 1) / 5 := by
    rw [IntermediateField.finrank_fixedField_eq_card, card_fifthPowerGalSubgroup ℓ hℓ5]
  rw [hdiscrL, hfin_FL, ← hdiscr_eq] at htower
  set D := (NumberField.discr (CyclicQuinticField ℓ)).natAbs
  set m := (ℓ - 1) / 5
  have hm_pos : 0 < m := by omega
  have hm5 : 5 * m = ℓ - 1 := by
    rw [mul_comm]
    exact Nat.div_mul_cancel (by omega)
  have hdvd_pow : D ^ m ∣ ℓ ^ (ℓ - 2) := ⟨_, htower.trans (mul_comm _ _)⟩
  have hdvd_ell : D ∣ ℓ ^ (ℓ - 2) :=
    dvd_trans (dvd_pow_self D hm_pos.ne') hdvd_pow
  obtain ⟨a, _, hD_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_ell
  have ha_le4 : a ≤ 4 := by
    have hpow_dvd : ℓ ^ (a * m) ∣ ℓ ^ (ℓ - 2) := by rwa [hD_eq, ← pow_mul] at hdvd_pow
    have hle_exp : a * m ≤ ℓ - 2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpow_dvd
    by_contra hgt
    have ha5 : 5 ≤ a := by omega
    have h5m : 5 * m ≤ a * m := Nat.mul_le_mul_right m ha5
    omega
  let p_int : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
  have hℓ_prime_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : p_int.IsMaximal :=
    ((Ideal.span_singleton_prime hℓ_prime_int.ne_zero).mpr hℓ_prime_int).isMaximal
      (by simpa [p_int] using hℓ_prime_int.ne_zero)
  have hp_ne_bot : p_int ≠ ⊥ := by
    intro hbot
    exact hℓ_prime_int.ne_zero (Ideal.span_singleton_eq_bot.mp hbot)
  let P : Ideal (𝓞 (CyclicQuinticField ℓ)) := Ideal.span {quinticUniformizerInt ℓ hℓ5}
  have hP5 : P ^ 5 ∣ p_int.map (algebraMap ℤ (𝓞 (CyclicQuinticField ℓ))) := by
    have hmap_eq : p_int.map (algebraMap ℤ (𝓞 (CyclicQuinticField ℓ))) =
        Ideal.span {(ℓ : 𝓞 (CyclicQuinticField ℓ))} := by
      rw [Ideal.map_span, Set.image_singleton]
      simp
    rw [hmap_eq, ← span_quinticUniformizerInt_pow_five ℓ hℓ5]
  have hdiff_dvd : P ^ (5 - 1) ∣ differentIdeal ℤ (𝓞 (CyclicQuinticField ℓ)) :=
    pow_sub_one_dvd_differentIdeal ℤ P 5 hp_ne_bot hP5
  have hnorm_P : Ideal.absNorm P = ℓ := by
    rw [Ideal.absNorm_span_singleton, norm_quinticUniformizerInt ℓ hℓ5, Int.natAbs_natCast]
  have hnorm_dvd : ℓ ^ 4 ∣ D := by
    have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdiff_dvd)
    rwa [map_pow, hnorm_P,
      NumberField.absNorm_differentIdeal (CyclicQuinticField ℓ) (𝓞 (CyclicQuinticField ℓ))] at hd
  have ha_ge4 : 4 ≤ a := by
    rw [hD_eq] at hnorm_dvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hnorm_dvd
  have ha4 : a = 4 := le_antisymm ha_le4 ha_ge4
  have hD4 : D = ℓ ^ 4 := by rw [hD_eq, ha4]
  have hsign := NumberField.sign_discr (CyclicQuinticField ℓ)
  rw [nrComplexPlaces_cyclicQuinticField ℓ hℓ5, pow_zero] at hsign
  have hval := Int.sign_mul_natAbs (NumberField.discr (CyclicQuinticField ℓ))
  rw [hsign, one_mul] at hval
  change ((D : ℤ)) = NumberField.discr (CyclicQuinticField ℓ) at hval
  rw [← hval, hD4]
  push_cast
  rfl

/-! ## Section 3: Unconditional Genus Theory `5 ∤ h(K_ℓ)` and Splitting/Inertness of `11` -/

section GenusTheory

open scoped nonZeroDivisors Pointwise

private abbrev galIntEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ)) :
    𝓞 (CyclicQuinticField ℓ) ≃ₐ[ℤ] 𝓞 (CyclicQuinticField ℓ) :=
  galRestrict ℤ ℚ (CyclicQuinticField ℓ) (𝓞 (CyclicQuinticField ℓ)) σ

private def galMapIdeal (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ))
    (I : Ideal (𝓞 (CyclicQuinticField ℓ))) :
    Ideal (𝓞 (CyclicQuinticField ℓ)) :=
  Ideal.map (galIntEquiv ℓ σ).toRingHom I

private theorem mem_galMapIdeal_iff (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ))
    (I : Ideal (𝓞 (CyclicQuinticField ℓ))) (x : 𝓞 (CyclicQuinticField ℓ)) :
    x ∈ galMapIdeal ℓ σ I ↔ (galIntEquiv ℓ σ).symm x ∈ I := by
  unfold galMapIdeal
  rw [Ideal.mem_map_iff_of_surjective (galIntEquiv ℓ σ).toRingHom
    (galIntEquiv ℓ σ).toRingEquiv.surjective]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ((galIntEquiv ℓ σ).symm_apply_apply y).symm ▸ hy
  · intro hx
    exact ⟨(galIntEquiv ℓ σ).symm x, hx, (galIntEquiv ℓ σ).apply_symm_apply x⟩

private theorem smul_ideal_eq_galMapIdeal (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ))
    (I : Ideal (𝓞 (CyclicQuinticField ℓ))) :
    σ • I = galMapIdeal ℓ σ I := by
  rw [Ideal.pointwise_smul_def]
  unfold galMapIdeal
  congr 1
  refine RingHom.ext fun y ↦ Subtype.ext ?_
  have hrhs := algebraMap_galRestrict_apply (A := ℤ) (K := ℚ)
    (L := CyclicQuinticField ℓ) (B := 𝓞 (CyclicQuinticField ℓ)) σ y
  exact hrhs.symm

private theorem galMapIdeal_one (ℓ : ℕ) [Fact ℓ.Prime]
    (I : Ideal (𝓞 (CyclicQuinticField ℓ))) :
    galMapIdeal ℓ 1 I = I := by
  rw [← smul_ideal_eq_galMapIdeal, one_smul]

private theorem galMapIdeal_mul_gal (ℓ : ℕ) [Fact ℓ.Prime]
    (σ τ : Gal((CyclicQuinticField ℓ) / ℚ))
    (I : Ideal (𝓞 (CyclicQuinticField ℓ))) :
    galMapIdeal ℓ (σ * τ) I = galMapIdeal ℓ σ (galMapIdeal ℓ τ I) := by
  rw [← smul_ideal_eq_galMapIdeal, ← smul_ideal_eq_galMapIdeal,
    ← smul_ideal_eq_galMapIdeal, mul_smul]

private theorem galMapIdeal_mul (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ))
    (I J : Ideal (𝓞 (CyclicQuinticField ℓ))) :
    galMapIdeal ℓ σ (I * J) = galMapIdeal ℓ σ I * galMapIdeal ℓ σ J :=
  Ideal.map_mul (galIntEquiv ℓ σ).toRingHom I J

private theorem galMapIdeal_span_singleton (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ)) (x : 𝓞 (CyclicQuinticField ℓ)) :
    galMapIdeal ℓ σ (Ideal.span {x}) = Ideal.span {galIntEquiv ℓ σ x} := by
  unfold galMapIdeal
  rw [Ideal.map_span, Set.image_singleton]
  rfl

private theorem absNorm_galMapIdeal (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ))
    (I : Ideal (𝓞 (CyclicQuinticField ℓ))) :
    Ideal.absNorm (galMapIdeal ℓ σ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr
    (Ideal.quotientEquiv I (galMapIdeal ℓ σ I) (galIntEquiv ℓ σ).toRingEquiv rfl).toEquiv.symm

private def galMapIdeal₀ (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ))
    (I : (Ideal (𝓞 (CyclicQuinticField ℓ)))⁰) :
    (Ideal (𝓞 (CyclicQuinticField ℓ)))⁰ :=
  ⟨galMapIdeal ℓ σ I.1, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦ by
    have hnorm := absNorm_galMapIdeal ℓ σ I.1
    rw [h0, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hnorm
    exact Ideal.absNorm_ne_zero_of_nonZeroDivisors I hnorm.symm⟩
private theorem mk0_galMapIdeal₀_congr (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ))
    {I J : (Ideal (𝓞 (CyclicQuinticField ℓ)))⁰}
    (hIJ : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (galMapIdeal₀ ℓ σ I) = ClassGroup.mk0 (galMapIdeal₀ ℓ σ J) := by
  rw [ClassGroup.mk0_eq_mk0_iff] at hIJ ⊢
  obtain ⟨x, y, hx, hy, hxy⟩ := hIJ
  refine ⟨galIntEquiv ℓ σ x, galIntEquiv ℓ σ y,
    fun h ↦ hx ((galIntEquiv ℓ σ).injective (h.trans (map_zero _).symm)),
    fun h ↦ hy ((galIntEquiv ℓ σ).injective (h.trans (map_zero _).symm)), ?_⟩
  change Ideal.span {galIntEquiv ℓ σ x} * galMapIdeal ℓ σ I.1 =
    Ideal.span {galIntEquiv ℓ σ y} * galMapIdeal ℓ σ J.1
  rw [← galMapIdeal_span_singleton, ← galMapIdeal_span_singleton,
    ← galMapIdeal_mul, ← galMapIdeal_mul, hxy]

private def galClassEndo (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ)) :
    ClassGroup (𝓞 (CyclicQuinticField ℓ)) →* ClassGroup (𝓞 (CyclicQuinticField ℓ)) where
  toFun C := ClassGroup.mk0 (galMapIdeal₀ ℓ σ (Function.surjInv ClassGroup.mk0_surjective C))
  map_one' := by
    have h1 : ClassGroup.mk0 (Function.surjInv ClassGroup.mk0_surjective
        (1 : ClassGroup (𝓞 (CyclicQuinticField ℓ)))) = ClassGroup.mk0 1 := by
      rw [Function.surjInv_eq ClassGroup.mk0_surjective, map_one]
    rw [mk0_galMapIdeal₀_congr ℓ σ h1]
    have hone : galMapIdeal₀ ℓ σ 1 = 1 := Subtype.ext (by
      change Ideal.map _ (1 : Ideal (𝓞 (CyclicQuinticField ℓ))) = 1
      rw [Ideal.one_eq_top, Ideal.map_top])
    rw [hone, map_one]
  map_mul' C₁ C₂ := by
    let I₁ := Function.surjInv ClassGroup.mk0_surjective C₁
    let I₂ := Function.surjInv ClassGroup.mk0_surjective C₂
    have h12 : ClassGroup.mk0 (Function.surjInv ClassGroup.mk0_surjective (C₁ * C₂)) =
        ClassGroup.mk0 (I₁ * I₂) := by
      rw [Function.surjInv_eq ClassGroup.mk0_surjective, map_mul,
        Function.surjInv_eq ClassGroup.mk0_surjective,
        Function.surjInv_eq ClassGroup.mk0_surjective]
    rw [mk0_galMapIdeal₀_congr ℓ σ h12]
    have hmul : galMapIdeal₀ ℓ σ (I₁ * I₂) = galMapIdeal₀ ℓ σ I₁ * galMapIdeal₀ ℓ σ I₂ :=
      Subtype.ext (galMapIdeal_mul ℓ σ I₁.1 I₂.1)
    rw [hmul, map_mul]

private theorem galClassEndo_mk0 (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : Gal((CyclicQuinticField ℓ) / ℚ))
    (I : (Ideal (𝓞 (CyclicQuinticField ℓ)))⁰) :
    galClassEndo ℓ σ (ClassGroup.mk0 I) = ClassGroup.mk0 (galMapIdeal₀ ℓ σ I) :=
  mk0_galMapIdeal₀_congr ℓ σ (Function.surjInv_eq ClassGroup.mk0_surjective (ClassGroup.mk0 I))

private theorem galClassEndo_one (ℓ : ℕ) [Fact ℓ.Prime]
    (C : ClassGroup (𝓞 (CyclicQuinticField ℓ))) :
    galClassEndo ℓ 1 C = C := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  rw [galClassEndo_mk0]
  congr 1
  exact Subtype.ext (galMapIdeal_one ℓ I.1)

private theorem galClassEndo_mul (ℓ : ℕ) [Fact ℓ.Prime]
    (σ τ : Gal((CyclicQuinticField ℓ) / ℚ))
    (C : ClassGroup (𝓞 (CyclicQuinticField ℓ))) :
    galClassEndo ℓ (σ * τ) C = galClassEndo ℓ σ (galClassEndo ℓ τ C) := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  rw [galClassEndo_mk0, galClassEndo_mk0, galClassEndo_mk0]
  congr 1
  exact Subtype.ext (galMapIdeal_mul_gal ℓ σ τ I.1)

private theorem exists_galFixed_five_torsion_class (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1)
    (g : Gal((CyclicQuinticField ℓ) / ℚ))
    (hdvd : 5 ∣ NumberField.classNumber (CyclicQuinticField ℓ)) :
    ∃ C : ClassGroup (𝓞 (CyclicQuinticField ℓ)),
      C ≠ 1 ∧ C ^ 5 = 1 ∧ galClassEndo ℓ g C = C := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨c0, hc0_ord⟩ := exists_prime_orderOf_dvd_card 5 hdvd
  have hc0_ne : c0 ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hc0_ord; omega
  have hc0_pow : c0 ^ 5 = 1 := by rw [← hc0_ord, pow_orderOf_eq_one]
  let f := galClassEndo ℓ g
  have hg5 : g ^ 5 = 1 := by
    rw [← card_gal_cyclicQuinticField ℓ hℓ5, Nat.card_eq_fintype_card, pow_card_eq_one]
  have hf5 : ∀ C, f (f (f (f (f C)))) = C := fun C ↦ by
    have hpow : f (f (f (f (f C)))) = galClassEndo ℓ (g ^ 5) C := by
      simp [f, pow_succ, galClassEndo_mul]
    rw [hpow, hg5, galClassEndo_one]
  let step : ClassGroup (𝓞 (CyclicQuinticField ℓ)) → ClassGroup (𝓞 (CyclicQuinticField ℓ)) :=
    fun C ↦ f C * C⁻¹
  have hstep_pow : ∀ C, C ^ 5 = 1 → (step C) ^ 5 = 1 := fun C hC ↦ by
    dsimp [step]; rw [mul_pow, ← map_pow, inv_pow, hC, map_one, inv_one, mul_one]
  let d1 := step c0
  let d2 := step d1
  let d3 := step d2
  let d4 := step d3
  let d5 := step d4
  have hd5 : d5 = 1 := by
    let a0 := Additive.ofMul c0
    let a1 := Additive.ofMul (f c0)
    let a2 := Additive.ofMul (f (f c0))
    let a3 := Additive.ofMul (f (f (f c0)))
    let a4 := Additive.ofMul (f (f (f (f c0))))
    let a5 := Additive.ofMul (f (f (f (f (f c0)))))
    have ha5 : a5 = a0 := congrArg Additive.ofMul (hf5 c0)
    have h5a : ∀ C : ClassGroup (𝓞 (CyclicQuinticField ℓ)),
        C ^ 5 = 1 → 5 • Additive.ofMul C = 0 := fun C hC ↦ by
      rw [← ofMul_pow, hC, ofMul_one]
    have h5_1 : 5 • a1 = 0 := h5a _ (by rw [← map_pow, hc0_pow, map_one])
    have h5_2 : 5 • a2 = 0 := h5a _ (by rw [← map_pow, ← map_pow, hc0_pow, map_one, map_one])
    have h5_3 : 5 • a3 = 0 := h5a _ (by simp [← map_pow, hc0_pow])
    have h5_4 : 5 • a4 = 0 := h5a _ (by simp [← map_pow, hc0_pow])
    have hd5_add : Additive.ofMul d5 =
        (a5 - a0) - (5 • a4) + 2 • (5 • a3) - 2 • (5 • a2) + (5 • a1) := by
      dsimp [d5, d4, d3, d2, d1, step, a5, a4, a3, a2, a1, a0]
      simp only [map_mul, map_inv, ofMul_mul, ofMul_inv]
      abel
    rw [ha5, sub_self, h5_4, h5_3, h5_2, h5_1] at hd5_add
    exact Additive.ofMul.injective (hd5_add.trans (by rw [ofMul_one]; abel))
  have hfix_of_step : ∀ C, step C = 1 → f C = C := fun C hC ↦ eq_of_mul_inv_eq_one hC
  by_cases h1 : d1 = 1
  · exact ⟨c0, hc0_ne, hc0_pow, hfix_of_step c0 h1⟩
  · have hd1_5 := hstep_pow c0 hc0_pow
    by_cases h2 : d2 = 1
    · exact ⟨d1, h1, hd1_5, hfix_of_step d1 h2⟩
    · have hd2_5 := hstep_pow d1 hd1_5
      by_cases h3 : d3 = 1
      · exact ⟨d2, h2, hd2_5, hfix_of_step d2 h3⟩
      · have hd3_5 := hstep_pow d2 hd2_5
        by_cases h4 : d4 = 1
        · exact ⟨d3, h3, hd3_5, hfix_of_step d3 h4⟩
        · exact ⟨d4, h4, hstep_pow d3 hd3_5, hfix_of_step d4 hd5⟩
private theorem norm_int_neg_cyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1)
    (b : 𝓞 (CyclicQuinticField ℓ)) :
    Algebra.norm ℤ (-b) = -Algebra.norm ℤ b := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_neg, Algebra.coe_norm_int, Algebra.coe_norm_int]
  have hneg : ((-b : 𝓞 (CyclicQuinticField ℓ)) : CyclicQuinticField ℓ) =
      algebraMap ℚ (CyclicQuinticField ℓ) (-1 : ℚ) * (b : CyclicQuinticField ℓ) := by
    simp
  rw [hneg, map_mul, Algebra.norm_algebraMap, finrank_cyclicQuinticField ℓ hℓ5]
  norm_num

private theorem exists_norm_one_ratio_for_fixed_ideal (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1)
    (g : Gal((CyclicQuinticField ℓ) / ℚ))
    (I : (Ideal (𝓞 (CyclicQuinticField ℓ)))⁰)
    (hfix : galClassEndo ℓ g (ClassGroup.mk0 I) = ClassGroup.mk0 I) :
    ∃ a b' : 𝓞 (CyclicQuinticField ℓ),
      a ≠ 0 ∧ b' ≠ 0 ∧
      Ideal.span {a} * galMapIdeal ℓ g I.1 = Ideal.span {b'} * I.1 ∧
      Algebra.norm ℚ ((b' : CyclicQuinticField ℓ) / (a : CyclicQuinticField ℓ)) = 1 := by
  rw [galClassEndo_mk0, ClassGroup.mk0_eq_mk0_iff] at hfix
  obtain ⟨a, b, ha, hb, hab⟩ := hfix
  have hcoe_map : ((galMapIdeal₀ ℓ g I : (Ideal (𝓞 (CyclicQuinticField ℓ)))⁰) :
      Ideal (𝓞 (CyclicQuinticField ℓ))) = galMapIdeal ℓ g I.1 := rfl
  rw [hcoe_map] at hab
  have hnorm_eq := congrArg Ideal.absNorm hab
  rw [map_mul, map_mul, absNorm_galMapIdeal, Ideal.absNorm_span_singleton,
    Ideal.absNorm_span_singleton] at hnorm_eq
  have hnatAbs : (Algebra.norm ℤ a).natAbs = (Algebra.norm ℤ b).natAbs :=
    Nat.eq_of_mul_eq_mul_right (Ideal.absNorm_pos_of_nonZeroDivisors I) hnorm_eq
  let b' : 𝓞 (CyclicQuinticField ℓ) :=
    if Algebra.norm ℤ b = Algebra.norm ℤ a then b else -b
  have hb'_ne : b' ≠ 0 := by
    dsimp [b']; split_ifs
    · exact hb
    · exact neg_ne_zero.mpr hb
  have hb'_span : Ideal.span {b'} = Ideal.span {b} := by
    dsimp [b']; split_ifs
    · rfl
    · exact Ideal.span_singleton_neg b
  have hb'_norm : Algebra.norm ℤ b' = Algebra.norm ℤ a := by
    dsimp [b']; split_ifs with h
    · exact h
    · rw [norm_int_neg_cyclicQuinticField ℓ hℓ5 b]
      rcases Int.natAbs_eq_natAbs_iff.mp hnatAbs.symm with h1 | h2
      · exact absurd h1 h
      · linarith
  have ha_K : (a : CyclicQuinticField ℓ) ≠ 0 := fun h0 ↦
    ha ((IsFractionRing.injective (𝓞 (CyclicQuinticField ℓ)) (CyclicQuinticField ℓ))
      (h0.trans (map_zero _).symm))
  have ha_norm_ne : Algebra.norm ℚ (a : CyclicQuinticField ℓ) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr ha_K
  refine ⟨a, b', ha, hb'_ne, by rwa [hb'_span], ?_⟩
  apply mul_right_cancel₀ ha_norm_ne
  rw [← map_mul, div_mul_cancel₀ _ ha_K, one_mul, ← Algebra.coe_norm_int,
    ← Algebra.coe_norm_int, hb'_norm]

private theorem exists_galInvariant_ideal_in_fixed_class (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1)
    (g : Gal((CyclicQuinticField ℓ) / ℚ))
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    (C : ClassGroup (𝓞 (CyclicQuinticField ℓ)))
    (hfix : galClassEndo ℓ g C = C) :
    ∃ J : (Ideal (𝓞 (CyclicQuinticField ℓ)))⁰,
      ClassGroup.mk0 J = C ∧
      ∀ σ : Gal((CyclicQuinticField ℓ) / ℚ), galMapIdeal ℓ σ J.1 = J.1 := by
  have := isGalois_cyclicQuinticField ℓ hℓ5
  have := isCyclic_gal_cyclicQuinticField ℓ hℓ5
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  obtain ⟨a, b', ha, hb', hab, hnorm1⟩ :=
    exists_norm_one_ratio_for_fixed_ideal ℓ hℓ5 g I hfix
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg hnorm1
  have : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 (CyclicQuinticField ℓ)) ℤ⁰)
      (CyclicQuinticField ℓ) :=
    IsIntegralClosure.isLocalization ℤ ℚ (CyclicQuinticField ℓ) (𝓞 (CyclicQuinticField ℓ))
  obtain ⟨c, d, hcd⟩ := IsLocalization.exists_mk'_eq
    (Algebra.algebraMapSubmonoid (𝓞 (CyclicQuinticField ℓ)) ℤ⁰) (y : CyclicQuinticField ℓ)
  obtain ⟨t, ht0, hdt⟩ := d.prop
  have ht_ne : (t : CyclicQuinticField ℓ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ht0)
  have hy_eq : (y : CyclicQuinticField ℓ) = (c : CyclicQuinticField ℓ) / (t : CyclicQuinticField ℓ) := by
    apply eq_div_of_mul_eq ht_ne
    have hspec := IsLocalization.mk'_spec' (CyclicQuinticField ℓ) c d
    rw [hcd] at hspec
    change ((d : 𝓞 (CyclicQuinticField ℓ)) : CyclicQuinticField ℓ) * (y : CyclicQuinticField ℓ) =
      (c : CyclicQuinticField ℓ) at hspec
    rw [← hdt] at hspec
    rw [mul_comm]
    simpa using hspec
  have hgy_eq : g (y : CyclicQuinticField ℓ) =
      ((galIntEquiv ℓ g c : 𝓞 (CyclicQuinticField ℓ)) : CyclicQuinticField ℓ) /
        (t : CyclicQuinticField ℓ) := by
    rw [hy_eq, map_div₀, map_intCast]
    congr 1
    exact (algebraMap_galRestrictHom_apply ℤ ℚ (CyclicQuinticField ℓ)
      (𝓞 (CyclicQuinticField ℓ)) g c).symm
  have hc_ne : c ≠ 0 := fun hc0 ↦ y.ne_zero (by rw [hy_eq, hc0]; simp)
  have hgc_ne : ((galIntEquiv ℓ g c : 𝓞 (CyclicQuinticField ℓ)) : CyclicQuinticField ℓ) ≠ 0 :=
    fun h0 ↦ hc_ne ((galIntEquiv ℓ g).injective
      ((IsFractionRing.injective (𝓞 (CyclicQuinticField ℓ)) (CyclicQuinticField ℓ))
        (by simpa using h0)))
  have ha_K : (a : CyclicQuinticField ℓ) ≠ 0 := fun h0 ↦
    ha ((IsFractionRing.injective (𝓞 (CyclicQuinticField ℓ)) (CyclicQuinticField ℓ))
      (by simpa using h0))
  have hca_eq : c * a = b' * galIntEquiv ℓ g c := by
    rw [hgy_eq] at hy
    rw [hy_eq, div_div_div_cancel_right₀ ht_ne, div_eq_div_iff hgc_ne ha_K] at hy
    exact (IsFractionRing.injective (𝓞 (CyclicQuinticField ℓ)) (CyclicQuinticField ℓ))
      (by push_cast; exact hy)
  let cId : (Ideal (𝓞 (CyclicQuinticField ℓ)))⁰ :=
    ⟨Ideal.span {c}, mem_nonZeroDivisors_iff_ne_zero.mpr
      (by simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hc_ne)⟩
  let J : (Ideal (𝓞 (CyclicQuinticField ℓ)))⁰ := cId * I
  have hJ_class : ClassGroup.mk0 J = ClassGroup.mk0 I := by
    rw [map_mul, (ClassGroup.mk0_eq_one_iff cId.2).mpr ⟨c, rfl⟩, one_mul]
  have hJ_g : galMapIdeal ℓ g J.1 = J.1 := by
    have hb'_Id_ne : (Ideal.span {b'} : Ideal (𝓞 (CyclicQuinticField ℓ))) ≠ 0 := by
      simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hb'
    apply mul_left_cancel₀ hb'_Id_ne
    calc Ideal.span {b'} * galMapIdeal ℓ g (Ideal.span {c} * I.1)
        = (Ideal.span {b'} * Ideal.span {galIntEquiv ℓ g c}) * galMapIdeal ℓ g I.1 := by
          rw [galMapIdeal_mul, galMapIdeal_span_singleton, mul_assoc]
      _ = Ideal.span {c} * (Ideal.span {a} * galMapIdeal ℓ g I.1) := by
          rw [Ideal.span_singleton_mul_span_singleton, ← hca_eq,
            ← Ideal.span_singleton_mul_span_singleton, mul_assoc]
      _ = Ideal.span {b'} * (Ideal.span {c} * I.1) := by
          rw [hab, ← mul_assoc, mul_comm (Ideal.span {c}), mul_assoc]
  refine ⟨J, hJ_class, fun σ ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg σ)
  change g ^ k = σ at hk
  rw [← hk]
  clear hk
  induction k with
  | zero => rw [pow_zero]; exact galMapIdeal_one ℓ J.1
  | succ k ih => rw [pow_succ', galMapIdeal_mul_gal, ih, hJ_g]
private theorem unramified_span_natPrime_dvd_of_galInvariant (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ5 : ℓ % 5 = 1) {p : ℕ} (hp_nat : p.Prime) (hp_ne : p ≠ ℓ)
    {J P : Ideal (𝓞 (CyclicQuinticField ℓ))} (hJ0 : J ≠ ⊥)
    (hJ_inv : ∀ σ, galMapIdeal ℓ σ J = J)
    [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] (hJP : J ≤ P) :
    Ideal.span {(p : 𝓞 (CyclicQuinticField ℓ))} ∣ J := by
  have := isGalois_cyclicQuinticField ℓ hℓ5
  let p_int : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_nat
  have hp_max : p_int.IsMaximal :=
    ((Ideal.span_singleton_prime hp_int_prime.ne_zero).mpr hp_int_prime).isMaximal
      (by simpa [p_int] using hp_int_prime.ne_zero)
  have hnot_dvd_discr : ¬ ((p : ℤ) ∣ NumberField.discr (CyclicQuinticField ℓ)) := by
    rw [discr_cyclicQuinticField ℓ hℓ5]
    intro hdvd
    have hdvd_ell : (p : ℤ) ∣ (ℓ : ℤ) := hp_int_prime.dvd_of_dvd_pow hdvd
    have hp_dvd_nat : p ∣ ℓ := Int.natCast_dvd_natCast.mp hdvd_ell
    exact hp_ne ((Nat.dvd_prime (Fact.out : ℓ.Prime)).mp hp_dvd_nat |>.resolve_left hp_nat.ne_one)
  have hunram : Algebra.IsUnramifiedIn (𝓞 (CyclicQuinticField ℓ)) p_int :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn (CyclicQuinticField ℓ)
      (𝓞 (CyclicQuinticField ℓ)) hp_int_prime).mp hnot_dvd_discr
  let Ip : Ideal (𝓞 (CyclicQuinticField ℓ)) := Ideal.span {(p : 𝓞 (CyclicQuinticField ℓ))}
  have hIp_map : p_int.map (algebraMap ℤ (𝓞 (CyclicQuinticField ℓ))) = Ip := by
    rw [Ideal.map_span, Set.image_singleton]; simp [Ip]
  have hIp_ne0 : Ip ≠ 0 := by
    have hp_ne0 : (p : 𝓞 (CyclicQuinticField ℓ)) ≠ 0 := by exact_mod_cast hp_nat.ne_zero
    simpa [Ip, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hp_ne0
  have hJ_ne0 : J ≠ 0 := by rwa [Ideal.zero_eq_bot]
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hIp_ne0 hJ_ne0,
    Multiset.le_iff_count]
  intro Q
  have hIp_ne_bot : Ip ≠ ⊥ := by rwa [← Ideal.zero_eq_bot]
  by_cases hQ_mem : Q ∈ UniqueFactorizationMonoid.normalizedFactors Ip
  · obtain ⟨hQ_isPrime, hIp_le_Q⟩ := (Ideal.mem_normalizedFactors_iff hIp_ne_bot).mp hQ_mem
    have hQ_ne_bot : Q ≠ ⊥ := fun h0 ↦ hIp_ne_bot (le_bot_iff.mp (h0 ▸ hIp_le_Q))
    have hQ_lies : Q.LiesOver p_int := by
      rw [Ideal.liesOver_iff]
      have hle : p_int ≤ Q.under ℤ := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact hIp_le_Q (Ideal.mem_span_singleton_self _)
      exact hp_max.eq_of_le (hQ_isPrime.under ℤ).ne_top hle
    have : Q.IsPrime := hQ_isPrime
    have : Q.LiesOver p_int := hQ_lies
    have hram1 : Q.ramificationIdx ℤ = 1 :=
      (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one).mp hunram Q hQ_lies
    have hmap_ne_bot : p_int.map (algebraMap ℤ (𝓞 (CyclicQuinticField ℓ))) ≠ ⊥ := by
      rwa [hIp_map]
    have hcount_Ip : (UniqueFactorizationMonoid.normalizedFactors Ip).count Q = 1 := by
      have hram_eq := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
        p_int Q hmap_ne_bot
      rw [← hIp_map, ← hram_eq]
      exact hram1
    obtain ⟨σ, hσP⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p_int P Q
      Gal((CyclicQuinticField ℓ) / ℚ)
    rw [smul_ideal_eq_galMapIdeal] at hσP
    have hQ_dvd_J : Q ∣ J := by
      rw [← hσP, ← hJ_inv σ]
      obtain ⟨R, hR⟩ := Ideal.dvd_iff_le.mpr hJP
      exact ⟨galMapIdeal ℓ σ R, by rw [← galMapIdeal_mul, hR]⟩
    have hQ_mem_J : Q ∈ UniqueFactorizationMonoid.normalizedFactors J := by
      rw [Ideal.mem_normalizedFactors_iff hJ0]
      exact ⟨hQ_isPrime, Ideal.dvd_iff_le.mp hQ_dvd_J⟩
    rw [hcount_Ip]
    exact Multiset.count_pos.mpr hQ_mem_J
  · rw [Multiset.count_eq_zero.mpr hQ_mem]; exact Nat.zero_le _

private theorem ramified_prime_dvd_of_liesOver_ell (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1)
    {J P : Ideal (𝓞 (CyclicQuinticField ℓ))} [P.IsPrime]
    (hP_top : P ≠ ⊤) (hP_lies : P.LiesOver (Ideal.span {(ℓ : ℤ)})) (hJP : J ≤ P) :
    Ideal.span {quinticUniformizerInt ℓ hℓ5} ∣ J := by
  let P_ell : Ideal (𝓞 (CyclicQuinticField ℓ)) := Ideal.span {quinticUniformizerInt ℓ hℓ5}
  have hπ_prime := prime_quinticUniformizerInt ℓ hℓ5
  have hPell_max : P_ell.IsMaximal :=
    ((Ideal.span_singleton_prime hπ_prime.ne_zero).mpr hπ_prime).isMaximal
      (by simpa [P_ell, Ideal.span_singleton_eq_bot] using hπ_prime.ne_zero)
  have hPell5_le : P_ell ^ 5 ≤ P := by
    rw [span_quinticUniformizerInt_pow_five ℓ hℓ5, Ideal.span_singleton_le_iff_mem]
    have hp_mem : (ℓ : ℤ) ∈ P.under ℤ := by
      rw [← hP_lies.over]; exact Ideal.mem_span_singleton_self _
    simpa using hp_mem
  have hPell_eq : P_ell = P :=
    hPell_max.eq_of_le hP_top ((inferInstance : P.IsPrime).le_of_pow_le hPell5_le)
  change P_ell ∣ J
  rw [hPell_eq]
  exact Ideal.dvd_iff_le.mpr hJP

private theorem isPrincipal_of_galInvariant_div_principal (ℓ : ℕ) [Fact ℓ.Prime]
    {J : Ideal (𝓞 (CyclicQuinticField ℓ))} (hJ0 : J ≠ ⊥)
    (hJ_inv : ∀ σ, galMapIdeal ℓ σ J = J)
    (g0 : 𝓞 (CyclicQuinticField ℓ)) (hg0_ne : g0 ≠ 0)
    (hg0_inv : ∀ σ, galMapIdeal ℓ σ (Ideal.span {g0}) = Ideal.span {g0})
    (hg0_norm : 1 < Ideal.absNorm (Ideal.span {g0}))
    (hdvd : Ideal.span {g0} ∣ J)
    (ih : ∀ m < Ideal.absNorm J, ∀ J' : Ideal (𝓞 (CyclicQuinticField ℓ)),
      Ideal.absNorm J' = m → J' ≠ ⊥ → (∀ σ, galMapIdeal ℓ σ J' = J') → J'.IsPrincipal) :
    J.IsPrincipal := by
  obtain ⟨J', hJJ'⟩ := hdvd
  have hI0_ne0 : (Ideal.span {g0} : Ideal (𝓞 (CyclicQuinticField ℓ))) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hg0_ne
  have hJ'_ne0 : J' ≠ ⊥ := fun h0 ↦ hJ0 (by rw [hJJ', h0, Ideal.mul_bot])
  have hJ'_inv : ∀ σ, galMapIdeal ℓ σ J' = J' := fun σ ↦ by
    apply mul_left_cancel₀ hI0_ne0
    rw [← hg0_inv σ, ← galMapIdeal_mul, ← hJJ', hJ_inv σ, hJJ', hg0_inv σ]
  have hJ'_lt : Ideal.absNorm J' < Ideal.absNorm J := by
    have hpos_J' : 0 < Ideal.absNorm J' :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ'_ne0)
    have hmul : Ideal.absNorm J = Ideal.absNorm (Ideal.span {g0}) * Ideal.absNorm J' := by
      rw [hJJ', map_mul]
    nlinarith
  obtain ⟨genJ', hgenJ'⟩ := ih _ hJ'_lt J' rfl hJ'_ne0 hJ'_inv
  refine ⟨g0 * genJ', ?_⟩
  rw [hJJ', Ideal.submodule_span_eq, ← Ideal.span_singleton_mul_span_singleton]
  rw [Ideal.submodule_span_eq] at hgenJ'
  rw [← hgenJ']

private theorem isPrincipal_of_galInvariant_ideal (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    ∀ (n : ℕ) (J : Ideal (𝓞 (CyclicQuinticField ℓ))),
      Ideal.absNorm J = n → J ≠ ⊥ →
      (∀ σ : Gal((CyclicQuinticField ℓ) / ℚ), galMapIdeal ℓ σ J = J) →
      J.IsPrincipal := by
  have hp_ell : ℓ.Prime := Fact.out
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J hJn hJ0 hJ_inv
    subst hJn
    by_cases hJ_top : J = ⊤
    · rw [hJ_top]; exact top_isPrincipal
    obtain ⟨P, hP_max, hJP⟩ := Ideal.exists_le_maximal J hJ_top
    have hP_prime : P.IsPrime := hP_max.isPrime
    have hP_ne_bot : P ≠ ⊥ := fun h0 ↦ hJ0 (le_bot_iff.mp (h0 ▸ hJP))
    obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal (P.under ℤ)
    have hz0 : z ≠ 0 := fun h0 ↦ by
      have hmem : (Ideal.absNorm P : ℤ) ∈ P.under ℤ := Ideal.absNorm_mem P
      rw [Submodule.span_singleton_eq_bot.mpr h0] at hz
      have : (Ideal.absNorm P : ℤ) = 0 := by simpa [hz] using hmem
      exact (mt Ideal.absNorm_eq_zero_iff.mp hP_ne_bot) (Int.ofNat_inj.mp this)
    have hz_prime : Prime z := by
      have hup : (P.under ℤ).IsPrime := hP_prime.under ℤ
      rw [Ideal.submodule_span_eq] at hz
      rwa [hz, Ideal.span_singleton_prime hz0] at hup
    set p := z.natAbs
    have hp_nat : p.Prime := Int.prime_iff_natAbs_prime.mp hz_prime
    have hspan_p : Ideal.span {(p : ℤ)} = P.under ℤ := by
      rw [Ideal.submodule_span_eq] at hz; rw [hz]
      rcases Int.natAbs_eq z with hpos | hneg
      · rw [← hpos]
      · conv_rhs => rw [hneg, Ideal.span_singleton_neg]
    have hP_lies : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hspan_p⟩
    by_cases hp_eq : p = ℓ
    · subst hp_eq
      exact isPrincipal_of_galInvariant_div_principal p hJ0 hJ_inv
        (quinticUniformizerInt p hℓ5) (prime_quinticUniformizerInt p hℓ5).ne_zero
        (fun σ ↦ by
          rw [galMapIdeal_span_singleton]
          exact Ideal.span_singleton_eq_span_singleton.mpr
            (associated_galRestrict_quinticUniformizerInt p hℓ5 σ).symm)
        (by
          rw [Ideal.absNorm_span_singleton, norm_quinticUniformizerInt p hℓ5, Int.natAbs_natCast]
          exact hp_ell.one_lt)
        (ramified_prime_dvd_of_liesOver_ell p hℓ5 hP_max.ne_top hP_lies hJP) ih
    · exact isPrincipal_of_galInvariant_div_principal ℓ hJ0 hJ_inv
        (p : 𝓞 (CyclicQuinticField ℓ)) (by exact_mod_cast hp_nat.ne_zero)
        (fun σ ↦ by rw [galMapIdeal_span_singleton, map_natCast])
        (by
          rw [Ideal.absNorm_span_singleton]
          have hnorm_p : Algebra.norm ℤ (p : 𝓞 (CyclicQuinticField ℓ)) = (p : ℤ) ^ 5 := by
            apply Int.cast_injective (α := ℚ); rw [Algebra.coe_norm_int]
            have : ((p : 𝓞 (CyclicQuinticField ℓ)) : CyclicQuinticField ℓ) =
                algebraMap ℚ (CyclicQuinticField ℓ) (p : ℚ) := by simp
            rw [this, Algebra.norm_algebraMap, finrank_cyclicQuinticField ℓ hℓ5]; push_cast; rfl
          rw [hnorm_p, Int.natAbs_pow, Int.natAbs_natCast]
          exact one_lt_pow₀ hp_nat.one_lt (by decide))
        (unramified_span_natPrime_dvd_of_galInvariant ℓ hℓ5 hp_nat hp_eq hJ0 hJ_inv hJP) ih

/-- **Unconditional Genus Theory for `CyclicQuinticField ℓ`**:
`5` never divides `NumberField.classNumber (CyclicQuinticField ℓ)` for any prime `ℓ ≡ 1 (mod 5)`. -/
theorem not_five_dvd_classNumber_cyclicQuinticField (ℓ : ℕ) [Fact ℓ.Prime] (hℓ5 : ℓ % 5 = 1) :
    ¬ (5 ∣ NumberField.classNumber (CyclicQuinticField ℓ)) := by
  have := isGalois_cyclicQuinticField ℓ hℓ5
  have := isCyclic_gal_cyclicQuinticField ℓ hℓ5
  intro hdvd
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal((CyclicQuinticField ℓ) / ℚ))
  obtain ⟨C, hC_ne, _, hC_fix⟩ := exists_galFixed_five_torsion_class ℓ hℓ5 g hdvd
  obtain ⟨J, hJC, hJ_inv⟩ := exists_galInvariant_ideal_in_fixed_class ℓ hℓ5 g hg C hC_fix
  have hJ0 : J.1 ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact mem_nonZeroDivisors_iff_ne_zero.mp J.2
  have hprin : J.1.IsPrincipal := isPrincipal_of_galInvariant_ideal ℓ hℓ5 _ J.1 rfl hJ0 hJ_inv
  exact hC_ne (hJC.symm.trans ((ClassGroup.mk0_eq_one_iff J.2).mpr hprin))

end GenusTheory

end TruthMines.QuinticX011FivePartBsd

end
