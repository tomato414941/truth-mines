module

public import TruthMines.Results.HeckeTwistDensity.HeckeGrowth
public import TruthMines.Results.HeckeTwistDensity.IdealEuler
public import TruthMines.Results.HybridDensity.BandShift
public import TruthMines.Results.HybridDensity.Scaled
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Pair Correlations of Number-Field Hecke Characters on Riesz Bands

This module bridges the ideal-monoid Dirichlet polynomials over `IdealFactor K`
with contour-shifted pair-correlation bounds for finite-order Hecke characters
`ψ = χ₁ * χ₂⁻¹ : CFT.Hecke K`:

1. **Ramification tracking (`ramSet`, `pairRamSet`)**: Exact identification of
   `heckeRestr B χ₁ I * conj (heckeRestr B χ₂ I)` with
   `heckeRestr (pairRamSet B χ₁ χ₂) (χ₁ * χ₂⁻¹) I` and product bound
   `∏_{v ∈ pairRamSet B χ₁ χ₂} N v ≤ (∏_{v ∈ B} N v) * N𝔣(χ₁) * N𝔣(χ₂)`.
2. **Dirichlet series representations (`heckeGroup_series`, `rowsNF_series`)**:
   `LSeriesHasSum` on `Re(z) > 1` for `heckeGroup ψ S` (`= ψ.L S z`) and
   `rowsNF ψ S h` (`= ψ.L S z / ψ.L S (z + h)`).
3. **Fixed-margin & log-free Riesz band bounds (`hecke_band_bound`,
   `hecke_scaled_ratio`, `hecke_weight_mass`)**: Number-field lifts of the
   Riesz contour-shift estimates for Riesz order `k ≥ heckeStripDeg K + 4`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HeckeTwistDensity

open Complex MeasureTheory Filter Set Topology NumberField
open scoped ComplexConjugate Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open TruthMines.Results.HybridDensity

attribute [local instance] Thesis.assemblyStepLTheory

/-! ## Section 1: Ramification sets, conductor products, and pair character algebra -/

section RamificationPairAlgebra

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

private lemma finset_prod_nonneg_real {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) : 0 ≤ ∏ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma finset_prod_le_prod_real {α : Type*} (S : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    (∏ x ∈ S, f x) ≤ ∏ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ x ∈ s, f x :=
      finset_prod_nonneg_real s f fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx))) hfs hga

private lemma one_le_finset_prod_real {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 1 ≤ f x) : 1 ≤ ∏ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le
      (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma prod_union_le_mul_of_one_le {α : Type*} [DecidableEq α]
    (S₁ S₂ : Finset α) (f : α → ℝ) (hf : ∀ x, 1 ≤ f x) :
    (∏ x ∈ S₁ ∪ S₂, f x) ≤ (∏ x ∈ S₁, f x) * (∏ x ∈ S₂, f x) := by
  have h1 : 1 ≤ ∏ x ∈ S₁ ∩ S₂, f x :=
    one_le_finset_prod_real (S₁ ∩ S₂) f fun x _ => hf x
  have hnn : 0 ≤ ∏ x ∈ S₁ ∪ S₂, f x :=
    (one_le_finset_prod_real (S₁ ∪ S₂) f fun x _ => hf x).trans' zero_le_one
  calc
    (∏ x ∈ S₁ ∪ S₂, f x)
      ≤ (∏ x ∈ S₁ ∪ S₂, f x) * (∏ x ∈ S₁ ∩ S₂, f x) :=
        le_mul_of_one_le_right hnn h1
    _ = (∏ x ∈ S₁, f x) * (∏ x ∈ S₂, f x) := Finset.prod_union_inter

/-- Finite set of ramified places of a Hecke character `χ : CFT.Hecke K`. -/
noncomputable def ramSet (χ : CFT.Hecke K) : Finset (FinPlace K) :=
  (hasFiniteMulSupport_conductorFactor χ).toFinset

lemma mem_ramSet_iff (χ : CFT.Hecke K) (v : FinPlace K) :
    v ∈ ramSet χ ↔ ¬ χ.Unramified v := by
  unfold ramSet
  rw [(hasFiniteMulSupport_conductorFactor χ).mem_toFinset, Function.mem_mulSupport]
  have h1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  rw [← localConductorExp_eq_zero_iff χ v]
  constructor
  · intro hne h0
    rw [h0, pow_zero] at hne
    exact hne rfl
  · intro hne
    exact ne_of_gt (one_lt_pow₀ h1 hne)

lemma prod_ramSet_le_conductorNorm (χ : CFT.Hecke K) :
    (∏ v ∈ ramSet χ, (v.asIdeal.absNorm : ℝ)) ≤
      conductorNorm (fun t => (χ t : ℂ)) := by
  unfold conductorNorm
  have heq :
      (∏ᶠ v : FinPlace K, (v.asIdeal.absNorm : ℝ) ^ localConductorExp (fun t => (χ t : ℂ)) v) =
        ∏ v ∈ ramSet χ, (v.asIdeal.absNorm : ℝ) ^ localConductorExp (fun t => (χ t : ℂ)) v := by
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro v hv
    exact (hasFiniteMulSupport_conductorFactor χ).mem_toFinset.mpr hv
  rw [heq]
  refine finset_prod_le_prod_real (ramSet χ) _ _ (fun v _ => by positivity) fun v hv => ?_
  have hram : ¬ χ.Unramified v := (mem_ramSet_iff χ v).mp hv
  have hm0 : localConductorExp (fun t => (χ t : ℂ)) v ≠ 0 :=
    fun h0 => hram ((localConductorExp_eq_zero_iff χ v).mp h0)
  have hm1 : 1 ≤ localConductorExp (fun t => (χ t : ℂ)) v := Nat.one_le_iff_ne_zero.mpr hm0
  have h1 : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
    have : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast this.le
  simpa using pow_le_pow_right₀ h1 hm1

/-- Combined deleted-place set for a pair `(χ₁, χ₂)` over a base bad-place set `B`. -/
noncomputable def pairRamSet (B : Finset (FinPlace K)) (χ₁ χ₂ : CFT.Hecke K) :
    Finset (FinPlace K) :=
  B ∪ (ramSet χ₁ ∪ ramSet χ₂)

lemma prod_pairRamSet_le (B : Finset (FinPlace K)) (χ₁ χ₂ : CFT.Hecke K) :
    (∏ v ∈ pairRamSet B χ₁ χ₂, (v.asIdeal.absNorm : ℝ)) ≤
      (∏ v ∈ B, (v.asIdeal.absNorm : ℝ)) *
        conductorNorm (fun t => (χ₁ t : ℂ)) *
        conductorNorm (fun t => (χ₂ t : ℂ)) := by
  have hf1 : ∀ v : FinPlace K, 1 ≤ (v.asIdeal.absNorm : ℝ) := fun v => by
    have : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast this.le
  unfold pairRamSet
  calc
    (∏ v ∈ B ∪ (ramSet χ₁ ∪ ramSet χ₂), (v.asIdeal.absNorm : ℝ))
      ≤ (∏ v ∈ B, (v.asIdeal.absNorm : ℝ)) *
          (∏ v ∈ ramSet χ₁ ∪ ramSet χ₂, (v.asIdeal.absNorm : ℝ)) :=
        prod_union_le_mul_of_one_le _ _ _ hf1
    _ ≤ (∏ v ∈ B, (v.asIdeal.absNorm : ℝ)) *
          ((∏ v ∈ ramSet χ₁, (v.asIdeal.absNorm : ℝ)) *
            (∏ v ∈ ramSet χ₂, (v.asIdeal.absNorm : ℝ))) :=
        mul_le_mul_of_nonneg_left (prod_union_le_mul_of_one_le _ _ _ hf1)
          (by positivity)
    _ ≤ (∏ v ∈ B, (v.asIdeal.absNorm : ℝ)) *
          (conductorNorm (fun t => (χ₁ t : ℂ)) *
            conductorNorm (fun t => (χ₂ t : ℂ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (prod_ramSet_le_conductorNorm χ₁) (prod_ramSet_le_conductorNorm χ₂)
            (by positivity) (conductorNorm_pos_hecke χ₁).le)
          (by positivity)
    _ = (∏ v ∈ B, (v.asIdeal.absNorm : ℝ)) *
          conductorNorm (fun t => (χ₁ t : ℂ)) *
          conductorNorm (fun t => (χ₂ t : ℂ)) := by ring

lemma conductorNorm_le_analyticScale (F : Family K d) (hF1 : 1 ≤ F.baseLevel)
    (χ : CFT.Hecke K) (s : ℂ) :
    conductorNorm (fun t => (χ t : ℂ)) ≤ F.analyticScale χ s := by
  unfold Family.analyticScale
  have hprod1 : (1 : ℝ) ≤ ∏ j : Fin (d * Module.finrank ℚ K),
      (1 + |s.im + (F.shift χ j).im| + |(F.shift χ j).re|) :=
    one_le_finset_prod_real _ _ fun j _ => by
      have h1 := abs_nonneg (s.im + (F.shift χ j).im)
      have h2 := abs_nonneg (F.shift χ j).re
      linarith
  have hrpow1 : (1 : ℝ) ≤ (∏ j : Fin (d * Module.finrank ℚ K),
      (1 + |s.im + (F.shift χ j).im| + |(F.shift χ j).re|)) ^ (1 / (d : ℝ)) :=
    Real.one_le_rpow hprod1 (by positivity)
  have hc_nn : 0 ≤ conductorNorm (fun t => (χ t : ℂ)) := (conductorNorm_pos_hecke χ).le
  calc
    conductorNorm (fun t => (χ t : ℂ))
      ≤ F.baseLevel * conductorNorm (fun t => (χ t : ℂ)) :=
        le_mul_of_one_le_left hc_nn hF1
    _ ≤ F.baseLevel * conductorNorm (fun t => (χ t : ℂ)) *
          (∏ j : Fin (d * Module.finrank ℚ K),
            (1 + |s.im + (F.shift χ j).im| + |(F.shift χ j).re|)) ^ (1 / (d : ℝ)) :=
        le_mul_of_one_le_right (mul_nonneg (by linarith) hc_nn) hrpow1

/-- `heckeIdeal` restricted to ideals coprime to a finite place set `S`. -/
noncomputable def heckeRestr (S : Finset (FinPlace K)) (ψ : CFT.Hecke K)
    (I : IdealFactor K) : ℂ :=
  if Disjoint I.support S then heckeIdeal ψ I else 0

@[simp] lemma heckeRestr_zero (S : Finset (FinPlace K)) (ψ : CFT.Hecke K) :
    heckeRestr S ψ 0 = 1 := by
  simp [heckeRestr, heckeIdeal]

lemma norm_heckeRestr_le_one (S : Finset (FinPlace K)) (ψ : CFT.Hecke K)
    (I : IdealFactor K) : ‖heckeRestr S ψ I‖ ≤ 1 := by
  unfold heckeRestr
  split_ifs
  · exact norm_heckeIdeal_le_one ψ I
  · simp

lemma support_add_idealFactor (I J : IdealFactor K) :
    (I + J).support = I.support ∪ J.support := by
  ext v
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
  omega

lemma heckeRestr_add (S : Finset (FinPlace K)) (ψ : CFT.Hecke K)
    (I J : IdealFactor K) :
    heckeRestr S ψ (I + J) = heckeRestr S ψ I * heckeRestr S ψ J := by
  unfold heckeRestr
  simp only [support_add_idealFactor, Finset.disjoint_union_left]
  by_cases hI : Disjoint I.support S
  · by_cases hJ : Disjoint J.support S
    · simp [hI, hJ, heckeIdeal_add]
    · simp [hI, hJ]
  · simp [hI]

lemma aCoeff_eq_zero_of_not_disjoint (F : Family K d) {I : IdealFactor K}
    (h : ¬ Disjoint I.support F.badPlaces) : aCoeff F I = 0 := by
  obtain ⟨v, hvI, hvB⟩ := Finset.not_disjoint_iff.mp h
  have hk0 : I v ≠ 0 := Finsupp.mem_support_iff.mp hvI
  unfold aCoeff Finsupp.prod
  exact Finset.prod_eq_zero hvI (by simp [aLoc, hk0, hvB])

lemma bCoeff_eq_zero_of_not_disjoint (F : Family K d) {I : IdealFactor K}
    (h : ¬ Disjoint I.support F.badPlaces) : bCoeff F I = 0 := by
  obtain ⟨v, hvI, hvB⟩ := Finset.not_disjoint_iff.mp h
  have hk0 : I v ≠ 0 := Finsupp.mem_support_iff.mp hvI
  unfold bCoeff Finsupp.prod
  exact Finset.prod_eq_zero hvI (by simp [bLoc, hk0, hvB])

lemma shiftedIdeal_eq_zero_of_not_disjoint (F : Family K d) (t : ℝ) {I : IdealFactor K}
    (h : ¬ Disjoint I.support F.badPlaces) : shiftedIdeal F t I = 0 := by
  obtain ⟨v, hvI, hvB⟩ := Finset.not_disjoint_iff.mp h
  have hk0 : I v ≠ 0 := Finsupp.mem_support_iff.mp hvI
  unfold shiftedIdeal idealConv
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 v + p.2 v = I v := by
    have := congrArg (fun J : IdealFactor K => J v) (Finset.mem_antidiagonal.mp hp)
    simpa using this
  by_cases hp1 : p.1 v = 0
  · have hp2 : p.2 v ≠ 0 := by omega
    have hnd2 : ¬ Disjoint p.2.support F.badPlaces :=
      Finset.not_disjoint_iff.mpr ⟨v, Finsupp.mem_support_iff.mpr hp2, hvB⟩
    simp [aCoeff_eq_zero_of_not_disjoint F hnd2]
  · have hnd1 : ¬ Disjoint p.1.support F.badPlaces :=
      Finset.not_disjoint_iff.mpr ⟨v, Finsupp.mem_support_iff.mpr hp1, hvB⟩
    simp [bCoeff_eq_zero_of_not_disjoint F hnd1]

lemma aCoeff_mul_heckeIdeal_eq_restr (F : Family K d) (χ : CFT.Hecke K)
    (I : IdealFactor K) :
    aCoeff F I * heckeIdeal χ I = aCoeff F I * heckeRestr F.badPlaces χ I := by
  unfold heckeRestr
  by_cases h : Disjoint I.support F.badPlaces
  · simp [h]
  · simp [h, aCoeff_eq_zero_of_not_disjoint F h]

lemma bCoeff_mul_heckeIdeal_eq_restr (F : Family K d) (χ : CFT.Hecke K)
    (I : IdealFactor K) :
    bCoeff F I * heckeIdeal χ I = bCoeff F I * heckeRestr F.badPlaces χ I := by
  unfold heckeRestr
  by_cases h : Disjoint I.support F.badPlaces
  · simp [h]
  · simp [h, bCoeff_eq_zero_of_not_disjoint F h]

lemma shiftedIdeal_mul_heckeIdeal_eq_restr (F : Family K d) (t : ℝ) (χ : CFT.Hecke K)
    (I : IdealFactor K) :
    shiftedIdeal F t I * heckeIdeal χ I =
      shiftedIdeal F t I * heckeRestr F.badPlaces χ I := by
  unfold heckeRestr
  by_cases h : Disjoint I.support F.badPlaces
  · simp [h]
  · simp [h, shiftedIdeal_eq_zero_of_not_disjoint F t h]

private lemma hecke_euler_mul_conj_of_unramified {χ₁ χ₂ : CFT.Hecke K} {v : FinPlace K}
    (h₁ : χ₁.Unramified v) (h₂ : χ₂.Unramified v) :
    (χ₁.euler v : ℂ) * conj (χ₂.euler v : ℂ) = ((χ₁ * χ₂⁻¹).euler v : ℂ) := by
  have hnorm2 : ‖(χ₂.euler v : ℂ)‖ = 1 := by
    unfold CFT.Hecke.euler
    rw [ite_eq_left h₂]
    simp
  have hmul1 : (χ₂.euler v : ℂ) * conj (χ₂.euler v : ℂ) = 1 := by
    rw [Complex.mul_conj']
    push_cast [hnorm2]
    norm_num
  have hconj_inv : conj (χ₂.euler v : ℂ) = ((χ₂.euler v : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul1
  have heul : (χ₁ * χ₂⁻¹).euler v = χ₁.euler v * (χ₂.euler v)⁻¹ := by
    rw [h₁.euler_mul χ₂⁻¹, CFT.Hecke.euler_inv]
  rw [hconj_inv, heul]
  push_cast
  rfl

/-- **Exact pair-correlation identity on `IdealFactor K`**:
Multiplying `heckeRestr B χ₁` against `conj (heckeRestr B χ₂)` yields
`heckeRestr (pairRamSet B χ₁ χ₂) (χ₁ * χ₂⁻¹)` at every ideal `I`. -/
theorem heckeRestr_mul_conj (B : Finset (FinPlace K)) (χ₁ χ₂ : CFT.Hecke K)
    (I : IdealFactor K) :
    heckeRestr B χ₁ I * conj (heckeRestr B χ₂ I) =
      heckeRestr (pairRamSet B χ₁ χ₂) (χ₁ * χ₂⁻¹) I := by
  unfold heckeRestr
  by_cases hpair : Disjoint I.support (pairRamSet B χ₁ χ₂)
  · have hB : Disjoint I.support B :=
      hpair.mono_right Finset.subset_union_left
    simp only [ite_eq_left hpair, ite_eq_left hB]
    unfold heckeIdeal Finsupp.prod
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv_not : v ∉ pairRamSet B χ₁ χ₂ := Finset.disjoint_left.mp hpair hv
    simp only [pairRamSet, Finset.mem_union, not_or] at hv_not
    have h₁ : χ₁.Unramified v := by
      have := (mem_ramSet_iff χ₁ v).not.mp hv_not.2.1
      push Not at this; exact this
    have h₂ : χ₂.Unramified v := by
      have := (mem_ramSet_iff χ₂ v).not.mp hv_not.2.2
      push Not at this; exact this
    rw [map_pow, ← mul_pow, hecke_euler_mul_conj_of_unramified h₁ h₂]
  · rw [ite_eq_right hpair]
    by_cases hB : Disjoint I.support B
    · simp only [ite_eq_left hB]
      obtain ⟨v, hvI, hvP⟩ := Finset.not_disjoint_iff.mp hpair
      have hv_notB : v ∉ B := Finset.disjoint_left.mp hB hvI
      have hk0 : I v ≠ 0 := Finsupp.mem_support_iff.mp hvI
      simp only [pairRamSet, Finset.mem_union] at hvP
      rcases hvP with hv_inB | (hv1 | hv2)
      · exact False.elim (hv_notB hv_inB)
      · have hram1 : ¬ χ₁.Unramified v := (mem_ramSet_iff χ₁ v).mp hv1
        have hzero1 : heckeIdeal χ₁ I = 0 := by
          unfold heckeIdeal Finsupp.prod
          exact Finset.prod_eq_zero hvI (by simp [CFT.Hecke.euler, hram1, hk0])
        simp [hzero1]
      · have hram2 : ¬ χ₂.Unramified v := (mem_ramSet_iff χ₂ v).mp hv2
        have hzero2 : heckeIdeal χ₂ I = 0 := by
          unfold heckeIdeal Finsupp.prod
          exact Finset.prod_eq_zero hvI (by simp [CFT.Hecke.euler, hram2, hk0])
        simp [hzero2]
    · simp [hB]

/-- Norm-grouped Dirichlet series coefficients of `ψ.L S`. -/
noncomputable def heckeGroup (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) : ℕ → ℂ :=
  dirichletGroup (heckeRestr S ψ)

/-- Norm-grouped weighted Dirichlet series coefficients of `ψ.L S z / ψ.L S (z + h)`. -/
noncomputable def rowsNF (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (h : ℝ) : ℕ → ℂ :=
  dirichletGroup (fun I => heckeRestr S ψ I * (idealWeight h I : ℂ))

@[simp] lemma heckeGroup_zero (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) :
    heckeGroup ψ S 0 = 0 := rfl

@[simp] lemma rowsNF_zero (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (h : ℝ) :
    rowsNF ψ S h 0 = 0 := rfl

lemma pair_poly_eq_heckeGroup (B : Finset (FinPlace K)) (χ₁ χ₂ : CFT.Hecke K)
    (N : ℕ) (w : ℕ → ℝ) (s : ℂ) :
    (∑ I ∈ idealsUpTo K N,
        heckeRestr B χ₁ I * conj (heckeRestr B χ₂ I) *
          (idealNorm I : ℂ) ^ (-s) * (w (idealNorm I) : ℂ)) =
      HybridDensity.poly (heckeGroup (χ₁ * χ₂⁻¹) (pairRamSet B χ₁ χ₂)) N w s := by
  unfold heckeGroup
  rw [poly_dirichletGroup]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [heckeRestr_mul_conj]

lemma pair_poly_eq_rowsNF (B : Finset (FinPlace K)) (χ₁ χ₂ : CFT.Hecke K)
    (h : ℝ) (N : ℕ) (w : ℕ → ℝ) (s : ℂ) :
    (∑ I ∈ idealsUpTo K N,
        heckeRestr B χ₁ I * conj (heckeRestr B χ₂ I) *
          (idealWeight h I : ℂ) * (idealNorm I : ℂ) ^ (-s) *
          (w (idealNorm I) : ℂ)) =
      HybridDensity.poly (rowsNF (χ₁ * χ₂⁻¹) (pairRamSet B χ₁ χ₂) h) N w s := by
  unfold rowsNF
  rw [poly_dirichletGroup]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [heckeRestr_mul_conj]

end RamificationPairAlgebra

/-! ## Section 2: `LSeriesHasSum` for `heckeGroup` and `rowsNF` on `Re(z) > 1` -/

section HeckeDirichletSeries

variable {K : Type*} [Field K] [NumberField K]

private lemma hasSum_supported_hecke (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {s : ℂ} (hs : 1 < s.re) (P : Finset (FinPlace K)) :
    (∑' I : {I : IdealFactor K // (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))},
      heckeRestr S ψ I.val * (idealNorm I.val : ℂ) ^ (-s)) =
      ∏ v ∈ P, if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹ := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let z0 : {I : IdealFactor K //
        (I.support : Set (FinPlace K)) ⊆ (↑(∅ : Finset (FinPlace K)) : Set (FinPlace K))} :=
      ⟨0, by simp⟩
    have hzero : ∀ I : {I : IdealFactor K //
        (I.support : Set (FinPlace K)) ⊆ (↑(∅ : Finset (FinPlace K)) : Set (FinPlace K))},
        I = z0 := by
      rintro ⟨I, hI⟩
      apply Subtype.ext
      ext v
      by_contra hv
      have hm : v ∈ (I.support : Set (FinPlace K)) :=
        Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hv)
      exact Set.notMem_empty v (by simpa using hI hm)
    rw [tsum_eq_single z0 (fun I hne => False.elim (hne (hzero I)))]
    simp [z0]
  | @insert v₀ P hv₀ ih =>
    rw [Finset.prod_insert hv₀, ← ih]
    let term (I : IdealFactor K) : ℂ :=
      heckeRestr S ψ I * (idealNorm I : ℂ) ^ (-s)
    let loc (k : ℕ) : ℂ :=
      (if k = 0 then (1 : ℂ) else if v₀ ∈ S then 0 else (ψ.euler v₀ : ℂ) ^ k) *
        ((v₀.asIdeal.absNorm : ℂ) ^ (-s)) ^ k
    have hloc_hasSum : HasSum loc (if v₀ ∈ S then 1 else (ψ.eulerDen v₀ s)⁻¹) := by
      by_cases hvS : v₀ ∈ S
      · rw [ite_eq_left hvS]
        refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun k => ?_
        rcases k with _ | k <;> simp [loc, hvS]
      · rw [ite_eq_right hvS]
        let r : ℂ := (ψ.euler v₀ : ℂ) * (v₀.asIdeal.absNorm : ℂ) ^ (-s)
        have hr_lt : ‖r‖ < 1 := by
          dsimp [r]
          have h2 : (2 : ℝ) ≤ (v₀.asIdeal.absNorm : ℝ) := by
            exact_mod_cast HeightOneSpectrum.one_lt_absNorm v₀
          rw [norm_mul, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
          refine (mul_le_of_le_one_left (by positivity)
            (norm_hecke_euler_le_one ψ v₀)).trans_lt ?_
          exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        have hgeom := hasSum_geometric_of_norm_lt_one hr_lt
        rw [show ψ.eulerDen v₀ s = 1 - r from rfl]
        refine hgeom.congr_fun fun k => ?_
        rcases k with _ | k
        · simp [loc]
        · simp only [loc, Nat.succ_ne_zero, ↓reduceIte, ite_eq_right hvS, r]
          rw [mul_pow]
    have hloc_abs : Summable (fun k : ℕ => ‖loc k‖) := by
      by_cases hvS : v₀ ∈ S
      · refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.of_nonneg_of_le
          (fun _ => norm_nonneg _) fun k => ?_
        rcases k with _ | k <;> simp [loc, hvS]
      · let r : ℂ := (ψ.euler v₀ : ℂ) * (v₀.asIdeal.absNorm : ℂ) ^ (-s)
        have hr_lt : ‖r‖ < 1 := by
          dsimp [r]
          have h2 : (2 : ℝ) ≤ (v₀.asIdeal.absNorm : ℝ) := by
            exact_mod_cast HeightOneSpectrum.one_lt_absNorm v₀
          rw [norm_mul, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
          refine (mul_le_of_le_one_left (by positivity)
            (norm_hecke_euler_le_one ψ v₀)).trans_lt ?_
          exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        refine (summable_geometric_of_lt_one (norm_nonneg r) hr_lt).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun k => le_of_eq ?_
        rw [← norm_pow]
        congr 1
        rcases k with _ | k
        · simp [loc]
        · simp only [loc, Nat.succ_ne_zero, ↓reduceIte, ite_eq_right hvS, r, mul_pow]
    obtain ⟨_, _, hZ_sum, _⟩ := summable_idealNorm_rpow (K := K) (δ := s.re - 1) (by linarith)
    have hterm_abs : Summable (fun I : IdealFactor K => ‖term I‖) := by
      refine hZ_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun I => ?_
      dsimp [term]
      rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast idealNorm_pos I),
        Complex.neg_re, show 1 + (s.re - 1) = s.re by ring,
        one_div, ← Real.rpow_neg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_left (by positivity) (norm_heckeRestr_le_one S ψ I)
    let SubP := {I : IdealFactor K // (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))}
    let SubIns := {I : IdealFactor K //
      (I.support : Set (FinPlace K)) ⊆ (↑(insert v₀ P) : Set (FinPlace K))}
    have hSubP_abs : Summable (fun J : SubP => ‖term J.val‖) :=
      hterm_abs.comp_injective Subtype.val_injective
    let e_split : ℕ × SubP ≃ SubIns :=
      { toFun := fun ⟨k, J⟩ => ⟨Finsupp.single v₀ k + J.val, by
          intro w hw
          have hw' : w ∈ (Finsupp.single v₀ k + J.val).support := Finset.mem_coe.mp hw
          rcases Finset.mem_union.mp (Finsupp.support_add hw') with hw1 | hw2
          · have heq : w = v₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset hw1)
            rw [heq]
            exact Finset.mem_coe.mpr (Finset.mem_insert_self v₀ P)
          · exact Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_coe.mp (J.prop (Finset.mem_coe.mpr hw2))))⟩
        invFun := fun I => (I.val v₀, ⟨I.val.erase v₀, by
          intro w hw
          have hw_supp : w ∈ (I.val.erase v₀).support := Finset.mem_coe.mp hw
          have hw_ne : w ≠ v₀ := by
            intro h; subst h
            exact (Finsupp.notMem_support_iff.mpr Finsupp.erase_same) hw_supp
          have hw_I : w ∈ I.val.support := by
            rw [Finsupp.mem_support_iff] at hw_supp ⊢
            rwa [Finsupp.erase_ne hw_ne] at hw_supp
          have hw_in : w ∈ insert v₀ P :=
            Finset.mem_coe.mp (I.prop (Finset.mem_coe.mpr hw_I))
          exact Finset.mem_coe.mpr (Finset.mem_of_mem_insert_of_ne hw_in hw_ne)⟩)
        left_inv := fun ⟨k, J⟩ => by
          have hv0_not : v₀ ∉ J.val.support :=
            fun h => hv₀ (Finset.mem_coe.mp (J.prop (Finset.mem_coe.mpr h)))
          have hJ0 : J.val v₀ = 0 := Finsupp.notMem_support_iff.mp hv0_not
          refine Prod.ext (by simp [hJ0]) (Subtype.ext ?_)
          ext w
          by_cases hw : w = v₀
          · subst hw; simp [hJ0]
          · rw [Finsupp.erase_ne hw, Finsupp.add_apply, Finsupp.single_eq_of_ne hw, zero_add]
        right_inv := fun I => Subtype.ext (Finsupp.single_add_erase v₀ I.val) }
    have hpow_cpow : ∀ m : ℕ, (((v₀.asIdeal.absNorm : ℂ) ^ m) ^ (-s)) =
        ((v₀.asIdeal.absNorm : ℂ) ^ (-s)) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have h1 : (0 : ℝ) ≤ ((v₀.asIdeal.absNorm : ℝ) ^ m) := by positivity
        have h2 : (0 : ℝ) ≤ (v₀.asIdeal.absNorm : ℝ) := by positivity
        rw [pow_succ,
          show ((v₀.asIdeal.absNorm : ℂ) ^ m * (v₀.asIdeal.absNorm : ℂ)) =
            (((v₀.asIdeal.absNorm : ℝ) ^ m : ℝ) : ℂ) * ((v₀.asIdeal.absNorm : ℝ) : ℂ) by
              push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg h1 h2,
          show (((v₀.asIdeal.absNorm : ℝ) ^ m : ℝ) : ℂ) = (v₀.asIdeal.absNorm : ℂ) ^ m by
            push_cast; rfl,
          show ((v₀.asIdeal.absNorm : ℝ) : ℂ) = (v₀.asIdeal.absNorm : ℂ) by push_cast; rfl,
          ihm, pow_succ]
    have hmul_eq (p : ℕ × SubP) : term (e_split p).val = loc p.1 * term p.2.val := by
      rcases p with ⟨k, J⟩
      dsimp [e_split, term, loc]
      have hrestr_single : heckeRestr S ψ (Finsupp.single v₀ k) =
          if k = 0 then 1 else if v₀ ∈ S then 0 else (ψ.euler v₀ : ℂ) ^ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have hsupp1 : (Finsupp.single v₀ k).support = {v₀} := by
            ext w
            by_cases hw : w = v₀ <;> simp [hw, hk0]
          rw [ite_eq_right hk0]
          unfold heckeRestr
          simp only [hsupp1, Finset.disjoint_singleton_left]
          by_cases hvS : v₀ ∈ S
          · simp [hvS]
          · simp only [hvS, not_false_eq_true, ↓reduceIte]
            unfold heckeIdeal
            exact Finsupp.prod_single_index (pow_zero _)
      rw [heckeRestr_add, hrestr_single]
      have hn_eq : ((idealNorm (Finsupp.single v₀ k + J.val) : ℂ) ^ (-s)) =
          ((v₀.asIdeal.absNorm : ℂ) ^ (-s)) ^ k * (idealNorm J.val : ℂ) ^ (-s) := by
        rw [idealNorm_add, idealNorm_single, Nat.cast_mul, Nat.cast_pow]
        have h1 : (0 : ℝ) ≤ ((v₀.asIdeal.absNorm : ℝ) ^ k) := by positivity
        have h2 : (0 : ℝ) ≤ (idealNorm J.val : ℝ) := by positivity
        rw [show ((v₀.asIdeal.absNorm : ℂ) ^ k) = (((v₀.asIdeal.absNorm : ℝ) ^ k : ℝ) : ℂ) by
              push_cast; rfl,
          show (idealNorm J.val : ℂ) = ((idealNorm J.val : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg h1 h2,
          show (((v₀.asIdeal.absNorm : ℝ) ^ k : ℝ) : ℂ) = (v₀.asIdeal.absNorm : ℂ) ^ k by
            push_cast; rfl,
          show ((idealNorm J.val : ℝ) : ℂ) = (idealNorm J.val : ℂ) by push_cast; rfl,
          hpow_cpow k]
      rw [hn_eq]
      ring
    rw [← e_split.tsum_eq (fun I : SubIns => term I.val)]
    simp_rw [hmul_eq]
    rw [← tsum_mul_tsum_of_summable_norm hloc_abs hSubP_abs, hloc_hasSum.tsum_eq]

/-- Dirichlet series representation of `ψ.L S s` on `1 < s.re`. -/
theorem heckeGroup_series (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (heckeGroup ψ S) s (ψ.L S s) := by
  let term (I : IdealFactor K) : ℂ :=
    heckeRestr S ψ I * (idealNorm I : ℂ) ^ (-s)
  obtain ⟨_, _, hZ_sum, _⟩ := summable_idealNorm_rpow (K := K) (δ := s.re - 1) (by linarith)
  have hterm_abs : Summable (fun I : IdealFactor K => ‖term I‖) := by
    refine hZ_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun I => ?_
    dsimp [term]
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast idealNorm_pos I),
      Complex.neg_re, show 1 + (s.re - 1) = s.re by ring,
      one_div, ← Real.rpow_neg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_left (by positivity) (norm_heckeRestr_le_one S ψ I)
  have hterm_sum : Summable term := hterm_abs.of_norm
  have hP_tendsto1 :
      Filter.Tendsto (fun P : Finset (FinPlace K) =>
        ∏ v ∈ P, if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹)
        Filter.atTop (𝓝 (ψ.L S s)) := by
    have heul := ((Thesis.LTheory.properties ψ).isL S).euler s hs
    simpa [HasProd, SummationFilter.unconditional_filter] using heul
  have hP_tendsto2 :
      Filter.Tendsto (fun P : Finset (FinPlace K) =>
        ∑' I : {I : IdealFactor K // (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))},
          term I.val)
        Filter.atTop (𝓝 (∑' I : IdealFactor K, term I)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hterm_abs.hasSum (ε / 2) (half_pos hε)
    let P₀ : Finset (FinPlace K) := S₀.biUnion Finsupp.support
    refine ⟨P₀, fun P hP => ?_⟩
    rw [dist_eq_norm]
    let SubP := {I : IdealFactor K // (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))}
    have hSub_eq :
        (∑' I : SubP, term I.val) =
          ∑' I : IdealFactor K,
            if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0 := by
      have h1 := _root_.tsum_subtype
        (s := {I : IdealFactor K | (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))}) term
      exact h1.trans (tsum_congr fun I => by simp [Set.indicator])
    have hsub_summable : Summable (fun I : IdealFactor K =>
        if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0) :=
      hterm_abs.of_norm_bounded fun I => by split_ifs <;> simp
    rw [hSub_eq, ← Summable.tsum_sub hsub_summable hterm_sum]
    have hS0_in_P : ∀ I ∈ S₀, (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) := by
      intro I hI w hw
      exact Finset.mem_coe.mpr (hP (Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_coe.mp hw⟩))
    have htail_sum : Summable (fun I : IdealFactor K =>
        if I ∈ S₀ then (0 : ℝ) else ‖term I‖) :=
      hterm_abs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun I => by split_ifs <;> simp)
    have hpt (I : IdealFactor K) :
        ‖(if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0) -
          term I‖ ≤ if I ∈ S₀ then 0 else ‖term I‖ := by
      by_cases hIS : I ∈ S₀
      · simp [hIS, hS0_in_P I hIS]
      · simp only [ite_eq_right hIS]
        split_ifs <;> simp
    have hfin_sum : Summable (fun I : IdealFactor K => if I ∈ S₀ then ‖term I‖ else 0) :=
      summable_of_ne_finset_zero (s := S₀) fun I hI => ite_eq_right hI
    have htsum_split :
        (∑' I : IdealFactor K, ‖term I‖) =
          (∑ I ∈ S₀, ‖term I‖) + ∑' I : IdealFactor K, if I ∈ S₀ then 0 else ‖term I‖ := by
      have heq : (fun I : IdealFactor K => ‖term I‖) =
          fun I => (if I ∈ S₀ then ‖term I‖ else 0) + (if I ∈ S₀ then 0 else ‖term I‖) := by
        funext I; by_cases h : I ∈ S₀ <;> simp [h]
      conv_lhs => rw [heq]
      rw [Summable.tsum_add hfin_sum htail_sum,
        tsum_eq_sum (s := S₀) (fun I hI => ite_eq_right hI)]
      congr 1
      exact Finset.sum_congr rfl fun I hI => ite_eq_left hI
    have hdiff_sum : Summable (fun I : IdealFactor K =>
        ‖(if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0) -
          term I‖) :=
      htail_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
    have hdiff_le :
        ‖∑' I : IdealFactor K,
            ((if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0) -
              term I)‖ ≤
          (∑' I : IdealFactor K, ‖term I‖) - ∑ I ∈ S₀, ‖term I‖ := by
      calc
        ‖∑' I : IdealFactor K,
            ((if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0) -
              term I)‖
          ≤ ∑' I : IdealFactor K, if I ∈ S₀ then 0 else ‖term I‖ :=
            (norm_tsum_le_tsum_norm hdiff_sum).trans
              (Summable.tsum_le_tsum hpt hdiff_sum htail_sum)
        _ = (∑' I : IdealFactor K, ‖term I‖) - ∑ I ∈ S₀, ‖term I‖ := by linarith
    have hclose := hS₀ S₀ le_rfl
    rw [Real.dist_eq, abs_of_nonpos (by
      linarith [hterm_abs.sum_le_tsum S₀ fun _ _ => norm_nonneg _])] at hclose
    linarith
  have hP_eq :
      (fun P : Finset (FinPlace K) =>
        ∑' I : {I : IdealFactor K // (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))},
          term I.val) =
      (fun P : Finset (FinPlace K) =>
        ∏ v ∈ P, if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) :=
    funext (hasSum_supported_hecke ψ S hs)
  rw [hP_eq] at hP_tendsto2
  have htsum_eq : (∑' I : IdealFactor K, term I) = ψ.L S s :=
    tendsto_nhds_unique hP_tendsto2 hP_tendsto1
  rw [← htsum_eq]
  unfold LSeriesHasSum
  have hl_term (n : ℕ) :
      LSeries.term (heckeGroup ψ S) s n = ∑ I ∈ idealsOfNorm K n, term I := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [idealsOfNorm_zero]
    rw [LSeries.term_of_ne_zero hn0]
    simp only [heckeGroup, dirichletGroup, ite_eq_right hn0, Finset.sum_div]
    refine Finset.sum_congr rfl fun I hI => ?_
    dsimp [term]
    rw [mem_idealsOfNorm.mp hI, Complex.cpow_neg, div_eq_mul_inv]
  rw [show LSeries.term (heckeGroup ψ S) s =
        (fun n => ∑ I ∈ idealsOfNorm K n, term I) from funext hl_term]
  have hfiber := (Equiv.sigmaFiberEquiv idealNorm).hasSum_iff.mpr hterm_sum.hasSum
  refine hfiber.sigma fun n => ?_
  let e_fin : {I : IdealFactor K // idealNorm I = n} ≃ ↥(idealsOfNorm K n) :=
    Equiv.subtypeEquivRight fun I => mem_idealsOfNorm.symm
  rw [← Finset.sum_attach (idealsOfNorm K n)]
  exact e_fin.hasSum_iff.mpr (hasSum_fintype _)

private lemma idealConv_shift_idealWeight (h : ℝ) (I : IdealFactor K) :
    idealConv (fun J : IdealFactor K => (idealNorm J : ℂ) ^ (-(h : ℂ)))
      (fun J : IdealFactor K => (idealWeight h J : ℂ)) I = 1 := by
  let f_loc (v : FinPlace K) (k : ℕ) : ℂ := ((v.asIdeal.absNorm : ℂ) ^ (-(h : ℂ))) ^ k
  let g_loc (v : FinPlace K) (k : ℕ) : ℂ :=
    if k = 0 then 1 else (HybridDensity.LogFree.localWeight h v.asIdeal.absNorm : ℂ)
  have hf_eq : (fun J : IdealFactor K => (idealNorm J : ℂ) ^ (-(h : ℂ))) =
      fun J => J.prod f_loc := by
    funext J
    induction J using Finsupp.induction with
    | zero => simp [f_loc, idealNorm_zero]
    | single_add v k q hv hk ihq =>
      rw [prod_single_add_of_notMem (fun _ => by simp [f_loc]) hv k, ← ihq,
        idealNorm_add, idealNorm_single, Nat.cast_mul, Nat.cast_pow]
      have h1 : (0 : ℝ) ≤ ((v.asIdeal.absNorm : ℝ) ^ k) := by positivity
      have h2 : (0 : ℝ) ≤ (idealNorm q : ℝ) := by positivity
      rw [show ((v.asIdeal.absNorm : ℂ) ^ k) = (((v.asIdeal.absNorm : ℝ) ^ k : ℝ) : ℂ) by
            push_cast; rfl,
        show (idealNorm q : ℂ) = ((idealNorm q : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_cpow_ofReal_nonneg h1 h2,
        show (((v.asIdeal.absNorm : ℝ) ^ k : ℝ) : ℂ) = (v.asIdeal.absNorm : ℂ) ^ k by
          push_cast; rfl,
        show ((idealNorm q : ℝ) : ℂ) = (idealNorm q : ℂ) by push_cast; rfl]
      congr 1
      dsimp [f_loc]
      clear ihq hv hk h1
      induction k with
      | zero => simp
      | succ m ihm =>
        have hm1 : (0 : ℝ) ≤ ((v.asIdeal.absNorm : ℝ) ^ m) := by positivity
        have hm2 : (0 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by positivity
        rw [pow_succ,
          show ((v.asIdeal.absNorm : ℂ) ^ m * (v.asIdeal.absNorm : ℂ)) =
            (((v.asIdeal.absNorm : ℝ) ^ m : ℝ) : ℂ) * ((v.asIdeal.absNorm : ℝ) : ℂ) by
              push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg hm1 hm2,
          show (((v.asIdeal.absNorm : ℝ) ^ m : ℝ) : ℂ) = (v.asIdeal.absNorm : ℂ) ^ m by
            push_cast; rfl,
          show ((v.asIdeal.absNorm : ℝ) : ℂ) = (v.asIdeal.absNorm : ℂ) by push_cast; rfl,
          ihm, pow_succ]
  have hg_eq : (fun J : IdealFactor K => (idealWeight h J : ℂ)) =
      fun J => J.prod g_loc := by
    funext J
    rw [idealWeight_eq_prod]
    unfold Finsupp.prod
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hk0 : J v ≠ 0 := Finsupp.mem_support_iff.mp hv
    simp [g_loc, hk0]
  rw [hf_eq, hg_eq, idealConv_prod (fun _ => by simp [f_loc]) (fun _ => by simp [g_loc]) I]
  unfold Finsupp.prod
  refine Finset.prod_eq_one fun v _ => ?_
  let a : ℂ := (v.asIdeal.absNorm : ℂ) ^ (-(h : ℂ))
  have hloc_w : (HybridDensity.LogFree.localWeight h v.asIdeal.absNorm : ℂ) = 1 - a := by
    have hv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      have : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
      exact_mod_cast (lt_trans Nat.zero_lt_one this)
    unfold HybridDensity.LogFree.localWeight
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    congr 1
    dsimp [a]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow hv_pos.le, Real.rpow_def_of_pos hv_pos,
      mul_neg, mul_comm (Real.log _)]
  dsimp only
  rcases m_eq : I v with _ | m
  · simp [f_loc, g_loc]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, g_loc, ↓reduceIte, mul_one, f_loc]
    have hgeom_sum :
        (∑ j ∈ Finset.range (m + 1), a ^ j *
          (if m + 1 - j = 0 then (1 : ℂ)
           else (HybridDensity.LogFree.localWeight h v.asIdeal.absNorm : ℂ))) =
          (∑ j ∈ Finset.range (m + 1), a ^ j) * (1 - a) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne0 : m + 1 - j ≠ 0 := by
        have := Finset.mem_range.mp hj
        omega
      rw [ite_eq_right hne0, hloc_w]
    change (∑ j ∈ Finset.range (m + 1), a ^ j *
      (if m + 1 - j = 0 then (1 : ℂ)
       else (HybridDensity.LogFree.localWeight h v.asIdeal.absNorm : ℂ))) +
        a ^ (m + 1) = 1
    rw [hgeom_sum, geom_sum_mul_neg]
    ring

/-- Dirichlet series representation `ψ.L S s / ψ.L S (s + h)` for `rowsNF ψ S h` on `1 < s.re`. -/
theorem rowsNF_series (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (rowsNF ψ S h) s (ψ.L S s / ψ.L S (s + h)) := by
  have hw : 1 < (s + h).re := by simp only [add_re, ofReal_re]; linarith
  have hne : ψ.L S (s + h) ≠ 0 := (Thesis.LTheory.properties ψ).ne S (s + h) hw
  -- `rowsNF ψ S h` is `LSeriesSummable` at `s` by comparison with `(1 : CFT.Hecke K).L ∅ s.re`
  have hrow_sum : LSeriesSummable (rowsNF ψ S h) s := by
    have hdom := (heckeGroup_series (1 : CFT.Hecke K) ∅
      (s := (s.re : ℂ)) (by simp [hs])).LSeriesSummable
    refine Summable.of_norm_bounded (g := fun n => ‖LSeries.term (heckeGroup (1 : CFT.Hecke K) ∅) (s.re : ℂ) n‖)
      hdom.norm fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn0, ite_eq_right hn0,
      Complex.ofReal_re]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [rowsNF, heckeGroup, dirichletGroup, ite_eq_right hn0]
    refine (norm_sum_le _ _).trans ?_
    have h1_eq : ‖∑ I ∈ idealsOfNorm K n, heckeRestr (∅ : Finset (FinPlace K)) (1 : CFT.Hecke K) I‖ =
        ∑ I ∈ idealsOfNorm K n, (1 : ℝ) := by
      have hconst : ∀ I ∈ idealsOfNorm K n,
          heckeRestr (∅ : Finset (FinPlace K)) (1 : CFT.Hecke K) I = 1 := by
        intro I _
        simp [heckeRestr, heckeIdeal, Finsupp.prod]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.sum_const,
        nsmul_one, nsmul_one, Complex.norm_natCast]
    rw [h1_eq]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (idealWeight_pos hh I)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (idealWeight_le_one hh I)).trans
      (norm_heckeRestr_le_one S ψ I)
  let f_sh : ℕ → ℂ :=
    dirichletGroup (fun I => heckeRestr S ψ I * (idealNorm I : ℂ) ^ (-(h : ℂ)))
  have hshift : LSeriesHasSum f_sh s (ψ.L S (s + h)) := by
    have ht (n : ℕ) : LSeries.term f_sh s n = LSeries.term (heckeGroup ψ S) (s + h) n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0,
        cpow_add _ _ (by exact_mod_cast hn0)]
      simp only [f_sh, heckeGroup, dirichletGroup, ite_eq_right hn0, Finset.sum_div]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [mem_idealsOfNorm.mp hI, Complex.cpow_neg]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    change HasSum (LSeries.term f_sh s) _
    rw [funext ht]
    exact heckeGroup_series ψ S hw
  have hconv_id : LSeries.convolution f_sh (rowsNF ψ S h) = heckeGroup ψ S := by
    dsimp [f_sh, rowsNF, heckeGroup]
    rw [dirichletGroup_idealConv]
    congr 1
    funext I
    have hhom : idealConv
        (fun J => (idealNorm J : ℂ) ^ (-(h : ℂ)) * heckeRestr S ψ J)
        (fun J => (idealWeight h J : ℂ) * heckeRestr S ψ J) I =
      idealConv (fun J => (idealNorm J : ℂ) ^ (-(h : ℂ)))
        (fun J => (idealWeight h J : ℂ)) I * heckeRestr S ψ I :=
      idealConv_mul_hom (heckeRestr S ψ) (heckeRestr_add S ψ) _ _ I
    have hcomm : idealConv
        (fun J => heckeRestr S ψ J * (idealNorm J : ℂ) ^ (-(h : ℂ)))
        (fun J => heckeRestr S ψ J * (idealWeight h J : ℂ)) I =
      idealConv
        (fun J => (idealNorm J : ℂ) ^ (-(h : ℂ)) * heckeRestr S ψ J)
        (fun J => (idealWeight h J : ℂ) * heckeRestr S ψ J) I := by
      simp only [mul_comm (heckeRestr S ψ _)]
    rw [hcomm, hhom, idealConv_shift_idealWeight h I, one_mul]
  have he := (hshift.convolution hrow_sum.LSeriesHasSum).LSeries_eq
  have hm : LSeriesHasSum (LSeries.convolution f_sh (rowsNF ψ S h)) s (ψ.L S s) := by
    rw [hconv_id]
    exact heckeGroup_series ψ S hs
  have hprod := he.symm.trans hm.LSeries_eq
  have hdiv : LSeries (rowsNF ψ S h) s = ψ.L S s / ψ.L S (s + h) :=
    (eq_div_iff hne).mpr ((mul_comm _ _).trans hprod)
  rw [← hdiv]
  exact hrow_sum.LSeriesHasSum

end HeckeDirichletSeries

/-! ## Section 3: Fixed-margin Riesz band estimate (`hecke_band_bound`) -/

section FixedMarginHeckeBand

variable {K : Type} [Field K] [NumberField K]

private lemma regularHecke_coarse (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) :
    ∃ C_reg : ℝ, 1 ≤ C_reg ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 4 →
        ‖regularHecke ψ S w‖ ≤
          C_reg * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
            (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
            (‖w‖ + 1) * (1 + |w.im|) ^ (heckeStripDeg K) := by
  obtain ⟨C_strip, hC1, hstrip⟩ := norm_poleFreeHecke_strip (K := K)
  refine ⟨C_strip, hC1, fun w hw0 hw4 => ?_⟩
  have h1 : ‖regularHecke ψ S w‖ ≤ (‖w‖ + 1) * ‖poleFreeHecke ψ S w‖ := by
    unfold regularHecke
    split_ifs
    · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg w])
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (by simp)) (norm_nonneg _)
  refine h1.trans ?_
  have hs := hstrip ψ S w hw0 hw4
  calc
    (‖w‖ + 1) * ‖poleFreeHecke ψ S w‖
      ≤ (‖w‖ + 1) * (C_strip * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
          (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
          (1 + |w.im|) ^ (heckeStripDeg K)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = C_strip * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
          (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
          (‖w‖ + 1) * (1 + |w.im|) ^ (heckeStripDeg K) := by ring

noncomputable def heckeCorrNum (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  diffPower X Y z * regularHecke ψ S (s + z) * rieszNumerator k z

noncomputable def heckeCorrInt (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  heckeCorrNum ψ S k X Y s z / (z - (1 - s))

private lemma heckeCorr_eq (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    (k : ℕ) (X Y : ℝ) (s : ℂ) {z : ℂ} (hs : s + z ≠ 1) :
    heckeCorrInt ψ S k X Y s z =
      diffPower X Y z * ψ.L S (s + z) * rieszNumerator k z := by
  unfold heckeCorrInt heckeCorrNum
  rw [regularHecke_eq ψ S hs, show z - (1 - s) = s + z - 1 by ring]
  field_simp [sub_ne_zero.mpr hs]

private lemma heckeCorr_right (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {k N : ℕ} (hk : 2 ≤ k) {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y)
    (hN : Y ≤ N) {s : ℂ} (hs : 0 ≤ s.re) :
    verticalIntegral (heckeCorrInt ψ S k X Y s) 2 =
      HybridDensity.poly (heckeGroup ψ S) N (HybridDensity.band k X Y) s := by
  have hf (w : ℂ) (hw : 1 < w.re) : LSeriesHasSum (heckeGroup ψ S) w (ψ.L S w) :=
    heckeGroup_series ψ S hw
  obtain ⟨iX, eX⟩ := smooth_right (heckeGroup_zero ψ S) hf hk hX (hXY.trans hN) hs
  obtain ⟨iY, eY⟩ := smooth_right (heckeGroup_zero ψ S) hf hk (hX.trans_le hXY) hN hs
  have he (t : ℝ) : heckeCorrInt ψ S k X Y s (2 + (t : ℂ) * I) =
      smoothIntegrand (ψ.L S) k s Y (2 + (t : ℂ) * I) -
        smoothIntegrand (ψ.L S) k s X (2 + (t : ℂ) * I) := by
    have ht : (2 : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have ht' : s + (2 + (t : ℂ) * I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [heckeCorr_eq ψ S k X Y s ht', diffPower_eq _ _ ht, smoothIntegrand,
      smoothIntegrand, rieszMellinKernel_eq]
    ring
  rw [poly_band, ← eX, ← eY]
  unfold verticalIntegral
  norm_num
  simp_rw [he]
  rw [integral_sub iY iX, mul_sub]

private lemma heckeCorr_holomorphic (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    (k : ℕ) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (s : ℂ) {δ : ℝ} (_hδ : δ ≤ 1 / 2) :
    DifferentiableOn ℂ (heckeCorrNum ψ S k X Y s)
      {z : ℂ | -δ ≤ z.re ∧ z.re ≤ 2} := by
  unfold heckeCorrNum
  exact ((differentiable_diffPower hX hY).mul
    ((differentiable_regularHecke ψ S).comp
      (differentiable_const s |>.add differentiable_id))).differentiableOn.mul
    ((differentiableOn_rieszNumerator _).mono fun z hz => show -1 < z.re by linarith [hz.1, _hδ])

private lemma heckeCorr_decay (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {k : ℕ} (hk : heckeStripDeg K + 3 ≤ k) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y)
    {s : ℂ} {δ : ℝ} (hδ : δ ≤ 1 / 2) (hs : 1 / 2 + δ ≤ s.re) (hs' : s.re ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 2 →
      ‖heckeCorrNum ψ S k X Y s z‖ ≤ D / (1 + |z.im|) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hY := hX.trans hXY
  obtain ⟨C_reg, _, hreg⟩ := regularHecke_coarse ψ S
  let m_deg : ℕ := heckeStripDeg K
  let B := 2 * Y ^ 2 * (C_reg * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
    (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 * (‖s‖ + 3) * (1 + |s.im|) ^ m_deg)
  have hB : 0 ≤ B := by
    dsimp [B]
    have h1 : 0 ≤ conductorNorm (fun u => (ψ u : ℂ)) := (conductorNorm_pos_hecke ψ).le
    positivity
  refine strip_decay_of_tail (T := 1) (mul_nonneg hB (rieszBound_pos k).le)
    (heckeCorr_holomorphic ψ S k hX0 (hX0.trans_le hXY) s hδ).continuousOn ?_
  intro z hz hz' ht
  have hdp : ‖diffPower X Y z‖ ≤ 2 * Y ^ 2 := by
    have hb {U : ℝ} (hU : 1 ≤ U) (hu : U ≤ Y) : U ^ z.re ≤ Y ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le hU hz'
      rw [Real.rpow_ofNat] at h
      exact h.trans (by gcongr)
    simpa using norm_diffPower_le hX0 (hX0.trans_le hXY) one_pos
      (ht.trans (abs_im_le_norm z)) (hb hY le_rfl) (hb hX hXY)
  have hr : ‖s + z‖ + 1 ≤ (‖s‖ + 3) * (1 + |z.im|) := by
    have ha : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz'⟩
    nlinarith [norm_add_le s z, norm_le_abs_re_add_abs_im z, abs_nonneg z.im,
      mul_nonneg (norm_nonneg s) (abs_nonneg z.im)]
  have him_pow : (1 + |(s + z).im|) ^ m_deg ≤
      (1 + |s.im|) ^ m_deg * (1 + |z.im|) ^ m_deg := by
    rw [← mul_pow, add_im]
    exact pow_le_pow_left₀ (by positivity) (height_add s.im z.im) m_deg
  apply norm_kernel_product (m := m_deg + 1) (by dsimp [m_deg]; omega) (by linarith) hB
  -- Note: `heckeCorrNum` is `diffPower * regularHecke * rieszNumerator`,
  -- and `norm_kernel_product` acts on `(diffPower * regularHecke) * rieszNumerator`
  rw [norm_mul]
  have hrc := hreg (s + z) (by rw [add_re]; linarith) (by rw [add_re]; linarith)
  refine (mul_le_mul hdp hrc (norm_nonneg _) (by positivity)).trans ?_
  have hc_nn : 0 ≤ C_reg * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
      (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 := by
    have := (conductorNorm_pos_hecke ψ).le
    positivity
  calc
    2 * Y ^ 2 * (C_reg * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
        (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
        (‖s + z‖ + 1) * (1 + |(s + z).im|) ^ m_deg)
      ≤ 2 * Y ^ 2 * (C_reg * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
          (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
          ((‖s‖ + 3) * (1 + |z.im|)) *
          ((1 + |s.im|) ^ m_deg * (1 + |z.im|) ^ m_deg)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_assoc (C_reg * _ * _), mul_assoc (C_reg * _ * _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hr him_pow (by positivity) (by positivity)) hc_nn
    _ = B * (1 + |z.im|) ^ (m_deg + 1) := by dsimp [B]; rw [pow_succ']; ring

private lemma hecke_band_formula (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {N k : ℕ} (hk : heckeStripDeg K + 3 ≤ k) {X Y : ℝ} (hX : 1 ≤ X)
    (hXY : X ≤ Y) (hN : Y ≤ N) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {s : ℂ} (hs : 1 / 2 + δ ≤ s.re) (hs' : s.re < 1) :
    HybridDensity.poly (heckeGroup ψ S) N (HybridDensity.band k X Y) s =
      verticalIntegral (heckeCorrInt ψ S k X Y s) (-δ) +
        heckeCorrNum ψ S k X Y s (1 - s) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨D, hD, hb⟩ := heckeCorr_decay ψ S hk hX hXY hδ' hs hs'.le
  rw [← heckeCorr_right ψ S (by omega : 2 ≤ k) hX0 hXY hN (by linarith : 0 ≤ s.re)]
  exact vertical_pole (p := 1 - s) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
    (heckeCorr_holomorphic ψ S k hX0 (hX0.trans_le hXY) s hδ') hD hb

/-- **Uniform fixed-margin Riesz band estimate for `heckeGroup ψ S`**:
The constant `D_band > 0` depends only on `(K, δ, ε, A_bad, k)` and is
independent of `ψ`, the deleted-place set `S`, `N`, `X`, `Y`, `T`, and `s`. -/
theorem hecke_band_bound {δ ε A_bad : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hA_bad : 1 ≤ A_bad)
    {k : ℕ} (hk : heckeStripDeg K + 3 ≤ k) :
    ∃ D_band : ℝ, 0 < D_band ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (N : ℕ) (T X Y : ℝ),
        2 ≤ T →
        conductorNorm (fun u => (ψ u : ℂ)) ≤ T ^ 2 →
        (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * T ^ 2 →
        1 ≤ X → X ≤ Y → Y ≤ N →
        ∀ s : ℂ, 1 / 2 + 2 * δ ≤ s.re → s.re ≤ 1 - δ → |s.im| ≤ 2 * T →
          ‖HybridDensity.poly (heckeGroup ψ S) N (HybridDensity.band k X Y) s‖ ≤
            D_band * (X ^ (-δ) * T ^ ε +
              if ψ = 1 then Y ^ (1 - s.re) / (1 + |s.im|) ^ 2 else 0) := by
  obtain ⟨K_sp, hK_sp, hL⟩ := hecke_smallPower (K := K) hδ hδ' hε hε' hA_bad
  obtain ⟨κ_res, hκ1, hres⟩ := regularHecke_residue_bound (K := K)
  let A := 2 / δ * rieszBound k
  have hA : 0 < A := mul_pos (by positivity) (rieszBound_pos _)
  refine ⟨max (intBound * A * K_sp) (A * κ_res),
    lt_max_of_lt_right (mul_pos hA (by linarith)), ?_⟩
  intro ψ S N T X Y hT hcond hS hX hXY hY s hs hs' ht
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := hX0.trans_le hXY
  have hk3 : 3 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hv (t : ℝ) : ‖ψ.L S (s + line (-δ) t)‖ ≤ K_sp * T ^ ε * (1 + |t|) := by
    refine hL ψ S T (1 + |t|) hT (by simp) hcond hS (s + line (-δ) t)
      (by rw [add_re, line_re]; linarith)
      (by rw [add_re, line_re]; linarith) ?_
    rw [add_im, line_im]
    nlinarith [abs_add_le s.im t, abs_nonneg t]
  rw [hecke_band_formula ψ S hk hX hXY hY hδ hδ'
    (by linarith : 1 / 2 + δ ≤ s.re) (by linarith : s.re < 1), mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Shifted contour bound at `-δ`
    have hshift_le :
        ‖verticalIntegral (heckeCorrInt ψ S k X Y s) (-δ)‖ ≤
          intBound * (A * (X ^ (-δ) * (K_sp * T ^ ε))) := by
      apply norm_vertical_le
      intro t
      let z := line (-δ) t
      have hz : z.re = -δ := line_re _ _
      have hm : δ ≤ ‖z‖ := by simpa [hz, abs_of_pos hδ] using abs_re_le_norm z
      have hne : s + z ≠ 1 := by
        intro h; have hh := congrArg Complex.re h
        rw [add_re, one_re, hz] at hh; linarith
      have hdp := norm_diffPower_le hX0 hY0 hδ hm
        (Real.rpow_le_rpow_of_nonpos hX0 hXY (by linarith : z.re ≤ 0)) le_rfl
      rw [hz] at hdp
      have hn := riesz_decay hk3 (show -7 / 8 ≤ z.re by linarith)
      rw [show z.im = t from line_im _ _] at hn
      rw [heckeCorr_eq ψ S k X Y s hne, norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul hdp (hv t) (norm_nonneg _) (by positivity)) hn
        (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      dsimp [A]
      have ht1 : 0 < 1 + |t| := by positivity
      field_simp
    refine hshift_le.trans ?_
    rw [show intBound * (A * (X ^ (-δ) * (K_sp * T ^ ε))) =
      intBound * A * K_sp * (X ^ (-δ) * T ^ ε) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- Residue bound at `z = 1 - s`
    have hr : δ ≤ (1 - s).re := by rw [sub_re, one_re]; linarith
    have hn := norm_diffPower_le hX0 hY0 hδ (hr.trans (re_le_norm _)) le_rfl
      (Real.rpow_le_rpow hX0.le hXY (hδ.le.trans hr))
    have hk' := riesz_decay hk2 (show -7 / 8 ≤ (1 - s).re by linarith)
    rw [sub_re, one_re] at hn
    rw [sub_im, one_im, zero_sub, abs_neg] at hk'
    have hres_le :
        ‖heckeCorrNum ψ S k X Y s (1 - s)‖ ≤
          A * κ_res * (if ψ = 1 then Y ^ (1 - s.re) / (1 + |s.im|) ^ 2 else 0) := by
      rw [heckeCorrNum, add_sub_cancel, norm_mul, norm_mul]
      refine (mul_le_mul
        (mul_le_mul hn (hres ψ S) (norm_nonneg _) (by positivity))
        hk' (norm_nonneg _) (by split_ifs <;> positivity)).trans ?_
      dsimp [A]
      split_ifs <;> exact le_of_eq (by ring)
    exact hres_le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by split_ifs <;> positivity))

end FixedMarginHeckeBand

/-! ## Section 4: Near-`1` log-free averaged ratio (`hecke_scaled_ratio`) & weight mass -/

section NearOneHeckeRatio

variable {K : Type} [Field K] [NumberField K]

open HybridDensity.LogFree

noncomputable def heckeRatioNum (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    (h : ℝ) (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  diffPower X Y z * (regularHecke ψ S (s + z) * invHecke ψ S (s + z + h)) *
    rieszNumerator k z

noncomputable def heckeRatioInt (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    (h : ℝ) (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  heckeRatioNum ψ S h k X Y s z / (z - (1 - s))

private lemma heckeRatioInt_eq (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    (h : ℝ) (k : ℕ) (X Y : ℝ) (s : ℂ) {z : ℂ} (hs : s + z ≠ 1) :
    heckeRatioInt ψ S h k X Y s z =
      diffPower X Y z * (ψ.L S (s + z) * invHecke ψ S (s + z + h)) *
        rieszNumerator k z := by
  unfold heckeRatioInt heckeRatioNum
  rw [regularHecke_eq ψ S hs, show z - (1 - s) = s + z - 1 by ring]
  field_simp [sub_ne_zero.mpr hs]

private lemma heckeRatio_right (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {h : ℝ} (hh : 0 < h) {k N : ℕ} (hk : 2 ≤ k) {X Y : ℝ} (hX : 0 < X)
    (hXY : X ≤ Y) (hN : Y ≤ N) {s : ℂ} (hs : 0 ≤ s.re) :
    verticalIntegral (heckeRatioInt ψ S h k X Y s) 2 =
      HybridDensity.poly (rowsNF ψ S h) N (HybridDensity.band k X Y) s := by
  let F_rat := fun w : ℂ => ψ.L S w / ψ.L S (w + h)
  have hf (w : ℂ) (hw : 1 < w.re) : LSeriesHasSum (rowsNF ψ S h) w (F_rat w) :=
    rowsNF_series ψ S hh hw
  obtain ⟨iX, eX⟩ := smooth_right (rowsNF_zero ψ S h) hf hk hX (hXY.trans hN) hs
  obtain ⟨iY, eY⟩ := smooth_right (rowsNF_zero ψ S h) hf hk (hX.trans_le hXY) hN hs
  have he (t : ℝ) : heckeRatioInt ψ S h k X Y s (2 + (t : ℂ) * I) =
      smoothIntegrand F_rat k s Y (2 + (t : ℂ) * I) -
        smoothIntegrand F_rat k s X (2 + (t : ℂ) * I) := by
    have ht : (2 : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro he; have := congrArg Complex.re he; norm_num at this
    have ht' : s + (2 + (t : ℂ) * I) ≠ 1 := by
      intro he; have := congrArg Complex.re he; simp at this; linarith
    have ht'' : s + (2 + (t : ℂ) * I) + h ≠ 1 := by
      intro he; have := congrArg Complex.re he; simp at this; linarith
    rw [heckeRatioInt_eq ψ S h k X Y s ht', invHecke_eq ψ S ht'', diffPower_eq _ _ ht,
      smoothIntegrand, smoothIntegrand, rieszMellinKernel_eq]
    dsimp [F_rat]
    ring
  rw [poly_band, ← eX, ← eY]
  unfold verticalIntegral
  norm_num
  simp_rw [he]
  rw [integral_sub iY iX, mul_sub]

private lemma heckeRatio_holomorphic (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {h : ℝ} (hh : 0 < h) (k : ℕ) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    {s : ℂ} (hs : 7 / 8 ≤ s.re) :
    DifferentiableOn ℂ (heckeRatioNum ψ S h k X Y s)
      {z : ℂ | -(1 / 8) ≤ z.re ∧ z.re ≤ 2} := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => invHecke ψ S (s + z + h))
      {z : ℂ | -(1 / 8) ≤ z.re ∧ z.re ≤ 2} := by
    intro z hz
    have hgt : 1 / 2 < (s + z + h).re := by
      rw [add_re, add_re, ofReal_re]; linarith [hz.1]
    exact ((invHecke_diff ψ S hgt).comp z
      (show DifferentiableAt ℂ (fun z : ℂ => s + z + h) z by fun_prop)).differentiableWithinAt
  unfold heckeRatioNum
  exact ((differentiable_diffPower hX hY).differentiableOn.mul
    (((differentiable_regularHecke ψ S).comp
      (differentiable_const s |>.add differentiable_id)).differentiableOn.mul hd)).mul
    ((differentiableOn_rieszNumerator _).mono fun z hz => show -1 < z.re by linarith [hz.1])

private lemma heckeRatio_decay (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {h A_bad : ℝ} (hh : 0 < h) (hA_bad : 1 ≤ A_bad)
    {k : ℕ} (hk : heckeStripDeg K + 4 ≤ k) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y)
    {s : ℂ} (hs : 7 / 8 ≤ s.re) (hs' : s.re ≤ 1)
    {T : ℝ} (hT : 2 ≤ T)
    (hcond : conductorNorm (fun u => (ψ u : ℂ)) ≤ T ^ 2)
    (hS : (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * T ^ 2)
    (ht : |s.im| ≤ 2 * T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, -(1 / 8) ≤ z.re → z.re ≤ 2 →
      ‖heckeRatioNum ψ S h k X Y s z‖ ≤ D / (1 + |z.im|) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hY := hX.trans hXY
  obtain ⟨K_inv, hK_inv, hi⟩ := hecke_inv_bound (K := K) (ε := 1) zero_lt_one le_rfl hA_bad
  obtain ⟨C_reg, _, hreg⟩ := regularHecke_coarse ψ S
  let m_deg : ℕ := heckeStripDeg K
  let B_reg := C_reg * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
    (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 * (‖s‖ + 3) * (1 + |s.im|) ^ m_deg
  let B := 2 * Y ^ 2 * (B_reg * (K_inv * T))
  have hB_reg_nn : 0 ≤ B_reg := by
    dsimp [B_reg]
    have := (conductorNorm_pos_hecke ψ).le
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine strip_decay_of_tail (T := 1) (mul_nonneg hB (rieszBound_pos k).le)
    (heckeRatio_holomorphic ψ S hh k hX0 (hX0.trans_le hXY) hs).continuousOn ?_
  intro z hz hz' ht'
  have hdp : ‖diffPower X Y z‖ ≤ 2 * Y ^ 2 := by
    have hb {U : ℝ} (hU : 1 ≤ U) (hu : U ≤ Y) : U ^ z.re ≤ Y ^ 2 := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hU hz'
      rw [Real.rpow_ofNat] at h1
      exact h1.trans (by gcongr)
    simpa using norm_diffPower_le hX0 (hX0.trans_le hXY) one_pos
      (ht'.trans (abs_im_le_norm z)) (hb hY le_rfl) (hb hX hXY)
  have hr : ‖s + z‖ + 1 ≤ (‖s‖ + 3) * (1 + |z.im|) := by
    have ha : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz'⟩
    nlinarith [norm_add_le s z, norm_le_abs_re_add_abs_im z, abs_nonneg z.im,
      mul_nonneg (norm_nonneg s) (abs_nonneg z.im)]
  have him_pow : (1 + |(s + z).im|) ^ m_deg ≤
      (1 + |s.im|) ^ m_deg * (1 + |z.im|) ^ m_deg := by
    rw [← mul_pow, add_im]
    exact pow_le_pow_left₀ (by positivity) (height_add s.im z.im) m_deg
  have hinv := hi ψ S T (1 + |z.im|) hT (by simp) hcond hS (s + z + h)
    (by rw [add_re, add_re, ofReal_re]; linarith)
    (by
      simp only [add_im, ofReal_im, add_zero]
      nlinarith [abs_add_le s.im z.im, abs_nonneg z.im])
  rw [Real.rpow_one] at hinv
  apply norm_kernel_product (m := m_deg + 2) (by dsimp [m_deg]; omega) (by linarith) hB
  rw [norm_mul, norm_mul]
  have hrc := hreg (s + z) (by rw [add_re]; linarith) (by rw [add_re]; linarith)
  have hrc' : ‖regularHecke ψ S (s + z)‖ ≤ B_reg * (1 + |z.im|) ^ (m_deg + 1) := by
    refine hrc.trans ?_
    have hc_nn : 0 ≤ C_reg * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
        (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 := by
      have := (conductorNorm_pos_hecke ψ).le
      positivity
    calc
      C_reg * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
          (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
          (‖s + z‖ + 1) * (1 + |(s + z).im|) ^ m_deg
        ≤ C_reg * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
            (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
            ((‖s‖ + 3) * (1 + |z.im|)) *
            ((1 + |s.im|) ^ m_deg * (1 + |z.im|) ^ m_deg) := by
          rw [mul_assoc (C_reg * _ * _), mul_assoc (C_reg * _ * _)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hr him_pow (by positivity) (by positivity)) hc_nn
      _ = B_reg * (1 + |z.im|) ^ (m_deg + 1) := by dsimp [B_reg]; rw [pow_succ']; ring
  refine (mul_le_mul hdp (mul_le_mul hrc' hinv (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans (le_of_eq ?_)
  dsimp [B]
  rw [pow_succ]
  ring

private lemma hecke_ratio_formula (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {h A_bad : ℝ} (hh : 0 < h) (hA_bad : 1 ≤ A_bad)
    {N k : ℕ} (hk : heckeStripDeg K + 4 ≤ k) {X Y : ℝ} (hX : 1 ≤ X)
    (hXY : X ≤ Y) (hN : Y ≤ N) {s : ℂ} (hs : 7 / 8 ≤ s.re) (hs' : s.re < 1)
    {T : ℝ} (hT : 2 ≤ T)
    (hcond : conductorNorm (fun u => (ψ u : ℂ)) ≤ T ^ 2)
    (hS : (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * T ^ 2)
    (ht : |s.im| ≤ 2 * T) :
    HybridDensity.poly (rowsNF ψ S h) N (HybridDensity.band k X Y) s =
      verticalIntegral (heckeRatioInt ψ S h k X Y s) (-(1 / 8)) +
        heckeRatioNum ψ S h k X Y s (1 - s) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨D, hD, hb⟩ := heckeRatio_decay ψ S hh hA_bad hk hX hXY hs hs'.le hT hcond hS ht
  rw [← heckeRatio_right ψ S hh (by omega : 2 ≤ k) hX0 hXY hN (by linarith : 0 ≤ s.re)]
  exact vertical_pole (p := 1 - s) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
    (heckeRatio_holomorphic ψ S hh k hX0 (hX0.trans_le hXY) hs) hD hb

private lemma hecke_ratio_error {ε A_bad : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hA_bad : 1 ≤ A_bad) {k : ℕ} (hk : heckeStripDeg K + 4 ≤ k) :
    ∃ C_re : ℝ, 1 ≤ C_re ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (h : ℝ) (N : ℕ) (T X Y : ℝ),
        0 < h → 2 ≤ T →
        conductorNorm (fun u => (ψ u : ℂ)) ≤ T ^ 2 →
        (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * T ^ 2 →
        1 ≤ X → X ≤ Y → Y ≤ N →
        ∀ s : ℂ, 7 / 8 ≤ s.re → s.re < 1 → |s.im| ≤ 2 * T →
          ‖HybridDensity.poly (rowsNF ψ S h) N (HybridDensity.band k X Y) s -
            heckeRatioNum ψ S h k X Y s (1 - s)‖ ≤
            C_re * (X ^ (-(1 / 8) : ℝ) * T ^ ε) := by
  have hx := half_pos hε
  have hx' : ε / 2 ≤ 1 := by linarith
  obtain ⟨A, hA, hL⟩ := hecke_smallPower (K := K) (δ := 1 / 8)
    (by norm_num) (by norm_num) hx hx' hA_bad
  obtain ⟨B, hB, hi⟩ := hecke_inv_bound (K := K) hx hx' hA_bad
  refine ⟨max 1 (intBound * (16 * rieszBound k) * (A * B)), le_max_left _ _, ?_⟩
  intro ψ S h N T X Y hh hT hcond hS hX hXY hY s hs hs' ht
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  have hk4 : 4 ≤ k := by omega
  have hv (t : ℝ) : ‖ψ.L S (s + line (-(1 / 8)) t) *
      invHecke ψ S (s + line (-(1 / 8)) t + h)‖ ≤
      A * B * T ^ ε * (1 + |t|) ^ 2 := by
    have him : |(s + line (-(1 / 8)) t).im| ≤ 3 * T * (1 + |t|) := by
      rw [add_im, line_im]
      nlinarith [abs_add_le s.im t, abs_nonneg t]
    have h1 := hL ψ S T (1 + |t|) hT (by simp) hcond hS (s + line (-(1 / 8)) t)
      (by rw [add_re, line_re]; linarith)
      (by rw [add_re, line_re]; linarith) him
    have h2 := hi ψ S T (1 + |t|) hT (by simp) hcond hS (s + line (-(1 / 8)) t + h)
      (by rw [add_re, add_re, line_re, ofReal_re]; linarith)
      (by rwa [add_im, ofReal_im, add_zero])
    rw [norm_mul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show T ^ ε = T ^ (ε / 2) * T ^ (ε / 2) by rw [← Real.rpow_add hT0]; ring_nf]
    ring
  rw [hecke_ratio_formula ψ S hh hA_bad hk hX hXY hY hs hs' hT hcond hS ht,
    add_sub_cancel_right]
  have hint :
      ‖verticalIntegral (heckeRatioInt ψ S h k X Y s) (-(1 / 8))‖ ≤
        intBound * (16 * rieszBound k * (X ^ (-(1 / 8) : ℝ) * (A * B * T ^ ε))) := by
    apply norm_vertical_le
    intro t
    let z := line (-(1 / 8)) t
    have hz : z.re = -(1 / 8) := line_re _ _
    have hm : 1 / 8 ≤ ‖z‖ := by simpa [hz] using abs_re_le_norm z
    have hne : s + z ≠ 1 := by
      intro he; have h' := congrArg Complex.re he
      rw [add_re, one_re, hz] at h'; linarith
    have hdp := norm_diffPower_le hX0 (hX0.trans_le hXY) (by norm_num : (0 : ℝ) < 1 / 8) hm
      (Real.rpow_le_rpow_of_nonpos hX0 hXY (by linarith : z.re ≤ 0)) le_rfl
    rw [hz] at hdp
    have hn := riesz_decay hk4 (show -7 / 8 ≤ z.re by linarith)
    rw [show z.im = t from line_im _ _] at hn
    rw [heckeRatioInt_eq ψ S h k X Y s hne, norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul hdp (hv t) (norm_nonneg _) (by positivity)) hn
      (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have ht1 : 0 < 1 + |t| := by positivity
    field_simp
    ring
  refine hint.trans ?_
  rw [show intBound * (16 * rieszBound k * (X ^ (-(1 / 8) : ℝ) * (A * B * T ^ ε))) =
      intBound * (16 * rieszBound k) * (A * B) * (X ^ (-(1 / 8) : ℝ) * T ^ ε) by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma cpow_dilate_nf {X : ℝ} (hX : 0 < X) (b v : ℝ) (z : ℂ) :
    (dilate X b v : ℂ) ^ z = (X : ℂ) ^ z * Complex.exp ((b * z) * v) := by
  rw [dilate, ofReal_mul, mul_cpow_ofReal_nonneg hX.le (Real.exp_pos _).le,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ofReal_mul]
  ring_nf

private lemma hecke_residue_dilate (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (b v h : ℝ) (k : ℕ)
    (s : ℂ) {z : ℂ} (hz : z ≠ 0) :
    heckeRatioNum ψ S h k (dilate X b v) (dilate Y b v) s z =
      heckeRatioNum ψ S h k X Y s z * Complex.exp ((b * z) * v) := by
  rw [heckeRatioNum, heckeRatioNum, diffPower_eq _ _ hz, diffPower_eq _ _ hz,
    cpow_dilate_nf hX, cpow_dilate_nf hY]
  ring

private lemma hecke_continuous_residue (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (b h : ℝ) (k : ℕ)
    (s : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Continuous (fun v : ℝ =>
      heckeRatioNum ψ S h k (dilate X b v) (dilate Y b v) s z) := by
  simp_rw [hecke_residue_dilate ψ S hX hY b _ h k s hz]
  fun_prop

private lemma integral_exp_bound_nf {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    ‖∫ v in (0 : ℝ)..1, Complex.exp ((b * z) * v)‖ ≤
      2 * Real.exp (b * z.re) / (b * ‖z‖) := by
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  have hne : (b : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hb.ne') hn
  rw [integral_exp_mul_complex hne, ofReal_one, ofReal_zero, mul_one, mul_zero,
    Complex.exp_zero, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hb]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, norm_one]
  linarith [Real.one_le_exp (mul_pos hb hz).le]

private lemma hecke_residue_average (k : ℕ) :
    ∃ C_av : ℝ, 1 ≤ C_av ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (X Y b h : ℝ),
        0 < X → X ≤ Y → 0 < b → 0 < h →
        ∀ s : ℂ, s.re < 1 →
          ‖∫ v in (0 : ℝ)..1,
            heckeRatioNum ψ S h k (dilate X b v) (dilate Y b v) s (1 - s)‖ ≤
            if ψ = 1 then C_av * (h * (Y * Real.exp b) ^ (1 - s.re) / (b * ‖1 - s‖ ^ 2))
            else 0 := by
  obtain ⟨A, hA, hr⟩ := hecke_residue_ratio_bound (K := K)
  have hk := rieszBound_pos k
  refine ⟨max 1 (4 * A * rieszBound k), le_max_left _ _, ?_⟩
  intro ψ S X Y b h hX hXY hb hh s hs
  have hY := hX.trans_le hXY
  have hz : 0 < (1 - s).re := by rw [sub_re, one_re]; linarith
  have hn : 0 < ‖1 - s‖ := hz.trans_le (re_le_norm _)
  simp_rw [hecke_residue_dilate ψ S hX hY b _ h k s (norm_pos_iff.mp hn)]
  rw [intervalIntegral.integral_const_mul, norm_mul]
  have hdp := norm_diffPower_le hX hY hn le_rfl le_rfl
    (Real.rpow_le_rpow hX.le hXY hz.le)
  have hR := riesz_decay (k := k) (Nat.zero_le k) (show -7 / 8 ≤ (1 - s).re by linarith)
  rw [pow_zero, div_one] at hR
  have hres : ‖heckeRatioNum ψ S h k X Y s (1 - s)‖ ≤
      2 * Y ^ (1 - s).re / ‖1 - s‖ * (if ψ = 1 then A * h else 0) * rieszBound k := by
    rw [heckeRatioNum, add_sub_cancel, add_comm (1 : ℂ) (h : ℂ), add_comm (h : ℂ) 1,
      norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hdp (hr ψ S h hh) (norm_nonneg _) (by positivity))
      hR (norm_nonneg _) (by split_ifs <;> positivity)
  refine (mul_le_mul hres (integral_exp_bound_nf hb hz) (norm_nonneg _)
    (by split_ifs <;> positivity)).trans ?_
  split_ifs
  · rw [sub_re, one_re, Real.mul_rpow hY.le (Real.exp_pos b).le, ← Real.exp_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    field_simp
    ring
  · simp

private lemma hecke_averaged_ratio {ε A_bad : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hA_bad : 1 ≤ A_bad) {k : ℕ} (hk : heckeStripDeg K + 4 ≤ k) :
    ∃ C_ar : ℝ, 1 ≤ C_ar ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (h : ℝ) (N : ℕ) (T X Y b : ℝ),
        0 < h → 2 ≤ T →
        conductorNorm (fun u => (ψ u : ℂ)) ≤ T ^ 2 →
        (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * T ^ 2 →
        1 ≤ X → X ≤ Y → 0 < b → Y * Real.exp b ≤ N →
        ∀ s : ℂ, 7 / 8 ≤ s.re → s.re < 1 → |s.im| ≤ 2 * T →
          ‖HybridDensity.poly (rowsNF ψ S h) N (averaged k X Y b) s‖ ≤
            C_ar * (X ^ (-(1 / 8) : ℝ) * T ^ ε +
              if ψ = 1 then h * (Y * Real.exp b) ^ (1 - s.re) / (b * ‖1 - s‖ ^ 2)
              else 0) := by
  obtain ⟨A, hA, he⟩ := hecke_ratio_error (K := K) hε hε' hA_bad hk
  obtain ⟨B, _, hr⟩ := hecke_residue_average (K := K) k
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro ψ S h N T X Y b hh hT hcond hS hX hXY hb hN s hs hs' ht
  have hX0 : 0 < X := by linarith
  have hY := hX0.trans_le hXY
  let f := fun v : ℝ =>
    HybridDensity.poly (rowsNF ψ S h) N (HybridDensity.band k (dilate X b v) (dilate Y b v)) s
  let g := fun v : ℝ =>
    heckeRatioNum ψ S h k (dilate X b v) (dilate Y b v) s (1 - s)
  have hf : Continuous f := continuous_band_sum k N hX0 hY b
    (fun n => rowsNF ψ S h n * (n : ℂ) ^ (-s))
  have hn : 1 - s ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hg : Continuous g := hecke_continuous_residue ψ S hX0 hY b h k s hn
  have hdiff : ‖∫ v in (0 : ℝ)..1, f v - g v‖ ≤ A * (X ^ (-(1 / 8) : ℝ) * T ^ ε) := by
    apply norm_average_le
    intro v hv
    have hx := (dilate_range hX0 hb hv).1
    have hy := (dilate_range hY hb hv).2
    refine (he ψ S h N T _ _ hh hT hcond hS (hX.trans hx) (dilate_mono hXY b v)
      (hy.trans hN) s hs hs' ht).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hX0 hx (by norm_num)) (by positivity)) (by linarith)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 1)
    (hg.intervalIntegrable 0 1)] at hdiff
  have hres := hr ψ S X Y b h hX0 hXY hb hh s hs'
  rw [poly_averaged k N hX0 hY b, mul_add]
  change ‖∫ v in (0 : ℝ)..1, f v‖ ≤ _
  have hnrm (z w : ℂ) : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
  refine (hnrm _ (∫ v in (0 : ℝ)..1, g v)).trans (add_le_add
    (hdiff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (hres.trans ?_))
  split_ifs
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · simp

/-- **Log-free scaled ratio bound for `rowsNF ψ S (U / log T)`**:
Number-field analog of `HybridDensity.LogFree.scaled_ratio`, completely
uniform in `ψ` and the deleted-place set `S` under `∏_{v ∈ S} N v ≤ A_bad * T^2`. -/
theorem hecke_scaled_ratio {a D A_bad : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (haD : a ≤ D) (hA_bad : 1 ≤ A_bad) {k : ℕ} (hk : heckeStripDeg K + 4 ≤ k) :
    ∃ C_sr : ℝ, 1 ≤ C_sr ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (T U σ : ℝ),
        2 ≤ T → 0 < U →
        conductorNorm (fun u => (ψ u : ℂ)) ≤ T ^ 2 →
        (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * T ^ 2 →
        ∀ s : ℂ, 7 / 8 ≤ s.re → 1 / Real.log T ≤ 1 - s.re →
          1 - s.re ≤ 2 * (1 - σ) + 1 / Real.log T → |s.im| ≤ 2 * T →
          ‖HybridDensity.poly (rowsNF ψ S (U / Real.log T))
              (length a D T) (test k a D T) s‖ ≤
            C_sr * (T ^ (-(a / 32)) + U * T ^ (2 * (D + a) * (1 - σ)) *
              (if ψ = 1 then 1 / (1 + |Real.log T * s.im|) ^ 2 else 0)) := by
  obtain ⟨A, hA, he⟩ := hecke_averaged_ratio (K := K) (ε := a / 32)
    (by positivity) (by linarith) hA_bad hk
  let B := max 1 (8 * Real.exp (D + a) / a)
  have hb : 1 ≤ B := le_max_left _ _
  have hc : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA hb
  refine ⟨A * B, hc, ?_⟩
  intro ψ S T U σ hT hU hcond hS s hs hz hz' ht
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have ht0 : 0 < T := by linarith
  have hs' : s.re < 1 := by linarith [show 0 < 1 / Real.log T by positivity]
  obtain ⟨hx, hxy, hy, hn⟩ := scale_bounds ha haD hT
  refine (he ψ S _ _ _ _ _ _ (div_pos hU hL) hT hcond hS hx hxy (width_pos ha hT)
    (hy.trans hn) s hs hs' ht).trans ?_
  rw [mul_assoc A, mul_add B]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  refine add_le_add ?_ ?_
  · rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0,
      show a / 2 * (-(1 / 8)) + a / 32 = -(a / 32) by ring]
    exact le_mul_of_one_le_left (by positivity) hb
  · split_ifs
    · exact (scaled_pole ha haD hT hU hz hz').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · simp

/-- **Number-field ideal weight mass bound**:
`∑_{I ∈ idealsUpTo K N} idealWeight h I / N(I) ≤ C_wm * U` for `h * L ≤ U` and
`log N ≤ B * L`, eliminating the logarithmic factor from the first moment. -/
theorem hecke_weight_mass (B : ℝ) :
    ∃ C_wm : ℝ, 1 ≤ C_wm ∧
      ∀ U L h : ℝ, 1 ≤ U → 1 ≤ L → 0 < h → h * L ≤ U →
        ∀ N : ℕ, Real.log N ≤ B * L →
          (∑ I ∈ idealsUpTo K N, idealWeight h I / (idealNorm I : ℝ)) ≤ C_wm * U := by
  obtain ⟨C_zu, hC_zu, hzu⟩ := hecke_zeta_upper (K := K)
  obtain ⟨C_zi, hC_zi, hzi⟩ := hecke_zeta_inv_bound (K := K)
  have hzi_pos : 0 < C_zi := by linarith
  refine ⟨max 1 (Real.exp B * C_zu * C_zi * 2), le_max_left _ _,
    fun U L h hU hL hh hhl N hN => ?_⟩
  have hL0 : 0 < L := by linarith
  have hu : 0 < 1 / L := by positivity
  have hu' : 1 / L ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hL
  have hratio : 1 / L + h ≤ 1 / L * (2 * U) := by field_simp; linarith
  -- Bound `∑_{I ∈ idealsUpTo K N} idealWeight h I / N(I)^(1 + 1/L)` via `rowsNF 1 ∅ h`
  have hseries_bound :
      (∑ I ∈ idealsUpTo K N, idealWeight h I / (idealNorm I : ℝ) ^ (1 + 1 / L)) ≤
        ‖(1 : CFT.Hecke K).L ∅ (1 + ((1 / L : ℝ) : ℂ))‖ *
          ‖((1 : CFT.Hecke K).L ∅ (1 + ((1 / L + h : ℝ) : ℂ)))⁻¹‖ := by
    let f := LSeries.term (rowsNF (1 : CFT.Hecke K) ∅ h) (1 + ((1 / L : ℝ) : ℂ))
    have hsum : HasSum f ((1 : CFT.Hecke K).L ∅ (1 + ((1 / L : ℝ) : ℂ)) *
        ((1 : CFT.Hecke K).L ∅ (1 + ((1 / L + h : ℝ) : ℂ)))⁻¹) := by
      have ht := rowsNF_series (1 : CFT.Hecke K) ∅ hh
        (s := 1 + ((1 / L : ℝ) : ℂ)) (by simp; exact hL0)
      rw [div_eq_mul_inv, add_assoc, ← ofReal_add] at ht
      exact ht
    have he (n : ℕ) : (f n).re =
        if n = 0 then 0
        else ∑ I ∈ idealsOfNorm K n, idealWeight h I / (n : ℝ) ^ (1 + 1 / L) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [f]
      rw [ite_eq_right hn0]
      dsimp [f]
      rw [LSeries.term_of_ne_zero hn0]
      simp only [rowsNF, dirichletGroup, ite_eq_right hn0]
      have h1_eq : (∑ I ∈ idealsOfNorm K n,
          heckeRestr (∅ : Finset (FinPlace K)) (1 : CFT.Hecke K) I *
            (idealWeight h I : ℂ)) =
          ((∑ I ∈ idealsOfNorm K n, idealWeight h I : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        have hr1 : heckeRestr (∅ : Finset (FinPlace K)) (1 : CFT.Hecke K) I = 1 := by
          simp [heckeRestr, heckeIdeal, Finsupp.prod]
        rw [hr1, one_mul]
      rw [h1_eq, ← ofReal_natCast, ← ofReal_one, ← ofReal_add,
        ← ofReal_cpow (Nat.cast_nonneg _), ← ofReal_div, ofReal_re, Finset.sum_div]
    have hr := Complex.hasSum_re hsum
    simp_rw [he] at hr
    rw [sum_idealsUpTo_eq_sum_norm N, ← norm_mul]
    have hfin_eq :
        (∑ n ∈ Finset.Icc 1 N, ∑ I ∈ idealsOfNorm K n,
          idealWeight h I / (idealNorm I : ℝ) ^ (1 + 1 / L)) =
        ∑ n ∈ Finset.Icc 1 N,
          (if n = 0 then 0
           else ∑ I ∈ idealsOfNorm K n, idealWeight h I / (n : ℝ) ^ (1 + 1 / L)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      rw [ite_eq_right hn0]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [mem_idealsOfNorm.mp hI]
    rw [hfin_eq]
    refine (hr.summable.sum_le_tsum (Finset.Icc 1 N) fun n _ => by
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun I _ =>
          div_nonneg (idealWeight_pos hh I).le (by positivity)).trans ?_
    rw [hr.tsum_eq]
    exact re_le_norm _
  have hs_up := hzu ∅ hu hu'
  have hi_up := (hzi (1 / L + h) (add_pos hu hh)).trans
    (mul_le_mul_of_nonneg_left hratio hzi_pos.le)
  calc
    (∑ I ∈ idealsUpTo K N, idealWeight h I / (idealNorm I : ℝ))
      ≤ Real.exp B * ∑ I ∈ idealsUpTo K N,
          idealWeight h I / (idealNorm I : ℝ) ^ (1 + 1 / L) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun I hI => ?_
        have hI_mem : idealNorm I ∈ Finset.Icc 1 N :=
          Finset.mem_Icc.mpr ⟨one_le_idealNorm I, mem_idealsUpTo.mp hI⟩
        have hn' : (0 : ℝ) < (idealNorm I : ℝ) := by exact_mod_cast idealNorm_pos I
        have hw := idealWeight_pos hh I
        rw [Real.rpow_add hn', Real.rpow_one]
        field_simp
        rw [Real.rpow_def_of_pos hn', Real.exp_le_exp, ← mul_div_assoc, mul_one, div_le_iff₀ hL0]
        exact (Real.log_le_log hn' (by exact_mod_cast (Finset.mem_Icc.mp hI_mem).2)).trans hN
    _ ≤ Real.exp B * (‖(1 : CFT.Hecke K).L ∅ (1 + ((1 / L : ℝ) : ℂ))‖ *
          (C_zi * (1 / L * (2 * U)))) :=
        mul_le_mul_of_nonneg_left
          (hseries_bound.trans (mul_le_mul_of_nonneg_left hi_up (norm_nonneg _)))
          (Real.exp_pos _).le
    _ = Real.exp B * (1 / L * ‖(1 : CFT.Hecke K).L ∅ (1 + ((1 / L : ℝ) : ℂ))‖) *
          C_zi * 2 * U := by ring
    _ ≤ Real.exp B * C_zu * C_zi * 2 * U := by gcongr
    _ ≤ max 1 (Real.exp B * C_zu * C_zi * 2) * U :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end NearOneHeckeRatio

end TruthMines.Results.HeckeTwistDensity
