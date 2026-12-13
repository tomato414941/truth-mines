module

public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Consequences.GrossKuzmin
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Theorems
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Scalar logarithms and a rational centered valuation

Work inside the completed algebraic closure, to allow all algebraic
coefficients. The real centered valuation of every norm logarithm is
a rational multiple of log p. We normalize it once, on the whole
space, including when several entries are equal or linearly dependent.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]

/-- The actual local norm logarithm, viewed in the completed algebraic closure. -/
def entry (x : F) (v : PPlace F p) : ℂ_[p] :=
  algebraMap ℚ_[p] ℂ_[p] (normLog p x v)

lemma entry_fiber (x : F) (v : PPlace F p) :
    entry x v = ∑ σ : NormLog.Fiber v, log (σ.val x) :=
  NormLog.sum_fiber x v

lemma entry_mem {x : F} (hx : x ≠ 0) (v : PPlace F p) : entry x v ∈ logs p := by
  refine ⟨∏ σ : NormLog.Fiber v, σ.val x, Finset.prod_ne_zero_iff.mpr
    (fun σ _ => (map_ne_zero σ.val).mpr hx), ?_, ?_⟩
  · rw [← mem_algebraicClosure_iff]
    exact prod_mem fun σ _ => mem_algebraicClosure_iff.mpr (NormLog.alg σ.val x)
  · rw [entry_fiber, log_prod (fun σ _ => (map_ne_zero σ.val).mpr hx)]

lemma entry_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (v : PPlace F p) :
    entry (x*y) v = entry x v + entry y v := by
  rw [entry_fiber, entry_fiber, entry_fiber, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [map_mul, log_mul ((map_ne_zero σ.val).mpr hx) ((map_ne_zero σ.val).mpr hy)]

@[simp] lemma entry_one (v : PPlace F p) : entry (1 : F) v = 0 := by
  simp [entry_fiber, log_one]

/-- A global integral unit considered as a field element. -/
def unitVal (u : (𝓞 F)ˣ) : F := (u.val : F)

omit [NumberField F] in
lemma unitVal_ne (u : (𝓞 F)ˣ) : unitVal u ≠ 0 := by
  unfold unitVal
  exact_mod_cast u.ne_zero

omit [NumberField F] in
@[simp] lemma unitVal_one : unitVal (1 : (𝓞 F)ˣ) = 1 := by simp [unitVal]

omit [NumberField F] in
@[simp] lemma unitVal_mul (u w : (𝓞 F)ˣ) :
    unitVal (u*w) = unitVal u * unitVal w := by simp [unitVal]

lemma abv_unit (u : (𝓞 F)ˣ) (v : FinPlace F) : v.abv (unitVal u) = 1 := by
  refine (v.abv_eq_one_iff u.val).mpr fun h => ?_
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)

lemma column_unit (u : (𝓞 F)ˣ) (v : PPlace F p) : NormLog.column (unitVal u) v = 0 := by
  have hn : |Algebra.norm ℚ (unitVal u)| = 1 := NumberField.Units.norm F u
  rw [NormLog.column, abv_unit, Real.log_one]
  rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hn with h | h <;> simp [h]

omit hp in
lemma log_abv_rat (v : PPlace F p) {x : F} (hx : x ≠ 0) :
    ∃ r : ℚ, Real.log (v.val.abv x) = r • Real.log (p : ℝ) := by
  let z := (v.val.valuation F x).log
  have hs : (v.val.e : ℝ) * Real.log v.val.step = Real.log (p : ℝ) := by
    rw [← Real.log_pow, v.val.step_pow_e, v.property]
  have he : (v.val.e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.val.e_pos.ne'
  refine ⟨(z : ℚ) / v.val.e, ?_⟩
  rw [v.val.abv_eq_step hx, Real.log_zpow, Rat.smul_def, ← hs]
  push_cast
  change (z : ℝ) * _ = _
  field_simp

lemma log_norm_rat (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ∃ r : ℚ, Real.log ‖algebraMap ℚ ℂ_[p] q‖ = r • Real.log (p : ℝ) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p] ℂ_[p], norm_algebraMap']
  by_cases h : algebraMap ℚ ℚ_[p] q = 0
  · exact ⟨0, by simp [h]⟩
  rw [Padic.norm_eq_zpow_neg_valuation h, Real.log_zpow]
  exact ⟨(-((algebraMap ℚ ℚ_[p] q).valuation) : ℤ), by simp [Rat.smul_def]⟩

private lemma column_rat {x : F} (hx : x ≠ 0) (v : PPlace F p) :
    ∃ r : ℚ, NormLog.column x v = r • Real.log (p : ℝ) := by
  obtain ⟨a,ha⟩ := log_abv_rat v hx
  obtain ⟨b,hb⟩ := log_norm_rat p (Algebra.norm ℚ x)
  refine ⟨v.val.deg * (a - b / Module.finrank ℚ F), ?_⟩
  rw [NormLog.column, ha, hb]
  simp only [Rat.smul_def, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_div, Rat.cast_natCast]
  ring

/-- A single rational functional specializing every nonzero local norm
logarithm in every number field to its centered valuation, normalized by log p. -/
theorem centered (p : ℕ) [hp : Fact p.Prime] :
    ∃ ν : ℂ_[p] →ₗ[ℚ] ℚ, ∀ {F : Type} [Field F] [NumberField F], ∀ x : F, x ≠ 0 →
      ∀ v : PPlace F p,
      (ν (entry x v) : ℝ) * Real.log (p : ℝ) = NormLog.column x v := by
  obtain ⟨φ,hφ⟩ := specialize_centered Specialization.assembled
    (algebraicClosure ℚ ℂ_[p]).val.toRingHom
  have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hl.ne'
  let t : (logRing p ℚ).toSubmodule →ₗ[ℚ] ℚ := f.comp φ.toLinearMap
  obtain ⟨ν,hν⟩ := t.exists_extend
  refine ⟨ν, ?_⟩
  intro F _ _ x hx v
  have hc : φ (NormLog.elt x v) = NormLog.column x v := by
    rw [← NormLog.sum_centered, NormLog.elt, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    let z : algebraicClosure ℚ ℂ_[p] := ⟨σ.val x, mem_algebraicClosure_iff.mpr (NormLog.alg _ _)⟩
    have hz : z ≠ 0 := fun h => (map_ne_zero σ.val).mpr hx (congrArg Subtype.val h)
    exact hφ z hz _
  have he := LinearMap.congr_fun hν (NormLog.elt x v)
  change ν (NormLog.elt x v).val = f (φ (NormLog.elt x v)) at he
  rw [NormLog.val_elt, hc] at he
  obtain ⟨r,hr⟩ := column_rat hx v
  rw [entry, he, hr, map_smul, hf, smul_eq_mul, mul_one, Rat.smul_def]

end TruthMines.RegulatorFields
