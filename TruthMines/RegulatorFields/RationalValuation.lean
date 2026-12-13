module

public import TruthMines.RegulatorFields.RowTransfer
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rational coordinates for the logarithmic absolute value

The logarithmic absolute values used below lie on the rational line
through log p. We take coordinates in that line, extending the functional
to the reals to avoid subsidiary domain conditions in products.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Matrix Envelope
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]

def readVal (p : ℕ) [hp : Fact p.Prime] : ℝ →ₗ[ℚ] ℚ :=
  (Module.Projective.exists_dual_eq_one ℚ
    (Real.log_pos (by exact_mod_cast hp.out.one_lt : 1 < (p : ℝ))).ne').choose

lemma readVal_log (p : ℕ) [hp : Fact p.Prime] : readVal p (Real.log p) = 1 :=
  (Module.Projective.exists_dual_eq_one ℚ
    (Real.log_pos (by exact_mod_cast hp.out.one_lt : 1 < (p : ℝ))).ne').choose_spec

/-- The negative p-adic valuation, for inputs algebraic over the rationals. -/
def weight (z : ℂ_[p]) : ℚ := readVal p (Real.log ‖z‖)

lemma weight_eq (σ : F →+* ℂ_[p]) {x : F} (hx : x ≠ 0) :
    (weight (σ x) : ℝ) * Real.log (p : ℝ) = Real.log ‖σ x‖ := by
  obtain ⟨r,hr⟩ := log_abv_rat (PPlace.ofHom p σ) hx
  rw [PPlace.abv_ofHom] at hr
  rw [weight, hr, map_smul, readVal_log, smul_eq_mul, mul_one, Rat.smul_def]

lemma weight_ne (σ : F →+* ℂ_[p]) {x : F} (h : NormLog.Principal x (PPlace.ofHom p σ)) :
    weight (σ x) ≠ 0 := by
  have ha := h.abv
  rw [PPlace.abv_ofHom, ← weight_eq σ h.ne_zero] at ha
  exact fun H => ha (by rw [H, Rat.cast_zero, zero_mul])

lemma center_quot {ν : ℂ_[p] →ₗ[ℚ] ℚ}
    (hν : ∀ x : F, x ≠ 0 → ∀ v : PPlace F p,
      (ν (entry x v) : ℝ) * Real.log (p : ℝ) = NormLog.column x v)
    {x : F} (hx : x ≠ 0) :
    ∃ μ : ℚ, ∀ σ : F →+* ℂ_[p],
      let w := PPlace.ofHom p σ
      ν (entry x w) / (w.val.deg : ℚ) = weight (σ x) - μ := by
  obtain ⟨r,hr⟩ := log_norm_rat p (Algebra.norm ℚ x)
  refine ⟨r / Module.finrank ℚ F, fun σ => ?_⟩
  let w := PPlace.ofHom p σ
  have hd : (w.val.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr w.val.deg_pos.ne'
  apply Rat.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (Real.log_pos (by exact_mod_cast hp.out.one_lt : 1 < (p : ℝ))).ne'
  push_cast
  rw [div_mul_eq_mul_div, hν x hx, NormLog.column, PPlace.abv_ofHom, hr,
    Rat.smul_def, sub_mul, weight_eq σ hx, div_mul_eq_mul_div]
  rw [mul_div_cancel_left₀ _ hd]

namespace Data
variable {I : Type} [Fintype I] [DecidableEq I] {E : IntermediateField ℚ ℂ_[p]}
  (D : Data F p I) (hE : normalClosure ℚ F ℂ_[p] ≤ E)

lemma transfer_matrix {ν : ℂ_[p] →ₗ[ℚ] ℚ}
    (hν : ∀ x : F, x ≠ 0 → ∀ v : PPlace F p,
      (ν (entry x v) : ℝ) * Real.log (p : ℝ) = NormLog.column x v)
    (j : I) : ∃ μ : ℚ, ∀ g : E ≃ₐ[ℚ] E, ∀ i : I,
      (D.transfer hE g * D.base.map ν) i j =
        ∑ σ : NormLog.Fiber (D.row i).val, (weight (move hE g σ.val (D.gen j)) - μ) := by
  obtain ⟨μ,hμ⟩ := center_quot hν (D.principal j).ne_zero
  have hz : ∑ v : PPlace F p, ν (entry (D.gen j) v) = 0 := by
    rw [← map_sum]
    exact (congrArg ν (sum_entry (D.principal j).unit)).trans (map_zero ν)
  refine ⟨μ, fun g i => ?_⟩
  rw [Matrix.mul_apply]
  exact (D.transfer_sum hE g _ hz i).trans (Finset.sum_congr rfl fun σ _ => hμ _)

end Data
end TruthMines.RegulatorFields
