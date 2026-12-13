module

public import TruthMines.RegulatorFields.Envelope
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Basic
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Consequences.Centered

/-!
# Averaging the action on logarithms

A rational relation between scalar logarithms persists after applying
any automorphism to the algebraic arguments. Average over the local
decomposition group to descend this operation to local norm logarithms.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Envelope

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField PadicComplex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} (hE : normalClosure ℚ F ℂ_[p] ≤ E)

private def permuteFiber (δ : decomp E) (v : PPlace F p) :
    Equiv.Perm (NormLog.Fiber v) where
  toFun σ := ⟨move hE δ.val σ.val, (move_decomp hE _ _).trans σ.property⟩
  invFun σ := ⟨move hE (δ⁻¹).val σ.val, (move_decomp hE _ _).trans σ.property⟩
  left_inv σ := by
    refine Subtype.ext ?_
    change move hE δ.val⁻¹ (move hE δ.val σ.val) = σ.val
    rw [← move_mul, inv_mul_cancel]
    rfl
  right_inv σ := by
    refine Subtype.ext ?_
    change move hE δ.val (move hE δ.val⁻¹ σ.val) = σ.val
    rw [← move_mul, mul_inv_cancel]
    rfl

variable [NumberField E] [Normal ℚ E]

lemma fiber_average {K : Type} [Field K] [CharZero K]
    (f : (F →+* ℂ_[p]) → K) (σ : F →+* ℂ_[p]) :
    ∑ δ : decomp E, f (move hE δ.val σ) =
      Fintype.card (decomp E) * ((∑ τ : NormLog.Fiber (PPlace.ofHom p σ), f τ.val) /
        ((PPlace.ofHom p σ).val.deg : K)) := by
  let v := PPlace.ofHom p σ
  let S (τ : F →+* ℂ_[p]) := ∑ δ : decomp E, f (move hE δ.val τ)
  have hc (τ : NormLog.Fiber v) : S τ.val = S σ := by
    obtain ⟨ε,hε⟩ := transitive hE τ.property.symm
    rw [← hε]
    refine (Finset.sum_congr rfl fun δ _ => congrArg f
      (move_mul hE δ.val ε.val σ).symm).trans ?_
    exact Equiv.sum_comp (Equiv.mulRight ε) (fun δ => f (move hE δ.val σ))
  have hs : (v.val.deg : K) * S σ =
      Fintype.card (decomp E) * (∑ τ : NormLog.Fiber v, f τ.val) := by
    calc
      _ = ∑ τ : NormLog.Fiber v, S τ.val := by
        rw [← v.card_fiber ℂ_[p], Nat.card_eq_fintype_card]
        simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NormLog.Fiber]
      _ = ∑ _ : decomp E, (∑ τ : NormLog.Fiber v, f τ.val) := by
        unfold S
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun δ _ => ?_
        exact Equiv.sum_comp (permuteFiber hE δ v) (fun τ => f τ.val)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change S σ = _ * ((∑ τ : NormLog.Fiber v, f τ.val) / (v.val.deg : K))
  rw [← mul_div_assoc, eq_div_iff (Nat.cast_ne_zero.mpr v.val.deg_pos.ne'), mul_comm]
  exact hs

omit [Normal ℚ E] in
private lemma conjugate (g : E ≃ₐ[ℚ] E) :
    ∃ f : ℂ_[p] →ₗ[ℚ] ℂ_[p], ∀ x : E, x ≠ 0 →
      f (log (x : ℂ_[p])) = log (g x : ℂ_[p]) := by
  obtain ⟨φ,hφ⟩ := specialize_field Specialization.assembled E.val.toRingHom
    (fun x => log (g x : ℂ_[p]))
    (fun x y hx hy => by
      rw [map_mul, IntermediateField.coe_mul, log_mul]
      · exact_mod_cast (map_ne_zero g).mpr hx
      · exact_mod_cast (map_ne_zero g).mpr hy)
    (by simp [log_p])
  let t : (logRing p ℚ).toSubmodule →ₗ[ℚ] ℂ_[p] := φ.toLinearMap
  obtain ⟨f,hf⟩ := t.exists_extend
  refine ⟨f, fun x hx => ?_⟩
  let z := logElt _ (NormLog.alg E.val.toRingHom x)
  exact (LinearMap.congr_fun hf z).trans (hφ _ hx _)

/-- The same linear map works for every embedding and every element. -/
lemma averaged (g : E ≃ₐ[ℚ] E) :
    ∃ f : ℂ_[p] →ₗ[ℚ] ℂ_[p], ∀ {F : Type} [Field F] [NumberField F]
      (hE : normalClosure ℚ F ℂ_[p] ≤ E) (x : F), x ≠ 0 → ∀ σ : F →+* ℂ_[p],
      f (log (σ x)) =
        entry x (PPlace.ofHom p (move hE g σ)) /
          ((PPlace.ofHom p (move hE g σ)).val.deg : ℂ_[p]) := by
  choose L hL using fun δ : decomp E => conjugate (δ.val * g)
  let d : ℂ_[p] := Fintype.card (decomp E)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine ⟨d⁻¹ • ∑ δ, L δ, ?_⟩
  intro F _ _ hE x hx σ
  rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  apply mul_left_cancel₀ hd
  rw [mul_inv_cancel_left₀ hd]
  rw [entry_fiber]
  refine Eq.trans ?_ (fiber_average hE (fun τ => log (τ x)) (move hE g σ))
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← move_mul]
  exact hL δ (up hE σ x) ((map_ne_zero _).mpr hx)

end TruthMines.RegulatorFields.Envelope
