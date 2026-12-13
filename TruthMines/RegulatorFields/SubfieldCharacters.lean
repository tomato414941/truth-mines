module

public import TruthMines.RegulatorFields.Gassmann

/-!
# Character and trace for a normal fixed field

For a normal subgroup the permutation character is constant on that
subgroup and vanishes elsewhere. A candidate of the same form with
mean one determines both the degree and the character. If the subgroup
contains the decomposition group this also determines the prime trace.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Envelope

open Core.NumberTheory.Arith NumberField IntermediateField
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : IntermediateField ℚ ℂ_[p]} [NumberField E]

private lemma range_in {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    [Normal ℚ K] (i f : K →ₐ[ℚ] L) (x : K) : ∃ y, i y = f x := by
  let : Algebra K L := i.toAlgebra
  let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun t => (i.commutes t).symm
  exact ⟨f.restrictNormal K x,f.restrictNormal_commutes K x⟩

omit [NumberField E] in
lemma contains (F : IntermediateField ℚ E) [Normal ℚ F] : normalClosure ℚ F ℂ_[p] ≤ E := by
  rw [normalClosure_le_iff]
  rintro f _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := range_in (E.val.comp F.val) f x
  exact (show (E.val.comp F.val) y ∈ E from y.val.property) |> fun h => hy ▸ h

lemma fixed_iff (F : IntermediateField ℚ E) [Normal ℚ F]
    (hF : normalClosure ℚ F ℂ_[p] ≤ E) (g : E ≃ₐ[ℚ] E) (σ : F →+* ℂ_[p]) :
    move hF g σ = σ ↔ g ∈ fixingSubgroup F := by
  have he := (up hF σ).toRatAlgHom.fieldRange_of_normal
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    obtain ⟨y,rfl⟩ := (show x ∈ (up hF σ).toRatAlgHom.fieldRange from (le_of_eq he.symm) hx)
    exact Subtype.ext (DFunLike.congr_fun h y)
  · intro h
    apply RingHom.ext
    intro x
    have hm : up hF σ x ∈ F := by
      exact (le_of_eq he) (show up hF σ x ∈ (up hF σ).toRatAlgHom.fieldRange from ⟨x,rfl⟩)
    exact congrArg (fun z : E => (z : ℂ_[p])) (h _ hm)

variable [IsGalois ℚ E] (H : Subgroup (E ≃ₐ[ℚ] E)) [H.Normal]

lemma fixed_indicator (g : E ≃ₐ[ℚ] E) :
    fixedCount (contains (fixedField H)) g =
      if g ∈ H then (Module.finrank ℚ (fixedField H) : ℚ) else 0 := by
  simp only [fixedCount, fixed_iff, fixingSubgroup_fixedField, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  split <;> simp

lemma identify {w : (E ≃ₐ[ℚ] E) → ℚ} {m : ℕ} (hD : decomp E ≤ H)
    (hw : ∀ g, w g + 1 = if g ∈ H then (m : ℚ) else 0) (hs : ∑ g, w g = 0) :
    Module.finrank ℚ (fixedField H) = m ∧ primeTrace (contains (fixedField H)) = w := by
  let F := fixedField H
  let hF := contains F
  have hm : Module.finrank ℚ F = m := by
    have hc (g) : (m : ℚ) * fixedCount hF g = (Module.finrank ℚ F : ℚ) * (w g + 1) := by
      rw [hw, fixed_indicator H]
      split
      · exact mul_comm _ _
      · simp
    have he := congrArg (fun f : (E ≃ₐ[ℚ] E) → ℚ => ∑ g, f g) (funext hc)
    simp only [← Finset.mul_sum, sum_fixedCount, Finset.sum_add_distrib, hs, zero_add,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at he
    have hn : (Fintype.card (E ≃ₐ[ℚ] E) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    exact_mod_cast (mul_right_cancel₀ hn he).symm
  refine ⟨hm,funext fun g => ?_⟩
  have he (δ : decomp E) : fixedCount hF (δ.val * g) = w g + 1 := by
    rw [fixed_indicator, H.mul_mem_cancel_left (hD δ.property),hw,hm]
  apply add_right_cancel (b := (1 : ℚ))
  rw [trace_average]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    inv_mul_cancel_left₀ (show (Fintype.card (decomp E) : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end TruthMines.RegulatorFields.Envelope
