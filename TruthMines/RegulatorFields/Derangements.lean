module

public import TruthMines.RegulatorFields.FixedCount
public import TruthMines.RegulatorFields.Equality

/-!
# Rigidity at a split prime

A transitive action with more than one point has a derangement.
At a split prime the reduced trace therefore has minimum exactly
minus one. Two nonzero proportional traces must coincide.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open IntermediateField Envelope
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
  (hE : normalClosure ℚ F ℂ_[p] ≤ E)

lemma sum_fixedCount :
    (∑ g, fixedCount hE g) = Fintype.card (E ≃ₐ[ℚ] E) := by
  let n : ℚ := Fintype.card (F →+* ℂ_[p])
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hc (σ : F →+* ℂ_[p]) :
      n * (transporters hE σ σ).card = Fintype.card (E ≃ₐ[ℚ] E) := by
    calc
      _ = ∑ τ : F →+* ℂ_[p], ((transporters hE σ τ).card : ℚ) := by
        simp only [card_transporters hE σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
      _ = ∑ _g : E ≃ₐ[ℚ] E, (1 : ℚ) := by
        rw [← Finset.sum_fiberwise Finset.univ (fun g => move hE g σ) (fun _ => (1 : ℚ))]
        simp only [transporters, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = _ := by simp
  unfold fixedCount
  rw [Finset.sum_comm]
  apply mul_left_cancel₀ hn
  rw [Finset.mul_sum]
  calc
    _ = ∑ _σ : F →+* ℂ_[p], (Fintype.card (E ≃ₐ[ℚ] E) : ℚ) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_boole]
      exact hc σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma derangement (h : 1 < fixedCount hE 1) : ∃ g, fixedCount hE g = 0 := by
  by_contra! hn
  have he (g) : 1 ≤ fixedCount hE g := by
    have hg := hn g
    rw [fixedCount, Finset.sum_boole] at hg ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hg)
  have hl := Finset.sum_lt_sum (s := Finset.univ) (fun g _ => he g)
    ⟨1,Finset.mem_univ _,h⟩
  rw [sum_fixedCount, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hl
  exact lt_irrefl _ hl

lemma trace_min (hs : decomp E = ⊥) (hn : primeTrace hE ≠ 0) :
    (∀ g, -1 ≤ primeTrace hE g) ∧ ∃ g, primeTrace hE g = -1 := by
  constructor
  · intro g
    have h : 0 ≤ fixedCount hE g := by rw [fixedCount, Finset.sum_boole]; exact Nat.cast_nonneg _
    rw [← trace_split hE hs] at h
    exact neg_le_iff_add_nonneg.mpr h
  · obtain ⟨g,hg⟩ := derangement hE (by
      rw [← trace_split hE hs]
      exact lt_add_of_pos_left _ (trace_pos hE hn))
    rw [← trace_split hE hs] at hg
    exact ⟨g,eq_neg_of_add_eq_zero_left hg⟩

lemma trace_proportional {F' : Type} [Field F'] [NumberField F']
    (hE' : normalClosure ℚ F' ℂ_[p] ≤ E) (hs : decomp E = ⊥)
    (hn : primeTrace hE ≠ 0) {m : ℚ} (hm : m • primeTrace hE' = primeTrace hE) :
    primeTrace hE = primeTrace hE' := by
  have hn' : primeTrace hE' ≠ 0 := fun h =>
    hn (hm.symm.trans (by rw [h,smul_zero]))
  have he (g) : primeTrace hE g = m * primeTrace hE' g := congrFun hm.symm g
  have hp : 0 < m := by
    have h := trace_pos hE hn
    rw [he] at h
    exact pos_of_mul_pos_left h (trace_nonneg hE')
  obtain ⟨ha,g,hg⟩ := trace_min hE hs hn
  obtain ⟨hb,h,hh⟩ := trace_min hE' hs hn'
  have hm₁ : m ≤ 1 := by
    have ht := ha h
    rw [he, hh, mul_neg_one] at ht
    exact neg_le_neg_iff.mp ht
  have hm₂ : 1 ≤ m := by
    have ht := mul_le_mul_of_nonneg_left (hb g) hp.le
    rw [← he, hg, mul_neg_one] at ht
    exact neg_le_neg_iff.mp ht
  rwa [le_antisymm hm₁ hm₂, one_smul, eq_comm] at hm

end TruthMines.RegulatorFields
