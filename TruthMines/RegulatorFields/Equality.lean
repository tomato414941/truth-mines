module

public import TruthMines.RegulatorFields.Pair

/-!
# Equality detects the reduced trace itself

Two equal cyclic lattices have generators differing at most by
sign. The trace at the identity is the number of primes minus one,
and a field with only one prime has identically zero reduced trace.
This rules out a sign ambiguity, including all degenerate cases.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Envelope
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} (hE : normalClosure ℚ F ℂ_[p] ≤ E)

lemma trace_identity :
    primeTrace hE 1 = (Fintype.card (PPlace F p) : ℚ) - 1 := by
  have hd (v : PPlace F p) : primeMatrix hE 1 v v = 1 := by
    change (∑ σ : NormLog.Fiber v, if PPlace.ofHom p σ.val = v then
      (v.val.deg : ℚ)⁻¹ else 0) = 1
    rw [Finset.sum_ite_of_true (fun σ _ => σ.property), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      show Nat.card (NormLog.Fiber v) = v.val.deg from v.card_fiber ℂ_[p],
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr v.val.deg_pos.ne')]
  simp only [primeTrace, Matrix.trace, Matrix.diag_apply, hd, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

lemma trace_nonneg : 0 ≤ primeTrace hE 1 := by
  rw [trace_identity]
  exact sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := PPlace F p))

lemma trace_pos (hn : primeTrace hE ≠ 0) : 0 < primeTrace hE 1 := by
  cases subsingleton_or_nontrivial (PPlace F p) with
  | inl h =>
    apply False.elim
    apply hn
    funext g
    let w : PPlace F p := Classical.arbitrary _
    have hs := sum_primeMatrix hE g w
    rw [Fintype.sum_eq_single w (fun v hv => (hv (h.elim v w)).elim)] at hs
    rw [primeTrace, Matrix.trace, Fintype.sum_eq_single w (fun v hv => (hv (h.elim v w)).elim),
      Matrix.diag_apply, hs, sub_self]
    rfl
  | inr h =>
    rw [trace_identity]
    exact sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := PPlace F p))

namespace System

variable (s t : System p) [NumberField E] [Normal ℚ E]
  (hs : normalClosure ℚ s.F ℂ_[p] ≤ E) (ht : normalClosure ℚ t.F ℂ_[p] ≤ E)

theorem field_eq_iff :
    s.field = t.field ↔ primeTrace hs = primeTrace ht := by
  rw [le_antisymm_iff, s.field_le t hs ht, t.field_le s ht hs]
  refine ⟨fun ⟨⟨m,hm⟩,⟨n,hn⟩⟩ => ?_, fun h => ?_⟩
  · by_cases hz : primeTrace hs = 0
    · simpa only [hz, smul_zero] using hn
    have hu : m * n = 1 := by
      apply smul_left_injective ℤ hz
      change (m*n) • primeTrace hs = (1 : ℤ) • primeTrace hs
      rw [mul_smul, hn, hm, one_smul]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hu with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hm.symm.trans (one_smul _ _)
    · rw [neg_smul, one_smul] at hm
      have hp := trace_pos hs hz
      rw [← hm, Pi.neg_apply] at hp
      exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (trace_nonneg ht))) hp)
  · exact ⟨⟨1,(one_smul _ _).trans h.symm⟩,⟨1,(one_smul _ _).trans h⟩⟩

end System
end TruthMines.RegulatorFields
