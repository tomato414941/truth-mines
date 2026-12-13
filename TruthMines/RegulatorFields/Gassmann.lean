module

public import TruthMines.RegulatorFields.Derangements
public import TruthMines.RegulatorFields.Detection

/-!
# Recognizing arithmetic equivalence at a split prime

Use the Gassmann criterion, equality of the permutation characters
on embeddings into a common normal envelope. It gives equal fields
of all cofactors at every prime. At a single completely split prime
one cofactor of a nontrivial field, tested for algebraicity over the
other variation field, suffices to recover the full character.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Transcendence.PadicLogarithms NumberField IntermediateField Envelope
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]

omit [NumberField E] [Normal ℚ E] in
lemma fixed_identity (hE : normalClosure ℚ F ℂ_[p] ≤ E) :
    fixedCount hE 1 = Module.finrank ℚ F := by
  have he (σ : F →+* ℂ_[p]) : move hE 1 σ = σ := rfl
  simp only [fixedCount, he, ite_true, Finset.sum_const, Finset.card_univ,
    Embeddings.card, nsmul_eq_mul, mul_one]

namespace System

variable (s t : System p)
  (hs : normalClosure ℚ s.F ℂ_[p] ≤ E) (ht : normalClosure ℚ t.F ℂ_[p] ≤ E)

theorem gassmann (he : fixedCount hs = fixedCount ht) : s.field = t.field := by
  rw [s.field_eq_iff t hs ht]
  funext g
  apply add_right_cancel (b := (1 : ℚ))
  rw [trace_average, trace_average, he]

theorem split_eq (hp : decomp E = ⊥) :
    s.field = t.field ↔ fixedCount hs = fixedCount ht := by
  refine ⟨fun h => ?_, s.gassmann t hs ht⟩
  funext g
  rw [← trace_split hs hp, ← trace_split ht hp, (s.field_eq_iff t hs ht).mp h]

theorem split_recognition (hp : decomp E = ⊥) (hn : 1 < Module.finrank ℚ s.F)
    {x : s.I → 𝓞 s.F} (hx : x ∈ s.d.generators s.n) :
    IsAlgebraic t.field (s.d.value x) ↔ fixedCount hs = fixedCount ht := by
  let d (i : Bool) := if i then t else s
  have hv := value_algebraic_iff d false (fun _ : Unit => true) (x := x) hx
  change (let L := ⨆ _ : Unit, t.field
          IsAlgebraic L (s.d.value x) ↔ ∀ z ∈ s.field, IsAlgebraic L z) at hv
  rw [iSup_const] at hv
  dsimp only at hv
  rw [hv, s.field_algebraic t hs ht, ← s.split_eq t hs ht hp, s.field_eq_iff t hs ht]
  have hw : primeTrace hs ≠ 0 := by
    intro hz
    have hc := trace_split hs hp 1
    rw [hz, Pi.zero_apply, zero_add, fixed_identity] at hc
    exact (ne_of_lt (by exact_mod_cast hn : (1 : ℚ) < Module.finrank ℚ s.F)) hc
  exact ⟨fun ⟨_,hm⟩ => trace_proportional hs ht hp hw hm,fun h => ⟨1,(one_smul _ _).trans h.symm⟩⟩

end System
end TruthMines.RegulatorFields
