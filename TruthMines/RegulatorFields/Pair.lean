module

public import TruthMines.RegulatorFields.AlgebraicContainment

/-!
# Comparing individual fields of cofactors

For two number fields in a common normal envelope the two containment
criteria reduce to proportionality with an integer and a rational
factor, respectively.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.System

open IntermediateField
open scoped Classical

variable {p : ℕ} [Fact p.Prime] (s t : System p)
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
  (hs : normalClosure ℚ s.F ℂ_[p] ≤ E) (ht : normalClosure ℚ t.F ℂ_[p] ≤ E)

theorem field_le :
    s.field ≤ t.field ↔ ∃ m : ℤ, m • primeTrace ht = primeTrace hs := by
  let d (i : Bool) := if i then t else s
  have he : ∀ i, normalClosure ℚ (d i).F ℂ_[p] ≤ E := by
    rintro (_|_)
    · exact hs
    · exact ht
  have h := compositum_le d he (fun _ : Unit => false) (fun _ : Unit => true)
  change (⨆ _ : Unit, s.field) ≤ (⨆ _ : Unit, t.field) ↔
    Submodule.span ℤ (Set.range fun _ : Unit => primeTrace hs) ≤
      Submodule.span ℤ (Set.range fun _ : Unit => primeTrace ht) at h
  rw [Set.range_const, Set.range_const, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton, iSup_const, iSup_const] at h
  exact h

theorem field_algebraic :
    (∀ x ∈ s.field, IsAlgebraic t.field x) ↔ ∃ m : ℚ, m • primeTrace ht = primeTrace hs := by
  let d (i : Bool) := if i then t else s
  have he : ∀ i, normalClosure ℚ (d i).F ℂ_[p] ≤ E := by
    rintro (_|_)
    · exact hs
    · exact ht
  have h := compositum_algebraic d he (fun _ : Unit => false) (fun _ : Unit => true)
  change (∀ x ∈ (⨆ _ : Unit, s.field), IsAlgebraic (⨆ _ : Unit, t.field : IntermediateField _ _) x) ↔
    Submodule.span ℚ (Set.range fun _ : Unit => primeTrace hs) ≤
      Submodule.span ℚ (Set.range fun _ : Unit => primeTrace ht) at h
  rw [Set.range_const, Set.range_const, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton, iSup_const, iSup_const] at h
  exact h

end TruthMines.RegulatorFields.System
