module

public import TruthMines.MahlerPeriods.Transfer

/-!
# Simultaneous approximation and closure under ring operations

Different values can use unrelated rational coordinate sequences and
different degree bounds. For a finite collection we concatenate the
lists of coordinates and take the largest of the bounds.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence

/-- A number admits bounded-degree approximations in a finite system of
rational coordinates of at most exponential height. -/
def Representable (a : ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ), (∀ i, Controlled (x i)) ∧
    ∃ k, Approximates x k a

variable {a b : ℂ} {I : Type} [Fintype I] {y : I → ℂ}

theorem Representable.algebraic (a : qbar) : Representable a :=
  ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, 0, Approximates.algebraic _ a⟩

private theorem combine (ha : Representable a) (hb : Representable b) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ), (∀ i, Controlled (x i)) ∧
      ∃ k l, Approximates x k a ∧ Approximates x l b := by
  obtain ⟨ι, _, x, hx, k, hk⟩ := ha
  obtain ⟨κ, _, z, hz, l, hl⟩ := hb
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim x z, ?_, k, l, hk.mono ?_ le_rfl, hl.mono ?_ le_rfl⟩
  · rintro (i | j)
    · exact hx i
    · exact hz j
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inr i, rfl⟩

theorem Representable.add (ha : Representable a) (hb : Representable b) :
    Representable (a + b) := by
  obtain ⟨ι, fi, x, hx, k, l, hk, hl⟩ := combine ha hb
  exact ⟨ι, fi, x, hx, max k l, hk.add hl⟩

theorem Representable.mul (ha : Representable a) (hb : Representable b) :
    Representable (a * b) := by
  obtain ⟨ι, fi, x, hx, k, l, hk, hl⟩ := combine ha hb
  exact ⟨ι, fi, x, hx, k + l, hk.mul hl⟩

/-- All numbers obtainable by these approximations form an algebra. -/
def represented : Subalgebra qbar ℂ where
  carrier := {a | Representable a}
  add_mem' := fun ha hb => Representable.add ha hb
  mul_mem' := fun ha hb => Representable.mul ha hb
  algebraMap_mem' := Representable.algebraic
  zero_mem' := Representable.algebraic 0
  one_mem' := Representable.algebraic 1

theorem independent_of_representable (h : ∀ i, Representable (y i))
    (hy : LinearIndependent qbar y) : LinearIndependent Curves.periodField y := by
  unfold Representable at h
  choose ι fi x hx k ha using h
  let _ : ∀ i, Fintype (ι i) := fi
  apply independent_of_approximates (x := fun p : Σ i, ι i => x p.1 p.2)
    (d := Finset.univ.sup k) (fun p => hx p.1 p.2) _ hy
  intro i
  apply (ha i).mono _ (Finset.le_sup (Finset.mem_univ _))
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨i, j⟩, rfl⟩

end TruthMines.MahlerPeriods
