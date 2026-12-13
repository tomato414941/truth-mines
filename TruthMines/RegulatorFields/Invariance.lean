module

public import TruthMines.RegulatorFields.Single
public import TruthMines.RegulatorFields.Products

/-!
# Invariance under changes of all auxiliary choices

For one fixed number field, two unrelated systems of deletions, orderings
and principalizing exponents give identical fields, both for the ratios
and for the cofactors themselves. The exponents need not be multiples of
one another.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Deletion

open Core.NumberTheory.Transcendence.PadicLogarithms NumberField IntermediateField
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fact p.Prime] in
/-- Every pair of deletions admits an ordering and principalizing powers. -/
theorem admissible (r s : PrimeAbove F p) :
    ∃ (d : Deletion F p {v // v ≠ r}) (n : {v // v ≠ r} → ℕ),
      d.r = r ∧ d.s = s ∧ (∀ j, 0 < n j) ∧ (d.generators n).Nonempty := by
  let e : {v // v ≠ r} ≃ {v // v ≠ s} :=
    (Equiv.swap r s).subtypeEquiv (fun v => by
      change v ≠ r ↔ Equiv.swap r s v ≠ s
      have h : Equiv.swap r s v ≠ Equiv.swap r s r ↔ v ≠ r := (Equiv.swap r s).injective.ne_iff
      simpa only [Equiv.swap_apply_left] using h.symm)
  let d : Deletion F p {v // v ≠ r} := ⟨r,s,Equiv.refl _,e⟩
  obtain ⟨n,hn,ha⟩ := d.exists_powers
  exact ⟨d,n,rfl,rfl,hn,ha⟩

variable (d : Deletion F p I) {n : I → ℕ} (hn : ∀ j, 0 < n j)
  (ha : (d.generators n).Nonempty)

/-- The system with these explicit prime ideals and exponents. -/
def system : System p := { F := F, I := I, d := d, n := n, pos := hn, principal := ha }

include hn ha in
theorem invariance (e : Deletion F p J) {m : J → ℕ}
    (hm : ∀ j, 0 < m j) (hb : (e.generators m).Nonempty) :
    d.ratios n = e.ratios m ∧ d.field n = e.field m := by
  let t (i : Bool) := if i then e.system hm hb else d.system hn ha
  obtain ⟨E,hF,hN,hE⟩ := System.common_envelope t
  obtain ⟨C,hC⟩ := System.presentation t hE
  have hr : (t false).ratios = (t true).ratios := by
    refine eq_of_forall_ge_iff fun L => ?_
    rw [hC.ratios, hC.ratios]
    rfl
  change _ ∧ (t false).field = (t true).field
  refine ⟨hr,eq_of_forall_ge_iff fun L => ?_⟩
  rw [hC.field, hC.field, hr]
  rfl

variable [Nonempty I]

include hn in
theorem rational {a : I → 𝓞 F} (h : a ∈ d.generators n) :
    ∃ χ : ℂ_[p] →ₗ[ℚ] ℂ_[p], ∀ {ι : Type} (b : Module.Basis ι ℚ (unitLogs F p)),
      let t := fun j : Option ι => j.elim (d.value a) (fun i => χ (b i))
      AlgebraicIndependent (cpAlg p) t ∧ d.field n = adjoin (cpAlg p) (Set.range t) := by
  let s := d.system hn ⟨a,h⟩
  have : Nonempty s.I := ‹Nonempty I›
  exact s.single_rational (a := a) h

include hn ha in
theorem trdeg : Algebra.trdeg (cpAlg p) (d.field n) = Module.rank ℚ (unitLogs F p) + 1 := by
  let s := d.system hn ha
  have : Nonempty s.I := ‹Nonempty I›
  exact s.single_trdeg

end TruthMines.RegulatorFields.Deletion
