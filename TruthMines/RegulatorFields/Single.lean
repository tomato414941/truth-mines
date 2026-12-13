module

public import TruthMines.RegulatorFields.Joint
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# One number field, with any cofactor as the first parameter

If at least two primes lie over p the lattice of one system has rank
one. Its normalized determinant can be replaced by any one of the
actual cofactors, keeping the same coordinates on the ratio field.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Matrix Cardinal
open scoped Classical

lemma Pencil.weight_ne {k K A G : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
    {I U : A → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [Fintype G]
    (S : Pencil k K A G I U) (a : A) [Nonempty (I a)] : S.weight a ≠ 0 := by
  intro h
  have he : (S.R a).trace = 0 := by rw [← S.encode_weight, h, map_zero]
  have hc : S.ν (S.R a).trace = ((S.R a).map S.ν).trace := by
    simp only [trace, diag_apply, Matrix.map_apply, map_sum]
  rw [he, map_zero, show (S.R a).map S.ν = 1 from S.center a, trace_one] at hc
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne' hc.symm

variable {p : ℕ} [Fact p.Prime]

namespace Data

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I] (D : Data F p I)

omit [DecidableEq I] in
instance finite_unitSpace : Module.Finite ℚ D.unitSpace := by
  obtain ⟨S,hS,hs⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG (𝓞 F)ˣ)
  let f (z : (𝓞 F)ˣ × I) := D.units z.1 z.2
  let T := f '' (S ×ˢ Set.univ)
  rw [Module.Finite.iff_fg, Submodule.fg_def]
  refine ⟨T, (hs.prod (Set.finite_univ (α := I))).image f, le_antisymm ?_ ?_⟩
  · exact Submodule.span_mono (Set.image_subset_range _ _)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨u,i⟩,rfl⟩
    change D.units u i ∈ Submodule.span ℚ T
    have hu : u ∈ Submonoid.closure S := by rw [hS]; trivial
    induction hu using Submonoid.closure_induction with
    | mem u hu => exact Submodule.subset_span ⟨(u,i),⟨hu,Set.mem_univ _⟩,rfl⟩
    | one => rw [D.units_one]; exact Submodule.zero_mem _
    | mul u v _ _ hu hv =>
      rw [units, unitVal_mul, entry_mul (unitVal_ne u) (unitVal_ne v)]
      exact Submodule.add_mem _ hu hv

end Data

namespace System

variable (s : System p) [Nonempty s.I]

theorem single_trdeg :
    Algebra.trdeg (cpAlg p) s.field = Module.rank ℚ (unitLogs s.F p) + 1 := by
  let d := fun _ : Unit => s
  obtain ⟨E,hF,hN,hE⟩ := common_envelope d
  obtain ⟨X⟩ := realization E
  let S := pencil d hE X
  have hi : LinearIndependent ℤ (fun a => primeTrace (hE a)) := by
    apply linearIndependent_unique_iff.mpr
    rw [← pencil_weight d hE X]
    exact S.weight_ne ()
  have hr : Module.rank ℤ (lattice d hE) = 1 := by
    rw [lattice, rank_span hi]
    simp
  have hf : (⨆ a, (d a).field) = s.field :=
    le_antisymm (iSup_le fun _ => le_rfl) (le_iSup (fun a => (d a).field) ())
  have hu : space d = unitLogs s.F p :=
    le_antisymm (iSup_le fun _ => le_rfl) (le_iSup (fun a => unitLogs (d a).F p) ())
  have he := trdeg d hE
  rwa [hf, hr, hu, add_comm] at he

theorem single_rational {a : s.I → 𝓞 s.F} (ha : a ∈ s.d.generators s.n) :
    ∃ χ : ℂ_[p] →ₗ[ℚ] ℂ_[p], ∀ {ι : Type} (b : Module.Basis ι ℚ (unitLogs s.F p)),
      let t := fun j : Option ι => j.elim (s.d.value a) (fun i => χ (b i))
      AlgebraicIndependent (cpAlg p) t ∧ s.field = adjoin (cpAlg p) (Set.range t) := by
  let d := fun _ : Unit => s
  obtain ⟨E,hF,hN,hE⟩ := common_envelope d
  obtain ⟨C,hC⟩ := presentation d hE
  refine ⟨C.χ, fun {ι} b => ?_⟩
  let t := fun j : Option ι => j.elim (s.d.value a) (fun i => C.χ (b i))
  let D := s.d.data s.pos ha
  have hd : s.field = D.field := s.d.field_eq s.pos ha
  have hv : s.d.value a = D.base.det := s.d.value_eq s.pos ha
  have he : s.field = adjoin (cpAlg p) (Set.range t) := by
    refine eq_of_forall_ge_iff fun L => ?_
    have hr : D.ratios ≤ L ↔ ∀ x ∈ unitLogs s.F p, C.χ x ∈ L := by
      rw [show D.ratios = s.ratios from (s.d.ratios_eq s.pos ha).symm]
      exact hC.ratios () L
    have hu := C.chi_span (Set.range ((unitLogs s.F p).subtype ∘ b)) L
    rw [Parameters.span_basis b] at hu
    rw [hd, D.field_le_iff, ← D.ratios_le_iff, ← hv, hr, hu, adjoin_le_iff,
      Set.range_subset_iff]
    refine ⟨fun h j => ?_, fun h => ⟨h none,?_⟩⟩
    · cases j with
      | none => exact h.1
      | some i => exact h.2 _ (Set.mem_range_self i)
    · rintro _ ⟨i,rfl⟩
      exact h (some i)
  have : Module.Finite ℚ (unitLogs s.F p) := by rw [← s.data.unitSpace_eq]; infer_instance
  have : Finite ι := b.linearIndependent.finite
  change AlgebraicIndependent (cpAlg p) t ∧ _
  refine ⟨ai_of_le_trdeg ?_,he⟩
  have hr : #ι = Module.rank ℚ (unitLogs s.F p) := by simpa using b.mk_eq_rank
  rw [← he, mk_option, hr, s.single_trdeg]

end System
end TruthMines.RegulatorFields
