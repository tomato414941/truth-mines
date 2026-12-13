module

public import TruthMines.RegulatorFields.PrimeCofactors
public import TruthMines.RegulatorFields.PrimeTrace
public import TruthMines.RegulatorFields.LogDerivations
public import TruthMines.RegulatorFields.Parameters

/-!
# Cofactor systems in a common normal envelope

Each member specifies a number field, two deletions and a positive
principalizing exponent at each retained prime. The field of values
includes every possible choice of generators of these powers.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Matrix Envelope
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A : Type}

/-- A family of cofactors at fixed exponents, with the underlying number
field and index type included so that different fields can occur together. -/
structure System (p : ℕ) [Fact p.Prime] where
  F : Type
  [fieldF : Field F]
  [numberFieldF : NumberField F]
  I : Type
  [finiteI : Fintype I]
  [decI : DecidableEq I]
  d : Deletion F p I
  n : I → ℕ
  pos : ∀ j, 0 < n j
  principal : (d.generators n).Nonempty

namespace System

attribute [instance] fieldF numberFieldF finiteI decI

variable (s : System p)

def data : Data s.F p s.I := s.d.data s.pos s.principal.choose_spec

def field := s.d.field s.n

def ratios := s.d.ratios s.n

lemma field_eq : s.field = s.data.field := s.d.field_eq s.pos s.principal.choose_spec

lemma ratios_eq : s.ratios = s.data.ratios := s.d.ratios_eq s.pos s.principal.choose_spec

variable (d : A → System p)

/-- A finite family always admits a single finite normal envelope in
the completed algebraic closure, including when some fields repeat. -/
lemma common_envelope [Finite A] :
    ∃ E : IntermediateField ℚ ℂ_[p], NumberField E ∧ Normal ℚ E ∧
      ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E := by
  let L (a : A) := normalClosure ℚ (d a).F ℂ_[p]
  have hL (a) : Normal ℚ (L a) := by
    have hc : IsNormalClosure ℚ (d a).F (L a) :=
      Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun x => IsAlgClosed.splits _)
    exact hc.normal
  have hf (a) : FiniteDimensional ℚ (L a) := by unfold L; infer_instance
  have : FiniteDimensional ℚ (⨆ a, L a : IntermediateField ℚ ℂ_[p]) :=
    finiteDimensional_iSup_of_finite
  exact ⟨⨆ a, L a, NumberField.of_module_finite ℚ _, inferInstance, fun a => le_iSup L a⟩

variable {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
  (hE : ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E) (X : Realization E)

def pencil : Pencil (cpAlg p) ℂ_[p] A (E ≃ₐ[ℚ] E) (fun a => (d a).I)
    (fun a => (𝓞 (d a).F)ˣ) where
  T a := (d a).data.transfer (hE a)
  c := coefficient
  f := X.f
  b a := (d a).data.units
  ν := X.ν
  det_ne a := ((d a).data.based_common (hE a) X).ne_zero
  col_compat a j := (((d a).data.good_common (hE a) X).1 j).1
  aux_compat a u := ((d a).data.good_units (hE a) X u).1
  center a := ((d a).data.good_common (hE a) X).2
  vanish a := ((d a).data.centered_base X.center).1
  extend w := by
    obtain ⟨D,hD⟩ := derivation_on_logs w
    refine ⟨D, fun a => Matrix.ext fun i j => ?_, fun a u => funext fun i => ?_⟩
    · exact hD _ ((((d a).data.good_common (hE a) X).1 j).2 i)
    · exact hD _ (((d a).data.good_units (hE a) X u).2 i)

lemma pencil_weight (a : A) : (pencil d hE X).weight a = primeTrace (hE a) :=
  funext fun g => (d a).data.trace_transfer (hE a) g

lemma pencil_space : (pencil d hE X).space = ⨆ a, unitLogs (d a).F p :=
  iSup_congr fun a => (d a).data.unitSpace_eq

end System
end TruthMines.RegulatorFields
