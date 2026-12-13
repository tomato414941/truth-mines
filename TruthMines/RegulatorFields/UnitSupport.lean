module

public import TruthMines.RegulatorFields.Presentation
public import TruthMines.RegulatorFields.UnitTest
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The prime trace controls the scalar unit space

If the prime trace of a field belongs to the rational span of other
prime traces, its scalar local norm logs belong to the sum of their
scalar unit spaces. A separating functional on logarithms would give
a Gram test vanishing on the span but nonzero at the original trace.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.System

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Envelope
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A B : Type} (d : A → System p)
  {E : IntermediateField ℚ ℂ_[p]} (hE : ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E)

def traceSpace : Submodule ℚ ((E ≃ₐ[ℚ] E) → ℚ) :=
  Submodule.span ℚ (Set.range fun i => primeTrace (hE i))

lemma lattice_le_traceSpace : lattice d hE ≤ (traceSpace d hE).restrictScalars ℤ :=
  Submodule.span_le.mpr fun _ h => Submodule.subset_span h

variable [NumberField E] [Normal ℚ E]

theorem unit_support {F : Type} [Field F] [NumberField F]
    (hF : normalClosure ℚ F ℂ_[p] ≤ E) (hw : primeTrace hF ∈ traceSpace d hE) :
    unitLogs F p ≤ space d := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨u,v⟩,rfl⟩
  obtain ⟨w,rfl⟩ := (primeAboveEquiv F p).surjective v
  change primeLog (unitVal u) _ ∈ space d
  rw [primeLog_eq, ← Submodule.Quotient.mk_eq_zero (space d)]
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  let f := l.comp (space d).mkQ
  have hf : space d ≤ LinearMap.ker f := by
    intro z hz
    rw [LinearMap.mem_ker, show f z = _ from LinearMap.comp_apply l (space d).mkQ z,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hz, map_zero]
  let σ : F →+* ℂ_[p] := Classical.arbitrary _
  let t := f ∘ orbitLog (liftUnit hF σ u)
  have he : traceSpace d hE ≤ LinearMap.ker (energy t) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact vanishes (hE i) f (liftUnit_mem hF σ u) (norm_liftUnit hF σ u)
      ((le_iSup (fun i => unitLogs (d i).F p) i).trans hf)
  exact one_ne_zero (hl.symm.trans (detects hF σ u f (he hw) w))

variable {d hE} {e : B → System p} {hE' : ∀ b, normalClosure ℚ (e b).F ℂ_[p] ≤ E}

theorem space_le_of_trace (h : traceSpace d hE ≤ traceSpace e hE') : space d ≤ space e :=
  iSup_le fun i => unit_support e hE' (hE i) (h (Submodule.subset_span (Set.mem_range_self i)))

omit [NumberField E] [Normal ℚ E] in
lemma trace_le_of_lattice (h : lattice d hE ≤ lattice e hE') :
    traceSpace d hE ≤ traceSpace e hE' :=
  Submodule.span_le.mpr fun _ hx => lattice_le_traceSpace e hE' (h (Submodule.subset_span hx))

end TruthMines.RegulatorFields.System
