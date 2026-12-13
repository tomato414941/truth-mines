module

public import TruthMines.RegulatorFields.AlgebraicContainment

/-!
# One actual cofactor detects the whole variation field

Every single cofactor, with the generators chosen arbitrarily, tests
both membership and algebraicity relative to any other compositum.
Enlarging the comparison field by all ratio coordinates first detects
the trace. The unit-support theorem then removes that enlargement.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.System

open Core.NumberTheory.Transcendence.PadicLogarithms NumberField IntermediateField
open scoped Classical

private lemma algebraic_mono {k K : Type} [Field k] [Field K] [Algebra k K]
    {A H : IntermediateField k K} (h : A ≤ H) {x : K} (hx : IsAlgebraic A x) :
    IsAlgebraic H x := by
  let : Algebra A H := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower A H K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.extendScalars (algebraMap A H).injective

variable {p : ℕ} [Fact p.Prime] {A B : Type}

lemma value_criterion (s : System p) {x : s.I → 𝓞 s.F} (hx : x ∈ s.d.generators s.n)
    (L : IntermediateField (cpAlg p) ℂ_[p]) :
    s.field ≤ L ↔ s.d.value x ∈ L ∧ s.ratios ≤ L := by
  let D := s.d.data s.pos hx
  rw [show s.field = D.field from s.d.field_eq s.pos hx,
    show s.ratios = D.ratios from s.d.ratios_eq s.pos hx, D.field_le_iff, D.ratios_le_iff,
    s.d.value_eq s.pos hx]

variable {d : A → System p} {E : IntermediateField ℚ ℂ_[p]} [NumberField E]
  {hE : ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E}
  {C : Parameters (cpAlg p) (lattice d hE) (space d)}

lemma Presents.read_trace (hC : Presents d hE C) (a : A)
    {x : (d a).I → 𝓞 (d a).F} (hx : x ∈ (d a).d.generators (d a).n)
    {L : IntermediateField (cpAlg p) ℂ_[p]} (hv : (d a).d.value x ∈ L)
    (h : ∀ z ∈ space d, C.χ z ∈ L) :
    C.η (primeTrace (hE a)) ∈ L := by
  have hr : (d a).ratios ≤ L := (hC.ratios _ _).mpr fun z hz =>
    h z (Submodule.mem_iSup_of_mem a hz)
  exact ((hC.field a L).mp (((d a).value_criterion hx L).mpr ⟨hv,hr⟩)).1

variable [Finite A] (d) (a : A) (g : B → A)
  {x : (d a).I → 𝓞 (d a).F} (hx : x ∈ (d a).d.generators (d a).n)

include hx in
theorem value_mem_iff :
    (d a).d.value x ∈ (⨆ i, (d (g i)).field : IntermediateField (cpAlg p) ℂ_[p]) ↔
      (d a).field ≤ (⨆ i, (d (g i)).field) := by
  refine ⟨fun h => ?_,fun h => (((d a).value_criterion hx _).mp h).1⟩
  obtain ⟨E,hF,hN,hE⟩ := common_envelope d
  obtain ⟨C,hC⟩ := presentation d hE
  let M := lattice (d ∘ g) (fun i => hE (g i))
  have hm : M ≤ lattice d hE := lattice_mono g
  have hw : primeTrace (hE a) ∈ lattice d hE := Submodule.subset_span (Set.mem_range_self a)
  have hc : (d a).d.value x ∈ C.field M (space d) := by
    rw [hC.compositum g] at h
    exact C.mono le_rfl (space_mono g) h
  have he := (C.eta_mem_iff hm le_rfl hw).mp (hC.read_trace a hx hc (fun _ hz => C.chi_mem hz))
  have hl := (compositum_le d hE (fun _ : Unit => a) g).mpr
    (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact he))
  simpa only [iSup_const] using hl

include hx in
theorem value_algebraic_iff :
    let L := ⨆ i, (d (g i)).field
    IsAlgebraic L ((d a).d.value x) ↔ ∀ z ∈ (d a).field, IsAlgebraic L z := by
  dsimp only
  refine ⟨fun h => ?_, fun h => h _ ((((d a).value_criterion hx _).mp le_rfl).1)⟩
  obtain ⟨E,hF,hN,hE⟩ := common_envelope d
  obtain ⟨C,hC⟩ := presentation d hE
  let M := lattice (d ∘ g) (fun i => hE (g i))
  have hm : M ≤ lattice d hE := lattice_mono g
  have hw : primeTrace (hE a) ∈ lattice d hE := Submodule.subset_span (Set.mem_range_self a)
  let H := C.field M (space d)
  let R := (algebraicClosure H ℂ_[p]).restrictScalars (cpAlg p)
  have hL : (⨆ i, (d (g i)).field) ≤ H := by
    rw [hC.compositum g]
    exact C.mono le_rfl (space_mono g)
  have hc : (d a).d.value x ∈ R := by
    exact mem_algebraicClosure_iff.mpr (algebraic_mono hL h)
  have hc' (z) (hz : z ∈ space d) : C.χ z ∈ R :=
    mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (A := ℂ_[p]) (⟨_,C.chi_mem hz⟩ : H))
  have he := (C.eta_algebraic hm le_rfl hw).mp
    (mem_algebraicClosure_iff.mp (hC.read_trace a hx hc hc'))
  have hl := (compositum_algebraic d hE (fun _ : Unit => a) g).mpr
    (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact he))
  simpa only [iSup_const] using hl

end TruthMines.RegulatorFields.System
