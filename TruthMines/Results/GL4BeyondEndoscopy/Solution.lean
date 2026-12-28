-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.Statement
import TruthMines.Results.GL4BeyondEndoscopy.ArithmeticPoissonAssembly4
import TruthMines.Results.GL4BeyondEndoscopy.ZeroModeInitialContours4
import TruthMines.Results.GL4BeyondEndoscopy.PrimaryZeroModeShift4
import TruthMines.Results.GL4BeyondEndoscopy.DualPositiveZeroModeShift4
import TruthMines.Results.GL4BeyondEndoscopy.DualIndentedZeroModeShift4
import TruthMines.Results.GL4BeyondEndoscopy.IntermediatePoleCancel
import TruthMines.Results.GL4BeyondEndoscopy.RepresentativeIndependence4

open Set MeasureTheory Complex
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem allSignatureMoments4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f) :
    ∀ (w : ℂ), -(3:ℝ)/4<w.re→∀ ε ∈ ({(1:ℝ),(-1:ℝ)}:Finset ℝ),∀ r₂∈Finset.range 3,
    Integrable (fun b : Fin 3→ℝ=>
      if quarticRealSignatureR2 b ε=r₂ ∧ quarticDiscPoly b ε≠0 then
        archNormalizedOrbital4 f ε b*((|quarticDiscPoly b ε|:ℝ):ℂ)^w else 0) volume := by
  intro w hw ε he r _
  have hε : |ε|=1 := by simp at he; rcases he with rfl|rfl <;> norm_num
  exact archDiscMoment_integrable4 f hf ε hε r w hw

/-- The final signed isolation identity, including all three genuine
indentation segments, the complete boundary term, and the two surviving
intermediate pole contributions. -/
private theorem finalIsolation4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ)
    (hf : IsAdmissibleArchTest4 f) (α : ℝ) (hα : 0<α) (hα' : α<1)
    (σ : ℝ) (hσ₀ : max (-1:ℝ) (-(3:ℝ)/(4*α))<σ) (hσ : σ< -(3:ℝ)/4) :
    Integrable (fun t : ℝ=>zeroModeIntegrand1 f p k α (vertical4 σ t)) ∧
      ∀ η : ℝ,0<η→η<1/4→∀ T : ℝ,0<T→
        IntegrableOn (fun t : ℝ=>zeroModeIntegrand2 f p k α (vertical4 η t)) {t : ℝ|T < |t|} ∧
        ∃ emax : ℝ,0<emax ∧ ∀ e : ℝ,0<e→e<emax→
          IntervalIntegrable (fun x : ℝ=>zeroModeIntegrand2 f p k α (vertical4 x T)) volume (-e) η ∧
          IntervalIntegrable (fun x : ℝ=>zeroModeIntegrand2 f p k α (vertical4 x (-T))) volume (-e) η ∧
          IntervalIntegrable (fun t : ℝ=>zeroModeIntegrand2 f p k α (vertical4 (-e) t)) volume (-T) T ∧
          regularEllipticTrace4 p hp k f-globalTrivialTrace4 p hp k f=
            -((1:ℂ)/4)*globalPrincipalSeriesTrace4 p hp k f+
              combinedIntermediatePole4 f p k 3 α+combinedIntermediatePole4 f p k 4 α+
              shiftedContourQ1 f p k α σ+shiftedContourQ2 f p k α η e T+
              nonzeroDualPoissonSum4 f p k α-boundaryCompletionSum4 f p k α := by
  obtain ⟨hPI,_,hPS⟩ := primaryZeroModeShift4 f hf p hp k α σ 1 hα hα' hσ₀ hσ (by norm_num)
  refine ⟨hPI,fun η hη hη' T hT=>?_⟩
  obtain ⟨hDI,_,hDS⟩ := dualPositiveZeroModeShift4 f hf p hp k α η (3/4) hα' hη hη' (by norm_num)
  obtain ⟨emax,hem,hE⟩ := dualIndentedZeroModeShift4 f hf p hp k α η T hα' hη hη' hT hDI
  refine ⟨hDI.integrableOn,emax,hem,fun e he he'=>?_⟩
  obtain ⟨hIt,hIb,hIx,hIS⟩ := hE e he he'
  refine ⟨hIt,hIb,hIx,?_⟩
  have hC := completedTracePoisson4 p k hp f hf α hα hα'
  rw [zeroFrequency_initialContours4 p k hp f hf α hα hα',hPS,hDS,hIS] at hC
  have h2 := combinedIntermediatePole4_two_eq_zero f p k α hα hα' (allSignatureMoments4 f hf)
  unfold combinedIntermediatePole4 at h2 ⊢
  linear_combination hC+h2

/-- Proof of the frozen five-part GL4 geometric spectral-isolation claim.
All arithmetic and analytic quantities are the genuine definitions in the
statement, including the full discriminant wall and the complete integer
and dual lattices. -/
public theorem gl4_beyond_endoscopy_isolation : Claim.gl4_beyond_endoscopy_isolation := by
  unfold Claim.gl4_beyond_endoscopy_isolation
  refine ⟨exists_admissibleArchTest4_nonzero_traces,clause2_finitePlaceHecke_identities,clause3_gl4_complete,
    clause4_gl4_complete,?_⟩
  intro p hp k f hf
  refine ⟨(multipliable_and_tprod_localTrivialTrace4 p hp k).1,
    (multipliable_and_tprod_localPrincipalSeriesTrace4 p hp k).1,allSignatureMoments4 f hf,?_⟩
  intro α hα hα'
  refine ⟨combinedIntermediatePole4_two_eq_zero f p k α hα hα' (allSignatureMoments4 f hf),?_,?_⟩
  · intro ε he
    have he' : |(ε:ℝ)|=1 := by simp at he; rcases he with rfl|rfl <;> norm_num
    obtain ⟨C,hC,hData⟩ := exists_actualKernelPoissonData4 f hf p k hp ε he' α hα hα' 0
    refine ⟨fun m ξ=>(hData (m+1) (Nat.succ_pos m)).1 ξ,boundaryCompletion_summable4 f hf p k hp ε he' α hα hα',?_⟩
    have hS := frequencyTerm4_summable f hf p k hp ε he' α hα hα'
    have h := hS.comp_injective (Function.Injective.prodMap Function.injective_id
      (Subtype.val_injective (p:=fun n : Fin 3→ℤ=>n≠0)))
    simpa only [frequencyTerm4,frequencyTerm4_phase_eq,mul_assoc,Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq] using h
  · intro σ hσ₀ hσ
    simpa only [vertical4,Complex.ofReal_neg,neg_mul,mul_neg,sub_eq_add_neg] using finalIsolation4 p k hp f hf α hα hα' σ hσ₀ hσ

end TruthMines.Results.GL4BeyondEndoscopy
