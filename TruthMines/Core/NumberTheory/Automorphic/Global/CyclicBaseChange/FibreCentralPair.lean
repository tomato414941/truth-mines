/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.CentralCharacterRatio

/-! The finite central character ratio forced by the actual matched
cofinite cuspidal Satake data in Arthur--Clozel III.3.1. -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix Filter Set Topology MeasureTheory
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open scoped Classical IsMulCommutative
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {F L : IntermediateField ℚ ℂ} [hF : NumberField F] [hL : NumberField L]
variable (e : F≤L) [letI := incAlg e; IsGalois F L]
  [letI := incAlg e; IsMulCommutative Gal(L/F)]
variable {n : ℕ}
variable (μ : Measure (normOneGL (n+1) F)) [hμ : μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert (K:=F) (n:=n+1) μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction (K:=F) (n:=n+1) μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction (K:=F) (n:=n+1) μ (Nat.succ_pos n) χ₂) S₂)
local notation "π₁" => cuspidalSummandAction (K:=F) (n:=n) μ χ₁ S₁ hS₁
local notation "π₂" => cuspidalSummandAction (K:=F) (n:=n) μ χ₂ S₂ hS₂
local notation "C" => heckeBaseChangeKer e

set_option maxHeartbeats 500000 in
/-- Actual matched base-change parameters force a finite-order ratio of
the two genuine full central characters. -/
theorem cuspidalConstituents_central_ratio_from_cofinite_parameters
    (hc₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hc₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : IsMinimalCuspidal (K:=F) (n:=n) μ χ₁ S₁) (hmin₂ : IsMinimalCuspidal (K:=F) (n:=n) μ χ₂ S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (a b : FinPlace F → SatakeParameter (n+1))
    (hgood : ∀ᶠ v : FinPlace F in cofinite,
      IsAdelicSatakeParameter (E:=S₁) π₁ v (a v) ∧ IsAdelicSatakeParameter (E:=S₂) π₂ v (b v) ∧
      ∀ w∈Artin.above e v,(a v).baseChange (inc e) w=(b v).baseChange (inc e) w) :
    ∃ ω₁ ω₂ : Idele F→*Circle,∃ ξ : CFT.Hecke F,
      HasCentralAction (E:=S₁) π₁ (scalarAdelicGL (n+1)) ω₁ ∧
      HasCentralAction (E:=S₂) π₂ (scalarAdelicGL (n+1)) ω₂ ∧
      ∀ t,(ξ t:ℂ)=(ω₁ t:ℂ)*star (ω₂ t:ℂ) := by
  let d₁ := Classical.choice (@nonempty_cuspConstituentCentralData
    (↥F) F.toField hF n μ hμ χ₁ S₁ hS₁ hc₁ hmin₁ hS₁₀)
  let d₂ := Classical.choice (@nonempty_cuspConstituentCentralData
    (↥F) F.toField hF n μ hμ χ₂ S₂ hS₂ hc₂ hmin₂ hS₂₀)
  let ω₁ := d₁.character
  let ω₂ := d₂.character
  have haω : ∀ᶠ v : FinPlace F in cofinite,∀ u : (Place.fin v).Completionˣ,
      (ω₁ (Idele.single (.fin v) u):ℂ)=((a v).eigenvalues.prod:ℂ)^v.ord u := by
    filter_upwards [hgood,d₁.satake] with v hv h
    exact h (a v) hv.1
  have hbω : ∀ᶠ v : FinPlace F in cofinite,∀ u : (Place.fin v).Completionˣ,
      (ω₂ (Idele.single (.fin v) u):ℂ)=((b v).eigenvalues.prod:ℂ)^v.ord u := by
    filter_upwards [hgood,d₂.satake] with v hv h
    exact h (b v) hv.2.1
  have hdeg := eventually_unramified_degree_sum e
  obtain ⟨ξ,hξ⟩ := exists_hecke_centralRatio_of_matchingBaseChange e ω₁ ω₂ d₁.continuous d₂.continuous d₁.principal d₂.principal
    a b haω hbω (by filter_upwards [hgood,hdeg] with v hv hd; exact ⟨hd,hv.2.2⟩)
  exact ⟨ω₁,ω₂,ξ,d₁.action,d₂.action,hξ⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
