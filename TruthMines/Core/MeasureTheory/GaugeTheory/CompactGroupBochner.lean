module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupBochnerOperator
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupBochnerTerms
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bochner's theorem for compact matrix groups

A continuous function is of positive type exactly when every one of its
Haar Fourier multipliers is a positive operator. Its dimension-weighted
trace series is then absolutely summable in the uniform norm and sums
to the original function. Evaluating at the identity gives the trace
normalization.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexOrder Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ]

/-- The continuous, dimension-weighted trace term of one actual Haar Fourier block. -/
def bochnerFourierTerm (f : C(G, ℂ)) (a : IrrepClass G) : C(G, ℂ) :=
  inverseFourierBlock a (fourierIrrepBlock μ f a)

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem bochnerFourierTerm_apply (f : C(G, ℂ)) (a : IrrepClass G) (g : G) :
    bochnerFourierTerm μ f a g = (a.dimension : ℂ) * Matrix.trace
      (LinearMap.toMatrix (irrepCoordinateBasis a) (irrepCoordinateBasis a)
        (fourierIrrepBlock μ f a).toLinearMap * (a.representative.matrices g).1ᴴ) :=
  inverseFourierBlock_apply a _ g

omit [μ.IsMulRightInvariant] in
private theorem block_truncation [DecidableEq (IrrepClass G)]
    (f : C(G, ℂ)) (s : Finset (IrrepClass G)) (b : IrrepClass G) :
    fourierIrrepBlockCLM μ b (∑ a ∈ s, bochnerFourierTerm μ f a) =
      if b ∈ s then fourierIrrepBlockCLM μ b f else 0 := by
  rw [map_sum]
  split_ifs with hb
  · rw [Finset.sum_eq_single b]
    · exact fourierIrrepBlockCLM_inverseFourierBlock_self μ b _
    · intro a _ hab
      exact fourierIrrepBlockCLM_inverseFourierBlock_ne μ hab.symm _
    · intro h
      exact (h hb).elim
  · apply Finset.sum_eq_zero
    intro a ha
    have hba : b ≠ a := by
      intro he
      exact hb (by simpa only [he] using ha)
    exact fourierIrrepBlockCLM_inverseFourierBlock_ne μ hba _

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem bochner_summable_hasSum
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hfaithful : Function.Injective ρ)
    (f : C(G, ℂ)) (hf : IsPositiveType f) :
    Summable (fun a => ‖bochnerFourierTerm μ f a‖) ∧ HasSum (bochnerFourierTerm μ f) f := by
  classical
  have hBlocks (g : C(G, ℂ)) :
      IsPositiveType g ↔ ∀ a, (fourierIrrepBlockCLM μ a g).IsPositive :=
    isPositiveType_iff_fourierIrrepBlock_isPositive μ ρ hρ hfaithful g
  have hF := (hBlocks f).mp hf
  have hTerm (a : IrrepClass G) : IsPositiveType (bochnerFourierTerm μ f a) := by
    apply (hBlocks _).mpr
    intro b
    by_cases hba : b = a
    · subst b
      change (fourierIrrepBlockCLM μ a
        (inverseFourierBlock a (fourierIrrepBlock μ f a))).IsPositive
      rw [fourierIrrepBlockCLM_inverseFourierBlock_self]
      exact hF a
    · change (fourierIrrepBlockCLM μ b
        (inverseFourierBlock a (fourierIrrepBlock μ f a))).IsPositive
      rw [fourierIrrepBlockCLM_inverseFourierBlock_ne μ hba]
      exact ContinuousLinearMap.isPositive_zero
  have hR (s : Finset (IrrepClass G)) :
      IsPositiveType (f - ∑ a ∈ s, bochnerFourierTerm μ f a) := by
    apply (hBlocks _).mpr
    intro b
    rw [map_sub, block_truncation]
    split_ifs with hb
    · rw [sub_self]
      exact ContinuousLinearMap.isPositive_zero
    · rw [sub_zero]
      exact hF b
  have hnorm (a : IrrepClass G) : ‖bochnerFourierTerm μ f a‖ ≤ (bochnerFourierTerm μ f a 1).re :=
    (ContinuousMap.norm_le _ (Complex.nonneg_iff.mp (hTerm a).one_nonneg).1).2
      (hTerm a).norm_le_at_one
  have hsum : Summable (fun a => ‖bochnerFourierTerm μ f a‖) := by
    apply summable_of_sum_le (c := (f 1).re) (fun a => norm_nonneg _)
    intro s
    apply (Finset.sum_le_sum (fun a _ => hnorm a)).trans
    apply sub_nonneg.mp
    have hh := (Complex.nonneg_iff.mp (hR s).one_nonneg).1
    simpa only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, Complex.sub_re, Complex.re_sum]
      using hh
  refine ⟨hsum, ?_⟩
  let S : C(G, ℂ) := ∑' a, bochnerFourierTerm μ f a
  have hS : HasSum (bochnerFourierTerm μ f) S := hsum.of_norm.hasSum
  have hSym (a : IrrepClass G) : fourierIrrepBlockCLM μ a S = fourierIrrepBlockCLM μ a f := by
    let E := fourierIrrepBlockCLM μ a
    have hES := hS.map E.toLinearMap.toAddMonoidHom E.continuous
    have hEF : HasSum (fun b => E (bochnerFourierTerm μ f b)) (E f) := by
      convert hasSum_ite_eq a (E f) using 1
      funext b
      change fourierIrrepBlockCLM μ a (inverseFourierBlock b (fourierIrrepBlock μ f b)) =
        if b = a then E f else 0
      by_cases hba : b = a
      · subst b
        rw [ite_eq_left rfl, fourierIrrepBlockCLM_inverseFourierBlock_self]
        rfl
      · rw [ite_eq_right hba, fourierIrrepBlockCLM_inverseFourierBlock_ne μ (Ne.symm hba)]
    exact hES.unique hEF
  let r := f - S
  have hr (a : IrrepClass G) : fourierIrrepBlockCLM μ a r = 0 := by
    change fourierIrrepBlockCLM μ a (f - S) = 0
    rw [map_sub, hSym, sub_self]
  have hpos : IsPositiveType r := by
    apply (hBlocks _).mpr
    intro a
    rw [hr]
    exact ContinuousLinearMap.isPositive_zero
  have hneg : IsPositiveType (-r) := by
    apply (hBlocks _).mpr
    intro a
    rw [map_neg, hr, neg_zero]
    exact ContinuousLinearMap.isPositive_zero
  have hr1 : (r 1).re = 0 := by
    apply le_antisymm _ (Complex.nonneg_iff.mp hpos.one_nonneg).1
    have hh := (Complex.nonneg_iff.mp hneg.one_nonneg).1
    simpa only [ContinuousMap.neg_apply, Complex.neg_re, neg_nonneg] using hh
  have hz : r = 0 := by
    ext x
    change r x = 0
    apply norm_eq_zero.mp
    exact le_antisymm ((hpos.norm_le_at_one x).trans_eq hr1) (norm_nonneg _)
  have he : f = S := sub_eq_zero.mp hz
  exact (congrArg (fun z => HasSum (bochnerFourierTerm μ f) z) he.symm).mp hS

/-- Bochner's compact matrix-group theorem: exact Fourier-block positivity
and, for positive type, the absolutely uniformly summable trace
expansion with its identity normalization. -/
def CompactGroupBochnerTarget (f : C(G, ℂ)) : Prop :=
  (IsPositiveType f ↔ ∀ a, (fourierIrrepBlock μ f a).IsPositive) ∧
    (IsPositiveType f → Summable (fun a => ‖bochnerFourierTerm μ f a‖) ∧
      HasSum (bochnerFourierTerm μ f) f ∧
      HasSum (fun a => (a.dimension : ℂ) * Matrix.trace
        (LinearMap.toMatrix (irrepCoordinateBasis a) (irrepCoordinateBasis a)
          (fourierIrrepBlock μ f a).toLinearMap)) (f 1))

theorem compactGroupBochner
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hfaithful : Function.Injective ρ)
    (f : C(G, ℂ)) : CompactGroupBochnerTarget μ f := by
  refine ⟨isPositiveType_iff_fourierIrrepBlock_isPositive μ ρ hρ hfaithful f, fun hf => ?_⟩
  obtain ⟨hsum, hS⟩ := bochner_summable_hasSum μ ρ hρ hfaithful f hf
  refine ⟨hsum, hS, ?_⟩
  let E : C(G, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (1 : G)
  have h1 := hS.map E.toLinearMap.toAddMonoidHom E.continuous
  have he (a : IrrepClass G) :
      bochnerFourierTerm μ f a 1 = (a.dimension : ℂ) * Matrix.trace
        (LinearMap.toMatrix (irrepCoordinateBasis a) (irrepCoordinateBasis a)
          (fourierIrrepBlock μ f a).toLinearMap) := by
    rw [bochnerFourierTerm_apply, map_one]
    change _ * Matrix.trace (_ * (1 : Matrix _ _ ℂ)ᴴ) = _
    rw [Matrix.conjTranspose_one, mul_one]
  change HasSum (fun a => bochnerFourierTerm μ f a 1) (f 1) at h1
  simpa only [he] using h1

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
