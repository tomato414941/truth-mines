module

public import TruthMines.LacunarySeries.Stabilization
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Algebraic independence from linear independence with the constant

Here each power class of algebraic points is represented by one point,
which can occur arbitrarily often. A polynomial relation of least degree
yields an affine relation supported at an exposed point. The support
sequences need not have common terms or common gap ratios.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real MvPolynomial
open scoped Classical Topology

variable {K ι : Type} [Field K] [NumberField K] {S : Marks K} {s : Scale}
  {f : Frame S s} {σ : K →+* ℂ}

/-- The two points have equal positive powers. -/
def SameRay (x y : ℂ) : Prop := ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x ^ a = y ^ b

/-- Adjoin a constant coordinate to a family. -/
def withOne (y : ι → ℂ) (i : Option ι) : ℂ := i.elim 1 y

theorem linear_restrict {κ : Type} {y : ι → ℂ}
    (h : LinearIndependent PeriodComplex (withOne y)) {g : κ → ι} (hg : Function.Injective g) :
    LinearIndependent PeriodComplex (withOne (y ∘ g)) := by
  unfold withOne at h ⊢
  simpa only [Function.comp_def, Option.elim_map] using
    h.comp (Option.map g) (Option.map_injective hg)

variable {α : ι → K} {u : ι → ℕ → ℕ} {ρ : ι → ℝ} {z : ι → ℂ}

private theorem exposed_index [Finite ι] [Nonempty ι]
    (hα : ∀ i, Supported S (α i)) (h : ∀ i, ‖σ (α i)‖ < 1)
    (hs : ∀ i j, SameRay (σ (α i)) (σ (α j)) → σ (α i) = σ (α j)) :
    ∃ (j : ι) (F : (S → ℝ) →L[ℝ] ℝ) (C : ℝ), F (vector S (α j)) = 0 ∧ 0 ≤ C ∧
      ∀ i, α i ≠ α j → ‖vector S (α i)‖ ≤ C * F (vector S (α i)) := by
  let T := Set.range α
  have : Finite T := Set.finite_range α
  have : Nonempty T := (Set.range_nonempty α).to_subtype
  have hS (i : T) : Supported S i.val := by
    obtain ⟨j,hj⟩ := i.property
    rw [← hj]
    exact hα j
  have h' (i : T) : ‖σ i.val‖ < 1 := by
    obtain ⟨j,hj⟩ := i.property
    rw [← hj]
    exact h j
  have hsep : Separate (fun i : T => i.val) := by
    intro i j hij a b ha hb he
    obtain ⟨k,hk⟩ := i.property
    obtain ⟨l,hl⟩ := j.property
    apply hij
    apply Subtype.ext
    apply σ.injective
    rw [← hk,← hl]
    exact hs k l ⟨a,b,ha,hb,by rw [hk,hl,← map_pow,← map_pow,he]⟩
  obtain ⟨t,F,hF,hf⟩ := exposed σ hS h' hsep
  obtain ⟨C,hC,hcone⟩ := cone_constant hf
  obtain ⟨j,hj⟩ := t.property
  refine ⟨j,F,C,by rw [hj,hF],hC,?_⟩
  intro i hi
  exact hcone (Set.rangeFactorization α i) fun he => hi ((congrArg Subtype.val he).trans hj.symm)

theorem no_least_relation [Fintype ι] [Nonempty ι] (σ : K →+* ℂ)
    (hα : ∀ i, α i ≠ 0) (h : ∀ i, ‖σ (α i)‖ < 1)
    (hs : ∀ i j, SameRay (σ (α i)) (σ (α j)) → σ (α i) = σ (α j))
    (hu : ∀ i, Hadamard (u i) (ρ i))
    (hl : LinearIndependent PeriodComplex (withOne (fun i => gapValue (σ (α i)) (u i))))
    {p : MvPolynomial ι PeriodComplex}
    (hp : LeastRelation (fun i => gapValue (σ (α i)) (u i)) p) (hv : ∀ i, i ∈ p.vars) : False := by
  obtain ⟨S,hS⟩ := exists_marks hα
  obtain ⟨j,F,C,hF,hC,hcone⟩ := exposed_index hS h hs
  obtain ⟨d,hd,hj⟩ := (mem_vars_iff_mem_support j).mp (hv j)
  obtain ⟨m,hm,_⟩ := partial_witness hd hj
  let c (i : ι) : PeriodComplex := if α i = α j then (pderiv i p).coeff m else 0
  have hb : Balanced (σ (α j)) u c := balanced_of_exposed hu hS h hp j hF hC hcone m
  let w : PeriodComplex := ⟨_,(hb.stabilizes hu (h j)).mem (point_mem _ _)⟩
  let a (i : Option ι) := i.elim (-w) c
  have hz : ∑ i, a i • withOne (fun l => gapValue (σ (α l)) (u l)) i = 0 := by
    rw [Fintype.sum_option]
    simp only [a, withOne, Option.elim, neg_smul, IntermediateField.smul_def, smul_eq_mul, mul_one]
    rw [neg_add_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : α i = α j
    · rw [hi, mul_comm]
    · simp [c,hi]
  have he := Fintype.linearIndependent_iff.mp hl a hz (some j)
  exact (mem_support_iff.mp hm) (by simpa [a,c] using he)

theorem finite_field_of_algebraic [Finite ι] (hz : ∀ i, IsAlgebraic ℚ (z i)) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∀ i, z i ∈ K := by
  let F := IntermediateField.adjoin ℚ (Set.range z)
  have : Finite (Set.range z) := Set.finite_range z
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (hz i).isIntegral)
  exact ⟨F, ⟨⟩, fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩

theorem algebraicIndependent_of_linear (hz : ∀ i, IsAlgebraic ℚ (z i)) (hne : ∀ i, z i ≠ 0)
    (h : ∀ i, ‖z i‖ < 1) (hs : ∀ i j, SameRay (z i) (z j) → z i = z j)
    (hu : ∀ i, Hadamard (u i) (ρ i))
    (hl : LinearIndependent PeriodComplex (withOne (fun i => gapValue (z i) (u i)))) :
    AlgebraicIndependent PeriodComplex (fun i => gapValue (z i) (u i)) := by
  by_contra hbad
  obtain ⟨p,hp⟩ := exists_least_relation hbad
  obtain ⟨hn,q,hq,hv⟩ := hp.restrict
  have : Nonempty p.vars := hn.to_subtype
  obtain ⟨F,hF,hzF⟩ := finite_field_of_algebraic (fun i : p.vars => hz i)
  let α (i : p.vars) : F := ⟨z i,hzF i⟩
  exact no_least_relation (α := α) F.val.toRingHom (fun i he => hne i (congrArg Subtype.val he))
    (fun i => h i) (fun i j => hs i j) (fun i => hu i)
    (linear_restrict hl Subtype.val_injective) hq hv

end TruthMines.LacunarySeries
