-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MonogenicIntegerComparison4

/-! # The product of the actual monogenic local indices

The quotient of the global ring of integers by the monogenic order is
identified with the product of all nontrivial finite local quotients.
Surjectivity is genuine simultaneous integral approximation and the
kernel is the actual intersection of all finite completions. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set Module NumberField
open scoped Classical Polynomial BigOperators Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Global
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "A" => 𝓞 E₀

variable (hP : P.Monic)
local notation "S" => localYunBadPrimes4 P hP

/-- The actual local additive order quotient. -/
abbrev LocalOrderQuotient4 (v : FinPlace ℚ) :=
  (monogenicLocalProductIntegers4 P v) ⧸
    (monogenicLocalOrderIntoIntegers4 P v hP).range.toAddSubgroup

/-- The actual map into all nontrivial order quotients. -/
def monogenicGlobalClassMap4 : A →+ ((v : ↥S) → LocalOrderQuotient4 P hP v.val) :=
  AddMonoidHom.pi fun v => (QuotientAddGroup.mk'
    (monogenicLocalOrderIntoIntegers4 P v.val hP).range.toAddSubgroup).comp
      (monogenicGlobalToLocalIntegers4 P v.val).toAddMonoidHom

private theorem localOrderQuotient4_finite (v : FinPlace ℚ) : Finite (LocalOrderQuotient4 P hP v) := by
  have hn : Nat.card (LocalOrderQuotient4 P hP v) =
      v.asIdeal.absNorm^monogenicLocalOrderColength4 P v hP :=
    monogenicLocalOrderColength4_spec P v hP
  exact Nat.finite_of_card_ne_zero (by rw [hn]; exact pow_ne_zero _ (rationalLocalAbsNorm_prime4 v).ne_zero)

/-- Every simultaneous finite quotient class is represented by a
single actual global integer, using integral approximation at all
places over the finite set of rational primes. -/
theorem monogenicGlobalClassMap4_surjective :
    Function.Surjective (monogenicGlobalClassMap4 P hP) := by
  intro a
  choose x hx using fun v : ↥S => QuotientAddGroup.mk_surjective (a v)
  have hε (v : ↥S) : ∃ ε : ℝ, 0 < ε ∧
      Metric.ball (0 : monogenicLocalProduct4 P v.val) ε ⊆
        Set.range (monogenicLocalOrderEmbed4 P v.val) := by
    exact Metric.isOpen_iff.mp (monogenicLocalOrderRange4_isOpen P v.val hP)
      0 ⟨0,map_zero _⟩
  choose ε hεpos hεsub using hε
  let o : FinPlace E₀ → FinPlace ℚ := FinPlace.comap (algebraMap ℚ E₀)
  let B : Set (FinPlace E₀) := o ⁻¹' (S : Set (FinPlace ℚ))
  have hB : B.Finite := (Finset.finite_toSet S).preimage' (fun v _ =>
    FinPlace.finite_comap (algebraMap ℚ E₀) v)
  let g (w : FinPlace E₀) : w.place.Completion :=
    if h : o w ∈ S then
      (x ⟨o w,h⟩).val ⟨Place.fin w,FinPlace.over (show o w=o w from rfl)⟩
    else 0
  let r (w : FinPlace E₀) : ℝ := if h : o w ∈ S then ε ⟨o w,h⟩ else 1
  have hg (w : FinPlace E₀) (hw : w ∈ B) : ‖g w‖≤1 := by
    have h : o w∈S := hw
    dsimp only [g]
    rw [dite_eq_left h]
    exact (Place.mem_subring_fin w _).mp ((x ⟨o w,h⟩).property _)
  have hr (w : FinPlace E₀) (hw : w ∈ B) : 0 < r w := by
    dsimp only [r]
    rw [dite_eq_left (show o w∈S from hw)]
    exact hεpos ⟨o w,hw⟩
  obtain ⟨y,hy⟩ := FinPlace.approx_integer_set hB g hg (ε := r) hr
  refine ⟨y,?_⟩
  funext v
  change QuotientAddGroup.mk (monogenicGlobalToLocalIntegers4 P v.val y) = a v
  rw [←hx v,QuotientAddGroup.eq_iff_sub_mem]
  have hc : (monogenicGlobalToLocalProduct4 P v.val (algebraMap A E₀ y) -
      (x v).val) ∈ Set.range (monogenicLocalOrderEmbed4 P v.val) := by
    apply hεsub v
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff (hεpos v)]
    intro w
    rcases v with ⟨v,hv⟩
    obtain ⟨⟨u,hu⟩,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
    change o u = v at hu
    subst v
    have hb : u∈B := hv
    have he := hy u hb
    change ‖algebraMap E₀ u.place.Completion (algebraMap A E₀ y) - g u‖ < r u at he
    change ‖algebraMap E₀ u.place.Completion (algebraMap A E₀ y) -
      (x ⟨o u,hv⟩).val ⟨Place.fin u,FinPlace.over (show o u=o u from rfl)⟩‖ < ε ⟨o u,hv⟩
    simpa only [g,r,dite_eq_left hv] using he
  obtain ⟨z,hz⟩ := hc
  exact ⟨z,Subtype.ext hz⟩

/-- The kernel is the actual embedded global order, not a proxy
subgroup chosen by its cardinality. -/
theorem monogenicGlobalClassMap4_ker :
    (monogenicGlobalClassMap4 P hP).ker=(monogenicIntoRingOfIntegers4 P hP).range.toAddSubgroup := by
  ext y
  constructor
  · intro hy
    have hloc (v : FinPlace ℚ) : monogenicGlobalToLocalProduct4 P v (algebraMap A E₀ y) ∈
        Set.range (monogenicLocalOrderEmbed4 P v) := by
      by_cases hv : v∈S
      · have he := congrFun (show monogenicGlobalClassMap4 P hP y=0 from hy) ⟨v,hv⟩
        have hm : monogenicGlobalToLocalIntegers4 P v y ∈
            (monogenicLocalOrderIntoIntegers4 P v hP).range.toAddSubgroup := by
          change (QuotientAddGroup.mk (monogenicGlobalToLocalIntegers4 P v y) :
            LocalOrderQuotient4 P hP v) = QuotientAddGroup.mk 0 at he
          have hmem := QuotientAddGroup.eq_iff_sub_mem.mp he
          simpa only [sub_zero] using hmem
        obtain ⟨z,hz⟩ := hm
        exact ⟨z,congrArg Subtype.val hz⟩
      · have h1 : localOrderEulerNumerator4 P v hP=1 := by
          by_contra! h
          exact hv ((mem_localYunBadPrimes4 P hP v).mpr h)
        have h0 := localOrderEulerNumerator4_one_colength_zero P hP v h1
        have ht : (monogenicLocalOrderIntoIntegers4 P v hP).range.toAddSubgroup=⊤ :=
          AddSubgroup.index_eq_one.mp (by rw [monogenicLocalOrderColength4_spec P v hP,h0,pow_zero])
        have hm : monogenicGlobalToLocalIntegers4 P v y∈
            (monogenicLocalOrderIntoIntegers4 P v hP).range.toAddSubgroup := by rw [ht]; trivial
        obtain ⟨z,hz⟩ := hm
        exact ⟨z,congrArg Subtype.val hz⟩
    obtain ⟨z,hz⟩ := (monogenicGlobalOrder4_mem_iff P hP (algebraMap A E₀ y)).mpr hloc
    exact ⟨z,Subtype.ext hz⟩
  · rintro ⟨z,rfl⟩
    change monogenicGlobalClassMap4 P hP (monogenicIntoRingOfIntegers4 P hP z)=0
    funext v
    have hloc := (monogenicGlobalOrder4_mem_iff P hP (monogenicRatEmbed4 P z)).mp ⟨z,rfl⟩ v.val
    obtain ⟨u,hu⟩ := hloc
    have hm : monogenicGlobalToLocalIntegers4 P v.val (monogenicIntoRingOfIntegers4 P hP z) ∈
        (monogenicLocalOrderIntoIntegers4 P v.val hP).range.toAddSubgroup :=
      ⟨u,Subtype.ext hu⟩
    change QuotientAddGroup.mk _ = 0
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hm)

/-- The actual global additive index is the finite product of the
local colength factors of the Yun functional equation. -/
theorem monogenicGlobalIndex4_eq : (monogenicIntoRingOfIntegers4 P hP).range.toAddSubgroup.index = globalYunIndex4 P hP := by
  rw [←monogenicGlobalClassMap4_ker,AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr (monogenicGlobalClassMap4_surjective P hP),
    AddSubgroup.card_top]
  letI (v : ↥S) : Finite (LocalOrderQuotient4 P hP v.val) :=
    localOrderQuotient4_finite P hP v.val
  rw [Nat.card_pi]
  simp_rw [show ∀ v : ↥S, Nat.card (LocalOrderQuotient4 P hP v.val) =
      v.val.asIdeal.absNorm^monogenicLocalOrderColength4 P v.val hP from
    fun v => monogenicLocalOrderColength4_spec P v.val hP]
  unfold globalYunIndex4
  exact Finset.prod_attach S _

end Global
end TruthMines.Results.GL4BeyondEndoscopy
