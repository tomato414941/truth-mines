module

public import TruthMines.RegulatorFields.Generated
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Separating weights by logarithmic derivatives

An Euler derivation annihilates the whole additive field. Applied to
a putative dependence among distinct weights, it can eliminate one
term while leaving a prescribed other term unchanged.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Parameters

open IntermediateField Core.NumberTheory.Transcendence.FieldDerivation
open scoped Classical

variable {k K V : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup V] [Module ℚ V] {Λ : Submodule ℤ V} {W : Submodule ℚ K}
  (C : Parameters k Λ W)

def additive : IntermediateField k K := adjoin k (C.χ '' (W : Set K))

lemma deriv_over_adjoin {s : Set K} (D : Derivation k K K) (h : ∀ x ∈ s, D x = 0) :
    ∃ d : Derivation (adjoin k s) K K, ∀ x, d x = D x := by
  refine ⟨{
    toFun := D
    map_add' := map_add D
    map_smul' := ?_
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz },fun _ => rfl⟩
  intro a x
  change D (algebraMap (adjoin k s) K a * x) = algebraMap (adjoin k s) K a * D x
  rw [D.leibniz, deriv_zero_of_isAlgebraic_adjoin (isAlgebraic_algebraMap a) h,
    smul_zero, add_zero, smul_eq_mul]

private lemma euler (t : V →ₗ[ℚ] ℚ) :
    ∃ d : Derivation C.additive K K, ∀ v ∈ Λ, d (C.η v) = C.η v * ↑(t v) := by
  obtain ⟨D,h₁,h₂⟩ := C.vary ((Algebra.linearMap ℚ K).comp t) 0
  have he : ∀ x ∈ C.χ '' (W : Set K), D x = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact h₂ _ hx
  obtain ⟨d,hd⟩ := deriv_over_adjoin D he
  exact ⟨d, fun v hv => (hd _).trans (h₁ v hv)⟩

theorem eta_independent :
    LinearIndependent C.additive (fun i : Λ => C.η i) := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hc i hi
    by_cases h : ∃ j ∈ s, j ≠ i
    · obtain ⟨j,hj,hji⟩ := h
      have hn : (i : V) - j ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne hji.symm)
      obtain ⟨t,ht⟩ := Module.Projective.exists_dual_eq_one ℚ hn
      obtain ⟨d,hd⟩ := C.euler t
      let g (l : Λ) : C.additive := c l * ↑(t ((l : V) - j))
      have hs : ∑ l ∈ s.erase j, g l • C.η l = 0 := by
        rw [Finset.sum_erase_eq_sub hj]
        have hj₀ : g j = 0 := by simp [g]
        rw [hj₀, zero_smul, sub_zero]
        calc
          _ = d (∑ l ∈ s, c l • C.η l) - (t (j : V) : K) * (∑ l ∈ s, c l • C.η l) := by
            rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [d.map_smul (c l), hd l l.property]
            simp only [Algebra.smul_def]
            unfold g
            rw [map_mul, map_ratCast, map_sub, Rat.cast_sub]
            ring
          _ = 0 := by rw [hc, map_zero, mul_zero, sub_zero]
      have he := ih _ (Finset.erase_ssubset hj) g hs i (Finset.mem_erase.mpr ⟨hji.symm,hi⟩)
      simpa only [g, ht, Rat.cast_one, mul_one] using he
    · rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => (h ⟨j,hj,hji⟩).elim)] at hc
      exact (smul_eq_zero.mp hc).resolve_right (C.ne i i.property)

end TruthMines.RegulatorFields.Parameters
