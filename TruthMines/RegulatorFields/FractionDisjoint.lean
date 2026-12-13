module

public import TruthMines.RegulatorFields.FractionSpan
import TruthMines.RegulatorFields.JointIndependence
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Disjointness by clearing denominators

Suppose a vector space over the base field has generators that are still
independent over an extension. Every linear form on the space can then be
extended linearly over that extension. Applying one such form to a cleared
relation proves disjointness with the field of fractions.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.MultiplicativeSpan

open IntermediateField
open scoped Classical

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {A B : IntermediateField F K} {x : ι → K}

private lemma dual (hx : LinearIndependent A x) (g : K →ₗ[F] F) :
    ∃ f : K →ₗ[A] K, ∀ z ∈ Submodule.span F (Set.range x), f z = algebraMap F K (g z) := by
  obtain ⟨f,hf⟩ := Parameters.extend_assignment hx fun i => algebraMap F K (g (x i))
  refine ⟨f, fun z hz => ?_⟩
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact hf i
  | zero => simp
  | add z w _ _ ih jh => rw [map_add, ih, jh, map_add, map_add]
  | smul a z _ ih => rw [f.map_smul_of_tower, ih, map_smul, smul_eq_mul, map_mul, Algebra.smul_def]

theorem disjoint (hs : MultiplicativeSpan (Submodule.span F (Set.range x)))
    (hx : LinearIndependent A x)
    (hb : ∀ b : B, ∃ d ∈ Submodule.span F (Set.range x), d ≠ 0 ∧
      d * (b : K) ∈ Submodule.span F (Set.range x)) :
    A.LinearDisjoint B := by
  let a := Module.Free.chooseBasis F A
  refine IntermediateField.LinearDisjoint.of_basis_left a (linearIndependent_iff'.mpr ?_)
  intro s c hc j hj
  obtain ⟨d,_,hd,hy⟩ := hs.clear s (fun i => (c i : K)) (fun i => hb (c i))
  by_contra h
  have hn : d * (c j : K) ≠ 0 := mul_ne_zero hd (by exact_mod_cast h)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one F hn
  obtain ⟨f,hf⟩ := dual hx g
  have he : ∑ i ∈ s, g (d * (c i : K)) • a i = 0 := by
    apply A.val.injective
    rw [map_sum, map_zero, ← map_zero f, ← mul_zero d, ← hc, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ht : d * (c i • (A.val ∘ a) i) = a i • (d * (c i : K)) := by
      change d * ((c i : K) * (a i : K)) = (a i : K) * (d * (c i : K))
      rw [mul_comm (a i : K), mul_assoc]
    rw [ht, map_smul f, hf _ (hy i hi)]
    change ((g (d * (c i : K)) • a i : A) : K) = (a i : K) * _
    rw [A.coe_smul, Algebra.smul_def]
    exact mul_comm _ _
  exact one_ne_zero (hg.symm.trans (linearIndependent_iff'.mp a.linearIndependent _ _ he j hj))

end TruthMines.RegulatorFields.MultiplicativeSpan
