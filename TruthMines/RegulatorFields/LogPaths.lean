module

public import TruthMines.RegulatorFields.Variations
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Theorems
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Polynomial deformations of logarithmic matrices

Keep the constant term at a prescribed linear functional on logarithms.
First variations of linearly independent logarithms can be prescribed
freely. A final homothety gives a second parameter for the determinant.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Transcendence.PadicLogarithms
open Matrix Polynomial

variable {p : ℕ} [Fact p.Prime] {I U ι : Type} [Fintype I] [DecidableEq I]

lemma prescribe {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {x : ι → V}
    (hx : LinearIndependent K x) (y : ι → W) :
    ∃ ψ : V →ₗ[K] W, ∀ i, ψ (x i) = y i := by
  obtain ⟨ψ,hψ⟩ := ((Finsupp.linearCombination K y).comp hx.repr).exists_extend
  refine ⟨ψ, fun i => ?_⟩
  have h := LinearMap.congr_fun hψ ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, hx.repr_eq_single i ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ rfl,
    Finsupp.linearCombination_single, one_smul] using h

private lemma deform (ν ψ : ℂ_[p] →ₗ[ℚ] cpAlg p) (a : cpAlg p) :
    ∃ φ : logRing p (cpAlg p) →ₐ[cpAlg p] Polynomial (cpAlg p),
      ∀ z, ∀ h : z ∈ logs p,
      φ ⟨z, Algebra.subset_adjoin h⟩ = (1 + C a * X) * (C (ν z) + X * C (ψ z)) := by
  let f : ℂ_[p] →+ Polynomial (cpAlg p) :=
    { toFun := fun z => (1 + C a * X) * (C (ν z) + X * C (ψ z))
      map_zero' := by simp
      map_add' := by intros; simp only [map_add]; ring }
  exact Specialization.assembled p (cpAlg p) (fun x => mem_algebraicClosure_iff.mp x.property)
    (AddMonoidHom.id _) f (fun x hx => by change x = 0 at hx; rw [hx, map_zero])

/-- At a centered specialization which kills the translations and keeps
the prime columns independent, the scalar logarithm rank is attained. -/
theorem log_variations_independent [Nonempty I]
    (M : Matrix I I ℂ_[p]) (b : U → I → ℂ_[p]) (s : ι → U × I)
    (hM : ∀ i j, M i j ∈ logs p) (hb : ∀ u i, b u i ∈ logs p)
    (ν : ℂ_[p] →ₗ[ℚ] cpAlg p) (hν : ∀ u i, ν (b u i) = 0)
    (hd : (M.map ν).det ≠ 0)
    (hl : LinearIndependent ℚ (fun j => b (s j).1 (s j).2)) :
    AlgebraicIndependent (cpAlg p)
      (variations ((algebraMap (cpAlg p) ℂ_[p]).mapMatrix (M.map ν)) M b s) := by
  let R := logRing p (cpAlg p)
  let A : Matrix I I R := Matrix.of fun i j => ⟨M i j, Algebra.subset_adjoin (hM i j)⟩
  let B (u : U) (i : I) : R := ⟨b u i, Algebra.subset_adjoin (hb u i)⟩
  have hi : AlgebraicIndependent (cpAlg p)
      (variations ((algebraMap (cpAlg p) R).mapMatrix (M.map ν)) A B s) := by
    refine variations_independent _ _ _ _ hd fun w => ?_
    obtain ⟨ψ,hψ⟩ := prescribe hl w
    let H : Matrix I I (Polynomial (cpAlg p)) :=
      Matrix.of fun i j => C (ν (M i j)) + X * C (ψ (M i j))
    refine ⟨H, ?_, fun a => ?_⟩
    · refine Matrix.ext fun i j => ?_
      change eval 0 (C (ν (M i j)) + X * C (ψ (M i j))) = ν (M i j)
      simp
    · obtain ⟨φ,hφ⟩ := deform ν ψ a
      refine ⟨φ, Matrix.ext fun i j => hφ _ (hM i j), fun j => ?_⟩
      refine ⟨fun i => (1 + C a * X) * C (ψ (b (s j).1 i)), ?_, ?_⟩
      · funext i
        change φ ⟨b (s j).1 i, Algebra.subset_adjoin (hb _ _)⟩ = X * _
        rw [hφ _ (hb (s j).1 i), hν, map_zero, zero_add]
        ring
      · simp [hψ j]
  have hi' := hi.map (f := R.val) (Set.injOn_of_injective Subtype.val_injective)
  change AlgebraicIndependent (cpAlg p) (R.val.toRingHom ∘ _) at hi'
  rw [map_variations] at hi'
  exact hi'

end TruthMines.RegulatorFields
