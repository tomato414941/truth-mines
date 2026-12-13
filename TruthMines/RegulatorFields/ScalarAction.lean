module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Row operations preserving rational relations between scalar entries

Consider operators on the row space whose action on the given columns
can be realized by a *single* rational linear map on scalar entries.
The inverse of an invertible linear combination of rational operators
with this property again has the property, even for an infinite list
of columns. Only the space of row operators has to be finite dimensional.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Matrix

variable {I U K : Type*} [Fintype I] [Field K] [CharZero K]

/-- Row operators acting entrywise by a rational linear map. -/
def scalarActions (b : U → I → K) : Submodule K (Matrix I I K) where
  carrier := {A | ∃ f : K →ₗ[ℚ] K, ∀ u i, (A *ᵥ b u) i = f (b u i)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro A B ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g, fun u i => by rw [add_mulVec, Pi.add_apply, hf, hg, LinearMap.add_apply]⟩
  smul_mem' := by
    rintro c A ⟨f,hf⟩
    exact ⟨c • f, fun u i => by rw [smul_mulVec, Pi.smul_apply, hf, LinearMap.smul_apply]⟩

variable [DecidableEq I]

lemma rational_mulVec (T : Matrix I I ℚ) (v : I → K) (i : I) :
    ((algebraMap ℚ K).mapMatrix T *ᵥ v) i = ∑ j, T i j • v j := by
  simp only [mulVec, dotProduct, Rat.smul_def, RingHom.mapMatrix_apply, map_apply, eq_ratCast]

lemma scalarActions.mul_of_rational {b : U → I → K}
    {T : Matrix I I ℚ} (hT : (algebraMap ℚ K).mapMatrix T ∈ scalarActions b)
    {A : Matrix I I K} (hA : A ∈ scalarActions b) :
    (algebraMap ℚ K).mapMatrix T * A ∈ scalarActions b := by
  obtain ⟨f,hf⟩ := hT
  obtain ⟨g,hg⟩ := hA
  refine ⟨g.comp f, fun u i => ?_⟩
  rw [← mulVec_mulVec, LinearMap.comp_apply, ← hf, rational_mulVec, rational_mulVec, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hg, map_smul]


/-- Inverse closure for the scalar extension of the rational operators. -/
theorem scalarActions.inv_sum {G : Type*} [Fintype G] {b : U → I → K}
    (T : G → Matrix I I ℚ) (c : G → K)
    (hT : ∀ g, (algebraMap ℚ K).mapMatrix (T g) ∈ scalarActions b)
    (hR : (∑ g, c g • (algebraMap ℚ K).mapMatrix (T g)).det ≠ 0) :
    (∑ g, c g • (algebraMap ℚ K).mapMatrix (T g))⁻¹ ∈ scalarActions b := by
  let R := ∑ g, c g • (algebraMap ℚ K).mapMatrix (T g)
  have hunit : IsUnit R := R.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hR)
  have hm : ∀ A ∈ scalarActions b, LinearMap.mulLeft K R A ∈ scalarActions b := by
    intro A hA
    change (∑ g, c g • (algebraMap ℚ K).mapMatrix (T g)) * A ∈ _
    rw [Finset.sum_mul]
    exact Submodule.sum_mem _ fun g _ => by
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (mul_of_rational (hT g) hA)
  let L : scalarActions b →ₗ[K] scalarActions b := (LinearMap.mulLeft K R).restrict hm
  have hi : Function.Injective L := fun A B h =>
    Subtype.ext (hunit.mul_left_cancel (congrArg Subtype.val h))
  have hone : (1 : Matrix I I K) ∈ scalarActions b :=
    ⟨LinearMap.id, fun u i => by simp⟩
  obtain ⟨A,hA⟩ := LinearMap.surjective_of_injective hi ⟨1,hone⟩
  have he : R * A.val = 1 := congrArg Subtype.val hA
  change R⁻¹ ∈ _
  rw [inv_eq_right_inv he]
  exact A.property

end TruthMines.RegulatorFields
