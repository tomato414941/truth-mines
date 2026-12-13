module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# One inverse operation on several systems of columns

A column is compatible if the rational action on its rows agrees
with the given scalar maps. The same inverse operation works on
every compatible column of every matrix in a finite family, even
after applying an arbitrary rational-linear map to the scalars.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Matrix

variable {K A G : Type} [Field K] [CharZero K] {I : A → Type}
  [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [Fintype G]

def combination (c : G → K) (f : G → K →ₗ[ℚ] K) (w : K →ₗ[ℚ] K) : K →ₗ[ℚ] K :=
  ∑ g, c g • (w.comp (f g))

variable {J : Type} [Fintype J] [DecidableEq J]

lemma rational_mulVec (T : Matrix J J ℚ) (v : J → K) (i : J) :
    ((algebraMap ℚ K).mapMatrix T *ᵥ v) i = ∑ j, T i j • v j := by
  simp only [mulVec, dotProduct, Rat.smul_def, RingHom.mapMatrix_apply, map_apply, eq_ratCast]

def compatible (T : G → Matrix J J ℚ) (f : G → K →ₗ[ℚ] K) (v : J → K) : Prop :=
  ∀ g, (algebraMap ℚ K).mapMatrix (T g) *ᵥ v = f g ∘ v

def assemble (T : G → Matrix J J ℚ) (c : G → K) : Matrix J J K :=
  ∑ g, c g • (algebraMap ℚ K).mapMatrix (T g)

lemma combination_apply {T : G → Matrix J J ℚ} {f : G → K →ₗ[ℚ] K} {v : J → K}
    (hv : compatible T f v) (c : G → K) (w : K →ₗ[ℚ] K) :
    assemble T c *ᵥ (w ∘ v) = combination c f w ∘ v := by
  rw [assemble, Matrix.sum_mulVec]
  funext i
  simp only [combination, Function.comp_apply, Finset.sum_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, smul_mulVec, Pi.smul_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  have he := congrFun (hv g) i
  simp only [Function.comp_apply] at he
  rw [← he, rational_mulVec, rational_mulVec, map_sum]
  simp only [Function.comp_apply, map_rat_smul]

variable (T : ∀ a, G → Matrix (I a) (I a) ℚ) (f : G → K →ₗ[ℚ] K)

def simultaneous : Submodule K (∀ a, Matrix (I a) (I a) K) where
  carrier := {Q | ∀ w : K →ₗ[ℚ] K, ∃ t : K →ₗ[ℚ] K, ∀ a (v : I a → K),
    compatible (T a) f v → Q a *ᵥ (w ∘ v) = t ∘ v}
  zero_mem' := fun _ => ⟨0,fun _ _ _ => by ext; simp⟩
  add_mem' := by
    intro P Q hP hQ w
    obtain ⟨s,hs⟩ := hP w
    obtain ⟨t,ht⟩ := hQ w
    refine ⟨s+t, fun a v hv => ?_⟩
    rw [Pi.add_apply, add_mulVec, hs _ _ hv, ht _ _ hv]
    rfl
  smul_mem' := by
    intro z P hP w
    obtain ⟨s,hs⟩ := hP w
    refine ⟨z • s, fun a v hv => ?_⟩
    rw [Pi.smul_apply, smul_mulVec, hs _ _ hv]
    rfl

theorem solve [Finite A] (c : G → K) (hd : ∀ a, (assemble (T a) c).det ≠ 0)
    (w : K →ₗ[ℚ] K) :
    ∃ t : K →ₗ[ℚ] K, ∀ a (v : I a → K), compatible (T a) f v →
      assemble (T a) c *ᵥ (t ∘ v) = w ∘ v := by
  let R (a : A) := assemble (T a) c
  have hm : ∀ Q ∈ simultaneous T f, LinearMap.mulLeft K R Q ∈ simultaneous T f := by
    intro Q hQ u
    obtain ⟨s,hs⟩ := hQ u
    refine ⟨combination c f s, fun a v hv => ?_⟩
    change (R a * Q a) *ᵥ _ = _
    rw [← mulVec_mulVec, hs a v hv, combination_apply hv]
  let L : simultaneous T f →ₗ[K] simultaneous T f := (LinearMap.mulLeft K R).restrict hm
  have hi : Function.Injective L := by
    intro P Q he
    refine Subtype.ext (funext fun a => ?_)
    have hu : IsUnit (R a) := (R a).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hd a))
    exact hu.mul_left_cancel (congrFun (congrArg Subtype.val he) a)
  have ho : (1 : ∀ a, Matrix (I a) (I a) K) ∈ simultaneous T f :=
    fun u => ⟨u, fun a v _ => one_mulVec _⟩
  obtain ⟨P,hP⟩ := LinearMap.surjective_of_injective hi ⟨1,ho⟩
  obtain ⟨t,ht⟩ := P.property w
  refine ⟨t, fun a v hv => ?_⟩
  have he : R a * P.val a = 1 := congrFun (congrArg Subtype.val hP) a
  change R a *ᵥ _ = _
  rw [← ht _ _ hv, mulVec_mulVec, he, one_mulVec]

end TruthMines.RegulatorFields
