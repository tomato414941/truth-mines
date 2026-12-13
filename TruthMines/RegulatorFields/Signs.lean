module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Fintype.BigOperators

/-!
# Signs trivial on a specified subgroup

The rational functions of these characters are independent. Taking the
specified subgroup to be a decomposition group will produce the prime
traces of quadratic fields split at the chosen prime.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open scoped Classical

variable {G : Type} [Group G]

def signs (D : Subgroup G) : Subgroup (G →* ℤˣ) where
  carrier := {χ | ∀ δ ∈ D, χ δ = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {χ ψ} h k δ hδ => by rw [MonoidHom.mul_apply,h δ hδ,k δ hδ,one_mul]
  inv_mem' := fun {χ} h δ hδ => by rw [MonoidHom.inv_apply,h δ hδ,inv_one]

namespace Signs

variable {D : Subgroup G}

def weight (χ : signs D) (g : G) : ℚ := ((χ.val g : ℤ) : ℚ)

lemma square (χ : signs D) : χ * χ = 1 := by
  apply Subtype.ext
  exact MonoidHom.ext fun g => Int.units_mul_self (χ.val g)

lemma weight_one (χ : signs D) : weight χ 1 = 1 := by simp [weight]

lemma weight_mul (χ ψ : signs D) (g : G) :
    weight (χ * ψ) g = weight χ g * weight ψ g := by
  simp [weight]

lemma independent (D : Subgroup G) : LinearIndependent ℚ (@weight G _ D) := by
  let f (χ : signs D) : G →* ℚ :=
    (Int.castRingHom ℚ).toMonoidHom.comp ((Units.coeHom ℤ).comp χ.val)
  have hi : Function.Injective f := by
    intro χ ψ h
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact Int.cast_injective (α := ℚ) (show (χ.val g : ℤ) = ((ψ.val g : ℤ) : ℚ) from
      DFunLike.congr_fun h g)
  exact (linearIndependent_monoidHom G ℚ).comp f hi

lemma sum [Fintype G] {χ : signs D} (hχ : χ ≠ 1) : ∑ g, weight χ g = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, χ.val k ≠ 1 := by
    by_contra! h
    exact hχ (Subtype.ext (MonoidHom.ext h))
  have hk' := (Int.units_eq_one_or _).resolve_left hk
  have he := Equiv.sum_comp (Equiv.mulLeft k) (weight χ)
  have hh (g : G) : weight χ (k*g) = -weight χ g := by simp [weight,map_mul,hk']
  simp only [Equiv.coe_mulLeft,hh,Finset.sum_neg_distrib] at he
  exact eq_zero_of_neg_eq he

end Signs
end TruthMines.RegulatorFields
