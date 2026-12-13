module

public import TruthMines.ZetaMultiplicity.FiniteCharacter
public import TruthMines.ZetaMultiplicity.MassAlgebra
import Mathlib.Tactic.FieldSimp

/-!
# Counting zeros detected by a set of linear characters

Let H be a subgroup of automorphisms of a number field M. A finite
set of linear characters of H closed under replacing a character
by another generator of the same cyclic group has total leading
coefficient equal to its size times [M:ℚ]/|H|. This follows by
orthogonality and inversion over the subgroups of the character group.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {G H X M : Type} [Group G] [Group H] [Group X] [Field M] [NumberField M]

abbrev Dual (H : Type) [Group H] := H →* (↥qbar)ˣ

def weight [Fintype H] (v : H → qbar) (χ : Dual H) : ℤ :=
  if h : ∃ n : ℕ, coeff v ((Units.coeHom qbar).comp χ) = n then h.choose else 0

theorem weight_nonneg [Fintype H] (v : H → qbar) (χ : Dual H) : 0 ≤ weight v χ := by
  unfold weight
  split <;> simp

theorem weight_cast [Fintype H] {v : G → qbar} (hv : Positive v)
    {i : H →* G} (hi : Function.Injective i) (χ : Dual H) :
    (weight (v ∘ i) χ : qbar) = coeff (v ∘ i) ((Units.coeHom qbar).comp χ) := by
  have h := hv i hi ((Units.coeHom qbar).comp χ)
  rw [weight, dite_eq_left h, Int.cast_natCast, ← h.choose_spec]

def common (φ : X →* Dual H) : Subgroup H := ⨅ x, (φ x).ker

theorem mem_common {φ : X →* Dual H} {y : H} :
    y ∈ common φ ↔ ∀ x, φ x y = 1 := by simp [common, Subgroup.mem_iInf]

theorem orthogonal [Fintype X] (φ : X →* Dual H) (y : H) :
    (∑ x, (φ x y⁻¹ : qbar)) = if y ∈ common φ then (Nat.card X : qbar) else 0 := by
  let f : X →* qbar :=
    { toFun := fun x => φ x y⁻¹
      map_one' := by simp
      map_mul' := fun x z => by simp }
  have he : f = 1 ↔ y ∈ common φ := by
    rw [← (common φ).inv_mem_iff, mem_common, DFunLike.ext_iff]
    simp [f]
  change ∑ x, f x = _
  rw [sum_hom_units, Nat.card_eq_fintype_card, he]
  split <;> simp

variable [Fintype H] [Fintype X] {ρ : G →* Gal(M/ℚ)} {s : ℂ} {v : G → qbar}

theorem Local.weight_sum (hv : Local ρ s v) {i : H →* G} (hi : Function.Injective i)
    (φ : X →* Dual H) :
    (Nat.card H : ℤ) * ∑ x, weight (v ∘ i) (φ x) =
    (Nat.card X * Nat.card (common φ) : ℕ) * multiplicity (subfield ρ ((common φ).map i)) s := by
  have hh : (Nat.card H : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc : (Nat.card (common φ) : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have ha := hv.fixed (i.comp (common φ).subtype) (hi.comp Subtype.val_injective)
  rw [MonoidHom.range_comp, Subgroup.subtype_range] at ha
  apply Int.cast_injective (α := qbar)
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_sum, ← ha,
    Nat.cast_mul, mul_assoc]
  simp_rw [weight_cast hv.positive hi, coeff]
  rw [← mul_sum, mul_inv_cancel_left₀ hh, mul_inv_cancel_left₀ hc, sum_comm]
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.one_apply, mul_one]
  simp_rw [← mul_sum, orthogonal]
  rw [mul_sum]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro y hy
    simp [show y ∉ common φ from fun h => hy ⟨⟨y,h⟩,rfl⟩]
  · intro y
    rw [ite_eq_left y.property, mul_comm]
    rfl

variable [Finite G] (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (v : ℂ → G → qbar) (hv : ∀ s, Local ρ s (v s))

include hρ hv in
theorem character_mass (i : H →* G) (hi : Function.Injective i)
    (φ : X →* Dual H) (S : Finset X)
    (hs : ∀ x ∈ S, ∀ y, Subgroup.zpowers y = Subgroup.zpowers x → y ∈ S) :
    HasMass (fun s => ∑ x ∈ S, weight (v s ∘ i) (φ x))
      ((S.card : ℝ) * (Module.finrank ℚ M / (Nat.card H : ℝ))) := by
  apply HasMass.of_subgroups (fun x s => weight (v s ∘ i) (φ x)) _ S hs
  intro D
  let ψ := φ.comp D.subtype
  have h := (HasMass.fixedField ρ hρ ((common ψ).map i)).mul (Nat.card D * Nat.card (common ψ))
  apply HasMass.of_mul (Nat.card_pos (α := H))
  rw [show (fun s => (Nat.card H : ℤ) * ∑ x : D, weight (v s ∘ i) (φ x)) = _
    from funext (fun s => (hv s).weight_sum hi ψ)]
  convert h using 1
  rw [Subgroup.card_map_of_injective hi, Nat.cast_mul]
  have hc : (0 : ℝ) < Nat.card (common ψ) := by exact_mod_cast Nat.card_pos
  have hh : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  field_simp

end TruthMines.ZetaMultiplicity.Heilbronn
