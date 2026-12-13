module

public import TruthMines.ZetaMultiplicity.CharacterMass
public import TruthMines.ZetaMultiplicity.SplitTorus
import all TruthMines.ZetaMultiplicity.SplitTorus
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp

/-!
# Linear characters of the Borel and the dihedral normalizer

The regular character in even characteristic admits a positive
rational expansion in these monomial characters. We prove the dual
identity by testing against an arbitrary class function.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

open Heilbronn

namespace Heilbronn

variable {X : Type} [CommGroup X] [Finite X]

theorem card_dual : Nat.card (Dual X) = Nat.card X :=
  CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity X qbar

noncomputable scoped instance dualFintype (X : Type) [CommGroup X] [Finite X] :
    Fintype (Dual X) := by
  let := Fintype.ofFinite X
  exact Fintype.ofEquiv X
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity X qbar).some.symm.toEquiv

theorem dual_sum (x : X) :
    (∑ χ : Dual X, (χ x⁻¹ : qbar)) = if x = 1 then (Nat.card X : qbar) else 0 := by
  have he : x ∈ common (MonoidHom.id (Dual X)) ↔ x = 1 := by
    rw [mem_common]
    constructor
    · intro h
      by_contra hn
      obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity X qbar hn
      exact hχ (h χ)
    · rintro rfl χ; exact map_one _
  simpa only [MonoidHom.id_apply, he, card_dual] using
    orthogonal (MonoidHom.id (Dual X)) x

end Heilbronn

namespace Split

variable {F : Type} [Field F]

private theorem diagonal_upper (g : borel F) {a : Fˣ} {b : F} (h : upper a b = g.val) :
    g.property.choose = a := by
  obtain ⟨c, hc⟩ := g.property.choose_spec
  exact (upper_inj (hc.trans h.symm)).1

def projection (F : Type) [Field F] : borel F →* Fˣ where
  toFun g := g.property.choose
  map_one' := by exact diagonal_upper 1 upper_one
  map_mul' := by
    rintro ⟨_, a, b, rfl⟩ ⟨_, c, d, rfl⟩
    rw [diagonal_upper ⟨upper a b,a,b,rfl⟩ (a := a) (b := b) rfl,
      diagonal_upper ⟨upper c d,c,d,rfl⟩ (a := c) (b := d) rfl]
    exact diagonal_upper _ (upper_mul a c b d).symm

def lift (F : Type) [Field F] : Dual Fˣ →* Dual (borel F) where
  toFun χ := χ.comp (projection F)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem projection_upper (a : Fˣ) (b : F) :
    projection F ⟨upper a b, a, b, rfl⟩ = a :=
  by exact diagonal_upper _ (b := b) rfl

def parity (g : SL(2,F)) : qbar := if g ∈ torus F then 1 else -1

private theorem parity_upper (a : Fˣ) : parity (upper a 0) = 1 :=
  ite_eq_left (show upper a 0 ∈ torus F from ⟨a,rfl⟩)

private theorem parity_anti (a : Fˣ) : parity (anti a) = -1 := by
  apply ite_eq_right
  rintro ⟨x, hx⟩
  exact upper_ne_anti x a hx

def reflection (F : Type) [Field F] : dihedral F →* qbar where
  toFun g := parity g.val
  map_one' := ite_eq_left (torus F).one_mem
  map_mul' := by
    rintro ⟨_, (⟨a,rfl⟩|⟨a,rfl⟩)⟩ ⟨_, (⟨b,rfl⟩|⟨b,rfl⟩)⟩ <;>
      simp only [Subgroup.coe_mul, upper_mul, mul_zero, zero_mul, add_zero, upper_anti,
        anti_upper, anti_mul, parity_upper, parity_anti] <;> simp

variable [Fintype F] (v : SL(2,F) → qbar)

def principal (χ : Dual Fˣ) : qbar :=
  coeff (v ∘ (borel F).subtype) ((Units.coeHom qbar).comp (lift F χ))

theorem principal_sum (χ : Dual Fˣ) :
    (Nat.card (borel F) : qbar) * principal v χ =
      ∑ a : Fˣ, ∑ b : F, v (upper a b) * (χ a⁻¹ : qbar) := by
  have h : (Nat.card (borel F) : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [principal, coeff, mul_inv_cancel_left₀ h, ← Equiv.sum_comp borelEquiv,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change v (upper a b) * (χ (projection F (⟨upper a b,a,b,rfl⟩ : borel F)⁻¹) : qbar) = _
  rw [map_inv, projection_upper]

theorem principal_total :
    (Fintype.card F : qbar) * (∑ χ, principal v χ) = ∑ b : F, v (upper 1 b) := by
  have ht : (Fintype.card Fˣ : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ ht
  rw [← mul_assoc, ← Nat.cast_mul, ← card_borel, mul_sum]
  simp_rw [principal_sum]
  rw [sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Dual Fˣ))) (t := (univ : Finset F))]
  simp_rw [← mul_sum, dual_sum]
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [Nat.card_eq_fintype_card, mul_comm, mul_sum]
  · intro a _ ha; simp [ha]

theorem reflection_sum :
    (2 * Fintype.card Fˣ : qbar) * coeff (v ∘ (dihedral F).subtype) (reflection F) =
      (∑ a : Fˣ, v (upper a 0)) - ∑ a : Fˣ, v (anti a) := by
  have h : (Nat.card (dihedral F) : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [show (2 * Fintype.card Fˣ : qbar) = Nat.card (dihedral F) by
    rw [card_dihedral]; push_cast; rfl, coeff, mul_inv_cancel_left₀ h,
    ← Equiv.sum_comp dihedralEquiv, Fintype.sum_sum_type]
  have hs (g : dihedral F) : reflection F g⁻¹ = parity g.val := by
    change parity g.val⁻¹ = _
    simp [parity]
  simp_rw [hs]
  change (∑ a : Fˣ, v (upper a 0) * parity (upper a 0)) +
    (∑ a : Fˣ, v (anti a) * parity (anti a)) = _
  simp [parity_upper, parity_anti, sub_eq_add_neg]

end Split
end TruthMines.ZetaMultiplicity
