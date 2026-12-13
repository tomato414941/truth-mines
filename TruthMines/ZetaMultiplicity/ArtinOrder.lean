module

public import TruthMines.ZetaMultiplicity.Saturation

/-!
# Artin orders when the endpoint zeta orders coincide

Pair the Heilbronn character with the given representation. If the
average equals the degree, the character is constant, and the Artin
order is just the zeta order times the dimension of invariants.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

section
variable [(GKrel K L).Normal] [Fintype (GK K ⧸ GKrel K L)]

omit [NumberField K] in
private theorem average {A B : Artin qbar (GK K)} (ha : GKrel K L ≤ A.ρ.ker)
    (hb : GKrel K L ≤ B.ρ.ker) :
    (Nat.card (GK K ⧸ GKrel K L) : qbar) * A.pair B =
    ∑ y : GK K ⧸ GKrel K L, B.character y.out * A.character (y.out)⁻¹ := by
  rw [← pair_quotient _ _ (GKrel K L) ha hb, pair_eq_sum, mul_inv_cancel_left₀]
  · apply Finset.sum_congr rfl
    intro y _
    have he := y.out_eq
    conv_lhs => rw [← he]
    rw [← QuotientGroup.mk_inv, character_quotient, character_quotient]
  · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

variable [ComplexTheory]

theorem pairing (s : ℂ) {A : Artin qbar (GK K)} (ha : GKrel K L ≤ A.ρ.ker) :
    (Nat.card (GK K ⧸ GKrel K L) : qbar) * (A.ordL ∅ s : qbar) =
    ∑ y : GK K ⧸ GKrel K L, theta K L s y.out * A.character (y.out)⁻¹ := by
  rw [(isAdditive_ordL ∅ s).decomp _ _ (contains ha), Int.cast_sum, Finset.mul_sum]
  unfold theta
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mult, pair_comm, ← mul_assoc,
    average ha ((mem_spectrum _).mp hi), ← Irr.character_rep, mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]
    {G : Type} [Group G] [Finite G]

theorem artin_order (e : K ≤ L) (π : GK K →* G) (hπ : Function.Surjective π)
    (hk : GKrel K L = π.ker) {s : ℂ} (hs : s ≠ 1) (he : zetaOrder K s = zetaOrder L s)
    {A : Artin qbar (GK K)} (ha : GKrel K L ≤ A.ρ.ker) :
    A.ordL ∅ s = (Module.finrank qbar A.ρ.invariants : ℤ) * zetaOrder L s := by
  let := normal π hk
  let := Fintype.ofFinite (GK K ⧸ GKrel K L)
  have ht : GKrel K L ≤ (triv qbar (GK K)).ρ.ker := fun _ _ => rfl
  rw [← pair_triv, pair_comm]
  apply Int.cast_injective (α := qbar)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := GK K ⧸ GKrel K L)).ne')
  rw [pairing s ha, Int.cast_mul, Int.cast_natCast, ← mul_assoc, average ha ht, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [saturated e π hπ hk hs he, character_triv, Pi.one_apply, one_mul, mul_comm]

end TruthMines.ZetaMultiplicity.Heilbronn
