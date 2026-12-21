module

public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Cardinality of the residue field of the p-adic integers

The Mathlib residue-field equivalence identifies the residue field of ℤₚ
with ZMod p. This cardinality lemma is shared by reduction and Euler-factor
calculations.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Arith.Local

/-- The residue field of the p-adic integers has cardinality p. -/
theorem natCard_residueField_padicInt (p : ℕ) [Fact p.Prime] :
    Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

end TruthMines.Core.NumberTheory.Arith.Local
