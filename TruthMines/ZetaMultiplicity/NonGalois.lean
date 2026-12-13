module

public import TruthMines.ZetaMultiplicity.Maximal
public import TruthMines.ZetaMultiplicity.Primitive
public import TruthMines.ZetaMultiplicity.OddDensity

/-!
# Multiple zeros in primitive non-Galois extensions

The field of invariants of the projective split torus normalizer
is a primitive non-Galois extension of the field of invariants of
the full group. Its multiple zeros occur at unbounded height.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hq : Fintype.card F % 8 = 7)

include hρ hq

/-- The extension is primitive and non-Galois for every q in the family except seven. -/
theorem primitive (hl : 23 ≤ Fintype.card F) :
    subfield ρ ⊤ ⋖ subfield ρ (D F) ∧
    (letI := (IntermediateField.inclusion (base_le ρ (D F))).toAlgebra
     ¬ Normal (subfield ρ ⊤) (subfield ρ (D F))) :=
  ⟨primitive_of_maximal ρ hρ (maximal (by omega) (by omega)),
    not_normal_of_action ρ hρ (not_normal F)⟩

/-- The zero theorem also applies when q = 7. -/
theorem multiple_zeros (X : ℝ) :
    ∃ z : ℂ, X < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧ zeta (subfield ρ (D F)) z = 0 ∧
      2 ≤ meromorphicOrderAt (zeta (subfield ρ (D F))) z := by
  obtain ⟨z, ht, hl, hu, hm⟩ := unbounded ρ hρ hq X
  have hn : z ≠ 1 := by rintro rfl; simp at hu
  refine ⟨z, ht, hl, hu, by_contra (fun he => ?_), ?_⟩
  · rw [(order_zero_iff _ hn).mpr he] at hm
    omega
  · rw [zeta_order]
    exact WithTop.coe_le_coe.mpr hm

end TruthMines.ZetaMultiplicity.Odd
