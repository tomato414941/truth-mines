module

public import TruthMines.ZetaMultiplicity.Affine

/-!
# Disjoint unions of pieces conjugate into a split torus

A partition of the nonidentity elements into k punctured subgroups
conjugate into the torus gives a positive character identity involving
just k copies of the permutation character on translation cosets.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F] [Fintype F]

/-- Class sums over H can be computed by gluing k subgroups of the
split torus at the identity. Subgroups in this list can repeat. -/
def ToralPieces (H : Subgroup PSL(2,F)) (k : ℕ) : Prop :=
  ∃ C : Fin k → Subgroup PSL(2,F), (∀ i, C i ≤ T F) ∧
    ∀ x, Nat.card H * fixed x H + k * fixed x ⊥ =
      fixed x ⊥ + ∑ i, Nat.card (C i) * fixed x (C i)

variable {H : Subgroup PSL(2,F)} {k : ℕ}

theorem ToralPieces.positive (h : ToralPieces H k) :
    ∃ (A : Fin k → Subgroup PSL(2,F)) (a : Fin k → ℕ),
      ∀ x, Nat.card H * fixed x H + k * fixed x (U F) =
        fixed x ⊥ + ∑ i, a i * fixed x (A i) := by
  obtain ⟨C, hc, hp⟩ := h
  refine ⟨fun i => affine (C i), fun i => Nat.card (C i), fun x => ?_⟩
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => affine_relation (hc i) x)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, one_mul] at he
  specialize hp x
  dsimp only
  omega

/-- Twice the torus order is at least the number of nonzero elements.
This holds also in characteristic two. -/
theorem torus_bound (F : Type*) [Field F] [Fintype F] :
    Fintype.card F ≤ 2 * Nat.card (T F) + 1 := by
  have he := Subgroup.card_ker_mul_card_of_surjective ((proj F).subgroupMap_surjective (Split.torus F))
  have hk : Nat.card ((proj F).subgroupMap (Split.torus F)).ker ≤ 2 := by
    let f : ((proj F).subgroupMap (Split.torus F)).ker → Bool :=
      fun x => decide (x.val.val = 1)
    have hf : Function.Injective f := by
      intro x y heq
      have hx : x.val.val ∈ (proj F).ker := congrArg Subtype.val x.property
      have hy : y.val.val ∈ (proj F).ker := congrArg Subtype.val y.property
      apply Subtype.ext
      apply Subtype.ext
      have hi : x.val.val = 1 ↔ y.val.val = 1 := by simpa [f] using heq
      rcases proj_ker.mp hx with hx | hx
      · exact hx.trans (hi.mp hx).symm
      rcases proj_ker.mp hy with hy | hy
      · exact (hi.mpr hy).trans hy.symm
      exact hx.trans hy.symm
    simpa using Nat.card_le_card_of_injective f hf
  rw [Split.card_field, ← Split.card_torus, ← he]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _

end TruthMines.ZetaMultiplicity.Odd
