module

public import TruthMines.CompoundBilinearConvexity.CompoundIdentity

/-! # Slicing full subset coefficient vectors by the added labels -/

@[expose] public section

namespace TruthMines.CompoundBilinearConvexity

open Matrix Finset
open scoped BigOperators

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private lemma subset_sum_slices (f : Finset (α ⊕ β) → ℝ) :
    (∑ K, f K) = ∑ S : Finset β, ∑ I : Finset α, f (I.disjSum S) := by
  rw [← Equiv.sum_comp (Finset.sumEquiv.symm.toEquiv : Finset α × Finset β ≃ _) f,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem compoundPair_slices (U : Matrix α α ℂ) (x y : Finset (α ⊕ β) → ℝ) :
    compoundPair (Matrix.fromBlocks U 0 0 (1 : Matrix β β ℂ)) x y =
      ∑ S : Finset β, compoundPair U (fun I => x (I.disjSum S)) (fun J => y (J.disjSum S)) := by
  unfold compoundPair
  rw [subset_sum_slices]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro I _
  rw [subset_sum_slices]
  simp_rw [compoundEntry_identity]
  simp [mul_ite, ite_mul, Finset.sum_ite_irrel]

private theorem image_disjSum (p : Equiv.Perm α) (I : Finset α) (S : Finset β) :
    (I.disjSum S).map (Equiv.sumCongr p (Equiv.refl β)).toEmbedding =
      (I.map p.toEmbedding).disjSum S := by
  ext z
  cases z with
  | inl a => simp [Finset.mem_map_equiv]
  | inr b => simp [Finset.mem_map_equiv]

theorem permutationPair_slices (p : Equiv.Perm α) (x y : Finset (α ⊕ β) → ℝ) :
    permutationPair (Equiv.sumCongr p (Equiv.refl β)) x y =
      ∑ S : Finset β, permutationPair p (fun I => x (I.disjSum S)) (fun J => y (J.disjSum S)) := by
  unfold permutationPair
  rw [subset_sum_slices]
  simp only [image_disjSum]

private theorem old_image (p : Equiv.Perm (α ⊕ β)) (hp : ∀ b : β, p (.inr b) = .inr b)
    (a : α) : ∃ a' : α, p (.inl a) = .inl a' := by
  cases he : p (.inl a) with
  | inl a' => exact ⟨a', rfl⟩
  | inr b =>
    have bad : (Sum.inl a : α ⊕ β) = Sum.inr b := p.injective (he.trans (hp b).symm)
    cases bad

private noncomputable def oldMap (p : Equiv.Perm (α ⊕ β)) (hp : ∀ b : β, p (.inr b) = .inr b)
    (a : α) : α := Classical.choose (old_image p hp a)

private theorem oldMap_spec (p : Equiv.Perm (α ⊕ β)) (hp : ∀ b : β, p (.inr b) = .inr b)
    (a : α) : p (.inl a) = .inl (oldMap p hp a) := Classical.choose_spec (old_image p hp a)

/-- A genuine ambient permutation fixing every added point is exactly a lifted old permutation. -/
theorem fixing_is_lift (p : Equiv.Perm (α ⊕ β)) (hp : ∀ b : β, p (.inr b) = .inr b) :
    ∃ q : Equiv.Perm α, p = Equiv.sumCongr q (Equiv.refl β) := by
  have hs (b : β) : p.symm (.inr b) = .inr b := (congrArg p.symm (hp b).symm).trans
    (p.symm_apply_apply _)
  let q : Equiv.Perm α :=
    { toFun := oldMap p hp
      invFun := oldMap p.symm hs
      left_inv := fun a => Sum.inl.inj <| calc
        Sum.inl (oldMap p.symm hs (oldMap p hp a)) = p.symm (.inl (oldMap p hp a)) :=
          (oldMap_spec p.symm hs _).symm
        _ = p.symm (p (.inl a)) := congrArg p.symm (oldMap_spec p hp a).symm
        _ = Sum.inl a := p.symm_apply_apply _
      right_inv := fun a => Sum.inl.inj <| calc
        Sum.inl (oldMap p hp (oldMap p.symm hs a)) = p (.inl (oldMap p.symm hs a)) :=
          (oldMap_spec p hp _).symm
        _ = p (p.symm (.inl a)) := congrArg p (oldMap_spec p.symm hs a).symm
        _ = Sum.inl a := p.apply_symm_apply _ }
  refine ⟨q, ?_⟩
  ext z
  cases z with
  | inl a => exact oldMap_spec p hp a
  | inr b => exact hp b

end TruthMines.CompoundBilinearConvexity
