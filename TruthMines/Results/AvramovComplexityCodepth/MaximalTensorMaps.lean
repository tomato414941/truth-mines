module

public import TruthMines.Results.AvramovComplexityCodepth.MaximalImage
public import TruthMines.Results.AvramovComplexityCodepth.TensorComponents

@[expose] public noncomputable section

universe u

namespace TruthMines.Results.AvramovComplexityCodepth

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing
open TruthMines.Results.LocalBettiGrowth
open TruthMines.Results.LocalBettiGrowth.ComplexTensor
open scoped TensorProduct Pointwise

variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem maximalImage_whiskerLeft (H : ModuleCat.{u} R)
    {M N : ModuleCat.{u} R} {f : M ⟶ N} (hf : MaximalImage f) :
    MaximalImage (H ◁ f) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change a ⊗ₜ[R] f.hom b ∈ maximalIdeal R • (⊤ : Submodule R (H ⊗ N))
    refine Submodule.smul_induction_on (hf b) ?_ ?_
    · intro r hr y _
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro y z hy hz
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hy hz
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem maximalImage_whiskerRight (H : ModuleCat.{u} R)
    {M N : ModuleCat.{u} R} {f : M ⟶ N} (hf : MaximalImage f) :
    MaximalImage (f ▷ H) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change f.hom a ⊗ₜ[R] b ∈ maximalIdeal R • (⊤ : Submodule R (N ⊗ H))
    refine Submodule.smul_induction_on (hf a) ?_ ?_
    · intro r hr y _
      rw [← TensorProduct.smul_tmul']
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro y z hy hz
      rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ hy hz
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem maximalImage_tensorHom {K K' L L' : ModuleCat.{u} R}
    (f : K ⟶ K') (g : L ⟶ L') (h : MaximalImage f ∨ MaximalImage g) :
    MaximalImage (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact h.elim (fun hf => maximalImage_comp (maximalImage_whiskerRight L hf) _)
    (fun hg => maximalImage_precomp _ (maximalImage_whiskerLeft K' hg))

/-- The tensor of maps of complexes is termwise maximal-image as soon
as either factor is termwise maximal-image. This proof uses the actual
universal property of the totalized coproduct, including infinite
index sets. -/
theorem maximalImage_tensorMap {K K' L L' : Cpx R} (f : K ⟶ K') (g : L ⟶ L')
    (h : (∀ i, MaximalImage (f.f i)) ∨ (∀ i, MaximalImage (g.f i))) (n : ℤ) :
    MaximalImage ((map f g).f n) := by
  let S : Submodule R ((tensor K' L').X n) := maximalIdeal R • ⊤
  have H (i j : ℤ) (hij : i+j=n) :
      MaximalImage ((f.f i ⊗ₘ g.f j) ≫ inclusion K' L' i j n hij) :=
    maximalImage_comp (maximalImage_tensorHom _ _
      (h.elim (fun hf => Or.inl (hf i)) (fun hg => Or.inr (hg j)))) _
  let q : (tensor K L).X n ⟶ ModuleCat.of R S :=
    HomologicalComplex.mapBifunctorDesc (fun i j hij =>
      ModuleCat.ofHom (((f.f i ⊗ₘ g.f j) ≫ inclusion K' L' i j n hij).hom.codRestrict S
        (H i j hij)))
  have hq : q ≫ ModuleCat.ofHom S.subtype = (map f g).f n := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    change i+j=n at hij
    change (inclusion K L i j n hij ≫ q) ≫ ModuleCat.ofHom S.subtype =
      inclusion K L i j n hij ≫ (map f g).f n
    rw [← componentMap_actual, inclusion_componentMap]
    dsimp [q]
    rw [HomologicalComplex.ι_mapBifunctorDesc]
    rfl
  intro x
  rw [← hq]
  exact (q.hom x).property

end TruthMines.Results.AvramovComplexityCodepth
