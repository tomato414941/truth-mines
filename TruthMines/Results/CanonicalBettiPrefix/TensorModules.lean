module

public import TruthMines.Results.CanonicalBettiPrefix.ExternalTensor
public import TruthMines.Results.CanonicalBettiPrefix.SquareZero

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory ModuleCat Module LocalBettiGrowth IsLocalRing
open scoped TensorProduct

variable (A B : AugAlg)

/-- External tensor products of finite free modules are the actual free
modules on the product of the index sets. -/
def extFreeIso (ι κ : Type) :
    extObj A B (ModuleCat.of A (ι →₀ A)) (ModuleCat.of B (κ →₀ B)) ≅
      ModuleCat.of (A ⊗[ℚ] B) (ι × κ →₀ A ⊗[ℚ] B) := by
  let e := (TensorProduct.congr (restrictionLinearEquiv A (ι →₀ A))
    (restrictionLinearEquiv B (κ →₀ B))).trans
      (finsuppTensorFinsupp ℚ ℚ A B ι κ)
  refine LinearEquiv.toModuleIso { e.toEquiv with map_add' := e.map_add, map_smul' := ?_ }
  intro c z
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [extS_mul]
      ext ⟨i,j⟩
      change e ((a • x) ⊗ₜ[ℚ] (b • y)) (i,j) = (a ⊗ₜ[ℚ] b) * e (x ⊗ₜ[ℚ] y) (i,j)
      simp [e,restrictionLinearEquiv,Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp [smul_add,map_add,hx,hy]
  | add a b ha hb => simp [add_smul,map_add,ha,hb]

/-- The ordinary dual of a finite-dimensional tensor product, with its
standard multiplication action, is the external tensor of the duals. -/
def extCanonicalIso : extObj A B (canonicalModule A) (canonicalModule B) ≅
    canonicalModule (A.tensor B) := by
  let e := (TensorProduct.congr (canonicalQEquiv A) (canonicalQEquiv B)).trans
    ((TensorProduct.dualDistribEquiv ℚ A B).trans (canonicalQEquiv (A.tensor B)).symm)
  refine LinearEquiv.toModuleIso { e.toEquiv with map_add' := e.map_add, map_smul' := ?_ }
  intro c z
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [extS_mul]
      apply canonical_ext (A.tensor B)
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp [canEval]
      | tmul u v =>
        rw [canEval_smul]
        simp [e,canEval,Algebra.TensorProduct.tmul_mul_tmul]
        -- Both sides are evaluation of the two original functionals.
        rfl
      | add u v hu hv => simp [canEval,map_add,hu,hv]
    | add x y hx hy => simp [smul_add,map_add,hx,hy]
  | add a b ha hb => simp [add_smul,map_add,ha,hb]

/-- If the left map has image in the left radical, its external tensor
map has image in the radical of the product algebra. -/
theorem extMap_left_radical {M M' : ModuleCat A} {N N' : ModuleCat B}
    (f : M ⟶ M') (g : N ⟶ N')
    (hf : ∀ x, f x ∈ maximalIdeal A • (⊤ : Submodule A M'))
    (z : extObj A B M N) :
    extMap f g z ∈ maximalIdeal (A.tensor B) • (⊤ : Submodule (A.tensor B) (extObj A B M' N')) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [extMap_tmul]
    refine Submodule.smul_induction_on (hf x) ?_ ?_
    · intro r hr m hm
      have hmem : (r ⊗ₜ[ℚ] (1:B)) ∈ maximalIdeal (A.tensor B) := by
        rw [← (A.tensor B).ker_eq]
        change tensorAug A B (r ⊗ₜ[ℚ] (1:B))=0
        have h : A.ε r=0 := by simpa [← A.ker_eq] using hr
        simp [h]
      have h := Submodule.smul_mem_smul hmem
        (Submodule.mem_top (x:=(show extObj A B M' N' from m ⊗ₜ[ℚ] g y)))
      simpa using h
    · intro u v hu hv
      rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ hu hv
  | add z w hz hw => exact Submodule.add_mem _ (by simpa using hz) (by simpa using hw)

/-- The corresponding right-radical assertion. -/
theorem extMap_right_radical {M M' : ModuleCat A} {N N' : ModuleCat B}
    (f : M ⟶ M') (g : N ⟶ N')
    (hg : ∀ x, g x ∈ maximalIdeal B • (⊤ : Submodule B N'))
    (z : extObj A B M N) :
    extMap f g z ∈ maximalIdeal (A.tensor B) • (⊤ : Submodule (A.tensor B) (extObj A B M' N')) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [extMap_tmul]
    refine Submodule.smul_induction_on (hg y) ?_ ?_
    · intro r hr m hm
      have hmem : ((1:A) ⊗ₜ[ℚ] r) ∈ maximalIdeal (A.tensor B) := by
        rw [← (A.tensor B).ker_eq]
        change tensorAug A B ((1:A) ⊗ₜ[ℚ] r)=0
        have h : B.ε r=0 := by simpa [← B.ker_eq] using hr
        simp [h]
      have h := Submodule.smul_mem_smul hmem
        (Submodule.mem_top (x:=(show extObj A B M' N' from f x ⊗ₜ[ℚ] m)))
      simpa using h
    · intro u v hu hv
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hu hv
  | add z w hz hw => exact Submodule.add_mem _ (by simpa using hz) (by simpa using hw)

/-- Vanishing after reduction modulo the maximal ideal. -/
theorem radical_map_residue_zero (R : AugAlg) {M N : ModuleCat R} (f : M ⟶ N)
    (hf : ∀ x, f x ∈ maximalIdeal R • (⊤ : Submodule R N)) :
    (FiniteMod.residueTensor (R:=R)).map f = 0 := by
  ext z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    change a ⊗ₜ[R] f x = 0
    have h := hf x
    rw [← LinearMap.ker_tensorProductMk] at h
    change (1:ResidueField R) ⊗ₜ[R] f x = 0 at h
    obtain ⟨r,hr⟩ := residue_surjective a
    rw [← hr,← Algebra.smul_def,← TensorProduct.smul_tmul,h,smul_zero]
  | add z w hz hw => simp [map_add,hz,hw]

end TruthMines.Results.CanonicalBettiPrefix
