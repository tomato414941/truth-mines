import TruthMines.AndrewsCurtisConjecture.FoxAbelianJacobian

/-!
# Exact `s`-Stabilization Isometricity and Two-Sided Nielsen Invariance of the Fox Determinant

Proves that `l1Norm (foxDetAb P)` is:
1. **Isometric under `s`-fold stabilization** (`l1Norm_foxDetAb_stabilizeIter`:
   `l1Norm (foxDetAb (stabilizeIter s P)) = l1Norm (foxDetAb P)` for all `r s : ℕ`);
2. **Invariant under the full two-sided rank-`r` Nielsen group** (`TwoSidedNielsenEquiv`:
   relator inversions `AC1`, right multiplications `AC2`, left multiplications, and arbitrary
   slot permutations, without `AC3` conjugation), together with coordinate Newton-polygon spans.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-- Canonical group embedding `ℤ^r ↪ ℤ^{r+1}` appending `0` on `Fin.last r`. -/
def embedAbGroup (r : ℕ) : AbGroup r →* AbGroup (r + 1) where
  toFun v := Multiplicative.ofAdd (Fin.lastCases (0 : ℤ) (fun i => Multiplicative.toAdd v i))
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext k
    cases k using Fin.lastCases <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    funext k
    cases k using Fin.lastCases <;> simp

lemma embedAbGroup_injective (r : ℕ) : Function.Injective (embedAbGroup r) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  funext i
  have hi := congrFun (congrArg Multiplicative.toAdd h) i.castSucc
  simpa [embedAbGroup] using hi

lemma abHom_embedStabilize (r : ℕ) (w : FreeGroup (Fin r)) :
    abHom (r + 1) (embedStabilize r w) = embedAbGroup r (abHom r w) := by
  have hHom : (abHom (r + 1)).comp (embedStabilize r) = (embedAbGroup r).comp (abHom r) := by
    ext i k
    cases k using Fin.lastCases
    · simp [abHom, embedStabilize, abBasis, embedAbGroup, (Fin.castSucc_ne_last i).symm]
    · rename_i j
      simp [abHom, embedStabilize, abBasis, embedAbGroup, Fin.castSucc_inj]
  exact DFunLike.congr_fun hHom w

lemma foxDerivAb_embedStabilize_castSucc {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) :
    foxDerivAb j.castSucc (embedStabilize r w) =
      MonoidAlgebra.mapDomainAlgHom ℤ ℤ (embedAbGroup r) (foxDerivAb j w) := by
  unfold foxDerivAb abRingHom
  rw [foxDeriv_hom (embedStabilize r) w j.castSucc, map_sum]
  have hTerm : ∀ k : Fin r,
      (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (abHom (r + 1))).toRingHom
        (mapFreeGroupRing (embedStabilize r) (foxDeriv k w) *
          foxDeriv j.castSucc (embedStabilize r (FreeGroup.of k))) =
        if k = j then
          (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (embedAbGroup r))
            ((MonoidAlgebra.mapDomainAlgHom ℤ ℤ (abHom r)) (foxDeriv k w))
        else 0 := by
    intro k
    have hOf : embedStabilize r (FreeGroup.of k) = FreeGroup.of k.castSucc := by
      simp [embedStabilize]
    rw [hOf, foxDeriv_of]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, mul_one]
      change ((MonoidAlgebra.mapDomainAlgHom ℤ ℤ (abHom (r + 1))).comp
          (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (embedStabilize r))) (foxDeriv k w) =
        ((MonoidAlgebra.mapDomainAlgHom ℤ ℤ (embedAbGroup r)).comp
          (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (abHom r))) (foxDeriv k w)
      rw [← MonoidAlgebra.mapDomainAlgHom_comp, ← MonoidAlgebra.mapDomainAlgHom_comp]
      have hComp : (abHom (r + 1)).comp (embedStabilize r) = (embedAbGroup r).comp (abHom r) :=
        MonoidHom.ext (abHom_embedStabilize r)
      rw [hComp]
    · have hkj' : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_inj.mp h)
      simp [hkj, hkj']
  simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

lemma foxDetAb_stabilizePresentation {r : ℕ} (P : BalancedPresentation r) :
    foxDetAb (stabilizePresentation P) =
      MonoidAlgebra.mapDomainAlgHom ℤ ℤ (embedAbGroup r) (foxDetAb P) := by
  unfold foxDetAb
  rw [Matrix.det_succ_row (foxJacobianAb (stabilizePresentation P)) (Fin.last r)]
  have hRow : ∀ j : Fin (r + 1),
      foxJacobianAb (stabilizePresentation P) (Fin.last r) j =
        if j = Fin.last r then 1 else 0 := by
    intro j
    simp [foxJacobianAb, stabilizePresentation, eq_comm]
  have hSum :
      (∑ j : Fin (r + 1),
        (-1) ^ ((Fin.last r : ℕ) + (j : ℕ)) *
          foxJacobianAb (stabilizePresentation P) (Fin.last r) j *
          ((foxJacobianAb (stabilizePresentation P)).submatrix
            (Fin.succAbove (Fin.last r)) j.succAbove).det) =
        ((foxJacobianAb (stabilizePresentation P)).submatrix
          (Fin.succAbove (Fin.last r)) (Fin.succAbove (Fin.last r))).det := by
    rw [Finset.sum_eq_single (Fin.last r)]
    · have hSign : ((-1 : AbGroupRing (r + 1)) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ))) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hSign]
      simp [hRow]
    · intro j _ hj
      simp [hRow, hj]
    · intro hAbs; exact absurd (Finset.mem_univ _) hAbs
  rw [hSum]
  let ϕ := (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (embedAbGroup r)).toRingHom
  change _ = ϕ (foxJacobianAb P).det
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, RingHom.mapMatrix_apply, Matrix.map_apply]
  change foxDerivAb j.castSucc (stabilizePresentation P i.castSucc) = ϕ (foxDerivAb j (P i))
  have hSlot : stabilizePresentation P i.castSucc = embedStabilize r (P i) := by
    simp [stabilizePresentation]
  rw [hSlot]
  exact foxDerivAb_embedStabilize_castSucc j (P i)

theorem l1Norm_foxDetAb_stabilizePresentation {r : ℕ} (P : BalancedPresentation r) :
    l1Norm (foxDetAb (stabilizePresentation P)) = l1Norm (foxDetAb P) := by
  rw [foxDetAb_stabilizePresentation]
  exact l1Norm_mapDomain_of_injective (embedAbGroup r) (embedAbGroup_injective r) (foxDetAb P)

/-- **Exact `s`-Stabilization Isometricity of the Fox Determinant `L¹` Norm**:
`l1Norm (foxDetAb (stabilizeIter s P)) = l1Norm (foxDetAb P)` for all `r s : ℕ`. -/
theorem l1Norm_foxDetAb_stabilizeIter {r : ℕ} (s : ℕ) (P : BalancedPresentation r) :
    l1Norm (foxDetAb (stabilizeIter s P)) = l1Norm (foxDetAb P) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    change l1Norm (foxDetAb (stabilizePresentation (stabilizeIter k P))) = _
    rw [l1Norm_foxDetAb_stabilizePresentation, ih]

/-- Elementary two-sided Nielsen steps on `BalancedPresentation r` (relator inversions `AC1`,
right multiplications `AC2`, left multiplications, and arbitrary slot permutations). -/
inductive TwoSidedNielsenStep {r : ℕ} :
    BalancedPresentation r → BalancedPresentation r → Prop
  | invert (P : BalancedPresentation r) (i : Fin r) :
      TwoSidedNielsenStep P (updateRelator P i (P i)⁻¹)
  | mulRight (P : BalancedPresentation r) (i j : Fin r) (hij : i ≠ j) :
      TwoSidedNielsenStep P (updateRelator P i (P i * P j))
  | mulLeft (P : BalancedPresentation r) (i j : Fin r) (hij : i ≠ j) :
      TwoSidedNielsenStep P (updateRelator P i (P j * P i))
  | permSlots (P : BalancedPresentation r) (σ : Equiv.Perm (Fin r)) :
      TwoSidedNielsenStep P (fun i => P (σ i))

/-- Reflexive-transitive closure of `TwoSidedNielsenStep`. -/
inductive TwoSidedNielsenEquiv {r : ℕ} :
    BalancedPresentation r → BalancedPresentation r → Prop
  | refl (P : BalancedPresentation r) : TwoSidedNielsenEquiv P P
  | step {P Q R : BalancedPresentation r} :
      TwoSidedNielsenStep P Q → TwoSidedNielsenEquiv Q R → TwoSidedNielsenEquiv P R

lemma foxJacobianAb_updateRelator {r : ℕ} (P : BalancedPresentation r) (i : Fin r)
    (w : FreeGroup (Fin r)) :
    foxJacobianAb (updateRelator P i w) =
      (foxJacobianAb P).updateRow i (fun k => foxDerivAb k w) := by
  refine Matrix.ext fun a b => ?_
  by_cases ha : a = i
  · subst ha; simp [foxJacobianAb, updateRelator]
  · simp [foxJacobianAb, updateRelator, ha]

/-- Under every two-sided Nielsen move, `foxDetAb Q` equals `MonoidAlgebra.single m ε * foxDetAb P`
for some `m : AbGroup r` and `ε : ℤ` with `ε.natAbs = 1`. -/
theorem foxDetAb_twoSidedNielsenStep {r : ℕ} {P Q : BalancedPresentation r}
    (hs : TwoSidedNielsenStep P Q) :
    ∃ (m : AbGroup r) (ε : ℤ), ε.natAbs = 1 ∧
      foxDetAb Q = MonoidAlgebra.single m ε * foxDetAb P := by
  cases hs with
  | invert i =>
    refine ⟨abHom r (P i)⁻¹, -1, rfl, ?_⟩
    unfold foxDetAb
    rw [foxJacobianAb_updateRelator]
    have hRow : (fun k => foxDerivAb k (P i)⁻¹) =
        (-abOf (P i)⁻¹) • (foxJacobianAb P i) := by
      funext k
      simp [foxDerivAb_inv, foxJacobianAb, smul_eq_mul, neg_mul]
    rw [hRow, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have hSingle : -abOf (P i)⁻¹ = MonoidAlgebra.single (abHom r (P i)⁻¹) (-1) := by
      rw [abOf_eq_single]
      apply MonoidAlgebra.ext; ext x
      simp [MonoidAlgebra.coeff_single]
    rw [hSingle]
  | mulRight i j hij =>
    refine ⟨1, 1, rfl, ?_⟩
    rw [← MonoidAlgebra.one_def, one_mul]
    unfold foxDetAb
    rw [foxJacobianAb_updateRelator]
    have hRow : (fun k => foxDerivAb k (P i * P j)) =
        foxJacobianAb P i + abOf (P i) • foxJacobianAb P j := by
      funext k
      simp [foxDerivAb_mul, foxJacobianAb, smul_eq_mul]
    rw [hRow]
    exact Matrix.det_updateRow_add_smul_self (foxJacobianAb P) hij (abOf (P i))
  | mulLeft i j hij =>
    refine ⟨abHom r (P j), 1, rfl, ?_⟩
    unfold foxDetAb
    rw [foxJacobianAb_updateRelator]
    have hRow : (fun k => foxDerivAb k (P j * P i)) =
        foxJacobianAb P j + abOf (P j) • foxJacobianAb P i := by
      funext k
      simp [foxDerivAb_mul, foxJacobianAb, smul_eq_mul]
    rw [hRow, Matrix.det_updateRow_add,
      Matrix.det_updateRow_eq_zero hij.symm, zero_add,
      Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, abOf_eq_single]
  | permSlots σ =>
    have hAbs : ((Equiv.Perm.sign σ : ℤˣ) : ℤ).natAbs = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hNeg
      · rw [h1]; rfl
      · rw [hNeg]; rfl
    refine ⟨1, ((Equiv.Perm.sign σ : ℤˣ) : ℤ), hAbs, ?_⟩
    unfold foxDetAb
    have hSub : foxJacobianAb (fun i => P (σ i)) = (foxJacobianAb P).submatrix σ id := rfl
    rw [hSub, Matrix.det_permute]
    have hCast : ((Equiv.Perm.sign σ : ℤˣ) : AbGroupRing r) =
        MonoidAlgebra.single 1 ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hNeg
      · rw [h1]; simp [MonoidAlgebra.one_def]
      · rw [hNeg]
        apply MonoidAlgebra.ext; ext x
        simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
    rw [hCast]

/-- **Exact Two-Sided Nielsen Invariance of `l1Norm (foxDetAb P)`**:
For any rank `r : ℕ`, if `TwoSidedNielsenEquiv P Q`, then
`l1Norm (foxDetAb P) = l1Norm (foxDetAb Q)`. -/
theorem l1Norm_foxDetAb_twoSidedNielsenEquiv {r : ℕ} {P Q : BalancedPresentation r}
    (h : TwoSidedNielsenEquiv P Q) :
    l1Norm (foxDetAb P) = l1Norm (foxDetAb Q) := by
  induction h with
  | refl _ => rfl
  | step hs _ ih =>
    obtain ⟨m, ε, hε, hDet⟩ := foxDetAb_twoSidedNielsenStep hs
    rw [← ih, hDet, l1Norm_single_unit_mul m hε]

/-- **Universal Stabilized Two-Sided Nielsen Obstruction Theorem**:
If `l1Norm (foxDetAb P) ≠ 1`, then for **every** stabilization count `s : ℕ` and **every**
free-group automorphism `φ : MulAut (FreeGroup (Fin (r + s)))`, `stabilizeIter s P` is **not**
two-sided Nielsen-equivalent to `applyAut φ (trivialPresentation (r + s))` (i.e., genuine `AC3`
conjugation moves are algebraically mandatory even after arbitrary stabilization). -/
theorem not_twoSidedNielsenEquiv_stabilizeIter_applyAut_trivialPresentation {r : ℕ}
    {P : BalancedPresentation r} (hNorm : l1Norm (foxDetAb P) ≠ 1)
    (s : ℕ) (φ : MulAut (FreeGroup (Fin (r + s)))) :
    ¬ TwoSidedNielsenEquiv (stabilizeIter s P)
        (applyAut φ (trivialPresentation (r + s))) := by
  intro hEqv
  have hEq := l1Norm_foxDetAb_twoSidedNielsenEquiv hEqv
  rw [l1Norm_foxDetAb_stabilizeIter, l1Norm_foxDetAb_applyAut_trivialPresentation] at hEq
  exact hNorm hEq

end
end TruthMines.AndrewsCurtisConjecture
