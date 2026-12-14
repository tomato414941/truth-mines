import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Basic
import TruthMines.AndrewsCurtisConjecture.ChiralValleyTwistedBSX2

/-!
# Non-Abelian Fox Free-Differential Calculus and Birman's Jacobian Invertibility Theorem

Formalizes Fox's non-abelian free-differential calculus (`Fox 1953`, *Ann. of Math.* 57) over the
integral group ring `MonoidAlgebra ℤ (FreeGroup (Fin r))` (`ℤ[F_r]`) in arbitrary rank `r : ℕ`,
together with Birman's non-abelian Jacobian matrix invertibility criterion (`Birman 1974`,
*Ann. of Math.* 99) for free-group automorphisms:

1. **`foxDeriv (j : Fin r) : FreeGroup (Fin r) → MonoidAlgebra ℤ (FreeGroup (Fin r))`**:
   Constructed directly on the quotient `FreeGroup (Fin r)` via `FreeGroup.lift` into the
   semidirect product group `FoxPair r = FreeGroup (Fin r) ⋉ ℤ[FreeGroup (Fin r)]`.
2. **Exact Non-Abelian Fox Identities**:
   - `foxDeriv_mul`: `∂_j (u * v) = ∂_j u + u · ∂_j v`
   - `foxDeriv_inv`: `∂_j (u⁻¹) = - u⁻¹ · ∂_j u`
   - `foxDeriv_conj`: `∂_j (g * u * g⁻¹) = g · ∂_j u + (1 - g * u * g⁻¹) · ∂_j g`
     (isolating the exact non-abelian `AC3` conjugation defect `(1 - g * u * g⁻¹) · ∂_j g`).
3. **Fundamental Theorem of Fox Free-Differential Calculus (`fox_fundamental_identity`)**:
   `∑ j : Fin r, foxDeriv j w * (of (FreeGroup.of j) - 1) = of w - 1` for every `w : FreeGroup (Fin r)`.
4. **Non-Abelian Fox Chain Rule (`foxDeriv_hom`) & Birman's Jacobian Invertibility Theorem
   (`foxJacobian_applyAut_mul_inv`, `foxJacobian_inv_mul_applyAut`)**:
   For every homomorphism `φ : FreeGroup (Fin r) →* FreeGroup (Fin s)` and `w : FreeGroup (Fin r)`,
   `∂_k (φ w) = ∑ j : Fin r, φ_*(∂_j w) * ∂_k (φ x_j)`. Specializing to `φ : MulAut (FreeGroup (Fin r))`
   proves that `foxJacobian (applyAut φ (trivialPresentation r))` is two-sided invertible in
   `Matrix (Fin r) (Fin r) (MonoidAlgebra ℤ (FreeGroup (Fin r)))`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-- Shorthand for the non-abelian integral group ring `ℤ[FreeGroup (Fin r)]`. -/
abbrev FreeGroupRing (r : ℕ) := MonoidAlgebra ℤ (FreeGroup (Fin r))

/-- Canonical group-ring embedding `g ↦ 1 · g` into `ℤ[FreeGroup (Fin r)]`. -/
def fgOf {r : ℕ} (g : FreeGroup (Fin r)) : FreeGroupRing r :=
  MonoidAlgebra.of ℤ (FreeGroup (Fin r)) g

@[simp] lemma fgOf_one (r : ℕ) : fgOf (1 : FreeGroup (Fin r)) = 1 :=
  map_one (MonoidAlgebra.of ℤ (FreeGroup (Fin r)))

@[simp] lemma fgOf_mul {r : ℕ} (u v : FreeGroup (Fin r)) :
    fgOf (u * v) = fgOf u * fgOf v :=
  map_mul (MonoidAlgebra.of ℤ (FreeGroup (Fin r))) u v

lemma fgOf_inv_mul {r : ℕ} (u : FreeGroup (Fin r)) :
    fgOf u⁻¹ * fgOf u = 1 := by
  rw [← fgOf_mul, inv_mul_cancel, fgOf_one]

lemma fgOf_mul_inv {r : ℕ} (u : FreeGroup (Fin r)) :
    fgOf u * fgOf u⁻¹ = 1 := by
  rw [← fgOf_mul, mul_inv_cancel, fgOf_one]

/-- Semidirect product `FreeGroup (Fin r) ⋉ ℤ[FreeGroup (Fin r)]` encoding 1-cocycles `(g, d)` with
group law `(g₁, d₁) * (g₂, d₂) = (g₁ * g₂, d₁ + g₁ · d₂)`. -/
@[ext]
structure FoxPair (r : ℕ) where
  g : FreeGroup (Fin r)
  d : FreeGroupRing r

instance (r : ℕ) : One (FoxPair r) where
  one := ⟨1, 0⟩

instance (r : ℕ) : Mul (FoxPair r) where
  mul p q := ⟨p.g * q.g, p.d + fgOf p.g * q.d⟩

instance (r : ℕ) : Inv (FoxPair r) where
  inv p := ⟨p.g⁻¹, -(fgOf p.g⁻¹ * p.d)⟩

@[simp] lemma FoxPair.one_g (r : ℕ) : (1 : FoxPair r).g = 1 := rfl
@[simp] lemma FoxPair.one_d (r : ℕ) : (1 : FoxPair r).d = 0 := rfl
@[simp] lemma FoxPair.mul_g {r : ℕ} (p q : FoxPair r) : (p * q).g = p.g * q.g := rfl
@[simp] lemma FoxPair.mul_d {r : ℕ} (p q : FoxPair r) :
    (p * q).d = p.d + fgOf p.g * q.d := rfl
@[simp] lemma FoxPair.inv_g {r : ℕ} (p : FoxPair r) : p⁻¹.g = p.g⁻¹ := rfl
@[simp] lemma FoxPair.inv_d {r : ℕ} (p : FoxPair r) :
    p⁻¹.d = -(fgOf p.g⁻¹ * p.d) := rfl

instance (r : ℕ) : Group (FoxPair r) where
  mul_assoc a b c := by
    refine FoxPair.ext (mul_assoc a.g b.g c.g) ?_
    simp only [FoxPair.mul_d, FoxPair.mul_g, fgOf_mul, mul_add, mul_assoc, add_assoc]
  one_mul a := by
    refine FoxPair.ext (one_mul a.g) ?_
    simp
  mul_one a := by
    refine FoxPair.ext (mul_one a.g) ?_
    simp
  inv_mul_cancel a := by
    refine FoxPair.ext (inv_mul_cancel a.g) ?_
    simp only [FoxPair.mul_d, FoxPair.inv_d, FoxPair.inv_g, FoxPair.one_d]
    exact neg_add_cancel (fgOf a.g⁻¹ * a.d)

/-- Generator lift into `FoxPair r` isolating partial derivative with respect to `x_j`. -/
def foxPairHom {r : ℕ} (j : Fin r) : FreeGroup (Fin r) →* FoxPair r :=
  FreeGroup.lift fun k : Fin r => ⟨FreeGroup.of k, if k = j then 1 else 0⟩

lemma foxPairHom_g {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) :
    (foxPairHom j w).g = w := by
  let projG : FoxPair r →* FreeGroup (Fin r) :=
    { toFun := FoxPair.g, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hEq : projG.comp (foxPairHom j) = MonoidHom.id (FreeGroup (Fin r)) := by
    ext k
    simp [projG, foxPairHom]
  exact DFunLike.congr_fun hEq w

/-- **Fox Free Partial Derivative** `∂w / ∂x_j ∈ ℤ[FreeGroup (Fin r)]`. -/
def foxDeriv {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) : FreeGroupRing r :=
  (foxPairHom j w).d

@[simp] lemma foxDeriv_one {r : ℕ} (j : Fin r) :
    foxDeriv j (1 : FreeGroup (Fin r)) = 0 := by
  change (foxPairHom j 1).d = 0
  rw [map_one]
  rfl

@[simp] lemma foxDeriv_of {r : ℕ} (j k : Fin r) :
    foxDeriv j (FreeGroup.of k) = if k = j then 1 else 0 := by
  simp [foxDeriv, foxPairHom]

/-- **Non-Abelian Fox Leibniz Rule**: `∂_j (u * v) = ∂_j u + u · ∂_j v` in `ℤ[F_r]`. -/
theorem foxDeriv_mul {r : ℕ} (j : Fin r) (u v : FreeGroup (Fin r)) :
    foxDeriv j (u * v) = foxDeriv j u + fgOf u * foxDeriv j v := by
  change (foxPairHom j (u * v)).d = _
  rw [map_mul]
  simp [foxDeriv, foxPairHom_g]

/-- **Non-Abelian Fox Inverse Rule**: `∂_j (u⁻¹) = - u⁻¹ · ∂_j u` in `ℤ[F_r]`. -/
theorem foxDeriv_inv {r : ℕ} (j : Fin r) (u : FreeGroup (Fin r)) :
    foxDeriv j u⁻¹ = -(fgOf u⁻¹ * foxDeriv j u) := by
  change (foxPairHom j u⁻¹).d = _
  rw [map_inv]
  simp [foxDeriv, foxPairHom_g]

/-- **Exact Non-Abelian Fox Conjugation Defect Identity (`AC3`)**:
`∂_j (g * u * g⁻¹) = g · ∂_j u + (1 - g * u * g⁻¹) · ∂_j g` in `ℤ[F_r]`. -/
theorem foxDeriv_conj {r : ℕ} (j : Fin r) (g u : FreeGroup (Fin r)) :
    foxDeriv j (g * u * g⁻¹) =
      fgOf g * foxDeriv j u + (1 - fgOf (g * u * g⁻¹)) * foxDeriv j g := by
  rw [foxDeriv_mul, foxDeriv_mul, foxDeriv_inv]
  simp only [fgOf_mul, mul_neg, sub_mul, one_mul]
  have hCancel :
      fgOf g * fgOf u * (fgOf g⁻¹ * foxDeriv j g) =
        fgOf g * fgOf u * fgOf g⁻¹ * foxDeriv j g := by
    simp only [mul_assoc]
  rw [hCancel]
  abel

/-- **Fundamental Theorem of Fox Free-Differential Calculus**:
`∑ j : Fin r, (∂_j w) * (x_j - 1) = w - 1` in `ℤ[FreeGroup (Fin r)]`. -/
theorem fox_fundamental_identity {r : ℕ} (w : FreeGroup (Fin r)) :
    (∑ j : Fin r, foxDeriv j w * (fgOf (FreeGroup.of j) - 1)) = fgOf w - 1 := by
  induction w using FreeGroup.induction_on with
  | one =>
    simp
  | of k =>
    simp only [foxDeriv_of, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  | inv_of k _ =>
    have hInv : ∀ j : Fin r,
        foxDeriv j (FreeGroup.of k)⁻¹ * (fgOf (FreeGroup.of j) - 1) =
          if k = j then -(fgOf (FreeGroup.of k)⁻¹) * (fgOf (FreeGroup.of j) - 1) else 0 := by
      intro j
      rw [foxDeriv_inv, foxDeriv_of]
      split_ifs <;> simp
    simp only [hInv, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul, mul_sub,
      fgOf_inv_mul, mul_one]
    abel
  | mul u v ihU ihV =>
    simp only [foxDeriv_mul, add_mul, Finset.sum_add_distrib, ihU]
    have hPull :
        (∑ x : Fin r, fgOf u * foxDeriv x v * (fgOf (FreeGroup.of x) - 1)) =
          fgOf u * (∑ x : Fin r, foxDeriv x v * (fgOf (FreeGroup.of x) - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [mul_assoc]
    rw [hPull, ihV, fgOf_mul, mul_sub, mul_one]
    abel

/-- Group-ring homomorphism `φ_* : ℤ[F_r] →+* ℤ[F_s]` induced by `φ : F_r →* F_s`. -/
def mapFreeGroupRing {r s : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin s)) :
    FreeGroupRing r →+* FreeGroupRing s :=
  (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ).toRingHom

@[simp] lemma mapFreeGroupRing_fgOf {r s : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin s))
    (g : FreeGroup (Fin r)) :
    mapFreeGroupRing φ (fgOf g) = fgOf (φ g) := by
  simp [mapFreeGroupRing, fgOf]

lemma mapFreeGroupRing_id (r : ℕ) (x : FreeGroupRing r) :
    mapFreeGroupRing (MonoidHom.id (FreeGroup (Fin r))) x = x := by
  change (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (MonoidHom.id (FreeGroup (Fin r)))) x = x
  rw [MonoidAlgebra.mapDomainAlgHom_id]
  rfl

/-- **Non-Abelian Fox Chain Rule**:
For any homomorphism `φ : F_r →* F_s`, `w : F_r`, and `k : Fin s`,
`∂_k (φ w) = ∑ j : Fin r, φ_*(∂_j w) * ∂_k (φ x_j)`. -/
theorem foxDeriv_hom {r s : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin s))
    (w : FreeGroup (Fin r)) (k : Fin s) :
    foxDeriv k (φ w) =
      ∑ j : Fin r, mapFreeGroupRing φ (foxDeriv j w) * foxDeriv k (φ (FreeGroup.of j)) := by
  induction w using FreeGroup.induction_on with
  | one =>
    simp
  | of i =>
    have hTerm : ∀ j : Fin r,
        mapFreeGroupRing φ (foxDeriv j (FreeGroup.of i)) * foxDeriv k (φ (FreeGroup.of j)) =
          if i = j then foxDeriv k (φ (FreeGroup.of j)) else 0 := by
      intro j
      rw [foxDeriv_of]
      split_ifs <;> simp
    simp only [hTerm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | inv_of i _ =>
    rw [map_inv, foxDeriv_inv]
    have hTerm : ∀ j : Fin r,
        mapFreeGroupRing φ (foxDeriv j (FreeGroup.of i)⁻¹) * foxDeriv k (φ (FreeGroup.of j)) =
          if i = j then -(fgOf (φ (FreeGroup.of i))⁻¹ * foxDeriv k (φ (FreeGroup.of j))) else 0 := by
      intro j
      rw [foxDeriv_inv, foxDeriv_of]
      split_ifs with hij
      · subst hij
        simp [neg_mul]
      · simp
    simp only [hTerm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | mul u v ihU ihV =>
    rw [map_mul, foxDeriv_mul, ihU, ihV]
    simp only [foxDeriv_mul, map_add, map_mul, mapFreeGroupRing_fgOf, add_mul,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]

/-- The `r × r` non-abelian Fox Jacobian matrix `(∂(P i) / ∂x_j)` over `ℤ[FreeGroup (Fin r)]`. -/
def foxJacobian {r : ℕ} (P : BalancedPresentation r) :
    Matrix (Fin r) (Fin r) (FreeGroupRing r) :=
  fun i j => foxDeriv j (P i)

@[simp] lemma foxJacobian_trivialPresentation (r : ℕ) :
    foxJacobian (trivialPresentation r) = (1 : Matrix (Fin r) (Fin r) (FreeGroupRing r)) := by
  refine Matrix.ext fun i j => ?_
  simp [foxJacobian, trivialPresentation, Matrix.one_apply]

/-- Entrywise action of `φ_* : ℤ[F_r] →+* ℤ[F_s]` on matrices. -/
def mapFoxMatrix {r s : ℕ} (φ : FreeGroup (Fin r) →* FreeGroup (Fin s))
    (M : Matrix (Fin r) (Fin r) (FreeGroupRing r)) :
    Matrix (Fin r) (Fin r) (FreeGroupRing s) :=
  fun i j => mapFreeGroupRing φ (M i j)

/-- **Matrix Form of the Non-Abelian Fox Chain Rule**:
`J(applyAut φ P) = φ_*(J(P)) * J(applyAut φ (trivialPresentation r))`. -/
theorem foxJacobian_applyAut {r : ℕ} (φ : MulAut (FreeGroup (Fin r)))
    (P : BalancedPresentation r) :
    foxJacobian (applyAut φ P) =
      mapFoxMatrix φ.toMonoidHom (foxJacobian P) *
        foxJacobian (applyAut φ (trivialPresentation r)) := by
  refine Matrix.ext fun i k => ?_
  dsimp only [foxJacobian, applyAut, Function.comp_apply, Matrix.mul_apply, mapFoxMatrix,
    trivialPresentation]
  exact foxDeriv_hom φ.toMonoidHom (P i) k

/-- **Birman's Non-Abelian Fox Jacobian Invertibility Theorem (Left Inverse)**:
For every `φ : MulAut (FreeGroup (Fin r))`, `J(φ(x))` admits the explicit left inverse
`φ_*(J(φ⁻¹(x)))` over the non-commutative group ring `ℤ[FreeGroup (Fin r)]`. -/
theorem foxJacobian_inv_mul_applyAut {r : ℕ} (φ : MulAut (FreeGroup (Fin r))) :
    mapFoxMatrix φ.toMonoidHom (foxJacobian (applyAut φ⁻¹ (trivialPresentation r))) *
      foxJacobian (applyAut φ (trivialPresentation r)) = 1 := by
  have hChain := foxJacobian_applyAut φ (applyAut φ⁻¹ (trivialPresentation r))
  have hComp : applyAut φ (applyAut φ⁻¹ (trivialPresentation r)) = trivialPresentation r := by
    funext i
    simp [applyAut]
  rw [hComp, foxJacobian_trivialPresentation] at hChain
  exact hChain.symm

/-- **Birman's Non-Abelian Fox Jacobian Invertibility Theorem (Right Inverse)**:
Transporting `foxJacobian_inv_mul_applyAut φ⁻¹` along `φ_*` establishes the matching right inverse
`J(φ(x)) * φ_*(J(φ⁻¹(x))) = 1` in `Matrix (Fin r) (Fin r) (MonoidAlgebra ℤ (FreeGroup (Fin r)))`. -/
theorem foxJacobian_applyAut_mul_inv {r : ℕ} (φ : MulAut (FreeGroup (Fin r))) :
    foxJacobian (applyAut φ (trivialPresentation r)) *
      mapFoxMatrix φ.toMonoidHom (foxJacobian (applyAut φ⁻¹ (trivialPresentation r))) = 1 := by
  have hLeft := foxJacobian_inv_mul_applyAut φ⁻¹
  refine Matrix.ext fun i k => ?_
  have hEntry := congrFun (congrFun hLeft i) k
  have hApplied := congrArg (mapFreeGroupRing φ.toMonoidHom) hEntry
  have hRHS :
      mapFreeGroupRing φ.toMonoidHom ((1 : Matrix (Fin r) (Fin r) (FreeGroupRing r)) i k) =
        (1 : Matrix (Fin r) (Fin r) (FreeGroupRing r)) i k := by
    by_cases hik : i = k <;> simp [Matrix.one_apply, hik]
  rw [hRHS] at hApplied
  rw [← hApplied]
  simp only [Matrix.mul_apply, map_sum, map_mul, mapFoxMatrix, inv_inv]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change _ = (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ.toMonoidHom)
    ((MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ⁻¹.toMonoidHom) _)
  rw [← AlgHom.comp_apply, ← MonoidAlgebra.mapDomainAlgHom_comp]
  have hId : φ.toMonoidHom.comp φ⁻¹.toMonoidHom = MonoidHom.id _ := by
    ext x; simp
  rw [hId, MonoidAlgebra.mapDomainAlgHom_id]
  rfl

end
end TruthMines.AndrewsCurtisConjecture
