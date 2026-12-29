module

public import TruthMines.Core.NumberTheory.Arith.Galois
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Matrix coordinates for the elliptic torsion Galois action

The actual torsion subgroup of the affine Weierstrass point group is the
kernel of multiplication by the modulus. The rational geometric action
comes from Mathlib's point map and the chosen additive basis identifies
it with the standard two-dimensional `ZMod` matrix representation.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve
open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- The affine `ℓ`-torsion subgroup, the kernel of scalar multiplication by `ℓ`. -/
abbrev torsionAddSubgroup {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (ℓ : ℕ) : AddSubgroup W.Point :=
  (nsmulAddMonoidHom (α := W.Point) ℓ).ker

/-- The matrix unit attached to an additive automorphism in the standard
two-dimensional `ZMod` basis, via Mathlib's linear equivalence and GL. -/
def addEquivToGL {ℓ : ℕ} [NeZero ℓ] (e : (Fin 2 → ZMod ℓ) ≃+ (Fin 2 → ZMod ℓ)) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) :=
  Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (e.toLinearEquiv (ZMod.map_smul e)))

/-- Covariant action of `σ ∈ GQ` on the `ℓ`-torsion subgroup `W(qbar)[ℓ]`. -/
def galTorsionAut (W : WeierstrassCurve ℚ) (ℓ : ℕ) (σ : GQ) :
    torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ ≃+
      torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ where
  toFun P := ⟨Affine.Point.map σ.toAlgHom P.1, by
    change ℓ • Affine.Point.map σ.toAlgHom P.1 = 0
    rw [← map_nsmul, P.2, map_zero]⟩
  invFun P := ⟨Affine.Point.map σ.symm.toAlgHom P.1, by
    change ℓ • Affine.Point.map σ.symm.toAlgHom P.1 = 0
    rw [← map_nsmul, P.2, map_zero]⟩
  left_inv := by
    rintro ⟨P, _⟩
    apply Subtype.ext
    cases P with
    | zero =>
      change Affine.Point.map σ.symm.toAlgHom (Affine.Point.map σ.toAlgHom 0) = 0
      simp
    | some x y hns => simp [Affine.Point.map_some]
  right_inv := by
    rintro ⟨P, _⟩
    apply Subtype.ext
    cases P with
    | zero =>
      change Affine.Point.map σ.toAlgHom (Affine.Point.map σ.symm.toAlgHom 0) = 0
      simp
    | some x y hns => simp [Affine.Point.map_some]
  map_add' P Q := by
    apply Subtype.ext
    exact map_add (Affine.Point.map σ.toAlgHom) P.1 Q.1

/-- Canonical `GL(2, ZMod ℓ)` Galois representation attached to any basis isomorphism
`Ψ : (Fin 2 → ZMod ℓ) ≃+ W(qbar)[ℓ]`. -/
def galoisTorsionRep {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ) :
    GQ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) where
  toFun σ := addEquivToGL (Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm))
  map_one' := by
    ext i j
    have h1 : (Ψ.trans ((galTorsionAut W ℓ 1).trans Ψ.symm)).toAddMonoidHom =
        AddMonoidHom.id _ := by
      apply AddMonoidHom.ext
      intro v
      have hid : galTorsionAut W ℓ 1 (Ψ v) = Ψ v := by
        rcases hΨv : Ψ v with ⟨P_pt, hP_t⟩
        apply Subtype.ext
        cases P_pt with
        | zero =>
          change Affine.Point.map (1 : GQ).toAlgHom 0 = 0
          exact Affine.Point.map_zero _
        | some x y hns =>
          change Affine.Point.map (1 : GQ).toAlgHom (Affine.Point.some x y hns) =
            Affine.Point.some x y hns
          rw [Affine.Point.map_some]
          rfl
      change Ψ.symm (galTorsionAut W ℓ 1 (Ψ v)) = v
      rw [hid, Ψ.symm_apply_apply]
    change (LinearMap.toMatrix'
      ((Ψ.trans ((galTorsionAut W ℓ 1).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ)) i j =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) i j
    rw [h1]
    change (LinearMap.toMatrix'
      (LinearMap.id : (Fin 2 → ZMod ℓ) →ₗ[ZMod ℓ] (Fin 2 → ZMod ℓ))) i j = _
    rw [LinearMap.toMatrix'_id]
  map_mul' σ τ := by
    ext i j
    change (LinearMap.toMatrix'
      ((Ψ.trans ((galTorsionAut W ℓ (σ * τ)).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ)) i j =
      (LinearMap.toMatrix'
        ((Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ) *
        LinearMap.toMatrix'
        ((Ψ.trans ((galTorsionAut W ℓ τ).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ)) i j
    rw [← LinearMap.toMatrix'_comp]
    have hcomp :
        (Ψ.trans ((galTorsionAut W ℓ (σ * τ)).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ =
          ((Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ).comp
            ((Ψ.trans ((galTorsionAut W ℓ τ).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ) := by
      apply LinearMap.ext
      intro v
      have hmul_pt : galTorsionAut W ℓ (σ * τ) (Ψ v) =
          galTorsionAut W ℓ σ (galTorsionAut W ℓ τ (Ψ v)) := by
        rcases hΨv : Ψ v with ⟨P_pt, hP_t⟩
        apply Subtype.ext
        cases P_pt with
        | zero =>
          change Affine.Point.map (σ * τ).toAlgHom 0 =
            Affine.Point.map σ.toAlgHom (Affine.Point.map τ.toAlgHom 0)
          simp
        | some x y hns =>
          change Affine.Point.map (σ * τ).toAlgHom (Affine.Point.some x y hns) =
            Affine.Point.map σ.toAlgHom
              (Affine.Point.map τ.toAlgHom (Affine.Point.some x y hns))
          rw [Affine.Point.map_some, Affine.Point.map_some, Affine.Point.map_some]
          rfl
      change Ψ.symm (galTorsionAut W ℓ (σ * τ) (Ψ v)) =
        Ψ.symm (galTorsionAut W ℓ σ (Ψ (Ψ.symm (galTorsionAut W ℓ τ (Ψ v)))))
      rw [Ψ.apply_symm_apply, hmul_pt]
    rw [hcomp]

theorem galoisTorsionRep_mulVec_iff {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ)
    (σ : GQ) (v v' : Fin 2 → ZMod ℓ) :
    (galoisTorsionRep Ψ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec v = v' ↔
      Affine.Point.map σ.toAlgHom (Ψ v).1 = (Ψ v').1 := by
  change (LinearMap.toMatrix'
    ((Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ)).mulVec v = v' ↔ _
  rw [LinearMap.toMatrix'_mulVec]
  change Ψ.symm (galTorsionAut W ℓ σ (Ψ v)) = v' ↔ _
  rw [AddEquiv.symm_apply_eq, Subtype.ext_iff]
  rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic
