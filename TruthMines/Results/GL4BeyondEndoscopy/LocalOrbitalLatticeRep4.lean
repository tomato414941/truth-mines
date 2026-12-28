-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderProduct4
public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrbitalConjugacy4
public import TruthMines.Results.GL4BeyondEndoscopy.RationalQuarticClasses4
public import TruthMines.Core.NumberTheory.Automorphic.IntegralLattice

/-! # Rational cyclic coordinates for actual local orbital lattices -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Module
open scoped Classical Matrix Polynomial TensorProduct BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticCentralizer
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
open TruthMines.Core.NumberTheory.Automorphic.Spherical

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)
variable (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
variable (hγ : γ.val.charpoly=P.map (algebraMap ℤ ℚ))
local notation "F" => Place.Completion (Place.fin v)
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => monogenicLocalProductIntegers4 P v
local notation "Pq" => Polynomial.map (algebraMap ℤ ℚ) P
local notation "A" => Units.val (embedFinitePlaceGL4 v γ)
local notation "W" => Place.Above (algebraMap ℚ (monogenicRationalAlgebra4 P)) (Place.fin v)

@[reducible] local instance localAboveAlgebra4 (w : W) : NormedAlgebra F w.val.Completion := Place.Above.algebra w
@[reducible] local instance localOrbitalProductAlgebra4 : Algebra F B :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

include hγ in
private theorem localOrbitalIrreducible4 : Irreducible γ.val.charpoly :=
  hγ.symm ▸ Fact.out

/-- The completed characteristic algebra of the frozen rational class,
in its existing product-of-completion-fields model. -/
def localOrbitalTensorEquiv4 : B ≃ₐ[F] F ⊗[ℚ] AdjoinRoot γ.val.charpoly :=
  (monogenicLocalToProduct4 P v).symm.trans
    ((AdjoinRoot.algEquivOfEq F _ _ (congrArg (Polynomial.map (algebraMap ℚ F)) hγ.symm)).trans
      (rootBaseChangeLeft (E := F) γ.val.charpoly).symm)

def localOrbitalRep4 : B →ₐ[F] Matrix (Fin 4) (Fin 4) F :=
  (extensionRep F γ.val).comp (localOrbitalTensorEquiv4 P v γ hγ).toAlgHom

def localOrbitalRoot4 : B :=
  monogenicLocalToProduct4 P v (AdjoinRoot.root (Polynomial.map (algebraMap ℚ F) Pq))

theorem localOrbitalRep4_root : localOrbitalRep4 P v γ hγ (localOrbitalRoot4 P v) = A := by
  rw [localOrbitalRep4, AlgHom.comp_apply, localOrbitalRoot4, localOrbitalTensorEquiv4,
    AlgEquiv.toAlgHom_eq_coe, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_root]
  have he := (rootBaseChangeLeft (E := F) γ.val.charpoly).symm_apply_apply
    ((1:F) ⊗ₜ[ℚ] AdjoinRoot.root γ.val.charpoly)
  rw [rootBaseChange_root] at he
  rw [he,extensionRep_root]
  rfl

def orbitalCyclicVector4 : Fin 4 → ℚ := Pi.single 0 1

private theorem orbitalCyclicVector4_ne_zero : orbitalCyclicVector4≠0 := by
  intro h
  have hh := congrFun h 0
  simp [orbitalCyclicVector4] at hh

/-- Evaluation on the fixed first rational cyclic vector gives an actual
linear isomorphism. It works even when the local characteristic algebra splits. -/
def localOrbitalEval4 : B ≃ₗ[F] (Fin 4 → F) :=
  (localOrbitalTensorEquiv4 P v γ hγ).toLinearEquiv.trans
    (LinearEquiv.ofBijective _ (extensionEval_bijective (E := F) γ.val
      (localOrbitalIrreducible4 P γ hγ) orbitalCyclicVector4 orbitalCyclicVector4_ne_zero))

theorem localOrbitalEval4_apply (x : B) :
    localOrbitalEval4 P v γ hγ x =
      localOrbitalRep4 P v γ hγ x *ᵥ (algebraMap ℚ F ∘ orbitalCyclicVector4) := rfl

theorem localOrbitalEval4_mul (x y : B) :
    localOrbitalEval4 P v γ hγ (x*y) =
      localOrbitalRep4 P v γ hγ x *ᵥ localOrbitalEval4 P v γ hγ y := by
  rw [localOrbitalEval4_apply, map_mul, ← Matrix.mulVec_mulVec, localOrbitalEval4_apply]

/-- All actual centralizer elements, and only those, are multiplication
by units of the completed characteristic algebra. -/
def localOrbitalCentralizerEquiv4 : Bˣ ≃* localCentralizerGL4 v γ :=
  (Units.mapEquiv (((localOrbitalTensorEquiv4 P v γ hγ).restrictScalars ℚ).trans
    (Algebra.TensorProduct.comm ℚ F (AdjoinRoot γ.val.charpoly))).toMulEquiv).trans
    (EllipticNorm.ellipticCentralizerUnitsEquiv (E := F) γ (localOrbitalIrreducible4 P γ hγ))

end Local
end TruthMines.Results.GL4BeyondEndoscopy
