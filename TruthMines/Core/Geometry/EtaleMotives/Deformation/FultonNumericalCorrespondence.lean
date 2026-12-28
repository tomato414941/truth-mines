/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FultonCorrespondenceAdjointness

/-! # Descent of rational correspondences to numerical Chow groups

Degree adjointness implies that every rational correspondence
preserves numerical equivalence, and gives the induced rational-linear
action and transpose adjointness on numerical Chow groups. This is
the numerical-equivalence compatibility of Fulton, Remark 16.1(iii)
and Example 19.3.9, for the genuine Chow action. The correspondence
argument here remains a rational Chow class; this does not construct
a category of numerical motives or a Weil cohomology realization. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open NormalDeformation NormalDeformation.ChangeAmbient ChowPush
@[expose] public noncomputable section
universe u

section NumericalCorrespondenceAction

variable {k : Type u} [Field k]

theorem rationalIntersectionDegree_transport_left {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (p₁ p₂ q : ℤ) (hp : p₁ = p₂) (h₁ : p₁ + q = d) (h₂ : p₂ + q = d)
    (a : RationalChowGroup (.ofField s) p₁) (b : RationalChowGroup (.ofField s) q) :
    rationalIntersectionDegree s d p₂ q h₂ (rationalChowIndexTransport s p₁ p₂ hp a) b =
      rationalIntersectionDegree s d p₁ q h₁ a b := by
  unfold rationalChowIndexTransport
  subst hp
  rfl

theorem rationalIntersectionDegree_transport_right {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (p q₁ q₂ : ℤ) (hq : q₁ = q₂) (h₁ : p + q₁ = d) (h₂ : p + q₂ = d)
    (a : RationalChowGroup (.ofField s) p) (b : RationalChowGroup (.ofField s) q₁) :
    rationalIntersectionDegree s d p q₂ h₂ a (rationalChowIndexTransport s q₁ q₂ hq b) =
      rationalIntersectionDegree s d p q₁ h₁ a b := by
  unfold rationalChowIndexTransport
  subst hq
  rfl

theorem numericalCodimPairing_mk {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (i j : ℤ) (hij : i + j = d)
    (a : RationalCodimGroup s d i) (b : RationalCodimGroup s d j) :
    numericalCodimPairing s d i j hij (mkNumericalCodim s d i a) (mkNumericalCodim s d j b) =
      rationalIntersectionDegree s d ((d : ℤ) - i) ((d : ℤ) - j) (by omega) a b :=
  numericalPairing_mk s d ((d : ℤ) - i) ((d : ℤ) - j) (by omega) a b

private theorem rationalSquareCodimAction_eq {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c) (w : RationalCodimGroup s d i) :
    rationalSquareCodimAction s d c i j hj Γ w =
      rationalChowIndexTransport s
        ((((2 * d : ℕ) : ℤ) - c) + ((d : ℤ) - i) - (d : ℤ)) ((d : ℤ) - j) (by omega)
        (rationalCorrespondenceAction s s d (((2 * d : ℕ) : ℤ) - c) ((d : ℤ) - i) Γ w) := by
  unfold rationalSquareCodimAction
  rfl

private theorem rationalSquareTranspose_eq {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (d : ℕ) (c : ℤ) (Γ : RationalSquareCodimGroup s d c) :
    rationalSquareTranspose s d c Γ =
      rationalCorrespondenceTranspose s s (((2 * d : ℕ) : ℤ) - c) Γ := by
  unfold rationalSquareTranspose
  rfl

/-- **Unconditional Codimension-Graded Numerical Adjointness on `X ×_k X`**:
For any `d`-dimensional smooth proper `Scheme` `s : X ⟶ Spec k` and any
codimensions `c, i, j, i', j'` with `j = i + c - d`, `j + j' = d`, `i' = j' + c - d`,
and `i + i' = d`, `rationalSquareCodimAction` and `rationalSquareTranspose`
are unconditionally adjoint under `numericalCodimPairing`. -/
theorem rationalSquareCodimAction_numerical_adjoint {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j j' i' : ℤ)
    (hj : j = i + c - (d : ℤ))
    (hjj' : j + j' = (d : ℤ))
    (hi' : i' = j' + c - (d : ℤ))
    (hii' : i + i' = (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c)
    (w : RationalCodimGroup s d i)
    (u : RationalCodimGroup s d j') :
    numericalCodimPairing s d j j' hjj'
      (mkNumericalCodim s d j (rationalSquareCodimAction s d c i j hj Γ w))
      (mkNumericalCodim s d j' u) =
    numericalCodimPairing s d i i' hii'
      (mkNumericalCodim s d i w)
      (mkNumericalCodim s d i' (rationalSquareCodimAction s d c j' i' hi'
        (rationalSquareTranspose s d c Γ) u)) := by
  rw [numericalCodimPairing_mk, numericalCodimPairing_mk,
      rationalSquareCodimAction_eq, rationalSquareCodimAction_eq,
      rationalSquareTranspose_eq]
  exact (rationalIntersectionDegree_transport_left s d
      ((((2 * d : ℕ) : ℤ) - c) + ((d : ℤ) - i) - (d : ℤ)) ((d : ℤ) - j) ((d : ℤ) - j')
      (by omega) (by omega) (by omega) _ u).trans
    ((rationalCorrespondenceAction_adjoint s s d d
      (((2 * d : ℕ) : ℤ) - c) ((d : ℤ) - i) ((d : ℤ) - j') (by omega) (by omega) Γ w u).trans
      (rationalIntersectionDegree_transport_right s d ((d : ℤ) - i)
        ((((2 * d : ℕ) : ℤ) - c) + ((d : ℤ) - j') - (d : ℤ)) ((d : ℤ) - i')
        (by omega) (by omega) (by omega) w _).symm)

/-- Every rational correspondence `Γ ∈ CH_p(X ×_k Y)_ℚ` preserves numerical equivalence
and therefore descends to a linear operator on `NumericalChowGroup`s. -/
theorem ker_numerical_le_rationalCorrespondenceAction {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    ∀ Γ : RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p,
      LinearMap.ker (rationalIntersectionDegree sX dX q ((dX : ℤ) - q) (by omega)) ≤
        LinearMap.ker ((Submodule.mkQ
          (LinearMap.ker (rationalIntersectionDegree sY dY (p + q - (dX : ℤ))
            ((dY : ℤ) - (p + q - (dX : ℤ))) (by omega)))).comp
          (rationalCorrespondenceAction sX sY dX p q Γ)) := by
  let := noetherianOverField sX
  let := noetherianOverField sY
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (prodStructureMorphism sY sX)
  intro Γ w hw
  rw [LinearMap.mem_ker] at hw ⊢
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  apply LinearMap.ext
  intro u
  rw [LinearMap.zero_apply,
      rationalCorrespondenceAction_adjoint sX sY dX dY p q
        ((dY : ℤ) - (p + q - (dX : ℤ))) (by omega) (by omega) Γ w u]
  let u' := rationalChowIndexTransport sX
    (p + ((dY : ℤ) - (p + q - (dX : ℤ))) - (dY : ℤ)) ((dX : ℤ) - q) (by omega)
    (rationalCorrespondenceAction sY sX dY p ((dY : ℤ) - (p + q - (dX : ℤ)))
      (rationalCorrespondenceTranspose sX sY p Γ) u)
  have htr := rationalIntersectionDegree_transport_right sX dX q
    (p + ((dY : ℤ) - (p + q - (dX : ℤ))) - (dY : ℤ)) ((dX : ℤ) - q) (by omega)
    (by omega) (by omega) w
    (rationalCorrespondenceAction sY sX dY p ((dY : ℤ) - (p + q - (dX : ℤ)))
      (rationalCorrespondenceTranspose sX sY p Γ) u)
  rw [← htr]
  exact DFunLike.congr_fun hw u'

/-- **Rational correspondence action on numerical Chow groups**:
Canonical descent of Fulton's `rationalCorrespondenceAction` to numerical
equivalence groups `NumericalChowGroup sX dX q →ₗ[ℚ] NumericalChowGroup sY dY (p + q - dX)`. -/
def numericalCorrespondenceAction {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX dY : ℕ) [SmoothOfRelativeDimension dX sX] [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p →ₗ[ℚ]
      NumericalChowGroup sX dX q →ₗ[ℚ]
      NumericalChowGroup sY dY (p + q - (dX : ℤ)) :=
  letI := noetherianOverField sX
  letI := noetherianOverField sY
  letI := noetherianOverField (prodStructureMorphism sX sY)
  { toFun := fun Γ ↦ Submodule.liftQ _
      ((Submodule.mkQ _).comp (rationalCorrespondenceAction sX sY dX p q Γ))
      (ker_numerical_le_rationalCorrespondenceAction sX sY dX dY p q Γ)
    map_add' := fun Γ₁ Γ₂ ↦ by
      apply LinearMap.ext
      intro wbar
      induction wbar using Submodule.Quotient.induction_on with
      | _ w =>
        simp only [LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.comp_apply, map_add]
    map_smul' := fun c Γ ↦ by
      apply LinearMap.ext
      intro wbar
      induction wbar using Submodule.Quotient.induction_on with
      | _ w =>
        simp only [LinearMap.smul_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
          map_smul, RingHom.id_apply] }

/-- Codimension-graded numerical correspondence action on `X ×_k X`:
`CH^c(X ×_k X)_ℚ →ₗ[ℚ] N^i(X)_ℚ →ₗ[ℚ] N^j(X)_ℚ` for `j = i + c - d`. -/
def numericalSquareCodimAction {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ)) :
    RationalSquareCodimGroup s d c →ₗ[ℚ]
      NumericalCodimGroup s d i →ₗ[ℚ]
      NumericalCodimGroup s d j where
  toFun Γ := (mkNumericalCodim s d i).liftOfSurjective
    (mkNumericalCodim_surjective s d i)
    ⟨(mkNumericalCodim s d j).comp (rationalSquareCodimAction s d c i j hj Γ),
    fun w hw ↦ by
      rw [LinearMap.mem_ker] at hw ⊢
      rw [LinearMap.comp_apply]
      apply (numericalCodimPairing_nondegenerate s d j ((d : ℤ) - j) (by omega)).1
      intro ubar
      obtain ⟨u, rfl⟩ := mkNumericalCodim_surjective s d ((d : ℤ) - j) ubar
      rw [rationalSquareCodimAction_numerical_adjoint s d c i j ((d : ℤ) - j) ((d : ℤ) - i)
            hj (by omega) (by omega) (by omega) Γ w u,
          hw, map_zero, LinearMap.zero_apply]⟩
  map_add' Γ₁ Γ₂ := by
    apply LinearMap.ext
    intro wbar
    obtain ⟨w, rfl⟩ := mkNumericalCodim_surjective s d i wbar
    simp only [LinearMap.add_apply, LinearMap.equivOfSurjective_apply, LinearMap.comp_apply, map_add]
  map_smul' q Γ := by
    apply LinearMap.ext
    intro wbar
    obtain ⟨w, rfl⟩ := mkNumericalCodim_surjective s d i wbar
    simp only [LinearMap.smul_apply, LinearMap.equivOfSurjective_apply, LinearMap.comp_apply,
      map_smul, RingHom.id_apply]

theorem numericalSquareCodimAction_mk {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c)
    (w : RationalCodimGroup s d i) :
    numericalSquareCodimAction s d c i j hj Γ (mkNumericalCodim s d i w) =
      mkNumericalCodim s d j (rationalSquareCodimAction s d c i j hj Γ w) :=
  LinearMap.equivOfSurjective_apply _ _

theorem numericalSquareCodimAction_adjoint {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j j' i' : ℤ)
    (hj : j = i + c - (d : ℤ))
    (hjj' : j + j' = (d : ℤ))
    (hi' : i' = j' + c - (d : ℤ))
    (hii' : i + i' = (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c)
    (wbar : NumericalCodimGroup s d i)
    (ubar : NumericalCodimGroup s d j') :
    numericalCodimPairing s d j j' hjj'
      (numericalSquareCodimAction s d c i j hj Γ wbar) ubar =
    numericalCodimPairing s d i i' hii'
      wbar (numericalSquareCodimAction s d c j' i' hi' (rationalSquareTranspose s d c Γ) ubar) := by
  obtain ⟨w, rfl⟩ := mkNumericalCodim_surjective s d i wbar
  obtain ⟨u, rfl⟩ := mkNumericalCodim_surjective s d j' ubar
  rw [numericalSquareCodimAction_mk, numericalSquareCodimAction_mk]
  exact rationalSquareCodimAction_numerical_adjoint s d c i j j' i' hj hjj' hi' hii' Γ w u

/-- Degree adjointness in the genuine codimension-graded numerical algebra. -/
theorem numericalSquareCodimAction_ringDegree_adjoint {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j j' i' : ℤ) (hj : j = i + c - (d : ℤ)) (hjj' : j + j' = (d : ℤ))
    (hi' : i' = j' + c - (d : ℤ)) (hii' : i + i' = (d : ℤ))
    (Γ : RationalSquareCodimGroup s d c)
    (w : NumericalCodimGroup s d i) (u : NumericalCodimGroup s d j') :
    numericalRingDeg s d
      (DirectSum.of (NumericalCodimGroup s d) j (numericalSquareCodimAction s d c i j hj Γ w) *
        DirectSum.of (NumericalCodimGroup s d) j' u) =
    numericalRingDeg s d
      (DirectSum.of (NumericalCodimGroup s d) i w *
        DirectSum.of (NumericalCodimGroup s d) i'
          (numericalSquareCodimAction s d c j' i' hi' (rationalSquareTranspose s d c Γ) u)) := by
  rw [numericalRingDeg_of_mul s d j j' hjj', numericalRingDeg_of_mul s d i i' hii']
  exact numericalSquareCodimAction_adjoint s d c i j j' i' hj hjj' hi' hii' Γ w u

end NumericalCorrespondenceAction

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
