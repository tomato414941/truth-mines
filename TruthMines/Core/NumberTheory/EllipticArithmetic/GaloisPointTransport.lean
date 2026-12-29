/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisPoints

/-!
# Galois descent in a rational base-changed presentation

Transport the existing fixed-point equivalence for a Weierstrass curve
over a number field to the presentation obtained by base-changing a
rational model, with the actual field inclusions and point maps.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence
open scoped WeierstrassCurve.Affine

attribute [local instance] qbAlg

/-- Galois-fixed geometric points of a rational model come from the
number-field points of its base change. This is the existing fixed-point
equivalence transported along the base-change tower. -/
theorem exists_rationalBaseChangePoint_of_GK_fixed
    (K : IntermediateField ℚ ℂ) [NumberField K] (W : WeierstrassCurve ℚ)
    (P : (W.toAffine⁄qbar).Point)
    (hP : ∀ g : GK K,
      Point.map (W' := W.toAffine) (g : GQ).toAlgHom P = P) :
    ∃ Q : (W.toAffine⁄K).Point,
      Point.map (W' := W.toAffine) (inclQbar K) Q = P := by
  let WK : WeierstrassCurve K := W.baseChange K
  have hG : (WK.toAffine⁄qbar) = (W.toAffine⁄qbar) := by
    change (W.toAffine⁄K).map (inclQbar K) = W.toAffine⁄qbar
    exact W.toAffine.map_baseChange (inclQbar K)
  have hK : (WK.toAffine⁄K) = (W.toAffine⁄K) := by
    ext <;> simp [WK, Affine.baseChange]
  let TQ : GeometricPoints WK ≃+ (W.toAffine⁄qbar).Point := affineCurveEqPointEquiv hG
  let TK : BasePoints WK ≃+ (W.toAffine⁄K).Point := affineCurveEqPointEquiv hK
  have comm_g (g : GK K) (R : GeometricPoints WK) :
      TQ (pointGaloisMap WK g R) =
        Point.map (W' := W.toAffine) (g : GQ).toAlgHom (TQ R) := by
    cases R <;> rfl
  have comm_base (R : BasePoints WK) :
      TQ (basePointMap WK R) = Point.map (W' := W.toAffine) (inclQbar K) (TK R) := by
    cases R <;> rfl
  let p : (pointRep WK).ρ.invariants := ⟨TQ.symm P, by
    intro g
    change pointGaloisMap WK g (TQ.symm P) = TQ.symm P
    apply TQ.injective
    rw [comm_g, TQ.apply_symm_apply]
    exact hP g⟩
  let Q : BasePoints WK := (basePointsEquivInvariants WK).symm p
  have hQ : basePointMap WK Q = TQ.symm P := by
    have h := congrArg Subtype.val ((basePointsEquivInvariants WK).apply_symm_apply p)
    exact h
  refine ⟨TK Q, ?_⟩
  rw [← comm_base, hQ, TQ.apply_symm_apply]

end TruthMines.Core.NumberTheory.EllipticArithmetic
