/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperRefinedProduct
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NumericalChowRing

/-! # Fulton correspondence operations on genuine Chow groups

For smooth proper schemes over a field, the correspondence action,
composition, and transpose use the actual scheme fiber products and
Fulton diagonal refined intersection. The transpose is involutive; the
rational exterior class pulls back to the actual intersection product.
See Fulton, Intersection Theory, second edition, Definitions 16.1.1--2
and Proposition 16.1.1(b). These are operations on Chow groups, not a
construction of the action on etale cohomology, nor a claim of the full
category laws for composition. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open NormalDeformation NormalDeformation.ChangeAmbient ChowPush
@[expose] public noncomputable section
universe u

section FultonCorrespondenceCalculus
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

/-- Canonical `k`-structure morphism `X ×_k Y ⟶ Spec k` on `pullback sX sY`. -/
def prodStructureMorphism {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    pullback sX sY ⟶ Spec (.of k) :=
  pullback.fst sX sY ≫ sX

instance prodStructureMorphism_isProper {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY] :
    IsProper (prodStructureMorphism sX sY) := by
  unfold prodStructureMorphism
  infer_instance

instance prodStructureMorphism_locallyOfFiniteType {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] :
    LocallyOfFiniteType (prodStructureMorphism sX sY) := by
  unfold prodStructureMorphism
  infer_instance

instance prodStructureMorphism_quasiCompact {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [QuasiCompact sX] [QuasiCompact sY] :
    QuasiCompact (prodStructureMorphism sX sY) := by
  unfold prodStructureMorphism
  infer_instance

/-- Canonical integral Chow transport between equal `k`-structure morphisms on the
same `Scheme` `W`, defined via `properChowPushOver (𝟙 W)`. -/
def chowStructureTransport {W : Scheme.{u}}
    (u₁ u₂ : W ⟶ Spec (.of k))
    [LocallyOfFiniteType u₁] [LocallyOfFiniteType u₂]
    [AlgebraicGeometry.IsNoetherian W]
    (h : u₁ = u₂) (p : ℤ) :
    ChowGroup (.ofField u₁) p →+ ChowGroup (.ofField u₂) p :=
  properChowPushOver (𝟙 W) u₂ u₁ ((Category.id_comp u₂).trans h.symm) p

theorem pullbackSymmetry_over {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) :
    (pullbackSymmetry sX sY).hom ≫ prodStructureMorphism sY sX =
      prodStructureMorphism sX sY := by
  dsimp only [prodStructureMorphism]
  rw [← Category.assoc, pullbackSymmetry_hom_comp_fst,
      ← pullback.condition (f := sX) (g := sY)]

/-- Fulton §16.1.1: Integral correspondence transpose
`Γ ↦ Γ^t : CH_p(X ×_k Y) →+ CH_p(Y ×_k X)` induced by `(pullbackSymmetry sX sY).hom`. -/
def chowCorrespondenceTranspose {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [QuasiCompact sX] [QuasiCompact sY]
    (p : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    ChowGroup (.ofField (prodStructureMorphism sX sY)) p →+
      ChowGroup (.ofField (prodStructureMorphism sY sX)) p :=
  letI := noetherianOverField (prodStructureMorphism sX sY)
  letI := noetherianOverField (prodStructureMorphism sY sX)
  properChowPushOver (pullbackSymmetry sX sY).hom
    (prodStructureMorphism sY sX) (prodStructureMorphism sX sY)
    (pullbackSymmetry_over sX sY) p

/-- Rationalized correspondence transpose `Γ ↦ Γ^t : CH_p(X ×_k Y)_ℚ →ₗ[ℚ] CH_p(Y ×_k X)_ℚ`. -/
def rationalCorrespondenceTranspose {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [QuasiCompact sX] [QuasiCompact sY]
    (p : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p →ₗ[ℚ]
      RationalChowGroup (.ofField (prodStructureMorphism sY sX)) p :=
  letI := noetherianOverField (prodStructureMorphism sX sY)
  letI := noetherianOverField (prodStructureMorphism sY sX)
  ratMap (chowCorrespondenceTranspose sX sY p)

/-- General composition law for `properChowPushOver` across arbitrary displayed
structure morphisms over `Spec k`. -/
theorem properChowPushOver_comp {W₁ W₂ W₃ : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian W₁] [AlgebraicGeometry.IsNoetherian W₂]
    [AlgebraicGeometry.IsNoetherian W₃]
    (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) [IsProper f] [IsProper g]
    (u₃ : W₃ ⟶ Spec (.of k)) (u₂ : W₂ ⟶ Spec (.of k)) (u₁ : W₁ ⟶ Spec (.of k))
    [LocallyOfFiniteType u₃] [LocallyOfFiniteType u₂] [LocallyOfFiniteType u₁]
    (ef : f ≫ u₂ = u₁) (eg : g ≫ u₃ = u₂) (p : ℤ)
    (x : ChowGroup (.ofField u₁) p) :
    properChowPushOver g u₃ u₂ eg p (properChowPushOver f u₂ u₁ ef p x) =
      properChowPushOver (f ≫ g) u₃ u₁ (by rw [Category.assoc, eg, ef]) p x := by
  subst eg
  subst ef
  exact DFunLike.congr_fun (properChowPush_comp f g u₃ p) x

/-- Involutivity `(Γ^t)^t = Γ` of integral correspondence transpose. -/
theorem chowCorrespondenceTranspose_involutive {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [QuasiCompact sX] [QuasiCompact sY]
    (p : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    ∀ Γ : ChowGroup (.ofField (prodStructureMorphism sX sY)) p,
      chowCorrespondenceTranspose sY sX p (chowCorrespondenceTranspose sX sY p Γ) = Γ := by
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (prodStructureMorphism sY sX)
  intro Γ
  unfold chowCorrespondenceTranspose
  have hcomp := properChowPushOver_comp
    (pullbackSymmetry sX sY).hom (pullbackSymmetry sY sX).hom
    (prodStructureMorphism sX sY) (prodStructureMorphism sY sX) (prodStructureMorphism sX sY)
    (pullbackSymmetry_over sX sY) (pullbackSymmetry_over sY sX) p Γ
  have hsym : (pullbackSymmetry sX sY).hom ≫ (pullbackSymmetry sY sX).hom = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
        Category.id_comp]
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_fst,
        Category.id_comp]
  have hid : properChowPushOver ((pullbackSymmetry sX sY).hom ≫ (pullbackSymmetry sY sX).hom)
      (prodStructureMorphism sX sY) (prodStructureMorphism sX sY)
      (by rw [Category.assoc, pullbackSymmetry_over sY sX, pullbackSymmetry_over sX sY]) p Γ = Γ := by
    have hcongr : ∀ (f : pullback sX sY ⟶ pullback sX sY)
        [IsProper f] (hf : f ≫ prodStructureMorphism sX sY = prodStructureMorphism sX sY),
        f = 𝟙 _ →
        properChowPushOver f (prodStructureMorphism sX sY) (prodStructureMorphism sX sY) hf p Γ = Γ := by
      intro f _ hf hfeq
      subst hfeq
      exact DFunLike.congr_fun (properChowPush_id (prodStructureMorphism sX sY) p) Γ
    exact hcongr _ _ hsym
  exact hcomp.trans hid

/-- Involutivity `(Γ^t)^t = Γ` of rational correspondence transpose. -/
theorem rationalCorrespondenceTranspose_involutive {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [QuasiCompact sX] [QuasiCompact sY]
    (p : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sX)
    (rationalCorrespondenceTranspose sY sX p).comp (rationalCorrespondenceTranspose sX sY p) =
      LinearMap.id := by
  let := noetherianOverField (prodStructureMorphism sX sY)
  let := noetherianOverField (prodStructureMorphism sY sX)
  apply ratMap_ext_one
  intro Γ
  simp [rationalCorrespondenceTranspose, ratMap, chowCorrespondenceTranspose_involutive]

/-- Fulton, *Intersection Theory*, §16.1.1: Genuine integral Chow correspondence
action `Γ_* : CH_p(X ×_k Y) →+ CH_q(X) →+ CH_{p + q - dX}(Y)` on proper `k`-schemes
with `X` smooth of relative dimension `dX`, defined via `refinedIntersection` on
`(X ×_k Y) ×_X X` followed by proper projection to `Y`. -/
def chowCorrespondenceAction {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX : ℕ) [SmoothOfRelativeDimension dX sX]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    ChowGroup (.ofField (prodStructureMorphism sX sY)) p →+
      ChowGroup (.ofField sX) q →+
      ChowGroup (.ofField sY) (p + q - dX) := by
  letI := noetherianOverField sX
  letI := noetherianOverField sY
  letI := noetherianOverField (prodStructureMorphism sX sY)
  let f : pullback sX sY ⟶ X := pullback.fst sX sY
  let g : X ⟶ X := 𝟙 X
  let b : pullback f g ⟶ Spec (.of k) := pullback.fst f g ≫ f ≫ sX
  letI := noetherianOverField (g ≫ sX)
  letI := noetherianOverField b
  let outY : pullback f g ⟶ Y := pullback.fst f g ≫ pullback.snd sX sY
  have houtY_over : outY ≫ sY = b := by
    dsimp only [outY, b, f]
    rw [Category.assoc, ← pullback.condition (f := sX) (g := sY)]
  let P_out := properChowPushOver outY sY b houtY_over (p + q - dX)
  let tr_g := chowStructureTransport sX (g ≫ sX) (Category.id_comp sX).symm q
  let R := refinedIntersection sX f g dX p q
  exact (AddMonoidHom.compHom P_out).comp (R.flip.comp tr_g).flip

/-- Rationalized Fulton correspondence action
`Γ_* : CH_p(X ×_k Y)_ℚ →ₗ[ℚ] CH_q(X)_ℚ →ₗ[ℚ] CH_{p + q - dX}(Y)_ℚ`. -/
def rationalCorrespondenceAction {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY]
    (dX : ℕ) [SmoothOfRelativeDimension dX sX]
    (p q : ℤ) :
    letI := noetherianOverField sX
    letI := noetherianOverField sY
    letI := noetherianOverField (prodStructureMorphism sX sY)
    RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p →ₗ[ℚ]
      RationalChowGroup (.ofField sX) q →ₗ[ℚ]
      RationalChowGroup (.ofField sY) (p + q - dX) :=
  letI := noetherianOverField sX
  letI := noetherianOverField sY
  letI := noetherianOverField (prodStructureMorphism sX sY)
  ratBilinear (chowCorrespondenceAction sX sY dX p q)

/-- Fulton, *Intersection Theory*, §16.1.1: Genuine integral Chow correspondence
composition `(Γ₁, Γ₂) ↦ Γ₂ ∘ Γ₁ : CH_p(X ×_k Y) →+ CH_q(Y ×_k Z) →+ CH_{p + q - dY}(X ×_k Z)`
across proper `k`-schemes `X, Y, Z` with `Y` smooth of relative dimension `dY`,
defined via `refinedIntersection` on `(X ×_k Y) ×_Y (Y ×_k Z)` followed by proper
projection onto `X ×_k Z`. -/
def chowCorrespondenceComp {X Y Z : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY] [IsProper sZ]
    (dY : ℕ) [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sZ)
    letI := noetherianOverField (prodStructureMorphism sX sZ)
    ChowGroup (.ofField (prodStructureMorphism sX sY)) p →+
      ChowGroup (.ofField (prodStructureMorphism sY sZ)) q →+
      ChowGroup (.ofField (prodStructureMorphism sX sZ)) (p + q - dY) := by
  letI := noetherianOverField (prodStructureMorphism sX sY)
  letI := noetherianOverField (prodStructureMorphism sY sZ)
  letI := noetherianOverField (prodStructureMorphism sX sZ)
  let f : pullback sX sY ⟶ Y := pullback.snd sX sY
  let g : pullback sY sZ ⟶ Y := pullback.fst sY sZ
  let b : pullback f g ⟶ Spec (.of k) := pullback.fst f g ≫ f ≫ sY
  letI := noetherianOverField (f ≫ sY)
  letI := noetherianOverField b
  let outXZ : pullback f g ⟶ pullback sX sZ :=
    pullback.lift (pullback.fst f g ≫ pullback.fst sX sY)
      (pullback.snd f g ≫ pullback.snd sY sZ) (by
        dsimp only [f, g]
        rw [Category.assoc, pullback.condition (f := sX) (g := sY),
            ← Category.assoc, pullback.condition (f := pullback.snd sX sY) (g := pullback.fst sY sZ),
            Category.assoc, pullback.condition (f := sY) (g := sZ), ← Category.assoc])
  have houtXZ_over : outXZ ≫ prodStructureMorphism sX sZ = b := by
    dsimp only [outXZ, prodStructureMorphism, b, f]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc,
        pullback.condition (f := sX) (g := sY)]
  have houtXZ_proper : IsProper outXZ := by
    have hcomp_prop : IsProper (outXZ ≫ prodStructureMorphism sX sZ) := by
      rw [houtXZ_over]
      infer_instance
    exact (IsProper.comp_iff (f := outXZ) (g := prodStructureMorphism sX sZ)).mp hcomp_prop
  let P_out := properChowPushOver outXZ (prodStructureMorphism sX sZ) b houtXZ_over (p + q - dY)
  let tr_f := chowStructureTransport (prodStructureMorphism sX sY) (f ≫ sY)
    (pullback.condition (f := sX) (g := sY)) p
  let R := refinedIntersection sY f g dY p q
  exact (AddMonoidHom.compHom P_out).comp (R.comp tr_f)

/-- Rationalized Fulton correspondence composition
`(Γ₁, Γ₂) ↦ Γ₂ ∘ Γ₁ : CH_p(X ×_k Y)_ℚ →ₗ[ℚ] CH_q(Y ×_k Z)_ℚ →ₗ[ℚ] CH_{p + q - dY}(X ×_k Z)_ℚ`. -/
def rationalCorrespondenceComp {X Y Z : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY] [IsProper sZ]
    (dY : ℕ) [SmoothOfRelativeDimension dY sY]
    (p q : ℤ) :
    letI := noetherianOverField (prodStructureMorphism sX sY)
    letI := noetherianOverField (prodStructureMorphism sY sZ)
    letI := noetherianOverField (prodStructureMorphism sX sZ)
    RationalChowGroup (.ofField (prodStructureMorphism sX sY)) p →ₗ[ℚ]
      RationalChowGroup (.ofField (prodStructureMorphism sY sZ)) q →ₗ[ℚ]
      RationalChowGroup (.ofField (prodStructureMorphism sX sZ)) (p + q - dY) :=
  letI := noetherianOverField (prodStructureMorphism sX sY)
  letI := noetherianOverField (prodStructureMorphism sY sZ)
  letI := noetherianOverField (prodStructureMorphism sX sZ)
  ratBilinear (chowCorrespondenceComp sX sY sZ dY p q)

attribute [irreducible] chowCorrespondenceTranspose rationalCorrespondenceTranspose
  chowCorrespondenceAction rationalCorrespondenceAction
  chowCorrespondenceComp rationalCorrespondenceComp

end FultonCorrespondenceCalculus

section ExteriorCorrespondence
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

/-- Codimension-`i` rational Chow group `CH^i(X ×_k X)_ℚ` on the genuine scheme
fiber square `pullback s s`, indexed relative to `2 * d`. -/
abbrev RationalSquareCodimGroup [LocallyOfFiniteType s] [QuasiCompact s] (d : ℕ) (i : ℤ) :=
  letI := noetherianOverField (prodStructureMorphism s s)
  RationalChowGroup (.ofField (prodStructureMorphism s s)) (((2 * d : ℕ) : ℤ) - i)

/-- Bi-additive integral exterior product into any propositionally equal sum degree `n = p + q`. -/
def chowExteriorAt [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (p q n : ℤ) (hn : n = p + q) :
    letI := noetherianOverField (prodStructureMorphism s s)
    ChowGroup (.ofField s) p →+ ChowGroup (.ofField s) q →+
      ChowGroup (.ofField (prodStructureMorphism s s)) n :=
  letI := noetherianOverField (prodStructureMorphism s s)
  by subst hn; exact chowExterior s s p q

private theorem chowExteriorAt_eq_exteriorAtField [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (p q n : ℤ) (hn : n = p + q)
    (a : ChowGroup (.ofField s) p) (b : ChowGroup (.ofField s) q) :
    letI := noetherianOverField (prodStructureMorphism s s)
    chowExteriorAt s p q n hn a b = exteriorAtField s s p q n hn a b := by
  subst hn
  rfl

/-- Rationalized exterior product `w × z ∈ CH^{i + j}(X ×_k X)_ℚ` of codimension-`i`
and codimension-`j` rational cycles on a `d`-dimensional finite-type `k`-scheme `X`. -/
def rationalExteriorCorrespondence [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (d : ℕ) (i j : ℤ) :
    RationalCodimGroup s d i →ₗ[ℚ] RationalCodimGroup s d j →ₗ[ℚ]
      RationalSquareCodimGroup s d (i + j) :=
  letI := noetherianOverField (prodStructureMorphism s s)
  ratBilinear (chowExteriorAt s ((d : ℤ) - i) ((d : ℤ) - j)
    (((2 * d : ℕ) : ℤ) - (i + j)) (by omega))

/-- Rationalized refined diagonal pullback `Δ^* : CH^l(X ×_k X)_ℚ →ₗ[ℚ] CH^l(X)_ℚ`. -/
def rationalSquareDiagonalPull [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
    [AlgebraicGeometry.IsNoetherian X] (d : ℕ) [SmoothOfRelativeDimension d s] (l : ℤ) :
    RationalSquareCodimGroup s d l →ₗ[ℚ] RationalCodimGroup s d l :=
  letI := noetherianOverField (prodStructureMorphism s s)
  ratMap (diagonalPull s d ((d : ℤ) - l) (((2 * d : ℕ) : ℤ) - l) (by omega))

/-- Pulling back the rational exterior correspondence `w × z ∈ CH^{i + j}(X ×_k X)_ℚ`
along the diagonal `Δ : X ⟶ X ×_k X` recovers Fulton's rational intersection product
`w · z ∈ CH^{i + j}(X)_ℚ`. -/
theorem rationalSquareDiagonalPull_exterior [IsSeparated s] [LocallyOfFiniteType s]
    [QuasiCompact s] [AlgebraicGeometry.IsNoetherian X]
    (d : ℕ) [SmoothOfRelativeDimension d s] (i j : ℤ)
    (w : RationalCodimGroup s d i) (z : RationalCodimGroup s d j) :
    rationalSquareDiagonalPull s d (i + j)
        (rationalExteriorCorrespondence s d i j w z) =
      rationalCodimMul s d i j (i + j) rfl (by omega) w z := by
  let := noetherianOverField (prodStructureMorphism s s)
  let extHom := ratBilinear (chowExteriorAt s ((d : ℤ) - i) ((d : ℤ) - j)
    (((2 * d : ℕ) : ℤ) - (i + j)) (by omega))
  let pullHom := ratMap (diagonalPull s d ((d : ℤ) - (i + j))
    (((2 * d : ℕ) : ℤ) - (i + j)) (by omega))
  have hhom :
      extHom.compr₂ pullHom =
        rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega) := by
    apply ratMap_ext_one
    intro a
    apply ratMap_ext_one
    intro b
    rw [LinearMap.compr₂_apply]
    dsimp only [extHom, pullHom]
    rw [ratBilinear_tmul, rationalIntersectionHom_tmul, one_mul]
    change (1 : ℚ) ⊗ₜ[ℤ]
        diagonalPull s d ((d : ℤ) - (i + j)) (((2 * d : ℕ) : ℤ) - (i + j)) (by omega)
          (chowExteriorAt s ((d : ℤ) - i) ((d : ℤ) - j)
            (((2 * d : ℕ) : ℤ) - (i + j)) (by omega) a b) =
      (1 : ℚ) ⊗ₜ[ℤ]
        intersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - (i + j)) (by omega) a b
    congr 1
    rw [chowExteriorAt_eq_exteriorAtField]
    exact (intersectionHom_eq_intersectionAt s d ((d : ℤ) - i) ((d : ℤ) - j)
      ((d : ℤ) - (i + j)) (((2 * d : ℕ) : ℤ) - (i + j)) (by omega) (by omega) a b).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun hhom w) z

attribute [irreducible] rationalExteriorCorrespondence rationalSquareDiagonalPull

end ExteriorCorrespondence

/-- Cycle-dimension index transport on `RationalChowGroup (.ofField u)`. -/
def rationalChowIndexTransport {k : Type u} [Field k] {W : Scheme.{u}}
    (u : W ⟶ Spec (.of k)) [LocallyOfFiniteType u] [AlgebraicGeometry.IsNoetherian W]
    (p₁ p₂ : ℤ) (h : p₁ = p₂) :
    RationalChowGroup (.ofField u) p₁ →ₗ[ℚ] RationalChowGroup (.ofField u) p₂ :=
  by subst h; exact LinearMap.id


/-- Codimension-indexed Fulton correspondence action on `X ×_k X`:
`Γ_* : CH^c(X ×_k X)_ℚ →ₗ[ℚ] CH^i(X)_ℚ →ₗ[ℚ] CH^j(X)_ℚ` for `j = i + c - d`,
defined via `rationalCorrespondenceAction` on `pullback s s`. -/
def rationalSquareCodimAction {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X]
    (c i j : ℤ) (hj : j = i + c - (d : ℤ)) :
    RationalSquareCodimGroup s d c →ₗ[ℚ]
      RationalCodimGroup s d i →ₗ[ℚ]
      RationalCodimGroup s d j :=
  letI := noetherianOverField (prodStructureMorphism s s)
  (rationalCorrespondenceAction s s d (((2 * d : ℕ) : ℤ) - c) ((d : ℤ) - i)).compr₂
    (rationalChowIndexTransport s
      ((((2 * d : ℕ) : ℤ) - c) + ((d : ℤ) - i) - (d : ℤ))
      ((d : ℤ) - j) (by omega))

/-- Codimension-indexed Fulton correspondence transpose `Γ ↦ Γ^t` on `CH^c(X ×_k X)_ℚ`. -/
def rationalSquareTranspose {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (d : ℕ) (c : ℤ) :
    RationalSquareCodimGroup s d c →ₗ[ℚ] RationalSquareCodimGroup s d c :=
  rationalCorrespondenceTranspose s s (((2 * d : ℕ) : ℤ) - c)

theorem rationalSquareTranspose_involutive {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (d : ℕ) (c : ℤ) :
    (rationalSquareTranspose s d c).comp (rationalSquareTranspose s d c) = LinearMap.id :=
  rationalCorrespondenceTranspose_involutive s s (((2 * d : ℕ) : ℤ) - c)

attribute [irreducible] rationalSquareCodimAction rationalSquareTranspose rationalChowIndexTransport

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
