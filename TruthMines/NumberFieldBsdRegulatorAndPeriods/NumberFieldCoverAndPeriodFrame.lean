module

public import TruthMines.NumberFieldBsdRegulatorAndPeriods.ComplexGreenAndThirdKind
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Polymorphic Number-Field Punctured Elliptic Covers, `4 × 4` Period Frames, and Cleared-Denominator Height Identity

Establishes the motivic period-frame and Kummer-monodromy infrastructure over arbitrary Galois
number fields `L : IntermediateField ℚ ℂ` (`I ∈ L`, `[FiniteDimensional ℚ L]`):

1. **Section 1 (`NumberFieldPuncturedEllipticCover`)**:
   Polymorphic punctured elliptic cover `puncturedEllipticCoverNF k A B x_S` (`x_S : k`),
   Kähler differentials `(ellFormInvNF, ellFormXNF, ellFormThirdNF)`, lattice-quotient covering
   `isAddQuotientCoveringMap_ellCoverMapNF`, and complete loop period formulas.
2. **Section 2 (`NumberFieldDivisionCoverMonodromy`)**:
   Finite étale `[m]`-division cover `ellDivFinEtNF` over `puncturedEllipticCoverNF k A B x_S`,
   path-lifting monodromy `ellDivFinEtNF_tr_of_map`, and `qbar` coordinate algebraicity.
3. **Section 3 (`NumberFieldPeriodFrameAndHeisenberg`)**:
   `AnalyticPointDataNF` for arbitrary complex uniformizers `z_S ∈ ℂ \ Λ` of `L`-rational points,
   `EllipticPeriodFrameNF`, `4 × 4` Heisenberg representation `GHom_eq_heisenberg4_of_fix_torsion`
   and `GHom_heisenberg_pow` on `GK L`, `𝔾_m` double-commutator triviality over `L`, and the
   multi-embedding cleared-denominator polynomial period identity
   `numberField_cleared_period_height_identity`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Polynomial WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Curves
open Analytic
open TruthMines.MultiplicativeBsdRegulator
open scoped Topology Matrix BigOperators MatrixGroups

namespace TruthMines.NumberFieldBsdRegulatorAndPeriods

/-! ## Section 1: Polymorphic Punctured Elliptic Cover Over Arbitrary Characteristic-Zero Fields -/

section NumberFieldPuncturedEllipticCover

/-- Degree-4 denominator polynomial `(X³ + A X + B)(X - x_S) ∈ k[X]` puncturing `2`-torsion and
`±S` for an arbitrary `k`-rational `x`-coordinate `x_S : k`. -/
def puncturedEllipticPolyNF (k : Type) [Field k] (A B : ℤ) (x_S : k) : k[X] :=
  ellCubicPoly k A B * (X - C x_S)

theorem puncturedEllipticPolyNF_monic (k : Type) [Field k] (A B : ℤ) (x_S : k) :
    (puncturedEllipticPolyNF k A B x_S).Monic :=
  (ellCubicPoly_monic k A B).mul (monic_X_sub_C _)

/-- Punctured affine `x`-line `L_S` over `k` with `L_S.d = (X³ + A X + B)(X - x_S)`. -/
def puncturedEllipticLineNF (k : Type) [Field k] (A B : ℤ) (x_S : k) : Line k where
  d := puncturedEllipticPolyNF k A B x_S
  ne := (puncturedEllipticPolyNF_monic k A B x_S).ne_zero

theorem isUnit_ellCubicPoly_in_lineNF (k : Type) [Field k] (A B : ℤ) (x_S : k) :
    IsUnit (algebraMap k[X] (puncturedEllipticLineNF k A B x_S).R (ellCubicPoly k A B)) := by
  have hd : IsUnit (algebraMap k[X] (puncturedEllipticLineNF k A B x_S).R
      (puncturedEllipticLineNF k A B x_S).d) :=
    (puncturedEllipticLineNF k A B x_S).d_unit
  change IsUnit (algebraMap k[X] _ (ellCubicPoly k A B * (X - C x_S))) at hd
  rw [map_mul] at hd
  exact isUnit_of_mul_isUnit_left hd

theorem isUnit_subXs_in_lineNF (k : Type) [Field k] (A B : ℤ) (x_S : k) :
    IsUnit (algebraMap k[X] (puncturedEllipticLineNF k A B x_S).R (X - C x_S)) := by
  have hd : IsUnit (algebraMap k[X] (puncturedEllipticLineNF k A B x_S).R
      (puncturedEllipticLineNF k A B x_S).d) :=
    (puncturedEllipticLineNF k A B x_S).d_unit
  change IsUnit (algebraMap k[X] _ (ellCubicPoly k A B * (X - C x_S))) at hd
  rw [map_mul] at hd
  exact isUnit_of_mul_isUnit_right hd

/-- Quadratic Kummer datum `Y² = X³ + A X + B` over `(puncturedEllipticLineNF k A B x_S).R`. -/
abbrev puncturedEllipticEtRootNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    EtRoot (puncturedEllipticLineNF k A B x_S).R where
  n := 2
  ne := two_ne_zero
  t := algebraMap k[X] (puncturedEllipticLineNF k A B x_S).R (ellCubicPoly k A B)
  t_unit := isUnit_ellCubicPoly_in_lineNF k A B x_S
  n_unit := by
    rw [← map_natCast (algebraMap k (puncturedEllipticLineNF k A B x_S).R)]
    exact ((Nat.cast_ne_zero.mpr (two_ne_zero : (2 : ℕ) ≠ 0)).isUnit).map _

/-- Finite étale degree-2 cover `A_S : Cover L_S` representing `E \ (E[2] ∪ {±S})` over `k`. -/
abbrev puncturedEllipticCoverNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    Cover (puncturedEllipticLineNF k A B x_S) :=
  Cover.ofRing (puncturedEllipticLineNF k A B x_S) (puncturedEllipticEtRootNF k A B x_S).Alg

/-- Regular coordinate `X` on `puncturedEllipticCoverNF k A B x_S`. -/
def ellCoordXNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    puncturedEllipticCoverNF k A B x_S :=
  (puncturedEllipticCoverNF k A B x_S).t

/-- Regular coordinate `Y` on `puncturedEllipticCoverNF k A B x_S`. -/
def ellCoordYNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    puncturedEllipticCoverNF k A B x_S :=
  (puncturedEllipticEtRootNF k A B x_S).root

theorem ellCoordYNF_sq (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    (ellCoordYNF k A B x_S) ^ 2 =
      (ellCoordXNF k A B x_S) ^ 3 +
        algebraMap k (puncturedEllipticCoverNF k A B x_S) (A : k) * ellCoordXNF k A B x_S +
        algebraMap k (puncturedEllipticCoverNF k A B x_S) (B : k) := by
  let L := puncturedEllipticLineNF k A B x_S
  let A_S := puncturedEllipticCoverNF k A B x_S
  have hpow : (ellCoordYNF k A B x_S) ^ 2 =
      algebraMap L.R A_S (algebraMap k[X] L.R (ellCubicPoly k A B)) :=
    (puncturedEllipticEtRootNF k A B x_S).root_pow
  rw [hpow, ← IsScalarTower.algebraMap_apply k[X] L.R A_S]
  unfold ellCubicPoly
  simp only [map_add, map_mul, map_pow]
  have hX : algebraMap k[X] A_S X = ellCoordXNF k A B x_S := (A_S.t_eq).symm
  have hC : ∀ c : k, algebraMap k[X] A_S (C c) = algebraMap k A_S c := fun c ↦ by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k k[X] A_S]
  rw [hX, hC, hC]

/-- Explicit regular inverse `(2 Y)⁻¹` on `puncturedEllipticCoverNF k A B x_S`. -/
def ellInvTwoYNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    puncturedEllipticCoverNF k A B x_S :=
  algebraMap k (puncturedEllipticCoverNF k A B x_S) (2⁻¹ : k) *
    algebraMap (puncturedEllipticLineNF k A B x_S).R (puncturedEllipticCoverNF k A B x_S)
      (↑((isUnit_ellCubicPoly_in_lineNF k A B x_S).unit⁻¹)) *
    ellCoordYNF k A B x_S

theorem two_mul_ellCoordYNF_mul_ellInvTwoYNF (k : Type) [Field k] [CharZero k]
    (A B : ℤ) (x_S : k) :
    (2 * ellCoordYNF k A B x_S) * ellInvTwoYNF k A B x_S = 1 := by
  unfold ellInvTwoYNF
  set u := (isUnit_ellCubicPoly_in_lineNF k A B x_S).unit
  have hu : (u : (puncturedEllipticLineNF k A B x_S).R) * ↑(u⁻¹) = 1 := Units.mul_inv u
  have hpow : (ellCoordYNF k A B x_S) ^ 2 =
      algebraMap (puncturedEllipticLineNF k A B x_S).R (puncturedEllipticCoverNF k A B x_S) ↑u :=
    (puncturedEllipticEtRootNF k A B x_S).root_pow
  have h2 : (2 : puncturedEllipticCoverNF k A B x_S) *
      algebraMap k (puncturedEllipticCoverNF k A B x_S) (2⁻¹ : k) = 1 := by
    rw [← map_ofNat (algebraMap k (puncturedEllipticCoverNF k A B x_S)) 2, ← map_mul,
      mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  calc (2 * ellCoordYNF k A B x_S) *
        (algebraMap k (puncturedEllipticCoverNF k A B x_S) (2⁻¹ : k) *
          algebraMap (puncturedEllipticLineNF k A B x_S).R
            (puncturedEllipticCoverNF k A B x_S) ↑(u⁻¹) *
          ellCoordYNF k A B x_S)
      = (2 * algebraMap k (puncturedEllipticCoverNF k A B x_S) (2⁻¹ : k)) *
          ((ellCoordYNF k A B x_S) ^ 2 *
            algebraMap (puncturedEllipticLineNF k A B x_S).R
              (puncturedEllipticCoverNF k A B x_S) ↑(u⁻¹)) := by ring
    _ = 1 := by rw [h2, hpow, one_mul, ← map_mul, hu, map_one]

/-- Explicit regular inverse `(X - x_S)⁻¹` on `puncturedEllipticCoverNF k A B x_S`. -/
def ellInvSubXsNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    puncturedEllipticCoverNF k A B x_S :=
  algebraMap (puncturedEllipticLineNF k A B x_S).R (puncturedEllipticCoverNF k A B x_S)
    (↑((isUnit_subXs_in_lineNF k A B x_S).unit⁻¹))

theorem sub_mul_ellInvSubXsNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    (ellCoordXNF k A B x_S -
      algebraMap k (puncturedEllipticCoverNF k A B x_S) x_S) *
      ellInvSubXsNF k A B x_S = 1 := by
  unfold ellInvSubXsNF
  set u := (isUnit_subXs_in_lineNF k A B x_S).unit
  have hu : (u : (puncturedEllipticLineNF k A B x_S).R) * ↑(u⁻¹) = 1 := Units.mul_inv u
  let L := puncturedEllipticLineNF k A B x_S
  let A_S := puncturedEllipticCoverNF k A B x_S
  have hsub_eq : ellCoordXNF k A B x_S - algebraMap k A_S x_S =
      algebraMap L.R A_S (↑u) := by
    change A_S.t - algebraMap k A_S x_S =
      algebraMap L.R A_S (algebraMap k[X] L.R (X - C x_S))
    rw [← IsScalarTower.algebraMap_apply k[X] L.R A_S, map_sub, ← A_S.t_eq,
      ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k k[X] A_S]
  rw [hsub_eq, ← map_mul, hu, map_one]

theorem puncturedEllipticCoverNF_pt_ext {k M : Type} [Field k] [CharZero k] [CommRing M]
    {A B : ℤ} {x_S : k} {ι : k →+* M}
    {p₁ p₂ : (puncturedEllipticCoverNF k A B x_S).Pt ι}
    (hX : p₁ (ellCoordXNF k A B x_S) = p₂ (ellCoordXNF k A B x_S))
    (hY : p₁ (ellCoordYNF k A B x_S) = p₂ (ellCoordYNF k A B x_S)) :
    p₁ = p₂ := by
  let L := puncturedEllipticLineNF k A B x_S
  let A_S := puncturedEllipticCoverNF k A B x_S
  have hres : A_S.res p₁ = A_S.res p₂ := L.sol_ext hX
  have hrh : p₁.toRingHom = p₂.toRingHom :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun r ↦ DFunLike.congr_fun hres r) hY
  exact Sol.ext fun a ↦ DFunLike.congr_fun hrh a

theorem mkEllipticCoverPtNF_d_unit {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M)
    (heq : y₀ ^ 2 = x₀ ^ 3 + ι (A : k) * x₀ + ι (B : k))
    (hy : IsUnit y₀) (hx : IsUnit (x₀ - ι x_S)) :
    IsUnit ((puncturedEllipticLineNF k A B x_S).d.eval₂ ι x₀) := by
  have hd_eval : (puncturedEllipticLineNF k A B x_S).d.eval₂ ι x₀ =
      (y₀ ^ 2) * (x₀ - ι x_S) := by
    change (puncturedEllipticPolyNF k A B x_S).eval₂ ι x₀ = _
    unfold puncturedEllipticPolyNF ellCubicPoly
    simp only [eval₂_mul, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [heq]
  rw [hd_eval]
  exact (hy.pow 2).mul hx

theorem mkEllipticCoverPtNF_pow {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M)
    (heq : y₀ ^ 2 = x₀ ^ 3 + ι (A : k) * x₀ + ι (B : k))
    (hy : IsUnit y₀) (hx : IsUnit (x₀ - ι x_S)) :
    y₀ ^ (puncturedEllipticEtRootNF k A B x_S).n =
      ((puncturedEllipticLineNF k A B x_S).eval ι x₀
        (mkEllipticCoverPtNF_d_unit A B x_S ι x₀ y₀ heq hy hx)).toRingHom
        (puncturedEllipticEtRootNF k A B x_S).t := by
  let L := puncturedEllipticLineNF k A B x_S
  change y₀ ^ 2 = L.eval ι x₀ _ (algebraMap k[X] L.R (ellCubicPoly k A B))
  rw [L.sol_poly, L.eval_t]
  unfold ellCubicPoly
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  exact heq

/-- Lift `(x₀, y₀) ∈ M × M` on `y₀² = x₀³ + A x₀ + B` with `IsUnit y₀` and `IsUnit (x₀ - ι x_S)` to
`(puncturedEllipticCoverNF k A B x_S).Pt ι`. -/
def mkEllipticCoverPtNF {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M)
    (heq : y₀ ^ 2 = x₀ ^ 3 + ι (A : k) * x₀ + ι (B : k))
    (hy : IsUnit y₀) (hx : IsUnit (x₀ - ι x_S)) :
    (puncturedEllipticCoverNF k A B x_S).Pt ι :=
  let L := puncturedEllipticLineNF k A B x_S
  let P := puncturedEllipticEtRootNF k A B x_S
  let A_S := puncturedEllipticCoverNF k A B x_S
  let hd_unit := mkEllipticCoverPtNF_d_unit A B x_S ι x₀ y₀ heq hy hx
  let hP_t := mkEllipticCoverPtNF_pow A B x_S ι x₀ y₀ heq hy hx
  let q_lift := P.lift (L.eval ι x₀ hd_unit).toRingHom y₀ hP_t
  ⟨q_lift.toRingHom, fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k L.R A_S]
    exact (q_lift.commutes _).trans ((L.eval ι x₀ hd_unit).commutes a)⟩

@[simp] theorem mkEllipticCoverPtNF_coordX {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M) (heq hy hx) :
    mkEllipticCoverPtNF A B x_S ι x₀ y₀ heq hy hx (ellCoordXNF k A B x_S) = x₀ := by
  let L := puncturedEllipticLineNF k A B x_S
  let P := puncturedEllipticEtRootNF k A B x_S
  let hd_unit := mkEllipticCoverPtNF_d_unit A B x_S ι x₀ y₀ heq hy hx
  let hP_t := mkEllipticCoverPtNF_pow A B x_S ι x₀ y₀ heq hy hx
  exact ((P.lift (L.eval ι x₀ hd_unit).toRingHom y₀ hP_t).commutes L.t).trans
    (L.eval_t ι x₀ hd_unit)

@[simp] theorem mkEllipticCoverPtNF_coordY {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M) (heq hy hx) :
    mkEllipticCoverPtNF A B x_S ι x₀ y₀ heq hy hx (ellCoordYNF k A B x_S) = y₀ := by
  let L := puncturedEllipticLineNF k A B x_S
  let P := puncturedEllipticEtRootNF k A B x_S
  let hd_unit := mkEllipticCoverPtNF_d_unit A B x_S ι x₀ y₀ heq hy hx
  let hP_t := mkEllipticCoverPtNF_pow A B x_S ι x₀ y₀ heq hy hx
  exact P.lift_root (L.eval ι x₀ hd_unit).toRingHom y₀ hP_t

theorem mkEllipticCoverPtNF_invTwoY {k M : Type} [Field k] [CharZero k] [CommRing M]
    (A B : ℤ) (x_S : k) (ι : k →+* M) (x₀ y₀ : M) (heq hy hx)
    (h2y : IsUnit (2 * y₀)) :
    mkEllipticCoverPtNF A B x_S ι x₀ y₀ heq hy hx (ellInvTwoYNF k A B x_S) =
      ↑(h2y.unit⁻¹) := by
  let pt := mkEllipticCoverPtNF A B x_S ι x₀ y₀ heq hy hx
  have h1 : (2 * y₀) * pt (ellInvTwoYNF k A B x_S) = 1 := by
    have hm := congrArg pt (two_mul_ellCoordYNF_mul_ellInvTwoYNF k A B x_S)
    simpa only [pt, map_mul, map_ofNat, map_one, mkEllipticCoverPtNF_coordY] using hm
  have h2 : (2 * y₀) * ↑(h2y.unit⁻¹) = 1 := IsUnit.mul_val_inv h2y
  exact h2y.mul_left_cancel (h1.trans h2.symm)

/-- `k`-rational point `(x_P, y_P) ∈ E(k)` (`y_P ≠ 0`, `x_P ≠ x_S`) on `puncturedEllipticCoverNF`. -/
def ellFieldPointNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k)
    (x_P y_P : k) (hcurve : y_P ^ 2 = x_P ^ 3 + (A : k) * x_P + (B : k))
    (hy : y_P ≠ 0) (hx : x_P ≠ x_S) :
    Sol (RingHom.id k) (puncturedEllipticCoverNF k A B x_S) :=
  mkEllipticCoverPtNF A B x_S (RingHom.id k) x_P y_P
    (by simpa only [RingHom.id_apply] using hcurve)
    hy.isUnit
    ((sub_ne_zero.mpr hx).isUnit)

/-- First-kind invariant differential `ω_inv = dX / (2 Y)` on `puncturedEllipticCoverNF`. -/
def ellFormInvNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    KaehlerDifferential k (puncturedEllipticCoverNF k A B x_S) :=
  ellInvTwoYNF k A B x_S • KaehlerDifferential.D k _ (ellCoordXNF k A B x_S)

/-- Second-kind differential `ω_X = X dX / (2 Y)` on `puncturedEllipticCoverNF`. -/
def ellFormXNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    KaehlerDifferential k (puncturedEllipticCoverNF k A B x_S) :=
  (ellCoordXNF k A B x_S * ellInvTwoYNF k A B x_S) •
    KaehlerDifferential.D k _ (ellCoordXNF k A B x_S)

/-- Third-kind differential `ξ_S = 2 y_S dX / ((X - x_S)(2 Y))` on `puncturedEllipticCoverNF`. -/
def ellFormThirdNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S y_S : k) :
    KaehlerDifferential k (puncturedEllipticCoverNF k A B x_S) :=
  (algebraMap k (puncturedEllipticCoverNF k A B x_S) (2 * y_S) *
    ellInvSubXsNF k A B x_S * ellInvTwoYNF k A B x_S) •
    KaehlerDifferential.D k _ (ellCoordXNF k A B x_S)

/-- Holomorphic lattice-quotient covering map `EllUniformDomain ω₁ τ z_S → (puncturedEllipticCoverNF k A B x_S).Pt ι`. -/
def ellCoverMapNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u : EllUniformDomain ω₁ τ z_S) :
    (puncturedEllipticCoverNF k A B x_S).Pt ι := by
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  obtain ⟨hu_Λ, hu_2Λ, hu_sub, hu_add⟩ := mem_ellUniformDomain_iff.mp u.2
  have hcubic : YE ω₁ q u.1 ^ 2 = XE ω₁ q u.1 ^ 3 + ι (A : k) * XE ω₁ q u.1 + ι (B : k) := by
    simp only [map_intCast]
    exact YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hu_Λ
  have hy_ne : YE ω₁ q u.1 ≠ 0 := (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu_Λ hu_2Λ).1
  have hx_ne : XE ω₁ q u.1 - ι x_S ≠ 0 := by
    rw [← hx_S]
    intro h0
    have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    have hxeq : tateShortX (uParam ω₁ u.1) q = tateShortX (uParam ω₁ z_S) q :=
      mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁)) (sub_eq_zero.mp h0)
    have hu_p : ∀ m : ℤ, q ^ m * uParam ω₁ u.1 ≠ 1 := fun m hm ↦
      hu_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u.1).mpr ⟨m, hm⟩)
    have hz_p : ∀ m : ℤ, q ^ m * uParam ω₁ z_S ≠ 1 := fun m hm ↦
      hz_S ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z_S).mpr ⟨m, hm⟩)
    rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ u.1) (uParam_ne_zero ω₁ z_S)
        hu_p hz_p hxeq with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact hu_sub ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u.1 - z_S)).mpr
        ⟨m, by rwa [uParam_sub hω₁]⟩)
    · exact hu_add ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u.1 + z_S)).mpr
        ⟨m, by rwa [uParam_add hω₁]⟩)
  exact mkEllipticCoverPtNF A B x_S ι (XE ω₁ q u.1) (YE ω₁ q u.1) hcubic hy_ne.isUnit hx_ne.isUnit

@[simp] theorem ellCoverMapNF_coordX {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellCoordXNF k A B x_S) =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 := by
  unfold ellCoverMapNF; dsimp only; exact mkEllipticCoverPtNF_coordX ..

@[simp] theorem ellCoverMapNF_coordY {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellCoordYNF k A B x_S) =
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 := by
  unfold ellCoverMapNF; dsimp only; exact mkEllipticCoverPtNF_coordY ..

theorem ellCoverMapNF_invTwoY {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellInvTwoYNF k A B x_S) =
      (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1)⁻¹ := by
  obtain ⟨hu_Λ, hu_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u.2
  have h2y : 2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 ≠ 0 :=
    mul_ne_zero two_ne_zero (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu_Λ hu_2Λ).1
  rw [ellCoverMapNF, mkEllipticCoverPtNF_invTwoY _ _ _ _ _ _ _ _ _ h2y.isUnit]
  exact mul_left_cancel₀ h2y (by rw [IsUnit.mul_val_inv h2y.isUnit, mul_inv_cancel₀ h2y])

theorem ellCoverMapNF_invSubXs {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u : EllUniformDomain ω₁ τ z_S) :
    ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u (ellInvSubXsNF k A B x_S) =
      (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 - ι x_S)⁻¹ := by
  let pt := ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u
  have h1 : (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 - ι x_S) *
      pt (ellInvSubXsNF k A B x_S) = 1 := by
    have hm := congrArg pt (sub_mul_ellInvSubXsNF k A B x_S)
    simpa only [pt, map_mul, map_sub, Sol.commutes, map_one, ellCoverMapNF_coordX] using hm
  have hne : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) u.1 - ι x_S ≠ 0 :=
    fun h0 ↦ one_ne_zero (by rw [h0, zero_mul] at h1; exact h1.symm)
  exact mul_left_cancel₀ hne (h1.trans (mul_inv_cancel₀ hne).symm)

theorem holAt_ellCoverMapNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    [IsAnalyticCurve (EllUniformDomain ω₁ τ z_S)]
    (v : EllUniformDomain ω₁ τ z_S) :
    HolAt (ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S) v := by
  let φ := ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hΛ_open : IsOpen (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    (isClosed_periodLattice hω₁ τ).isOpen_compl
  have hX_hol : ∀ w : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ XE ω₁ q u.1) w := fun w ↦
    (holAt_iff.mpr ((differentiableOn_XE hω₁ τ).analyticAt
      (hΛ_open.mem_nhds (mem_ellUniformDomain_iff.mp w.2).1))).comp regAt_subtype_val
  have hY_hol : ∀ w : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ YE ω₁ q u.1) w := fun w ↦
    (holAt_iff.mpr ((differentiableOn_YE hω₁ τ).analyticAt
      (hΛ_open.mem_nhds (mem_ellUniformDomain_iff.mp w.2).1))).comp regAt_subtype_val
  have hpow_hol : ∀ {f : EllUniformDomain ω₁ τ z_S → ℂ},
      (∀ w, HolAt f w) → ∀ (n : ℕ) w, HolAt (fun u ↦ f u ^ n) w := by
    intro f hf n
    induction n with
    | zero => intro w; simpa only [pow_zero] using regAt_const
    | succ n ih => intro w; simpa only [pow_succ] using (ih w).mul (hf w)
  let L := puncturedEllipticLineNF k A B x_S
  let P := puncturedEllipticEtRootNF k A B x_S
  let A_S := puncturedEllipticCoverNF k A B x_S
  have hpoly_hol : ∀ (p : k[X]) w, HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦
      φ u (algebraMap L.R A_S (algebraMap k[X] L.R p))) w := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      intro w
      have hadd : (fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R (p₁ + p₂)))) =
          fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R p₁)) +
            φ u (algebraMap L.R A_S (algebraMap k[X] L.R p₂)) := by
        ext u; simp only [map_add]
      rw [hadd]
      exact (ih₁ w).add (ih₂ w)
    | monomial n c =>
      have heq : (fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R (monomial n c)))) =
          fun u ↦ ι c * (XE ω₁ q u.1) ^ n := by
        ext u
        rw [← IsScalarTower.algebraMap_apply k[X] L.R A_S, ← C_mul_X_pow_eq_monomial,
          map_mul, map_pow, ← A_S.t_eq, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply k k[X] A_S, map_mul, (φ u).commutes, map_pow]
        exact congrArg (ι c * · ^ n) (ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u)
      rw [heq]
      intro w; exact regAt_const.mul (hpow_hol hX_hol n w)
  have hLR_hol : ∀ (r : L.R) w, HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦
      φ u (algebraMap L.R A_S r)) w := by
    intro r
    obtain ⟨⟨p, s⟩, hr⟩ := IsLocalization.surj (Submonoid.powers L.d) r
    obtain ⟨m, hsm⟩ := s.2
    have hsm' : (s : k[X]) = L.d ^ m := hsm.symm
    have hd_ne : ∀ u : EllUniformDomain ω₁ τ z_S,
        φ u (algebraMap L.R A_S (algebraMap k[X] L.R (L.d ^ m))) ≠ 0 := by
      intro u
      have hu1 : IsUnit (algebraMap k[X] L.R (L.d ^ m)) := by
        rw [map_pow]; exact L.d_unit.pow m
      exact ((hu1.map (algebraMap L.R A_S)).map (φ u)).ne_zero
    have heq : (fun u ↦ φ u (algebraMap L.R A_S r)) =
        fun u ↦ φ u (algebraMap L.R A_S (algebraMap k[X] L.R p)) *
          (φ u (algebraMap L.R A_S (algebraMap k[X] L.R (L.d ^ m))))⁻¹ := by
      ext u
      rw [← div_eq_mul_inv]
      apply eq_div_of_mul_eq (hd_ne u)
      rw [← map_mul, ← map_mul, ← hsm', hr]
    rw [heq]
    intro w
    exact (hpoly_hol p w).mul ((hpoly_hol (L.d ^ m) w).inv (hd_ne w))
  refine Sol.regAt_iff.mpr (Filter.Eventually.of_forall fun w a ↦ ?_)
  change HolAt (fun u ↦ φ u (a : P.Alg)) w
  induction a using AdjoinRoot.induction_on with
  | ih q_poly =>
    induction q_poly using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      have hadd : (fun u ↦ φ u (AdjoinRoot.mk P.poly (q₁ + q₂))) =
          fun u ↦ φ u (AdjoinRoot.mk P.poly q₁) + φ u (AdjoinRoot.mk P.poly q₂) := by
        ext u
        rw [map_add]
        exact map_add (φ u).toRingHom _ _
      rw [hadd]
      exact ih₁.add ih₂
    | monomial n r =>
      have heq : (fun u ↦ φ u (AdjoinRoot.mk P.poly (monomial n r))) =
          fun u ↦ φ u (algebraMap L.R A_S r) * (YE ω₁ q u.1) ^ n := by
        ext u
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        change (φ u).toRingHom (algebraMap L.R A_S r * (ellCoordYNF k A B x_S) ^ n) = _
        rw [map_mul, map_pow]
        exact congrArg (φ u (algebraMap L.R A_S r) * · ^ n)
          (ellCoverMapNF_coordY ι hω₁ τ hA_τ hB_τ hz_S hx_S u)
      rw [heq]
      exact (hLR_hol r w).mul (hpow_hol hY_hol n w)

theorem continuous_ellCoverMapNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S) :
    Continuous (ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S) := by
  have : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  exact continuous_iff_continuousAt.mpr fun u ↦
    (holAt_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).continuousAt

theorem isAddQuotientCoveringMap_ellCoverMapNF {k : Type} [Field k] [CharZero k]
    {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S) :
    IsAddQuotientCoveringMap
      (ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S) (ℤ × ℤ) := by
  let φ := ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let A_S := puncturedEllipticCoverNF k A B x_S
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hφ_cont : Continuous φ := continuous_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S
  have hφ_surj : Function.Surjective φ := by
    intro pt
    let x₀ := pt (ellCoordXNF k A B x_S)
    let y₀ := pt (ellCoordYNF k A B x_S)
    have hpt_curve : y₀ ^ 2 = x₀ ^ 3 + (A : ℂ) * x₀ + (B : ℂ) := by
      have hc := congrArg pt (ellCoordYNF_sq k A B x_S)
      simpa only [x₀, y₀, map_pow, map_add, map_mul, Sol.commutes, map_intCast] using hc
    have hy₀_ne : y₀ ≠ 0 := by
      have hm := congrArg pt (two_mul_ellCoordYNF_mul_ellInvTwoYNF k A B x_S)
      simp only [map_mul, map_ofNat, map_one] at hm
      intro h0
      change pt (ellCoordYNF k A B x_S) = 0 at h0
      rw [h0, mul_zero, zero_mul] at hm
      exact zero_ne_one hm
    have hx₀_ne : x₀ ≠ ι x_S := by
      have hm := congrArg pt (sub_mul_ellInvSubXsNF k A B x_S)
      simp only [map_mul, map_sub, Sol.commutes, map_one] at hm
      intro h0
      change pt (ellCoordXNF k A B x_S) = ι x_S at h0
      rw [h0, sub_self, zero_mul] at hm
      exact zero_ne_one hm
    obtain ⟨w₀, hw₀_Λ, hw₀_X⟩ := exists_XE_eq_of_not_mem hω₁ τ x₀
    have hw₀_Y_sq : YE ω₁ q w₀ ^ 2 = y₀ ^ 2 := by
      rw [YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hw₀_Λ, hw₀_X, hpt_curve]
    have hmk_u : ∀ w : ℂ, w ∉ Λ → XE ω₁ q w = x₀ → YE ω₁ q w = y₀ →
        ∃ u : EllUniformDomain ω₁ τ z_S, φ u = pt := by
      intro w hw_Λ hwX hwY
      have hw_2Λ : 2 * w ∉ Λ := fun h2 ↦
        hy₀_ne (hwY ▸ YE_eq_zero_of_two_mul_mem_periodLattice hω₁ τ h2)
      have hw_sub : w - z_S ∉ Λ := by
        intro hsub
        have hXeq : XE ω₁ q w = XE ω₁ q z_S := by
          have heq : w = z_S + (w - z_S) := by ring
          conv_lhs => rw [heq]
          exact XE_add_period hω₁ τ z_S hsub
        exact hx₀_ne (hwX ▸ hXeq.trans hx_S)
      have hw_add : w + z_S ∉ Λ := by
        intro hadd
        have hXeq : XE ω₁ q w = XE ω₁ q z_S := by
          have heq : w = -z_S + (w + z_S) := by ring
          conv_lhs => rw [heq]
          rw [XE_add_period hω₁ τ (-z_S) hadd, XE_neg]
        exact hx₀_ne (hwX ▸ hXeq.trans hx_S)
      refine ⟨⟨w, mem_ellUniformDomain_iff.mpr ⟨hw_Λ, hw_2Λ, hw_sub, hw_add⟩⟩, ?_⟩
      exact puncturedEllipticCoverNF_pt_ext
        ((ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S _).trans hwX)
        ((ellCoverMapNF_coordY ι hω₁ τ hA_τ hB_τ hz_S hx_S _).trans hwY)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw₀_Y_sq with hY_pos | hY_neg
    · exact hmk_u w₀ hw₀_Λ hw₀_X hY_pos
    · refine hmk_u (-w₀) (fun hm ↦ hw₀_Λ (by simpa using neg_mem_periodLattice hm))
        (by rw [XE_neg, hw₀_X]) (by rw [YE_neg ω₁ hq1, hY_neg, neg_neg])
  have hφ_open : IsOpenMap φ := by
    rw [isOpenMap_iff_nhds_le]
    intro u₀
    obtain ⟨hu₀_Λ, hu₀_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u₀.2
    let e := A_S.chart ι (φ u₀)
    have hmem_src : φ u₀ ∈ e.source := A_S.mem_chart_source ι (φ u₀)
    have hU_open : IsOpen (ellBadSet ω₁ τ z_S)ᶜ := (isClosed_ellBadSet hω₁ τ z_S).isOpen_compl
    have hΛ_open : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
    have han_X : AnalyticAt ℂ (XE ω₁ q) u₀.1 :=
      (differentiableOn_XE hω₁ τ).analyticAt (hΛ_open.mem_nhds hu₀_Λ)
    have hsd_X : HasStrictDerivAt (XE ω₁ q) (2 * YE ω₁ q u₀.1) u₀.1 := by
      have h1 := han_X.hasStrictDerivAt
      rwa [((hasDerivAt_ZE_and_XE hω₁ τ hu₀_Λ).2).deriv] at h1
    have h2Y_ne : 2 * YE ω₁ q u₀.1 ≠ 0 :=
      mul_ne_zero two_ne_zero (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu₀_Λ hu₀_2Λ).1
    have hnhds_val : Filter.map Subtype.val (𝓝 u₀) = 𝓝 u₀.1 :=
      (hU_open.isOpenEmbedding_subtypeVal).map_nhds_eq u₀
    have hnhds_X : Filter.map (fun u : EllUniformDomain ω₁ τ z_S ↦ XE ω₁ q u.1) (𝓝 u₀) =
        𝓝 (XE ω₁ q u₀.1) := by
      change Filter.map ((XE ω₁ q) ∘ Subtype.val) (𝓝 u₀) = 𝓝 (XE ω₁ q u₀.1)
      rw [← Filter.map_map, hnhds_val]
      exact hsd_X.map_nhds_eq h2Y_ne
    have hnhds_symm : Filter.map e.symm (𝓝 (XE ω₁ q u₀.1)) = 𝓝 (φ u₀) := by
      have he_eq : e (φ u₀) = XE ω₁ q u₀.1 :=
        (A_S.chart_apply ι (φ u₀) (φ u₀)).trans
          (ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀)
      rw [← he_eq]
      exact e.toOpenPartialHomeomorph.symm_map_nhds_eq hmem_src
    have hcongr : (fun u : EllUniformDomain ω₁ τ z_S ↦ e.symm (XE ω₁ q u.1)) =ᶠ[𝓝 u₀] φ := by
      filter_upwards [hφ_cont.continuousAt (e.open_source.mem_nhds hmem_src)] with u hu
      have heu : e (φ u) = XE ω₁ q u.1 :=
        (A_S.chart_apply ι (φ u₀) (φ u)).trans
          (ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u)
      rw [← heu, e.left_inv hu]
    have hmap_eq : Filter.map φ (𝓝 u₀) = 𝓝 (φ u₀) := by
      rw [← Filter.map_congr hcongr]
      change Filter.map (e.symm ∘ fun u : EllUniformDomain ω₁ τ z_S ↦ XE ω₁ q u.1) (𝓝 u₀) =
        𝓝 (φ u₀)
      rw [← Filter.map_map, hnhds_X, hnhds_symm]
    exact hmap_eq.ge
  have horbit : ∀ {u₁ u₂ : EllUniformDomain ω₁ τ z_S},
      φ u₁ = φ u₂ ↔ u₁ ∈ AddAction.orbit (ℤ × ℤ) u₂ := by
    intro u₁ u₂
    obtain ⟨hu₁_Λ, hu₁_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u₁.2
    obtain ⟨hu₂_Λ, hu₂_2Λ, _, _⟩ := mem_ellUniformDomain_iff.mp u₂.2
    constructor
    · intro hfeq
      have hXeq : XE ω₁ q u₁.1 = XE ω₁ q u₂.1 := by
        simpa only [φ, q, ellCoverMapNF_coordX] using congrArg (· (ellCoordXNF k A B x_S)) hfeq
      have hYeq : YE ω₁ q u₁.1 = YE ω₁ q u₂.1 := by
        simpa only [φ, q, ellCoverMapNF_coordY] using congrArg (· (ellCoordYNF k A B x_S)) hfeq
      have hx_t : tateShortX (uParam ω₁ u₁.1) q = tateShortX (uParam ω₁ u₂.1) q :=
        mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁)) hXeq
      have hp1 : ∀ m : ℤ, q ^ m * uParam ω₁ u₁.1 ≠ 1 := fun m hm ↦
        hu₁_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u₁.1).mpr ⟨m, hm⟩)
      have hp2 : ∀ m : ℤ, q ^ m * uParam ω₁ u₂.1 ≠ 1 := fun m hm ↦
        hu₂_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ u₂.1).mpr ⟨m, hm⟩)
      rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ u₁.1)
          (uParam_ne_zero ω₁ u₂.1) hp1 hp2 hx_t with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hdiff_Λ : u₁.1 - u₂.1 ∈ Λ :=
          (mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u₁.1 - u₂.1)).mpr
            ⟨m, by rwa [uParam_sub hω₁]⟩
        rcases hdiff_Λ with ⟨m₁, m₂, hm_eq⟩
        refine ⟨(m₁, m₂), Subtype.ext ?_⟩
        rw [coe_vadd_ellUniformDomain, ← hm_eq]; ring
      · exfalso
        have hsum_Λ : u₁.1 + u₂.1 ∈ Λ :=
          (mem_periodLattice_iff_pow_mul_uParam hω₁ τ (u₁.1 + u₂.1)).mpr
            ⟨m, by rwa [uParam_add hω₁]⟩
        have hY_neg : YE ω₁ q u₁.1 = -YE ω₁ q u₂.1 := by
          have heq : u₁.1 = -u₂.1 + (u₁.1 + u₂.1) := by ring
          conv_lhs => rw [heq]
          rw [YE_add_period hω₁ τ (-u₂.1) hsum_Λ, YE_neg ω₁ hq1]
        have hY2_0 : YE ω₁ q u₂.1 = 0 := by
          apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
          rw [mul_zero, two_mul]
          exact add_eq_zero_iff_eq_neg.mpr (hYeq.symm.trans hY_neg)
        exact (hasDerivAt_YE hω₁ τ hA_τ hB_τ hu₂_Λ hu₂_2Λ).1 hY2_0
    · rintro ⟨⟨m₁, m₂⟩, rfl⟩
      have hlam : (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∈ Λ := ⟨m₁, m₂, rfl⟩
      exact puncturedEllipticCoverNF_pt_ext
        (by rw [ellCoverMapNF_coordX, ellCoverMapNF_coordX, coe_vadd_ellUniformDomain]
            exact XE_add_period hω₁ τ u₂.1 hlam)
        (by rw [ellCoverMapNF_coordY, ellCoverMapNF_coordY, coe_vadd_ellUniformDomain]
            exact YE_add_period hω₁ τ u₂.1 hlam)
  have hdisj : ∀ u : EllUniformDomain ω₁ τ z_S,
      ∃ V ∈ 𝓝 u, ∀ m : ℤ × ℤ, ((m +ᵥ ·) '' V ∩ V).Nonempty → m = 0 := by
    intro u
    have hH_pos : 0 < ω₁ * τ.im := mul_pos hω₁ τ.im_pos
    let δ : ℝ := min ω₁ (ω₁ * τ.im) / 3
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    let V : Set (EllUniformDomain ω₁ τ z_S) := Subtype.val ⁻¹' Metric.ball u.1 δ
    have hV_nhds : V ∈ 𝓝 u :=
      continuous_subtype_val.continuousAt (Metric.ball_mem_nhds u.1 hδ_pos)
    refine ⟨V, hV_nhds, ?_⟩
    rintro ⟨m₁, m₂⟩ ⟨_, ⟨v, hv, rfl⟩, hv'⟩
    simp only [V, Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hv hv'
    let lam : ℂ := (m₁ : ℂ) * (ω₁ : ℂ) + (m₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))
    have hlam_eq : lam = (((m₁, m₂) +ᵥ v : EllUniformDomain ω₁ τ z_S).1 - u.1) - (v.1 - u.1) := by
      rw [coe_vadd_ellUniformDomain]; dsimp [lam]; ring
    have hnorm_lam : ‖lam‖ < 2 * δ := by
      calc ‖lam‖ = ‖(((m₁, m₂) +ᵥ v : EllUniformDomain ω₁ τ z_S).1 - u.1) - (v.1 - u.1)‖ := by
              rw [hlam_eq]
        _ ≤ ‖((m₁, m₂) +ᵥ v : EllUniformDomain ω₁ τ z_S).1 - u.1‖ + ‖v.1 - u.1‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add hv' hv
        _ = 2 * δ := by ring
    have hm₂_0 : m₂ = 0 := by
      by_contra hm₂_ne
      have hm₂_ge1 : (1 : ℝ) ≤ |(m₂ : ℝ)| := by
        have ha : 1 ≤ m₂.natAbs := Int.natAbs_pos.mpr hm₂_ne
        have hc : ((m₂.natAbs : ℕ) : ℝ) = |(m₂ : ℝ)| := by simp
        rw [← hc]; exact_mod_cast ha
      have him_lam : |lam.im| = |(m₂ : ℝ)| * (ω₁ * τ.im) := by
        have hli : lam.im = (m₂ : ℝ) * (ω₁ * τ.im) := by
          dsimp [lam]
          simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im,
            mul_zero, zero_mul, add_zero, zero_add]
        rw [hli, abs_mul, abs_of_pos hH_pos]
      have h1 : ω₁ * τ.im ≤ ‖lam‖ :=
        calc ω₁ * τ.im = 1 * (ω₁ * τ.im) := (one_mul _).symm
          _ ≤ |(m₂ : ℝ)| * (ω₁ * τ.im) := mul_le_mul_of_nonneg_right hm₂_ge1 hH_pos.le
          _ = |lam.im| := him_lam.symm
          _ ≤ ‖lam‖ := Complex.abs_im_le_norm lam
      have h2 : 2 * δ ≤ (2 / 3 : ℝ) * (ω₁ * τ.im) := by
        dsimp [δ]; linarith [min_le_right ω₁ (ω₁ * τ.im)]
      linarith
    have hm₁_0 : m₁ = 0 := by
      by_contra hm₁_ne
      have hm₁_ge1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
        have ha : 1 ≤ m₁.natAbs := Int.natAbs_pos.mpr hm₁_ne
        have hc : ((m₁.natAbs : ℕ) : ℝ) = |(m₁ : ℝ)| := by simp
        rw [← hc]; exact_mod_cast ha
      have hnorm_m1 : ‖lam‖ = |(m₁ : ℝ)| * ω₁ := by
        have hle : lam = (m₁ : ℂ) * (ω₁ : ℂ) := by
          dsimp [lam]; rw [hm₂_0]; simp
        rw [hle, norm_mul, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hω₁]
      have h1 : ω₁ ≤ ‖lam‖ := by rw [hnorm_m1]; nlinarith
      have h2 : 2 * δ ≤ (2 / 3 : ℝ) * ω₁ := by
        dsimp [δ]; linarith [min_le_left ω₁ (ω₁ * τ.im)]
      linarith
    exact Prod.ext hm₁_0 hm₂_0
  exact {
    toIsQuotientMap := hφ_open.isQuotientMap hφ_cont hφ_surj
    continuous_const_vadd := (instContinuousConstVAddEllUniformDomain ω₁ τ z_S).1
    apply_eq_iff_mem_orbit := horbit
    disjoint := hdisj
  }

abbrev ellCoverContMapNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S) :
    C(EllUniformDomain ω₁ τ z_S, (puncturedEllipticCoverNF k A B x_S).Pt ι) :=
  ⟨ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S,
    continuous_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S⟩

theorem pull_smul_D_ellCoordXNF_eval {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    [IsAnalyticCurve (EllUniformDomain ω₁ τ z_S)]
    [IsAnalyticCurve ((puncturedEllipticCoverNF k A B x_S).Pt ι)]
    (g_alg : puncturedEllipticCoverNF k A B x_S)
    {p : ℂ → EllUniformDomain ω₁ τ z_S} {t : ℂ} (hp : HolAt p t) :
    (OneForm.pull (ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S)
      (holAt_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S)
      (oneForm ι (g_alg • KaehlerDifferential.D k _ (ellCoordXNF k A B x_S)))).eval p t =
      ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S (p t) g_alg *
        (2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 *
          deriv (fun s ↦ (p s).1) t) := by
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  rw [OneForm.pull_eval φ hφ _ hp, oneForm_eval_smul]
  change ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S (p t) g_alg *
      (oneForm ι (KaehlerDifferential.D k _ (ellCoordXNF k A B x_S))).eval
        (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S ∘ p) t = _
  rw [oneForm_eval_D ι ((hφ (p t)).comp hp)]
  have hcoord :
      (fun s : ℂ ↦ (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S ∘ p) s (ellCoordXNF k A B x_S)) =
        ((XE ω₁ q) ∘ fun s : ℂ ↦ (p s).1) := by
    ext s; exact ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S (p s)
  rw [hcoord]
  have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
    (hp.subtype_val).analyticAt.differentiableAt.hasDerivAt
  have hX_der : HasDerivAt (XE ω₁ q) (2 * YE ω₁ q ((fun s : ℂ ↦ (p s).1) t))
      ((fun s : ℂ ↦ (p s).1) t) :=
    (hasDerivAt_ZE_and_XE hω₁ τ (mem_ellUniformDomain_iff.mp (p t).2).1).2
  have hcomp_der := HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hX_der hp_der
  rw [hcomp_der.deriv]

theorem regularWord_map_ellFormInvNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    [IsAnalyticCurve ((puncturedEllipticCoverNF k A B x_S).Pt ι)]
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁) :
    regularWord (δ.map (ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S))
      [ellFormInvNF k A B x_S] = u₁.1 - u₀.1 := by
  let _ : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  rw [regularWord, List.map_singleton, iteratedIntegral_map δ φ hφ, List.map_singleton]
  have hform : OneForm.pull φ hφ (oneForm ι (ellFormInvNF k A B x_S)) =
      OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1) (fun _ ↦ regAt_subtype_val) := by
    ext p t hp
    unfold ellFormInvNF
    rw [pull_smul_D_ellCoordXNF_eval ι hω₁ τ hA_τ hB_τ hz_S hx_S _ hp,
      ellCoverMapNF_invTwoY ι hω₁ τ hA_τ hB_τ hz_S hx_S (p t),
      OneForm.d_eval _ _ hp]
    have h2y : 2 * YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (p t).1 ≠ 0 :=
      mul_ne_zero two_ne_zero
        (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
          (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
    dsimp only [Function.comp_def]
    rw [← mul_assoc, inv_mul_cancel₀ h2y, one_mul]
  rw [hform, Curves.single_d]

theorem regularWord_map_ellFormXNF {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    [IsAnalyticCurve ((puncturedEllipticCoverNF k A B x_S).Pt ι)]
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    regularWord (δ.map (ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S))
      [ellFormXNF k A B x_S] = ellZetaPrim ω₁ q u₁.1 - ellZetaPrim ω₁ q u₀.1 := by
  dsimp only
  let _ : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hΛ_open : IsOpen (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    (isClosed_periodLattice hω₁ τ).isOpen_compl
  have hdiff_prim : DifferentiableOn ℂ (ellZetaPrim ω₁ q)
      (periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))ᶜ :=
    fun _ hw ↦ (hasDerivAt_ellZetaPrim hω₁ τ hw).differentiableAt.differentiableWithinAt
  have hf_hol : ∀ v : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ ellZetaPrim ω₁ q u.1) v := fun v ↦
    (holAt_iff.mpr (hdiff_prim.analyticAt
      (hΛ_open.mem_nhds (mem_ellUniformDomain_iff.mp v.2).1))).comp regAt_subtype_val
  rw [regularWord, List.map_singleton, iteratedIntegral_map δ φ hφ, List.map_singleton]
  have hform : OneForm.pull φ hφ (oneForm ι (ellFormXNF k A B x_S)) =
      OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ ellZetaPrim ω₁ q u.1) hf_hol := by
    ext p t hp
    unfold ellFormXNF
    rw [pull_smul_D_ellCoordXNF_eval ι hω₁ τ hA_τ hB_τ hz_S hx_S _ hp,
      map_mul, ellCoverMapNF_coordX, ellCoverMapNF_invTwoY,
      OneForm.d_eval _ _ hp]
    have h2y : 2 * YE ω₁ q (p t).1 ≠ 0 :=
      mul_ne_zero two_ne_zero
        (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
          (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
    have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
      (hp.subtype_val).analyticAt.differentiableAt.hasDerivAt
    have hZ_der : HasDerivAt (ellZetaPrim ω₁ q) (XE ω₁ q ((fun s : ℂ ↦ (p s).1) t))
        ((fun s : ℂ ↦ (p s).1) t) :=
      hasDerivAt_ellZetaPrim hω₁ τ (mem_ellUniformDomain_iff.mp (p t).2).1
    have hcomp_der := HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hZ_der hp_der
    change XE ω₁ q (p t).1 * (2 * YE ω₁ q (p t).1)⁻¹ *
        (2 * YE ω₁ q (p t).1 * deriv (fun s : ℂ ↦ (p s).1) t) =
      deriv ((ellZetaPrim ω₁ q) ∘ fun s : ℂ ↦ (p s).1) t
    rw [hcomp_der.deriv]
    calc XE ω₁ q (p t).1 * (2 * YE ω₁ q (p t).1)⁻¹ *
          (2 * YE ω₁ q (p t).1 * deriv (fun s : ℂ ↦ (p s).1) t)
        = XE ω₁ q (p t).1 * ((2 * YE ω₁ q (p t).1)⁻¹ * (2 * YE ω₁ q (p t).1)) *
            deriv (fun s : ℂ ↦ (p s).1) t := by ring
      _ = XE ω₁ q (p t).1 * deriv (fun s : ℂ ↦ (p s).1) t := by
            rw [inv_mul_cancel₀ h2y, mul_one]
  rw [hform, Curves.single_d]

theorem hasDerivAt_psiTheta_of_not_mem_ellBadSetNF {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z_S x₀ y₀ : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = x₀)
    (hy_S : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = y₀)
    {w : ℂ} (hw : w ∉ ellBadSet ω₁ τ z_S) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    psiTheta ω₁ q z_S w ≠ 0 ∧
      HasDerivAt (psiTheta ω₁ q z_S)
        ((2 * y₀ * (XE ω₁ q w - x₀)⁻¹ + 2 * ZE ω₁ q z_S) *
          psiTheta ω₁ q z_S w) w := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  obtain ⟨hw_Λ, _, hw_sub, hw_add⟩ := mem_ellUniformDomain_iff.mp hw
  have hth_sub_ne : thetaSym ω₁ q (w - z_S) ≠ 0 :=
    fun h0 ↦ hw_sub ((thetaSym_eq_zero_iff hω₁ τ _).mp h0)
  have hth_add_ne : thetaSym ω₁ q (w + z_S) ≠ 0 :=
    fun h0 ↦ hw_add ((thetaSym_eq_zero_iff hω₁ τ _).mp h0)
  have hpsi_ne : psiTheta ω₁ q z_S w ≠ 0 := div_ne_zero hth_sub_ne hth_add_ne
  have hd_sub : HasDerivAt (fun v : ℂ ↦ thetaSym ω₁ q (v - z_S))
      (-ZE ω₁ q (w - z_S) * thetaSym ω₁ q (w - z_S)) w := by
    have hd1 : HasDerivAt (thetaSym ω₁ q)
        (-ZE ω₁ q (w - z_S) * thetaSym ω₁ q (w - z_S)) (w - z_S) := by
      have hd := (differentiable_thetaSym ω₁ hq1 (w - z_S)).hasDerivAt
      have hld := logDeriv_thetaSym_eq_neg_ZE hω₁ τ hw_sub
      dsimp only at hld
      rw [logDeriv_apply, div_eq_iff hth_sub_ne] at hld
      rwa [hld] at hd
    have hlin : HasDerivAt (fun v : ℂ ↦ v - z_S) 1 w := by
      simpa using (hasDerivAt_id w).sub_const z_S
    have hc := HasDerivAt.comp (h := fun v : ℂ ↦ v - z_S) w hd1 hlin
    rwa [mul_one] at hc
  have hd_add : HasDerivAt (fun v : ℂ ↦ thetaSym ω₁ q (v + z_S))
      (-ZE ω₁ q (w + z_S) * thetaSym ω₁ q (w + z_S)) w := by
    have hd1 : HasDerivAt (thetaSym ω₁ q)
        (-ZE ω₁ q (w + z_S) * thetaSym ω₁ q (w + z_S)) (w + z_S) := by
      have hd := (differentiable_thetaSym ω₁ hq1 (w + z_S)).hasDerivAt
      have hld := logDeriv_thetaSym_eq_neg_ZE hω₁ τ hw_add
      dsimp only at hld
      rw [logDeriv_apply, div_eq_iff hth_add_ne] at hld
      rwa [hld] at hd
    have hlin : HasDerivAt (fun v : ℂ ↦ v + z_S) 1 w := by
      simpa using (hasDerivAt_id w).add_const z_S
    have hc := HasDerivAt.comp (h := fun v : ℂ ↦ v + z_S) w hd1 hlin
    rwa [mul_one] at hc
  have hd_div := hd_sub.div hd_add hth_add_ne
  have hX_ne : XE ω₁ q w ≠ XE ω₁ q z_S := by
    intro hxeq
    have hxt : tateShortX (uParam ω₁ w) q = tateShortX (uParam ω₁ z_S) q :=
      mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁)) hxeq
    have hpw : ∀ m : ℤ, q ^ m * uParam ω₁ w ≠ 1 := fun m hm ↦
      hw_Λ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ w).mpr ⟨m, hm⟩)
    have hpz : ∀ m : ℤ, q ^ m * uParam ω₁ z_S ≠ 1 := fun m hm ↦
      hz_S ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z_S).mpr ⟨m, hm⟩)
    rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ w) (uParam_ne_zero ω₁ z_S)
        hpw hpz hxt with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact hw_sub ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (w - z_S)).mpr
        ⟨m, by rwa [uParam_sub hω₁]⟩)
    · exact hw_add ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ (w + z_S)).mpr
        ⟨m, by rwa [uParam_add hω₁]⟩)
  have hz_neg : -z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) :=
    fun hm ↦ hz_S (by simpa using neg_mem_periodLattice hm)
  have hq_def : cexp (2 * Real.pi * I * (τ : ℂ)) = q := rfl
  have hch_pos := ZE_chord_slope hω₁ τ hw_Λ hz_S hw_add hX_ne
  have hch_neg := ZE_chord_slope hω₁ τ hw_Λ hz_neg
    (by simpa only [sub_eq_add_neg] using hw_sub) (by rwa [XE_neg])
  dsimp only at hch_pos hch_neg
  rw [← sub_eq_add_neg, ZE_neg hω₁ τ hz_S, XE_neg, YE_neg ω₁ hq1, hx_S, hy_S, hq_def] at hch_neg
  rw [hx_S, hy_S, hq_def] at hch_pos
  have hsub_ne : XE ω₁ q w - x₀ ≠ 0 := by rwa [← hx_S, sub_ne_zero]
  have hZ_diff : ZE ω₁ q (w + z_S) - ZE ω₁ q (w - z_S) =
      2 * y₀ * (XE ω₁ q w - x₀)⁻¹ + 2 * ZE ω₁ q z_S := by
    rw [hch_pos, hch_neg]
    field_simp [hsub_ne]
    ring
  refine ⟨hpsi_ne, ?_⟩
  have hder_eq : ((-ZE ω₁ q (w - z_S) * thetaSym ω₁ q (w - z_S)) * thetaSym ω₁ q (w + z_S) -
      thetaSym ω₁ q (w - z_S) * (-ZE ω₁ q (w + z_S) * thetaSym ω₁ q (w + z_S))) /
      thetaSym ω₁ q (w + z_S) ^ 2 =
      (2 * y₀ * (XE ω₁ q w - x₀)⁻¹ + 2 * ZE ω₁ q z_S) *
        psiTheta ω₁ q z_S w := by
    rw [← hZ_diff]
    unfold psiTheta
    field_simp [hth_add_ne]
    ring
  rw [← hder_eq]
  exact hd_div

theorem psiTheta_eq_mul_cexp_regularWord_map_ellFormThirdNF
    {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S y_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (hy_S : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι y_S)
    [IsAnalyticCurve ((puncturedEllipticCoverNF k A B x_S).Pt ι)]
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    psiTheta ω₁ q z_S u₁.1 =
      psiTheta ω₁ q z_S u₀.1 *
        cexp (regularWord (δ.map (ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S))
          [ellFormThirdNF k A B x_S y_S] + 2 * ZE ω₁ q z_S * (u₁.1 - u₀.1)) := by
  dsimp only
  let _ : IsAnalyticCurve (EllUniformDomain ω₁ τ z_S) :=
    isAnalyticCurve_ellUniformDomain hω₁ τ z_S
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let hφ := holAt_ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let ω₃ := OneForm.pull φ hφ (oneForm ι (ellFormThirdNF k A B x_S y_S))
  have hU_open : IsOpen (ellBadSet ω₁ τ z_S)ᶜ := (isClosed_ellBadSet hω₁ τ z_S).isOpen_compl
  have hdiff_psi : DifferentiableOn ℂ (psiTheta ω₁ q z_S) (ellBadSet ω₁ τ z_S)ᶜ :=
    fun _ hw ↦ (hasDerivAt_psiTheta_of_not_mem_ellBadSetNF hω₁ τ hz_S hx_S hy_S hw).2.differentiableAt.differentiableWithinAt
  have hpsi_hol : ∀ v : EllUniformDomain ω₁ τ z_S,
      HolAt (fun u : EllUniformDomain ω₁ τ z_S ↦ psiTheta ω₁ q z_S u.1) v := fun v ↦
    (holAt_iff.mpr (hdiff_psi.analyticAt (hU_open.mem_nhds v.2))).comp regAt_subtype_val
  let E_fn : PathFn u₀ ℂ := fun u δ' ↦
    (-1 : ℂ) * (iteratedIntegral δ' [ω₃] + (2 * ZE ω₁ q z_S) * (u.1 - u₀.1))
  let G_fn : PathFn u₀ ℂ := fun u δ' ↦ cexp (E_fn δ') * psiTheta ω₁ q z_S u.1
  have hG_const : ∀ ⦃v : EllUniformDomain ω₁ τ z_S⦄ (δ' : πpath u₀ v),
      HasPathDerivAt G_fn δ' (fun _ _ ↦ 0) := by
    intro v δ'
    have hd_int : HasPathDerivAt (fun _ η ↦ iteratedIntegral η [ω₃]) δ' ω₃.eval :=
      Curves.single_deriv δ' ω₃
    have hd_val : HasPathDerivAt (fun u _ ↦ u.1 - u₀.1) δ'
        (fun p t ↦ (OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
          (fun _ ↦ regAt_subtype_val)).eval p t - 0) :=
      (Curves.pathDeriv_of_hol (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
        (fun _ ↦ regAt_subtype_val) δ').sub (HasPathDerivAt.const δ' u₀.1)
    have hd_E : HasPathDerivAt E_fn δ'
        (fun p t ↦ (-1 : ℂ) * (ω₃.eval p t +
          (2 * ZE ω₁ q z_S) * ((OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
            (fun _ ↦ regAt_subtype_val)).eval p t - 0))) :=
      (hd_int.add (hd_val.const_mul (2 * ZE ω₁ q z_S))).const_mul (-1 : ℂ)
    have hd_psi := Curves.pathDeriv_of_hol
      (fun u : EllUniformDomain ω₁ τ z_S ↦ psiTheta ω₁ q z_S u.1) hpsi_hol δ'
    refine ((hasPathDerivAt_cexp hd_E).mul hd_psi).congr fun p t hpt hp ↦ ?_
    have hω₃_eval : ω₃.eval p t =
        2 * ι y_S * (XE ω₁ q (p t).1 - ι x_S)⁻¹ * deriv (fun s ↦ (p s).1) t := by
      dsimp only [ω₃]
      unfold ellFormThirdNF
      rw [pull_smul_D_ellCoordXNF_eval ι hω₁ τ hA_τ hB_τ hz_S hx_S _ hp,
        map_mul, map_mul, Sol.commutes, map_mul, map_ofNat,
        ellCoverMapNF_invSubXs, ellCoverMapNF_invTwoY]
      have h2y : 2 * YE ω₁ q (p t).1 ≠ 0 :=
        mul_ne_zero two_ne_zero
          (hasDerivAt_YE hω₁ τ hA_τ hB_τ (mem_ellUniformDomain_iff.mp (p t).2).1
            (mem_ellUniformDomain_iff.mp (p t).2).2.1).1
      calc 2 * ι y_S * (XE ω₁ q (p t).1 - ι x_S)⁻¹ * (2 * YE ω₁ q (p t).1)⁻¹ *
            (2 * YE ω₁ q (p t).1 * deriv (fun s ↦ (p s).1) t)
          = 2 * ι y_S * (XE ω₁ q (p t).1 - ι x_S)⁻¹ *
              ((2 * YE ω₁ q (p t).1)⁻¹ * (2 * YE ω₁ q (p t).1)) *
              deriv (fun s ↦ (p s).1) t := by ring
        _ = 2 * ι y_S * (XE ω₁ q (p t).1 - ι x_S)⁻¹ * deriv (fun s ↦ (p s).1) t := by
              rw [inv_mul_cancel₀ h2y, mul_one]
    have hd_u : (OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ u.1)
        (fun _ ↦ regAt_subtype_val)).eval p t = deriv (fun s ↦ (p s).1) t := by
      rw [OneForm.d_eval _ _ hp]; rfl
    have hd_psi_eval : (OneForm.d (fun u : EllUniformDomain ω₁ τ z_S ↦ psiTheta ω₁ q z_S u.1)
        hpsi_hol).eval p t =
        ((2 * ι y_S * (XE ω₁ q (p t).1 - ι x_S)⁻¹ + 2 * ZE ω₁ q z_S) *
          psiTheta ω₁ q z_S (p t).1) * deriv (fun s ↦ (p s).1) t := by
      rw [OneForm.d_eval _ _ hp]
      have hp_der : HasDerivAt (fun s : ℂ ↦ (p s).1) (deriv (fun s : ℂ ↦ (p s).1) t) t :=
        (hp.subtype_val).analyticAt.differentiableAt.hasDerivAt
      have hpsi_der : HasDerivAt (psiTheta ω₁ q z_S)
          ((2 * ι y_S * (XE ω₁ q ((fun s : ℂ ↦ (p s).1) t) - ι x_S)⁻¹ +
            2 * ZE ω₁ q z_S) * psiTheta ω₁ q z_S ((fun s : ℂ ↦ (p s).1) t))
          ((fun s : ℂ ↦ (p s).1) t) :=
        (hasDerivAt_psiTheta_of_not_mem_ellBadSetNF hω₁ τ hz_S hx_S hy_S (p t).2).2
      have hcomp_der := HasDerivAt.comp (h := fun s : ℂ ↦ (p s).1) t hpsi_der hp_der
      exact hcomp_der.deriv
    rw [hω₃_eval, hd_u, hd_psi_eval, hpt]
    ring
  have hconst := PathFn.const_of_deriv_zero hG_const δ
  have hrefl : G_fn (.refl u₀) = psiTheta ω₁ q z_S u₀.1 := by
    dsimp only [G_fn, E_fn]
    rw [iteratedIntegral_refl_cons, sub_self, mul_zero, add_zero, mul_zero,
      Complex.exp_zero, one_mul]
  rw [hrefl] at hconst
  have hint_eq : iteratedIntegral δ [ω₃] =
      regularWord (δ.map φ) [ellFormThirdNF k A B x_S y_S] := by
    rw [regularWord, List.map_singleton, iteratedIntegral_map δ φ hφ, List.map_singleton]
  dsimp only [G_fn, E_fn] at hconst
  rw [hint_eq] at hconst
  set A_exp := regularWord (δ.map φ) [ellFormThirdNF k A B x_S y_S] +
    2 * ZE ω₁ q z_S * (u₁.1 - u₀.1)
  calc psiTheta ω₁ q z_S u₁.1
      = (cexp ((-1 : ℂ) * A_exp) * psiTheta ω₁ q z_S u₁.1) * cexp A_exp := by
        rw [mul_comm (cexp _), mul_assoc, ← Complex.exp_add]
        have h0 : (-1 : ℂ) * A_exp + A_exp = 0 := by ring
        rw [h0, Complex.exp_zero, mul_one]
    _ = psiTheta ω₁ q z_S u₀.1 * cexp A_exp := by rw [hconst]

theorem exists_lift_path_ellUniformDomainNF {k : Type} [Field k] [CharZero k]
    {A B : ℤ} {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (u₀ : EllUniformDomain ω₁ τ z_S)
    {y : (puncturedEllipticCoverNF k A B x_S).Pt ι}
    (γ : πpath (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀) y) :
    ∃ (u₁ : EllUniformDomain ω₁ τ z_S)
      (hu₁ : ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₁ = y)
      (δ : πpath u₀ u₁),
      (δ.map (ellCoverContMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S)).cast rfl hu₁.symm = γ := by
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  have hCov := (isAddQuotientCoveringMap_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S).isCoveringMap
  induction γ using Path.Homotopic.Quotient.ind with
  | _ p =>
    obtain ⟨Γ, hΓ_comp, hΓ0⟩ := hCov.exists_path_lifts p.toContinuousMap u₀ p.source
    let u₁ : EllUniformDomain ω₁ τ z_S := Γ 1
    have hu₁ : ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₁ = y :=
      (congrFun hΓ_comp 1).trans p.target
    let p_lift : Path u₀ u₁ := ⟨Γ, hΓ0, rfl⟩
    refine ⟨u₁, hu₁, .mk p_lift, ?_⟩
    have hp_eq : (p_lift.map φ.continuous).cast rfl hu₁.symm = p := by
      apply Path.ext
      funext s
      exact congrFun hΓ_comp s
    change Path.Homotopic.Quotient.mk ((p_lift.map φ.continuous).cast rfl hu₁.symm) =
      Path.Homotopic.Quotient.mk p
    rw [hp_eq]

theorem loop_periods_on_puncturedEllipticCoverNF
    {k : Type} [Field k] [CharZero k] {A B : ℤ} {x_S y_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    (hy_S : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι y_S)
    [IsAnalyticCurve ((puncturedEllipticCoverNF k A B x_S).Pt ι)]
    (u₀ : EllUniformDomain ω₁ τ z_S)
    (γ : πpath (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀)
      (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀)) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    ∃ (m : ℤ × ℤ) (w_S : ℤ),
      (∃ (δ : πpath u₀ (m +ᵥ u₀)),
        (δ.map (ellCoverContMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S)).cast rfl
          ((isAddQuotientCoveringMap_ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S).apply_eq_iff_mem_orbit.mpr
            ⟨m, rfl⟩).symm = γ) ∧
      regularWord γ [ellFormInvNF k A B x_S] =
        (m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) ∧
      regularWord γ [ellFormXNF k A B x_S] =
        (m.1 : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) +
          (m.2 : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) ∧
      regularWord γ [ellFormThirdNF k A B x_S y_S] =
        -2 * ZE ω₁ q z_S *
          ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) +
          (m.2 : ℂ) * (2 * scaleLam ω₁ * z_S) + (w_S : ℂ) * (2 * Real.pi * I) := by
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hQ := isAddQuotientCoveringMap_ellCoverMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  obtain ⟨u₁, hu₁, δ, hδ⟩ :=
    exists_lift_path_ellUniformDomainNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u₀ γ
  obtain ⟨m, rfl⟩ := hQ.apply_eq_iff_mem_orbit.mp hu₁
  have hdiff : ((m +ᵥ u₀ : EllUniformDomain ω₁ τ z_S) : ℂ) - u₀.1 =
      (m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
    rw [coe_vadd_ellUniformDomain]; ring
  have hInv : regularWord γ [ellFormInvNF k A B x_S] =
      (m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) := by
    rw [← hδ, regularWord.cast,
      regularWord_map_ellFormInvNF ι hω₁ τ hA_τ hB_τ hz_S hx_S δ, hdiff]
  have hX : regularWord γ [ellFormXNF k A B x_S] =
      (m.1 : ℂ) * (-ellEtaScale ω₁ q * (ω₁ : ℂ)) +
        (m.2 : ℂ) * (scaleLam ω₁ - ellEtaScale ω₁ q * ((ω₁ : ℂ) * (τ : ℂ))) := by
    rw [← hδ, regularWord.cast,
      regularWord_map_ellFormXNF ι hω₁ τ hA_τ hB_τ hz_S hx_S δ]
    have hp := ellZetaPrim_add_period hω₁ τ (mem_ellUniformDomain_iff.mp u₀.2).1 m
    dsimp only at hp
    simpa [coe_vadd_ellUniformDomain] using hp
  have hpsi_eq := psiTheta_eq_mul_cexp_regularWord_map_ellFormThirdNF
    ι hω₁ τ hA_τ hB_τ hz_S hx_S hy_S δ
  dsimp only at hpsi_eq
  have hpsi_per := psiTheta_add_period hω₁ τ z_S u₀.1 m
  dsimp only at hpsi_per
  have hpsi_ne : psiTheta ω₁ q z_S u₀.1 ≠ 0 :=
    (hasDerivAt_psiTheta_of_not_mem_ellBadSetNF hω₁ τ hz_S hx_S hy_S u₀.2).1
  have hexp_eq : cexp (regularWord (δ.map (ellCoverContMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S))
        [ellFormThirdNF k A B x_S y_S] +
      2 * ZE ω₁ q z_S * (((m +ᵥ u₀ : EllUniformDomain ω₁ τ z_S) : ℂ) - u₀.1)) =
      cexp ((m.2 : ℂ) * (2 * scaleLam ω₁ * z_S)) := by
    apply mul_left_cancel₀ hpsi_ne
    change psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S u₀.1 *
        cexp (regularWord (δ.map (ellCoverContMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S))
            [ellFormThirdNF k A B x_S y_S] +
          2 * ZE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S *
            (((m +ᵥ u₀ : EllUniformDomain ω₁ τ z_S) : ℂ) - u₀.1)) =
      psiTheta ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S u₀.1 *
        cexp ((m.2 : ℂ) * (2 * scaleLam ω₁ * z_S))
    rw [← hpsi_eq, coe_vadd_ellUniformDomain, hpsi_per, mul_comm]
  rw [hdiff, Complex.exp_eq_exp_iff_exists_int] at hexp_eq
  obtain ⟨w_S, hw_S⟩ := hexp_eq
  have hThird : regularWord γ [ellFormThirdNF k A B x_S y_S] =
      -2 * ZE ω₁ q z_S *
        ((m.1 : ℂ) * (ω₁ : ℂ) + (m.2 : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) +
        (m.2 : ℂ) * (2 * scaleLam ω₁ * z_S) + (w_S : ℂ) * (2 * Real.pi * I) := by
    rw [← hδ, regularWord.cast]
    linear_combination hw_S
  exact ⟨m, w_S, ⟨δ, hδ⟩, hInv, hX, hThird⟩

end NumberFieldPuncturedEllipticCover

/-! ## Section 2: Polymorphic `[m]`-Division Étale Cover and Monodromy -/

section NumberFieldDivisionCoverMonodromy

abbrev ratToEllCoverNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) :
    ℚ →+* puncturedEllipticCoverNF k A B x_S :=
  (algebraMap k (puncturedEllipticCoverNF k A B x_S)).comp (Rat.castHom k)

def ellDivPolyNF (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : k) (m : ℕ) :
    (puncturedEllipticCoverNF k A B x_S)[X] :=
  (ellDivPhi A B m).map (ratToEllCoverNF k A B x_S) -
    C (ellCoordXNF k A B x_S) *
      (ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S)

theorem monic_ellDivPolyNF (k : Type) [Field k] [CharZero k] {A B : ℤ} (x_S : k) {m : ℕ}
    (hU : ellRawNum A B m ≠ 0)
    (hdeg : (ellDivPsiSq A B m).natDegree < (ellDivPhi A B m).natDegree) :
    (ellDivPolyNF k A B x_S m).Monic := by
  by_cases hnt : Nontrivial (puncturedEllipticCoverNF k A B x_S)
  · have := hnt
    unfold ellDivPolyNF
    have hΦ_orig : (ellDivPhi A B m).Monic := monic_ellDivPhi hU
    have hΦ_mon : ((ellDivPhi A B m).map (ratToEllCoverNF k A B x_S)).Monic := hΦ_orig.map _
    refine hΦ_mon.sub_of_left ?_
    calc (C (ellCoordXNF k A B x_S) *
            (ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S)).degree
        ≤ (C (ellCoordXNF k A B x_S)).degree +
            ((ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S)).degree := degree_mul_le _ _
      _ ≤ 0 + ((ellDivPsiSq A B m).natDegree : WithBot ℕ) :=
            add_le_add degree_C_le ((degree_map_le).trans degree_le_natDegree)
      _ = ((ellDivPsiSq A B m).natDegree : WithBot ℕ) := zero_add _
      _ < ((ellDivPhi A B m).natDegree : WithBot ℕ) := WithBot.coe_lt_coe.mpr hdeg
      _ = ((ellDivPhi A B m).map (ratToEllCoverNF k A B x_S)).degree := by
            rw [Polynomial.degree_eq_natDegree hΦ_mon.ne_zero,
              Polynomial.Monic.natDegree_map hΦ_orig]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact @Subsingleton.elim _ hnt _ _

theorem isUnit_mk_ellDivPsiSqNF (k : Type) [Field k] [CharZero k] {A B : ℤ} (x_S : k) {m : ℕ}
    (hU : ellRawNum A B m ≠ 0) :
    IsUnit (AdjoinRoot.mk (ellDivPolyNF k A B x_S m)
      ((ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S))) := by
  let P_m := ellDivPolyNF k A B x_S m
  let ΦA := (ellDivPhi A B m).map (ratToEllCoverNF k A B x_S)
  let ΨA := (ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S)
  obtain ⟨a, b, hab⟩ := (isCoprime_ellDivPhi_ellDivPsiSq hU).map
    (Polynomial.mapRingHom (ratToEllCoverNF k A B x_S))
  change a * ΦA + b * ΨA = 1 at hab
  have hmk_Φ : AdjoinRoot.mk P_m ΦA =
      AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA := by
    have h0 : AdjoinRoot.mk P_m (ΦA - C (ellCoordXNF k A B x_S) * ΨA) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_mul, AdjoinRoot.mk_C] at h0
    exact sub_eq_zero.mp h0
  have h1 := congrArg (AdjoinRoot.mk P_m) hab
  rw [map_add, map_mul, map_mul, map_one, hmk_Φ] at h1
  exact isUnit_iff_exists_inv.mpr
    ⟨AdjoinRoot.mk P_m a * AdjoinRoot.of P_m (ellCoordXNF k A B x_S) + AdjoinRoot.mk P_m b,
      by linear_combination h1⟩

theorem isUnit_mk_derivative_ellDivPolyNF (k : Type) [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] (x_S : k)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (AdjoinRoot.mk (ellDivPolyNF k A B x_S m) (ellDivPolyNF k A B x_S m).derivative) := by
  let P_m := ellDivPolyNF k A B x_S m
  obtain ⟨hU, _, _, _⟩ := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  have hwron := ellDivPhi_wronskian_sq_cubic_eq hω₁ τ hA_τ hB_τ hm
  let φQ := ratToEllCoverNF k A B x_S
  let ΦA := (ellDivPhi A B m).map φQ
  let ΨA := (ellDivPsiSq A B m).map φQ
  have hmk_Φ : AdjoinRoot.mk P_m ΦA =
      AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA := by
    have h0 : AdjoinRoot.mk P_m (ΦA - C (ellCoordXNF k A B x_S) * ΨA) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_mul, AdjoinRoot.mk_C] at h0
    exact sub_eq_zero.mp h0
  have hder_P : P_m.derivative = ΦA.derivative - C (ellCoordXNF k A B x_S) * ΨA.derivative := by
    dsimp [P_m, ellDivPolyNF, ΦA, ΨA]
    rw [derivative_sub, derivative_C_mul]
  have hmk_wron : AdjoinRoot.mk P_m ((ellDivPhi A B m).derivative * ellDivPsiSq A B m -
        ellDivPhi A B m * (ellDivPsiSq A B m).derivative |>.map φQ) =
      AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, ← Polynomial.derivative_map,
      map_sub, map_mul, map_mul]
    change AdjoinRoot.mk P_m ΦA.derivative * AdjoinRoot.mk P_m ΨA -
        AdjoinRoot.mk P_m ΦA * AdjoinRoot.mk P_m ΨA.derivative = _
    rw [hder_P, map_sub, map_mul, AdjoinRoot.mk_C, hmk_Φ]
    ring
  have hw_map := congrArg (fun p : ℚ[X] ↦ AdjoinRoot.mk P_m (p.map φQ)) hwron
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X] at hw_map
  rw [map_mul, map_pow, hmk_wron] at hw_map
  simp only [map_mul, map_pow, map_add, AdjoinRoot.mk_C] at hw_map
  have hφm_sq : (AdjoinRoot.of P_m (φQ (m : ℚ))) ^ 2 = AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) := by
    rw [← map_pow, ← map_pow]
  change (AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) ^ 2 *
      ((AdjoinRoot.mk P_m X) ^ 3 +
        AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.mk P_m X +
        AdjoinRoot.of P_m (φQ (B : ℚ))) =
      (AdjoinRoot.of P_m (φQ (m : ℚ))) ^ 2 * AdjoinRoot.mk P_m ΨA *
        ((AdjoinRoot.mk P_m ΦA) ^ 3 +
          AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.mk P_m ΦA * (AdjoinRoot.mk P_m ΨA) ^ 2 +
          AdjoinRoot.of P_m (φQ (B : ℚ)) * (AdjoinRoot.mk P_m ΨA) ^ 3) at hw_map
  rw [hφm_sq, hmk_Φ] at hw_map
  have hcubic_Y : (ellCoordXNF k A B x_S) ^ 3 + φQ (A : ℚ) * ellCoordXNF k A B x_S + φQ (B : ℚ) =
      (ellCoordYNF k A B x_S) ^ 2 := by
    simpa [φQ, ratToEllCoverNF] using (ellCoordYNF_sq k A B x_S).symm
  have hrhs_eq : AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * AdjoinRoot.mk P_m ΨA *
        ((AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA) ^ 3 +
          AdjoinRoot.of P_m (φQ (A : ℚ)) *
            (AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA) *
            (AdjoinRoot.mk P_m ΨA) ^ 2 +
          AdjoinRoot.of P_m (φQ (B : ℚ)) * (AdjoinRoot.mk P_m ΨA) ^ 3) =
      AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * (AdjoinRoot.mk P_m ΨA) ^ 4 *
        AdjoinRoot.of P_m ((ellCoordYNF k A B x_S) ^ 2) := by
    have h1 := congrArg (AdjoinRoot.of P_m) hcubic_Y.symm
    rw [map_pow, map_add, map_add, map_pow, map_mul] at h1
    calc AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * AdjoinRoot.mk P_m ΨA *
          ((AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA) ^ 3 +
            AdjoinRoot.of P_m (φQ (A : ℚ)) *
              (AdjoinRoot.of P_m (ellCoordXNF k A B x_S) * AdjoinRoot.mk P_m ΨA) *
              (AdjoinRoot.mk P_m ΨA) ^ 2 +
            AdjoinRoot.of P_m (φQ (B : ℚ)) * (AdjoinRoot.mk P_m ΨA) ^ 3)
        = AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * (AdjoinRoot.mk P_m ΨA) ^ 4 *
            ((AdjoinRoot.of P_m (ellCoordXNF k A B x_S)) ^ 3 +
              AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.of P_m (ellCoordXNF k A B x_S) +
              AdjoinRoot.of P_m (φQ (B : ℚ))) := by ring
      _ = AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * (AdjoinRoot.mk P_m ΨA) ^ 4 *
            AdjoinRoot.of P_m ((ellCoordYNF k A B x_S) ^ 2) := by
            rw [← h1, ← map_pow (AdjoinRoot.of P_m) (ellCoordYNF k A B x_S) 2]
  rw [hrhs_eq] at hw_map
  have hu_m : IsUnit (AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2))) := by
    have hmQ : ((m : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    exact (IsUnit.mk0 _ hmQ).map ((AdjoinRoot.of P_m).comp φQ)
  have hu_Ψ : IsUnit ((AdjoinRoot.mk P_m ΨA) ^ 4) :=
    (isUnit_mk_ellDivPsiSqNF k x_S hU).pow 4
  have hu_Y : IsUnit (AdjoinRoot.of P_m ((ellCoordYNF k A B x_S) ^ 2)) := by
    have hY_unit : IsUnit (ellCoordYNF k A B x_S) :=
      isUnit_iff_exists_inv.mpr ⟨2 * ellInvTwoYNF k A B x_S, by
        linear_combination two_mul_ellCoordYNF_mul_ellInvTwoYNF k A B x_S⟩
    exact (hY_unit.pow 2).map (AdjoinRoot.of P_m)
  have hu_rhs : IsUnit ((AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) ^ 2 *
      ((AdjoinRoot.mk P_m X) ^ 3 +
        AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.mk P_m X +
        AdjoinRoot.of P_m (φQ (B : ℚ)))) := by
    rw [hw_map]; exact (hu_m.mul hu_Ψ).mul hu_Y
  have hu_sq : IsUnit ((AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) ^ 2) :=
    isUnit_of_mul_isUnit_left hu_rhs
  have hu_prod : IsUnit (AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) := by
    rw [sq] at hu_sq; exact isUnit_of_mul_isUnit_left hu_sq
  exact isUnit_of_mul_isUnit_left hu_prod

abbrev ellDivFinEtNF (k : Type) [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] (x_S : k)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    FinEt k (puncturedEllipticCoverNF k A B x_S) :=
  let P_m := ellDivPolyNF k A B x_S m
  have hprops := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  have hmon : P_m.Monic := monic_ellDivPolyNF k x_S hprops.1 hprops.2.2.1
  have hsep : P_m.Separable :=
    separable_of_isUnit_adjoinRoot_mk_derivative
      (isUnit_mk_derivative_ellDivPolyNF k x_S hω₁ τ hA_τ hB_τ hm)
  letI : Algebra.Etale (puncturedEllipticCoverNF k A B x_S) (AdjoinRoot P_m) :=
    EtRoot.etale_adjoinRoot P_m hmon hsep
  letI : Module.Finite (puncturedEllipticCoverNF k A B x_S) (AdjoinRoot P_m) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' hmon).basis
  { carrier := AdjoinRoot P_m }

def ellDivYAlgNF (k : Type) [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] (x_S : k)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    AdjoinRoot (ellDivPolyNF k A B x_S m) :=
  let P_m := ellDivPolyNF k A B x_S m
  let hu := isUnit_mk_derivative_ellDivPolyNF k x_S hω₁ τ hA_τ hB_τ hm
  AdjoinRoot.of P_m ((m : puncturedEllipticCoverNF k A B x_S) * ellCoordYNF k A B x_S) *
    AdjoinRoot.mk P_m
      ((ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S)) *
    ((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m)

theorem ellDivPolyNF_eval₂_eq_zero {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    Polynomial.eval₂ (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
      (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁) (ellDivPolyNF k A B x_S m) = 0 := by
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let φu := ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u
  have hu_not_Λ : u.1 ∉ Λ := (mem_ellUniformDomain_iff.mp u.2).1
  have hmz₁_not_Λ : (m : ℂ) * z₁ ∉ Λ := fun hmem ↦
    hu_not_Λ (by
      have heq : u.1 = (m : ℂ) * z₁ - ((m : ℂ) * z₁ - u.1) := by ring
      rw [heq]; exact sub_mem_periodLattice hmem hz₁)
  have hz₁_not_Λ : z₁ ∉ Λ := by
    rintro ⟨a, b, hab⟩
    exact hmz₁_not_Λ ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
  have hXE_m : XE ω₁ q ((m : ℂ) * z₁) = XE ω₁ q u.1 := by
    have heq : (m : ℂ) * z₁ = u.1 + ((m : ℂ) * z₁ - u.1) := by ring
    conv_lhs => rw [heq]; exact XE_add_period hω₁ τ u.1 hz₁
  obtain ⟨_, _, _, han⟩ := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  obtain ⟨_, hΦ_eq, _⟩ := han z₁ hz₁_not_Λ hmz₁_not_Λ
  unfold ellDivPolyNF
  rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eval₂_map]
  have hcomm : φu.toRingHom.comp (ratToEllCoverNF k A B x_S) = algebraMap ℚ ℂ :=
    Subsingleton.elim _ _
  have hX_eval : φu.toRingHom (ellCoordXNF k A B x_S) = XE ω₁ q u.1 :=
    ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u
  rw [hcomm, ← Polynomial.eval_map, ← Polynomial.eval_map, hX_eval, ← hXE_m]
  exact sub_eq_zero.mpr hΦ_eq

def ellDivFiberPtNF {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm).Fiber
      (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u) where
  toRingHom := AdjoinRoot.lift (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
    (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁)
    (ellDivPolyNF_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁)
  commutes' _ := AdjoinRoot.lift_of
    (ellDivPolyNF_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁)

theorem ellDivFiberPtNF_root {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
      (AdjoinRoot.root (ellDivPolyNF k A B x_S m)) =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ :=
  AdjoinRoot.lift_root (ellDivPolyNF_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁)

theorem ellDivFiberPtNF_yAlg {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
      (ellDivYAlgNF k x_S hω₁ τ hA_τ hB_τ hm) =
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ := by
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let v := ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
  let P_m := ellDivPolyNF k A B x_S m
  let hu := isUnit_mk_derivative_ellDivPolyNF k x_S hω₁ τ hA_τ hB_τ hm
  have hu_not_Λ : u.1 ∉ Λ := (mem_ellUniformDomain_iff.mp u.2).1
  have hmz₁_not_Λ : (m : ℂ) * z₁ ∉ Λ := fun hmem ↦
    hu_not_Λ (by
      have heq : u.1 = (m : ℂ) * z₁ - ((m : ℂ) * z₁ - u.1) := by ring
      rw [heq]; exact sub_mem_periodLattice hmem hz₁)
  have hz₁_not_Λ : z₁ ∉ Λ := by
    rintro ⟨a, b, hab⟩
    exact hmz₁_not_Λ ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
  have hXE_m : XE ω₁ q ((m : ℂ) * z₁) = XE ω₁ q u.1 := by
    have heq : (m : ℂ) * z₁ = u.1 + ((m : ℂ) * z₁ - u.1) := by ring
    conv_lhs => rw [heq]; exact XE_add_period hω₁ τ u.1 hz₁
  have hYE_m : YE ω₁ q ((m : ℂ) * z₁) = YE ω₁ q u.1 := by
    have heq : (m : ℂ) * z₁ = u.1 + ((m : ℂ) * z₁ - u.1) := by ring
    conv_lhs => rw [heq]; exact YE_add_period hω₁ τ u.1 hz₁
  obtain ⟨_, _, _, han⟩ := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  obtain ⟨hΨ_ne, hΦ_eq, hder_eq⟩ := han z₁ hz₁_not_Λ hmz₁_not_Λ
  have hv_mk : ∀ Q : (puncturedEllipticCoverNF k A B x_S)[X],
      v.toRingHom (AdjoinRoot.mk P_m Q) =
        Polynomial.eval₂ (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
          (XE ω₁ q z₁) Q := fun Q ↦
    AdjoinRoot.lift_mk (ellDivPolyNF_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁) Q
  have hcomm : (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom.comp
      (ratToEllCoverNF k A B x_S) = algebraMap ℚ ℂ :=
    Subsingleton.elim _ _
  have hv_Ψ : v.toRingHom (AdjoinRoot.mk P_m
      ((ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S))) =
      ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) := by
    rw [hv_mk, eval₂_map, hcomm, Polynomial.eval_map]
  have hv_der : v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) =
      ((ellDivPhi A B m).map (algebraMap ℚ ℂ)).derivative.eval (XE ω₁ q z₁) -
        XE ω₁ q u.1 *
          ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).derivative.eval (XE ω₁ q z₁) := by
    rw [hv_mk]
    dsimp [P_m, ellDivPolyNF]
    have hX_eval : (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom (ellCoordXNF k A B x_S) =
        XE ω₁ q u.1 := ellCoverMapNF_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u
    rw [derivative_sub, derivative_C_mul, Polynomial.derivative_map, Polynomial.derivative_map,
      eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eval₂_map, hcomm,
      ← Polynomial.eval_map, ← Polynomial.eval_map,
      Polynomial.derivative_map, Polynomial.derivative_map, hX_eval]
  have hv_der_inv : v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
      v.toRingHom (((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m)) = 1 := by
    rw [← map_mul v.toRingHom]
    change v.toRingHom ((hu.unit : AdjoinRoot P_m) * ((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m)) = 1
    rw [Units.mul_inv, map_one v.toRingHom]
  have hv_der_ne : v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hv_der_inv
  apply mul_left_cancel₀ (mul_ne_zero hv_der_ne hΨ_ne)
  change v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
      ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) *
      v.toRingHom (ellDivYAlgNF k x_S hω₁ τ hA_τ hB_τ hm) = _
  calc v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
        ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) *
        v.toRingHom (ellDivYAlgNF k x_S hω₁ τ hA_τ hB_τ hm)
      = (v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
          v.toRingHom (((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m))) *
        v.toRingHom (AdjoinRoot.of P_m ((m : puncturedEllipticCoverNF k A B x_S) * ellCoordYNF k A B x_S)) *
        v.toRingHom (AdjoinRoot.mk P_m
          ((ellDivPsiSq A B m).map (ratToEllCoverNF k A B x_S))) *
        ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) := by
          unfold ellDivYAlgNF
          rw [map_mul v.toRingHom, map_mul v.toRingHom]
          ring
    _ = (m : ℂ) * YE ω₁ q u.1 *
          (((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁)) ^ 2 := by
          rw [hv_der_inv, one_mul, hv_Ψ]
          have hof : v.toRingHom (AdjoinRoot.of P_m
              ((m : puncturedEllipticCoverNF k A B x_S) * ellCoordYNF k A B x_S)) =
              (m : ℂ) * YE ω₁ q u.1 := by
            have hc := v.commutes' ((m : puncturedEllipticCoverNF k A B x_S) * ellCoordYNF k A B x_S)
            change v.toRingHom (AdjoinRoot.of P_m _) =
              (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom _ at hc
            have hY_eval : (ellCoverMapNF ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
                (ellCoordYNF k A B x_S) = YE ω₁ q u.1 :=
              ellCoverMapNF_coordY ι hω₁ τ hA_τ hB_τ hz_S hx_S u
            rw [hc, map_mul, map_natCast, hY_eval]
          rw [hof]; ring
    _ = v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
          ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) *
          YE ω₁ q z₁ := by
          rw [← hYE_m, hv_der]
          simp only [eval_sub, eval_mul] at hder_eq
          rw [hΦ_eq, hXE_m] at hder_eq
          linear_combination -hder_eq

theorem ellDivPointNF_ext {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    {ι : k →+* ℂ} {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {m : ℕ} {hm : 1 ≤ m}
    {w₁ w₂ : Sol ι (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm)}
    (hbase : (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm).proj ι w₁ =
      (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm).proj ι w₂)
    (hroot : w₁ (AdjoinRoot.root (ellDivPolyNF k A B x_S m)) =
      w₂ (AdjoinRoot.root (ellDivPolyNF k A B x_S m))) :
    w₁ = w₂ := by
  let P_m := ellDivPolyNF k A B x_S m
  refine Sol.ext fun b ↦ ?_
  induction b using AdjoinRoot.induction_on with
  | ih Q =>
    induction Q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      change w₁.toRingHom (AdjoinRoot.mk P_m (p₁ + p₂)) =
        w₂.toRingHom (AdjoinRoot.mk P_m (p₁ + p₂))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change w₁.toRingHom (AdjoinRoot.of P_m a * (AdjoinRoot.root P_m) ^ n) =
        w₂.toRingHom (AdjoinRoot.of P_m a * (AdjoinRoot.root P_m) ^ n)
      rw [map_mul, map_mul, map_pow, map_pow]
      have ha : w₁.toRingHom (AdjoinRoot.of P_m a) = w₂.toRingHom (AdjoinRoot.of P_m a) :=
        DFunLike.congr_fun hbase a
      have hr : w₁.toRingHom (AdjoinRoot.root P_m) = w₂.toRingHom (AdjoinRoot.root P_m) := hroot
      rw [ha, hr]

theorem ellDivFiberNF_ext {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    {ι : k →+* ℂ} {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {m : ℕ} {hm : 1 ≤ m}
    {pt : Sol ι (puncturedEllipticCoverNF k A B x_S)}
    {v₁ v₂ : (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm).Fiber pt}
    (hroot : v₁ (AdjoinRoot.root (ellDivPolyNF k A B x_S m)) =
      v₂ (AdjoinRoot.root (ellDivPolyNF k A B x_S m))) :
    v₁ = v₂ := by
  let B_m := ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm
  have hpt : B_m.point v₁ = B_m.point v₂ :=
    ellDivPointNF_ext ((B_m.proj_point v₁).trans (B_m.proj_point v₂).symm) hroot
  exact Sol.ext fun b ↦ DFunLike.congr_fun hpt b

theorem ellDivFinEtNF_tr_of_map {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : k}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = ι x_S)
    {m : ℕ} (hm : 1 ≤ m)
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁)
    {z₁₀ : ℂ} (hz₁₀ : (m : ℂ) * z₁₀ - u₀.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    have hz₁₁ : (m : ℂ) * (z₁₀ + (u₁.1 - u₀.1) / (m : ℂ)) - u₁.1 ∈
        periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (m : ℂ) * (z₁₀ + (u₁.1 - u₀.1) / (m : ℂ)) - u₁.1 = (m : ℂ) * z₁₀ - u₀.1 := by
        field_simp [hm_ne]; ring
      rwa [heq]
    (ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm).tr
      (.of (δ.map (ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S)))
      (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀) =
      ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁ := by
  intro hz₁₁
  let B_m := ellDivFinEtNF k x_S hω₁ τ hA_τ hB_τ hm
  let φ := ellCoverContMapNF (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let P_m := ellDivPolyNF k A B x_S m
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction δ using Path.Homotopic.Quotient.ind with
  | _ p =>
    let zFn : unitInterval → ℂ := fun s ↦ z₁₀ + ((p s).1 - u₀.1) / (m : ℂ)
    have hzFn_lat : ∀ s : unitInterval, (m : ℂ) * zFn s - (p s).1 ∈ Λ := by
      intro s
      have heq : (m : ℂ) * zFn s - (p s).1 = (m : ℂ) * z₁₀ - u₀.1 := by
        dsimp [zFn]; field_simp [hm_ne]; ring
      rwa [heq]
    have hzFn_not_Λ : ∀ s : unitInterval, zFn s ∉ Λ := by
      intro s ⟨a, b, hab⟩
      have hmz_not : (m : ℂ) * zFn s ∉ Λ := fun hmem ↦
        (mem_ellUniformDomain_iff.mp (p s).2).1 (by
          have heq : (p s).1 = (m : ℂ) * zFn s - ((m : ℂ) * zFn s - (p s).1) := by ring
          rw [heq]; exact sub_mem_periodLattice hmem (hzFn_lat s))
      exact hmz_not ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
    let γ_top : unitInterval → Sol ι B_m := fun s ↦
      B_m.point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s))
    have hγ_cont : Continuous γ_top := by
      rw [Sol.continuous_iff]
      intro b
      induction b using AdjoinRoot.induction_on with
      | ih Q =>
        induction Q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          have heq : (fun s ↦ γ_top s (AdjoinRoot.mk P_m (p₁ + p₂))) =
              fun s ↦ γ_top s (AdjoinRoot.mk P_m p₁) + γ_top s (AdjoinRoot.mk P_m p₂) := by
            ext s
            change (γ_top s).toRingHom (AdjoinRoot.mk P_m (p₁ + p₂)) =
              (γ_top s).toRingHom (AdjoinRoot.mk P_m p₁) +
                (γ_top s).toRingHom (AdjoinRoot.mk P_m p₂)
            rw [map_add, map_add]
          rw [heq]; exact ih₁.add ih₂
        | monomial n a =>
          have heq : (fun s ↦ γ_top s (AdjoinRoot.mk P_m (monomial n a))) =
              fun s ↦ φ (p s) a * (XE ω₁ q (zFn s)) ^ n := by
            ext s
            rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
            let vs := ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s)
            change vs.toRingHom (AdjoinRoot.of P_m a * (AdjoinRoot.root P_m) ^ n) = _
            have hvs_a : vs.toRingHom (AdjoinRoot.of P_m a) = φ (p s) a := vs.commutes' a
            have hvs_r : vs.toRingHom (AdjoinRoot.root P_m) = XE ω₁ q (zFn s) :=
              ellDivFiberPtNF_root ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s)
            rw [map_mul, map_pow, hvs_a, hvs_r]
          rw [heq]
          have ha_cont : Continuous (fun s ↦ φ (p s) a) :=
            (Sol.continuous_apply a).comp (φ.continuous.comp p.continuous)
          have hz_cont : Continuous zFn :=
            continuous_const.add
              (((continuous_subtype_val.comp p.continuous).sub continuous_const).div_const _)
          have hXE_cont : Continuous (fun s ↦ XE ω₁ q (zFn s)) :=
            (differentiableOn_XE hω₁ τ).continuousOn.comp_continuous hz_cont hzFn_not_Λ
          exact ha_cont.mul (hXE_cont.pow n)
    have hγ0 : γ_top 0 =
        B_m.point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀) := by
      have hp0 : p 0 = u₀ := p.source
      have hz0 : zFn 0 = z₁₀ := by dsimp [zFn]; rw [hp0]; simp
      refine ellDivPointNF_ext ?_ ?_
      · rw [B_m.proj_point, B_m.proj_point, hp0]
      · change ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p 0) (hzFn_lat 0) _ =
          ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀ _
        rw [ellDivFiberPtNF_root, ellDivFiberPtNF_root, hz0]
    have hγ1 : γ_top 1 =
        B_m.point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁) := by
      have hp1 : p 1 = u₁ := p.target
      have hz1 : zFn 1 = z₁₀ + (u₁.1 - u₀.1) / (m : ℂ) := by dsimp [zFn]; rw [hp1]
      refine ellDivPointNF_ext ?_ ?_
      · rw [B_m.proj_point, B_m.proj_point, hp1]
      · change ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p 1) (hzFn_lat 1) _ =
          ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁ _
        rw [ellDivFiberPtNF_root, ellDivFiberPtNF_root, hz1]
    let p_up : Path
        (B_m.point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀))
        (B_m.point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁)) :=
      { toFun := γ_top
        continuous_toFun := hγ_cont
        source' := hγ0
        target' := hγ1 }
    refine (B_m.tr_eq_iff _ _ _).mpr ⟨.of (.mk p_up), ?_⟩
    rw [ProPath.map_of, ← ProPath.of_cast]
    refine congrArg ProPath.of ?_
    change Path.Homotopic.Quotient.mk (p_up.map (B_m.proj ι).continuous) =
      ((Path.Homotopic.Quotient.mk p).map φ).cast
        (B_m.proj_point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀))
        (B_m.proj_point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁))
    refine congrArg Path.Homotopic.Quotient.mk ?_
    exact _root_.Path.ext (funext fun s ↦
      B_m.proj_point (ellDivFiberPtNF ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s)))

theorem mem_qbar_of_intermediateField (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (x : L) : (x : ℂ) ∈ qbar :=
  ((Algebra.IsAlgebraic.isAlgebraic x).algHom L.val).isIntegral

theorem ellDivNF_coords_mem_qbar (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {x_S : L} {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = algebraMap L ℂ x_S)
    (pt : Sol (RingHom.id L) (puncturedEllipticCoverNF L A B x_S))
    (u : EllUniformDomain ω₁ τ z_S)
    (hφ : ellCoverMapNF (algebraMap L ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S u =
      pt.extend (algebraMap L ℂ))
    {m : ℕ} (hm : 1 ≤ m)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ∧
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ ∈ qbar ∧
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ ∈ qbar := by
  let ι₀ := algebraMap L ℂ
  let B_m := ellDivFinEtNF L x_S hω₁ τ hA_τ hB_τ hm
  let v := ellDivFiberPtNF ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
  have hz₁_not : z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    intro ⟨a, b, hab⟩
    have hmz_not : (m : ℂ) * z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := fun hmem ↦
      (mem_ellUniformDomain_iff.mp u.2).1 (by
        have heq : u.1 = (m : ℂ) * z₁ - ((m : ℂ) * z₁ - u.1) := by ring
        rw [heq]; exact sub_mem_periodLattice hmem hz₁)
    exact hmz_not ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
  have hpt_alg : (pt.extend ι₀).Algebraic := by
    intro a
    change (pt a : ℂ) ∈ qbar
    exact mem_qbar_of_intermediateField L (pt a)
  have hu_alg : (ellCoverMapNF ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S u).Algebraic :=
    hφ.symm ▸ hpt_alg
  have hv_alg : v.Algebraic := B_m.algebraic hu_alg v
  refine ⟨hz₁_not, ?_, ?_⟩
  · rw [← ellDivFiberPtNF_root ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁]
    exact hv_alg (AdjoinRoot.root _)
  · rw [← ellDivFiberPtNF_yAlg ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁]
    exact hv_alg (ellDivYAlgNF L x_S hω₁ τ hA_τ hB_τ hm)

end NumberFieldDivisionCoverMonodromy

end TruthMines.NumberFieldBsdRegulatorAndPeriods

end
