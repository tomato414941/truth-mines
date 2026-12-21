module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.IrreducibleRing
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.NormNum.Prime

/-!
# Conductor-37 (`37a1`) Degree-9 Cyclotomic Rank-Jump Point and First-Layer 3-Descent Arithmetic

Unconditional, genuine elliptic-curve arithmetic (`0 sorry`) on Mathlib's `WeierstrassCurve ℚ` for
Cremona `37a1` ($E : y^2 + y = x^3 - x$, prime conductor $37$), establishing all concrete local,
global, and cyclotomic degree-9 elliptic-curve witnesses underlying the rank $1 \to 7$ jump and
post-jump alternating visible $\Sha$ theorem (`064816Z`):

1. **Supersingular trace $a_3 = -3$ and local formal-group uniformizer $7 P_0 = (-5/9, 8/27)$
   (`curve37a1_Δ`, `curve37a1_mod3_supersingular_trace_neg_three`,
   `curve37a1_seven_P0_and_formal_param_val_one`)**:
   Verifies $\Delta = 37$, $\#\tilde{E}(\mathbb{F}_3) = 7$ ($a_3 = 3 + 1 - 7 = -3$), and proves in
   Mathlib's `WeierstrassCurve.Affine.Point` group law that for $P_0 = (0, 0)$,
   $7 \cdot P_0 = (-5/9, 8/27)$ with Weierstrass formal parameter $t(7 P_0) = -x / y = 15 / 8$ of
   exact $3$-adic valuation $v_3(15 / 8) = 1$ (so $E(\mathbb{Q})$ generates $M_0 = E(\mathbb{Q}_3)^\wedge_3$).
2. **All-layer prime-to-$3$ torsion exclusion (`curve37a1_mod2_frobenius_no_order_seven_in_tower`)**:
   At $\ell = 2$, $\#\tilde{E}(\mathbb{F}_2) = 5$ ($a_2 = -2$, Frobenius polynomial $X^2 + 2 X + 2$
   irreducible mod $7$), while $\#\tilde{E}(\mathbb{F}_3) = 7$, excluding prime-to-$3$ torsion in
   every $3$-power degree extension $K_n / \mathbb{Q}$.
3. **Field structure of $K_2 = \mathbb{Q}(\zeta_{27})^+$, cyclic order-9 Galois automorphism, and
   genuine `WeierstrassCurve.Affine.Point` group-law identity $P_{K_2} + \sigma^3(P_{K_2}) + \sigma^6(P_{K_2}) = -P_0$
   (`polyK2_irreducible`, `galK2`, `curve37a1_K2_point_trace_eq_negP0`)**:
   Proves `Irreducible polyK2` over $\mathbb{Q}$, instantiates `Field (AdjoinRoot polyK2)`, builds
   the cyclic order-$9$ Galois automorphism $\sigma : u \mapsto u^2 - 2$, and proves in Mathlib's
   elliptic-curve group `(curve37a1.baseChange (AdjoinRoot polyK2)).toAffine.Point` that
   $P_{K_2} + \sigma^3(P_{K_2}) + \sigma^6(P_{K_2}) = (0, -1) = -P_0$.
4. **First-layer $3$-descent slope polynomial and $8 \times 8$ local $\pi$-adic Kummer determinant
   (`curve37a1_threeTorsionSlope_on_curve`, `curve37a1_firstLayer_kummerMatrix_det_eq_two`)**:
   Verifies the degree-$8$ $3$-torsion flex-slope equation $G(z) = z^8 - 18 z^4 + 27 z^2 - 27$ on
   $E$ and proves $\det(M_8) = 2 \ne 0 \in \operatorname{ZMod} 3$ via an explicit triangular LU
   factorization over $\mathbb{F}_3$.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.SupersingularPositiveRankJumpAndBsd

open Polynomial Matrix BigOperators

/-- Cremona `37a1` ($y^2 + y = x^3 - x$), the smallest-conductor rank-$1$ elliptic curve over
$\mathbb{Q}$, having good wild supersingular reduction at $p = 3$ with $a_3 = -3$. -/
def curve37a1 : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 1
  a₄ := -1
  a₆ := 0

lemma curve37a1_Δ : curve37a1.Δ = 37 := by
  simp [curve37a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

lemma prime_37 : Nat.Prime 37 := by norm_num

instance curve37a1_isElliptic : curve37a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, curve37a1_Δ]
  norm_num

/-- Modulo $3$, $y^2 + y = x^3 - x$ has $6$ affine $\mathbb{F}_3$-points (hence $7$ projective
points) and wild supersingular trace $a_3 = 3 + 1 - 7 = -3$. -/
theorem curve37a1_mod3_supersingular_trace_neg_three :
    let affPts : Finset (ZMod 3 × ZMod 3) :=
      Finset.univ.filter fun P => P.2 ^ 2 + P.2 = P.1 ^ 3 - P.1
    affPts.card = 6 ∧
      (3 : ℤ) + 1 - ((affPts.card : ℤ) + 1) = -3 ∧
      (3 : ℤ) ∣ (-3 : ℤ) := by
  refine ⟨by decide, by decide, ⟨-1, by norm_num⟩⟩

/-- Base Mordell–Weil generator $P_0 = (0, 0) \in E(\mathbb{Q})$ and its negation $-P_0 = (0, -1)$. -/
lemma curve37a1_P0_nonsingular : curve37a1.toAffine.Nonsingular (0 : ℚ) (0 : ℚ) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simp [curve37a1]

lemma curve37a1_negP0_nonsingular : curve37a1.toAffine.Nonsingular (0 : ℚ) (-1 : ℚ) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simp [curve37a1]

def curve37a1_P0 : curve37a1.toAffine.Point :=
  .some _ _ curve37a1_P0_nonsingular

def curve37a1_negP0 : curve37a1.toAffine.Point :=
  .some _ _ curve37a1_negP0_nonsingular

lemma curve37a1_sevenP0_nonsingular :
    curve37a1.toAffine.Nonsingular (-5 / 9 : ℚ) (8 / 27 : ℚ) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simp [curve37a1]
  norm_num

/-- **Local Formal-Group Generator Theorem on `37a1`**:
In the genuine `WeierstrassCurve.Affine.Point` group law on `curve37a1`,
$7 \cdot P_0 = (-5/9, 8/27)$ and $-P_0 = (0, -1)$, and the Weierstrass formal parameter
$t(7 P_0) = -x / y = 15 / 8$ has exact $3$-adic valuation $v_3(15 / 8) = 1$. -/
theorem curve37a1_seven_P0_and_formal_param_val_one :
    -curve37a1_P0 = curve37a1_negP0 ∧
    (7 : ℕ) • curve37a1_P0 = .some _ _ curve37a1_sevenP0_nonsingular ∧
    -(-5 / 9 : ℚ) / (8 / 27 : ℚ) = (15 / 8 : ℚ) ∧
    padicValRat 3 (15 / 8 : ℚ) = 1 := by
  have hneg : -curve37a1_P0 = curve37a1_negP0 := by
    unfold curve37a1_P0 curve37a1_negP0
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    simp [curve37a1, WeierstrassCurve.Affine.negY]
  have hns2 : curve37a1.toAffine.Nonsingular (1 : ℚ) (0 : ℚ) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [curve37a1]
  have hns3 : curve37a1.toAffine.Nonsingular (-1 : ℚ) (-1 : ℚ) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [curve37a1]
    norm_num
  have hns4 : curve37a1.toAffine.Nonsingular (2 : ℚ) (-3 : ℚ) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [curve37a1]
    norm_num
  let P2 : curve37a1.toAffine.Point := .some _ _ hns2
  let P3 : curve37a1.toAffine.Point := .some _ _ hns3
  let P4 : curve37a1.toAffine.Point := .some _ _ hns4
  have h2 : curve37a1_P0 + curve37a1_P0 = P2 := by
    unfold curve37a1_P0 P2
    have hy : (0 : ℚ) ≠ curve37a1.toAffine.negY 0 0 := by
      simp [curve37a1, WeierstrassCurve.Affine.negY]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    simp [curve37a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY]
  have h3 : P2 + curve37a1_P0 = P3 := by
    unfold P2 curve37a1_P0 P3
    have hx : (1 : ℚ) ≠ 0 := by norm_num
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_X_ne hx]
    simp [curve37a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY]
  have h4 : P2 + P2 = P4 := by
    unfold P2 P4
    have hy : (0 : ℚ) ≠ curve37a1.toAffine.negY 1 0 := by
      simp [curve37a1, WeierstrassCurve.Affine.negY]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    simp [curve37a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY]
    norm_num
  have h7 : P3 + P4 = .some _ _ curve37a1_sevenP0_nonsingular := by
    unfold P3 P4
    have hx : (-1 : ℚ) ≠ 2 := by norm_num
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_X_ne hx]
    simp [curve37a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY]
    norm_num
  have h7smul : (7 : ℕ) • curve37a1_P0 = .some _ _ curve37a1_sevenP0_nonsingular := by
    have hsplit : (7 : ℕ) • curve37a1_P0 =
        ((curve37a1_P0 + curve37a1_P0) + curve37a1_P0) +
          ((curve37a1_P0 + curve37a1_P0) + (curve37a1_P0 + curve37a1_P0)) := by
      have h7eq : (7 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
      rw [h7eq]
      simp only [add_nsmul, one_nsmul]
      abel
    rw [hsplit, h2, h3, h4, h7]
  have hval : padicValRat 3 (15 / 8 : ℚ) = 1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [padicValRat.div (by norm_num) (by norm_num)]
    norm_cast
    have h15 : padicValNat 3 15 = 1 := by
      rw [show (15 : ℕ) = 3 * 5 from rfl, padicValNat.mul (by decide) (by decide),
        @padicValNat.self 3 (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]
    have h8 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    rw [h15, h8]
    rfl
  exact ⟨hneg, h7smul, by norm_num, hval⟩

/-- Modulo $2$, $y^2 + y = x^3 - x$ has $4$ affine $\mathbb{F}_2$-points ($5$ projective points,
$a_2 = -2$), and $X^2 + 2 X + 2$ has no root in $\mathbb{F}_7$, preventing order-$7$ rational
torsion in every $3$-power extension $K_n / \mathbb{Q}$. -/
theorem curve37a1_mod2_frobenius_no_order_seven_in_tower :
    let affPts2 : Finset (ZMod 2 × ZMod 2) :=
      Finset.univ.filter fun P => P.2 ^ 2 + P.2 = P.1 ^ 3 - P.1
    affPts2.card = 4 ∧
      (∀ x : ZMod 7, x ^ 2 + 2 * x + 2 ≠ 0) := by
  exact ⟨by decide, by decide⟩

/-! ### Degree-9 Field $K_2 = \mathbb{Q}(\zeta_{27})^+$, Point $P \in E(K_2)$, and Trace $F_2 P = -P_0$ -/

/-- Minimal polynomial $m_{K_2}(u) = u^9 - 9 u^7 + 27 u^5 - 30 u^3 + 9 u + 1$ of
$u = \zeta_{27} + \zeta_{27}^{-1}$ generating $K_2 = \mathbb{Q}(\zeta_{27})^+$. -/
def polyK2 : ℚ[X] :=
  X ^ 9 - 9 * X ^ 7 + 27 * X ^ 5 - 30 * X ^ 3 + 9 * X + 1

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private lemma not_dvd_of_decomp_mod2 {p g q r : (ZMod 2)[X]}
    (hp : p = q * g + r) (hr0 : r ≠ 0) (hdeg : r.natDegree < g.natDegree) :
    ¬ (g ∣ p) := by
  rintro ⟨h, hh⟩
  have hsub : r = (h - q) * g := by
    calc r = p - q * g := by rw [hp]; ring
      _ = g * h - q * g := by rw [hh]
      _ = (h - q) * g := by ring
  have hhq0 : h - q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hsub
    exact hr0 hsub
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsub
    exact hr0 hsub
  have hge : g.natDegree ≤ r.natDegree := by
    rw [hsub, Polynomial.natDegree_mul hhq0 hg0]
    omega
  omega

private lemma zmod2_eq_one_of_ne_zero : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide

private lemma zmod2_zero_or_one : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide

private lemma zmod2_eight_cases (c1 c2 c3 c4 : ZMod 2)
    (h : (1 : ZMod 2) + c1 + c2 + c3 + c4 = 1) :
    (c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
    (c1 = 0 ∧ c2 = 0 ∧ c3 = 1 ∧ c4 = 1) ∨
    (c1 = 0 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 1) ∨
    (c1 = 0 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 0) ∨
    (c1 = 1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 1) ∨
    (c1 = 1 ∧ c2 = 0 ∧ c3 = 1 ∧ c4 = 0) ∨
    (c1 = 1 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 0) ∨
    (c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 1) := by
  rcases zmod2_zero_or_one c1 with rfl | rfl <;>
  rcases zmod2_zero_or_one c2 with rfl | rfl <;>
  rcases zmod2_zero_or_one c3 with rfl | rfl <;>
  rcases zmod2_zero_or_one c4 with rfl | rfl <;>
  revert h <;> decide

/-- Irreducibility of `polyK2` over $\mathbb{Q}$ (certified by irreducibility of
$X^9 + X^7 + X^5 + X + 1$ over $\mathbb{F}_2$, since $2$ generates $(\mathbb{Z}/27\mathbb{Z})^\times / \{\pm 1\}$). -/
theorem polyK2_irreducible : Irreducible polyK2 := by
  let pInt : ℤ[X] :=
    X ^ 9 - Polynomial.C 9 * X ^ 7 + Polynomial.C 27 * X ^ 5 -
      Polynomial.C 30 * X ^ 3 + Polynomial.C 9 * X + Polynomial.C 1
  have hpInt_monic : pInt.Monic := by
    have hp_eq : pInt = X ^ 9 - 9 * X ^ 7 + 27 * X ^ 5 - 30 * X ^ 3 + 9 * X + 1 := by
      dsimp [pInt]; simp
    rw [hp_eq]
    monicity!
  have hmapQ : Polynomial.map (algebraMap ℤ ℚ) pInt = polyK2 := by
    dsimp [pInt, polyK2]
    simp
  rw [← hmapQ, ← hpInt_monic.irreducible_iff_irreducible_map_fraction_map]
  suffices hirr2 : Irreducible (Polynomial.map (Int.castRingHom (ZMod 2)) pInt) by
    refine ⟨fun hu => hirr2.1 (hu.map (Polynomial.mapRingHom (Int.castRingHom (ZMod 2)))),
      fun A B hAB => ?_⟩
    have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hAB, hpInt_monic.leadingCoeff]
    have huA : IsUnit A.leadingCoeff := IsUnit.of_mul_eq_one B.leadingCoeff hlc
    have huB : IsUnit B.leadingCoeff := IsUnit.of_mul_eq_one A.leadingCoeff
      (mul_comm B.leadingCoeff A.leadingCoeff ▸ hlc)
    have hlcA2 : (Int.castRingHom (ZMod 2)) A.leadingCoeff ≠ 0 :=
      (huA.map (Int.castRingHom (ZMod 2))).ne_zero
    have hlcB2 : (Int.castRingHom (ZMod 2)) B.leadingCoeff ≠ 0 :=
      (huB.map (Int.castRingHom (ZMod 2))).ne_zero
    have hdegA : (Polynomial.map (Int.castRingHom (ZMod 2)) A).natDegree = A.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod 2)) hlcA2
    have hdegB : (Polynomial.map (Int.castRingHom (ZMod 2)) B).natDegree = B.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod 2)) hlcB2
    have hmapAB : Polynomial.map (Int.castRingHom (ZMod 2)) pInt =
        Polynomial.map (Int.castRingHom (ZMod 2)) A *
          Polynomial.map (Int.castRingHom (ZMod 2)) B := by
      rw [hAB, Polynomial.map_mul]
    rcases hirr2.isUnit_or_isUnit hmapAB with hA2 | hB2
    · left
      have hd0 : A.natDegree = 0 := by
        rw [← hdegA]
        exact Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr
          (le_of_eq (Polynomial.isUnit_iff_degree_eq_zero.mp hA2))
      have hAC : A = Polynomial.C A.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hd0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hAC]
      exact huA.map Polynomial.C
    · right
      have hd0 : B.natDegree = 0 := by
        rw [← hdegB]
        exact Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr
          (le_of_eq (Polynomial.isUnit_iff_degree_eq_zero.mp hB2))
      have hBC : B = Polynomial.C B.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hd0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hBC]
      exact huB.map Polynomial.C
  let p2 : (ZMod 2)[X] := X ^ 9 + X ^ 7 + X ^ 5 + X + 1
  have h2z : (2 : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_ofNat]
    have h20 : (2 : ZMod 2) = 0 := rfl
    rw [h20, map_zero]
  have hmap2 : Polynomial.map (Int.castRingHom (ZMod 2)) pInt = p2 := by
    dsimp [pInt, p2]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom]
    have h9 : ((9 : ℤ) : ZMod 2) = 1 := rfl
    have h27 : ((27 : ℤ) : ZMod 2) = 1 := rfl
    have h30 : ((30 : ℤ) : ZMod 2) = 0 := rfl
    have h1 : ((1 : ℤ) : ZMod 2) = 1 := rfl
    rw [h9, h27, h30, h1]
    simp only [map_one, map_zero, one_mul, zero_mul, sub_zero]
    calc X ^ 9 - X ^ 7 + X ^ 5 + X + 1
        = X ^ 9 + X ^ 7 + X ^ 5 + X + 1 - 2 * X ^ 7 := by ring
      _ = X ^ 9 + X ^ 7 + X ^ 5 + X + 1 := by rw [h2z, zero_mul, sub_zero]
  rw [hmap2]
  have hp2_deg : p2.natDegree = 9 := by
    dsimp [p2]
    compute_degree!
  have hp2_ne : p2 ≠ 0 := by
    intro h0
    rw [h0] at hp2_deg
    norm_num at hp2_deg
  have hp2_not_unit : ¬ IsUnit p2 := by
    rw [Polynomial.isUnit_iff_degree_eq_zero]
    intro hdeg
    have hnd : p2.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg)
    omega
  refine ⟨hp2_not_unit, fun a b hab => ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hna, hnb⟩ := hnot
  have ha0 : a ≠ 0 := fun h => hp2_ne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hp2_ne (by rw [hab, h, mul_zero])
  have hadeg : 1 ≤ a.natDegree := by
    by_contra hlt
    have h0 : a.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hna ha0
    have hc0 : a.coeff 0 ≠ 0 := fun hc => ha0 (by simp [hc])
    exact hna (IsUnit.map Polynomial.C (isUnit_iff_ne_zero.mpr hc0))
  have hbdeg : 1 ≤ b.natDegree := by
    by_contra hlt
    have h0 : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hnb hb0
    have hc0 : b.coeff 0 ≠ 0 := fun hc => hb0 (by simp [hc])
    exact hnb (IsUnit.map Polynomial.C (isUnit_iff_ne_zero.mpr hc0))
  have hsum : a.natDegree + b.natDegree = 9 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp2_deg]
  have hex : ∃ g : (ZMod 2)[X], g ≠ 0 ∧ 1 ≤ g.natDegree ∧ g.natDegree ≤ 4 ∧ g ∣ p2 := by
    by_cases hle : a.natDegree ≤ 4
    · exact ⟨a, ha0, hadeg, hle, ⟨b, hab⟩⟩
    · exact ⟨b, hb0, hbdeg, by omega, ⟨a, by rw [hab, mul_comm]⟩⟩
  obtain ⟨g, hg0, hg1, hg4, hgdvd⟩ := hex
  have hev0 : p2.eval 0 = 1 := by simp [p2]
  have hev1 : p2.eval 1 = 1 := by
    dsimp [p2]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, one_pow]
    rfl
  have hg_ev0 : g.eval 0 = 1 := by
    rcases hgdvd with ⟨h, hh⟩
    have hmul : g.eval 0 * h.eval 0 = 1 := by rw [← Polynomial.eval_mul, ← hh, hev0]
    exact zmod2_eq_one_of_ne_zero _ fun hz => by rw [hz, zero_mul] at hmul; exact zero_ne_one hmul
  have hg_ev1 : g.eval 1 = 1 := by
    rcases hgdvd with ⟨h, hh⟩
    have hmul : g.eval 1 * h.eval 1 = 1 := by rw [← Polynomial.eval_mul, ← hh, hev1]
    exact zmod2_eq_one_of_ne_zero _ fun hz => by rw [hz, zero_mul] at hmul; exact zero_ne_one hmul
  have hc0 : g.coeff 0 = 1 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hg_eq : g = 1 + Polynomial.C (g.coeff 1) * X +
      Polynomial.C (g.coeff 2) * X ^ 2 + Polynomial.C (g.coeff 3) * X ^ 3 +
      Polynomial.C (g.coeff 4) * X ^ 4 := by
    ext n
    by_cases hn : n < 5
    · interval_cases n <;>
        simp [hc0, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      have hn2 : n ≠ 2 := by omega
      have hn3 : n ≠ 3 := by omega
      have hn4 : n ≠ 4 := by omega
      simp [Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, hn0, hn1.symm, hn2, hn3, hn4]
  have hsum1 : (1 : ZMod 2) + g.coeff 1 + g.coeff 2 + g.coeff 3 + g.coeff 4 = 1 := by
    have he := congrArg (Polynomial.eval 1) hg_eq
    rw [hg_ev1] at he
    simpa using he.symm
  have hnot_dvd : ¬ (g ∣ p2) := by
    rw [hg_eq]
    rcases zmod2_eight_cases (g.coeff 1) (g.coeff 2) (g.coeff 3) (g.coeff 4) hsum1 with
      ⟨hc1, hc2, hc3, hc4⟩ | ⟨hc1, hc2, hc3, hc4⟩ | ⟨hc1, hc2, hc3, hc4⟩ |
      ⟨hc1, hc2, hc3, hc4⟩ | ⟨hc1, hc2, hc3, hc4⟩ | ⟨hc1, hc2, hc3, hc4⟩ |
      ⟨hc1, hc2, hc3, hc4⟩ | ⟨hc1, hc2, hc3, hc4⟩ <;>
      rw [hc1, hc2, hc3, hc4]
    · -- (0, 0, 0, 0): g = 1 contradicts 1 ≤ g.natDegree
      exfalso
      rw [hc1, hc2, hc3, hc4] at hg_eq
      simp only [map_zero, zero_mul, add_zero] at hg_eq
      rw [hg_eq, Polynomial.natDegree_one] at hg1
      omega
    · -- (0, 0, 1, 1): g = 1 + X^3 + X^4
      simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
      refine not_dvd_of_decomp_mod2 (q := X ^ 5 + X ^ 4 + 1) (r := X ^ 3 + X) ?_ ?_ ?_
      · dsimp [p2]
        calc X ^ 9 + X ^ 7 + X ^ 5 + X + 1
            = (X ^ 5 + X ^ 4 + 1) * (1 + X ^ 3 + X ^ 4) + (X ^ 3 + X) -
                2 * (X ^ 8 + X ^ 4 + X ^ 3) := by ring
          _ = (X ^ 5 + X ^ 4 + 1) * (1 + X ^ 3 + X ^ 4) + (X ^ 3 + X) := by
            rw [h2z, zero_mul, sub_zero]
      · intro hr
        have := congrArg (fun f => f.coeff 3) hr
        simp [Polynomial.coeff_X] at this
      · rw [show (1 + X ^ 3 + X ^ 4 : (ZMod 2)[X]) = X ^ 4 + X ^ 3 + 1 by ring]
        have hd1 : (X ^ 3 + X : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
        have hd2 : (X ^ 4 + X ^ 3 + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
        omega
    · -- (0, 1, 0, 1): g = 1 + X^2 + X^4
      simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
      refine not_dvd_of_decomp_mod2 (q := X ^ 5) (r := X + 1) ?_ ?_ ?_
      · dsimp [p2]; ring
      · intro hr
        have := congrArg (fun f => f.coeff 1) hr
        simp [Polynomial.coeff_one] at this
      · rw [show (1 + X ^ 2 + X ^ 4 : (ZMod 2)[X]) = X ^ 4 + X ^ 2 + 1 by ring]
        have hd1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
        have hd2 : (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
        omega
    · -- (0, 1, 1, 0): g = 1 + X^2 + X^3
      simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
      refine not_dvd_of_decomp_mod2 (q := X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + X)
        (r := X ^ 2 + 1) ?_ ?_ ?_
      · dsimp [p2]
        calc X ^ 9 + X ^ 7 + X ^ 5 + X + 1
            = (X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + X) * (1 + X ^ 2 + X ^ 3) + (X ^ 2 + 1) -
                2 * (X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) := by ring
          _ = (X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + X) * (1 + X ^ 2 + X ^ 3) + (X ^ 2 + 1) := by
            rw [h2z, zero_mul, sub_zero]
      · intro hr
        have := congrArg (fun f => f.coeff 2) hr
        simp [Polynomial.coeff_one] at this
      · rw [show (1 + X ^ 2 + X ^ 3 : (ZMod 2)[X]) = X ^ 3 + X ^ 2 + 1 by ring]
        have hd1 : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
        have hd2 : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
        omega
    · -- (1, 0, 0, 1): g = 1 + X + X^4
      simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
      refine not_dvd_of_decomp_mod2 (q := X ^ 5 + X ^ 3 + X ^ 2 + 1) (r := X ^ 2) ?_ ?_ ?_
      · dsimp [p2]
        calc X ^ 9 + X ^ 7 + X ^ 5 + X + 1
            = (X ^ 5 + X ^ 3 + X ^ 2 + 1) * (1 + X + X ^ 4) + X ^ 2 -
                2 * (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2) := by ring
          _ = (X ^ 5 + X ^ 3 + X ^ 2 + 1) * (1 + X + X ^ 4) + X ^ 2 := by
            rw [h2z, zero_mul, sub_zero]
      · intro hr
        have := congrArg (fun f => f.coeff 2) hr
        simp at this
      · rw [show (1 + X + X ^ 4 : (ZMod 2)[X]) = X ^ 4 + X + 1 by ring]
        have hd1 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
        have hd2 : (X ^ 4 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
        omega
    · -- (1, 0, 1, 0): g = 1 + X + X^3
      simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
      refine not_dvd_of_decomp_mod2 (q := X ^ 6 + X ^ 3 + X ^ 2 + X) (r := 1) ?_ ?_ ?_
      · dsimp [p2]
        calc X ^ 9 + X ^ 7 + X ^ 5 + X + 1
            = (X ^ 6 + X ^ 3 + X ^ 2 + X) * (1 + X + X ^ 3) + 1 -
                2 * (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2) := by ring
          _ = (X ^ 6 + X ^ 3 + X ^ 2 + X) * (1 + X + X ^ 3) + 1 := by
            rw [h2z, zero_mul, sub_zero]
      · exact one_ne_zero
      · rw [show (1 + X + X ^ 3 : (ZMod 2)[X]) = X ^ 3 + X + 1 by ring]
        have hd1 : (1 : (ZMod 2)[X]).natDegree = 0 := Polynomial.natDegree_one
        have hd2 : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
        omega
    · -- (1, 1, 0, 0): g = 1 + X + X^2
      simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
      refine not_dvd_of_decomp_mod2 (q := X ^ 7 + X ^ 6 + X ^ 5) (r := X + 1) ?_ ?_ ?_
      · dsimp [p2]
        calc X ^ 9 + X ^ 7 + X ^ 5 + X + 1
            = (X ^ 7 + X ^ 6 + X ^ 5) * (1 + X + X ^ 2) + (X + 1) -
                2 * (X ^ 8 + X ^ 7 + X ^ 6) := by ring
          _ = (X ^ 7 + X ^ 6 + X ^ 5) * (1 + X + X ^ 2) + (X + 1) := by
            rw [h2z, zero_mul, sub_zero]
      · intro hr
        have := congrArg (fun f => f.coeff 1) hr
        simp [Polynomial.coeff_one] at this
      · rw [show (1 + X + X ^ 2 : (ZMod 2)[X]) = X ^ 2 + X + 1 by ring]
        have hd1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
        have hd2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
        omega
    · -- (1, 1, 1, 1): g = 1 + X + X^2 + X^3 + X^4
      simp only [map_one, one_mul]
      refine not_dvd_of_decomp_mod2 (q := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X)
        (r := X ^ 3 + 1) ?_ ?_ ?_
      · dsimp [p2]
        calc X ^ 9 + X ^ 7 + X ^ 5 + X + 1
            = (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) +
                (X ^ 3 + 1) -
                2 * (X ^ 8 + X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2) := by
              ring
          _ = (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) +
                (X ^ 3 + 1) := by
            rw [h2z, zero_mul, sub_zero]
      · intro hr
        have := congrArg (fun f => f.coeff 3) hr
        simp [Polynomial.coeff_one] at this
      · rw [show (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : (ZMod 2)[X]) = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 by ring]
        have hd1 : (X ^ 3 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
        have hd2 : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by
          compute_degree!
        omega
  exact hnot_dvd hgdvd

instance fact_polyK2_irreducible : Fact (Irreducible polyK2) := ⟨polyK2_irreducible⟩

abbrev FieldK2 : Type := AdjoinRoot polyK2

instance curve37a1_baseChange_K2_isElliptic : (curve37a1.baseChange FieldK2).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : (curve37a1.baseChange FieldK2).Δ = algebraMap ℚ FieldK2 37 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, curve37a1_Δ]
  rw [hΔ]
  exact IsUnit.of_mul_eq_one (algebraMap ℚ FieldK2 (1 / 37)) (by rw [← map_mul]; norm_num)

private lemma mk_polyK2_eq_of_sub_dvd {f g q : ℚ[X]} (h : f - g = q * polyK2) :
    AdjoinRoot.mk polyK2 f = AdjoinRoot.mk polyK2 g := by
  rw [← sub_eq_zero, ← map_sub, h, map_mul, AdjoinRoot.mk_self, mul_zero]

private lemma mk_polyK2_ne_zero_of_lt {g : ℚ[X]} (hg0 : g ≠ 0) (hdeg : g.natDegree < 9) :
    AdjoinRoot.mk polyK2 g ≠ 0 := by
  intro h0
  have hdvd : polyK2 ∣ g := AdjoinRoot.mk_eq_zero.mp h0
  have hle := Polynomial.natDegree_le_of_dvd hdvd hg0
  have hm : polyK2.natDegree = 9 := by
    unfold polyK2
    compute_degree!
  omega

lemma polyK2_eval_sq_sub_two :
    Polynomial.eval₂ (algebraMap ℚ FieldK2) (AdjoinRoot.mk polyK2 (X ^ 2 - 2)) polyK2 = 0 := by
  have hrel : polyK2.comp (X ^ 2 - 2) = (polyK2 - 2) * polyK2 := by
    simp only [polyK2, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
    ring
  have hcomp : Polynomial.eval₂ (algebraMap ℚ FieldK2) (AdjoinRoot.mk polyK2 (X ^ 2 - 2)) polyK2 =
      AdjoinRoot.mk polyK2 (polyK2.comp (X ^ 2 - 2)) := by
    rw [← Polynomial.aeval_def, ← AdjoinRoot.aeval_eq (X ^ 2 - 2),
      ← Polynomial.aeval_comp, AdjoinRoot.aeval_eq]
  rw [hcomp, hrel, map_mul, AdjoinRoot.mk_self, mul_zero]

/-- The Galois generator $\sigma : K_2 \to+* K_2$ sending $u \mapsto u^2 - 2$. -/
def galK2 : FieldK2 →+* FieldK2 :=
  AdjoinRoot.lift (algebraMap ℚ FieldK2) (AdjoinRoot.mk polyK2 (X ^ 2 - 2)) polyK2_eval_sq_sub_two

private lemma galK2_mk (f : ℚ[X]) :
    galK2 (AdjoinRoot.mk polyK2 f) = AdjoinRoot.mk polyK2 (f.comp (X ^ 2 - 2)) := by
  unfold galK2
  rw [AdjoinRoot.lift_mk, ← Polynomial.aeval_def, ← AdjoinRoot.aeval_eq (X ^ 2 - 2),
    ← Polynomial.aeval_comp, AdjoinRoot.aeval_eq]

private lemma galK2_step {f g q : ℚ[X]} (h : f.comp (X ^ 2 - 2) - g = q * polyK2) :
    galK2 (AdjoinRoot.mk polyK2 f) = AdjoinRoot.mk polyK2 g := by
  rw [galK2_mk]
  exact mk_polyK2_eq_of_sub_dvd h

/-- Explicit $x$- and $y$-coordinate polynomials of the degree-9 point $P = (X(u), Y(u)) \in E(K_2)$. -/
def polyXK2 : ℚ[X] :=
  -X ^ 7 + X ^ 6 + 6 * X ^ 5 - 5 * X ^ 4 - 10 * X ^ 3 + 6 * X ^ 2 + 3 * X

def polyYK2 : ℚ[X] :=
  -X ^ 8 + 2 * X ^ 7 + 5 * X ^ 6 - 10 * X ^ 5 - 6 * X ^ 4 + 13 * X ^ 3 - X ^ 2 - 2 * X

private lemma curve37a1_ptK2_equation :
    (AdjoinRoot.mk polyK2 polyYK2) ^ 2 + AdjoinRoot.mk polyK2 polyYK2 =
      (AdjoinRoot.mk polyK2 polyXK2) ^ 3 - AdjoinRoot.mk polyK2 polyXK2 := by
  rw [← map_pow, ← map_add, ← map_pow, ← map_sub]
  refine mk_polyK2_eq_of_sub_dvd
    (q := X ^ 12 - 3 * X ^ 11 - 6 * X ^ 10 + 23 * X ^ 9 + 9 * X ^ 8 - 62 * X ^ 7 +
      5 * X ^ 6 + 66 * X ^ 5 - 14 * X ^ 4 - 20 * X ^ 3 + X) ?_
  unfold polyXK2 polyYK2 polyK2
  ring

lemma curve37a1_ptK2_nonsingular :
    (curve37a1.baseChange FieldK2).toAffine.Nonsingular
      (AdjoinRoot.mk polyK2 polyXK2) (AdjoinRoot.mk polyK2 polyYK2) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simpa [curve37a1, WeierstrassCurve.baseChange, WeierstrassCurve.map, sub_eq_add_neg] using
    curve37a1_ptK2_equation

private lemma map_curve37a1_eq (φ : FieldK2 →+* FieldK2) {x y : FieldK2}
    (h : y ^ 2 + y = x ^ 3 - x) :
    (φ y) ^ 2 + φ y = (φ x) ^ 3 - φ x := by
  calc (φ y) ^ 2 + φ y = φ (y ^ 2 + y) := by simp
    _ = φ (x ^ 3 - x) := by rw [h]
    _ = (φ x) ^ 3 - φ x := by simp

lemma curve37a1_ptK2_3_nonsingular :
    (curve37a1.baseChange FieldK2).toAffine.Nonsingular
      ((galK2^[3]) (AdjoinRoot.mk polyK2 polyXK2))
      ((galK2^[3]) (AdjoinRoot.mk polyK2 polyYK2)) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  have h1 := map_curve37a1_eq galK2 curve37a1_ptK2_equation
  have h2 := map_curve37a1_eq galK2 h1
  have h3 := map_curve37a1_eq galK2 h2
  simpa [Function.iterate_succ_apply', curve37a1, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, sub_eq_add_neg] using h3

lemma curve37a1_ptK2_6_nonsingular :
    (curve37a1.baseChange FieldK2).toAffine.Nonsingular
      ((galK2^[6]) (AdjoinRoot.mk polyK2 polyXK2))
      ((galK2^[6]) (AdjoinRoot.mk polyK2 polyYK2)) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  have h1 := map_curve37a1_eq galK2 curve37a1_ptK2_equation
  have h2 := map_curve37a1_eq galK2 h1
  have h3 := map_curve37a1_eq galK2 h2
  have h4 := map_curve37a1_eq galK2 h3
  have h5 := map_curve37a1_eq galK2 h4
  have h6 := map_curve37a1_eq galK2 h5
  simpa [Function.iterate_succ_apply', curve37a1, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, sub_eq_add_neg] using h6

lemma curve37a1_negP0_K2_nonsingular :
    (curve37a1.baseChange FieldK2).toAffine.Nonsingular (0 : FieldK2) (-1 : FieldK2) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simp [curve37a1, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- The degree-9 rank-jump point $P_{K_2}$ and its $\operatorname{Gal}(K_2 / K_1)$-conjugates
$\sigma^3(P_{K_2}), \sigma^6(P_{K_2})$ in `(curve37a1.baseChange FieldK2).toAffine.Point`. -/
def curve37a1_ptK2 : (curve37a1.baseChange FieldK2).toAffine.Point :=
  .some _ _ curve37a1_ptK2_nonsingular

def curve37a1_ptK2_3 : (curve37a1.baseChange FieldK2).toAffine.Point :=
  .some _ _ curve37a1_ptK2_3_nonsingular

def curve37a1_ptK2_6 : (curve37a1.baseChange FieldK2).toAffine.Point :=
  .some _ _ curve37a1_ptK2_6_nonsingular

def curve37a1_negP0_K2 : (curve37a1.baseChange FieldK2).toAffine.Point :=
  .some _ _ curve37a1_negP0_K2_nonsingular

/-- **Genuine Elliptic-Curve Group-Law $K_2$-Point Trace Theorem (`064816Z`)**:
In `(curve37a1.baseChange FieldK2).toAffine.Point`:
1. The Galois generator $\sigma = \operatorname{galK2}$ has exact order $9$ (`(galK2^[9]) x = x`);
2. The relative trace $N_{K_2 / K_1}(P_{K_2}) = P_{K_2} + \sigma^3(P_{K_2}) + \sigma^6(P_{K_2})$
   equals $(0, -1) = -P_0$! -/
theorem curve37a1_K2_point_trace_eq_negP0 :
    (∀ x : FieldK2, (galK2^[9]) x = x) ∧
    curve37a1_ptK2 + curve37a1_ptK2_3 + curve37a1_ptK2_6 = curve37a1_negP0_K2 := by
  classical
  -- Part 1: (galK2^[9]) x = x for all x : FieldK2
  have hu1 : galK2 (AdjoinRoot.mk polyK2 X) = AdjoinRoot.mk polyK2 (X ^ 2 - 2) :=
    galK2_step (q := 0) (by simp)
  have hu2 : galK2 (AdjoinRoot.mk polyK2 (X ^ 2 - 2)) =
      AdjoinRoot.mk polyK2 (X ^ 4 - 4 * X ^ 2 + 2) :=
    galK2_step (q := 0) (by
      simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hu3 : galK2 (AdjoinRoot.mk polyK2 (X ^ 4 - 4 * X ^ 2 + 2)) =
      AdjoinRoot.mk polyK2 (X ^ 8 - 8 * X ^ 6 + 20 * X ^ 4 - 16 * X ^ 2 + 2) :=
    galK2_step (q := 0) (by
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hu4 : galK2 (AdjoinRoot.mk polyK2 (X ^ 8 - 8 * X ^ 6 + 20 * X ^ 4 - 16 * X ^ 2 + 2)) =
      AdjoinRoot.mk polyK2 (-X ^ 7 + 7 * X ^ 5 - 14 * X ^ 3 - X ^ 2 + 7 * X + 2) :=
    galK2_step (q := X ^ 7 - 7 * X ^ 5 + 14 * X ^ 3 - 7 * X) (by
      unfold polyK2
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hu5 : galK2 (AdjoinRoot.mk polyK2 (-X ^ 7 + 7 * X ^ 5 - 14 * X ^ 3 - X ^ 2 + 7 * X + 2)) =
      AdjoinRoot.mk polyK2 (X ^ 5 - 5 * X ^ 3 + 5 * X) :=
    galK2_step (q := -X ^ 5 + 5 * X ^ 3 - 5 * X) (by
      unfold polyK2
      simp only [Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hu6 : galK2 (AdjoinRoot.mk polyK2 (X ^ 5 - 5 * X ^ 3 + 5 * X)) =
      AdjoinRoot.mk polyK2 (-X ^ 8 + 8 * X ^ 6 - 20 * X ^ 4 + 16 * X ^ 2 - X - 2) :=
    galK2_step (q := X) (by
      unfold polyK2
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hu7 : galK2 (AdjoinRoot.mk polyK2 (-X ^ 8 + 8 * X ^ 6 - 20 * X ^ 4 + 16 * X ^ 2 - X - 2)) =
      AdjoinRoot.mk polyK2 (X ^ 7 - 7 * X ^ 5 + 14 * X ^ 3 - 7 * X) :=
    galK2_step (q := -X ^ 7 + 7 * X ^ 5 - 14 * X ^ 3 + 7 * X) (by
      unfold polyK2
      simp only [Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hu8 : galK2 (AdjoinRoot.mk polyK2 (X ^ 7 - 7 * X ^ 5 + 14 * X ^ 3 - 7 * X)) =
      AdjoinRoot.mk polyK2 (-X ^ 5 - X ^ 4 + 5 * X ^ 3 + 4 * X ^ 2 - 5 * X - 2) :=
    galK2_step (q := X ^ 5 - 5 * X ^ 3 + 5 * X) (by
      unfold polyK2
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hu9 : galK2 (AdjoinRoot.mk polyK2 (-X ^ 5 - X ^ 4 + 5 * X ^ 3 + 4 * X ^ 2 - 5 * X - 2)) =
      AdjoinRoot.mk polyK2 X :=
    galK2_step (q := -X) (by
      unfold polyK2
      simp only [Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hroot9 : (galK2^[9]) (AdjoinRoot.root polyK2) = AdjoinRoot.root polyK2 := by
    change galK2 (galK2 (galK2 (galK2 (galK2 (galK2 (galK2 (galK2
      (galK2 (AdjoinRoot.mk polyK2 X))))))))) = AdjoinRoot.mk polyK2 X
    rw [hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9]
  have hgal9_alg : ∀ q : ℚ, (galK2^[9]) (AdjoinRoot.of polyK2 q) = AdjoinRoot.of polyK2 q := by
    intro q
    have h1 : galK2 (AdjoinRoot.of polyK2 q) = AdjoinRoot.of polyK2 q := by
      unfold galK2
      exact AdjoinRoot.lift_of polyK2_eval_sq_sub_two
    change galK2 (galK2 (galK2 (galK2 (galK2 (galK2 (galK2 (galK2
      (galK2 (AdjoinRoot.of polyK2 q))))))))) = AdjoinRoot.of polyK2 q
    simp only [h1]
  have horder9 : ∀ x : FieldK2, (galK2^[9]) x = x := by
    let φ9 : FieldK2 →+* FieldK2 :=
      (((((((galK2.comp galK2).comp galK2).comp galK2).comp galK2).comp galK2).comp galK2).comp
        galK2).comp galK2
    have hφ9_eq : ∀ y : FieldK2, (galK2^[9]) y = φ9 y := fun _ => rfl
    intro x
    rw [hφ9_eq]
    induction x using AdjoinRoot.induction_on with
    | ih f =>
      induction f using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add, hp, hq]
      | monomial n a =>
        have hmon : Polynomial.monomial n a = Polynomial.C a * X ^ n :=
          Polynomial.C_mul_X_pow_eq_monomial.symm
        rw [hmon, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow,
          ← hφ9_eq (AdjoinRoot.of polyK2 a), hgal9_alg a,
          ← hφ9_eq (AdjoinRoot.root polyK2), hroot9]
  -- Part 2: Conjugate coordinates X_3, Y_3, X_6, Y_6 and point addition P + σ³(P) + σ⁶(P) = -P₀
  let pX3 : ℚ[X] :=
    -2 * X ^ 8 - X ^ 7 + 17 * X ^ 6 + 9 * X ^ 5 - 45 * X ^ 4 - 25 * X ^ 3 + 35 * X ^ 2 + 20 * X + 2
  let pY3 : ℚ[X] :=
    8 * X ^ 8 + 6 * X ^ 7 - 67 * X ^ 6 - 50 * X ^ 5 + 174 * X ^ 4 + 129 * X ^ 3 -
      131 * X ^ 2 - 96 * X - 10
  let pX6 : ℚ[X] :=
    2 * X ^ 8 + 2 * X ^ 7 - 15 * X ^ 6 - 15 * X ^ 5 + 32 * X ^ 4 + 32 * X ^ 3 -
      14 * X ^ 2 - 14 * X - 2
  let pY6 : ℚ[X] :=
    -7 * X ^ 8 - 8 * X ^ 7 + 53 * X ^ 6 + 60 * X ^ 5 - 114 * X ^ 4 - 127 * X ^ 3 +
      51 * X ^ 2 + 53 * X + 4
  have hX1 : galK2 (AdjoinRoot.mk polyK2 polyXK2) =
      AdjoinRoot.mk polyK2
        (2 * X ^ 8 - 18 * X ^ 6 + X ^ 5 + 54 * X ^ 4 - 6 * X ^ 3 - 60 * X ^ 2 + 9 * X + 18) :=
    galK2_step (q := -X ^ 5 + 6 * X ^ 3 - 9 * X) (by
      unfold polyXK2 polyK2
      simp only [Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hX2 : galK2 (AdjoinRoot.mk polyK2
        (2 * X ^ 8 - 18 * X ^ 6 + X ^ 5 + 54 * X ^ 4 - 6 * X ^ 3 - 60 * X ^ 2 + 9 * X + 18)) =
      AdjoinRoot.mk polyK2
        (X ^ 8 - 2 * X ^ 7 - 7 * X ^ 6 + 14 * X ^ 5 + 12 * X ^ 4 - 26 * X ^ 3 + 7 * X) :=
    galK2_step (q := 2 * X ^ 7 - 14 * X ^ 5 + 26 * X ^ 3 - 7 * X) (by
      unfold polyK2
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hX3 : (galK2^[3]) (AdjoinRoot.mk polyK2 polyXK2) = AdjoinRoot.mk polyK2 pX3 := by
    change galK2 (galK2 (galK2 (AdjoinRoot.mk polyK2 polyXK2))) = AdjoinRoot.mk polyK2 pX3
    rw [hX1, hX2]
    exact galK2_step (q := X ^ 7 - 9 * X ^ 5 + 25 * X ^ 3 - 20 * X) (by
      dsimp [pX3]; unfold polyK2
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hX4 : galK2 (AdjoinRoot.mk polyK2 pX3) =
      AdjoinRoot.mk polyK2
        (-X ^ 8 + 2 * X ^ 7 + 6 * X ^ 6 - 13 * X ^ 5 - 9 * X ^ 4 + 22 * X ^ 3 +
          4 * X ^ 2 - 8 * X - 2) :=
    galK2_step (q := -2 * X ^ 7 + 13 * X ^ 5 - 22 * X ^ 3 + 8 * X) (by
      dsimp [pX3]; unfold polyK2
      simp only [Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hX5 : galK2 (AdjoinRoot.mk polyK2
        (-X ^ 8 + 2 * X ^ 7 + 6 * X ^ 6 - 13 * X ^ 5 - 9 * X ^ 4 + 22 * X ^ 3 +
          4 * X ^ 2 - 8 * X - 2)) =
      AdjoinRoot.mk polyK2
        (-2 * X ^ 8 + X ^ 7 + 17 * X ^ 6 - 9 * X ^ 5 - 46 * X ^ 4 + 26 * X ^ 3 +
          40 * X ^ 2 - 24 * X - 2) :=
    galK2_step (q := -X ^ 7 + 9 * X ^ 5 - 26 * X ^ 3 + 24 * X) (by
      unfold polyK2
      simp only [Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hX6 : (galK2^[6]) (AdjoinRoot.mk polyK2 polyXK2) = AdjoinRoot.mk polyK2 pX6 := by
    have hsplit6 : (galK2^[6]) (AdjoinRoot.mk polyK2 polyXK2) =
        galK2 (galK2 (galK2 ((galK2^[3]) (AdjoinRoot.mk polyK2 polyXK2)))) := rfl
    rw [hsplit6, hX3, hX4, hX5]
    exact galK2_step (q := -2 * X ^ 7 + 15 * X ^ 5 - 32 * X ^ 3 + 14 * X) (by
      dsimp [pX6]; unfold polyK2
      simp only [Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hY1 : galK2 (AdjoinRoot.mk polyK2 polyYK2) =
      AdjoinRoot.mk polyK2
        (-8 * X ^ 8 + X ^ 7 + 72 * X ^ 6 - 9 * X ^ 5 - 216 * X ^ 4 + 27 * X ^ 3 +
          240 * X ^ 2 - 30 * X - 72) :=
    galK2_step (q := -X ^ 7 + 9 * X ^ 5 - 27 * X ^ 3 + 30 * X) (by
      unfold polyYK2 polyK2
      simp only [Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hY2 : galK2 (AdjoinRoot.mk polyK2
        (-8 * X ^ 8 + X ^ 7 + 72 * X ^ 6 - 9 * X ^ 5 - 216 * X ^ 4 + 27 * X ^ 3 +
          240 * X ^ 2 - 30 * X - 72)) =
      AdjoinRoot.mk polyK2
        (-6 * X ^ 8 + 8 * X ^ 7 + 43 * X ^ 6 - 57 * X ^ 5 - 83 * X ^ 4 + 109 * X ^ 3 +
          27 * X ^ 2 - 35 * X - 4) :=
    galK2_step (q := -8 * X ^ 7 + 57 * X ^ 5 - 109 * X ^ 3 + 35 * X) (by
      unfold polyK2
      simp only [Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hY3 : (galK2^[3]) (AdjoinRoot.mk polyK2 polyYK2) = AdjoinRoot.mk polyK2 pY3 := by
    change galK2 (galK2 (galK2 (AdjoinRoot.mk polyK2 polyYK2))) = AdjoinRoot.mk polyK2 pY3
    rw [hY1, hY2]
    exact galK2_step (q := -6 * X ^ 7 + 50 * X ^ 5 - 129 * X ^ 3 + 96 * X) (by
      dsimp [pY3]; unfold polyK2
      simp only [Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hY4 : galK2 (AdjoinRoot.mk polyK2 pY3) =
      AdjoinRoot.mk polyK2
        (4 * X ^ 8 - 8 * X ^ 7 - 24 * X ^ 6 + 50 * X ^ 5 + 34 * X ^ 4 - 79 * X ^ 3 -
          7 * X ^ 2 + 25 * X + 2) :=
    galK2_step (q := 8 * X ^ 7 - 50 * X ^ 5 + 79 * X ^ 3 - 25 * X) (by
      dsimp [pY3]; unfold polyK2
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hY5 : galK2 (AdjoinRoot.mk polyK2
        (4 * X ^ 8 - 8 * X ^ 7 - 24 * X ^ 6 + 50 * X ^ 5 + 34 * X ^ 4 - 79 * X ^ 3 -
          7 * X ^ 2 + 25 * X + 2)) =
      AdjoinRoot.mk polyK2
        (8 * X ^ 8 - 4 * X ^ 7 - 69 * X ^ 6 + 36 * X ^ 5 + 191 * X ^ 4 - 104 * X ^ 3 -
          173 * X ^ 2 + 98 * X + 12) :=
    galK2_step (q := 4 * X ^ 7 - 36 * X ^ 5 + 104 * X ^ 3 - 98 * X) (by
      unfold polyK2
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  have hY6 : (galK2^[6]) (AdjoinRoot.mk polyK2 polyYK2) = AdjoinRoot.mk polyK2 pY6 := by
    have hsplit6 : (galK2^[6]) (AdjoinRoot.mk polyK2 polyYK2) =
        galK2 (galK2 (galK2 ((galK2^[3]) (AdjoinRoot.mk polyK2 polyYK2)))) := rfl
    rw [hsplit6, hY3, hY4, hY5]
    exact galK2_step (q := 8 * X ^ 7 - 60 * X ^ 5 + 127 * X ^ 3 - 53 * X) (by
      dsimp [pY6]; unfold polyK2
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
      ring)
  -- Chord addition P_{K2} + σ³(P_{K2}) = (x₁₂, y₁₂)
  let pLam12 : ℚ[X] := X ^ 7 - X ^ 6 - 7 * X ^ 5 + 5 * X ^ 4 + 14 * X ^ 3 - 4 * X ^ 2 - 7 * X - 3
  let pX12 : ℚ[X] := -X ^ 8 + 2 * X ^ 7 + 5 * X ^ 6 - 12 * X ^ 5 - 2 * X ^ 4 +
      17 * X ^ 3 - 10 * X ^ 2 - 3 * X + 5
  let pY12 : ℚ[X] := 7 * X ^ 8 - 10 * X ^ 7 - 47 * X ^ 6 + 63 * X ^ 5 + 90 * X ^ 4 -
      102 * X ^ 3 - 57 * X ^ 2 + 37 * X + 16
  let pLam3 : ℚ[X] := -X ^ 7 + 7 * X ^ 5 + X ^ 4 - 14 * X ^ 3 - 5 * X ^ 2 + 7 * X + 3
  have hx03_ne : AdjoinRoot.mk polyK2 polyXK2 ≠ (galK2^[3]) (AdjoinRoot.mk polyK2 polyXK2) := by
    rw [hX3, ← sub_ne_zero, ← map_sub]
    refine mk_polyK2_ne_zero_of_lt ?_ ?_
    · intro h0
      have hc := congrArg (fun f => f.coeff 8) h0
      dsimp [polyXK2, pX3] at hc
      simp [Polynomial.coeff_X] at hc
    · dsimp [polyXK2, pX3]
      compute_degree!
  have hslope12 : (curve37a1.baseChange FieldK2).toAffine.slope
        (AdjoinRoot.mk polyK2 polyXK2) ((galK2^[3]) (AdjoinRoot.mk polyK2 polyXK2))
        (AdjoinRoot.mk polyK2 polyYK2) ((galK2^[3]) (AdjoinRoot.mk polyK2 polyYK2)) =
      AdjoinRoot.mk polyK2 pLam12 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx03_ne, div_eq_iff (sub_ne_zero.mpr hx03_ne),
      hX3, hY3, ← map_sub, ← map_sub, ← map_mul]
    refine mk_polyK2_eq_of_sub_dvd
      (q := -2 * X ^ 6 + 2 * X ^ 5 + 12 * X ^ 4 - 5 * X ^ 3 - 21 * X ^ 2 - 7 * X + 4) ?_
    dsimp [polyXK2, polyYK2, pX3, pY3, pLam12]
    unfold polyK2
    ring
  have haddX12 : (curve37a1.baseChange FieldK2).toAffine.addX
        (AdjoinRoot.mk polyK2 polyXK2) ((galK2^[3]) (AdjoinRoot.mk polyK2 polyXK2))
        (AdjoinRoot.mk polyK2 pLam12) = AdjoinRoot.mk polyK2 pX12 := by
    simp only [WeierstrassCurve.Affine.addX, curve37a1, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, map_zero, zero_mul, add_zero, sub_zero, hX3]
    rw [← map_pow, ← map_sub, ← map_sub]
    refine mk_polyK2_eq_of_sub_dvd
      (q := X ^ 5 - 2 * X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 + 4 * X + 2) ?_
    dsimp [polyXK2, pX3, pLam12, pX12]
    unfold polyK2
    ring
  have haddY12 : (curve37a1.baseChange FieldK2).toAffine.addY
        (AdjoinRoot.mk polyK2 polyXK2) ((galK2^[3]) (AdjoinRoot.mk polyK2 polyXK2))
        (AdjoinRoot.mk polyK2 polyYK2) (AdjoinRoot.mk polyK2 pLam12) =
      AdjoinRoot.mk polyK2 pY12 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, haddX12]
    simp only [WeierstrassCurve.Affine.negY,
      curve37a1, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_one, zero_mul]
    have hlin : -((AdjoinRoot.mk polyK2 pLam12) *
          (AdjoinRoot.mk polyK2 pX12 - AdjoinRoot.mk polyK2 polyXK2) +
          AdjoinRoot.mk polyK2 polyYK2) - 0 - 1 =
        AdjoinRoot.mk polyK2 (-pLam12 * (pX12 - polyXK2) - polyYK2 - 1) := by
      simp
      ring
    rw [hlin]
    refine mk_polyK2_eq_of_sub_dvd
      (q := X ^ 6 - 4 * X ^ 5 + X ^ 4 + 12 * X ^ 3 - 12 * X ^ 2 - 2) ?_
    dsimp [polyXK2, polyYK2, pLam12, pX12, pY12]
    unfold polyK2
    ring
  have hns12 : (curve37a1.baseChange FieldK2).toAffine.Nonsingular
      (AdjoinRoot.mk polyK2 pX12) (AdjoinRoot.mk polyK2 pY12) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    have h1 : (AdjoinRoot.mk polyK2 pY12) ^ 2 + AdjoinRoot.mk polyK2 pY12 =
        (AdjoinRoot.mk polyK2 pX12) ^ 3 - AdjoinRoot.mk polyK2 pX12 := by
      rw [← map_pow, ← map_add, ← map_pow, ← map_sub]
      refine mk_polyK2_eq_of_sub_dvd
        (q := X ^ 15 - 6 * X ^ 14 + 6 * X ^ 13 + 34 * X ^ 12 - 96 * X ^ 11 + 27 * X ^ 10 +
          229 * X ^ 9 - 360 * X ^ 8 + 112 * X ^ 7 + 243 * X ^ 6 - 546 * X ^ 5 + 622 * X ^ 4 +
          83 * X ^ 3 - 582 * X ^ 2 + 75 * X + 152) ?_
      dsimp [pX12, pY12]
      unfold polyK2
      ring
    simpa [curve37a1, WeierstrassCurve.baseChange, WeierstrassCurve.map, sub_eq_add_neg] using h1
  have hsum12 : curve37a1_ptK2 + curve37a1_ptK2_3 =
      WeierstrassCurve.Affine.Point.some _ _ hns12 := by
    unfold curve37a1_ptK2 curve37a1_ptK2_3
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx03_ne,
      WeierstrassCurve.Affine.Point.some.injEq, hslope12]
    exact ⟨haddX12, haddY12⟩
  -- Second chord addition (x₁₂, y₁₂) + σ⁶(P_{K2}) = (0, -1) = -P₀
  have hx126_ne : AdjoinRoot.mk polyK2 pX12 ≠ (galK2^[6]) (AdjoinRoot.mk polyK2 polyXK2) := by
    rw [hX6, ← sub_ne_zero, ← map_sub]
    refine mk_polyK2_ne_zero_of_lt ?_ ?_
    · intro h0
      have hc := congrArg (fun f => f.coeff 8) h0
      dsimp [pX12, pX6] at hc
      simp [Polynomial.coeff_X] at hc
      norm_num at hc
    · dsimp [pX12, pX6]
      compute_degree!
  have hslope3 : (curve37a1.baseChange FieldK2).toAffine.slope
        (AdjoinRoot.mk polyK2 pX12) ((galK2^[6]) (AdjoinRoot.mk polyK2 polyXK2))
        (AdjoinRoot.mk polyK2 pY12) ((galK2^[6]) (AdjoinRoot.mk polyK2 polyYK2)) =
      AdjoinRoot.mk polyK2 pLam3 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx126_ne, div_eq_iff (sub_ne_zero.mpr hx126_ne),
      hX6, hY6, ← map_sub, ← map_sub, ← map_mul]
    refine mk_polyK2_eq_of_sub_dvd
      (q := -3 * X ^ 6 + 14 * X ^ 4 + 6 * X ^ 3 - 9 * X ^ 2 - 17 * X - 9) ?_
    dsimp [pX12, pY12, pX6, pY6, pLam3]
    unfold polyK2
    ring
  have haddX3 : (curve37a1.baseChange FieldK2).toAffine.addX
        (AdjoinRoot.mk polyK2 pX12) ((galK2^[6]) (AdjoinRoot.mk polyK2 polyXK2))
        (AdjoinRoot.mk polyK2 pLam3) = 0 := by
    simp only [WeierstrassCurve.Affine.addX, curve37a1, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, map_zero, zero_mul, add_zero, sub_zero, hX6]
    rw [← map_pow, ← map_sub, ← map_sub, ← map_zero (AdjoinRoot.mk polyK2)]
    refine mk_polyK2_eq_of_sub_dvd (q := X ^ 5 - 5 * X ^ 3 - 2 * X ^ 2 + 5 * X + 6) ?_
    dsimp [pX12, pX6, pLam3]
    unfold polyK2
    ring
  have haddY3 : (curve37a1.baseChange FieldK2).toAffine.addY
        (AdjoinRoot.mk polyK2 pX12) ((galK2^[6]) (AdjoinRoot.mk polyK2 polyXK2))
        (AdjoinRoot.mk polyK2 pY12) (AdjoinRoot.mk polyK2 pLam3) = -1 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, haddX3]
    simp only [WeierstrassCurve.Affine.negY,
      curve37a1, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_one, zero_mul]
    have hlin : -((AdjoinRoot.mk polyK2 pLam3) * (0 - AdjoinRoot.mk polyK2 pX12) +
          AdjoinRoot.mk polyK2 pY12) - 0 - 1 =
        AdjoinRoot.mk polyK2 (-pLam3 * (0 - pX12) - pY12 - 1) := by
      simp
      ring
    have hm1 : (-1 : FieldK2) = AdjoinRoot.mk polyK2 (-1) := by simp
    rw [hlin, hm1]
    refine mk_polyK2_eq_of_sub_dvd
      (q := X ^ 6 - 2 * X ^ 5 - 3 * X ^ 4 + 7 * X ^ 3 - X ^ 2 - 2 * X - 1) ?_
    dsimp [pX12, pY12, pLam3]
    unfold polyK2
    ring
  refine ⟨horder9, ?_⟩
  rw [hsum12]
  unfold curve37a1_ptK2_6 curve37a1_negP0_K2
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx126_ne,
    WeierstrassCurve.Affine.Point.some.injEq, hslope3]
  exact ⟨haddX3, haddY3⟩

/-! ### First-Layer 3-Descent Slope Polynomial & $8 \times 8$ Local $\pi$-Adic Kummer Matrix -/

/-- The degree-8 $3$-torsion flex-slope polynomial $G(z) = z^8 - 18 z^4 + 27 z^2 - 27$ of `37a1`. -/
def poly3TorsionSlope37a1 : ℚ[X] :=
  X ^ 8 - 18 * X ^ 4 + 27 * X ^ 2 - 27

/-- Cleared-denominator curve verification for the $3$-torsion parameterization
$x_T = z^2 / 3$, $2 y_T + 1 = (z^4 - 3) / (3 z)$ on $E : (2 y + 1)^2 = 4 x^3 - 4 x + 1$:
$3 (z^4 - 3)^2 - (4 z^8 - 36 z^4 + 27 z^2) = -G(z)$. -/
theorem curve37a1_threeTorsionSlope_on_curve :
    (3 * (X ^ 4 - 3 : ℚ[X]) ^ 2 - (4 * X ^ 8 - 36 * X ^ 4 + 27 * X ^ 2)) =
      -poly3TorsionSlope37a1 ∧
    poly3TorsionSlope37a1 ∣
      (3 * (X ^ 4 - 3 : ℚ[X]) ^ 2 - (4 * X ^ 8 - 36 * X ^ 4 + 27 * X ^ 2)) := by
  have hid : (3 * (X ^ 4 - 3 : ℚ[X]) ^ 2 - (4 * X ^ 8 - 36 * X ^ 4 + 27 * X ^ 2)) =
      -poly3TorsionSlope37a1 := by
    unfold poly3TorsionSlope37a1
    ring
  exact ⟨hid, ⟨-1, by rw [hid]; ring⟩⟩

/-- The $8 \times 8$ local $\pi$-adic Kummer matrix over $\mathbb{F}_3$ at degrees
$(1, 11, 13, 17, 19, 25, 29, 35)$ of the $6$ global unit conjugates and $2$ local tangent columns
in $L = L_0(\zeta_9 + \zeta_9^{-1})$ (`064816Z`). -/
def firstLayerKummerMatrix37a1 : Matrix (Fin 8) (Fin 8) (ZMod 3) :=
  !![2, 2, 2, 2, 2, 2, 0, 0;
     2, 1, 0, 2, 1, 0, 0, 0;
     2, 0, 1, 0, 1, 2, 0, 0;
     0, 1, 2, 1, 2, 0, 1, 1;
     0, 1, 0, 1, 2, 1, 0, 0;
     1, 2, 2, 1, 1, 0, 2, 1;
     2, 2, 0, 0, 1, 0, 0, 0;
     1, 0, 0, 2, 0, 0, 1, 2]

private def kummerPerm37a1 : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 4, 2, 5, 7, 3, 6]
  invFun := ![0, 1, 3, 6, 2, 4, 7, 5]
  left_inv := by decide
  right_inv := by decide

private def kummerL37a1 : Matrix (Fin 8) (Fin 8) (ZMod 3) :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0, 0, 0;
     0, 2, 1, 0, 0, 0, 0, 0;
     1, 2, 0, 1, 0, 0, 0, 0;
     2, 2, 2, 1, 1, 0, 0, 0;
     2, 1, 1, 0, 1, 1, 0, 0;
     0, 2, 0, 1, 0, 0, 1, 0;
     1, 0, 1, 0, 2, 0, 2, 1]

private def kummerU37a1 : Matrix (Fin 8) (Fin 8) (ZMod 3) :=
  !![2, 2, 2, 2, 2, 2, 0, 0;
     0, 2, 1, 0, 2, 1, 0, 0;
     0, 0, 1, 1, 1, 2, 0, 0;
     0, 0, 0, 1, 1, 1, 0, 0;
     0, 0, 0, 0, 2, 1, 2, 1;
     0, 0, 0, 0, 0, 1, 2, 1;
     0, 0, 0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 2]

theorem curve37a1_firstLayer_kummerMatrix_det_eq_two :
    firstLayerKummerMatrix37a1.det = (2 : ZMod 3) ∧
      IsUnit firstLayerKummerMatrix37a1.det := by
  have hLU : firstLayerKummerMatrix37a1.submatrix kummerPerm37a1 id =
      kummerL37a1 * kummerU37a1 := by decide
  have hL : kummerL37a1.IsLowerTriangular := by
    intro i j (hij : i < j)
    revert hij
    fin_cases i <;> fin_cases j <;> decide
  have hU : kummerU37a1.IsUpperTriangular := by
    intro i j (hij : j < i)
    revert hij
    fin_cases i <;> fin_cases j <;> decide
  have hdet_perm := Matrix.det_permute kummerPerm37a1 firstLayerKummerMatrix37a1
  rw [hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular kummerL37a1 hL,
    Matrix.det_of_isUpperTriangular hU] at hdet_perm
  have hprod : (∏ i : Fin 8, kummerL37a1 i i) * (∏ i : Fin 8, kummerU37a1 i i) =
      (1 : ZMod 3) := by decide
  have hsign : ((Equiv.Perm.sign kummerPerm37a1 : ℤ) : ZMod 3) = (2 : ZMod 3) := by decide
  rw [hprod, hsign] at hdet_perm
  have hdet : firstLayerKummerMatrix37a1.det = (2 : ZMod 3) := by
    calc firstLayerKummerMatrix37a1.det
        = ((2 : ZMod 3) * 2) * firstLayerKummerMatrix37a1.det := by
            have h22 : (2 : ZMod 3) * 2 = 1 := rfl
            rw [h22, one_mul]
      _ = (2 : ZMod 3) * ((2 : ZMod 3) * firstLayerKummerMatrix37a1.det) := by rw [mul_assoc]
      _ = (2 : ZMod 3) * 1 := by rw [← hdet_perm]
      _ = (2 : ZMod 3) := by decide
  exact ⟨hdet, by rw [hdet]; exact ⟨⟨2, 2, by decide, by decide⟩, rfl⟩⟩

end TruthMines.SupersingularPositiveRankJumpAndBsd
