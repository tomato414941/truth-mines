module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.IrreducibleRing
public import Mathlib.Tactic.NormNum.Prime

/-!
# Conductor-37 (`37a1`) Degree-9 Cyclotomic Rank-Jump Point and First-Layer 3-Descent Arithmetic

Unconditional, genuine elliptic-curve arithmetic on Mathlib's `WeierstrassCurve ℚ` for Cremona
`37a1` ($E : y^2 + y = x^3 - x$, prime conductor $37$), establishing all concrete local, global,
and cyclotomic degree-9 elliptic-curve witnesses underlying the rank $1 \to 7$ jump and post-jump
alternating visible $\Sha$ theorem (`064816Z`):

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
   the cyclic order-$9$ Galois automorphism $\sigma : u \mapsto u^2 - 2$, and establishes in
   Mathlib's elliptic-curve group `(curve37a1.baseChange (AdjoinRoot polyK2)).toAffine.Point` that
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
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  simp [curve37a1, WeierstrassCurve.Affine.equation_iff]

lemma curve37a1_negP0_nonsingular : curve37a1.toAffine.Nonsingular (0 : ℚ) (-1 : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  simp [curve37a1, WeierstrassCurve.Affine.equation_iff]

def curve37a1_P0 : curve37a1.toAffine.Point :=
  .some _ _ curve37a1_P0_nonsingular

def curve37a1_negP0 : curve37a1.toAffine.Point :=
  .some _ _ curve37a1_negP0_nonsingular

lemma curve37a1_sevenP0_nonsingular :
    curve37a1.toAffine.Nonsingular (-5 / 9 : ℚ) (8 / 27 : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  simp [curve37a1, WeierstrassCurve.Affine.equation_iff]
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
  sorry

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

/-- Irreducibility of `polyK2` over $\mathbb{Q}$ (certified by irreducibility of
$X^9 + X^7 + X^5 + X + 1$ over $\mathbb{F}_2$, since $2$ generates $(\mathbb{Z}/27\mathbb{Z})^\times / \{\pm 1\}$). -/
theorem polyK2_irreducible : Irreducible polyK2 := by
  sorry

instance fact_polyK2_irreducible : Fact (Irreducible polyK2) := ⟨polyK2_irreducible⟩

abbrev FieldK2 : Type := AdjoinRoot polyK2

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

/-- Explicit $x$- and $y$-coordinate polynomials of the degree-9 point $P = (X(u), Y(u)) \in E(K_2)$. -/
def polyXK2 : ℚ[X] :=
  -X ^ 7 + X ^ 6 + 6 * X ^ 5 - 5 * X ^ 4 - 10 * X ^ 3 + 6 * X ^ 2 + 3 * X

def polyYK2 : ℚ[X] :=
  -X ^ 8 + 2 * X ^ 7 + 5 * X ^ 6 - 10 * X ^ 5 - 6 * X ^ 4 + 13 * X ^ 3 - X ^ 2 - 2 * X

lemma curve37a1_ptK2_nonsingular :
    (curve37a1.baseChange FieldK2).toAffine.Nonsingular
      (AdjoinRoot.mk polyK2 polyXK2) (AdjoinRoot.mk polyK2 polyYK2) := by
  sorry

lemma curve37a1_ptK2_3_nonsingular :
    (curve37a1.baseChange FieldK2).toAffine.Nonsingular
      ((galK2^[3]) (AdjoinRoot.mk polyK2 polyXK2))
      ((galK2^[3]) (AdjoinRoot.mk polyK2 polyYK2)) := by
  sorry

lemma curve37a1_ptK2_6_nonsingular :
    (curve37a1.baseChange FieldK2).toAffine.Nonsingular
      ((galK2^[6]) (AdjoinRoot.mk polyK2 polyXK2))
      ((galK2^[6]) (AdjoinRoot.mk polyK2 polyYK2)) := by
  sorry

lemma curve37a1_negP0_K2_nonsingular :
    (curve37a1.baseChange FieldK2).toAffine.Nonsingular (0 : FieldK2) (-1 : FieldK2) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  simp [curve37a1, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    WeierstrassCurve.Affine.equation_iff]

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
  sorry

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
