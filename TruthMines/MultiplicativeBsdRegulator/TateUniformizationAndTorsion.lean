module

public import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import TruthMines.MultiplicativeBsdRegulator.PadicTateCurve

set_option autoImplicit false

/-!
# Canonical Tate Scaling Isomorphism, Analytic `(tateX, tateY, tateZeta)` Series, and Ultrametric Torsion Integrality

Building directly on `TruthMines.MultiplicativeBsdRegulator.PadicTateCurve`, this module constructs
over any complete nonarchimedean (ultrametric) normed field `K` (`[CharZero K]`, covering `ℚ_[p]`
and `ℂ_[p]` for **all** primes `p ≥ 2` without excluding `p = 2` or `p = 3`):

1. **Canonical Tate Eisenstein Series `E₄(q), E₆(q)`, Scaling Square `γ_Tate(W)`, and Explicit
   Weierstrass Isomorphism (`tateVariableChange_smul_eq`, `variableChange_smul_tateWeierstrassCurve_iff`)**:
   - Proves `(tateWeierstrassCurve q).c₄ = tateE4 q`, `(tateWeierstrassCurve q).c₆ = -tateE6 q`,
     `‖(tateWeierstrassCurve q).c₆‖ = 1` (`‖q‖ < 1`), and `1728 * (tateWeierstrassCurve q).Δ = tateE4 q ^ 3 - tateE6 q ^ 2`.
   - For every elliptic curve `W / K` with multiplicative reduction `hW : 1 < ‖W.j‖`, defines the
     canonical scaling square `tateScalingSq W hW = -(W.c₄ * tateE6 q_W) / (W.c₆ * tateE4 q_W) ∈ Kˣ`,
     constructs the explicit `WeierstrassCurve.VariableChange K` (`tateVariableChange W u`) for
     every square root `u² = tateScalingSq W hW`, and proves compatibility with isometric field
     embeddings (`map_tateScalingSq`).
2. **Convergent Tate Coordinate Series `(tateX, tateY)` and Roquette–Tate Quasi-Period Series
   `tateZeta`**:
   - Defines `X(u, q)`, `Y(u, q)`, and `ζ_Tate(u, q)` on `Kˣ \ q^ℤ`, proves ultrametric summability,
     establishes exact `q`-periodicity `X(q^m u, q) = X(u, q)`, `Y(q^m u, q) = Y(u, q)` and
     quasi-periodicity `ζ_Tate(q^m u, q) = ζ_Tate(u, q) + m` for all `m : ℤ`, and proves exact
     involution symmetry `X(u⁻¹, q) = X(u, q)`, `Y(u⁻¹, q) = -Y(u, q) - X(u, q)`, and
     `ζ_Tate(u⁻¹, q) = -ζ_Tate(u, q)`.
3. **Ultrametric Root-of-Unity Separation and Uniform `E_q[N]` Torsion Integrality**:
   - Proves `‖(N : K)‖ = 1`, `ζ^N = 1`, `ζ ≠ 1 → ‖1 - ζ‖ = 1`, deduces `‖1 - u_{a,b}‖ = 1` across
     all nonzero `N`-torsion sheets, and establishes the finite geometric truncation identity
     `tateZetaKernel_sub_poly_eq` used in the Roquette–Tate logarithmic derivative engine.
-/

@[expose] public noncomputable section

namespace TruthMines.MultiplicativeBsdRegulator

open Filter Topology
open scoped BigOperators NNReal

/-! ## Section 1: Tate Eisenstein Series `E₄(q), E₆(q)`, Canonical Scaling Square, and Explicit Weierstrass Isomorphism -/

section TateEisensteinAndScaling

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Weight-`4` normalized Eisenstein series `E₄(q) = 1 + 240 s₃(q)`. -/
def tateE4 (q : K) : K :=
  1 + 240 * tateS 3 q

/-- Weight-`6` normalized Eisenstein series `E₆(q) = 1 - 504 s₅(q)`. -/
def tateE6 (q : K) : K :=
  1 - 504 * tateS 5 q

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateWeierstrassCurve_b2 (q : K) :
    (tateWeierstrassCurve q).b₂ = 1 := by
  simp [tateWeierstrassCurve, WeierstrassCurve.b₂]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateWeierstrassCurve_b4 (q : K) :
    (tateWeierstrassCurve q).b₄ = 2 * tateA4 q := by
  simp [tateWeierstrassCurve, WeierstrassCurve.b₄]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateWeierstrassCurve_b6 (q : K) :
    (tateWeierstrassCurve q).b₆ = 4 * tateA6 q := by
  simp [tateWeierstrassCurve, WeierstrassCurve.b₆]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateWeierstrassCurve_c4_eq_tateE4 (q : K) :
    (tateWeierstrassCurve q).c₄ = tateE4 q := by
  rw [tateWeierstrassCurve_c4, tateA4_eq_neg_five_mul_tateS, tateE4]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateWeierstrassCurve_c6 (q : K) :
    (tateWeierstrassCurve q).c₆ = -1 + 72 * tateA4 q - 864 * tateA6 q := by
  simp only [tateWeierstrassCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

theorem tateWeierstrassCurve_c6_eq_neg_tateE6 {q : K} (hq : ‖q‖ < 1) :
    (tateWeierstrassCurve q).c₆ = -tateE6 q := by
  rw [tateWeierstrassCurve_c6, tateA4_eq_neg_five_mul_tateS]
  have h12 := twelve_mul_tateA6_eq hq
  have h864 : (864 : K) * tateA6 q = (72 : K) * ((12 : K) * tateA6 q) := by ring
  rw [h864, h12, tateE6]
  ring

omit [CompleteSpace K] in
theorem norm_tateWeierstrassCurve_c6 {q : K} (hq : ‖q‖ < 1) :
    ‖(tateWeierstrassCurve q).c₆‖ = 1 := by
  have heq : (tateWeierstrassCurve q).c₆ =
      (-1 : K) + ((72 : K) * tateA4 q - (864 : K) * tateA6 q) := by
    rw [tateWeierstrassCurve_c6]
    ring
  rw [heq]
  have h72 : ‖(72 : K) * tateA4 q‖ ≤ ‖q‖ := by
    rw [norm_mul]
    calc ‖(72 : K)‖ * ‖tateA4 q‖
        ≤ 1 * ‖q‖ := mul_le_mul (by simpa using IsUltrametricDist.norm_natCast_le_one K 72)
          (norm_lambertSeries_le _ hq) (norm_nonneg _) zero_le_one
      _ = ‖q‖ := one_mul _
  have h864 : ‖(864 : K) * tateA6 q‖ ≤ ‖q‖ := by
    rw [norm_mul]
    calc ‖(864 : K)‖ * ‖tateA6 q‖
        ≤ 1 * ‖q‖ := mul_le_mul (by simpa using IsUltrametricDist.norm_natCast_le_one K 864)
          (norm_lambertSeries_le _ hq) (norm_nonneg _) zero_le_one
      _ = ‖q‖ := one_mul _
  have hdiff : ‖(72 : K) * tateA4 q - (864 : K) * tateA6 q‖ < ‖(-1 : K)‖ := by
    rw [norm_neg, norm_one, sub_eq_add_neg]
    refine lt_of_le_of_lt ((IsUltrametricDist.norm_add_le_max _ _).trans ?_) hq
    rw [norm_neg]
    exact max_le h72 h864
  simpa only [norm_neg, norm_one] using ultrametric_norm_add_eq_left_of_lt hdiff

omit [CompleteSpace K] in
theorem tateWeierstrassCurve_c6_ne_zero {q : K} (hq : ‖q‖ < 1) :
    (tateWeierstrassCurve q).c₆ ≠ 0 := by
  intro h0
  have h1 := norm_tateWeierstrassCurve_c6 hq
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

omit [CompleteSpace K] in
theorem norm_tateE4 {q : K} (hq : ‖q‖ < 1) : ‖tateE4 q‖ = 1 := by
  rw [← tateWeierstrassCurve_c4_eq_tateE4]
  exact norm_tateWeierstrassCurve_c4 hq

omit [CompleteSpace K] in
theorem tateE4_ne_zero {q : K} (hq : ‖q‖ < 1) : tateE4 q ≠ 0 := by
  rw [← tateWeierstrassCurve_c4_eq_tateE4]
  exact tateWeierstrassCurve_c4_ne_zero hq

theorem norm_tateE6 {q : K} (hq : ‖q‖ < 1) : ‖tateE6 q‖ = 1 := by
  have h := norm_tateWeierstrassCurve_c6 hq
  rw [tateWeierstrassCurve_c6_eq_neg_tateE6 hq, norm_neg] at h
  exact h

theorem tateE6_ne_zero {q : K} (hq : ‖q‖ < 1) : tateE6 q ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_tateE6 hq]; exact zero_lt_one)

theorem tateE4_cube_sub_tateE6_sq {q : K} (hq : ‖q‖ < 1) :
    tateE4 q ^ 3 - tateE6 q ^ 2 = 1728 * (tateWeierstrassCurve q).Δ := by
  have hrel := (tateWeierstrassCurve q).c_relation
  rw [tateWeierstrassCurve_c4_eq_tateE4, tateWeierstrassCurve_c6_eq_neg_tateE6 hq, neg_sq] at hrel
  exact hrel.symm

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem weierstrass_j_ne_zero_of_one_lt_norm (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) : W.j ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans hW)

omit [CompleteSpace K] in
theorem weierstrass_j_ne_1728_of_one_lt_norm (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) : W.j ≠ 1728 := by
  intro h
  have h1728 : ‖(1728 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 1728
  rw [h] at hW
  exact not_le_of_gt hW h1728

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem weierstrass_c4_ne_zero_of_one_lt_norm (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) : W.c₄ ≠ 0 := by
  intro hc4
  apply weierstrass_j_ne_zero_of_one_lt_norm W hW
  rw [WeierstrassCurve.j_eq, hc4, zero_pow three_ne_zero, mul_zero]

omit [CompleteSpace K] in
theorem weierstrass_c6_ne_zero_of_one_lt_norm [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) : W.c₆ ≠ 0 := by
  intro hc6
  apply weierstrass_j_ne_1728_of_one_lt_norm W hW
  have hΔ : W.Δ ≠ 0 := W.Δ'.ne_zero
  have hrel := W.c_relation
  rw [hc6, zero_pow two_ne_zero, sub_zero] at hrel
  rw [WeierstrassCurve.j_eq, ← hrel, inv_mul_eq_div, mul_div_cancel_right₀ _ hΔ]

/-- Canonical squared Tate scaling parameter
`γ_Tate(W) = (W.c₄ * E_{q_W}.c₆) / (W.c₆ * E_{q_W}.c₄) = -(W.c₄ * E₆(q_W)) / (W.c₆ * E₄(q_W)) ∈ K`
for any elliptic curve `W / K` with multiplicative reduction `1 < ‖W.j‖`. -/
def tateScalingSq (W : WeierstrassCurve K) [W.IsElliptic] (hW : 1 < ‖W.j‖) : K :=
  (W.c₄ * (tateWeierstrassCurve (tatePeriodOf hW)).c₆) /
    (W.c₆ * (tateWeierstrassCurve (tatePeriodOf hW)).c₄)

theorem tateScalingSq_eq_neg_tateE6_div_tateE4 (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) :
    tateScalingSq W hW =
      -(W.c₄ * tateE6 (tatePeriodOf hW)) / (W.c₆ * tateE4 (tatePeriodOf hW)) := by
  unfold tateScalingSq
  rw [tateWeierstrassCurve_c4_eq_tateE4,
    tateWeierstrassCurve_c6_eq_neg_tateE6 (tatePeriodOf_norm_lt_one hW)]
  ring

theorem tateScalingSq_ne_zero [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) : tateScalingSq W hW ≠ 0 := by
  unfold tateScalingSq
  have hq1 := tatePeriodOf_norm_lt_one hW
  exact div_ne_zero
    (mul_ne_zero (weierstrass_c4_ne_zero_of_one_lt_norm W hW) (tateWeierstrassCurve_c6_ne_zero hq1))
    (mul_ne_zero (weierstrass_c6_ne_zero_of_one_lt_norm W hW) (tateWeierstrassCurve_c4_ne_zero hq1))

theorem c4_cube_mul_tateC6_sq [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) :
    W.c₄ ^ 3 * (tateWeierstrassCurve (tatePeriodOf hW)).c₆ ^ 2 =
      (tateWeierstrassCurve (tatePeriodOf hW)).c₄ ^ 3 * W.c₆ ^ 2 := by
  set E := tateWeierstrassCurve (tatePeriodOf hW)
  have : E.IsElliptic := tateWeierstrassCurve_tatePeriodOf_isElliptic hW
  have hj : E.j = W.j := tateWeierstrassCurve_tatePeriodOf_j hW
  rw [WeierstrassCurve.j_eq, WeierstrassCurve.j_eq, inv_mul_eq_div, inv_mul_eq_div] at hj
  have hEΔ : E.Δ ≠ 0 := E.Δ'.ne_zero
  have hWΔ : W.Δ ≠ 0 := W.Δ'.ne_zero
  have hcross : E.c₄ ^ 3 * W.Δ = W.c₄ ^ 3 * E.Δ := (div_eq_div_iff hEΔ hWΔ).mp hj
  have h1 : W.c₄ ^ 3 * E.c₆ ^ 2 = W.c₄ ^ 3 * E.c₄ ^ 3 - W.c₄ ^ 3 * (1728 * E.Δ) := by
    rw [E.c_relation]; ring
  have h2 : E.c₄ ^ 3 * W.c₆ ^ 2 = W.c₄ ^ 3 * E.c₄ ^ 3 - E.c₄ ^ 3 * (1728 * W.Δ) := by
    rw [W.c_relation]; ring
  rw [h1, h2]
  linear_combination (1728 : K) * hcross

theorem tateScalingSq_inv_sq_mul_c4 [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) :
    (tateScalingSq W hW)⁻¹ ^ 2 * (tateWeierstrassCurve (tatePeriodOf hW)).c₄ = W.c₄ := by
  set E := tateWeierstrassCurve (tatePeriodOf hW)
  have hq1 := tatePeriodOf_norm_lt_one hW
  have hWc4 := weierstrass_c4_ne_zero_of_one_lt_norm W hW
  have hWc6 := weierstrass_c6_ne_zero_of_one_lt_norm W hW
  have hEc4 : E.c₄ ≠ 0 := tateWeierstrassCurve_c4_ne_zero hq1
  have hEc6 : E.c₆ ≠ 0 := tateWeierstrassCurve_c6_ne_zero hq1
  have hrel := c4_cube_mul_tateC6_sq W hW
  change W.c₄ ^ 3 * E.c₆ ^ 2 = E.c₄ ^ 3 * W.c₆ ^ 2 at hrel
  change ((W.c₄ * E.c₆) / (W.c₆ * E.c₄))⁻¹ ^ 2 * E.c₄ = W.c₄
  field_simp [hWc4, hWc6, hEc4, hEc6]
  linear_combination -hrel

theorem tateScalingSq_inv_cube_mul_c6 [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) :
    (tateScalingSq W hW)⁻¹ ^ 3 * (tateWeierstrassCurve (tatePeriodOf hW)).c₆ = W.c₆ := by
  set E := tateWeierstrassCurve (tatePeriodOf hW)
  have hq1 := tatePeriodOf_norm_lt_one hW
  have hWc4 := weierstrass_c4_ne_zero_of_one_lt_norm W hW
  have hWc6 := weierstrass_c6_ne_zero_of_one_lt_norm W hW
  have hEc4 : E.c₄ ≠ 0 := tateWeierstrassCurve_c4_ne_zero hq1
  have hEc6 : E.c₆ ≠ 0 := tateWeierstrassCurve_c6_ne_zero hq1
  have hrel := c4_cube_mul_tateC6_sq W hW
  change W.c₄ ^ 3 * E.c₆ ^ 2 = E.c₄ ^ 3 * W.c₆ ^ 2 at hrel
  change ((W.c₄ * E.c₆) / (W.c₆ * E.c₄))⁻¹ ^ 3 * E.c₆ = W.c₆
  calc ((W.c₄ * E.c₆) / (W.c₆ * E.c₄))⁻¹ ^ 3 * E.c₆
      = W.c₆ ^ 3 * E.c₄ ^ 3 / (W.c₄ ^ 3 * E.c₆ ^ 2) := by
        field_simp [hWc4, hWc6, hEc4, hEc6]
    _ = W.c₆ ^ 3 * E.c₄ ^ 3 / (E.c₄ ^ 3 * W.c₆ ^ 2) := by rw [hrel]
    _ = W.c₆ := by
        field_simp [hWc6, hEc4]

theorem tateScalingSq_inv_pow_six_mul_Δ [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) :
    (tateScalingSq W hW)⁻¹ ^ 6 * (tateWeierstrassCurve (tatePeriodOf hW)).Δ = W.Δ := by
  set E := tateWeierstrassCurve (tatePeriodOf hW)
  set γ := tateScalingSq W hW
  have hc4 := tateScalingSq_inv_sq_mul_c4 W hW
  have hc6 := tateScalingSq_inv_cube_mul_c6 W hW
  have h1728 : (1728 : K) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h1728
  calc (1728 : K) * (γ⁻¹ ^ 6 * E.Δ)
      = γ⁻¹ ^ 6 * (1728 * E.Δ) := by ring
    _ = γ⁻¹ ^ 6 * (E.c₄ ^ 3 - E.c₆ ^ 2) := by rw [E.c_relation]
    _ = (γ⁻¹ ^ 2 * E.c₄) ^ 3 - (γ⁻¹ ^ 3 * E.c₆) ^ 2 := by ring
    _ = W.c₄ ^ 3 - W.c₆ ^ 2 := by rw [hc4, hc6]
    _ = 1728 * W.Δ := W.c_relation.symm

/-- Canonical Weierstrass change of variables attached to a unit `u : Kˣ` on `E_q` mapping
`(a₁, b₂, a₃)` of `E_q : y² + x y = x³ + a₄(q) x + a₆(q)` onto `(W.a₁, W.b₂, W.a₃)`. -/
def tateVariableChange (W : WeierstrassCurve K) (u : Kˣ) : WeierstrassCurve.VariableChange K where
  u := u
  r := ((u : K) ^ 2 * W.b₂ - 1) / 12
  s := ((u : K) * W.a₁ - 1) / 2
  t := ((u : K) ^ 3 * W.a₃ - ((u : K) ^ 2 * W.b₂ - 1) / 12) / 2

/-- **Explicit Tate Weierstrass Isomorphism Theorem (All Characteristics `0`, Including `ℚ_[2]`
and `ℚ_[3]`)**:
For every elliptic curve `W / K` (`1 < ‖W.j‖`) and every unit `u : Kˣ`,
`C • E_{q_W} = W` for `C = tateVariableChange W u` whenever `u² = tateScalingSq W hW`. -/
theorem tateVariableChange_smul_eq [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hW : 1 < ‖W.j‖) (u : Kˣ) (hu : (u : K) ^ 2 = tateScalingSq W hW) :
    tateVariableChange W u • tateWeierstrassCurve (tatePeriodOf hW) = W := by
  set E := tateWeierstrassCurve (tatePeriodOf hW)
  set C := tateVariableChange W u
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  have hu_inv : (↑(C.u⁻¹) : K) = (u : K)⁻¹ := Units.val_inv_eq_inv_val u
  have ha1 : (C • E).a₁ = W.a₁ := by
    rw [WeierstrassCurve.variableChange_a₁, hu_inv]
    simp only [C, tateVariableChange, E, tateWeierstrassCurve]
    field_simp [hu0]
    ring
  have hb2 : (C • E).b₂ = W.b₂ := by
    rw [WeierstrassCurve.variableChange_b₂, hu_inv, tateWeierstrassCurve_b2]
    simp only [C, tateVariableChange]
    field_simp [hu0]
    ring
  have ha2 : (C • E).a₂ = W.a₂ := by
    have h4 : (4 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    have hrel1 : (C • E).b₂ = (C • E).a₁ ^ 2 + 4 * (C • E).a₂ := rfl
    have hrel2 : W.b₂ = W.a₁ ^ 2 + 4 * W.a₂ := rfl
    rw [ha1, hb2] at hrel1
    linear_combination hrel2 - hrel1
  have ha3 : (C • E).a₃ = W.a₃ := by
    rw [WeierstrassCurve.variableChange_a₃, hu_inv]
    simp only [C, tateVariableChange, E, tateWeierstrassCurve]
    field_simp [hu0]
    ring
  have hc4 : (C • E).c₄ = W.c₄ := by
    rw [WeierstrassCurve.variableChange_c₄, hu_inv]
    have hu4 : ((u : K)⁻¹) ^ 4 = (tateScalingSq W hW)⁻¹ ^ 2 := by
      rw [show ((u : K)⁻¹) ^ 4 = (((u : K) ^ 2)⁻¹) ^ 2 by ring, hu]
    rw [hu4]
    exact tateScalingSq_inv_sq_mul_c4 W hW
  have hb4 : (C • E).b₄ = W.b₄ := by
    have h24 : (24 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h24
    have hrel1 : (C • E).c₄ = (C • E).b₂ ^ 2 - 24 * (C • E).b₄ := rfl
    have hrel2 : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
    rw [hb2, hc4] at hrel1
    linear_combination hrel1 - hrel2
  have ha4 : (C • E).a₄ = W.a₄ := by
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    have hrel1 : (C • E).b₄ = 2 * (C • E).a₄ + (C • E).a₁ * (C • E).a₃ := rfl
    have hrel2 : W.b₄ = 2 * W.a₄ + W.a₁ * W.a₃ := rfl
    rw [ha1, ha3, hb4] at hrel1
    linear_combination hrel2 - hrel1
  have hc6 : (C • E).c₆ = W.c₆ := by
    rw [WeierstrassCurve.variableChange_c₆, hu_inv]
    have hu6 : ((u : K)⁻¹) ^ 6 = (tateScalingSq W hW)⁻¹ ^ 3 := by
      rw [show ((u : K)⁻¹) ^ 6 = (((u : K) ^ 2)⁻¹) ^ 3 by ring, hu]
    rw [hu6]
    exact tateScalingSq_inv_cube_mul_c6 W hW
  have hb6 : (C • E).b₆ = W.b₆ := by
    have h216 : (216 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h216
    have hrel1 : (C • E).c₆ = -(C • E).b₂ ^ 3 + 36 * (C • E).b₂ * (C • E).b₄ - 216 * (C • E).b₆ :=
      rfl
    have hrel2 : W.c₆ = -W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆ := rfl
    rw [hb2, hb4, hc6] at hrel1
    linear_combination hrel1 - hrel2
  have ha6 : (C • E).a₆ = W.a₆ := by
    have h4 : (4 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    have hrel1 : (C • E).b₆ = (C • E).a₃ ^ 2 + 4 * (C • E).a₆ := rfl
    have hrel2 : W.b₆ = W.a₃ ^ 2 + 4 * W.a₆ := rfl
    rw [ha3, hb6] at hrel1
    linear_combination hrel2 - hrel1
  ext
  · exact ha1
  · exact ha2
  · exact ha3
  · exact ha4
  · exact ha6

/-- **Complete Classification of Tate Weierstrass Isomorphisms (Uniqueness up to `u ↦ ±u`)**:
An admissible change of variables `C : VariableChange K` maps `E_{q_W}` onto `W` if and only if
`(C.u)² = tateScalingSq W hW` and `C = tateVariableChange W C.u`. -/
theorem variableChange_smul_tateWeierstrassCurve_iff [CharZero K] (W : WeierstrassCurve K)
    [W.IsElliptic] (hW : 1 < ‖W.j‖) (C : WeierstrassCurve.VariableChange K) :
    C • tateWeierstrassCurve (tatePeriodOf hW) = W ↔
      (C.u : K) ^ 2 = tateScalingSq W hW ∧ C = tateVariableChange W C.u := by
  set E := tateWeierstrassCurve (tatePeriodOf hW)
  constructor
  · intro hC
    have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
    have hu_inv : (↑(C.u⁻¹) : K) = (C.u : K)⁻¹ := Units.val_inv_eq_inv_val C.u
    have hq1 := tatePeriodOf_norm_lt_one hW
    have hWc6 := weierstrass_c6_ne_zero_of_one_lt_norm W hW
    have hEc4 : E.c₄ ≠ 0 := tateWeierstrassCurve_c4_ne_zero hq1
    have hc4 : (C.u : K)⁻¹ ^ 4 * E.c₄ = W.c₄ := by
      have h := congrArg WeierstrassCurve.c₄ hC
      rwa [WeierstrassCurve.variableChange_c₄, hu_inv] at h
    have hc6 : (C.u : K)⁻¹ ^ 6 * E.c₆ = W.c₆ := by
      have h := congrArg WeierstrassCurve.c₆ hC
      rwa [WeierstrassCurve.variableChange_c₆, hu_inv] at h
    have hu_sq : (C.u : K) ^ 2 = tateScalingSq W hW := by
      unfold tateScalingSq
      change (C.u : K) ^ 2 = (W.c₄ * E.c₆) / (W.c₆ * E.c₄)
      have hEc6 : E.c₆ ≠ 0 := tateWeierstrassCurve_c6_ne_zero hq1
      rw [← hc4, ← hc6]
      field_simp [hu0, hWc6, hEc4, hEc6]
    have ha1 : (C.u : K)⁻¹ * (1 + 2 * C.s) = W.a₁ := by
      have h := congrArg WeierstrassCurve.a₁ hC
      rwa [WeierstrassCurve.variableChange_a₁, hu_inv] at h
    have hb2 : (C.u : K)⁻¹ ^ 2 * (1 + 12 * C.r) = W.b₂ := by
      have h := congrArg WeierstrassCurve.b₂ hC
      rwa [WeierstrassCurve.variableChange_b₂, hu_inv, tateWeierstrassCurve_b2] at h
    have ha3 : (C.u : K)⁻¹ ^ 3 * (0 + C.r * 1 + 2 * C.t) = W.a₃ := by
      have h := congrArg WeierstrassCurve.a₃ hC
      rwa [WeierstrassCurve.variableChange_a₃, hu_inv] at h
    have hs : C.s = ((C.u : K) * W.a₁ - 1) / 2 := by
      rw [← ha1]; field_simp [hu0]; ring
    have hr : C.r = ((C.u : K) ^ 2 * W.b₂ - 1) / 12 := by
      rw [← hb2]; field_simp [hu0]; ring
    have ht : C.t = ((C.u : K) ^ 3 * W.a₃ - ((C.u : K) ^ 2 * W.b₂ - 1) / 12) / 2 := by
      rw [← hr, ← ha3]; field_simp [hu0]; ring
    refine ⟨hu_sq, ?_⟩
    ext
    · rfl
    · exact hr
    · exact hs
    · exact ht
  · rintro ⟨hu_sq, hC_eq⟩
    rw [hC_eq]
    exact tateVariableChange_smul_eq W hW C.u hu_sq

/-- **Split Multiplicative Reduction Criterion**:
`W / K` (`1 < ‖W.j‖`) is `K`-isomorphic to its Tate curve `E_{q_W}` if and only if
`tateScalingSq W hW` is a square in `K`. -/
theorem exists_variableChange_tateWeierstrassCurve_iff_isSquare [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : 1 < ‖W.j‖) :
    (∃ C : WeierstrassCurve.VariableChange K,
      C • tateWeierstrassCurve (tatePeriodOf hW) = W) ↔
      IsSquare (tateScalingSq W hW) := by
  constructor
  · rintro ⟨C, hC⟩
    have hu := ((variableChange_smul_tateWeierstrassCurve_iff W hW C).mp hC).1
    exact ⟨(C.u : K), by rw [← sq, hu]⟩
  · rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hu
      exact tateScalingSq_ne_zero W hW hu
    refine ⟨tateVariableChange W (Units.mk0 u hu0),
      tateVariableChange_smul_eq W hW (Units.mk0 u hu0) ?_⟩
    simpa [sq] using hu.symm

theorem map_tateScalingSq {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    (i : K →+* L) (hi : Isometry i) (W : WeierstrassCurve K) [W.IsElliptic] (hW : 1 < ‖W.j‖) :
    letI : (W.map i).IsElliptic := inferInstance
    have hWi : 1 < ‖(W.map i).j‖ := by
      rw [WeierstrassCurve.map_j, hi.norm_map_of_map_zero (map_zero i)]
      exact hW
    i (tateScalingSq W hW) = tateScalingSq (W.map i) hWi := by
  have hnorm : ∀ x : K, ‖i x‖ = ‖x‖ := hi.norm_map_of_map_zero (map_zero i)
  have hWi : 1 < ‖(W.map i).j‖ := by rw [WeierstrassCurve.map_j, hnorm]; exact hW
  have hq : i (tatePeriodOf hW) = tatePeriodOf hWi := by
    have h1 := map_tatePeriodOf i hi hW
    have hJi : 1 < ‖i W.j‖ := by rwa [hnorm]
    have hj_eq : (W.map i).j = i W.j := WeierstrassCurve.map_j W i
    have h2 : tatePeriodOf hJi = tatePeriodOf hWi := by
      refine (tatePeriodOf_eq_iff hWi (tatePeriodOf_norm_pos hJi) (tatePeriodOf_norm_lt_one hJi)).mpr ?_
      rw [hj_eq]
      exact tateWeierstrassCurve_tatePeriodOf_j hJi
    exact h1.trans h2
  unfold tateScalingSq
  rw [map_div₀, map_mul, map_mul, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
    ← WeierstrassCurve.map_c₄ (tateWeierstrassCurve (tatePeriodOf hW)) i,
    ← WeierstrassCurve.map_c₆ (tateWeierstrassCurve (tatePeriodOf hW)) i,
    map_tateWeierstrassCurve i hi (tatePeriodOf_norm_lt_one hW), hq]

end TateEisensteinAndScaling


/-! ## Section 2: Convergent Tate Coordinate Series `(tateX, tateY)` and Roquette–Tate Quasi-Period Series `tateZeta` -/

section TateCoordinateAndQuasiPeriodSeries

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Weight-`1` quasi-period kernel `g(v) = v / (1 - v)`. -/
def tateZetaKernel (v : K) : K :=
  v / (1 - v)

/-- Weight-`2` Weierstrass `X`-coordinate kernel `f_X(v) = v / (1 - v)²`. -/
def tateXKernel (v : K) : K :=
  v / (1 - v) ^ 2

/-- Weight-`3` Weierstrass `Y`-coordinate kernel `f_Y(v) = v² / (1 - v)³`. -/
def tateYKernel (v : K) : K :=
  v ^ 2 / (1 - v) ^ 3

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateZetaKernel_add_inv {v : K} (hv0 : v ≠ 0) (hv1 : v ≠ 1) :
    tateZetaKernel v + tateZetaKernel v⁻¹ = -1 := by
  have h1 : (1 : K) - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  have h2 : (1 : K) - v⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hv1 (inv_eq_one.mp h.symm)
  unfold tateZetaKernel
  field_simp [hv0, h1, h2]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateXKernel_inv (v : K) :
    tateXKernel v⁻¹ = tateXKernel v := by
  by_cases hv0 : v = 0
  · simp [hv0, tateXKernel]
  by_cases hv1 : v = 1
  · simp [hv1, tateXKernel]
  have h1 : (1 : K) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  have h2 : (1 : K) - v⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hv1 (inv_eq_one.mp h.symm)
  unfold tateXKernel
  field_simp [hv0, h1, h2]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateYKernel_inv_eq (v : K) :
    tateYKernel v⁻¹ = -(v / (1 - v) ^ 3) := by
  by_cases hv0 : v = 0
  · simp [hv0, tateYKernel]
  by_cases hv1 : v = 1
  · simp [hv1, tateYKernel]
  have h1 : (1 : K) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  have h2 : (1 : K) - v⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hv1 (inv_eq_one.mp h.symm)
  unfold tateYKernel
  field_simp [hv0, h1, h2]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateYKernel_inv_add_tateYKernel_add_tateXKernel (v : K) :
    tateYKernel v⁻¹ + tateYKernel v + tateXKernel v = 0 := by
  by_cases hv1 : v = 1
  · simp [hv1, tateYKernel, tateXKernel]
  have h1 : (1 : K) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  rw [tateYKernel_inv_eq]
  unfold tateYKernel tateXKernel
  field_simp [h1]
  ring

omit [CompleteSpace K] in
theorem norm_one_sub_eq_one_of_lt_one {v : K} (hv : ‖v‖ < 1) :
    ‖(1 : K) - v‖ = 1 := by
  simpa only [norm_one] using ultrametric_norm_sub_eq_left_of_lt (a := (1 : K)) (b := v)
    (by simpa only [norm_one] using hv)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem norm_tateZetaKernel_of_norm_one_sub {v : K} (h : ‖(1 : K) - v‖ = 1) :
    ‖tateZetaKernel v‖ = ‖v‖ := by
  simp [tateZetaKernel, h]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem norm_tateXKernel_of_norm_one_sub {v : K} (h : ‖(1 : K) - v‖ = 1) :
    ‖tateXKernel v‖ = ‖v‖ := by
  simp [tateXKernel, h]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem norm_tateYKernel_of_norm_one_sub {v : K} (h : ‖(1 : K) - v‖ = 1) :
    ‖tateYKernel v‖ = ‖v‖ ^ 2 := by
  simp [tateYKernel, h]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem norm_tateYKernel_inv_of_norm_one_sub {v : K} (h : ‖(1 : K) - v‖ = 1) :
    ‖tateYKernel v⁻¹‖ = ‖v‖ := by
  rw [tateYKernel_inv_eq, norm_neg, norm_div, norm_pow, h, one_pow, div_one]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tsum_eq_zero_add_of_summable {f : ℕ → K} (hf : Summable (fun n ↦ f (n + 1))) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) :=
  (HasSum.zero_add (f := f) hf.hasSum).tsum_eq

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tsum_eq_sum_range_add_of_summable {f : ℕ → K} (k : ℕ)
    (hf : Summable (fun n ↦ f (n + k))) :
    (∑' n : ℕ, f n) = (∑ i ∈ Finset.range k, f i) + ∑' n : ℕ, f (n + k) :=
  (HasSum.sum_range_add (f := f) (k := k) hf.hasSum).tsum_eq

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tendsto_norm_q_pow_succ_mul {q : K} (hq : ‖q‖ < 1) (w : K) :
    Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * ‖w‖) atTop (𝓝 0) := by
  simpa only [Function.comp_def, zero_mul] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
      (tendsto_add_atTop_nat 1)).mul_const ‖w‖

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem eventually_norm_q_pow_mul_lt_one {q : K} (hq : ‖q‖ < 1) (w : K) :
    ∀ᶠ n : ℕ in atTop, ‖q ^ (n + 1) * w‖ < 1 := by
  filter_upwards [(tendsto_norm_q_pow_succ_mul hq w).eventually (gt_mem_nhds zero_lt_one)] with n hn
  simpa only [norm_mul, norm_pow] using hn

theorem summable_tateZetaKernel_shift {q : K} (hq : ‖q‖ < 1) (w : K) :
    Summable (fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1) * w)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm' ?_ (tendsto_norm_q_pow_succ_mul hq w)
  filter_upwards [eventually_norm_q_pow_mul_lt_one hq w] with n hn
  rw [norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one hn), norm_mul, norm_pow]

theorem summable_tateXKernel_shift {q : K} (hq : ‖q‖ < 1) (w : K) :
    Summable (fun n : ℕ ↦ tateXKernel (q ^ (n + 1) * w)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm' ?_ (tendsto_norm_q_pow_succ_mul hq w)
  filter_upwards [eventually_norm_q_pow_mul_lt_one hq w] with n hn
  rw [norm_tateXKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one hn), norm_mul, norm_pow]

theorem summable_tateXKernel_inv_shift {q : K} (hq : ‖q‖ < 1) (w : K) :
    Summable (fun n : ℕ ↦ tateXKernel (q ^ (n + 1) * w)⁻¹) := by
  simpa only [tateXKernel_inv] using summable_tateXKernel_shift hq w

theorem summable_tateYKernel_shift {q : K} (hq : ‖q‖ < 1) (w : K) :
    Summable (fun n : ℕ ↦ tateYKernel (q ^ (n + 1) * w)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm' ?_ (tendsto_norm_q_pow_succ_mul hq w)
  filter_upwards [eventually_norm_q_pow_mul_lt_one hq w] with n hn
  rw [norm_tateYKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one hn), sq]
  calc ‖q ^ (n + 1) * w‖ * ‖q ^ (n + 1) * w‖
      ≤ 1 * ‖q ^ (n + 1) * w‖ := mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
    _ = ‖q‖ ^ (n + 1) * ‖w‖ := by rw [one_mul, norm_mul, norm_pow]

theorem summable_tateYKernel_inv_shift {q : K} (hq : ‖q‖ < 1) (w : K) :
    Summable (fun n : ℕ ↦ tateYKernel (q ^ (n + 1) * w)⁻¹) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm' ?_ (tendsto_norm_q_pow_succ_mul hq w)
  filter_upwards [eventually_norm_q_pow_mul_lt_one hq w] with n hn
  rw [norm_tateYKernel_inv_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one hn), norm_mul, norm_pow]

/-- Bilateral `q`-orbit sum `F(u) + ∑_{n ≥ 1} (F(q^n u) + F(q^{-n} u))` represented via one-sided
`ℕ`-series so ultrametric summability holds unconditionally for `‖q‖ < 1`. -/
def bilateralTateSum (F : K → K) (u q : K) : K :=
  F u + ∑' n : ℕ, (F (q ^ (n + 1) * u) + F (q ^ (n + 1) * u⁻¹)⁻¹)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem bilateralTateSum_q_mul {F : K → K} {u q : K} (hq0 : q ≠ 0)
    (hpos : ∀ w : K, Summable (fun n : ℕ ↦ F (q ^ (n + 1) * w)))
    (hneg : ∀ w : K, Summable (fun n : ℕ ↦ F (q ^ (n + 1) * w)⁻¹)) :
    bilateralTateSum F (q * u) q = bilateralTateSum F u q := by
  have hpos_shift : (fun n : ℕ ↦ F (q ^ (n + 1 + 1) * u)) =
      (fun n : ℕ ↦ F (q ^ (n + 1) * (q * u))) := by
    ext n; congr 1; ring
  have hpos_peel : ∑' n : ℕ, F (q ^ (n + 1) * u) =
      F (q * u) + ∑' n : ℕ, F (q ^ (n + 1) * (q * u)) := by
    have hsum1 : Summable (fun n : ℕ ↦ F (q ^ (n + 1 + 1) * u)) := by
      rw [hpos_shift]
      exact hpos (q * u)
    rw [tsum_eq_zero_add_of_summable (f := fun n : ℕ ↦ F (q ^ (n + 1) * u)) hsum1,
      zero_add, pow_one, hpos_shift]
  have hneg_shift : (fun n : ℕ ↦ F (q ^ (n + 1 + 1) * (q * u)⁻¹)⁻¹) =
      (fun n : ℕ ↦ F (q ^ (n + 1) * u⁻¹)⁻¹) := by
    ext n
    congr 2
    rw [mul_inv, pow_succ q (n + 1), mul_assoc, mul_inv_cancel_left₀ hq0]
  have hneg_zero : F (q ^ (0 + 1) * (q * u)⁻¹)⁻¹ = F u := by
    have hq_cancel : q ^ (0 + 1) * (q * u)⁻¹ = u⁻¹ := by
      rw [zero_add, pow_one, mul_inv, mul_inv_cancel_left₀ hq0]
    rw [hq_cancel, inv_inv]
  have hneg_peel : ∑' n : ℕ, F (q ^ (n + 1) * (q * u)⁻¹)⁻¹ =
      F u + ∑' n : ℕ, F (q ^ (n + 1) * u⁻¹)⁻¹ := by
    have hsum2 : Summable (fun n : ℕ ↦ F (q ^ (n + 1 + 1) * (q * u)⁻¹)⁻¹) := by
      rw [hneg_shift]
      exact hneg u⁻¹
    rw [tsum_eq_zero_add_of_summable (f := fun n : ℕ ↦ F (q ^ (n + 1) * (q * u)⁻¹)⁻¹) hsum2,
      hneg_zero, hneg_shift]
  rw [bilateralTateSum, bilateralTateSum,
    (hpos (q * u)).tsum_add (hneg (q * u)⁻¹), (hpos u).tsum_add (hneg u⁻¹),
    hneg_peel, ← add_assoc, hpos_peel]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem bilateralTateSum_zpow_mul {F : K → K} {u q : K} (hq0 : q ≠ 0)
    (hpos : ∀ w : K, Summable (fun n : ℕ ↦ F (q ^ (n + 1) * w)))
    (hneg : ∀ w : K, Summable (fun n : ℕ ↦ F (q ^ (n + 1) * w)⁻¹)) (m : ℤ) :
    bilateralTateSum F (q ^ m * u) q = bilateralTateSum F u q := by
  have hnat : ∀ (k : ℕ) (v : K), bilateralTateSum F (q ^ k * v) q = bilateralTateSum F v q := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', mul_assoc, bilateralTateSum_q_mul hq0 hpos hneg, ih]
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat k u
  | negSucc k =>
    rw [zpow_negSucc]
    have hback := hnat (k + 1) ((q ^ (k + 1))⁻¹ * u)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0), one_mul] at hback
    exact hback.symm

/-- Convergent Tate `X`-coordinate series
`X(u, q) = u / (1 - u)² + ∑_{n ≥ 1} (q^n u / (1 - q^n u)² + q^n u⁻¹ / (1 - q^n u⁻¹)²) - 2 s₁(q)`
on `E_q : y² + x y = x³ + a₄(q) x + a₆(q)`. -/
def tateX (u q : K) : K :=
  bilateralTateSum tateXKernel u q - 2 * tateS 1 q

/-- Convergent Tate `Y`-coordinate series
`Y(u, q) = u² / (1 - u)³ + ∑_{n ≥ 1} ((q^n u)² / (1 - q^n u)³ - q^n u⁻¹ / (1 - q^n u⁻¹)³) + s₁(q)`
on `E_q : y² + x y = x³ + a₄(q) x + a₆(q)`. -/
def tateY (u q : K) : K :=
  bilateralTateSum tateYKernel u q + tateS 1 q

/-- Convergent Tate quasi-period series
`ζ_Tate(u, q) = 1/2 + u / (1 - u) + ∑_{n ≥ 1} (q^n u / (1 - q^n u) - q^n u⁻¹ / (1 - q^n u⁻¹))`. -/
def tateZeta (u q : K) : K :=
  1 / 2 + tateZetaKernel u +
    ∑' n : ℕ, (tateZetaKernel (q ^ (n + 1) * u) - tateZetaKernel (q ^ (n + 1) * u⁻¹))

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateX_eq_series (u q : K) :
    tateX u q = tateXKernel u +
      (∑' n : ℕ, (tateXKernel (q ^ (n + 1) * u) + tateXKernel (q ^ (n + 1) * u⁻¹))) -
      2 * tateS 1 q := by
  simp only [tateX, bilateralTateSum, tateXKernel_inv]

theorem tateX_zpow_mul {u q : K} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    tateX (q ^ m * u) q = tateX u q := by
  simp only [tateX, bilateralTateSum_zpow_mul hq0 (summable_tateXKernel_shift hq1)
    (summable_tateXKernel_inv_shift hq1) m]

theorem tateY_zpow_mul {u q : K} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    tateY (q ^ m * u) q = tateY u q := by
  simp only [tateY, bilateralTateSum_zpow_mul hq0 (summable_tateYKernel_shift hq1)
    (summable_tateYKernel_inv_shift hq1) m]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateX_inv (u q : K) :
    tateX u⁻¹ q = tateX u q := by
  rw [tateX_eq_series, tateX_eq_series, inv_inv, tateXKernel_inv]
  congr 2
  refine tsum_congr fun n ↦ ?_
  rw [add_comm]

theorem tateY_inv {u q : K} (hq1 : ‖q‖ < 1) :
    tateY u⁻¹ q = -tateY u q - tateX u q := by
  have hsum : (tateY u⁻¹ q) + (tateY u q) + (tateX u q) = 0 := by
    unfold tateY tateX bilateralTateSum
    rw [inv_inv]
    have hs1 := ((summable_tateYKernel_shift hq1 u⁻¹).add
      (summable_tateYKernel_inv_shift hq1 u))
    have hs2 := ((summable_tateYKernel_shift hq1 u).add
      (summable_tateYKernel_inv_shift hq1 u⁻¹))
    have hs3 := ((summable_tateXKernel_shift hq1 u).add
      (summable_tateXKernel_inv_shift hq1 u⁻¹))
    have htsum : (∑' n : ℕ, (tateYKernel (q ^ (n + 1) * u⁻¹) + tateYKernel (q ^ (n + 1) * u)⁻¹)) +
        (∑' n : ℕ, (tateYKernel (q ^ (n + 1) * u) + tateYKernel (q ^ (n + 1) * u⁻¹)⁻¹)) +
        (∑' n : ℕ, (tateXKernel (q ^ (n + 1) * u) + tateXKernel (q ^ (n + 1) * u⁻¹)⁻¹)) = 0 := by
      rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
      convert tsum_zero with n
      have hv := tateYKernel_inv_add_tateYKernel_add_tateXKernel (q ^ (n + 1) * u)
      have hw := tateYKernel_inv_add_tateYKernel_add_tateXKernel (q ^ (n + 1) * u⁻¹)
      rw [tateXKernel_inv]
      linear_combination hv + hw
    have hlead := tateYKernel_inv_add_tateYKernel_add_tateXKernel u
    linear_combination hlead + htsum
  linear_combination hsum

theorem tateZeta_q_mul {u q : K} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    tateZeta (q * u) q = tateZeta u q + 1 := by
  have hpos_shift : (fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1 + 1) * u)) =
      (fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1) * (q * u))) := by
    ext n; congr 1; ring
  have hpos_peel : ∑' n : ℕ, tateZetaKernel (q ^ (n + 1) * u) =
      tateZetaKernel (q * u) + ∑' n : ℕ, tateZetaKernel (q ^ (n + 1) * (q * u)) := by
    have hsum1 : Summable (fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1 + 1) * u)) := by
      rw [hpos_shift]
      exact summable_tateZetaKernel_shift hq1 (q * u)
    rw [tsum_eq_zero_add_of_summable (f := fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1) * u)) hsum1,
      zero_add, pow_one, hpos_shift]
  have hneg_shift : (fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1 + 1) * (q * u)⁻¹)) =
      (fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1) * u⁻¹)) := by
    ext n
    congr 1
    rw [mul_inv, pow_succ q (n + 1), mul_assoc, mul_inv_cancel_left₀ hq0]
  have hneg_zero : tateZetaKernel (q ^ (0 + 1) * (q * u)⁻¹) = tateZetaKernel u⁻¹ := by
    congr 1
    rw [zero_add, pow_one, mul_inv, mul_inv_cancel_left₀ hq0]
  have hneg_peel : ∑' n : ℕ, tateZetaKernel (q ^ (n + 1) * (q * u)⁻¹) =
      tateZetaKernel u⁻¹ + ∑' n : ℕ, tateZetaKernel (q ^ (n + 1) * u⁻¹) := by
    have hsum2 : Summable (fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1 + 1) * (q * u)⁻¹)) := by
      rw [hneg_shift]
      exact summable_tateZetaKernel_shift hq1 u⁻¹
    rw [tsum_eq_zero_add_of_summable
      (f := fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1) * (q * u)⁻¹)) hsum2, hneg_zero, hneg_shift]
  unfold tateZeta
  rw [(summable_tateZetaKernel_shift hq1 (q * u)).tsum_sub
      (summable_tateZetaKernel_shift hq1 (q * u)⁻¹),
    (summable_tateZetaKernel_shift hq1 u).tsum_sub
      (summable_tateZetaKernel_shift hq1 u⁻¹),
    hneg_peel, hpos_peel]
  have hlead := tateZetaKernel_add_inv hu0 hu1
  linear_combination -hlead

theorem tateZeta_zpow_mul {u q : K} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hu0 : u ≠ 0)
    (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) (m : ℤ) :
    tateZeta (q ^ m * u) q = tateZeta u q + (m : K) := by
  have hnat : ∀ k : ℕ, ∀ v : K, v ≠ 0 → (∀ j : ℕ, q ^ j * v ≠ 1) →
      tateZeta (q ^ k * v) q = tateZeta v q + (k : K) := by
    intro k
    induction k with
    | zero => intro v _ _; simp
    | succ k ih =>
      intro v hv0 hv1
      have hqv0 : q ^ k * v ≠ 0 := mul_ne_zero (pow_ne_zero k hq0) hv0
      rw [pow_succ', mul_assoc, tateZeta_q_mul hq0 hq1 hqv0 (hv1 k), ih v hv0 hv1, Nat.cast_succ]
      ring
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using
      hnat k u hu0 fun j ↦ by simpa only [zpow_natCast] using hu_not_pow (j : ℤ)
  | negSucc k =>
    rw [zpow_negSucc, Int.cast_negSucc]
    set v := (q ^ (k + 1))⁻¹ * u
    have hv0 : v ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _ hq0)) hu0
    have hv1 : ∀ j : ℕ, q ^ j * v ≠ 1 := by
      intro j
      have heq : q ^ j * v = q ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ)) * u := by
        dsimp only [v]
        rw [← mul_assoc, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
      rw [heq]
      exact hu_not_pow _
    have hback := hnat (k + 1) v hv0 hv1
    have hcancel : q ^ (k + 1) * v = u := by
      dsimp only [v]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0), one_mul]
    rw [hcancel] at hback
    linear_combination -hback

theorem tateZeta_inv [CharZero K] {u q : K} (hq1 : ‖q‖ < 1) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    tateZeta u⁻¹ q = -tateZeta u q := by
  have hsum : tateZeta u⁻¹ q + tateZeta u q = 0 := by
    unfold tateZeta
    rw [inv_inv]
    have hs1 := (summable_tateZetaKernel_shift hq1 u⁻¹).sub (summable_tateZetaKernel_shift hq1 u)
    have hs2 := (summable_tateZetaKernel_shift hq1 u).sub (summable_tateZetaKernel_shift hq1 u⁻¹)
    have htsum : (∑' n : ℕ, (tateZetaKernel (q ^ (n + 1) * u⁻¹) -
          tateZetaKernel (q ^ (n + 1) * u))) +
        (∑' n : ℕ, (tateZetaKernel (q ^ (n + 1) * u) -
          tateZetaKernel (q ^ (n + 1) * u⁻¹))) = 0 := by
      rw [← hs1.tsum_add hs2]
      convert tsum_zero with n
      ring
    have hlead := tateZetaKernel_add_inv hu0 hu1
    have hhalf : (1 / 2 : K) + (1 / 2 : K) = 1 := by norm_num
    linear_combination hlead + hhalf + htsum
  linear_combination hsum

end TateCoordinateAndQuasiPeriodSeries

/-! ## Section 3: Ultrametric Root-of-Unity Separation and Uniform `E_q[N]` Torsion Integrality -/

section TorsionIntegrality

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- Ultrametric binomial linearization bound: for `‖x‖ ≤ 1` and all `m : ℕ`,
`‖(1 - x)^m - (1 - m x)‖ ≤ ‖x‖²`. -/
theorem norm_one_sub_pow_sub_linear_le (m : ℕ) {x : K} (hx : ‖x‖ ≤ 1) :
    ‖((1 : K) - x) ^ m - ((1 : K) - (m : K) * x)‖ ≤ ‖x‖ ^ 2 := by
  induction m with
  | zero => simp [sq_nonneg ‖x‖]
  | succ m ih =>
    have h1mx : ‖(1 : K) - x‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_one, norm_neg]
      exact max_le le_rfl hx
    have hsplit : ((1 : K) - x) ^ (m + 1) - ((1 : K) - ((m + 1 : ℕ) : K) * x) =
        ((1 : K) - x) * (((1 : K) - x) ^ m - ((1 : K) - (m : K) * x)) +
          (m : K) * x ^ 2 := by
      push_cast
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖(1 : K) - x‖ * ‖((1 : K) - x) ^ m - ((1 : K) - (m : K) * x)‖
          ≤ 1 * ‖x‖ ^ 2 := mul_le_mul h1mx ih (norm_nonneg _) zero_le_one
        _ = ‖x‖ ^ 2 := one_mul _
    · rw [norm_mul, norm_pow]
      calc ‖(m : K)‖ * ‖x‖ ^ 2
          ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right
            (IsUltrametricDist.norm_natCast_le_one K m) (sq_nonneg ‖x‖)
        _ = ‖x‖ ^ 2 := one_mul _

omit [CompleteSpace K] in
/-- **Prime-to-`p` Root-of-Unity Ultrametric Separation**:
If `‖(N : K)‖ = 1` (`p ∤ N`), `ζ^N = 1`, and `ζ ≠ 1`, then `‖1 - ζ‖ = 1`. -/
theorem norm_one_sub_eq_one_of_pow_eq_one {N : ℕ} {ζ : K} (hN : ‖(N : K)‖ = 1)
    (hpow : ζ ^ N = 1) (hne : ζ ≠ 1) : ‖(1 : K) - ζ‖ = 1 := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have hζ_le : ‖ζ‖ ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (1 : ℝ) < ‖ζ‖ ^ N := one_lt_pow₀ hlt hN0
    rw [← norm_pow, hpow, norm_one] at h1
    exact lt_irrefl 1 h1
  set x : K := 1 - ζ
  have hx_le : ‖x‖ ≤ 1 := by
    dsimp only [x]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_one, norm_neg]
    exact max_le le_rfl hζ_le
  have hrem := norm_one_sub_pow_sub_linear_le N hx_le
  have h1mx : (1 : K) - x = ζ := by dsimp only [x]; ring
  have hlin : ((1 : K) - x) ^ N - ((1 : K) - (N : K) * x) = (N : K) * x := by
    rw [h1mx, hpow]
    ring
  rw [hlin, norm_mul, hN, one_mul, sq] at hrem
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hx_ge : 1 ≤ ‖x‖ := le_of_mul_le_mul_right (by simpa only [one_mul] using hrem) hx_pos
  exact le_antisymm hx_le hx_ge

omit [CompleteSpace K] in
/-- Ultrametric `Finset` triangle inequality: `‖∑ i ∈ s, f i‖ ≤ C` whenever `0 ≤ C` and
`∀ i ∈ s, ‖f i‖ ≤ C`. -/
theorem ultrametric_norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

omit [CompleteSpace K] in
/-- Uniform `𝒪_K`-integrality on the fundamental Tate annulus `‖q‖ < ‖u‖ ≤ 1` away from the
identity residue disk (`‖1 - u‖ = 1`). -/
theorem norm_tateCoordinates_le_one_of_fundamentalAnnulus {u q : K} (hq1 : ‖q‖ < 1)
    (hqu : ‖q‖ < ‖u‖) (hu1 : ‖u‖ ≤ 1) (h1mu : ‖(1 : K) - u‖ = 1) :
    ‖tateX u q‖ ≤ 1 ∧ ‖tateY u q‖ ≤ 1 ∧ ‖tateZeta u q - 1 / 2‖ ≤ 1 := by
  have hu_pos : 0 < ‖u‖ := (norm_nonneg q).trans_lt hqu
  have hqu_inv : ‖q * u⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv]
    exact (div_lt_one hu_pos).mpr hqu
  have hpos_lt : ∀ n : ℕ, ‖q ^ (n + 1) * u‖ < 1 := fun n ↦ by
    rw [norm_mul, norm_pow]
    calc ‖q‖ ^ (n + 1) * ‖u‖
        ≤ ‖q‖ ^ 1 * 1 := mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega))
          hu1 (norm_nonneg u) (pow_nonneg (norm_nonneg q) 1)
      _ < 1 := by simpa using hq1
  have hneg_lt : ∀ n : ℕ, ‖q ^ (n + 1) * u⁻¹‖ < 1 := fun n ↦ by
    have hsplit : q ^ (n + 1) * u⁻¹ = q ^ n * (q * u⁻¹) := by
      rw [pow_succ, mul_assoc]
    rw [hsplit, norm_mul, norm_pow]
    calc ‖q‖ ^ n * ‖q * u⁻¹‖
        ≤ 1 * ‖q * u⁻¹‖ := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (norm_nonneg q) hq1.le) (norm_nonneg _)
      _ < 1 := by simpa using hqu_inv
  have hs1 : ‖tateS 1 q‖ ≤ 1 := (norm_lambertSeries_le _ hq1).trans hq1.le
  refine ⟨?_, ?_, ?_⟩
  · rw [tateX_eq_series, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_tateXKernel_of_norm_one_sub h1mu]
        exact hu1
      · refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_tateXKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hpos_lt n))]
          exact (hpos_lt n).le
        · rw [norm_tateXKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hneg_lt n))]
          exact (hneg_lt n).le
    · rw [norm_neg, norm_mul]
      calc ‖(2 : K)‖ * ‖tateS 1 q‖
          ≤ 1 * 1 := mul_le_mul (by simpa using IsUltrametricDist.norm_natCast_le_one K 2)
            hs1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  · unfold tateY bilateralTateSum
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hs1)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_tateYKernel_of_norm_one_sub h1mu]
      exact pow_le_one₀ (norm_nonneg u) hu1
    · refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_tateYKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hpos_lt n))]
        exact pow_le_one₀ (norm_nonneg _) (hpos_lt n).le
      · rw [norm_tateYKernel_inv_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hneg_lt n))]
        exact (hneg_lt n).le
  · have hzeta : tateZeta u q - 1 / 2 = tateZetaKernel u +
        ∑' n : ℕ, (tateZetaKernel (q ^ (n + 1) * u) - tateZetaKernel (q ^ (n + 1) * u⁻¹)) := by
      unfold tateZeta
      ring
    rw [hzeta]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_tateZetaKernel_of_norm_one_sub h1mu]
      exact hu1
    · refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_tateZetaKernel_of_norm_one_sub (norm_one_sub_eq_one_of_lt_one (hpos_lt n))]
        exact (hpos_lt n).le
      · rw [norm_neg, norm_tateZetaKernel_of_norm_one_sub
          (norm_one_sub_eq_one_of_lt_one (hneg_lt n))]
        exact (hneg_lt n).le

omit [CompleteSpace K] in
/-- Fundamental-annulus placement (`‖q‖ < ‖u‖ ≤ 1`, `‖1 - u‖ = 1`, and `u ∉ q^ℤ`) of every
normalized nonzero `N`-torsion sheet `u^N = q^a` (`0 ≤ a < N`, `a = 0 → u ≠ 1`) with `‖(N : K)‖ = 1`. -/
theorem tateTorsionSheet_annulus_and_separation {u q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {N a : ℕ} (hN : ‖(N : K)‖ = 1) (haN : a < N) (hpow : u ^ N = q ^ a)
    (hne1 : a = 0 → u ≠ 1) :
    ‖q‖ < ‖u‖ ∧ ‖u‖ ≤ 1 ∧ ‖(1 : K) - u‖ = 1 ∧ (∀ m : ℤ, q ^ m * u ≠ 1) := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hmain : ‖q‖ < ‖u‖ ∧ ‖u‖ ≤ 1 ∧ ‖(1 : K) - u‖ = 1 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · rw [pow_zero] at hpow
      have h1mu : ‖(1 : K) - u‖ = 1 := norm_one_sub_eq_one_of_pow_eq_one hN hpow (hne1 rfl)
      have hu_norm : ‖u‖ = 1 := by
        have hp : ‖u‖ ^ N = 1 := by rw [← norm_pow, hpow, norm_one]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd hp (ne_of_lt (pow_lt_one₀ (norm_nonneg u) hlt hN0))
        · exact absurd hp (ne_of_gt (one_lt_pow₀ hgt hN0))
      exact ⟨by rwa [hu_norm], hu_norm.le, h1mu⟩
    · have hnorm_pow : ‖u‖ ^ N = ‖q‖ ^ a := by
        rw [← norm_pow, hpow, norm_pow]
      have hu_lt_one : ‖u‖ < 1 := by
        by_contra hge
        rw [not_lt] at hge
        have h1 : (1 : ℝ) ≤ ‖u‖ ^ N := one_le_pow₀ hge
        have h2 : ‖q‖ ^ a < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
        linarith
      have hqu : ‖q‖ < ‖u‖ := by
        by_contra hle
        rw [not_lt] at hle
        have h1 : ‖u‖ ^ N ≤ ‖q‖ ^ N := pow_le_pow_left₀ (norm_nonneg u) hle N
        have h2 : ‖q‖ ^ N < ‖q‖ ^ a := pow_lt_pow_right_of_lt_one₀ hq0 hq1 haN
        linarith
      exact ⟨hqu, hu_lt_one.le, norm_one_sub_eq_one_of_lt_one hu_lt_one⟩
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, fun m hm ↦ ?_⟩
  cases m with
  | ofNat k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, one_mul] at hm
      have h1 := hmain.2.2
      rw [hm, sub_self, norm_zero] at h1
      exact zero_ne_one h1
    · simp only [Int.ofNat_eq_natCast, zpow_natCast] at hm
      have hlt : ‖q ^ k * u‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc ‖q‖ ^ k * ‖u‖
            ≤ ‖q‖ ^ 1 * 1 := mul_le_mul
              (pow_le_pow_of_le_one hq0.le hq1.le hk) hmain.2.1 (norm_nonneg u)
              (pow_nonneg hq0.le 1)
          _ < 1 := by simpa using hq1
      rw [hm, norm_one] at hlt
      exact lt_irrefl 1 hlt
  | negSucc k =>
    rw [zpow_negSucc] at hm
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
    have hu_eq : u = q ^ (k + 1) := by
      calc u = q ^ (k + 1) * ((q ^ (k + 1))⁻¹ * u) := by
            rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq_ne), one_mul]
        _ = q ^ (k + 1) := by rw [hm, mul_one]
    have hle : ‖u‖ ≤ ‖q‖ := by
      rw [hu_eq, norm_pow]
      simpa using pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_pos k)
    exact not_lt_of_ge hle hmain.1

/-- Degree-`M` polynomial truncation `∑_{k = 1}^M v^k` of `tateZetaKernel v = v / (1 - v)`. -/
def tateZetaKernelPoly (M : ℕ) (v : K) : K :=
  ∑ k ∈ Finset.range M, v ^ (k + 1)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateZetaKernel_sub_poly_eq {v : K} (hv1 : (1 : K) - v ≠ 0) (M : ℕ) :
    tateZetaKernel v - tateZetaKernelPoly M v = v ^ (M + 1) / (1 - v) := by
  induction M with
  | zero => simp [tateZetaKernel, tateZetaKernelPoly]
  | succ M ih =>
    rw [tateZetaKernelPoly, Finset.sum_range_succ, ← sub_sub, ← tateZetaKernelPoly, ih]
    field_simp [hv1]
    ring

end TorsionIntegrality

end TruthMines.MultiplicativeBsdRegulator

end
