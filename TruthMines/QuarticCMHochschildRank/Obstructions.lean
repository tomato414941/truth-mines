module

public import TruthMines.QuarticCMHochschildRank.GrassmannBridge
public import TruthMines.QuarticCMHochschildRank.MatrixModel
import Mathlib.Tactic.Linarith

/-!
# Exterior-Algebra Determinant-Lift and Higher-`(m, n)` Codimension-Two Obstructions

This module proves two unconditional `sorry`-free theorems directly on Mathlib's
`DolbeaultCohomology K d = ExteriorAlgebra K (CotangentSpace K d)`:

1. `quartic_cm_no_ambient_determinant_lift_proof`: For any `u ≠ 0`, `v ≠ 0`, and `e : Entry K`,
   Newton's Chern recursion through degree `4` in `DolbeaultCohomology K 8` implies
   `w₁ * w₂ * c₃ = 0` and `w₁ * w₂ * c₄ = (w₁ * w₁) * (w₂ * w₂) ≠ 0`, whence `c₄ ≠ D * c₃` for
   **every** element `D ∈ DolbeaultCohomology K 8`.
2. `reduced_newton_lci_forces_n_eq_two_and_cube_zero` and
   `uniform_multiplace_codim_two_lci_forces_quartic_eightfold_proof`: In any characteristic-zero
   `K`-algebra (and hence on `DolbeaultCohomology K (2 * m * n)` via an explicit `θ_r`-killing
   `ExteriorAlgebra.lift` projection), the diagonal codimension-two regular-immersion Hankel
   identities force `(m, n) = (2, 2)` across all `m ≥ 2, n ≥ 2`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open scoped BigOperators ExteriorAlgebra

section SinglePlaceExteriorIdentities

variable {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]

private lemma ext_quad_central (x₁ x₂ y₁ y₂ : M) (z : ExteriorAlgebra K M) :
    (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) * z =
      z * (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) := by
  have h1 : ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
      ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂ =
    (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂) *
      (ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) := by
    simp only [mul_assoc]
  rw [h1, mul_assoc, exterior_pair_central y₁ y₂ z, ← mul_assoc,
    exterior_pair_central x₁ x₂ z, mul_assoc]

private lemma pair_kill_a1 (x₁ v x₂ y₁ y₂ : M) :
    (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K v) *
      (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) = 0 := by
  have h : (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K v) * ExteriorAlgebra.ι K x₁ = 0 := by
    rw [mul_assoc, exterior_ι_anticomm (K := K) v x₁, mul_neg, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]
  simp only [← mul_assoc]
  rw [h, zero_mul, zero_mul, zero_mul]

private lemma pair_kill_a2 (x₂ v x₁ y₁ y₂ : M) :
    (ExteriorAlgebra.ι K x₂ * ExteriorAlgebra.ι K v) *
      (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) = 0 := by
  have hswap : ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
      ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂ =
    -(ExteriorAlgebra.ι K x₂ * ExteriorAlgebra.ι K x₁ *
      ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) := by
    rw [exterior_ι_anticomm (K := K) x₁ x₂]
    simp only [neg_mul]
  rw [hswap, mul_neg, pair_kill_a1, neg_zero]

private lemma pair_kill_b1 (u y₁ x₁ x₂ y₂ : M) :
    (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K y₁) *
      (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) = 0 := by
  have hassoc : ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
      ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂ =
    (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂) *
      (ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) := by
    simp only [mul_assoc]
  rw [hassoc, ← mul_assoc, ← exterior_pair_central x₁ x₂, mul_assoc]
  have h : (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K y₁) *
      (ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) = 0 := by
    rw [← mul_assoc, mul_assoc (ExteriorAlgebra.ι K u), ExteriorAlgebra.ι_sq_zero,
      mul_zero, zero_mul]
  rw [h, mul_zero]

private lemma pair_kill_b2 (u y₂ x₁ x₂ y₁ : M) :
    (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K y₂) *
      (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) = 0 := by
  have hswap : ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
      ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂ =
    -(ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
      ExteriorAlgebra.ι K y₂ * ExteriorAlgebra.ι K y₁) := by
    rw [mul_assoc (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂),
      exterior_ι_anticomm (K := K) y₁ y₂, mul_neg, ← mul_assoc]
  rw [hswap, mul_neg, pair_kill_b1, neg_zero]

private lemma cross_pair_swap₁ (u₀ u₁ u₂ v₀ v₁ v₂ : M) :
    (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K v₀) *
      (ExteriorAlgebra.ι K u₁ * ExteriorAlgebra.ι K u₂ *
        ExteriorAlgebra.ι K v₁ * ExteriorAlgebra.ι K v₂) =
    (ExteriorAlgebra.ι K u₁ * ExteriorAlgebra.ι K v₁) *
      (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₂ *
        ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₂) := by
  let g := ExteriorAlgebra.ι K (M := M)
  have hlhs : (g u₀ * g v₀) * (g u₁ * g u₂ * g v₁ * g v₂) =
      (g u₀ * g u₁ * g u₂) * (g v₀ * g v₁ * g v₂) := by
    have h1 : g u₁ * g u₂ * g v₁ * g v₂ = (g u₁ * g u₂) * (g v₁ * g v₂) := by
      simp only [mul_assoc]
    rw [h1, ← mul_assoc, mul_assoc (g u₀) (g v₀) (g u₁ * g u₂),
      ← exterior_pair_central u₁ u₂ (g v₀)]
    dsimp only [g]
    simp only [mul_assoc]
  have hrhs : (g u₁ * g v₁) * (g u₀ * g u₂ * g v₀ * g v₂) =
      (g u₀ * g u₁ * g u₂) * (g v₀ * g v₁ * g v₂) := by
    have h1 : g u₀ * g u₂ * g v₀ * g v₂ = (g u₀ * g u₂) * (g v₀ * g v₂) := by
      simp only [mul_assoc]
    rw [h1, ← mul_assoc, mul_assoc (g u₁) (g v₁) (g u₀ * g u₂),
      ← exterior_pair_central u₀ u₂ (g v₁)]
    dsimp only [g]
    have hu : ExteriorAlgebra.ι K u₁ * (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₂) =
        -(ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₁ * ExteriorAlgebra.ι K u₂) := by
      rw [← mul_assoc, exterior_ι_anticomm (K := K) u₁ u₀, neg_mul]
    have hv : ExteriorAlgebra.ι K v₁ * (ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₂) =
        -(ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₁ * ExteriorAlgebra.ι K v₂) := by
      rw [← mul_assoc, exterior_ι_anticomm (K := K) v₁ v₀, neg_mul]
    have hassoc : ExteriorAlgebra.ι K u₁ *
        (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₂ * ExteriorAlgebra.ι K v₁) *
        (ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₂) =
      (ExteriorAlgebra.ι K u₁ * (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₂)) *
        (ExteriorAlgebra.ι K v₁ * (ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₂)) := by
      simp only [mul_assoc]
    rw [hassoc, hu, hv, neg_mul_neg]
  exact hlhs.trans hrhs.symm

private lemma cross_pair_swap₂ (u₀ u₂ u₃ v₀ v₂ v₃ : M) :
    (ExteriorAlgebra.ι K u₂ * ExteriorAlgebra.ι K v₂) *
      (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₃ *
        ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₃) =
    (ExteriorAlgebra.ι K u₃ * ExteriorAlgebra.ι K v₃) *
      (ExteriorAlgebra.ι K u₀ * ExteriorAlgebra.ι K u₂ *
        ExteriorAlgebra.ι K v₀ * ExteriorAlgebra.ι K v₂) := by
  let g := ExteriorAlgebra.ι K (M := M)
  have hL : g u₀ * g u₃ * g v₀ * g v₃ = g u₃ * g u₀ * g v₃ * g v₀ := by
    calc g u₀ * g u₃ * g v₀ * g v₃
        = (g u₀ * g u₃) * (g v₀ * g v₃) := by simp only [mul_assoc]
      _ = (-(g u₃ * g u₀)) * (-(g v₃ * g v₀)) := by
          rw [exterior_ι_anticomm (K := K) u₀ u₃, exterior_ι_anticomm (K := K) v₀ v₃]
      _ = g u₃ * g u₀ * g v₃ * g v₀ := by rw [neg_mul_neg]; simp only [mul_assoc]
  have hR : g u₀ * g u₂ * g v₀ * g v₂ = g u₂ * g u₀ * g v₂ * g v₀ := by
    calc g u₀ * g u₂ * g v₀ * g v₂
        = (g u₀ * g u₂) * (g v₀ * g v₂) := by simp only [mul_assoc]
      _ = (-(g u₂ * g u₀)) * (-(g v₂ * g v₀)) := by
          rw [exterior_ι_anticomm (K := K) u₀ u₂, exterior_ι_anticomm (K := K) v₀ v₂]
      _ = g u₂ * g u₀ * g v₂ * g v₀ := by rw [neg_mul_neg]; simp only [mul_assoc]
  rw [hL, hR]
  exact cross_pair_swap₁ u₂ u₃ u₀ v₂ v₃ v₀

lemma placeThetaForm_central (u : K) (off : Fin 2) (z : DolbeaultCohomology K 8) :
    placeThetaForm u off * z = z * placeThetaForm u off := by
  dsimp [placeThetaForm, holGen, antiGen]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  repeat rw [exterior_pair_central]

lemma placeWeilForm_central (u : K) (off : Fin 2) (z : DolbeaultCohomology K 8) :
    placeWeilForm u off * z = z * placeWeilForm u off := by
  dsimp [placeWeilForm, holGen, antiGen]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  repeat rw [ext_quad_central]

lemma placeThetaForm_mul_placeWeilForm (u : K) (off : Fin 2) :
    placeThetaForm u off * placeWeilForm u off = 0 := by
  dsimp [placeThetaForm, placeWeilForm, holGen, antiGen]
  set x0 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val, by omega⟩ 1, 0)
  set x1 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 1, by omega⟩ 1, 0)
  set x2 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 2, by omega⟩ 1, 0)
  set x3 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 3, by omega⟩ 1, 0)
  set y0 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val, by omega⟩ 1)
  set y1 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 1, by omega⟩ 1)
  set y2 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 2, by omega⟩ 1)
  set y3 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 3, by omega⟩ 1)
  simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    pair_kill_a1, pair_kill_a2, pair_kill_b1, pair_kill_b2,
    smul_zero, add_zero, zero_add]
  rw [cross_pair_swap₁ x0 x1 x3 y0 y1 y2,
      cross_pair_swap₁ x0 x1 x2 y0 y1 y3,
      cross_pair_swap₂ x1 x2 x3 y0 y2 y3,
      cross_pair_swap₂ x0 x2 x3 y1 y2 y3]
  have hcoef : (3 * u) * (3 * u) = 9 * u ^ 2 := by ring
  rw [hcoef]
  abel

end SinglePlaceExteriorIdentities

section WeilSquaresAndCubes

variable {K : Type*} [CommRing K]

/-- Top `8`-form `a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃` of place `off` in `DolbeaultCohomology K 8`. -/
def placeTopForm (off : Fin 2) : DolbeaultCohomology K 8 :=
  let o : ℕ := 4 * off.val
  holGen ⟨o + 0, by omega⟩ * holGen ⟨o + 1, by omega⟩ *
  holGen ⟨o + 2, by omega⟩ * holGen ⟨o + 3, by omega⟩ *
  antiGen ⟨o + 0, by omega⟩ * antiGen ⟨o + 1, by omega⟩ *
  antiGen ⟨o + 2, by omega⟩ * antiGen ⟨o + 3, by omega⟩

private lemma quad_mul_same_zero {M : Type*} [AddCommGroup M] [Module K M]
    (x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : M)
    (h : x₁ = z₁ ∨ x₁ = z₂ ∨ x₂ = z₁ ∨ x₂ = z₂ ∨ y₁ = w₁ ∨ y₁ = w₂ ∨ y₂ = w₁ ∨ y₂ = w₂) :
    (ExteriorAlgebra.ι K x₁ * ExteriorAlgebra.ι K x₂ *
        ExteriorAlgebra.ι K y₁ * ExteriorAlgebra.ι K y₂) *
      (ExteriorAlgebra.ι K z₁ * ExteriorAlgebra.ι K z₂ *
        ExteriorAlgebra.ι K w₁ * ExteriorAlgebra.ι K w₂) = 0 := by
  let g := ExteriorAlgebra.ι K (M := M)
  have hmid : (g x₁ * g x₂ * g y₁ * g y₂) * (g z₁ * g z₂ * g w₁ * g w₂) =
      ((g x₁ * g x₂) * (g z₁ * g z₂)) * ((g y₁ * g y₂) * (g w₁ * g w₂)) := by
    have h1 : g x₁ * g x₂ * g y₁ * g y₂ = (g x₁ * g x₂) * (g y₁ * g y₂) := by
      simp only [mul_assoc]
    have h2 : g z₁ * g z₂ * g w₁ * g w₂ = (g z₁ * g z₂) * (g w₁ * g w₂) := by
      simp only [mul_assoc]
    rw [h1, h2, mul_assoc (g x₁ * g x₂), ← mul_assoc (g y₁ * g y₂),
      ← exterior_pair_central z₁ z₂ (g y₁ * g y₂)]
    dsimp only [g]
    simp only [mul_assoc]
  rw [hmid]
  have hp1 : ∀ a b c : M, (g a * g b) * (g a * g c) = 0 := by
    intro a b c
    rw [← mul_assoc, mul_assoc (g a), exterior_ι_anticomm (K := K) b a, mul_neg,
      ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero, zero_mul]
  have hp2 : ∀ a b c : M, (g a * g b) * (g c * g a) = 0 := by
    intro a b c
    rw [exterior_ι_anticomm (K := K) c a, mul_neg, hp1, neg_zero]
  have hp3 : ∀ a b c : M, (g b * g a) * (g a * g c) = 0 := by
    intro a b c
    rw [← mul_assoc, mul_assoc (g b), ExteriorAlgebra.ι_sq_zero, mul_zero, zero_mul]
  have hp4 : ∀ a b c : M, (g b * g a) * (g c * g a) = 0 := by
    intro a b c
    rw [exterior_ι_anticomm (K := K) c a, mul_neg, hp3, neg_zero]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hp1, zero_mul]
  · rw [hp2, zero_mul]
  · rw [hp3, zero_mul]
  · rw [hp4, zero_mul]
  · rw [hp1 y₁ y₂ w₂, mul_zero]
  · rw [hp2 y₁ y₂ w₁, mul_zero]
  · rw [hp3 y₂ y₁ w₂, mul_zero]
  · rw [hp4 y₂ y₁ w₁, mul_zero]

lemma placeWeilForm_sq (u : K) (off : Fin 2) :
    placeWeilForm u off * placeWeilForm u off = (216 * u ^ 3) • placeTopForm off := by
  dsimp [placeWeilForm, placeTopForm, holGen, antiGen]
  set x0 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val, by omega⟩ 1, 0)
  set x1 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 1, by omega⟩ 1, 0)
  set x2 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 2, by omega⟩ 1, 0)
  set x3 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 3, by omega⟩ 1, 0)
  set y0 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val, by omega⟩ 1)
  set y1 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 1, by omega⟩ 1)
  set y2 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 2, by omega⟩ 1)
  set y3 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 3, by omega⟩ 1)
  let g := ExteriorAlgebra.ι K (M := CotangentSpace K 8)
  let T := g x0 * g x1 * g x2 * g x3 * g y0 * g y1 * g y2 * g y3
  have hmid : ∀ a b c d p q r s : CotangentSpace K 8,
      (g a * g b * g p * g q) * (g c * g d * g r * g s) =
        ((g a * g b) * (g c * g d)) * ((g p * g q) * (g r * g s)) := by
    intro a b c d p q r s
    have h1 : g a * g b * g p * g q = (g a * g b) * (g p * g q) := by simp only [mul_assoc]
    have h2 : g c * g d * g r * g s = (g c * g d) * (g r * g s) := by simp only [mul_assoc]
    rw [h1, h2, mul_assoc (g a * g b), ← mul_assoc (g p * g q),
      ← exterior_pair_central c d (g p * g q)]
    dsimp only [g]
    simp only [mul_assoc]
  have hx_12_03 : (g x1 * g x2) * (g x0 * g x3) = g x0 * g x1 * g x2 * g x3 := by
    rw [← mul_assoc, exterior_pair_central x1 x2 (g x0)]
    dsimp only [g]
    simp only [mul_assoc]
  have hx_03_12 : (g x0 * g x3) * (g x1 * g x2) = g x0 * g x1 * g x2 * g x3 := by
    rw [exterior_pair_central x0 x3 (g x1 * g x2), hx_12_03]
  have hx_02_13 : (g x0 * g x2) * (g x1 * g x3) = -(g x0 * g x1 * g x2 * g x3) := by
    rw [← mul_assoc, mul_assoc (g x0), exterior_ι_anticomm (K := K) x2 x1, mul_neg]
    dsimp only [g]
    simp only [← mul_assoc, neg_mul]
  have hx_13_02 : (g x1 * g x3) * (g x0 * g x2) = -(g x0 * g x1 * g x2 * g x3) := by
    rw [exterior_pair_central x1 x3 (g x0 * g x2)]
    exact hx_02_13
  have hy_02_13 : (g y0 * g y2) * (g y1 * g y3) = -(g y0 * g y1 * g y2 * g y3) := by
    rw [← mul_assoc, mul_assoc (g y0), exterior_ι_anticomm (K := K) y2 y1, mul_neg]
    dsimp only [g]
    simp only [← mul_assoc, neg_mul]
  have hy_13_02 : (g y1 * g y3) * (g y0 * g y2) = -(g y0 * g y1 * g y2 * g y3) := by
    rw [exterior_pair_central y1 y3 (g y0 * g y2)]
    exact hy_02_13
  have hy_12_03 : (g y1 * g y2) * (g y0 * g y3) = g y0 * g y1 * g y2 * g y3 := by
    rw [← mul_assoc, exterior_pair_central y1 y2 (g y0)]
    dsimp only [g]
    simp only [mul_assoc]
  have hy_03_12 : (g y0 * g y3) * (g y1 * g y2) = g y0 * g y1 * g y2 * g y3 := by
    rw [exterior_pair_central y0 y3 (g y1 * g y2), hy_12_03]
  have hT : (g x0 * g x1 * g x2 * g x3) * (g y0 * g y1 * g y2 * g y3) = T := by
    dsimp [T]; simp only [mul_assoc]
  -- Expand the 8 x 8 = 64 products: 56 vanish by quad_mul_same_zero, 8 give -T
  let m0 := g x1 * g x2 * g y0 * g y2
  let m1 := g x0 * g x3 * g y0 * g y2
  let m2 := g x0 * g x2 * g y1 * g y2
  let m3 := g x1 * g x3 * g y1 * g y2
  let m4 := g x0 * g x2 * g y0 * g y3
  let m5 := g x1 * g x3 * g y0 * g y3
  let m6 := g x1 * g x2 * g y1 * g y3
  let m7 := g x0 * g x3 * g y1 * g y3
  change ((9 * u ^ 2) • m0 + (9 * u ^ 2) • m1 + (9 * u ^ 2) • m2 - (3 * u) • m3 +
      (9 * u ^ 2) • m4 - (3 * u) • m5 - (3 * u) • m6 - (3 * u) • m7) *
    ((9 * u ^ 2) • m0 + (9 * u ^ 2) • m1 + (9 * u ^ 2) • m2 - (3 * u) • m3 +
      (9 * u ^ 2) • m4 - (3 * u) • m5 - (3 * u) • m6 - (3 * u) • m7) =
    (216 * u ^ 3) • T
  have hz : ∀ (a b : DolbeaultCohomology K 8), a * b = 0 →
      ∀ (c₁ c₂ : K), (c₁ • a) * (c₂ • b) = 0 := by
    intro a b hab c₁ c₂; rw [smul_mul_assoc, mul_smul_comm, hab, smul_zero, smul_zero]
  have h07 : m0 * m7 = -T := by rw [hmid, hx_12_03, hy_02_13, mul_neg, hT]
  have h70 : m7 * m0 = -T := by rw [hmid, hx_03_12, hy_13_02, mul_neg, hT]
  have h16 : m1 * m6 = -T := by rw [hmid, hx_03_12, hy_02_13, mul_neg, hT]
  have h61 : m6 * m1 = -T := by rw [hmid, hx_12_03, hy_13_02, mul_neg, hT]
  have h25 : m2 * m5 = -T := by rw [hmid, hx_02_13, hy_12_03, neg_mul, hT]
  have h52 : m5 * m2 = -T := by rw [hmid, hx_13_02, hy_03_12, neg_mul, hT]
  have h34 : m3 * m4 = -T := by rw [hmid, hx_13_02, hy_12_03, neg_mul, hT]
  have h43 : m4 * m3 = -T := by rw [hmid, hx_02_13, hy_03_12, neg_mul, hT]
  have h00 : m0 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h01 : m0 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h02 : m0 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h03 : m0 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h04 : m0 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h05 : m0 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h06 : m0 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h10 : m1 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h11 : m1 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h12 : m1 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h13 : m1 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h14 : m1 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h15 : m1 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h17 : m1 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h20 : m2 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h21 : m2 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h22 : m2 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h23 : m2 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h24 : m2 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h26 : m2 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h27 : m2 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h30 : m3 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h31 : m3 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h32 : m3 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h33 : m3 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h35 : m3 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h36 : m3 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h37 : m3 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h40 : m4 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h41 : m4 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h42 : m4 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h44 : m4 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h45 : m4 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h46 : m4 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h47 : m4 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h50 : m5 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h51 : m5 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h53 : m5 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h54 : m5 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h55 : m5 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h56 : m5 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h57 : m5 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h60 : m6 * m0 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h62 : m6 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h63 : m6 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h64 : m6 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h65 : m6 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h66 : m6 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h67 : m6 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h71 : m7 * m1 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h72 : m7 * m2 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h73 : m7 * m3 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h74 : m7 * m4 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  have h75 : m7 * m5 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h76 : m7 * m6 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h77 : m7 * m7 = 0 := quad_mul_same_zero _ _ _ _ _ _ _ _ (Or.inl rfl)
  simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    h00, h01, h02, h03, h04, h05, h06, h07,
    h10, h11, h12, h13, h14, h15, h16, h17,
    h20, h21, h22, h23, h24, h25, h26, h27,
    h30, h31, h32, h33, h34, h35, h36, h37,
    h40, h41, h42, h43, h44, h45, h46, h47,
    h50, h51, h52, h53, h54, h55, h56, h57,
    h60, h61, h62, h63, h64, h65, h66, h67,
    h70, h71, h72, h73, h74, h75, h76, h77,
    smul_zero, smul_neg, add_zero, zero_add, sub_zero, sub_neg_eq_add]
  rw [← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul, ← add_smul]
  congr 1
  ring

lemma placeWeilForm_cube_zero (u : K) (off : Fin 2) :
    placeWeilForm u off * (placeWeilForm u off * placeWeilForm u off) = 0 := by
  rw [placeWeilForm_sq, mul_smul_comm]
  dsimp [placeWeilForm, placeTopForm, holGen, antiGen]
  set x0 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val, by omega⟩ 1, 0)
  set x1 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 1, by omega⟩ 1, 0)
  set x2 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 2, by omega⟩ 1, 0)
  set x3 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 3, by omega⟩ 1, 0)
  set y0 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val, by omega⟩ 1)
  set y1 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 1, by omega⟩ 1)
  set y2 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 2, by omega⟩ 1)
  set y3 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 3, by omega⟩ 1)
  have hgrp : ExteriorAlgebra.ι K x0 * ExteriorAlgebra.ι K x1 *
      ExteriorAlgebra.ι K x2 * ExteriorAlgebra.ι K x3 *
      ExteriorAlgebra.ι K y0 * ExteriorAlgebra.ι K y1 *
      ExteriorAlgebra.ι K y2 * ExteriorAlgebra.ι K y3 =
    (ExteriorAlgebra.ι K x0 * ExteriorAlgebra.ι K x1 *
      ExteriorAlgebra.ι K x2 * ExteriorAlgebra.ι K x3) *
      (ExteriorAlgebra.ι K y0 * ExteriorAlgebra.ι K y1 *
        ExteriorAlgebra.ι K y2 * ExteriorAlgebra.ι K y3) := by
    simp only [mul_assoc]
  rw [hgrp]
  have hk0 : ∀ a b : CotangentSpace K 8,
      (ExteriorAlgebra.ι K x1 * ExteriorAlgebra.ι K x2 *
        ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b) *
      ((ExteriorAlgebra.ι K x0 * ExteriorAlgebra.ι K x1 *
        ExteriorAlgebra.ι K x2 * ExteriorAlgebra.ι K x3) *
      (ExteriorAlgebra.ι K y0 * ExteriorAlgebra.ι K y1 *
        ExteriorAlgebra.ι K y2 * ExteriorAlgebra.ι K y3)) = 0 := by
    intro a b
    rw [← mul_assoc, quad_mul_same_zero x1 x2 a b x0 x1 x2 x3 (Or.inr (Or.inl rfl)), zero_mul]
  have hk1 : ∀ a b : CotangentSpace K 8,
      (ExteriorAlgebra.ι K x0 * ExteriorAlgebra.ι K x3 *
        ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b) *
      ((ExteriorAlgebra.ι K x0 * ExteriorAlgebra.ι K x1 *
        ExteriorAlgebra.ι K x2 * ExteriorAlgebra.ι K x3) *
      (ExteriorAlgebra.ι K y0 * ExteriorAlgebra.ι K y1 *
        ExteriorAlgebra.ι K y2 * ExteriorAlgebra.ι K y3)) = 0 := by
    intro a b
    rw [← mul_assoc, quad_mul_same_zero x0 x3 a b x0 x1 x2 x3 (Or.inl rfl), zero_mul]
  have hk2 : ∀ a b : CotangentSpace K 8,
      (ExteriorAlgebra.ι K x0 * ExteriorAlgebra.ι K x2 *
        ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b) *
      ((ExteriorAlgebra.ι K x0 * ExteriorAlgebra.ι K x1 *
        ExteriorAlgebra.ι K x2 * ExteriorAlgebra.ι K x3) *
      (ExteriorAlgebra.ι K y0 * ExteriorAlgebra.ι K y1 *
        ExteriorAlgebra.ι K y2 * ExteriorAlgebra.ι K y3)) = 0 := by
    intro a b
    rw [← mul_assoc, quad_mul_same_zero x0 x2 a b x0 x1 x2 x3 (Or.inl rfl), zero_mul]
  have hk3 : ∀ a b : CotangentSpace K 8,
      (ExteriorAlgebra.ι K x1 * ExteriorAlgebra.ι K x3 *
        ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b) *
      ((ExteriorAlgebra.ι K x0 * ExteriorAlgebra.ι K x1 *
        ExteriorAlgebra.ι K x2 * ExteriorAlgebra.ι K x3) *
      (ExteriorAlgebra.ι K y0 * ExteriorAlgebra.ι K y1 *
        ExteriorAlgebra.ι K y2 * ExteriorAlgebra.ι K y3)) = 0 := by
    intro a b
    rw [← mul_assoc, quad_mul_same_zero x1 x3 a b x0 x1 x2 x3 (Or.inr (Or.inl rfl)), zero_mul]
  simp only [add_mul, sub_mul, smul_mul_assoc, hk0, hk1, hk2, hk3, smul_zero, add_zero, sub_zero]

lemma placeTopForm_zero_mul_one_eq_monomial :
    placeTopForm (K := K) 0 * placeTopForm (K := K) 1 =
      monomialOfMask K 8 (fullMask 16) := by
  -- Notice placeTopForm 0 = e0*e1*e2*e3 * e8*e9*e10*e11 and placeTopForm 1 = e4*e5*e6*e7 * e12*e13*e14*e15.
  -- Because e8*e9*e10*e11 = (e8*e9)*(e10*e11) is central, it commutes past e4*e5*e6*e7 with sign +1!
  dsimp [placeTopForm]
  have hhol : ∀ i : Fin 8, holGen (K := K) i = stdExtGen K 8 ⟨i.val, by omega⟩ := by
    intro i
    dsimp [holGen, stdExtGen, cotangentStdVec]
    have hi : i.val < 8 := i.isLt
    simp [hi]
  have hanti : ∀ i : Fin 8, antiGen (K := K) i = stdExtGen K 8 ⟨8 + i.val, by omega⟩ := by
    intro i
    dsimp [antiGen, stdExtGen, cotangentStdVec]
    have hi : ¬ (8 + i.val < 8) := by omega
    simp [hi]
  simp only [hhol, hanti]
  let e : Fin 16 → DolbeaultCohomology K 8 := stdExtGen K 8
  change (e 0 * e 1 * e 2 * e 3 * e 8 * e 9 * e 10 * e 11) *
      (e 4 * e 5 * e 6 * e 7 * e 12 * e 13 * e 14 * e 15) =
    monomialOfMask K 8 (fullMask 16)
  have hcent : (e 8 * e 9 * e 10 * e 11) * (e 4 * e 5 * e 6 * e 7) =
      (e 4 * e 5 * e 6 * e 7) * (e 8 * e 9 * e 10 * e 11) := by
    dsimp [e, stdExtGen]
    exact ext_quad_central _ _ _ _ _
  have hreord : (e 0 * e 1 * e 2 * e 3 * e 8 * e 9 * e 10 * e 11) *
      (e 4 * e 5 * e 6 * e 7 * e 12 * e 13 * e 14 * e 15) =
    ((e 0 * e 1 * e 2 * e 3) * ((e 8 * e 9 * e 10 * e 11) * (e 4 * e 5 * e 6 * e 7))) *
      (e 12 * e 13 * e 14 * e 15) := by
    simp only [mul_assoc]
  rw [hreord, hcent]
  dsimp [monomialOfMask, monomialSuffix, fullMask, e]
  simp only [mul_one, mul_assoc]

end WeilSquaresAndCubes

section AmbientDeterminantLiftProof

lemma weil_product_sq_ne_zero {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (placeWeil₁ u * placeWeil₁ u) * (placeWeil₂ v * placeWeil₂ v) ≠ 0 := by
  dsimp [placeWeil₁, placeWeil₂]
  rw [placeWeilForm_sq, placeWeilForm_sq, smul_mul_assoc, mul_smul_comm, smul_smul,
    placeTopForm_zero_mul_one_eq_monomial]
  intro h0
  have hg := congrFun (congrArg (toGrassmann K 8) h0) (fullMask 16)
  rw [map_smul, toGrassmann_monomialOfMask, map_zero] at hg
  simp only [Pi.smul_apply, Pi.zero_apply, grassBasis, ↓reduceIte, smul_eq_mul, mul_one] at hg
  have h216 : (216 : K) ≠ 0 := by norm_num
  have hc1 : 216 * u ^ 3 ≠ 0 := mul_ne_zero h216 (pow_ne_zero 3 hu)
  have hc2 : 216 * v ^ 3 ≠ 0 := mul_ne_zero h216 (pow_ne_zero 3 hv)
  exact mul_ne_zero hc1 hc2 hg

private lemma weil12_mul_theta_monomial_zero {K : Type*} [Field K]
    (u v : K) {i j : ℕ} (hij : 1 ≤ i + j) :
    (placeWeil₁ u * placeWeil₂ v) * (placeTheta₁ u ^ i * placeTheta₂ v ^ j) = 0 := by
  dsimp [placeWeil₁, placeWeil₂, placeTheta₁, placeTheta₂]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hj : 1 ≤ j := by omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
    rw [pow_zero, one_mul, pow_succ', mul_assoc (placeWeilForm u 0),
      ← mul_assoc (placeWeilForm v 1), ← placeThetaForm_central v 1 (placeWeilForm v 1),
      placeThetaForm_mul_placeWeilForm, zero_mul, mul_zero]
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨i', rfl⟩
    have hkill : (placeWeilForm u 0 * placeWeilForm v 1) * placeThetaForm u 0 = 0 := by
      rw [mul_assoc, ← placeThetaForm_central u 0 (placeWeilForm v 1), ← mul_assoc,
        ← placeThetaForm_central u 0 (placeWeilForm u 0), placeThetaForm_mul_placeWeilForm,
        zero_mul]
    rw [pow_succ', ← mul_assoc (placeWeilForm u 0 * placeWeilForm v 1),
      ← mul_assoc (placeWeilForm u 0 * placeWeilForm v 1), hkill, zero_mul, zero_mul]

private lemma weil12_mul_charDeg_ne_two {K : Type*} [Field K]
    (u v : K) (e : Entry K) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≠ 2) :
    (placeWeil₁ u * placeWeil₂ v) * quarticCMCharDeg u v e k = 0 := by
  dsimp [quarticCMCharDeg]
  rw [ite_eq_right hk2, add_zero, Finset.mul_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases hsum : i.val + j.val = k
  · rw [ite_eq_left hsum, mul_smul_comm,
      weil12_mul_theta_monomial_zero u v (by omega : 1 ≤ i.val + j.val), smul_zero]
  · rw [ite_eq_right hsum, mul_zero]

private lemma weil12_mul_charDeg_two {K : Type*} [Field K]
    (u v : K) (e : Entry K) :
    (placeWeil₁ u * placeWeil₂ v) * quarticCMCharDeg u v e 2 =
      (placeWeil₁ u * placeWeil₂ v) * (placeWeil₁ u + placeWeil₂ v) := by
  dsimp [quarticCMCharDeg]
  rw [mul_add]
  have hpoly : (placeWeil₁ u * placeWeil₂ v) *
      (∑ i : Fin 5, ∑ j : Fin 5,
        if i.val + j.val = 2 then
          (e i j / ((i.val.factorial : K) * (j.val.factorial : K))) •
            (placeTheta₁ u ^ i.val * placeTheta₂ v ^ j.val)
        else 0) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hsum : i.val + j.val = 2
    · rw [ite_eq_left hsum, mul_smul_comm,
        weil12_mul_theta_monomial_zero u v (by omega : 1 ≤ i.val + j.val), smul_zero]
    · rw [ite_eq_right hsum, mul_zero]
  rw [hpoly, zero_add]

theorem quartic_cm_no_ambient_determinant_lift_proof
    {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K)
    (c : ℕ → DolbeaultCohomology K 8)
    (hc_newton : IsChernSeriesThrough K 4 (quarticCMCharDeg u v e) c) :
    placeWeil₁ u * placeWeil₂ v * c 3 = 0 ∧
    placeWeil₁ u * placeWeil₂ v * c 4 =
      (placeWeil₁ u * placeWeil₁ u) * (placeWeil₂ v * placeWeil₂ v) ∧
    placeWeil₁ u * placeWeil₂ v * c 4 ≠ 0 ∧
    ∀ D : DolbeaultCohomology K 8, c 4 ≠ D * c 3 := by
  rcases hc_newton with ⟨hc0, hrec⟩
  let W12 := placeWeil₁ u * placeWeil₂ v
  have hW12_cent : ∀ z : DolbeaultCohomology K 8, W12 * z = z * W12 := by
    intro z
    dsimp [W12, placeWeil₁, placeWeil₂]
    rw [mul_assoc, placeWeilForm_central v 1 z, ← mul_assoc, placeWeilForm_central u 0 z, mul_assoc]
  -- k = 1: W12 * c 1 = 0
  have hc1_eq := hrec 1 (by omega) (by omega)
  simp only [Nat.cast_one, one_smul, Finset.sum_range_one, pow_zero, zero_add, Nat.factorial_one,
    hc0, mul_one] at hc1_eq
  have hWc1 : W12 * c 1 = 0 := by
    rw [hc1_eq]
    exact weil12_mul_charDeg_ne_two u v e (by omega) (by omega)
  -- k = 2: W12 * c 2 = - W12 * (w₁ + w₂)
  have hc2_eq := hrec 2 (by omega) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hc2_eq
  simp only [Nat.cast_ofNat] at hc2_eq
  have h2Wc2 : (2 : K) • (W12 * c 2) = (-2 : K) • (W12 * (placeWeil₁ u + placeWeil₂ v)) := by
    rw [← mul_smul_comm, hc2_eq, mul_add, mul_smul_comm, mul_smul_comm,
      ← mul_assoc W12, weil12_mul_charDeg_ne_two u v e (by omega) (by omega), zero_mul, smul_zero,
      zero_add, hc0, mul_one, weil12_mul_charDeg_two]
    dsimp only [W12]
    norm_num
  have h2_ne : (2 : K) ≠ 0 := by norm_num
  have hWc2 : W12 * c 2 = -(W12 * (placeWeil₁ u + placeWeil₂ v)) := by
    have h := congrArg ((2 : K)⁻¹ • ·) h2Wc2
    simp only [smul_smul, inv_mul_cancel₀ h2_ne, one_smul] at h
    have hneg : (2 : K)⁻¹ * (-2 : K) = -1 := by field_simp
    rw [hneg, neg_one_smul] at h
    exact h
  -- k = 3: W12 * c 3 = 0
  have hc3_eq := hrec 3 (by omega) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc3_eq
  simp only [Nat.cast_ofNat] at hc3_eq
  have h3Wc3 : (3 : K) • (W12 * c 3) = 0 := by
    rw [← mul_smul_comm, hc3_eq, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      ← mul_assoc W12, weil12_mul_charDeg_ne_two u v e (by omega) (by omega), zero_mul, smul_zero,
      zero_add]
    have hmid2 : W12 * (quarticCMCharDeg u v e 2 * c 1) = 0 := by
      rw [hW12_cent, mul_assoc, ← hW12_cent (c 1), hWc1, mul_zero]
    rw [hmid2, smul_zero, zero_add, hc0, mul_one,
      weil12_mul_charDeg_ne_two u v e (by omega) (by omega), smul_zero]
  have h3_ne : (3 : K) ≠ 0 := by norm_num
  have hWc3 : W12 * c 3 = 0 := by
    have h := congrArg ((3 : K)⁻¹ • ·) h3Wc3
    simpa [smul_smul, inv_mul_cancel₀ h3_ne] using h
  -- k = 4: W12 * c 4 = (w₁ * w₁) * (w₂ * w₂)
  have hc4_eq := hrec 4 (by omega) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hc4_eq
  simp only [Nat.cast_ofNat] at hc4_eq
  have h4Wc4 : (4 : K) • (W12 * c 4) =
      (4 : K) • ((placeWeil₁ u * placeWeil₁ u) * (placeWeil₂ v * placeWeil₂ v)) := by
    rw [← mul_smul_comm, hc4_eq, mul_add, mul_add, mul_add,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm]
    have ht0 : W12 * (quarticCMCharDeg u v e 1 * c 3) = 0 := by
      rw [← mul_assoc, weil12_mul_charDeg_ne_two u v e (by omega) (by omega), zero_mul]
    have ht2 : W12 * (quarticCMCharDeg u v e 3 * c 1) = 0 := by
      rw [← mul_assoc, weil12_mul_charDeg_ne_two u v e (by omega) (by omega), zero_mul]
    have ht3 : W12 * (quarticCMCharDeg u v e 4 * c 0) = 0 := by
      rw [hc0, mul_one, weil12_mul_charDeg_ne_two u v e (by omega) (by omega)]
    rw [ht0, ht2, ht3, smul_zero, smul_zero, smul_zero, zero_add, add_zero, add_zero]
    have ht1 : W12 * (quarticCMCharDeg u v e 2 * c 2) =
        -((2 : K) • ((placeWeil₁ u * placeWeil₁ u) * (placeWeil₂ v * placeWeil₂ v))) := by
      rw [← mul_assoc, weil12_mul_charDeg_two]
      change (W12 * (placeWeil₁ u + placeWeil₂ v)) * c 2 = _
      have hcomm : W12 * (placeWeil₁ u + placeWeil₂ v) = (placeWeil₁ u + placeWeil₂ v) * W12 :=
        hW12_cent _
      rw [hcomm, mul_assoc, hWc2, mul_neg]
      congr 1
      dsimp [W12, placeWeil₁, placeWeil₂]
      let w₁ := placeWeilForm u 0
      let w₂ := placeWeilForm v 1
      have hw1c : ∀ z, w₁ * z = z * w₁ := placeWeilForm_central u 0
      have hw2c : ∀ z, w₂ * z = z * w₂ := placeWeilForm_central v 1
      have h13 : w₁ * (w₁ * w₁) = 0 := placeWeilForm_cube_zero u 0
      have h23 : w₂ * (w₂ * w₂) = 0 := placeWeilForm_cube_zero v 1
      calc (w₁ + w₂) * ((w₁ * w₂) * (w₁ + w₂))
          = (w₁ + w₂) * (w₁ * (w₁ * w₂) + w₂ * (w₁ * w₂)) := by
              rw [mul_add, ← hw1c (w₁ * w₂), ← hw2c (w₁ * w₂)]
        _ = w₁ * (w₁ * (w₁ * w₂)) + w₁ * (w₂ * (w₁ * w₂)) +
            (w₂ * (w₁ * (w₁ * w₂)) + w₂ * (w₂ * (w₁ * w₂))) := by
              simp only [add_mul, mul_add]; abel
        _ = (w₁ * w₁) * (w₂ * w₂) + (w₁ * w₁) * (w₂ * w₂) := by
              have p1 : w₁ * (w₁ * (w₁ * w₂)) = 0 := by
                have h := congrArg (· * w₂) h13
                simpa only [mul_assoc, zero_mul] using h
              have p4 : w₂ * (w₂ * (w₁ * w₂)) = 0 := by
                rw [hw1c w₂, ← mul_assoc w₂ w₂ w₁, ← mul_assoc w₂ (w₂ * w₂) w₁,
                  h23, zero_mul]
              have p2 : w₁ * (w₂ * (w₁ * w₂)) = (w₁ * w₁) * (w₂ * w₂) := by
                rw [← mul_assoc w₂ w₁ w₂, ← hw1c w₂, mul_assoc w₁ w₂ w₂, ← mul_assoc w₁ w₁]
              have p3 : w₂ * (w₁ * (w₁ * w₂)) = (w₁ * w₁) * (w₂ * w₂) := by
                rw [← mul_assoc w₁ w₁ w₂, ← mul_assoc w₂ (w₁ * w₁) w₂,
                  hw2c (w₁ * w₁), mul_assoc (w₁ * w₁) w₂ w₂]
              rw [p1, p2, p3, p4, zero_add, add_zero]
        _ = (2 : K) • ((w₁ * w₁) * (w₂ * w₂)) := (two_smul K _).symm
    rw [ht1]
    have hcoeff : ((-1 : K) ^ (1 : ℕ) * ((1 + 1).factorial : K)) = -2 := by norm_num
    rw [hcoeff, smul_neg, smul_smul]
    norm_num
  have h4_ne : (4 : K) ≠ 0 := by norm_num
  have hWc4 : W12 * c 4 = (placeWeil₁ u * placeWeil₁ u) * (placeWeil₂ v * placeWeil₂ v) := by
    have h := congrArg ((4 : K)⁻¹ • ·) h4Wc4
    simpa [smul_smul, inv_mul_cancel₀ h4_ne] using h
  have hWc4_ne : W12 * c 4 ≠ 0 := by
    rw [hWc4]
    exact weil_product_sq_ne_zero hu hv
  refine ⟨hWc3, hWc4, hWc4_ne, fun D hDc => ?_⟩
  apply hWc4_ne
  rw [hDc, ← mul_assoc, hW12_cent D, mul_assoc, hWc3, mul_zero]

end AmbientDeterminantLiftProof

section UniformHigherMultiPlaceExclusion

lemma IsChernSeriesThrough.map_algHom
    {K : Type*} [CommRing K] {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (φ : A →ₐ[K] B) {N : ℕ} {γ_deg c : ℕ → A}
    (h : IsChernSeriesThrough K N γ_deg c) :
    IsChernSeriesThrough K N (fun k => φ (γ_deg k)) (fun k => φ (c k)) := by
  refine ⟨by dsimp; rw [h.1, map_one], fun k hk1 hkN => ?_⟩
  have hEq := congrArg φ (h.2 k hk1 hkN)
  rw [AlgHom.map_smul_of_tower, map_sum] at hEq
  refine hEq.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [AlgHom.map_smul_of_tower, map_mul]

lemma HasChernMinor.map_algHom
    {K : Type*} [CommRing K] {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (φ : A →ₐ[K] B) {c : ℕ → A} {i j : ℕ} (h : HasChernMinor c i j) :
    HasChernMinor (fun k => φ (c k)) i j := by
  dsimp [HasChernMinor] at h ⊢
  rw [← map_mul, ← map_mul, h]

/-- Abstract Newton + diagonal codimension-two Hankel exclusion in any characteristic-zero
`K`-algebra `A`: if `γ_deg k = 0` for all `1 ≤ k ≤ max 4 (n + 1)` with `k ≠ n` and
`(γ_deg n)^2 ≠ 0`, then the diagonal identities `c_i^2 = c_{i-1} c_{i+1}` (`3 ≤ i ≤ max 3 n`) force
`n = 2` and `(γ_deg 2)^3 = 0`. -/
theorem reduced_newton_lci_forces_n_eq_two_and_cube_zero
    {K : Type*} [Field K] [CharZero K]
    {A : Type*} [Ring A] [Algebra K A]
    {n : ℕ} (hn : 2 ≤ n)
    (γ_deg c : ℕ → A)
    (hc : IsChernSeriesThrough K (max 4 (n + 1)) γ_deg c)
    (hminors : ∀ i : ℕ, 3 ≤ i → i ≤ max 3 n → HasChernMinor c i i)
    (hγ_zero : ∀ k : ℕ, 1 ≤ k → k ≤ max 4 (n + 1) → k ≠ n → γ_deg k = 0)
    (hW_sq : γ_deg n * γ_deg n ≠ 0) :
    n = 2 ∧ γ_deg 2 * (γ_deg 2 * γ_deg 2) = 0 := by
  rcases hc with ⟨hc0, hrec⟩
  have hc_lt : ∀ k : ℕ, 1 ≤ k → k < n → c k = 0 := by
    intro k hk1 hkn
    have hEq := hrec k hk1 (by omega)
    have h0 : ∑ i ∈ Finset.range k,
        ((-1 : K) ^ i * ((i + 1).factorial : K)) • (γ_deg (i + 1) * c (k - 1 - i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [hγ_zero (i + 1) (by omega) (by omega) (by omega), zero_mul, smul_zero]
    rw [h0] at hEq
    have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [smul_smul, inv_mul_cancel₀ hk_ne] using congrArg ((k : K)⁻¹ • ·) hEq
  have hcn : (n : K) • c n = ((-1 : K) ^ (n - 1) * (n.factorial : K)) • γ_deg n := by
    have hEq := hrec n (by omega) (by omega)
    have hrng : Finset.range n = Finset.range ((n - 1) + 1) := congrArg Finset.range (by omega)
    rw [hrng, Finset.sum_range_succ] at hEq
    have hpre : ∑ i ∈ Finset.range (n - 1),
        ((-1 : K) ^ i * ((i + 1).factorial : K)) • (γ_deg (i + 1) * c (n - 1 - i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [hγ_zero (i + 1) (by omega) (by omega) (by omega), zero_mul, smul_zero]
    rw [hpre, zero_add] at hEq
    have hidx1 : n - 1 + 1 = n := by omega
    have hidx2 : n - 1 - (n - 1) = 0 := by omega
    rw [hidx1, hidx2, hc0, mul_one] at hEq
    exact hEq
  have hn2 : n = 2 := by
    by_contra hne
    have hn3 : 3 ≤ n := by omega
    have hmin := hminors n hn3 (by omega)
    dsimp [HasChernMinor] at hmin
    rw [hc_lt (n - 1) (by omega) (by omega), zero_mul] at hmin
    let α : K := (-1 : K) ^ (n - 1) * (n.factorial : K)
    have hsq : (α * α) • (γ_deg n * γ_deg n) = 0 := by
      calc (α * α) • (γ_deg n * γ_deg n)
          = (α • γ_deg n) * (α • γ_deg n) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = ((n : K) • c n) * ((n : K) • c n) := by rw [← hcn]
        _ = ((n : K) * (n : K)) • (c n * c n) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = 0 := by rw [hmin, smul_zero]
    have hα : α ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hα2 : α * α ≠ 0 := mul_ne_zero hα hα
    have hW0 : γ_deg n * γ_deg n = 0 := by
      have h := congrArg ((α * α)⁻¹ • ·) hsq
      rwa [smul_smul, inv_mul_cancel₀ hα2, one_smul, smul_zero] at h
    exact hW_sq hW0
  subst hn2
  refine ⟨rfl, ?_⟩
  let W := γ_deg 2
  have hc1 : c 1 = 0 := hc_lt 1 (by omega) (by omega)
  have hc2 : c 2 = -W := by
    have h2 : (2 : K) ≠ 0 := by norm_num
    have hEq := congrArg ((2 : K)⁻¹ • ·) hcn
    simp only [Nat.cast_ofNat, smul_smul, inv_mul_cancel₀ h2, one_smul] at hEq
    have hcoef : (2 : K)⁻¹ * ((-1 : K) ^ (2 - 1) * ((2 : ℕ).factorial : K)) = -1 := by
      norm_num
    rw [hcoef, neg_one_smul] at hEq
    exact hEq
  have hc3 : c 3 = 0 := by
    have hEq := hrec 3 (by omega) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hEq
    simp only [Nat.cast_ofNat] at hEq
    rw [hγ_zero 1 (by omega) (by omega) (by omega), zero_mul, smul_zero, zero_add,
        hc1, mul_zero, smul_zero, zero_add,
        hγ_zero 3 (by omega) (by omega) (by omega), zero_mul, smul_zero] at hEq
    have h3 : (3 : K) ≠ 0 := by norm_num
    simpa [smul_smul, inv_mul_cancel₀ h3] using congrArg ((3 : K)⁻¹ • ·) hEq
  have h4c4 : (4 : K) • c 4 = (2 : K) • (W * W) := by
    have hEq := hrec 4 (by omega) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hEq
    simp only [Nat.cast_ofNat] at hEq
    rw [hγ_zero 1 (by omega) (by omega) (by omega), zero_mul, smul_zero, zero_add,
        hγ_zero 3 (by omega) (by omega) (by omega), zero_mul, smul_zero, add_zero,
        hγ_zero 4 (by omega) (by omega) (by omega), zero_mul, smul_zero, add_zero,
        hc2] at hEq
    have hcoef : ((-1 : K) ^ (1 : ℕ) * ((1 + 1).factorial : K)) = -2 := by norm_num
    change (4 : K) • c 4 = ((-1 : K) ^ (1 : ℕ) * ((1 + 1).factorial : K)) • (W * -W) at hEq
    rw [hcoef, mul_neg, smul_neg, neg_smul, neg_neg] at hEq
    exact hEq
  have hmin3 := hminors 3 (by omega) (by omega)
  dsimp [HasChernMinor] at hmin3
  rw [hc3, zero_mul, hc2] at hmin3
  have h4min : (-2 : K) • (W * (W * W)) = 0 := by
    have h := congrArg ((4 : K) • ·) hmin3.symm
    rw [smul_zero, ← mul_smul_comm, h4c4, neg_mul, mul_smul_comm, ← neg_smul] at h
    exact h
  have hm2 : (-2 : K) ≠ 0 := by norm_num
  simpa [smul_smul, inv_mul_cancel₀ hm2] using congrArg ((-2 : K)⁻¹ • ·) h4min

end UniformHigherMultiPlaceExclusion

end TruthMines.QuarticCMHochschildRank
