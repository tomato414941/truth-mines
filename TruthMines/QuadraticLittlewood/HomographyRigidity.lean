/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.QuadraticLittlewood.Foundations
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Exact `PGL₂(ℚ)` Rigidity and Reversed-Convergent Characterization on `Bad`

Establishes **Headline Theorem 1** on Section 4 and Question 2 of Boris Adamczewski and Yann
Bugeaud (*On the Littlewood conjecture in simultaneous Diophantine approximation*,
J. London Math. Soc. **73** (2006), 355–366):

1. **Orbit invariance of `Bad` (`IsRationalHomographyOf.isBadlyApproximable`)**: every invertible
   rational homography `β = (A α + B) / (C α + D)` (`A D - B C ≠ 0`) of `α ∈ Bad` belongs to `Bad`.
2. **Exact `ℚ`-linear independence criterion (`linearIndependent_homography_iff`)**: for
   non-quadratic `α`, `1, α, (A α + B) / (C α + D)` are `ℚ`-linearly independent iff `C ≠ 0`.
3. **All-or-nothing `PGL₂(ℚ)` rigidity and mirror-homography characterization
   (`homography_quadraticLittlewood_characterization`)**: for every non-quadratic `α ∈ Bad` with
   canonical fractional-part continued fraction `d = gaussD (α - ⌊α⌋)`, the following four
   statements are equivalent:
   - (i) *some* `ℚ`-linearly independent rational homography `β` of `α` satisfies
     `liminf_{q → ∞} q² · ‖q α‖ · ‖q β‖ < +∞`;
   - (ii) *every* invertible rational homography `β` of `α` satisfies
     `liminf_{q → ∞} q² · ‖q α‖ · ‖q β‖ < +∞`;
   - (iii) the reciprocal pair `(α, α⁻¹)` satisfies
     `liminf_{q → ∞} q² · ‖q α‖ · ‖q α⁻¹‖ < +∞`;
   - (iv) there exist an invertible rational homography `γ` of `α` and `K > 0` such that
     `|γ - q_{m-1} / q_m| ≤ K / q_m²` for infinitely many `m ∈ ℕ`.
4. **Palindromic prefix theorem (`palindromic_prefix_quadraticLittlewood_homography`)**, recovering
   and generalizing Theorem 6 of Adamczewski–Bugeaud (2006) across the entire `PGL₂(ℚ)` orbit.
-/

set_option autoImplicit false

namespace TruthMines.QuadraticLittlewood

open Filter Matrix TruthMines.LittlewoodConjecture TruthMines.ContinuedFractions

/-! ## Section 1: Invertible Rational Homographies (`PGL₂(ℚ)`) and `ℚ`-Linear Independence -/

/-- `β` lies in the invertible rational-homography (`PGL₂(ℚ)`) orbit of `α`:
`β = (A α + B) / (C α + D)` for some `A, B, C, D : ℚ` with `A * D - B * C ≠ 0` and
`C α + D ≠ 0`. -/
def IsRationalHomographyOf (α β : ℝ) : Prop :=
  ∃ A B C D : ℚ, A * D - B * C ≠ 0 ∧ (C : ℝ) * α + (D : ℝ) ≠ 0 ∧
    β = ((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ))

theorem homography_denom_ne_zero {α : ℝ} (hα : Irrational α) {A B C D : ℚ}
    (hdet : A * D - B * C ≠ 0) : (C : ℝ) * α + (D : ℝ) ≠ 0 := by
  intro hzero
  by_cases hC : C = 0
  · have hD : D = 0 := by simpa [hC] using hzero
    exact hdet (by simp [hC, hD])
  · apply hα
    refine ⟨-D / C, ?_⟩
    have hCr : (C : ℝ) ≠ 0 := by exact_mod_cast hC
    push_cast
    rw [div_eq_iff hCr]
    linarith

/-- Clearing denominators represents any rational homography by integer coefficients
`A, B, C, D : ℤ` with `A * D - B * C ≠ 0`. -/
theorem IsRationalHomographyOf.exists_int_coeffs {α β : ℝ} (h : IsRationalHomographyOf α β) :
    ∃ A B C D : ℤ, A * D - B * C ≠ 0 ∧ (C : ℝ) * α + (D : ℝ) ≠ 0 ∧
      β = ((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ)) := by
  rcases h with ⟨A, B, C, D, hdet, hden, hβ⟩
  let L : ℕ := A.den * B.den * C.den * D.den
  have hL_pos : 0 < L :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos A.den_pos B.den_pos) C.den_pos) D.den_pos
  let Az : ℤ := A.num * (B.den : ℤ) * (C.den : ℤ) * (D.den : ℤ)
  let Bz : ℤ := B.num * (A.den : ℤ) * (C.den : ℤ) * (D.den : ℤ)
  let Cz : ℤ := C.num * (A.den : ℤ) * (B.den : ℤ) * (D.den : ℤ)
  let Dz : ℤ := D.num * (A.den : ℤ) * (B.den : ℤ) * (C.den : ℤ)
  have hAr : (Az : ℝ) = (L : ℝ) * (A : ℝ) := by
    dsimp [Az, L]; push_cast
    have := A.den_ne_zero
    rw [Rat.cast_def]; field_simp
  have hBr : (Bz : ℝ) = (L : ℝ) * (B : ℝ) := by
    dsimp [Bz, L]; push_cast
    have := B.den_ne_zero
    rw [Rat.cast_def]; field_simp
  have hCr : (Cz : ℝ) = (L : ℝ) * (C : ℝ) := by
    dsimp [Cz, L]; push_cast
    have := C.den_ne_zero
    rw [Rat.cast_def]; field_simp
  have hDr : (Dz : ℝ) = (L : ℝ) * (D : ℝ) := by
    dsimp [Dz, L]; push_cast
    have := D.den_ne_zero
    rw [Rat.cast_def]; field_simp
  have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  refine ⟨Az, Bz, Cz, Dz, ?_, ?_, ?_⟩
  · intro hzero
    have hzr : ((Az * Dz - Bz * Cz : ℤ) : ℝ) = 0 := by exact_mod_cast hzero
    push_cast at hzr
    rw [hAr, hBr, hCr, hDr] at hzr
    have hfac : (L : ℝ) ^ 2 * ((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ)) = 0 := by linarith
    have hrat : (A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hLr)
    exact hdet (by exact_mod_cast hrat)
  · rw [hCr, hDr, show (L : ℝ) * (C : ℝ) * α + (L : ℝ) * (D : ℝ) =
      (L : ℝ) * ((C : ℝ) * α + (D : ℝ)) by ring]
    exact mul_ne_zero hLr hden
  · rw [hAr, hBr, hCr, hDr,
      show (L : ℝ) * (A : ℝ) * α + (L : ℝ) * (B : ℝ) =
        (L : ℝ) * ((A : ℝ) * α + (B : ℝ)) by ring,
      show (L : ℝ) * (C : ℝ) * α + (L : ℝ) * (D : ℝ) =
        (L : ℝ) * ((C : ℝ) * α + (D : ℝ)) by ring,
      mul_div_mul_left _ _ hLr]
    exact hβ

theorem IsRationalHomographyOf.of_int_coeffs {α β : ℝ} {A B C D : ℤ}
    (hdet : A * D - B * C ≠ 0) (hden : (C : ℝ) * α + (D : ℝ) ≠ 0)
    (hβ : β = ((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ))) :
    IsRationalHomographyOf α β :=
  ⟨(A : ℚ), (B : ℚ), (C : ℚ), (D : ℚ), by exact_mod_cast hdet, by simpa using hden, by simpa using hβ⟩

theorem IsRationalHomographyOf.refl (α : ℝ) : IsRationalHomographyOf α α :=
  ⟨1, 0, 0, 1, by norm_num, by norm_num, by simp⟩

theorem IsRationalHomographyOf.inv {α : ℝ} (hα : α ≠ 0) : IsRationalHomographyOf α α⁻¹ :=
  ⟨0, 1, 1, 0, by norm_num, by simpa using hα, by simp [one_div]⟩

theorem IsRationalHomographyOf.sub_int (α : ℝ) (k : ℤ) :
    IsRationalHomographyOf α (α - (k : ℝ)) :=
  ⟨1, -(k : ℚ), 0, 1, by norm_num, by norm_num, by push_cast; ring⟩

theorem IsRationalHomographyOf.add_int (α : ℝ) (k : ℤ) :
    IsRationalHomographyOf α (α + (k : ℝ)) :=
  ⟨1, (k : ℚ), 0, 1, by norm_num, by norm_num, by push_cast; ring⟩

theorem IsRationalHomographyOf.symm {α β : ℝ} (h : IsRationalHomographyOf α β) :
    IsRationalHomographyOf β α := by
  rcases h with ⟨A, B, C, D, hdet, hden, hβ⟩
  have hid2 : ((-C : ℚ) : ℝ) * β + (A : ℝ) =
      ((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ)) / ((C : ℝ) * α + (D : ℝ)) := by
    rw [hβ, Rat.cast_neg, eq_div_iff hden]
    calc
      (-(C : ℝ) * (((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ))) + (A : ℝ)) *
          ((C : ℝ) * α + (D : ℝ))
          = -(C : ℝ) * (((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ)) *
              ((C : ℝ) * α + (D : ℝ))) + (A : ℝ) * ((C : ℝ) * α + (D : ℝ)) := by ring
      _ = -(C : ℝ) * ((A : ℝ) * α + (B : ℝ)) + (A : ℝ) * ((C : ℝ) * α + (D : ℝ)) := by
            rw [div_mul_cancel₀ _ hden]
      _ = (A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ) := by ring
  have hden2 : ((-C : ℚ) : ℝ) * β + (A : ℝ) ≠ 0 := by
    rw [hid2]
    exact div_ne_zero (by exact_mod_cast hdet) hden
  refine ⟨D, -B, -C, A, ?_, hden2, ?_⟩
  · intro hz; apply hdet; linarith
  · have hid1 : (D : ℝ) * β + ((-B : ℚ) : ℝ) =
        (α * ((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ))) / ((C : ℝ) * α + (D : ℝ)) := by
      rw [hβ, Rat.cast_neg, eq_div_iff hden]
      calc
        ((D : ℝ) * (((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ))) + -(B : ℝ)) *
            ((C : ℝ) * α + (D : ℝ))
            = (D : ℝ) * (((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ)) *
                ((C : ℝ) * α + (D : ℝ))) - (B : ℝ) * ((C : ℝ) * α + (D : ℝ)) := by ring
        _ = (D : ℝ) * ((A : ℝ) * α + (B : ℝ)) - (B : ℝ) * ((C : ℝ) * α + (D : ℝ)) := by
              rw [div_mul_cancel₀ _ hden]
        _ = α * ((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ)) := by ring
    have hid1' : (D : ℝ) * β + ((-B : ℚ) : ℝ) =
        α * (((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ)) / ((C : ℝ) * α + (D : ℝ))) := by
      rw [hid1, mul_div_assoc]
    have hne : ((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ)) / ((C : ℝ) * α + (D : ℝ)) ≠ 0 :=
      div_ne_zero (by exact_mod_cast hdet) hden
    rw [hid1', hid2, mul_div_cancel_right₀ α hne]

theorem IsRationalHomographyOf.trans {α β γ : ℝ}
    (h₁ : IsRationalHomographyOf α β) (h₂ : IsRationalHomographyOf β γ) :
    IsRationalHomographyOf α γ := by
  rcases h₁ with ⟨A₁, B₁, C₁, D₁, hdet₁, hden₁, hβ⟩
  rcases h₂ with ⟨A₂, B₂, C₂, D₂, hdet₂, hden₂, hγ⟩
  have hid_den : ((C₂ * A₁ + D₂ * C₁ : ℚ) : ℝ) * α + ((C₂ * B₁ + D₂ * D₁ : ℚ) : ℝ) =
      ((C₂ : ℝ) * β + (D₂ : ℝ)) * ((C₁ : ℝ) * α + (D₁ : ℝ)) := by
    rw [hβ]; push_cast
    calc
      ((C₂ : ℝ) * (A₁ : ℝ) + (D₂ : ℝ) * (C₁ : ℝ)) * α + ((C₂ : ℝ) * (B₁ : ℝ) + (D₂ : ℝ) * (D₁ : ℝ))
          = (C₂ : ℝ) * ((A₁ : ℝ) * α + (B₁ : ℝ)) + (D₂ : ℝ) * ((C₁ : ℝ) * α + (D₁ : ℝ)) := by ring
      _ = (C₂ : ℝ) * (((A₁ : ℝ) * α + (B₁ : ℝ)) / ((C₁ : ℝ) * α + (D₁ : ℝ)) *
            ((C₁ : ℝ) * α + (D₁ : ℝ))) + (D₂ : ℝ) * ((C₁ : ℝ) * α + (D₁ : ℝ)) := by
            rw [div_mul_cancel₀ _ hden₁]
      _ = ((C₂ : ℝ) * (((A₁ : ℝ) * α + (B₁ : ℝ)) / ((C₁ : ℝ) * α + (D₁ : ℝ))) + (D₂ : ℝ)) *
            ((C₁ : ℝ) * α + (D₁ : ℝ)) := by ring
  have hid_num : ((A₂ * A₁ + B₂ * C₁ : ℚ) : ℝ) * α + ((A₂ * B₁ + B₂ * D₁ : ℚ) : ℝ) =
      ((A₂ : ℝ) * β + (B₂ : ℝ)) * ((C₁ : ℝ) * α + (D₁ : ℝ)) := by
    rw [hβ]; push_cast
    calc
      ((A₂ : ℝ) * (A₁ : ℝ) + (B₂ : ℝ) * (C₁ : ℝ)) * α + ((A₂ : ℝ) * (B₁ : ℝ) + (B₂ : ℝ) * (D₁ : ℝ))
          = (A₂ : ℝ) * ((A₁ : ℝ) * α + (B₁ : ℝ)) + (B₂ : ℝ) * ((C₁ : ℝ) * α + (D₁ : ℝ)) := by ring
      _ = (A₂ : ℝ) * (((A₁ : ℝ) * α + (B₁ : ℝ)) / ((C₁ : ℝ) * α + (D₁ : ℝ)) *
            ((C₁ : ℝ) * α + (D₁ : ℝ))) + (B₂ : ℝ) * ((C₁ : ℝ) * α + (D₁ : ℝ)) := by
            rw [div_mul_cancel₀ _ hden₁]
      _ = ((A₂ : ℝ) * (((A₁ : ℝ) * α + (B₁ : ℝ)) / ((C₁ : ℝ) * α + (D₁ : ℝ))) + (B₂ : ℝ)) *
            ((C₁ : ℝ) * α + (D₁ : ℝ)) := by ring
  refine ⟨A₂ * A₁ + B₂ * C₁, A₂ * B₁ + B₂ * D₁,
    C₂ * A₁ + D₂ * C₁, C₂ * B₁ + D₂ * D₁, ?_, ?_, ?_⟩
  · have hmul : (A₂ * A₁ + B₂ * C₁) * (C₂ * B₁ + D₂ * D₁) -
        (A₂ * B₁ + B₂ * D₁) * (C₂ * A₁ + D₂ * C₁) =
        (A₂ * D₂ - B₂ * C₂) * (A₁ * D₁ - B₁ * C₁) := by ring
    rw [hmul]
    exact mul_ne_zero hdet₂ hdet₁
  · rw [hid_den]
    exact mul_ne_zero hden₂ hden₁
  · rw [hid_num, hid_den, mul_div_mul_right _ _ hden₁, hγ]

theorem IsRationalHomographyOf.irrational {α β : ℝ} (hα : Irrational α)
    (h : IsRationalHomographyOf α β) : Irrational β := by
  rintro ⟨q, hq⟩
  rcases h.symm with ⟨A, B, C, D, _, hden, hα_eq⟩
  rw [← hq] at hα_eq hden
  apply hα
  refine ⟨(A * q + B) / (C * q + D), ?_⟩
  push_cast
  exact hα_eq.symm

theorem nonquadratic_add_int_iff (α : ℝ) (k : ℤ) :
    Nonquadratic (α + (k : ℝ)) ↔ Nonquadratic α := by
  have hstep : ∀ (x : ℝ) (m : ℤ), Nonquadratic x → Nonquadratic (x + (m : ℝ)) := by
    intro x m hx a b c hpoly
    have hrew : ((a + b * (m : ℚ) + c * (m : ℚ) ^ 2 : ℚ) : ℝ) +
        ((b + 2 * c * (m : ℚ) : ℚ) : ℝ) * x + (c : ℝ) * x ^ 2 = 0 := by
      push_cast; linear_combination hpoly
    rcases hx _ _ _ hrew with ⟨h1, h2, h3⟩
    have hb : b = 0 := by rw [h3] at h2; simpa using h2
    have ha : a = 0 := by rw [h3, hb] at h1; simpa using h1
    exact ⟨ha, hb, h3⟩
  refine ⟨fun h => ?_, fun h => hstep α k h⟩
  have := hstep (α + (k : ℝ)) (-k) h
  simpa [add_assoc] using this

theorem nonquadratic_sub_int_iff (α : ℝ) (k : ℤ) :
    Nonquadratic (α - (k : ℝ)) ↔ Nonquadratic α := by
  simpa [sub_eq_add_neg, Int.cast_neg] using nonquadratic_add_int_iff α (-k)

/-- **Orbit Invariance of `Bad` under `PGL₂(ℚ)`**:
Every invertible rational homography of a badly approximable number is badly approximable. -/
theorem IsRationalHomographyOf.isBadlyApproximable {α β : ℝ}
    (hα : IsBadlyApproximable α) (h : IsRationalHomographyOf α β) :
    IsBadlyApproximable β := by
  rcases h.exists_int_coeffs with ⟨A, B, C, D, hdet, hden, hβ⟩
  rcases hα with ⟨c₀, hc₀, hbound⟩
  let denAbs : ℝ := |(C : ℝ) * α + (D : ℝ)|
  have hden_pos : 0 < denAbs := abs_pos.mpr hden
  let Δ : ℤ := A * D - B * C
  have hΔ_pos : (0 : ℝ) < |(Δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hdet)
  let M₁ : ℝ := |(Δ : ℝ)| / denAbs + |(C : ℝ)| + 1
  have hM₁_pos : 0 < M₁ := by positivity
  let c₁ : ℝ := min (1 / denAbs) (c₀ / (M₁ * denAbs))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  refine ⟨c₁, hc₁_pos, fun q hq => ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans_le hq1
  set r : ℤ := round ((q : ℝ) * β)
  set δ : ℝ := (q : ℝ) * β - (r : ℝ)
  have hδ_eq : nearestIntDist ((q : ℝ) * β) = |δ| := rfl
  have hδ_half : |δ| ≤ 1 / 2 := nearestIntDist_le_half ((q : ℝ) * β)
  set Q' : ℤ := A * (q : ℤ) - C * r
  set P' : ℤ := D * r - B * (q : ℤ)
  have hrel : (C : ℝ) * α * β + (D : ℝ) * β = (A : ℝ) * α + (B : ℝ) := by
    have := (eq_div_iff hden).mp hβ
    linarith
  have hid1 : (Q' : ℝ) * α - (P' : ℝ) = δ * ((C : ℝ) * α + (D : ℝ)) := by
    dsimp [Q', P', δ]
    push_cast
    linear_combination -(q : ℝ) * hrel
  have hid2 : D * Q' + C * P' = Δ * (q : ℤ) := by
    dsimp [Q', P', Δ]; ring
  rw [hδ_eq]
  by_cases hQ0 : Q' = 0
  · have hCP : C * P' = Δ * (q : ℤ) := by
      have := hid2; rw [hQ0] at this; linarith
    have hP_ne : P' ≠ 0 := by
      intro hP0
      rw [hP0, mul_zero] at hCP
      exact mul_ne_zero hdet (by omega : (q : ℤ) ≠ 0) hCP.symm
    have hP1 : (1 : ℝ) ≤ |(P' : ℝ)| := by
      have : (1 : ℤ) ≤ |P'| := Int.one_le_abs hP_ne
      rw [← Int.cast_abs]; exact_mod_cast this
    have habs1 : |(P' : ℝ)| = |δ| * denAbs := by
      have h1 := congrArg abs hid1
      simp only [hQ0, Int.cast_zero, zero_mul, zero_sub, abs_neg, abs_mul] at h1
      exact h1
    have hδ_lb : 1 / denAbs ≤ (q : ℝ) * |δ| := by
      rw [div_le_iff₀ hden_pos]
      calc
        1 ≤ |(P' : ℝ)| := hP1
        _ = |δ| * denAbs := habs1
        _ ≤ (q : ℝ) * (|δ| * denAbs) := le_mul_of_one_le_left (by positivity) hq1
        _ = ((q : ℝ) * |δ|) * denAbs := by ring
    exact (min_le_left _ _).trans hδ_lb
  · let q₁ : ℕ := Q'.natAbs
    have hq₁_pos : 1 ≤ q₁ := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hQ0)
    have hq₁_abs : (q₁ : ℝ) = |(Q' : ℝ)| := by
      dsimp [q₁]; rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    have hQ'_expr : (Q' : ℝ) = (q : ℝ) * ((Δ : ℝ) / ((C : ℝ) * α + (D : ℝ))) + (C : ℝ) * δ := by
      have hr_eq : (r : ℝ) = (q : ℝ) * β - δ := by dsimp [δ]; ring
      dsimp [Q', Δ]
      push_cast
      rw [hr_eq, hβ]
      field_simp [hden]
      ring
    have hq₁_le : (q₁ : ℝ) ≤ M₁ * (q : ℝ) := by
      rw [hq₁_abs, hQ'_expr]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hq_pos, abs_div, abs_mul]
      have hCδ : |(C : ℝ)| * |δ| ≤ |(C : ℝ)| * (q : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        linarith
      dsimp [M₁, denAbs]
      nlinarith
    have hdist_q₁ : nearestIntDist ((q₁ : ℝ) * α) ≤ |δ| * denAbs := by
      have hsign : nearestIntDist ((q₁ : ℝ) * α) = nearestIntDist ((Q' : ℝ) * α) := by
        rcases le_or_gt 0 Q' with hnn | hneg
        · have hcast : (q₁ : ℝ) = (Q' : ℝ) := by
            rw [hq₁_abs, abs_of_nonneg (by exact_mod_cast hnn)]
          rw [hcast]
        · have hcast : (q₁ : ℝ) = -(Q' : ℝ) := by
            rw [hq₁_abs, abs_of_neg (by exact_mod_cast hneg)]
          rw [hcast, neg_mul, nearestIntDist_neg]
      rw [hsign]
      calc
        nearestIntDist ((Q' : ℝ) * α) ≤ |(Q' : ℝ) * α - (P' : ℝ)| :=
          nearestIntDist_le_abs_sub_int _ P'
        _ = |δ * ((C : ℝ) * α + (D : ℝ))| := by rw [hid1]
        _ = |δ| * denAbs := abs_mul _ _
    have hc₀_le : c₀ ≤ (M₁ * (q : ℝ)) * (|δ| * denAbs) := by
      calc
        c₀ ≤ (q₁ : ℝ) * nearestIntDist ((q₁ : ℝ) * α) := hbound q₁ hq₁_pos
        _ ≤ (M₁ * (q : ℝ)) * (|δ| * denAbs) :=
              mul_le_mul hq₁_le hdist_q₁ (nearestIntDist_nonneg _) (by positivity)
    have hδ_lb : c₀ / (M₁ * denAbs) ≤ (q : ℝ) * |δ| := by
      rw [div_le_iff₀ (mul_pos hM₁_pos hden_pos)]
      have hcomm : (M₁ * (q : ℝ)) * (|δ| * denAbs) = ((q : ℝ) * |δ|) * (M₁ * denAbs) := by ring
      linarith
    exact (min_le_right _ _).trans hδ_lb

/-- **Exact `ℚ`-Linear Independence Criterion on `PGL₂(ℚ)`**:
For non-quadratic `α` and `β = (A α + B) / (C α + D)` (`A D - B C ≠ 0`),
`1, α, β` are `ℚ`-linearly independent if and only if `C ≠ 0`. -/
theorem linearIndependent_homography_iff {α : ℝ} (hα : Nonquadratic α)
    {A B C D : ℚ} (hdet : A * D - B * C ≠ 0) :
    LinearIndependent ℚ (![1, α, ((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ))] : Fin 3 → ℝ) ↔
      C ≠ 0 := by
  have hirr : Irrational α := by
    rintro ⟨r, rfl⟩
    obtain ⟨_, hb, _⟩ := hα (-r) 1 0 (by push_cast; ring)
    exact one_ne_zero hb
  have hden : (C : ℝ) * α + (D : ℝ) ≠ 0 := homography_denom_ne_zero hirr hdet
  set β : ℝ := ((A : ℝ) * α + (B : ℝ)) / ((C : ℝ) * α + (D : ℝ))
  have hv0 : (![1, α, β] : Fin 3 → ℝ) 0 = 1 := rfl
  have hv1 : (![1, α, β] : Fin 3 → ℝ) 1 = α := rfl
  have hv2 : (![1, α, β] : Fin 3 → ℝ) 2 = β := rfl
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli hC0
    have hD_ne : D ≠ 0 := by
      intro hD0; exact hdet (by simp [hC0, hD0])
    let g : Fin 3 → ℚ := ![B / D, A / D, -1]
    have hg0 : g 0 = B / D := rfl
    have hg1 : g 1 = A / D := rfl
    have hg2 : g 2 = -1 := rfl
    have hsum : ∑ i : Fin 3, g i • (![1, α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three, hv0, hv1, hv2, hg0, hg1, hg2]
      simp only [Rat.smul_def, β, hC0, Rat.cast_zero, zero_mul, zero_add]
      have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD_ne
      push_cast
      field_simp [hDr]
      ring
    have hbad := hli g hsum 2
    rw [hg2] at hbad
    norm_num at hbad
  · intro hC g hsum
    rw [Fin.sum_univ_three, hv0, hv1, hv2] at hsum
    simp only [Rat.smul_def] at hsum
    have hmul : (((g 0 * D + g 2 * B : ℚ) : ℝ) +
        ((g 0 * C + g 1 * D + g 2 * A : ℚ) : ℝ) * α +
        ((g 1 * C : ℚ) : ℝ) * α ^ 2) = 0 := by
      have h1 : ((g 0 : ℝ) * 1 + (g 1 : ℝ) * α + (g 2 : ℝ) * β) * ((C : ℝ) * α + (D : ℝ)) = 0 := by
        rw [hsum, zero_mul]
      have hβ_mul : β * ((C : ℝ) * α + (D : ℝ)) = (A : ℝ) * α + (B : ℝ) :=
        div_mul_cancel₀ _ hden
      have h2 : ((g 0 : ℝ) * 1 + (g 1 : ℝ) * α + (g 2 : ℝ) * β) * ((C : ℝ) * α + (D : ℝ)) =
          ((g 0 : ℝ) + (g 1 : ℝ) * α) * ((C : ℝ) * α + (D : ℝ)) +
            (g 2 : ℝ) * (β * ((C : ℝ) * α + (D : ℝ))) := by ring
      rw [h2, hβ_mul] at h1
      push_cast
      linarith
    rcases hα _ _ _ hmul with ⟨h0, h1, h2⟩
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h2).resolve_right hC
    rw [hg1, zero_mul, add_zero] at h1
    have hg2 : g 2 = 0 := by
      have hlin : (A * D - B * C) * g 2 = D * (g 0 * C + g 2 * A) - C * (g 0 * D + g 2 * B) := by
        ring
      have hzero : (A * D - B * C) * g 2 = 0 := by rw [hlin, h0, h1]; ring
      exact (mul_eq_zero.mp hzero).resolve_left hdet
    have hg0 : g 0 = 0 := by
      have hlin : (A * D - B * C) * g 0 = A * (g 0 * D + g 2 * B) - B * (g 0 * C + g 2 * A) := by
        ring
      have hzero : (A * D - B * C) * g 0 = 0 := by rw [hlin, h0, h1]; ring
      exact (mul_eq_zero.mp hzero).resolve_left hdet
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2

/-! ## Section 2: Finite Pigeonhole Helper and `(iv) → (ii)` Construction -/

private theorem frequently_or_imp_nat {P Q : ℕ → Prop} (h : ∃ᶠ m : ℕ in atTop, P m ∨ Q m) :
    (∃ᶠ m : ℕ in atTop, P m) ∨ (∃ᶠ m : ℕ in atTop, Q m) := by
  by_cases hP : ∃ᶠ m : ℕ in atTop, P m
  · exact Or.inl hP
  · right
    rw [Filter.frequently_atTop] at h hP ⊢
    push Not at hP
    rcases hP with ⟨N₀, hN₀⟩
    intro N
    rcases h (max N N₀) with ⟨m, hm, hPQ⟩
    refine ⟨m, (le_max_left N N₀).trans hm, ?_⟩
    exact hPQ.resolve_left (hN₀ m ((le_max_right N N₀).trans hm))

private theorem frequently_exists_mem_finset {β : Type*} {s : Finset β}
    {P : β → ℕ → Prop} (h : ∃ᶠ m : ℕ in atTop, ∃ b ∈ s, P b m) :
    ∃ b ∈ s, ∃ᶠ m : ℕ in atTop, P b m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    rcases (Filter.frequently_atTop.mp h 0) with ⟨_, _, _, hb, _⟩
    simp at hb
  | insert b₀ s' _ ih =>
    have hsplit : ∃ᶠ m : ℕ in atTop, P b₀ m ∨ ∃ b ∈ s', P b m := by
      refine h.mono fun m hm => ?_
      rcases hm with ⟨b, hb, hP⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs'
      · exact Or.inl hP
      · exact Or.inr ⟨b, hbs', hP⟩
    rcases frequently_or_imp_nat hsplit with hb₀ | hs'
    · exact ⟨b₀, Finset.mem_insert_self b₀ s', hb₀⟩
    · rcases ih hs' with ⟨b, hb, hfreq⟩
      exact ⟨b, Finset.mem_insert_of_mem hb, hfreq⟩

/-- Direction `(iv) → (ii)`: if some invertible rational homography `γ` of `α` is approximated
within `K / q_m²` by the reversed-convergent ratios `q_{m-1} / q_m` infinitely often, then *every*
invertible rational homography `β` of `α` satisfies `QuadraticLittlewoodBounded α β`. -/
theorem quadraticLittlewoodBounded_of_mirror_homography {α : ℝ}
    (hα : IsBadlyApproximable α) {γ : ℝ} (hγ : IsRationalHomographyOf α γ)
    {K : ℝ} (hK : 0 < K)
    (hfreq : ∃ᶠ m : ℕ in atTop,
      |γ - (word (gaussD (α - (⌊α⌋ : ℝ))) 0 m 0 1 : ℝ) /
        (word (gaussD (α - (⌊α⌋ : ℝ))) 0 m 0 0 : ℝ)| ≤
        K / ((word (gaussD (α - (⌊α⌋ : ℝ))) 0 m 0 0 : ℝ) ^ 2))
    {β : ℝ} (hβ : IsRationalHomographyOf α β) :
    QuadraticLittlewoodBounded α β := by
  set x₀ : ℝ := α - (⌊α⌋ : ℝ)
  set d : ℕ → ℤ := gaussD x₀
  rcases alphabet_gaussD_of_isBadlyApproximable hα with ⟨b, hdb, hx₀_val⟩
  rcases hdb.exists_expansion with ⟨x, hx⟩
  have hx0_eq : x 0 = x₀ := (hx.value_eq hdb).symm.trans hx₀_val.symm
  have hγβ : IsRationalHomographyOf γ β := hγ.symm.trans hβ
  rcases hγβ.exists_int_coeffs with ⟨U, V, W, Z, hdet, hden, hβ_eq⟩
  let Dγ : ℝ := |(W : ℝ) * γ + (Z : ℝ)|
  have hDγ_pos : 0 < Dγ := abs_pos.mpr hden
  let η : ℝ := Dγ / 2
  have hη_pos : 0 < η := half_pos hDγ_pos
  let Θ : ℝ := Dγ + Dγ / 2
  have hΘ_pos : 0 < Θ := by positivity
  let Δ : ℤ := U * Z - V * W
  let C_bound : ℝ := Θ ^ 2 * (|(W : ℝ)| + |(Z : ℝ)|) * (|(Δ : ℝ)| * K / Dγ)
  rw [quadraticLittlewoodBounded_iff_frequently]
  refine ⟨C_bound, Filter.frequently_atTop.mpr fun N => ?_⟩
  have hqt := Expansion.q_tends hdb 0
  let targetQ : ℝ := max (((N : ℝ) + 1) / η) (max (2 * (|(W : ℝ)| + 1) * K / Dγ) 2)
  rcases (Filter.tendsto_atTop.mp hqt targetQ).exists with ⟨M₁, hM₁⟩
  have hmono_q : ∀ m ≥ M₁, targetQ ≤ (word d 0 m 0 0 : ℝ) := by
    intro m hm
    have h1 : targetQ ≤ (ContinuedFractions.q d 0 M₁ : ℝ) := hM₁
    have h2 : (ContinuedFractions.q d 0 M₁ : ℝ) = (word d 0 M₁ 0 0 : ℝ) := by
      simp [ContinuedFractions.q, product]
    have h3 : word d 0 M₁ 0 0 ≤ word d 0 m 0 0 := hdb.mono 0 hm
    exact h1.trans (h2.trans_le (by exact_mod_cast h3))
  rcases (Filter.frequently_atTop.mp hfreq (max M₁ 1)) with ⟨m, hm_ge, hm_approx⟩
  have hm_M₁ : M₁ ≤ m := (le_max_left M₁ 1).trans hm_ge
  set qm : ℤ := word d 0 m 0 0
  set qm1 : ℤ := word d 0 m 0 1
  set pm : ℤ := word d 0 m 1 0
  set pm1 : ℤ := word d 0 m 1 1
  have hqm_ge : targetQ ≤ (qm : ℝ) := hmono_q m hm_M₁
  have hqm_ge2 : (2 : ℝ) ≤ (qm : ℝ) :=
    (le_max_of_le_right (le_max_right _ _)).trans hqm_ge
  have hqm_pos : (0 : ℝ) < (qm : ℝ) := by linarith
  let ym : ℝ := (qm1 : ℝ) / (qm : ℝ)
  have hym_err : |γ - ym| ≤ K / ((qm : ℝ) ^ 2) := hm_approx
  have hW_diff : |(W : ℝ) * (γ - ym)| ≤ Dγ / 2 := by
    have hqm_ge_K : 2 * (|(W : ℝ)| + 1) * K / Dγ ≤ (qm : ℝ) :=
      (le_max_of_le_right (le_max_left _ _)).trans hqm_ge
    have hqm_sq : (qm : ℝ) ≤ (qm : ℝ) ^ 2 := by nlinarith
    have hW1 : |(W : ℝ) * (γ - ym)| ≤ (|(W : ℝ)| + 1) * K / (qm : ℝ) := by
      rw [abs_mul]
      calc
        |(W : ℝ)| * |γ - ym| ≤ (|(W : ℝ)| + 1) * (K / ((qm : ℝ) ^ 2)) :=
          mul_le_mul (by linarith) hym_err (abs_nonneg _) (by positivity)
        _ = ((|(W : ℝ)| + 1) * K) / ((qm : ℝ) ^ 2) := by ring
        _ ≤ ((|(W : ℝ)| + 1) * K) / (qm : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hqm_pos hqm_sq
    have hmul : 2 * (|(W : ℝ)| + 1) * K ≤ (qm : ℝ) * Dγ :=
      (div_le_iff₀ hDγ_pos).mp hqm_ge_K
    have hdiv : ((|(W : ℝ)| + 1) * K) / (qm : ℝ) ≤ Dγ / 2 := by
      rw [div_le_div_iff₀ hqm_pos zero_lt_two]
      linarith
    exact hW1.trans hdiv
  have hWym_lb : η ≤ |(W : ℝ) * ym + (Z : ℝ)| := by
    have htri : Dγ ≤ |(W : ℝ) * ym + (Z : ℝ)| + |(W : ℝ) * (γ - ym)| := by
      dsimp [Dγ]
      have hid : (W : ℝ) * γ + (Z : ℝ) = ((W : ℝ) * ym + (Z : ℝ)) + (W : ℝ) * (γ - ym) := by ring
      rw [hid]
      exact abs_add_le _ _
    dsimp [η]
    linarith
  have hWym_ub : |(W : ℝ) * ym + (Z : ℝ)| ≤ Θ := by
    have htri : |(W : ℝ) * ym + (Z : ℝ)| ≤ Dγ + |(W : ℝ) * (γ - ym)| := by
      dsimp [Dγ]
      have hid : (W : ℝ) * ym + (Z : ℝ) = ((W : ℝ) * γ + (Z : ℝ)) - (W : ℝ) * (γ - ym) := by ring
      rw [hid]
      exact abs_sub _ _
    dsimp [Θ]
    linarith
  set Qz : ℤ := W * qm1 + Z * qm
  set Rz : ℤ := U * qm1 + V * qm
  have hQz_eq : (Qz : ℝ) = (qm : ℝ) * ((W : ℝ) * ym + (Z : ℝ)) := by
    dsimp [Qz, ym]; push_cast
    calc
      (W : ℝ) * (qm1 : ℝ) + (Z : ℝ) * (qm : ℝ)
          = (W : ℝ) * ((qm1 : ℝ) / (qm : ℝ) * (qm : ℝ)) + (Z : ℝ) * (qm : ℝ) := by
            rw [div_mul_cancel₀ _ hqm_pos.ne']
      _ = (qm : ℝ) * ((W : ℝ) * ((qm1 : ℝ) / (qm : ℝ)) + (Z : ℝ)) := by ring
  let Qn : ℕ := Qz.natAbs
  have hQn_abs : (Qn : ℝ) = |(Qz : ℝ)| := by
    dsimp [Qn]; rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have hQn_lb : η * (qm : ℝ) ≤ (Qn : ℝ) := by
    rw [hQn_abs, hQz_eq, abs_mul, abs_of_pos hqm_pos, mul_comm (qm : ℝ)]
    exact mul_le_mul_of_nonneg_right hWym_lb hqm_pos.le
  have hQn_ub : (Qn : ℝ) ≤ Θ * (qm : ℝ) := by
    rw [hQn_abs, hQz_eq, abs_mul, abs_of_pos hqm_pos, mul_comm (qm : ℝ)]
    exact mul_le_mul_of_nonneg_right hWym_ub hqm_pos.le
  have hN_lt_Qn : (N : ℝ) + 1 ≤ (Qn : ℝ) := by
    have h1 : ((N : ℝ) + 1) / η ≤ (qm : ℝ) := (le_max_left _ _).trans hqm_ge
    have h2 : (N : ℝ) + 1 ≤ η * (qm : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp h1
      linarith
    exact h2.trans hQn_lb
  have hQn_ge_N : N ≤ Qn := by
    have : (N : ℝ) ≤ (Qn : ℝ) := by linarith
    exact_mod_cast this
  have herr_all := hx.errors hdb 0 m
  have hq_cast : (ContinuedFractions.q d 0 m : ℝ) = (qm : ℝ) := by
    simp [ContinuedFractions.q, product, qm]
  have herr0 : |x₀ * (qm : ℝ) - (pm : ℝ)| ≤ (qm : ℝ)⁻¹ := by
    have h0 := herr_all.1
    rw [hx0_eq, hq_cast] at h0
    exact h0
  have herr1 : |x₀ * (qm1 : ℝ) - (pm1 : ℝ)| ≤ (qm : ℝ)⁻¹ := by
    have h1 := herr_all.2
    rw [hx0_eq, hq_cast] at h1
    exact h1
  have hdist_α : nearestIntDist ((Qn : ℝ) * α) ≤ (|(W : ℝ)| + |(Z : ℝ)|) / (qm : ℝ) := by
    have hfl : nearestIntDist ((Qn : ℝ) * α) = nearestIntDist ((Qn : ℝ) * x₀) := by
      have hα_eq : α = x₀ + (⌊α⌋ : ℝ) := (sub_add_cancel α (⌊α⌋ : ℝ)).symm
      rw [hα_eq, mul_add,
        show (Qn : ℝ) * (⌊α⌋ : ℝ) = (((Qn : ℤ) * ⌊α⌋ : ℤ) : ℝ) by push_cast; rfl,
        nearestIntDist_add_int]
    have hsign : nearestIntDist ((Qn : ℝ) * x₀) = nearestIntDist ((Qz : ℝ) * x₀) := by
      rcases le_or_gt 0 Qz with hnn | hneg
      · have hc : (Qn : ℝ) = (Qz : ℝ) := by
          rw [hQn_abs, abs_of_nonneg (by exact_mod_cast hnn)]
        rw [hc]
      · have hc : (Qn : ℝ) = -(Qz : ℝ) := by
          rw [hQn_abs, abs_of_neg (by exact_mod_cast hneg)]
        rw [hc, neg_mul, nearestIntDist_neg]
    rw [hfl, hsign]
    set Pz : ℤ := W * pm1 + Z * pm
    calc
      nearestIntDist ((Qz : ℝ) * x₀) ≤ |(Qz : ℝ) * x₀ - (Pz : ℝ)| :=
        nearestIntDist_le_abs_sub_int _ Pz
      _ = |(W : ℝ) * (x₀ * (qm1 : ℝ) - (pm1 : ℝ)) + (Z : ℝ) * (x₀ * (qm : ℝ) - (pm : ℝ))| := by
        congr 1; dsimp [Qz, Pz]; push_cast; ring
      _ ≤ |(W : ℝ) * (x₀ * (qm1 : ℝ) - (pm1 : ℝ))| + |(Z : ℝ) * (x₀ * (qm : ℝ) - (pm : ℝ))| :=
        abs_add_le _ _
      _ = |(W : ℝ)| * |x₀ * (qm1 : ℝ) - (pm1 : ℝ)| + |(Z : ℝ)| * |x₀ * (qm : ℝ) - (pm : ℝ)| := by
        rw [abs_mul, abs_mul]
      _ ≤ |(W : ℝ)| * (qm : ℝ)⁻¹ + |(Z : ℝ)| * (qm : ℝ)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left herr1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left herr0 (abs_nonneg _))
      _ = (|(W : ℝ)| + |(Z : ℝ)|) / (qm : ℝ) := by rw [div_eq_mul_inv]; ring
  have hdist_β : nearestIntDist ((Qn : ℝ) * β) ≤ (|(Δ : ℝ)| * K / Dγ) / (qm : ℝ) := by
    have hsign : nearestIntDist ((Qn : ℝ) * β) = nearestIntDist ((Qz : ℝ) * β) := by
      rcases le_or_gt 0 Qz with hnn | hneg
      · have hc : (Qn : ℝ) = (Qz : ℝ) := by
          rw [hQn_abs, abs_of_nonneg (by exact_mod_cast hnn)]
        rw [hc]
      · have hc : (Qn : ℝ) = -(Qz : ℝ) := by
          rw [hQn_abs, abs_of_neg (by exact_mod_cast hneg)]
        rw [hc, neg_mul, nearestIntDist_neg]
    rw [hsign]
    have hmobius : (Qz : ℝ) * β - (Rz : ℝ) =
        ((Δ : ℝ) * (qm : ℝ) * (γ - ym)) / ((W : ℝ) * γ + (Z : ℝ)) := by
      have hRz_eq : (Rz : ℝ) = (qm : ℝ) * ((U : ℝ) * ym + (V : ℝ)) := by
        dsimp [Rz, ym]; push_cast
        calc
          (U : ℝ) * (qm1 : ℝ) + (V : ℝ) * (qm : ℝ)
              = (U : ℝ) * ((qm1 : ℝ) / (qm : ℝ) * (qm : ℝ)) + (V : ℝ) * (qm : ℝ) := by
                rw [div_mul_cancel₀ _ hqm_pos.ne']
          _ = (qm : ℝ) * ((U : ℝ) * ((qm1 : ℝ) / (qm : ℝ)) + (V : ℝ)) := by ring
      rw [hQz_eq, hRz_eq, hβ_eq, eq_div_iff hden]
      dsimp [Δ]; push_cast
      calc
        ((qm : ℝ) * ((W : ℝ) * ym + (Z : ℝ)) * (((U : ℝ) * γ + (V : ℝ)) / ((W : ℝ) * γ + (Z : ℝ))) -
            (qm : ℝ) * ((U : ℝ) * ym + (V : ℝ))) * ((W : ℝ) * γ + (Z : ℝ))
            = (qm : ℝ) * ((W : ℝ) * ym + (Z : ℝ)) *
                ((((U : ℝ) * γ + (V : ℝ)) / ((W : ℝ) * γ + (Z : ℝ))) * ((W : ℝ) * γ + (Z : ℝ))) -
                (qm : ℝ) * ((U : ℝ) * ym + (V : ℝ)) * ((W : ℝ) * γ + (Z : ℝ)) := by ring
        _ = (qm : ℝ) * ((W : ℝ) * ym + (Z : ℝ)) * ((U : ℝ) * γ + (V : ℝ)) -
              (qm : ℝ) * ((U : ℝ) * ym + (V : ℝ)) * ((W : ℝ) * γ + (Z : ℝ)) := by
              rw [div_mul_cancel₀ _ hden]
        _ = ((U : ℝ) * (Z : ℝ) - (V : ℝ) * (W : ℝ)) * (qm : ℝ) * (γ - ym) := by ring
    calc
      nearestIntDist ((Qz : ℝ) * β) ≤ |(Qz : ℝ) * β - (Rz : ℝ)| :=
        nearestIntDist_le_abs_sub_int _ Rz
      _ = |((Δ : ℝ) * (qm : ℝ) * (γ - ym)) / ((W : ℝ) * γ + (Z : ℝ))| := by rw [hmobius]
      _ = (|(Δ : ℝ)| * (qm : ℝ) * |γ - ym|) / Dγ := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hqm_pos]
      _ ≤ (|(Δ : ℝ)| * (qm : ℝ) * (K / ((qm : ℝ) ^ 2))) / Dγ := by
        refine div_le_div_of_nonneg_right ?_ hDγ_pos.le
        exact mul_le_mul_of_nonneg_left hym_err (by positivity)
      _ = (|(Δ : ℝ)| * K / Dγ) / (qm : ℝ) := by
        have hqm_ne : (qm : ℝ) ≠ 0 := hqm_pos.ne'
        field_simp [hqm_ne, hDγ_pos.ne']
  refine ⟨Qn, hQn_ge_N, ?_⟩
  have hQn_sq : (Qn : ℝ) ^ 2 ≤ Θ ^ 2 * (qm : ℝ) ^ 2 := by
    have h1 := mul_le_mul hQn_ub hQn_ub (Nat.cast_nonneg Qn) (by positivity)
    have hs1 : (Qn : ℝ) * (Qn : ℝ) = (Qn : ℝ) ^ 2 := by ring
    have hs2 : (Θ * (qm : ℝ)) * (Θ * (qm : ℝ)) = Θ ^ 2 * (qm : ℝ) ^ 2 := by ring
    linarith
  have hprod_dist : nearestIntDist ((Qn : ℝ) * α) * nearestIntDist ((Qn : ℝ) * β) ≤
      ((|(W : ℝ)| + |(Z : ℝ)|) * (|(Δ : ℝ)| * K / Dγ)) / ((qm : ℝ) ^ 2) := by
    have hm := mul_le_mul hdist_α hdist_β (nearestIntDist_nonneg _) (by positivity)
    refine hm.trans_eq ?_
    ring
  calc
    (Qn : ℝ) ^ 2 * nearestIntDist ((Qn : ℝ) * α) * nearestIntDist ((Qn : ℝ) * β)
        = (Qn : ℝ) ^ 2 * (nearestIntDist ((Qn : ℝ) * α) * nearestIntDist ((Qn : ℝ) * β)) := by ring
    _ ≤ (Θ ^ 2 * (qm : ℝ) ^ 2) *
          (((|(W : ℝ)| + |(Z : ℝ)|) * (|(Δ : ℝ)| * K / Dγ)) / ((qm : ℝ) ^ 2)) :=
        mul_le_mul hQn_sq hprod_dist (mul_nonneg (nearestIntDist_nonneg _) (nearestIntDist_nonneg _))
          (by positivity)
    _ = C_bound := by
        dsimp [C_bound]
        have hqm2_ne : (qm : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hqm_pos.ne'
        field_simp [hqm2_ne]

/-! ## Section 3: Direction `(i) → (iv)` via Bézout Matrices and Finite Pigeonhole -/

/-- Single-step Bézout reduction: given an integer homography `β = (A x₀ + B) / (C x₀ + D)` with
`C ≠ 0`, `Δ = A D - B C ≠ 0`, and a simultaneous approximation `(q, p, r)` at convergent index
`m ≥ 1` (`q_m ≤ q < q_{m+1}`), produces bounded integer homography coefficients
`(A', B', C', D') ∈ [-Bmax, Bmax]⁴` with `A' D' - B' C' ≠ 0` mapping `y_m = q_{m-1} / q_m`
to `r / q` within `Mβ / q_m²` of `β`. -/
private theorem homography_bezout_step
    {d : ℕ → ℤ} {b : ℕ} (hdb : Alphabet d b)
    {x₀ β : ℝ} {A B C D : ℤ}
    (hdet : A * D - B * C ≠ 0) (hC_ne : C ≠ 0) (hden : (C : ℝ) * x₀ + (D : ℝ) ≠ 0)
    (hβ_eq : β = ((A : ℝ) * x₀ + (B : ℝ)) / ((C : ℝ) * x₀ + (D : ℝ)))
    {Mα Mβ : ℝ} (hMα_pos : 0 < Mα) (hMβ_pos : 0 < Mβ)
    {Umax Smax Kmax Hmax : ℤ}
    (hUmax : (⌈Mα⌉₊ : ℤ) + (b : ℤ) + 2 ≤ Umax)
    (hSmax_pos : 1 ≤ Smax)
    (hSmax_bound : ∀ u v : ℤ, |u| ≤ Umax → |v| ≤ Umax →
      |u.gcdA v| + |-u.gcdB v| ≤ Smax)
    (hKmax : |(C : ℝ) * x₀ + (D : ℝ)| * Mβ + |(C : ℝ) * β - (A : ℝ)| * Mα + |(C : ℝ)| ≤ (Kmax : ℝ))
    (hKmax_pos : 1 ≤ Kmax)
    (hHmax : |(C : ℝ)| * ((2 * (Umax : ℝ) + 1) * |β| + 1) +
      (2 * (Umax : ℝ) + 1) * (Smax : ℝ) * (Kmax : ℝ) ≤ (Hmax : ℝ))
    (hHmax_pos : 1 ≤ Hmax)
    {m q : ℕ} {p r : ℤ} (hm_pos : 0 < m) (hq_1 : 1 ≤ q)
    (hm_le : word d 0 m 0 0 ≤ (q : ℤ)) (hm_gt : (q : ℤ) < word d 0 (m + 1) 0 0)
    (herr0 : |x₀ * (word d 0 m 0 0 : ℝ) - (word d 0 m 1 0 : ℝ)| ≤ (word d 0 m 0 0 : ℝ)⁻¹)
    (herr1 : |x₀ * (word d 0 m 0 1 : ℝ) - (word d 0 m 1 1 : ℝ)| ≤ (word d 0 m 0 0 : ℝ)⁻¹)
    (hp_dist : |(q : ℝ) * x₀ - (p : ℝ)| ≤ Mα / (q : ℝ))
    (hr_dist : |(q : ℝ) * β - (r : ℝ)| ≤ Mβ / (q : ℝ))
    (hp_half : |(q : ℝ) * x₀ - (p : ℝ)| ≤ 1 / 2)
    (hr_half : |(q : ℝ) * β - (r : ℝ)| ≤ 1 / 2)
    (hq_large : (2 * (Umax : ℝ) + 1) ^ 2 * |(C : ℝ)| * |((A * D - B * C : ℤ) : ℝ)| + |(C : ℝ)| <
      (q : ℝ) * |(C : ℝ) * x₀ + (D : ℝ)|) :
    let Bmax : ℤ := (|C| + 1) * (2 * Umax + 1) * (Hmax + Kmax) * (Umax + Smax)
    let ym : ℝ := (word d 0 m 0 1 : ℝ) / (word d 0 m 0 0 : ℝ)
    ∃ A' B' C' D' : ℤ,
      |A'| ≤ Bmax ∧ |B'| ≤ Bmax ∧ |C'| ≤ Bmax ∧ |D'| ≤ Bmax ∧
      A' * D' - B' * C' ≠ 0 ∧
      (C' : ℝ) * ym + (D' : ℝ) ≠ 0 ∧
      |β - ((A' : ℝ) * ym + (B' : ℝ)) / ((C' : ℝ) * ym + (D' : ℝ))| ≤
        Mβ / ((word d 0 m 0 0 : ℝ) ^ 2) := by
  intro Bmax ym
  have hUmax_pos : 1 ≤ Umax := by omega
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set qm : ℤ := word d 0 m 0 0
  set qm1 : ℤ := word d 0 m 0 1
  set pm : ℤ := word d 0 m 1 0
  set pm1 : ℤ := word d 0 m 1 1
  set εm : ℤ := (-1 : ℤ) ^ m
  have hε2 : εm * εm = 1 := by dsimp [εm]; rw [← mul_pow]; norm_num
  have hε_ne : εm ≠ 0 := by intro hz; rw [hz, zero_mul] at hε2; exact zero_ne_one hε2
  have hε_abs_z : |εm| = 1 := by dsimp [εm]; rw [abs_pow, abs_neg, abs_one, one_pow]
  have hε_abs : |(εm : ℝ)| = 1 := by
    dsimp [εm]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  have hdet_m : qm * pm1 - qm1 * pm = εm := by
    have hd_m := word_det d 0 m; rw [det_fin_two] at hd_m; exact hd_m
  have hqm_pos : 1 ≤ qm := word_00_one_le_of_one_le (fun i => (hdb i).1) 0 m
  have hqm_pos_r : (0 : ℝ) < (qm : ℝ) := by exact_mod_cast (by omega : 0 < qm)
  have hqm1_nn : 0 ≤ qm1 := hdb.nonneg 0 m 0 1
  have hqm1_le_qm : qm1 ≤ qm := hdb.row_le 0 m 0 hm_pos
  have hqm_next_le : word d 0 (m + 1) 0 0 ≤ ((b : ℤ) + 1) * qm := by
    have hl : word d 0 (m + 1) 0 0 = qm * d m + qm1 := by
      simpa [qm, qm1, zero_add] using word_left d 0 m 0
    have hdm : d m ≤ (b : ℤ) := (hdb m).2
    nlinarith
  set qz : ℤ := (q : ℤ)
  have hqz_pos : 1 ≤ qz := by dsimp [qz]; omega
  set u : ℤ := εm * (pm1 * qz - qm1 * p)
  set v : ℤ := εm * (qm * p - pm * qz)
  have hq_uv : qm * u + qm1 * v = qz := by
    calc
      qm * u + qm1 * v = εm * (qm * pm1 - qm1 * pm) * qz := by dsimp [u, v]; ring
      _ = (εm * εm) * qz := by rw [hdet_m]
      _ = qz := by rw [hε2, one_mul]
  have hp_uv : pm * u + pm1 * v = p := by
    calc
      pm * u + pm1 * v = εm * (qm * pm1 - qm1 * pm) * p := by dsimp [u, v]; ring
      _ = (εm * εm) * p := by rw [hdet_m]
      _ = p := by rw [hε2, one_mul]
  have hqm_le_q_r : (qm : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm_le
  have hqm1_le_q_r : (qm1 : ℝ) ≤ (q : ℝ) :=
    (by exact_mod_cast hqm1_le_qm : (qm1 : ℝ) ≤ (qm : ℝ)).trans hqm_le_q_r
  have hq_lt_bqm : (q : ℝ) ≤ ((b : ℝ) + 1) * (qm : ℝ) := by
    have : qz ≤ ((b : ℤ) + 1) * qm := hm_gt.le.trans hqm_next_le
    exact_mod_cast this
  have hu_bound : |u| ≤ Umax := by
    have hur : |(u : ℝ)| ≤ Mα + ((b : ℝ) + 1) := by
      have hid : (u : ℝ) = (εm : ℝ) *
          ((qm1 : ℝ) * ((q : ℝ) * x₀ - (p : ℝ)) - (q : ℝ) * (x₀ * (qm1 : ℝ) - (pm1 : ℝ))) := by
        dsimp [u, qz]; push_cast; ring
      rw [hid, abs_mul, hε_abs, one_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by exact_mod_cast hqm1_nn)]
        calc
          (qm1 : ℝ) * |(q : ℝ) * x₀ - (p : ℝ)| ≤ (q : ℝ) * (Mα / (q : ℝ)) :=
            mul_le_mul hqm1_le_q_r hp_dist (abs_nonneg _) hq_pos_r.le
          _ = Mα := mul_div_cancel₀ _ hq_pos_r.ne'
      · rw [abs_mul, abs_of_pos hq_pos_r]
        calc
          (q : ℝ) * |x₀ * (qm1 : ℝ) - (pm1 : ℝ)| ≤ (((b : ℝ) + 1) * (qm : ℝ)) * (qm : ℝ)⁻¹ :=
            mul_le_mul hq_lt_bqm herr1 (abs_nonneg _) (by positivity)
          _ = (b : ℝ) + 1 := by field_simp [hqm_pos_r.ne']
    have hceil : Mα ≤ (⌈Mα⌉₊ : ℝ) := Nat.le_ceil Mα
    have hU_r : ((⌈Mα⌉₊ : ℤ) : ℝ) + (b : ℝ) + 2 ≤ (Umax : ℝ) := by exact_mod_cast hUmax
    have hur2 : |(u : ℝ)| ≤ (Umax : ℝ) := by push_cast at hU_r; linarith
    rw [← Int.cast_abs] at hur2
    exact_mod_cast hur2
  have hv_bound : |v| ≤ Umax := by
    have hvr : |(v : ℝ)| ≤ Mα + ((b : ℝ) + 1) := by
      have hid : (v : ℝ) = (εm : ℝ) *
          (-(qm : ℝ) * ((q : ℝ) * x₀ - (p : ℝ)) + (q : ℝ) * (x₀ * (qm : ℝ) - (pm : ℝ))) := by
        dsimp [v, qz]; push_cast; ring
      rw [hid, abs_mul, hε_abs, one_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg, abs_of_pos hqm_pos_r]
        calc
          (qm : ℝ) * |(q : ℝ) * x₀ - (p : ℝ)| ≤ (q : ℝ) * (Mα / (q : ℝ)) :=
            mul_le_mul hqm_le_q_r hp_dist (abs_nonneg _) hq_pos_r.le
          _ = Mα := mul_div_cancel₀ _ hq_pos_r.ne'
      · rw [abs_mul, abs_of_pos hq_pos_r]
        calc
          (q : ℝ) * |x₀ * (qm : ℝ) - (pm : ℝ)| ≤ (((b : ℝ) + 1) * (qm : ℝ)) * (qm : ℝ)⁻¹ :=
            mul_le_mul hq_lt_bqm herr0 (abs_nonneg _) (by positivity)
          _ = (b : ℝ) + 1 := by field_simp [hqm_pos_r.ne']
    have hceil : Mα ≤ (⌈Mα⌉₊ : ℝ) := Nat.le_ceil Mα
    have hU_r : ((⌈Mα⌉₊ : ℤ) : ℝ) + (b : ℝ) + 2 ≤ (Umax : ℝ) := by exact_mod_cast hUmax
    have hvr2 : |(v : ℝ)| ≤ (Umax : ℝ) := by push_cast at hU_r; linarith
    rw [← Int.cast_abs] at hvr2
    exact_mod_cast hvr2
  have hgcd_pos : 0 < u.gcd v := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hu0 : u = 0 := (Int.gcd_eq_zero_iff.mp h0).1
    have hv0 : v = 0 := (Int.gcd_eq_zero_iff.mp h0).2
    rw [hu0, hv0] at hq_uv
    omega
  set g : ℤ := (u.gcd v : ℤ)
  have hg_pos : 1 ≤ g := by dsimp [g]; omega
  have hg_ne : g ≠ 0 := by omega
  have hg_abs : |g| = g := abs_of_pos (by omega)
  have hg_le : g ≤ 2 * Umax + 1 := by
    by_cases hu0 : u = 0
    · have : g = |v| := by dsimp [g]; rw [hu0, Int.gcd_zero_left, Int.natCast_natAbs]
      linarith
    · have hle_u : u.gcd v ≤ u.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hu0)
        (Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left u v))
      have h1 : g ≤ |u| := by dsimp [g]; rw [← Int.natCast_natAbs]; exact_mod_cast hle_u
      linarith
  set u' : ℤ := u / g
  set v' : ℤ := v / g
  have hgu : g * u' = u := by rw [mul_comm]; exact Int.ediv_mul_cancel (Int.gcd_dvd_left u v)
  have hgv : g * v' = v := by rw [mul_comm]; exact Int.ediv_mul_cancel (Int.gcd_dvd_right u v)
  have hu'_le : |u'| ≤ Umax := by
    have h1 : g * |u'| = |u| := by rw [← hg_abs, ← abs_mul, hgu]
    exact (le_mul_of_one_le_left (abs_nonneg u') hg_pos).trans (h1.symm ▸ hu_bound)
  have hv'_le : |v'| ≤ Umax := by
    have h1 : g * |v'| = |v| := by rw [← hg_abs, ← abs_mul, hgv]
    exact (le_mul_of_one_le_left (abs_nonneg v') hg_pos).trans (h1.symm ▸ hv_bound)
  set t' : ℤ := u.gcdA v
  set s' : ℤ := -u.gcdB v
  have hbez_uv : u' * t' - v' * s' = 1 := by
    apply mul_left_cancel₀ hg_ne
    have hab := Int.gcd_eq_gcd_ab u v
    change g = u * u.gcdA v + v * u.gcdB v at hab
    calc
      g * (u' * t' - v' * s') = (g * u') * t' - (g * v') * s' := by ring
      _ = u * u.gcdA v + v * u.gcdB v := by rw [hgu, hgv]; dsimp [t', s']; ring
      _ = g * 1 := by rw [← hab, mul_one]
  have hts_le : |t'| + |s'| ≤ Smax := hSmax_bound u v hu_bound hv_bound
  set q' : ℤ := qm * u' + qm1 * v'
  set p' : ℤ := pm * u' + pm1 * v'
  set q_tilde : ℤ := qm * s' + qm1 * t'
  set p_tilde : ℤ := pm * s' + pm1 * t'
  have hgq' : g * q' = qz := by
    calc g * q' = qm * (g * u') + qm1 * (g * v') := by dsimp [q']; ring
      _ = qz := by rw [hgu, hgv, hq_uv]
  have hgp' : g * p' = p := by
    calc g * p' = pm * (g * u') + pm1 * (g * v') := by dsimp [p']; ring
      _ = p := by rw [hgu, hgv, hp_uv]
  have hq'_pos : 1 ≤ q' := by
    by_contra hle0
    have hq'0 : q' ≤ 0 := by omega
    have : g * q' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hq'0
    omega
  have hq'_pos_r : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
  have hbez_qp : q' * p_tilde - q_tilde * p' = εm := by
    calc
      q' * p_tilde - q_tilde * p' = (qm * pm1 - qm1 * pm) * (u' * t' - v' * s') := by
        dsimp [q', p', q_tilde, p_tilde]; ring
      _ = εm := by rw [hdet_m, hbez_uv, mul_one]
  set k₁ : ℤ := C * p' * r + D * q' * r - g * A * p' * q' - g * B * q' ^ 2
  set k : ℤ := g * k₁
  have hk_eq : k = C * p * r + D * qz * r - A * p * qz - B * qz ^ 2 := by
    dsimp [k, k₁]; rw [← hgq', ← hgp']; ring
  have hβ_rel : ((C : ℝ) * x₀ + (D : ℝ)) * β - ((A : ℝ) * x₀ + (B : ℝ)) = 0 := by
    have := (eq_div_iff hden).mp hβ_eq; linarith
  have hk_bound : |k| ≤ Kmax := by
    have hk_id : (k : ℝ) =
        (q : ℝ) * ((C : ℝ) * x₀ + (D : ℝ)) * ((r : ℝ) - (q : ℝ) * β) +
        (q : ℝ) * ((C : ℝ) * β - (A : ℝ)) * ((p : ℝ) - (q : ℝ) * x₀) +
        (C : ℝ) * ((p : ℝ) - (q : ℝ) * x₀) * ((r : ℝ) - (q : ℝ) * β) +
        (q : ℝ) ^ 2 * (((C : ℝ) * x₀ + (D : ℝ)) * β - ((A : ℝ) * x₀ + (B : ℝ))) := by
      rw [hk_eq]; dsimp [qz]; push_cast; ring
    rw [hβ_rel, mul_zero, add_zero] at hk_id
    have h1 : |(q : ℝ) * ((C : ℝ) * x₀ + (D : ℝ)) * ((r : ℝ) - (q : ℝ) * β)| ≤
        |(C : ℝ) * x₀ + (D : ℝ)| * Mβ := by
      rw [abs_mul, abs_mul, abs_of_pos hq_pos_r, abs_sub_comm (r : ℝ)]
      calc
        (q : ℝ) * |(C : ℝ) * x₀ + (D : ℝ)| * |(q : ℝ) * β - (r : ℝ)|
            ≤ (q : ℝ) * |(C : ℝ) * x₀ + (D : ℝ)| * (Mβ / (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hr_dist (by positivity)
        _ = |(C : ℝ) * x₀ + (D : ℝ)| * Mβ := by field_simp [hq_pos_r.ne']
    have h2 : |(q : ℝ) * ((C : ℝ) * β - (A : ℝ)) * ((p : ℝ) - (q : ℝ) * x₀)| ≤
        |(C : ℝ) * β - (A : ℝ)| * Mα := by
      rw [abs_mul, abs_mul, abs_of_pos hq_pos_r, abs_sub_comm (p : ℝ)]
      calc
        (q : ℝ) * |(C : ℝ) * β - (A : ℝ)| * |(q : ℝ) * x₀ - (p : ℝ)|
            ≤ (q : ℝ) * |(C : ℝ) * β - (A : ℝ)| * (Mα / (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hp_dist (by positivity)
        _ = |(C : ℝ) * β - (A : ℝ)| * Mα := by field_simp [hq_pos_r.ne']
    have h3 : |(C : ℝ) * ((p : ℝ) - (q : ℝ) * x₀) * ((r : ℝ) - (q : ℝ) * β)| ≤ |(C : ℝ)| := by
      rw [abs_mul, abs_mul, abs_sub_comm (p : ℝ), abs_sub_comm (r : ℝ)]
      have hp1 : |(q : ℝ) * x₀ - (p : ℝ)| ≤ 1 := by linarith
      have hr1 : |(q : ℝ) * β - (r : ℝ)| ≤ 1 := by linarith
      calc
        |(C : ℝ)| * |(q : ℝ) * x₀ - (p : ℝ)| * |(q : ℝ) * β - (r : ℝ)|
            ≤ |(C : ℝ)| * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)) hr1 (abs_nonneg _) (by positivity)
        _ = |(C : ℝ)| := by ring
    have hkr : |(k : ℝ)| ≤ (Kmax : ℝ) := by
      rw [hk_id]
      have ht1 := abs_add_le
        ((q : ℝ) * ((C : ℝ) * x₀ + (D : ℝ)) * ((r : ℝ) - (q : ℝ) * β) +
          (q : ℝ) * ((C : ℝ) * β - (A : ℝ)) * ((p : ℝ) - (q : ℝ) * x₀))
        ((C : ℝ) * ((p : ℝ) - (q : ℝ) * x₀) * ((r : ℝ) - (q : ℝ) * β))
      have ht2 := abs_add_le
        ((q : ℝ) * ((C : ℝ) * x₀ + (D : ℝ)) * ((r : ℝ) - (q : ℝ) * β))
        ((q : ℝ) * ((C : ℝ) * β - (A : ℝ)) * ((p : ℝ) - (q : ℝ) * x₀))
      linarith
    rw [← Int.cast_abs] at hkr
    exact_mod_cast hkr
  have hk₁_bound : |k₁| ≤ Kmax := by
    have h1 : g * |k₁| = |k| := by dsimp [k]; rw [abs_mul, hg_abs]
    exact (le_mul_of_one_le_left (abs_nonneg k₁) hg_pos).trans (h1.symm ▸ hk_bound)
  have hk₁_ne : k₁ ≠ 0 := by
    intro hk₁0
    have hrel0 : (C * p' + D * q') * r = g * q' * (A * p' + B * q') := by
      have : C * p' * r + D * q' * r - g * A * p' * q' - g * B * q' ^ 2 = 0 := hk₁0
      linarith
    let Δ : ℤ := A * D - B * C
    set X : ℤ := C * p' + D * q'
    set Y : ℤ := A * p' + B * q'
    let S₁ : ℤ := A * p_tilde + B * q_tilde
    let S₂ : ℤ := C * p_tilde + D * q_tilde
    have hL1 : S₁ * X - S₂ * Y = Δ * εm := by dsimp [S₁, S₂, X, Y, Δ]; rw [← hbez_qp]; ring
    have hL2 : -q_tilde * X + S₂ * q' = C * εm := by dsimp [S₂, X]; rw [← hbez_qp]; ring
    let Z_quot : ℤ := g * S₁ * (-q_tilde * X + S₂ * q') + g * q_tilde * S₂ * Y - S₂ ^ 2 * r
    have hdiv_id : g * C * Δ = X * Z_quot := by
      calc
        g * C * Δ = g * (Δ * εm) * (C * εm) := by
          have : g * (Δ * εm) * (C * εm) = g * C * Δ * (εm * εm) := by ring
          rw [this, hε2, mul_one]
        _ = g * (S₁ * X - S₂ * Y) * (-q_tilde * X + S₂ * q') := by rw [← hL1, ← hL2]
        _ = X * (g * S₁ * (-q_tilde * X + S₂ * q') + g * q_tilde * S₂ * Y) -
              S₂ ^ 2 * (g * q' * Y) := by ring
        _ = X * Z_quot := by dsimp [Z_quot, X, Y] at hrel0 ⊢; rw [← hrel0]; ring
    have hgCD_ne : g * C * Δ ≠ 0 := mul_ne_zero (mul_ne_zero hg_ne hC_ne) hdet
    have hZ_ne : Z_quot ≠ 0 := by intro hZ0; rw [hZ0, mul_zero] at hdiv_id; exact hgCD_ne hdiv_id
    have hZ1 : (1 : ℤ) ≤ |Z_quot| := Int.one_le_abs hZ_ne
    have hgX_le_z : |g * X| ≤ g ^ 2 * |C| * |Δ| := by
      have hX_le : |X| ≤ g * |C| * |Δ| := by
        have h1 : |X| * |Z_quot| = g * |C| * |Δ| := by
          have := congrArg abs hdiv_id
          rw [abs_mul, abs_mul, abs_mul, hg_abs] at this
          exact this.symm
        exact (le_mul_of_one_le_right (abs_nonneg X) hZ1).trans_eq h1
      rw [abs_mul, hg_abs]
      exact (mul_le_mul_of_nonneg_left hX_le (by omega)).trans_eq (by ring)
    have hgX_ub : |((g * X : ℤ) : ℝ)| ≤
        (2 * (Umax : ℝ) + 1) ^ 2 * |(C : ℝ)| * |((A * D - B * C : ℤ) : ℝ)| := by
      have h1 : |((g * X : ℤ) : ℝ)| ≤ (g : ℝ) ^ 2 * |(C : ℝ)| * |(Δ : ℝ)| := by
        rw [← Int.cast_abs]
        have hc : (|g * X| : ℝ) ≤ ((g ^ 2 * |C| * |Δ| : ℤ) : ℝ) := by exact_mod_cast hgX_le_z
        simpa [Int.cast_mul, Int.cast_pow, Int.cast_abs] using hc
      have hgr : (g : ℝ) ≤ 2 * (Umax : ℝ) + 1 := by exact_mod_cast hg_le
      have hgr_nn : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 0 ≤ g)
      have hsq : (g : ℝ) ^ 2 ≤ (2 * (Umax : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ hgr_nn hgr 2
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)) (abs_nonneg _)
    have hgX_lb : (q : ℝ) * |(C : ℝ) * x₀ + (D : ℝ)| - |(C : ℝ)| ≤ |((g * X : ℤ) : ℝ)| := by
      have hgX_eq : ((g * X : ℤ) : ℝ) =
          (q : ℝ) * ((C : ℝ) * x₀ + (D : ℝ)) + (C : ℝ) * ((p : ℝ) - (q : ℝ) * x₀) := by
        have h1 : g * X = C * p + D * qz := by dsimp [X]; rw [← hgq', ← hgp']; ring
        rw [h1]; dsimp [qz]; push_cast; ring
      have htri : (q : ℝ) * |(C : ℝ) * x₀ + (D : ℝ)| ≤
          |((g * X : ℤ) : ℝ)| + |(C : ℝ) * ((p : ℝ) - (q : ℝ) * x₀)| := by
        have hid : (q : ℝ) * ((C : ℝ) * x₀ + (D : ℝ)) =
            ((g * X : ℤ) : ℝ) - (C : ℝ) * ((p : ℝ) - (q : ℝ) * x₀) := by linarith
        have ha := congrArg abs hid
        rw [abs_mul, abs_of_pos hq_pos_r] at ha
        exact ha.trans_le (abs_sub _ _)
      have hCerr : |(C : ℝ) * ((p : ℝ) - (q : ℝ) * x₀)| ≤ |(C : ℝ)| := by
        rw [abs_mul, abs_sub_comm (p : ℝ)]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
      linarith
    linarith
  -- Construct h and (A', B', C', D')
  set h : ℤ := C * p_tilde * r + q_tilde * (D * r - g * A * p' - g * B * q')
  have h_id : q' * h = εm * C * r + q_tilde * k₁ := by
    dsimp [h, k₁]
    linear_combination C * r * hbez_qp
  have hh_bound : |h| ≤ Hmax := by
    have h1r : (q' : ℝ) * |(h : ℝ)| ≤
        |(C : ℝ)| * |(r : ℝ)| + |(q_tilde : ℝ)| * |(k₁ : ℝ)| := by
      have ha := congrArg abs (show ((q' * h : ℤ) : ℝ) = ((εm * C * r + q_tilde * k₁ : ℤ) : ℝ) from
        by exact_mod_cast h_id)
      push_cast at ha
      rw [abs_mul, abs_of_pos hq'_pos_r] at ha
      rw [ha]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, hε_abs, one_mul]
      · rw [abs_mul]
    have hq_le_gq' : (q : ℝ) ≤ (2 * (Umax : ℝ) + 1) * (q' : ℝ) := by
      have h1 : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by
        have : (qz : ℝ) = ((g * q' : ℤ) : ℝ) := by rw [hgq']
        simpa [qz] using this
      have hgr : (g : ℝ) ≤ 2 * (Umax : ℝ) + 1 := by exact_mod_cast hg_le
      rw [h1]
      exact mul_le_mul_of_nonneg_right hgr hq'_pos_r.le
    have hr_ub : |(r : ℝ)| ≤ ((2 * (Umax : ℝ) + 1) * |β| + 1) * (q' : ℝ) := by
      have hr1 : |(r : ℝ)| ≤ (q : ℝ) * |β| + 1 := by
        have ht : |(r : ℝ)| ≤ |(q : ℝ) * β| + |(q : ℝ) * β - (r : ℝ)| := by
          have : (r : ℝ) = (q : ℝ) * β - ((q : ℝ) * β - (r : ℝ)) := by ring
          conv_lhs => rw [this]
          exact abs_sub _ _
        rw [abs_mul, abs_of_pos hq_pos_r] at ht
        linarith
      have hq'1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_pos
      calc
        |(r : ℝ)| ≤ (q : ℝ) * |β| + 1 := hr1
        _ ≤ ((2 * (Umax : ℝ) + 1) * (q' : ℝ)) * |β| + (q' : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hq_le_gq' (abs_nonneg _)) hq'1
        _ = ((2 * (Umax : ℝ) + 1) * |β| + 1) * (q' : ℝ) := by ring
    have hqt_ub : |(q_tilde : ℝ)| ≤ (2 * (Umax : ℝ) + 1) * (Smax : ℝ) * (q' : ℝ) := by
      have hqt_z : |q_tilde| ≤ qm * Smax := by
        dsimp [q_tilde]
        have ht1 : |qm * s' + qm1 * t'| ≤ |qm * s'| + |qm1 * t'| := abs_add_le _ _
        rw [abs_mul, abs_mul, abs_of_pos (by omega : 0 < qm), abs_of_nonneg hqm1_nn] at ht1
        have ht2 : qm1 * |t'| ≤ qm * |t'| := mul_le_mul_of_nonneg_right hqm1_le_qm (abs_nonneg _)
        have ht3 : qm * (|t'| + |s'|) ≤ qm * Smax := mul_le_mul_of_nonneg_left hts_le (by omega)
        linarith
      have hqt_r : |(q_tilde : ℝ)| ≤ (qm : ℝ) * (Smax : ℝ) := by
        rw [← Int.cast_abs]; exact_mod_cast hqt_z
      have hqm_gq' : (qm : ℝ) ≤ (2 * (Umax : ℝ) + 1) * (q' : ℝ) := hqm_le_q_r.trans hq_le_gq'
      have hSm_nn : (0 : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast (by omega : 0 ≤ Smax)
      calc
        |(q_tilde : ℝ)| ≤ (qm : ℝ) * (Smax : ℝ) := hqt_r
        _ ≤ ((2 * (Umax : ℝ) + 1) * (q' : ℝ)) * (Smax : ℝ) :=
          mul_le_mul_of_nonneg_right hqm_gq' hSm_nn
        _ = (2 * (Umax : ℝ) + 1) * (Smax : ℝ) * (q' : ℝ) := by ring
    have hk₁_r : |(k₁ : ℝ)| ≤ (Kmax : ℝ) := by rw [← Int.cast_abs]; exact_mod_cast hk₁_bound
    have hmul_ub : (q' : ℝ) * |(h : ℝ)| ≤ (Hmax : ℝ) * (q' : ℝ) := by
      calc
        (q' : ℝ) * |(h : ℝ)| ≤ |(C : ℝ)| * |(r : ℝ)| + |(q_tilde : ℝ)| * |(k₁ : ℝ)| := h1r
        _ ≤ |(C : ℝ)| * (((2 * (Umax : ℝ) + 1) * |β| + 1) * (q' : ℝ)) +
              ((2 * (Umax : ℝ) + 1) * (Smax : ℝ) * (q' : ℝ)) * (Kmax : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hr_ub (abs_nonneg _))
            (mul_le_mul hqt_ub hk₁_r (abs_nonneg _) (by positivity))
        _ = (|(C : ℝ)| * ((2 * (Umax : ℝ) + 1) * |β| + 1) +
              (2 * (Umax : ℝ) + 1) * (Smax : ℝ) * (Kmax : ℝ)) * (q' : ℝ) := by ring
        _ ≤ (Hmax : ℝ) * (q' : ℝ) := mul_le_mul_of_nonneg_right hHmax hq'_pos_r.le
    have hhr : |(h : ℝ)| ≤ (Hmax : ℝ) := by
      rw [mul_comm (q' : ℝ)] at hmul_ub
      exact le_of_mul_le_mul_right hmul_ub hq'_pos_r
    rw [← Int.cast_abs] at hhr
    exact_mod_cast hhr
  set A' : ℤ := εm * (h * v' - k₁ * t')
  set B' : ℤ := εm * (h * u' - k₁ * s')
  set C' : ℤ := C * g * v'
  set D' : ℤ := C * g * u'
  have hBmax_factor1 : (Hmax + Kmax) * (Umax + Smax) ≤ Bmax := by
    dsimp [Bmax]
    have hc1 : 1 ≤ (|C| + 1) * (2 * Umax + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg C]) (by omega)
    have hpos2 : 0 ≤ (Hmax + Kmax) * (Umax + Smax) := mul_nonneg (by omega) (by omega)
    have hm := mul_le_mul_of_nonneg_right hc1 hpos2
    rw [one_mul, ← mul_assoc] at hm
    exact hm
  have hBmax_factor2 : |C| * (2 * Umax + 1) * Umax ≤ Bmax := by
    dsimp [Bmax]
    have h1 : |C| * (2 * Umax + 1) ≤ (|C| + 1) * (2 * Umax + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by omega)
    have h2 : Umax ≤ (Hmax + Kmax) * (Umax + Smax) :=
      (le_trans (by omega : Umax ≤ Umax + Smax)
        (le_mul_of_one_le_left (by omega) (by omega : 1 ≤ Hmax + Kmax)))
    have hm := mul_le_mul h1 h2 (by omega) (mul_nonneg (by linarith [abs_nonneg C]) (by omega))
    rw [← mul_assoc] at hm
    exact hm
  have ht'_le : |t'| ≤ Smax := by linarith [abs_nonneg s']
  have hs'_le : |s'| ≤ Smax := by linarith [abs_nonneg t']
  have hHK_US : Hmax * Umax + Kmax * Smax ≤ (Hmax + Kmax) * (Umax + Smax) := by
    have : (Hmax + Kmax) * (Umax + Smax) - (Hmax * Umax + Kmax * Smax) =
        Hmax * Smax + Kmax * Umax := by ring
    have hnn : 0 ≤ Hmax * Smax + Kmax * Umax :=
      add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
    linarith
  have hA'_le : |A'| ≤ Bmax := by
    dsimp [A']; rw [abs_mul, hε_abs_z, one_mul]
    have h1 : |h * v' - k₁ * t'| ≤ |h| * |v'| + |k₁| * |t'| := by
      rw [← abs_mul, ← abs_mul]; exact abs_sub (h * v') (k₁ * t')
    have h2 : |h| * |v'| ≤ Hmax * Umax := mul_le_mul hh_bound hv'_le (abs_nonneg _) (by omega)
    have h3 : |k₁| * |t'| ≤ Kmax * Smax := mul_le_mul hk₁_bound ht'_le (abs_nonneg _) (by omega)
    linarith
  have hB'_le : |B'| ≤ Bmax := by
    dsimp [B']; rw [abs_mul, hε_abs_z, one_mul]
    have h1 : |h * u' - k₁ * s'| ≤ |h| * |u'| + |k₁| * |s'| := by
      rw [← abs_mul, ← abs_mul]; exact abs_sub (h * u') (k₁ * s')
    have h2 : |h| * |u'| ≤ Hmax * Umax := mul_le_mul hh_bound hu'_le (abs_nonneg _) (by omega)
    have h3 : |k₁| * |s'| ≤ Kmax * Smax := mul_le_mul hk₁_bound hs'_le (abs_nonneg _) (by omega)
    linarith
  have hC'_le : |C'| ≤ Bmax := by
    dsimp [C']; rw [abs_mul, abs_mul, hg_abs]
    have h1 : |C| * g ≤ |C| * (2 * Umax + 1) := mul_le_mul_of_nonneg_left hg_le (abs_nonneg C)
    have h2 : (|C| * g) * |v'| ≤ (|C| * (2 * Umax + 1)) * Umax :=
      mul_le_mul h1 hv'_le (abs_nonneg _) (by positivity)
    exact h2.trans hBmax_factor2
  have hD'_le : |D'| ≤ Bmax := by
    dsimp [D']; rw [abs_mul, abs_mul, hg_abs]
    have h1 : |C| * g ≤ |C| * (2 * Umax + 1) := mul_le_mul_of_nonneg_left hg_le (abs_nonneg C)
    have h2 : (|C| * g) * |u'| ≤ (|C| * (2 * Umax + 1)) * Umax :=
      mul_le_mul h1 hu'_le (abs_nonneg _) (by positivity)
    exact h2.trans hBmax_factor2
  have hdet' : A' * D' - B' * C' ≠ 0 := by
    have hid : A' * D' - B' * C' = -εm * C * g * k₁ * (u' * t' - v' * s') := by
      dsimp [A', B', C', D']; ring
    rw [hid, hbez_uv, mul_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hε_ne) hC_ne) hg_ne) hk₁_ne
  have hden_ym_eq : (C' : ℝ) * ym + (D' : ℝ) = ((C : ℝ) * (q : ℝ)) / (qm : ℝ) := by
    have hCz : C' * qm1 + D' * qm = C * qz := by
      calc
        C' * qm1 + D' * qm = C * (g * q') := by dsimp [C', D', q']; ring
        _ = C * qz := by rw [hgq']
    have hCr : (C' : ℝ) * (qm1 : ℝ) + (D' : ℝ) * (qm : ℝ) = (C : ℝ) * (q : ℝ) := by
      have : ((C' * qm1 + D' * qm : ℤ) : ℝ) = ((C * qz : ℤ) : ℝ) := by rw [hCz]
      simpa [qz] using this
    dsimp [ym]
    rw [eq_div_iff hqm_pos_r.ne']
    calc
      ((C' : ℝ) * ((qm1 : ℝ) / (qm : ℝ)) + (D' : ℝ)) * (qm : ℝ)
          = (C' : ℝ) * (((qm1 : ℝ) / (qm : ℝ)) * (qm : ℝ)) + (D' : ℝ) * (qm : ℝ) := by ring
      _ = (C' : ℝ) * (qm1 : ℝ) + (D' : ℝ) * (qm : ℝ) := by rw [div_mul_cancel₀ _ hqm_pos_r.ne']
      _ = (C : ℝ) * (q : ℝ) := hCr
  have hCr_ne : (C : ℝ) ≠ 0 := by exact_mod_cast hC_ne
  have hden_ym : (C' : ℝ) * ym + (D' : ℝ) ≠ 0 := by
    rw [hden_ym_eq]
    exact div_ne_zero (mul_ne_zero hCr_ne hq_pos_r.ne') hqm_pos_r.ne'
  have hnum_ym_eq : (A' : ℝ) * ym + (B' : ℝ) = ((C : ℝ) * (r : ℝ)) / (qm : ℝ) := by
    have hAz : A' * qm1 + B' * qm = C * r := by
      calc
        A' * qm1 + B' * qm = εm * (q' * h - q_tilde * k₁) := by
          dsimp [A', B', q', q_tilde]; ring
        _ = εm * (εm * C * r) := by rw [h_id]; ring
        _ = (εm * εm) * (C * r) := by ring
        _ = C * r := by rw [hε2, one_mul]
    have hAr : (A' : ℝ) * (qm1 : ℝ) + (B' : ℝ) * (qm : ℝ) = (C : ℝ) * (r : ℝ) := by
      have hcast : ((A' * qm1 + B' * qm : ℤ) : ℝ) = ((C * r : ℤ) : ℝ) := by rw [hAz]
      push_cast at hcast
      exact hcast
    dsimp [ym]
    rw [eq_div_iff hqm_pos_r.ne']
    calc
      ((A' : ℝ) * ((qm1 : ℝ) / (qm : ℝ)) + (B' : ℝ)) * (qm : ℝ)
          = (A' : ℝ) * (((qm1 : ℝ) / (qm : ℝ)) * (qm : ℝ)) + (B' : ℝ) * (qm : ℝ) := by ring
      _ = (A' : ℝ) * (qm1 : ℝ) + (B' : ℝ) * (qm : ℝ) := by rw [div_mul_cancel₀ _ hqm_pos_r.ne']
      _ = (C : ℝ) * (r : ℝ) := hAr
  have hquot_eq : ((A' : ℝ) * ym + (B' : ℝ)) / ((C' : ℝ) * ym + (D' : ℝ)) = (r : ℝ) / (q : ℝ) := by
    rw [hnum_ym_eq, hden_ym_eq, div_div_div_cancel_right₀ hqm_pos_r.ne',
      mul_div_mul_left _ _ hCr_ne]
  have herr_final : |β - ((A' : ℝ) * ym + (B' : ℝ)) / ((C' : ℝ) * ym + (D' : ℝ))| ≤
      Mβ / ((qm : ℝ) ^ 2) := by
    rw [hquot_eq]
    have h1 : |β - (r : ℝ) / (q : ℝ)| ≤ Mβ / ((q : ℝ) ^ 2) := by
      have hid : β - (r : ℝ) / (q : ℝ) = ((q : ℝ) * β - (r : ℝ)) / (q : ℝ) := by
        field_simp [hq_pos_r.ne']
      rw [hid, abs_div, abs_of_pos hq_pos_r]
      calc
        |(q : ℝ) * β - (r : ℝ)| / (q : ℝ) ≤ (Mβ / (q : ℝ)) / (q : ℝ) :=
          div_le_div_of_nonneg_right hr_dist hq_pos_r.le
        _ = Mβ / ((q : ℝ) ^ 2) := by rw [div_div, sq]
    have hqm_sq_le : (qm : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 :=
      pow_le_pow_left₀ hqm_pos_r.le hqm_le_q_r 2
    exact h1.trans (div_le_div_of_nonneg_left hMβ_pos.le (sq_pos_of_pos hqm_pos_r) hqm_sq_le)
  exact ⟨A', B', C', D', hA'_le, hB'_le, hC'_le, hD'_le, hdet', hden_ym, herr_final⟩

/-- Inverts a fixed homography `(A' y_m + B') / (C' y_m + D')` approximating `β` within
`Mβ / q_m²` infinitely often to produce `γ ∈ PGL₂(ℚ) · α` within `K / q_m²` of `y_m`. -/
private theorem mirror_homography_of_fixed_tuple
    {α β : ℝ} (hα : IsBadlyApproximable α) (hβ : IsRationalHomographyOf α β)
    {d : ℕ → ℤ} {b : ℕ} (hdb : Alphabet d b)
    {A' B' C' D' : ℤ} (hdet' : A' * D' - B' * C' ≠ 0)
    {Mβ : ℝ} (hMβ_pos : 0 < Mβ)
    (hfreq : ∃ᶠ m : ℕ in atTop,
      (C' : ℝ) * ((word d 0 m 0 1 : ℝ) / (word d 0 m 0 0 : ℝ)) + (D' : ℝ) ≠ 0 ∧
      |β - ((A' : ℝ) * ((word d 0 m 0 1 : ℝ) / (word d 0 m 0 0 : ℝ)) + (B' : ℝ)) /
        ((C' : ℝ) * ((word d 0 m 0 1 : ℝ) / (word d 0 m 0 0 : ℝ)) + (D' : ℝ))| ≤
        Mβ / ((word d 0 m 0 0 : ℝ) ^ 2)) :
    ∃ γ : ℝ, IsRationalHomographyOf α γ ∧ ∃ K : ℝ, 0 < K ∧
      ∃ᶠ m : ℕ in atTop,
        |γ - (word d 0 m 0 1 : ℝ) / (word d 0 m 0 0 : ℝ)| ≤
          K / ((word d 0 m 0 0 : ℝ) ^ 2) := by
  have hβ_irr : Irrational β := hβ.irrational hα.irrational
  have hdet_inv : (D' : ℚ) * (A' : ℚ) - (-(B' : ℚ)) * (-(C' : ℚ)) ≠ 0 := by
    have : D' * A' - (-B') * (-C') ≠ 0 := by intro hz; apply hdet'; linarith
    exact_mod_cast this
  have hden_γ : ((-(C' : ℚ) : ℚ) : ℝ) * β + ((A' : ℚ) : ℝ) ≠ 0 :=
    homography_denom_ne_zero hβ_irr hdet_inv
  have hden_γ' : -(C' : ℝ) * β + (A' : ℝ) ≠ 0 := by simpa using hden_γ
  let γ : ℝ := ((D' : ℝ) * β - (B' : ℝ)) / (-(C' : ℝ) * β + (A' : ℝ))
  have hβγ : IsRationalHomographyOf β γ :=
    ⟨(D' : ℚ), -(B' : ℚ), -(C' : ℚ), (A' : ℚ), hdet_inv, hden_γ, by
      dsimp [γ]; push_cast; ring⟩
  have hαγ : IsRationalHomographyOf α γ := hβ.trans hβγ
  let D_inv : ℝ := |-(C' : ℝ) * β + (A' : ℝ)|
  have hD_inv_pos : 0 < D_inv := abs_pos.mpr hden_γ'
  let K : ℝ := ((|(C' : ℝ)| + |(D' : ℝ)| + 1) * Mβ) / D_inv
  have hK_pos : 0 < K := by positivity
  refine ⟨γ, hαγ, K, hK_pos, ?_⟩
  refine hfreq.mono fun m hm => ?_
  rcases hm with ⟨hden_ym, herr_ym⟩
  set qm : ℤ := word d 0 m 0 0
  set qm1 : ℤ := word d 0 m 0 1
  let ym : ℝ := (qm1 : ℝ) / (qm : ℝ)
  have hqm_pos : (0 : ℝ) < (qm : ℝ) := by
    have := word_00_one_le_of_one_le (fun i => (hdb i).1) 0 m
    exact_mod_cast (by omega : 0 < qm)
  have hym_nn : 0 ≤ ym :=
    div_nonneg (by exact_mod_cast hdb.nonneg 0 m 0 1) hqm_pos.le
  have hym_le1 : ym ≤ 1 := by
    dsimp [ym]
    rw [div_le_one hqm_pos]
    exact_mod_cast hdb.entry_le 0 m 0 1
  have hCym_ub : |(C' : ℝ) * ym + (D' : ℝ)| ≤ |(C' : ℝ)| + |(D' : ℝ)| + 1 := by
    have ht : |(C' : ℝ) * ym + (D' : ℝ)| ≤ |(C' : ℝ)| * |ym| + |(D' : ℝ)| := by
      simpa [abs_mul] using abs_add_le ((C' : ℝ) * ym) (D' : ℝ)
    rw [abs_of_nonneg hym_nn] at ht
    have hC1 : |(C' : ℝ)| * ym ≤ |(C' : ℝ)| * 1 :=
      mul_le_mul_of_nonneg_left hym_le1 (abs_nonneg _)
    linarith
  have hγ_sub : γ - ym =
      (((C' : ℝ) * ym + (D' : ℝ)) *
        (β - ((A' : ℝ) * ym + (B' : ℝ)) / ((C' : ℝ) * ym + (D' : ℝ)))) /
      (-(C' : ℝ) * β + (A' : ℝ)) := by
    dsimp [γ]
    rw [eq_div_iff hden_γ']
    calc
      (((D' : ℝ) * β - (B' : ℝ)) / (-(C' : ℝ) * β + (A' : ℝ)) - ym) * (-(C' : ℝ) * β + (A' : ℝ))
          = (((D' : ℝ) * β - (B' : ℝ)) / (-(C' : ℝ) * β + (A' : ℝ))) * (-(C' : ℝ) * β + (A' : ℝ)) -
              ym * (-(C' : ℝ) * β + (A' : ℝ)) := by ring
      _ = ((D' : ℝ) * β - (B' : ℝ)) - ym * (-(C' : ℝ) * β + (A' : ℝ)) := by
            rw [div_mul_cancel₀ _ hden_γ']
      _ = ((C' : ℝ) * ym + (D' : ℝ)) * β - ((A' : ℝ) * ym + (B' : ℝ)) := by ring
      _ = ((C' : ℝ) * ym + (D' : ℝ)) * β -
            (((A' : ℝ) * ym + (B' : ℝ)) / ((C' : ℝ) * ym + (D' : ℝ))) * ((C' : ℝ) * ym + (D' : ℝ)) := by
            rw [div_mul_cancel₀ _ hden_ym]
      _ = ((C' : ℝ) * ym + (D' : ℝ)) *
            (β - ((A' : ℝ) * ym + (B' : ℝ)) / ((C' : ℝ) * ym + (D' : ℝ))) := by ring
  calc
    |γ - ym| = (|(C' : ℝ) * ym + (D' : ℝ)| *
        |β - ((A' : ℝ) * ym + (B' : ℝ)) / ((C' : ℝ) * ym + (D' : ℝ))|) / D_inv := by
      rw [hγ_sub, abs_div, abs_mul]
    _ ≤ ((|(C' : ℝ)| + |(D' : ℝ)| + 1) * (Mβ / ((qm : ℝ) ^ 2))) / D_inv := by
      refine div_le_div_of_nonneg_right ?_ hD_inv_pos.le
      exact mul_le_mul hCym_ub herr_ym (abs_nonneg _) (by positivity)
    _ = K / ((qm : ℝ) ^ 2) := by
      dsimp [K]; ring

/-- Direction `(i) → (iv)`: if a non-quadratic `α ∈ Bad` admits some `ℚ`-linearly independent
rational homography `β` with `QuadraticLittlewoodBounded α β`, then some invertible rational
homography `γ` of `α` satisfies `|γ - q_{m-1} / q_m| ≤ K / q_m²` for infinitely many `m`. -/
theorem exists_mirror_homography_of_independent_homography {α : ℝ}
    (hα : IsBadlyApproximable α) (hnonquad : Nonquadratic α)
    {β : ℝ} (hβ : IsRationalHomographyOf α β)
    (hli : LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ))
    (hql : QuadraticLittlewoodBounded α β) :
    ∃ γ : ℝ, IsRationalHomographyOf α γ ∧ ∃ K : ℝ, 0 < K ∧
      ∃ᶠ m : ℕ in atTop,
        |γ - (word (gaussD (α - (⌊α⌋ : ℝ))) 0 m 0 1 : ℝ) /
          (word (gaussD (α - (⌊α⌋ : ℝ))) 0 m 0 0 : ℝ)| ≤
          K / ((word (gaussD (α - (⌊α⌋ : ℝ))) 0 m 0 0 : ℝ) ^ 2) := by
  set x₀ : ℝ := α - (⌊α⌋ : ℝ)
  set d : ℕ → ℤ := gaussD x₀
  rcases alphabet_gaussD_of_isBadlyApproximable hα with ⟨b, hdb, hx₀_val⟩
  rcases hdb.exists_expansion with ⟨x, hx⟩
  have hx0_eq : x 0 = x₀ := (hx.value_eq hdb).symm.trans hx₀_val.symm
  have hx₀_nonquad : Nonquadratic x₀ := (nonquadratic_sub_int_iff α ⌊α⌋).mpr hnonquad
  have hx₀β : IsRationalHomographyOf x₀ β := (IsRationalHomographyOf.sub_int α ⌊α⌋).symm.trans hβ
  rcases hx₀β.exists_int_coeffs with ⟨A, B, C, D, hdet, hden, hβ_eq⟩
  have hli_x₀ : LinearIndependent ℚ (![1, x₀, β] : Fin 3 → ℝ) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hsum
    have hx0_0 : (![1, x₀, β] : Fin 3 → ℝ) 0 = 1 := rfl
    have hx0_1 : (![1, x₀, β] : Fin 3 → ℝ) 1 = x₀ := rfl
    have hx0_2 : (![1, x₀, β] : Fin 3 → ℝ) 2 = β := rfl
    rw [Fin.sum_univ_three, hx0_0, hx0_1, hx0_2] at hsum
    simp only [Rat.smul_def] at hsum
    let g' : Fin 3 → ℚ := ![g 0 - g 1 * (⌊α⌋ : ℚ), g 1, g 2]
    have hsum' : ∑ i : Fin 3, g' i • (![1, α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]
      have ha0 : (![1, α, β] : Fin 3 → ℝ) 0 = 1 := rfl
      have ha1 : (![1, α, β] : Fin 3 → ℝ) 1 = α := rfl
      have ha2 : (![1, α, β] : Fin 3 → ℝ) 2 = β := rfl
      have hg'0 : g' 0 = g 0 - g 1 * (⌊α⌋ : ℚ) := rfl
      have hg'1 : g' 1 = g 1 := rfl
      have hg'2 : g' 2 = g 2 := rfl
      rw [ha0, ha1, ha2, hg'0, hg'1, hg'2]
      simp only [Rat.smul_def]
      push_cast
      have hx₀_def : x₀ = α - (⌊α⌋ : ℝ) := rfl
      rw [hx₀_def] at hsum
      linarith
    have hg'z := hli g' hsum'
    have hg1 : g 1 = 0 := hg'z 1
    have hg2 : g 2 = 0 := hg'z 2
    have hg0 : g 0 = 0 := by
      have h0 := hg'z 0
      change g 0 - g 1 * (⌊α⌋ : ℚ) = 0 at h0
      rw [hg1, zero_mul, sub_zero] at h0
      exact h0
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hC_ne : C ≠ 0 := by
    have hrat_det : (A : ℚ) * (D : ℚ) - (B : ℚ) * (C : ℚ) ≠ 0 := by exact_mod_cast hdet
    have hiff := linearIndependent_homography_iff hx₀_nonquad hrat_det
    have hli' : LinearIndependent ℚ
        (![1, x₀, (((A : ℚ) : ℝ) * x₀ + ((B : ℚ) : ℝ)) / (((C : ℚ) : ℝ) * x₀ + ((D : ℚ) : ℝ))] :
          Fin 3 → ℝ) := by
      have hβ_rat : (((A : ℚ) : ℝ) * x₀ + ((B : ℚ) : ℝ)) / (((C : ℚ) : ℝ) * x₀ + ((D : ℚ) : ℝ)) = β := by
        simpa using hβ_eq.symm
      rw [hβ_rat]; exact hli_x₀
    exact Int.cast_ne_zero.mp (hiff.mp hli')
  have hβ_bad : IsBadlyApproximable β := hβ.isBadlyApproximable hα
  rcases hα with ⟨cα, hcα, hα_lb⟩
  rcases hβ_bad with ⟨cβ, hcβ, hβ_lb⟩
  rcases hql with ⟨C₀_raw, hql_seq⟩
  let C₀ : ℝ := max C₀_raw 1
  have hC₀_pos : 0 < C₀ := lt_max_of_lt_right zero_lt_one
  let Mα : ℝ := C₀ / cβ
  have hMα_pos : 0 < Mα := div_pos hC₀_pos hcβ
  let Mβ : ℝ := C₀ / cα
  have hMβ_pos : 0 < Mβ := div_pos hC₀_pos hcα
  let Umax : ℤ := (⌈Mα⌉₊ : ℤ) + (b : ℤ) + 2
  let F_uv : Finset (ℤ × ℤ) := Finset.Icc (-Umax) Umax ×ˢ Finset.Icc (-Umax) Umax
  let Smax : ℤ := ((F_uv.sup fun p => (p.1.gcdA p.2).natAbs + (p.1.gcdB p.2).natAbs : ℕ) : ℤ) + 1
  have hSmax_pos : 1 ≤ Smax := by dsimp [Smax]; omega
  have hSmax_bound : ∀ u v : ℤ, |u| ≤ Umax → |v| ≤ Umax → |u.gcdA v| + |-u.gcdB v| ≤ Smax := by
    intro u v hu hv
    have hmem : (u, v) ∈ F_uv := by
      simp only [F_uv, Finset.mem_product, Finset.mem_Icc]
      exact ⟨abs_le.mp hu, abs_le.mp hv⟩
    have hsup := Finset.le_sup
      (f := fun p : ℤ × ℤ => (p.1.gcdA p.2).natAbs + (p.1.gcdB p.2).natAbs) hmem
    have h1 : |u.gcdA v| = ((u.gcdA v).natAbs : ℤ) := Int.abs_eq_natAbs _
    have h2 : |-u.gcdB v| = ((u.gcdB v).natAbs : ℤ) := by rw [abs_neg]; exact Int.abs_eq_natAbs _
    have hsup_z : ((u.gcdA v).natAbs : ℤ) + ((u.gcdB v).natAbs : ℤ) ≤
        ((F_uv.sup fun p => (p.1.gcdA p.2).natAbs + (p.1.gcdB p.2).natAbs : ℕ) : ℤ) := by
      exact_mod_cast hsup
    dsimp [Smax]; linarith
  let denX₀ : ℝ := |(C : ℝ) * x₀ + (D : ℝ)|
  have hdenX₀_pos : 0 < denX₀ := abs_pos.mpr hden
  let Kmax_real : ℝ := denX₀ * Mβ + |(C : ℝ) * β - (A : ℝ)| * Mα + |(C : ℝ)|
  let Kmax : ℤ := (⌈Kmax_real⌉₊ : ℤ) + 1
  have hKmax_pos : 1 ≤ Kmax := by dsimp [Kmax]; omega
  have hKmax_ge : Kmax_real ≤ (Kmax : ℝ) := by
    have := Nat.le_ceil Kmax_real; dsimp [Kmax]; push_cast; linarith
  let Hmax_real : ℝ := |(C : ℝ)| * ((2 * (Umax : ℝ) + 1) * |β| + 1) +
    (2 * (Umax : ℝ) + 1) * (Smax : ℝ) * (Kmax : ℝ)
  let Hmax : ℤ := (⌈Hmax_real⌉₊ : ℤ) + 1
  have hHmax_pos : 1 ≤ Hmax := by dsimp [Hmax]; omega
  have hHmax_ge : Hmax_real ≤ (Hmax : ℝ) := by
    have := Nat.le_ceil Hmax_real; dsimp [Hmax]; push_cast; linarith
  let Bmax : ℤ := (|C| + 1) * (2 * Umax + 1) * (Hmax + Kmax) * (Umax + Smax)
  let I_B : Finset ℤ := Finset.Icc (-Bmax) Bmax
  let F₄ : Finset (ℤ × ℤ × ℤ × ℤ) := I_B ×ˢ (I_B ×ˢ (I_B ×ˢ I_B))
  have hfreq_T : ∃ᶠ m : ℕ in atTop, ∃ T ∈ F₄,
      T.1 * T.2.2.2 - T.2.1 * T.2.2.1 ≠ 0 ∧
      (T.2.2.1 : ℝ) * ((word d 0 m 0 1 : ℝ) / (word d 0 m 0 0 : ℝ)) + (T.2.2.2 : ℝ) ≠ 0 ∧
      |β - ((T.1 : ℝ) * ((word d 0 m 0 1 : ℝ) / (word d 0 m 0 0 : ℝ)) + (T.2.1 : ℝ)) /
        ((T.2.2.1 : ℝ) * ((word d 0 m 0 1 : ℝ) / (word d 0 m 0 0 : ℝ)) + (T.2.2.2 : ℝ))| ≤
        Mβ / ((word d 0 m 0 0 : ℝ) ^ 2) := by
    rw [Filter.frequently_atTop]
    intro M₀
    let Q_m0 : ℕ := (word d 0 (max M₀ 1 + 1) 0 0).toNat + 1
    let thresh_num : ℝ :=
      (2 * (Umax : ℝ) + 1) ^ 2 * |(C : ℝ)| * |((A * D - B * C : ℤ) : ℝ)| + |(C : ℝ)| + 1
    let Q_k0 : ℕ := ⌈thresh_num / denX₀⌉₊ + 1
    rcases hql_seq (max Q_m0 Q_k0) with ⟨q, hq_ge, hq_prod⟩
    have hq_1 : 1 ≤ q := (le_max_right _ 1).trans hq_ge
    have hq_Qm0 : Q_m0 ≤ q := (le_trans (le_max_left Q_m0 Q_k0) (le_max_left _ 1)).trans hq_ge
    have hq_Qk0 : Q_k0 ≤ q := (le_trans (le_max_right Q_m0 Q_k0) (le_max_left _ 1)).trans hq_ge
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hfl_q : nearestIntDist ((q : ℝ) * α) = nearestIntDist ((q : ℝ) * x₀) := by
      have hα_eq : α = x₀ + (⌊α⌋ : ℝ) := (sub_add_cancel α (⌊α⌋ : ℝ)).symm
      rw [hα_eq, mul_add,
        show (q : ℝ) * (⌊α⌋ : ℝ) = (((q : ℤ) * ⌊α⌋ : ℤ) : ℝ) by push_cast; rfl,
        nearestIntDist_add_int]
    have hprod_C₀ : (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * x₀) * nearestIntDist ((q : ℝ) * β) ≤ C₀ := by
      rw [← hfl_q]; exact hq_prod.trans (le_max_left C₀_raw 1)
    set p : ℤ := round ((q : ℝ) * x₀)
    set r : ℤ := round ((q : ℝ) * β)
    have hp_dist : |(q : ℝ) * x₀ - (p : ℝ)| ≤ Mα / (q : ℝ) := by
      have hlb_β : cβ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * β) := hβ_lb q hq_1
      have hnn1 : 0 ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * x₀) :=
        mul_nonneg (Nat.cast_nonneg q) (nearestIntDist_nonneg _)
      have h1 : ((q : ℝ) * nearestIntDist ((q : ℝ) * x₀)) * cβ ≤ C₀ := by
        calc
          ((q : ℝ) * nearestIntDist ((q : ℝ) * x₀)) * cβ
              ≤ ((q : ℝ) * nearestIntDist ((q : ℝ) * x₀)) * ((q : ℝ) * nearestIntDist ((q : ℝ) * β)) :=
                mul_le_mul_of_nonneg_left hlb_β hnn1
          _ = (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * x₀) * nearestIntDist ((q : ℝ) * β) := by ring
          _ ≤ C₀ := hprod_C₀
      have h2 : (q : ℝ) * |(q : ℝ) * x₀ - (p : ℝ)| ≤ Mα := (le_div_iff₀ hcβ).mpr h1
      exact (le_div_iff₀' hq_pos_r).mpr h2
    have hr_dist : |(q : ℝ) * β - (r : ℝ)| ≤ Mβ / (q : ℝ) := by
      have hlb_α : cα ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * x₀) := by
        rw [← hfl_q]; exact hα_lb q hq_1
      have hnn2 : 0 ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * β) :=
        mul_nonneg (Nat.cast_nonneg q) (nearestIntDist_nonneg _)
      have h1 : ((q : ℝ) * nearestIntDist ((q : ℝ) * β)) * cα ≤ C₀ := by
        calc
          ((q : ℝ) * nearestIntDist ((q : ℝ) * β)) * cα
              ≤ ((q : ℝ) * nearestIntDist ((q : ℝ) * β)) * ((q : ℝ) * nearestIntDist ((q : ℝ) * x₀)) :=
                mul_le_mul_of_nonneg_left hlb_α hnn2
          _ = (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * x₀) * nearestIntDist ((q : ℝ) * β) := by ring
          _ ≤ C₀ := hprod_C₀
      have h2 : (q : ℝ) * |(q : ℝ) * β - (r : ℝ)| ≤ Mβ := (le_div_iff₀ hcα).mpr h1
      exact (le_div_iff₀' hq_pos_r).mpr h2
    have hp_half : |(q : ℝ) * x₀ - (p : ℝ)| ≤ 1 / 2 := nearestIntDist_le_half _
    have hr_half : |(q : ℝ) * β - (r : ℝ)| ≤ 1 / 2 := nearestIntDist_le_half _
    have hq_large : (2 * (Umax : ℝ) + 1) ^ 2 * |(C : ℝ)| * |((A * D - B * C : ℤ) : ℝ)| + |(C : ℝ)| <
        (q : ℝ) * denX₀ := by
      have h1 : thresh_num / denX₀ ≤ (⌈thresh_num / denX₀⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈thresh_num / denX₀⌉₊ : ℝ) < (q : ℝ) := by
        have : ⌈thresh_num / denX₀⌉₊ < q := Nat.lt_of_succ_le hq_Qk0
        exact_mod_cast this
      have h3 : thresh_num < (q : ℝ) * denX₀ := (div_lt_iff₀ hdenX₀_pos).mp (h1.trans_lt h2)
      dsimp [thresh_num] at h3
      linarith
    have hex_m : ∃ m : ℕ, (q : ℤ) < word d 0 (m + 1) 0 0 := by
      have ht := Expansion.q_tends hdb 0
      rcases (Filter.tendsto_atTop.mp ht ((q : ℝ) + 1)).exists with ⟨K, hK⟩
      refine ⟨K, ?_⟩
      have hm : word d 0 K 0 0 ≤ word d 0 (K + 1) 0 0 := hdb.col_mono 0 K 0
      have hqeq : (ContinuedFractions.q d 0 K : ℝ) = (word d 0 K 0 0 : ℝ) := by
        simp [ContinuedFractions.q, product]
      have hlt : (q : ℝ) < (word d 0 (K + 1) 0 0 : ℝ) := by
        have : (word d 0 K 0 0 : ℝ) ≤ (word d 0 (K + 1) 0 0 : ℝ) := by exact_mod_cast hm
        linarith
      exact_mod_cast hlt
    classical
    let m : ℕ := Nat.find hex_m
    have hm_gt : (q : ℤ) < word d 0 (m + 1) 0 0 := Nat.find_spec hex_m
    have hm_le : word d 0 m 0 0 ≤ (q : ℤ) := by
      cases hb_m : m with
      | zero =>
        simp only [word_zero, Matrix.one_apply_eq]
        exact_mod_cast hq_1
      | succ m' =>
        have hnot : ¬ (q : ℤ) < word d 0 (m' + 1) 0 0 :=
          Nat.find_min hex_m (by omega : m' < m)
        omega
    have hm_ge_max : max M₀ 1 ≤ m := by
      by_contra hlt_m
      have hle_next : m + 1 ≤ max M₀ 1 + 1 := by omega
      have hmono : word d 0 (m + 1) 0 0 ≤ word d 0 (max M₀ 1 + 1) 0 0 := hdb.mono 0 hle_next
      have hw_nn : 0 ≤ word d 0 (max M₀ 1 + 1) 0 0 := hdb.nonneg 0 _ 0 0
      have htoNat : ((word d 0 (max M₀ 1 + 1) 0 0).toNat : ℤ) = word d 0 (max M₀ 1 + 1) 0 0 :=
        Int.toNat_of_nonneg hw_nn
      have hqz_ge : word d 0 (max M₀ 1 + 1) 0 0 + 1 ≤ (q : ℤ) := by
        have h1 : (Q_m0 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq_Qm0
        have h2 : (Q_m0 : ℤ) = ((word d 0 (max M₀ 1 + 1) 0 0).toNat : ℤ) + 1 :=
          Nat.cast_add_one _
        linarith
      linarith
    have hm_ge_M₀ : M₀ ≤ m := (le_max_left M₀ 1).trans hm_ge_max
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one ((le_max_right M₀ 1).trans hm_ge_max)
    have herr_all := hx.errors hdb 0 m
    have hq_cast : (ContinuedFractions.q d 0 m : ℝ) = (word d 0 m 0 0 : ℝ) := by
      simp [ContinuedFractions.q, product]
    have herr0 : |x₀ * (word d 0 m 0 0 : ℝ) - (word d 0 m 1 0 : ℝ)| ≤ (word d 0 m 0 0 : ℝ)⁻¹ := by
      have h0 := herr_all.1; rw [hx0_eq, hq_cast] at h0; exact h0
    have herr1 : |x₀ * (word d 0 m 0 1 : ℝ) - (word d 0 m 1 1 : ℝ)| ≤ (word d 0 m 0 0 : ℝ)⁻¹ := by
      have h1 := herr_all.2; rw [hx0_eq, hq_cast] at h1; exact h1
    rcases homography_bezout_step hdb hdet hC_ne hden hβ_eq hMα_pos hMβ_pos
      (le_refl Umax) hSmax_pos hSmax_bound hKmax_ge hKmax_pos hHmax_ge hHmax_pos
      hm_pos hq_1 hm_le hm_gt herr0 herr1 hp_dist hr_dist hp_half hr_half hq_large
      with ⟨A', B', C', D', hA', hB', hC', hD', hdet', hden_ym, herr_ym⟩
    refine ⟨m, hm_ge_M₀, (A', B', C', D'), ?_, hdet', hden_ym, herr_ym⟩
    simp only [F₄, I_B, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp hA', abs_le.mp hB', abs_le.mp hC', abs_le.mp hD'⟩
  rcases frequently_exists_mem_finset hfreq_T with ⟨⟨A', B', C', D'⟩, _, hfreq_fixed⟩
  have hdet' : A' * D' - B' * C' ≠ 0 := by
    rcases (Filter.frequently_atTop.mp hfreq_fixed 0) with ⟨_, _, hd, _⟩
    exact hd
  exact mirror_homography_of_fixed_tuple
    ⟨cα, hcα, hα_lb⟩ hβ hdb hdet' hMβ_pos (hfreq_fixed.mono fun m hm => hm.2)

/-! ## Section 4: Headline Theorem 1 — Four-Way Characterization and Palindromic Corollary -/

/-- **Headline Theorem 1 (Exact `PGL₂(ℚ)` All-or-Nothing Rigidity and Mirror-Homography
Characterization on `Bad`)**:
For every non-quadratic `α ∈ Bad` with canonical fractional-part continued fraction
`d = gaussD (α - ⌊α⌋)`, the following four statements are mutually equivalent:
1. There exists a `ℚ`-linearly independent invertible rational homography `β` of `α` with
   `liminf_{q → ∞} q² · ‖q α‖ · ‖q β‖ < +∞`;
2. Every invertible rational homography `β` of `α` satisfies
   `liminf_{q → ∞} q² · ‖q α‖ · ‖q β‖ < +∞`;
3. The reciprocal pair `(α, α⁻¹)` satisfies `liminf_{q → ∞} q² · ‖q α‖ · ‖q α⁻¹‖ < +∞`;
4. There exist an invertible rational homography `γ` of `α` and `K > 0` such that
   `|γ - q_{m-1} / q_m| ≤ K / q_m²` for infinitely many `m ∈ ℕ`. -/
theorem homography_quadraticLittlewood_characterization {α : ℝ}
    (hα : IsBadlyApproximable α) (hnonquad : Nonquadratic α) :
    let P₁ := ∃ β : ℝ, IsRationalHomographyOf α β ∧
      LinearIndependent ℚ (![1, α, β] : Fin 3 → ℝ) ∧ QuadraticLittlewoodBounded α β
    let P₂ := ∀ β : ℝ, IsRationalHomographyOf α β → QuadraticLittlewoodBounded α β
    let P₃ := QuadraticLittlewoodBounded α α⁻¹
    let P₄ := ∃ γ : ℝ, IsRationalHomographyOf α γ ∧ ∃ K : ℝ, 0 < K ∧
      ∃ᶠ m : ℕ in atTop,
        |γ - (word (gaussD (α - (⌊α⌋ : ℝ))) 0 m 0 1 : ℝ) /
          (word (gaussD (α - (⌊α⌋ : ℝ))) 0 m 0 0 : ℝ)| ≤
          K / ((word (gaussD (α - (⌊α⌋ : ℝ))) 0 m 0 0 : ℝ) ^ 2)
    (P₁ ↔ P₂) ∧ (P₂ ↔ P₃) ∧ (P₃ ↔ P₄) := by
  intro P₁ P₂ P₃ P₄
  have hα_ne : α ≠ 0 := hα.irrational.ne_zero
  have hinv_hom : IsRationalHomographyOf α α⁻¹ := IsRationalHomographyOf.inv hα_ne
  have hinv_li : LinearIndependent ℚ (![1, α, α⁻¹] : Fin 3 → ℝ) := by
    have hdet : (0 : ℚ) * 0 - 1 * 1 ≠ 0 := by norm_num
    have hiff := (linearIndependent_homography_iff hnonquad hdet).mpr one_ne_zero
    simpa [one_div] using hiff
  have h14 : P₁ → P₄ := by
    rintro ⟨β, hβ, hli, hql⟩
    exact exists_mirror_homography_of_independent_homography hα hnonquad hβ hli hql
  have h42 : P₄ → P₂ := by
    rintro ⟨γ, hγ, K, hK, hfreq⟩ β hβ
    exact quadraticLittlewoodBounded_of_mirror_homography hα hγ hK hfreq hβ
  have h23 : P₂ → P₃ := fun h2 => h2 α⁻¹ hinv_hom
  have h31 : P₃ → P₁ := fun h3 => ⟨α⁻¹, hinv_hom, hinv_li, h3⟩
  exact ⟨⟨fun h1 => h42 (h14 h1), fun h2 => h31 (h23 h2)⟩,
    ⟨h23, fun h3 => h42 (h14 (h31 h3))⟩,
    ⟨fun h3 => h14 (h31 h3), fun h4 => h23 (h42 h4)⟩⟩

/-- **Palindromic Continued-Fraction Orbit Theorem** (generalizing Theorem 6 of
Adamczewski–Bugeaud, J. London Math. Soc. **73** (2006), p. 365):
If `α ∈ Bad` has canonical fractional-part continued fraction `d = gaussD (α - ⌊α⌋)` beginning
in infinitely many palindromes, then *every* invertible rational homography `β` of `α` lies in
`Bad` and satisfies `QuadraticLittlewoodBounded α β`. -/
theorem palindromic_prefix_quadraticLittlewood_homography {α : ℝ}
    (hα : IsBadlyApproximable α)
    (hpal : ∃ᶠ m : ℕ in atTop, ∀ i < m,
      gaussD (α - (⌊α⌋ : ℝ)) i = gaussD (α - (⌊α⌋ : ℝ)) (m - 1 - i))
    {β : ℝ} (hβ : IsRationalHomographyOf α β) :
    IsBadlyApproximable β ∧ QuadraticLittlewoodBounded α β := by
  refine ⟨hβ.isBadlyApproximable hα, ?_⟩
  set x₀ : ℝ := α - (⌊α⌋ : ℝ)
  set d : ℕ → ℤ := gaussD x₀
  rcases alphabet_gaussD_of_isBadlyApproximable hα with ⟨b, hdb, hx₀_val⟩
  rcases hdb.exists_expansion with ⟨x, hx⟩
  have hx0_eq : x 0 = x₀ := (hx.value_eq hdb).symm.trans hx₀_val.symm
  have hγ : IsRationalHomographyOf α x₀ := IsRationalHomographyOf.sub_int α ⌊α⌋
  refine quadraticLittlewoodBounded_of_mirror_homography hα hγ zero_lt_one ?_ hβ
  refine hpal.mono fun m hm => ?_
  have hrev := center_rev_eq_ratio (d := d) (d' := d) hm
  have hcl := hx.close hdb 0 m
  have hq_eq : (ContinuedFractions.q d 0 m : ℝ) = (word d 0 m 0 0 : ℝ) := by
    simp [ContinuedFractions.q, product]
  rw [hx0_eq, hrev, hq_eq, inv_pow, ← one_div] at hcl
  exact hcl

end TruthMines.QuadraticLittlewood
