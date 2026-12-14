/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.QuadraticLittlewood.RecurrentReversalTree

/-!
# Strict Separation Between Adamczewski–Bugeaud Question 2 and Rational-Homography Pairs

Establishes **Headline Theorem 3**, constructing an explicit recurrent non-quadratic badly
approximable number `sepVal ∈ (0, 1) ∩ Bad₃` (`sepStage` / `sepD`) that strictly separates
Question 2 of Boris Adamczewski and Yann Bugeaud (*J. London Math. Soc.* **73** (2006), 355–366)
from their Section 4 rational-homography (`PGL₂(ℚ)`) construction:

1. **Complete failure of all independent rational homographies
   (`sepVal_no_independent_homography_quadraticLittlewood`,
   `sepVal_not_quadraticLittlewood_inv`)**:
   Every `ℚ`-linearly independent rational homography `β = (A · sepVal + B) / (C · sepVal + D)`
   (in particular `β = sepVal⁻¹`) satisfies `¬ QuadraticLittlewoodBounded sepVal β`, i.e.,
   `liminf_{q → ∞} q² · ‖q · sepVal‖ · ‖q · β‖ = +∞`.
2. **Simultaneous continuum-cardinality success in `Bad₃` with constant `≤ 1`
   (`homography_question2_strict_separation`)**:
   Nevertheless, the set of `ℚ`-linearly independent witnesses `β ∈ (0, 1) ∩ Bad₃` achieving
   `∀ N, ∃ q ≥ max N 1, q² · ‖q · sepVal‖ · ‖q · β‖ ≤ 1` has exact cardinality
   **`Cardinal.continuum`**.

The obstruction combines Headline Theorem 1 (`homography_quadraticLittlewood_characterization`)
with a simultaneous `ℚ(√5)` vs. `ℚ(√13)` resultant lower bound (`M² - 65 Δ² ≠ 0` by mod-5
infinite descent) across the lacunary block hierarchy
`U_{j+1} = U_j ++ 1^{L_j} ++ 3^{L_j} ++ U_j ++ 3^{L_j}`.
-/

set_option autoImplicit false

namespace TruthMines.QuadraticLittlewood

open Cardinal Filter Matrix TruthMines.LittlewoodConjecture TruthMines.ContinuedFractions

/-! ## Section 1: Nonquadraticity Preservation and Resultant / Mod-5 Arithmetic Lemmas -/

/-- `Nonquadratic` is invariant under every invertible rational homography `PGL₂(ℚ)`. -/
theorem IsRationalHomographyOf.nonquadratic {α β : ℝ}
    (hα : Nonquadratic α) (h : IsRationalHomographyOf α β) : Nonquadratic β := by
  rcases h with ⟨A, B, C, D, hdet, hden, hβ⟩
  intro r s t hpoly
  have hmul : ((r * D ^ 2 + s * B * D + t * B ^ 2 : ℚ) : ℝ) +
      ((2 * r * C * D + s * (A * D + B * C) + 2 * t * A * B : ℚ) : ℝ) * α +
      ((r * C ^ 2 + s * A * C + t * A ^ 2 : ℚ) : ℝ) * α ^ 2 = 0 := by
    have h1 : ((r : ℝ) + (s : ℝ) * β + (t : ℝ) * β ^ 2) * ((C : ℝ) * α + (D : ℝ)) ^ 2 = 0 := by
      rw [hpoly, zero_mul]
    have hβm : β * ((C : ℝ) * α + (D : ℝ)) = (A : ℝ) * α + (B : ℝ) := by
      rw [hβ]; exact div_mul_cancel₀ _ hden
    have h2 : ((r : ℝ) + (s : ℝ) * β + (t : ℝ) * β ^ 2) * ((C : ℝ) * α + (D : ℝ)) ^ 2 =
        (r : ℝ) * ((C : ℝ) * α + (D : ℝ)) ^ 2 +
          (s : ℝ) * (β * ((C : ℝ) * α + (D : ℝ))) * ((C : ℝ) * α + (D : ℝ)) +
          (t : ℝ) * (β * ((C : ℝ) * α + (D : ℝ))) ^ 2 := by ring
    rw [h2, hβm] at h1
    push_cast
    linarith
  rcases hα _ _ _ hmul with ⟨hc0, hc1, hc2⟩
  have hΔ2 : (A * D - B * C) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  have hr : r = 0 := by
    have hid : (A * D - B * C) ^ 2 * r =
        A ^ 2 * (r * D ^ 2 + s * B * D + t * B ^ 2) -
        A * B * (2 * r * C * D + s * (A * D + B * C) + 2 * t * A * B) +
        B ^ 2 * (r * C ^ 2 + s * A * C + t * A ^ 2) := by ring
    have hz : (A * D - B * C) ^ 2 * r = 0 := by rw [hid, hc0, hc1, hc2]; ring
    exact (mul_eq_zero.mp hz).resolve_left hΔ2
  have ht : t = 0 := by
    have hid : (A * D - B * C) ^ 2 * t =
        C ^ 2 * (r * D ^ 2 + s * B * D + t * B ^ 2) -
        C * D * (2 * r * C * D + s * (A * D + B * C) + 2 * t * A * B) +
        D ^ 2 * (r * C ^ 2 + s * A * C + t * A ^ 2) := by ring
    have hz : (A * D - B * C) ^ 2 * t = 0 := by rw [hid, hc0, hc1, hc2]; ring
    exact (mul_eq_zero.mp hz).resolve_left hΔ2
  have hs : s = 0 := by
    have hid : (A * D - B * C) ^ 2 * s =
        -2 * A * C * (r * D ^ 2 + s * B * D + t * B ^ 2) +
        (A * D + B * C) * (2 * r * C * D + s * (A * D + B * C) + 2 * t * A * B) -
        2 * B * D * (r * C ^ 2 + s * A * C + t * A ^ 2) := by ring
    have hz : (A * D - B * C) ^ 2 * s = 0 := by rw [hid, hc0, hc1, hc2]; ring
    exact (mul_eq_zero.mp hz).resolve_left hΔ2
  exact ⟨hr, hs, ht⟩

/-- Exact quadratic resultant identity: for `E y₁² + F y₁ + G = 0` (`E ≠ 0`) with conjugate root
`y₂ = -F / E - y₁` and `P(y) = A y² + B y + C`,
`4 E² P(y₁) P(y₂) = (2 A G - B F + 2 C E)² - (B² - 4 A C)(F² - 4 E G)`. -/
theorem resultant_quad_identity (A B C E F G y₁ : ℝ)
    (hQ : E * y₁ ^ 2 + F * y₁ + G = 0) (hE : E ≠ 0) :
    let P := fun y => A * y ^ 2 + B * y + C
    let y₂ := -F / E - y₁
    4 * E ^ 2 * P y₁ * P y₂ =
      (2 * A * G - B * F + 2 * C * E) ^ 2 - (B ^ 2 - 4 * A * C) * (F ^ 2 - 4 * E * G) := by
  intro P y₂
  have hEy1_sq : E * y₁ ^ 2 = -F * y₁ - G := by linarith
  have hEy₂ : E * y₂ = -F - E * y₁ := by dsimp [y₂]; field_simp [hE]
  have hQ₂ : E * y₂ ^ 2 + F * y₂ + G = 0 := by
    apply mul_left_cancel₀ hE
    calc
      E * (E * y₂ ^ 2 + F * y₂ + G) = (E * y₂) ^ 2 + F * (E * y₂) + E * G := by ring
      _ = (-F - E * y₁) ^ 2 + F * (-F - E * y₁) + E * G := by rw [hEy₂]
      _ = E * (E * y₁ ^ 2 + F * y₁ + G) := by ring
      _ = E * 0 := by rw [hQ, mul_zero]
  have hEy2_sq : E * y₂ ^ 2 = -F * y₂ - G := by linarith
  have hEP1 : E * P y₁ = (B * E - A * F) * y₁ + (C * E - A * G) := by
    calc E * P y₁ = A * (E * y₁ ^ 2) + B * E * y₁ + C * E := by dsimp [P]; ring
      _ = A * (-F * y₁ - G) + B * E * y₁ + C * E := by rw [hEy1_sq]
      _ = (B * E - A * F) * y₁ + (C * E - A * G) := by ring
  have hEP2 : E ^ 2 * P y₂ = (B * E - A * F) * (-F - E * y₁) + E * (C * E - A * G) := by
    have h2 : E * P y₂ = (B * E - A * F) * y₂ + (C * E - A * G) := by
      calc E * P y₂ = A * (E * y₂ ^ 2) + B * E * y₂ + C * E := by dsimp [P]; ring
        _ = A * (-F * y₂ - G) + B * E * y₂ + C * E := by rw [hEy2_sq]
        _ = (B * E - A * F) * y₂ + (C * E - A * G) := by ring
    calc E ^ 2 * P y₂ = E * (E * P y₂) := by ring
      _ = (B * E - A * F) * (E * y₂) + E * (C * E - A * G) := by rw [h2]; ring
      _ = (B * E - A * F) * (-F - E * y₁) + E * (C * E - A * G) := by rw [hEy₂]
  apply mul_left_cancel₀ hE
  calc
    E * (4 * E ^ 2 * P y₁ * P y₂) = 4 * (E * P y₁) * (E ^ 2 * P y₂) := by ring
    _ = 4 * ((B * E - A * F) * y₁ + (C * E - A * G)) *
          ((B * E - A * F) * (-F - E * y₁) + E * (C * E - A * G)) := by rw [hEP1, hEP2]
    _ = -4 * (B * E - A * F) ^ 2 * (E * y₁ ^ 2) +
          4 * ((B * E - A * F) * (E * (C * E - A * G)) - (B * E - A * F) ^ 2 * F -
            (C * E - A * G) * (B * E - A * F) * E) * y₁ +
          4 * (C * E - A * G) * (E * (C * E - A * G) - (B * E - A * F) * F) := by ring
    _ = -4 * (B * E - A * F) ^ 2 * (-F * y₁ - G) +
          4 * ((B * E - A * F) * (E * (C * E - A * G)) - (B * E - A * F) ^ 2 * F -
            (C * E - A * G) * (B * E - A * F) * E) * y₁ +
          4 * (C * E - A * G) * (E * (C * E - A * G) - (B * E - A * F) * F) := by rw [hEy1_sq]
    _ = E * ((2 * A * G - B * F + 2 * C * E) ^ 2 - (B ^ 2 - 4 * A * C) * (F ^ 2 - 4 * E * G)) := by ring

/-- `65` is irrational-square-free: `M² ≠ 65 Δ²` for every `M : ℤ` and `Δ ≠ 0`. -/
theorem sq_ne_65_mul_sq_int {M Δ : ℤ} (hΔ : Δ ≠ 0) : M ^ 2 ≠ 65 * Δ ^ 2 := by
  have hnat : ∀ (n : ℕ), 1 ≤ n → ∀ M' : ℤ, M' ^ 2 ≠ 65 * (n : ℤ) ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1 M' hEq
      have hM_div : M' = 5 * (M' / 5) + M' % 5 := by omega
      have hM5 : M' % 5 = 0 := by
        set r := M' % 5
        have hsub : M' ^ 2 = r * r + 5 * (5 * (M' / 5) ^ 2 + 2 * (M' / 5) * r) := by
          conv_lhs => rw [hM_div]
          ring
        have hdiv5 : (r * r) % 5 = 0 := by
          have : r * r + 5 * (5 * (M' / 5) ^ 2 + 2 * (M' / 5) * r) = 5 * (13 * (n : ℤ) ^ 2) := by
            linarith
          omega
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases this with h | h | h | h | h <;> rw [h] at hdiv5 <;> omega
      let M₁ : ℤ := M' / 5
      have hM_eq : M' = 5 * M₁ := by dsimp [M₁]; omega
      have h5M1 : 5 * M₁ ^ 2 = 13 * (n : ℤ) ^ 2 := by rw [hM_eq] at hEq; linarith
      have hn_div : (n : ℤ) = 5 * ((n : ℤ) / 5) + (n : ℤ) % 5 := by omega
      have hn5 : (n : ℤ) % 5 = 0 := by
        set r := (n : ℤ) % 5
        have hsub : 13 * (n : ℤ) ^ 2 = 13 * (r * r) +
            5 * (65 * ((n : ℤ) / 5) ^ 2 + 26 * ((n : ℤ) / 5) * r) := by
          conv_lhs => rw [hn_div]
          ring
        have hdiv5 : (13 * (r * r)) % 5 = 0 := by
          have : 13 * (r * r) + 5 * (65 * ((n : ℤ) / 5) ^ 2 + 26 * ((n : ℤ) / 5) * r) =
              5 * M₁ ^ 2 := by linarith
          omega
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases this with h | h | h | h | h <;> rw [h] at hdiv5 <;> omega
      have hn5_nat : n % 5 = 0 := by exact_mod_cast hn5
      let n₁ : ℕ := n / 5
      have hn_eq : n = 5 * n₁ := by dsimp [n₁]; omega
      have hEq1 : M₁ ^ 2 = 65 * (n₁ : ℤ) ^ 2 := by
        have hn_z : (n : ℤ) = 5 * (n₁ : ℤ) := by exact_mod_cast hn_eq
        rw [hn_z] at h5M1
        linarith
      exact ih n₁ (by omega) (by omega) M₁ hEq1
  have h1 : 1 ≤ Δ.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hΔ)
  have hsq : (Δ.natAbs : ℤ) ^ 2 = Δ ^ 2 := Int.natAbs_pow_two Δ
  rw [← hsq]
  exact hnat Δ.natAbs h1 M

/-- `q² - 3 q q' - q'² ≠ 0` whenever `(q, q')` is a row of a `GL₂(ℤ)` matrix (`p' q - p q' = ±1`). -/
theorem denom13_ne_zero (q q' p p' ε : ℤ) (hdet : p' * q - p * q' = ε) (hε : ε * ε = 1) :
    q ^ 2 - 3 * q * q' - q' ^ 2 ≠ 0 := by
  intro hzero
  have hq : q = 5 * (q / 5) + q % 5 := by omega
  have hq' : q' = 5 * (q' / 5) + q' % 5 := by omega
  set r := q % 5; set s := q' % 5
  have hmod : (r * r + 2 * r * s + 4 * s * s) % 5 = 0 := by
    have h2 : q ^ 2 - 3 * q * q' - q' ^ 2 + 5 * (q * q' + q' ^ 2) =
        (r * r + 2 * r * s + 4 * s * s) +
        5 * (5 * (q / 5) ^ 2 + 2 * (q / 5) * r + 10 * (q / 5) * (q' / 5) +
          2 * (q / 5) * s + 2 * r * (q' / 5) + 20 * (q' / 5) ^ 2 + 8 * (q' / 5) * s) := by
      conv_lhs => rw [hq, hq']
      ring
    have : (r * r + 2 * r * s + 4 * s * s) +
        5 * (5 * (q / 5) ^ 2 + 2 * (q / 5) * r + 10 * (q / 5) * (q' / 5) +
          2 * (q / 5) * s + 2 * r * (q' / 5) + 20 * (q' / 5) ^ 2 + 8 * (q' / 5) * s) =
        5 * (q * q' + q' ^ 2) := by linarith
    omega
  have hrs0 : r = 0 ∧ s = 0 := by
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hr_cases with hr | hr | hr | hr | hr <;>
      rcases hs_cases with hs | hs | hs | hs | hs <;>
      rw [hr, hs] at hmod <;> omega
  have hq_eq : q = 5 * (q / 5) := by omega
  have hq'_eq : q' = 5 * (q' / 5) := by omega
  have hε5 : 5 * (p' * (q / 5) - p * (q' / 5)) = ε := by
    calc 5 * (p' * (q / 5) - p * (q' / 5)) = p' * (5 * (q / 5)) - p * (5 * (q' / 5)) := by ring
      _ = p' * q - p * q' := by rw [← hq_eq, ← hq'_eq]
      _ = ε := hdet
  set k := p' * (q / 5) - p * (q' / 5)
  have : 25 * (k * k) = 1 := by rw [← hε5] at hε; linarith
  have hk0 : 0 ≤ k * k := mul_self_nonneg k
  omega

/-- Exponential continuant lower bound: if `Alphabet d' 3` and `2 * T ≤ n`, then
`(4 : ℝ) ^ T ≤ (word d' 0 n 0 0 : ℝ) ^ 2`. -/
theorem four_pow_le_word_sq {d' : ℕ → ℤ} (hd' : Alphabet d' 3) {T n : ℕ} (hTn : 2 * T ≤ n) :
    (4 : ℝ) ^ T ≤ ((word d' 0 n 0 0 : ℝ) ^ 2) := by
  have hmono : word d' 0 (2 * T) 0 0 ≤ word d' 0 n 0 0 := hd'.mono 0 hTn
  have hlow : (2 : ℤ) ^ ((2 * T) / 2) ≤ word d' 0 (2 * T) 0 0 := hd'.lower 0 (2 * T)
  have hdiv : (2 * T) / 2 = T := Nat.mul_div_right T zero_lt_two
  rw [hdiv] at hlow
  have hle_z : (2 : ℤ) ^ T ≤ word d' 0 n 0 0 := hlow.trans hmono
  have hle_r : (2 : ℝ) ^ T ≤ (word d' 0 n 0 0 : ℝ) := by exact_mod_cast hle_z
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ T) hle_r 2
  have h4 : ((2 : ℝ) ^ T) ^ 2 = (4 : ℝ) ^ T := by
    rw [← pow_mul, mul_comm T 2, pow_mul]
    norm_num
  rwa [h4] at hsq

/-! ## Section 2: Quadratic Irrationals `[0; pref, 1̅]` (`Δ = 5`) and `[0; pref, 3̅]` (`Δ = 13`) -/

/-- The purely periodic continued fraction `[0; c, c, …]` (`1 ≤ c ≤ 3`) satisfies
`φ² + c · φ - 1 = 0`. -/
theorem const_cf_quad_eq {c : ℤ} (hc1 : 1 ≤ c) (hc3 : c ≤ 3) :
    (value (fun _ : ℕ => c)) ^ 2 + (c : ℝ) * value (fun _ : ℕ => c) - 1 = 0 := by
  have halph : Alphabet (fun _ : ℕ => c) 3 := fun _ => ⟨hc1, hc3⟩
  rcases halph.exists_expansion with ⟨x, hx⟩
  have hv : value (fun _ : ℕ => c) = x 0 := hx.value_eq halph
  have htail : Expansion (fun _ : ℕ => c) (ContinuedFractions.tail x 1) := hx.tail 1
  have heq : x = ContinuedFractions.tail x 1 := hx.unique halph htail
  have hx1 : x 1 = x 0 := by
    have := congrFun heq 0
    simpa [ContinuedFractions.tail] using this.symm
  have hst := hx.step 0
  rw [zero_add, hx1] at hst
  rw [hv]
  linarith

/-- If `d_ξ` agrees with `d` on `[0, n)` and equals `1` for `i ≥ n` (`Alphabet d 3`), then for any
integer homography `γ_ξ = ((A : ℝ) * value d_ξ + (B : ℝ)) / ((C : ℝ) * value d_ξ + (D : ℝ))` with
`(C : ℝ) * value d_ξ + (D : ℝ) ≠ 0`, `γ_ξ` satisfies an explicit integer quadratic equation
`a y² + b y + c = 0` with discriminant `b² - 4 a c = 5 (A D - B C)²` and coefficients bounded by
`6 (|A| + |B| + |C| + |D| + 1)² · q_n(d)²`. -/
theorem homography_tail_one_quad {d : ℕ → ℤ} (hd : Alphabet d 3) (n : ℕ)
    {A B C D : ℤ} (hden_ξ : (C : ℝ) * value (fun i => if i < n then d i else 1) + (D : ℝ) ≠ 0) :
    let d_ξ : ℕ → ℤ := fun i => if i < n then d i else 1
    let γ_ξ : ℝ := ((A : ℝ) * value d_ξ + (B : ℝ)) / ((C : ℝ) * value d_ξ + (D : ℝ))
    let Qz : ℤ := word d 0 n 0 0
    let H : ℝ := |(A : ℝ)| + |(B : ℝ)| + |(C : ℝ)| + |(D : ℝ)| + 1
    ∃ a b c : ℤ,
      (a : ℝ) * γ_ξ ^ 2 + (b : ℝ) * γ_ξ + (c : ℝ) = 0 ∧
      b ^ 2 - 4 * a * c = 5 * (A * D - B * C) ^ 2 ∧
      |(a : ℝ)| ≤ 6 * H ^ 2 * (Qz : ℝ) ^ 2 ∧
      |(b : ℝ)| ≤ 6 * H ^ 2 * (Qz : ℝ) ^ 2 ∧
      |(c : ℝ)| ≤ 6 * H ^ 2 * (Qz : ℝ) ^ 2 := by
  intro d_ξ γ_ξ Qz H
  have hd_ξ : Alphabet d_ξ 3 := fun i => by
    dsimp [d_ξ]; split_ifs
    · exact hd i
    · exact ⟨le_refl 1, by decide⟩
  have hd1 : Alphabet (fun _ : ℕ => (1 : ℤ)) 3 := fun _ => ⟨by norm_num, by norm_num⟩
  rcases hd_ξ.exists_expansion with ⟨z, hz⟩
  rcases hd1.exists_expansion with ⟨x1, hx1⟩
  have hξ_eq : value d_ξ = z 0 := hz.value_eq hd_ξ
  have hφ1_eq : value (fun _ : ℕ => (1 : ℤ)) = x1 0 := hx1.value_eq hd1
  set φ1 : ℝ := value (fun _ : ℕ => (1 : ℤ))
  have hφ1_quad : φ1 ^ 2 + φ1 - 1 = 0 := by
    simpa using const_cf_quad_eq (c := 1) (le_refl 1) (by decide)
  have htail_d : ContinuedFractions.tail d_ξ n = (fun _ : ℕ => (1 : ℤ)) := by
    funext k; simp [ContinuedFractions.tail, d_ξ]
  have hzn_eq : z n = φ1 := by
    have hzt : Expansion (ContinuedFractions.tail d_ξ n) (ContinuedFractions.tail z n) := hz.tail n
    rw [htail_d] at hzt
    have hu := hzt.unique hd1 hx1
    have h0 := congrFun hu 0
    simpa [ContinuedFractions.tail, ← hφ1_eq] using h0
  have hw_eq : word d_ξ 0 n = word d 0 n :=
    word_congr (fun t ht => by simp [d_ξ, ht])
  have htr := hz.transfer 0 n
  rw [zero_add, hw_eq, ← hξ_eq, hzn_eq] at htr
  set Q : ℤ := word d 0 n 0 0
  set Q' : ℤ := word d 0 n 0 1
  set P : ℤ := word d 0 n 1 0
  set P' : ℤ := word d 0 n 1 1
  have hQ_den_pos : (0 : ℝ) < (Q : ℝ) + (Q' : ℝ) * φ1 := by
    have hQ1 : (0 : ℝ) < (Q : ℝ) := by
      have := word_00_one_le_of_one_le (fun i => (hd i).1) 0 n
      exact_mod_cast (by omega : 0 < Q)
    have hQ'0 : (0 : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hd.nonneg 0 n 0 1
    have hφ1_pos : 0 < φ1 := by rw [hφ1_eq]; exact expansion_pos hx1 0
    nlinarith
  have hξ_frac : value d_ξ = ((P' : ℝ) * φ1 + (P : ℝ)) / ((Q' : ℝ) * φ1 + (Q : ℝ)) := by
    rw [eq_div_iff (by linarith : (Q' : ℝ) * φ1 + (Q : ℝ) ≠ 0)]
    linarith
  let u₁ : ℤ := A * P' + B * Q'
  let u₀ : ℤ := A * P + B * Q
  let v₁ : ℤ := C * P' + D * Q'
  let v₀ : ℤ := C * P + D * Q
  have hv_den_eq : (v₁ : ℝ) * φ1 + (v₀ : ℝ) =
      ((C : ℝ) * value d_ξ + (D : ℝ)) * ((Q' : ℝ) * φ1 + (Q : ℝ)) := by
    rw [hξ_frac]; dsimp [v₁, v₀]; push_cast
    have hne : (Q' : ℝ) * φ1 + (Q : ℝ) ≠ 0 := by linarith
    calc
      ((C : ℝ) * (P' : ℝ) + (D : ℝ) * (Q' : ℝ)) * φ1 + ((C : ℝ) * (P : ℝ) + (D : ℝ) * (Q : ℝ))
          = (C : ℝ) * ((P' : ℝ) * φ1 + (P : ℝ)) + (D : ℝ) * ((Q' : ℝ) * φ1 + (Q : ℝ)) := by ring
      _ = (C : ℝ) * (((P' : ℝ) * φ1 + (P : ℝ)) / ((Q' : ℝ) * φ1 + (Q : ℝ)) *
            ((Q' : ℝ) * φ1 + (Q : ℝ))) + (D : ℝ) * ((Q' : ℝ) * φ1 + (Q : ℝ)) := by
            rw [div_mul_cancel₀ _ hne]
      _ = ((C : ℝ) * (((P' : ℝ) * φ1 + (P : ℝ)) / ((Q' : ℝ) * φ1 + (Q : ℝ))) + (D : ℝ)) *
            ((Q' : ℝ) * φ1 + (Q : ℝ)) := by ring
  have hu_num_eq : (u₁ : ℝ) * φ1 + (u₀ : ℝ) =
      ((A : ℝ) * value d_ξ + (B : ℝ)) * ((Q' : ℝ) * φ1 + (Q : ℝ)) := by
    rw [hξ_frac]; dsimp [u₁, u₀]; push_cast
    have hne : (Q' : ℝ) * φ1 + (Q : ℝ) ≠ 0 := by linarith
    calc
      ((A : ℝ) * (P' : ℝ) + (B : ℝ) * (Q' : ℝ)) * φ1 + ((A : ℝ) * (P : ℝ) + (B : ℝ) * (Q : ℝ))
          = (A : ℝ) * ((P' : ℝ) * φ1 + (P : ℝ)) + (B : ℝ) * ((Q' : ℝ) * φ1 + (Q : ℝ)) := by ring
      _ = (A : ℝ) * (((P' : ℝ) * φ1 + (P : ℝ)) / ((Q' : ℝ) * φ1 + (Q : ℝ)) *
            ((Q' : ℝ) * φ1 + (Q : ℝ))) + (B : ℝ) * ((Q' : ℝ) * φ1 + (Q : ℝ)) := by
            rw [div_mul_cancel₀ _ hne]
      _ = ((A : ℝ) * (((P' : ℝ) * φ1 + (P : ℝ)) / ((Q' : ℝ) * φ1 + (Q : ℝ))) + (B : ℝ)) *
            ((Q' : ℝ) * φ1 + (Q : ℝ)) := by ring
  have hQne : (Q' : ℝ) * φ1 + (Q : ℝ) ≠ 0 := by linarith
  have hγ_rel : ((v₁ : ℝ) * γ_ξ - (u₁ : ℝ)) * φ1 = (u₀ : ℝ) - (v₀ : ℝ) * γ_ξ := by
    have hγ_eq : γ_ξ = ((u₁ : ℝ) * φ1 + (u₀ : ℝ)) / ((v₁ : ℝ) * φ1 + (v₀ : ℝ)) := by
      rw [hu_num_eq, hv_den_eq, mul_div_mul_right _ _ hQne]
    have hvne : (v₁ : ℝ) * φ1 + (v₀ : ℝ) ≠ 0 := by
      rw [hv_den_eq]; exact mul_ne_zero hden_ξ hQne
    have hm := (eq_div_iff hvne).mp hγ_eq
    linarith
  let a : ℤ := v₀ ^ 2 - v₀ * v₁ - v₁ ^ 2
  let b : ℤ := -2 * u₀ * v₀ + u₀ * v₁ + u₁ * v₀ + 2 * u₁ * v₁
  let c : ℤ := u₀ ^ 2 - u₀ * u₁ - u₁ ^ 2
  have hroot : (a : ℝ) * γ_ξ ^ 2 + (b : ℝ) * γ_ξ + (c : ℝ) = 0 := by
    dsimp [a, b, c]; push_cast
    calc
      ((v₀ : ℝ) ^ 2 - (v₀ : ℝ) * (v₁ : ℝ) - (v₁ : ℝ) ^ 2) * γ_ξ ^ 2 +
          (-2 * (u₀ : ℝ) * (v₀ : ℝ) + (u₀ : ℝ) * (v₁ : ℝ) + (u₁ : ℝ) * (v₀ : ℝ) + 2 * (u₁ : ℝ) * (v₁ : ℝ)) * γ_ξ +
          ((u₀ : ℝ) ^ 2 - (u₀ : ℝ) * (u₁ : ℝ) - (u₁ : ℝ) ^ 2)
          = ((u₀ : ℝ) - (v₀ : ℝ) * γ_ξ) ^ 2 +
              ((u₀ : ℝ) - (v₀ : ℝ) * γ_ξ) * ((v₁ : ℝ) * γ_ξ - (u₁ : ℝ)) -
              ((v₁ : ℝ) * γ_ξ - (u₁ : ℝ)) ^ 2 := by ring
      _ = (((v₁ : ℝ) * γ_ξ - (u₁ : ℝ)) * φ1) ^ 2 +
            (((v₁ : ℝ) * γ_ξ - (u₁ : ℝ)) * φ1) * ((v₁ : ℝ) * γ_ξ - (u₁ : ℝ)) -
            ((v₁ : ℝ) * γ_ξ - (u₁ : ℝ)) ^ 2 := by rw [← hγ_rel]
      _ = ((v₁ : ℝ) * γ_ξ - (u₁ : ℝ)) ^ 2 * (φ1 ^ 2 + φ1 - 1) := by ring
      _ = 0 := by rw [hφ1_quad, mul_zero]
  have hdisc : b ^ 2 - 4 * a * c = 5 * (A * D - B * C) ^ 2 := by
    have hdetW : Q * P' - Q' * P = (-1 : ℤ) ^ n := by
      have hw := word_det d 0 n; rw [det_fin_two] at hw; exact hw
    have hεsq : ((-1 : ℤ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    have huv : u₁ * v₀ - u₀ * v₁ = (A * D - B * C) * (Q * P' - Q' * P) := by
      dsimp [u₁, u₀, v₁, v₀]; ring
    calc
      b ^ 2 - 4 * a * c = 5 * (u₁ * v₀ - u₀ * v₁) ^ 2 := by dsimp [a, b, c]; ring
      _ = 5 * ((A * D - B * C) ^ 2 * ((-1 : ℤ) ^ n) ^ 2) := by rw [huv, hdetW]; ring
      _ = 5 * (A * D - B * C) ^ 2 := by rw [hεsq, mul_one]
  have hW_le : ∀ r s : Fin 2, |(word d 0 n r s : ℝ)| ≤ (Qz : ℝ) := by
    intro r s
    rw [abs_of_nonneg (by exact_mod_cast hd.nonneg 0 n r s)]
    exact_mod_cast hd.entry_le 0 n r s
  have hQz_nn : (0 : ℝ) ≤ (Qz : ℝ) := by exact_mod_cast hd.nonneg 0 n 0 0
  have hH_nn : 0 ≤ H := by dsimp [H]; positivity
  have hu1_le : |(u₁ : ℝ)| ≤ H * (Qz : ℝ) := by
    dsimp [u₁]; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hW_le 1 1) (abs_nonneg (A : ℝ))
    have h2 := mul_le_mul_of_nonneg_left (hW_le 0 1) (abs_nonneg (B : ℝ))
    have h3 : (|(A : ℝ)| + |(B : ℝ)|) * (Qz : ℝ) ≤ H * (Qz : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [H]; linarith [abs_nonneg (C : ℝ), abs_nonneg (D : ℝ)]) hQz_nn
    linarith
  have hu0_le : |(u₀ : ℝ)| ≤ H * (Qz : ℝ) := by
    dsimp [u₀]; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hW_le 1 0) (abs_nonneg (A : ℝ))
    have h2 := mul_le_mul_of_nonneg_left (hW_le 0 0) (abs_nonneg (B : ℝ))
    have h3 : (|(A : ℝ)| + |(B : ℝ)|) * (Qz : ℝ) ≤ H * (Qz : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [H]; linarith [abs_nonneg (C : ℝ), abs_nonneg (D : ℝ)]) hQz_nn
    linarith
  have hv1_le : |(v₁ : ℝ)| ≤ H * (Qz : ℝ) := by
    dsimp [v₁]; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hW_le 1 1) (abs_nonneg (C : ℝ))
    have h2 := mul_le_mul_of_nonneg_left (hW_le 0 1) (abs_nonneg (D : ℝ))
    have h3 : (|(C : ℝ)| + |(D : ℝ)|) * (Qz : ℝ) ≤ H * (Qz : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [H]; linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)]) hQz_nn
    linarith
  have hv0_le : |(v₀ : ℝ)| ≤ H * (Qz : ℝ) := by
    dsimp [v₀]; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hW_le 1 0) (abs_nonneg (C : ℝ))
    have h2 := mul_le_mul_of_nonneg_left (hW_le 0 0) (abs_nonneg (D : ℝ))
    have h3 : (|(C : ℝ)| + |(D : ℝ)|) * (Qz : ℝ) ≤ H * (Qz : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [H]; linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)]) hQz_nn
    linarith
  have hprod_bound : ∀ x y : ℝ, |x| ≤ H * (Qz : ℝ) → |y| ≤ H * (Qz : ℝ) →
      |x * y| ≤ H ^ 2 * (Qz : ℝ) ^ 2 := by
    intro x y hx hy
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg y) (mul_nonneg hH_nn hQz_nn)).trans_eq (by ring)
  have ha_le : |(a : ℝ)| ≤ 6 * H ^ 2 * (Qz : ℝ) ^ 2 := by
    dsimp [a]; push_cast
    have ht1 := abs_sub ((v₀ : ℝ) ^ 2 - (v₀ : ℝ) * (v₁ : ℝ)) ((v₁ : ℝ) ^ 2)
    have ht2 := abs_sub ((v₀ : ℝ) ^ 2) ((v₀ : ℝ) * (v₁ : ℝ))
    have p1 := hprod_bound (v₀ : ℝ) (v₀ : ℝ) hv0_le hv0_le
    have p2 := hprod_bound (v₀ : ℝ) (v₁ : ℝ) hv0_le hv1_le
    have p3 := hprod_bound (v₁ : ℝ) (v₁ : ℝ) hv1_le hv1_le
    rw [← sq] at p1 p3
    have hnn : 0 ≤ H ^ 2 * (Qz : ℝ) ^ 2 := by positivity
    linarith
  have hc_le : |(c : ℝ)| ≤ 6 * H ^ 2 * (Qz : ℝ) ^ 2 := by
    dsimp [c]; push_cast
    have ht1 := abs_sub ((u₀ : ℝ) ^ 2 - (u₀ : ℝ) * (u₁ : ℝ)) ((u₁ : ℝ) ^ 2)
    have ht2 := abs_sub ((u₀ : ℝ) ^ 2) ((u₀ : ℝ) * (u₁ : ℝ))
    have p1 := hprod_bound (u₀ : ℝ) (u₀ : ℝ) hu0_le hu0_le
    have p2 := hprod_bound (u₀ : ℝ) (u₁ : ℝ) hu0_le hu1_le
    have p3 := hprod_bound (u₁ : ℝ) (u₁ : ℝ) hu1_le hu1_le
    rw [← sq] at p1 p3
    have hnn : 0 ≤ H ^ 2 * (Qz : ℝ) ^ 2 := by positivity
    linarith
  have hb_le : |(b : ℝ)| ≤ 6 * H ^ 2 * (Qz : ℝ) ^ 2 := by
    dsimp [b]; push_cast
    have p1 := hprod_bound (u₀ : ℝ) (v₀ : ℝ) hu0_le hv0_le
    have p2 := hprod_bound (u₀ : ℝ) (v₁ : ℝ) hu0_le hv1_le
    have p3 := hprod_bound (u₁ : ℝ) (v₀ : ℝ) hu1_le hv0_le
    have p4 := hprod_bound (u₁ : ℝ) (v₁ : ℝ) hu1_le hv1_le
    have ht1 := abs_add_le
      (-2 * (u₀ : ℝ) * (v₀ : ℝ) + (u₀ : ℝ) * (v₁ : ℝ) + (u₁ : ℝ) * (v₀ : ℝ))
      (2 * (u₁ : ℝ) * (v₁ : ℝ))
    have ht2 := abs_add_le
      (-2 * (u₀ : ℝ) * (v₀ : ℝ) + (u₀ : ℝ) * (v₁ : ℝ))
      ((u₁ : ℝ) * (v₀ : ℝ))
    have ht3 := abs_add_le (-2 * (u₀ : ℝ) * (v₀ : ℝ)) ((u₀ : ℝ) * (v₁ : ℝ))
    have hm1 : |-2 * (u₀ : ℝ) * (v₀ : ℝ)| = 2 * |(u₀ : ℝ) * (v₀ : ℝ)| := by
      rw [show -2 * (u₀ : ℝ) * (v₀ : ℝ) = (-2 : ℝ) * ((u₀ : ℝ) * (v₀ : ℝ)) by ring, abs_mul]
      norm_num
    have hm4 : |2 * (u₁ : ℝ) * (v₁ : ℝ)| = 2 * |(u₁ : ℝ) * (v₁ : ℝ)| := by
      rw [show 2 * (u₁ : ℝ) * (v₁ : ℝ) = (2 : ℝ) * ((u₁ : ℝ) * (v₁ : ℝ)) by ring, abs_mul]
      norm_num
    linarith
  exact ⟨a, b, c, hroot, hdisc, ha_le, hb_le, hc_le⟩

/-- If `d_θ` reverses `(d 0, …, d (m' - 1))` on `[0, m')` (`m' ≤ n`, `Alphabet d 3`) and equals
`3` for `i ≥ m'`, then `θ = value d_θ ∈ (0, 1)` satisfies an integer quadratic equation
`e θ² + f θ + g = 0` with `e ≠ 0`, discriminant `f² - 4 e g = 13`, and
`|e|, |f|, |g| ≤ 10 · q_n(d)²`. -/
theorem reversed_tail_three_quad {d : ℕ → ℤ} (hd : Alphabet d 3) {m' n : ℕ} (hmn : m' ≤ n) :
    let d_θ : ℕ → ℤ := fun i => if i < m' then d (m' - 1 - i) else 3
    let θ : ℝ := value d_θ
    let Qz : ℤ := word d 0 n 0 0
    ∃ e f g : ℤ,
      e ≠ 0 ∧
      0 < θ ∧ θ < 1 ∧
      (e : ℝ) * θ ^ 2 + (f : ℝ) * θ + (g : ℝ) = 0 ∧
      f ^ 2 - 4 * e * g = 13 ∧
      |(e : ℝ)| ≤ 10 * (Qz : ℝ) ^ 2 ∧
      |(f : ℝ)| ≤ 10 * (Qz : ℝ) ^ 2 ∧
      |(g : ℝ)| ≤ 10 * (Qz : ℝ) ^ 2 := by
  intro d_θ θ Qz
  have hd_θ : Alphabet d_θ 3 := fun i => by
    dsimp [d_θ]; split_ifs
    · exact hd _
    · exact ⟨by decide, le_refl 3⟩
  have hd3 : Alphabet (fun _ : ℕ => (3 : ℤ)) 3 := fun _ => ⟨by norm_num, by norm_num⟩
  rcases hd_θ.exists_expansion with ⟨z, hz⟩
  rcases hd3.exists_expansion with ⟨x3, hx3⟩
  have hθ_eq : θ = z 0 := hz.value_eq hd_θ
  have hθ_pos : 0 < θ := by rw [hθ_eq]; exact expansion_pos hz 0
  have hθ_lt1 : θ < 1 := by rw [hθ_eq]; exact expansion_lt_one hz hd_θ 0
  have hφ3_eq : value (fun _ : ℕ => (3 : ℤ)) = x3 0 := hx3.value_eq hd3
  set φ3 : ℝ := value (fun _ : ℕ => (3 : ℤ))
  have hφ3_quad : φ3 ^ 2 + 3 * φ3 - 1 = 0 := by
    simpa using const_cf_quad_eq (c := 3) (by decide) (le_refl 3)
  have htail_d : ContinuedFractions.tail d_θ m' = (fun _ : ℕ => (3 : ℤ)) := by
    funext k; simp [ContinuedFractions.tail, d_θ]
  have hzm_eq : z m' = φ3 := by
    have hzt : Expansion (ContinuedFractions.tail d_θ m') (ContinuedFractions.tail z m') := hz.tail m'
    rw [htail_d] at hzt
    have hu := hzt.unique hd3 hx3
    have h0 := congrFun hu 0
    simpa [ContinuedFractions.tail, ← hφ3_eq] using h0
  have htr := hz.transfer 0 m'
  rw [zero_add, ← hθ_eq, hzm_eq] at htr
  set q : ℤ := word d_θ 0 m' 0 0
  set q' : ℤ := word d_θ 0 m' 0 1
  set p : ℤ := word d_θ 0 m' 1 0
  set p' : ℤ := word d_θ 0 m' 1 1
  have hrel : ((q' : ℝ) * θ - (p' : ℝ)) * φ3 = (p : ℝ) - (q : ℝ) * θ := by linarith
  let e : ℤ := q ^ 2 - 3 * q * q' - q' ^ 2
  let f : ℤ := -2 * p * q + 3 * p * q' + 3 * p' * q + 2 * p' * q'
  let g : ℤ := p ^ 2 - 3 * p * p' - p' ^ 2
  have hdetW : p' * q - p * q' = (-1 : ℤ) ^ m' := by
    have hw := word_det d_θ 0 m'; rw [det_fin_two] at hw; linarith
  have hε2 : ((-1 : ℤ) ^ m') * ((-1 : ℤ) ^ m') = 1 := by
    rw [← mul_pow]; norm_num
  have he_ne : e ≠ 0 := denom13_ne_zero q q' p p' ((-1 : ℤ) ^ m') hdetW hε2
  have hroot : (e : ℝ) * θ ^ 2 + (f : ℝ) * θ + (g : ℝ) = 0 := by
    dsimp [e, f, g]; push_cast
    calc
      ((q : ℝ) ^ 2 - 3 * (q : ℝ) * (q' : ℝ) - (q' : ℝ) ^ 2) * θ ^ 2 +
          (-2 * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) * (q' : ℝ) + 3 * (p' : ℝ) * (q : ℝ) + 2 * (p' : ℝ) * (q' : ℝ)) * θ +
          ((p : ℝ) ^ 2 - 3 * (p : ℝ) * (p' : ℝ) - (p' : ℝ) ^ 2)
          = ((p : ℝ) - (q : ℝ) * θ) ^ 2 +
              3 * ((p : ℝ) - (q : ℝ) * θ) * ((q' : ℝ) * θ - (p' : ℝ)) -
              ((q' : ℝ) * θ - (p' : ℝ)) ^ 2 := by ring
      _ = (((q' : ℝ) * θ - (p' : ℝ)) * φ3) ^ 2 +
            3 * (((q' : ℝ) * θ - (p' : ℝ)) * φ3) * ((q' : ℝ) * θ - (p' : ℝ)) -
            ((q' : ℝ) * θ - (p' : ℝ)) ^ 2 := by rw [← hrel]
      _ = ((q' : ℝ) * θ - (p' : ℝ)) ^ 2 * (φ3 ^ 2 + 3 * φ3 - 1) := by ring
      _ = 0 := by rw [hφ3_quad, mul_zero]
  have hdisc : f ^ 2 - 4 * e * g = 13 := by
    calc
      f ^ 2 - 4 * e * g = 13 * (p' * q - p * q') ^ 2 := by dsimp [e, f, g]; ring
      _ = 13 * (((-1 : ℤ) ^ m') * ((-1 : ℤ) ^ m')) := by rw [hdetW, sq]
      _ = 13 := by rw [hε2, mul_one]
  have hrev : ∀ i < m', d_θ i = d (m' - 1 - i) := fun i hi => by simp [d_θ, hi]
  have htr_mat := word_rev_eq_transpose hrev
  have hq_le_Qz : q ≤ Qz := by
    have h00 : q = word d 0 m' 0 0 := by
      have := congrFun (congrFun htr_mat 0) 0
      simpa [q] using this
    rw [h00]
    exact hd.mono 0 hmn
  have hW_le : ∀ r s : Fin 2, |(word d_θ 0 m' r s : ℝ)| ≤ (Qz : ℝ) := by
    intro r s
    rw [abs_of_nonneg (by exact_mod_cast hd_θ.nonneg 0 m' r s)]
    exact_mod_cast (hd_θ.entry_le 0 m' r s).trans hq_le_Qz
  have hQz_nn : (0 : ℝ) ≤ (Qz : ℝ) := by exact_mod_cast hd.nonneg 0 n 0 0
  have hprod : ∀ r₁ s₁ r₂ s₂ : Fin 2,
      |(word d_θ 0 m' r₁ s₁ : ℝ) * (word d_θ 0 m' r₂ s₂ : ℝ)| ≤ (Qz : ℝ) ^ 2 := by
    intro r₁ s₁ r₂ s₂
    rw [abs_mul]
    exact (mul_le_mul (hW_le r₁ s₁) (hW_le r₂ s₂) (abs_nonneg _) hQz_nn).trans_eq (sq _).symm
  have he_le : |(e : ℝ)| ≤ 10 * (Qz : ℝ) ^ 2 := by
    dsimp [e]; push_cast
    have p1 := hprod 0 0 0 0; rw [← sq] at p1
    have p2 := hprod 0 0 0 1
    have p3 := hprod 0 1 0 1; rw [← sq] at p3
    have ht1 := abs_sub ((q : ℝ) ^ 2 - 3 * (q : ℝ) * (q' : ℝ)) ((q' : ℝ) ^ 2)
    have ht2 := abs_sub ((q : ℝ) ^ 2) (3 * (q : ℝ) * (q' : ℝ))
    have hm2 : |3 * (q : ℝ) * (q' : ℝ)| = 3 * |(q : ℝ) * (q' : ℝ)| := by
      rw [show 3 * (q : ℝ) * (q' : ℝ) = (3 : ℝ) * ((q : ℝ) * (q' : ℝ)) by ring, abs_mul]; norm_num
    linarith [sq_nonneg (Qz : ℝ)]
  have hg_le : |(g : ℝ)| ≤ 10 * (Qz : ℝ) ^ 2 := by
    dsimp [g]; push_cast
    have p1 := hprod 1 0 1 0; rw [← sq] at p1
    have p2 := hprod 1 0 1 1
    have p3 := hprod 1 1 1 1; rw [← sq] at p3
    have ht1 := abs_sub ((p : ℝ) ^ 2 - 3 * (p : ℝ) * (p' : ℝ)) ((p' : ℝ) ^ 2)
    have ht2 := abs_sub ((p : ℝ) ^ 2) (3 * (p : ℝ) * (p' : ℝ))
    have hm2 : |3 * (p : ℝ) * (p' : ℝ)| = 3 * |(p : ℝ) * (p' : ℝ)| := by
      rw [show 3 * (p : ℝ) * (p' : ℝ) = (3 : ℝ) * ((p : ℝ) * (p' : ℝ)) by ring, abs_mul]; norm_num
    linarith [sq_nonneg (Qz : ℝ)]
  have hf_le : |(f : ℝ)| ≤ 10 * (Qz : ℝ) ^ 2 := by
    dsimp [f]; push_cast
    have p1 := hprod 1 0 0 0
    have p2 := hprod 1 0 0 1
    have p3 := hprod 1 1 0 0
    have p4 := hprod 1 1 0 1
    have ht1 := abs_add_le
      (-2 * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) * (q' : ℝ) + 3 * (p' : ℝ) * (q : ℝ))
      (2 * (p' : ℝ) * (q' : ℝ))
    have ht2 := abs_add_le
      (-2 * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) * (q' : ℝ))
      (3 * (p' : ℝ) * (q : ℝ))
    have ht3 := abs_add_le (-2 * (p : ℝ) * (q : ℝ)) (3 * (p : ℝ) * (q' : ℝ))
    have hm1 : |-2 * (p : ℝ) * (q : ℝ)| = 2 * |(p : ℝ) * (q : ℝ)| := by
      rw [show -2 * (p : ℝ) * (q : ℝ) = (-2 : ℝ) * ((p : ℝ) * (q : ℝ)) by ring, abs_mul]; norm_num
    have hm2 : |3 * (p : ℝ) * (q' : ℝ)| = 3 * |(p : ℝ) * (q' : ℝ)| := by
      rw [show 3 * (p : ℝ) * (q' : ℝ) = (3 : ℝ) * ((p : ℝ) * (q' : ℝ)) by ring, abs_mul]; norm_num
    have hm3 : |3 * (p' : ℝ) * (q : ℝ)| = 3 * |(p' : ℝ) * (q : ℝ)| := by
      rw [show 3 * (p' : ℝ) * (q : ℝ) = (3 : ℝ) * ((p' : ℝ) * (q : ℝ)) by ring, abs_mul]; norm_num
    have hm4 : |2 * (p' : ℝ) * (q' : ℝ)| = 2 * |(p' : ℝ) * (q' : ℝ)| := by
      rw [show 2 * (p' : ℝ) * (q' : ℝ) = (2 : ℝ) * ((p' : ℝ) * (q' : ℝ)) by ring, abs_mul]; norm_num
    linarith [sq_nonneg (Qz : ℝ)]
  exact ⟨e, f, g, he_ne, hθ_pos, hθ_lt1, hroot, hdisc, he_le, hf_le, hg_le⟩

/-! ## Section 3: Explicit Lacunary Recurrent Witness `sepVal ∈ (0, 1) ∩ Bad₃` -/

/-- Recursive stage `(n_j, f_j)` of the lacunary recurrent sequence `sepD`:
`U_0 = [1, 2, 3]` and `U_{j+1} = U_j ++ 1^{L_j} ++ 3^{L_j} ++ U_j ++ 3^{L_j}`
with `R_j = 20 · q_{n_j}(U_j) + j + 10` and `L_j = 2 · R_j`. -/
def sepStage : ℕ → ℕ × (ℕ → ℤ)
  | 0 => (3, fun i => if i = 0 then 1 else if i = 1 then 2 else 3)
  | j + 1 =>
    let prev := sepStage j
    let nj := prev.1
    let fj := prev.2
    let Qj : ℕ := (word fj 0 nj 0 0).toNat
    let Rj : ℕ := 20 * Qj + j + 10
    let Lj : ℕ := 2 * Rj
    (2 * nj + 3 * Lj, fun i =>
      if i < nj then fj i
      else if i < nj + Lj then 1
      else if i < nj + 2 * Lj then 3
      else if i < 2 * nj + 2 * Lj then fj (i - (nj + 2 * Lj))
      else 3)

def sepLen (j : ℕ) : ℕ := (sepStage j).1
def sepFn (j : ℕ) : ℕ → ℤ := (sepStage j).2
def sepR (j : ℕ) : ℕ := 20 * (word (sepFn j) 0 (sepLen j) 0 0).toNat + j + 10
def sepL (j : ℕ) : ℕ := 2 * sepR j

theorem sepLen_zero : sepLen 0 = 3 := rfl

theorem sepLen_succ (j : ℕ) : sepLen (j + 1) = 2 * sepLen j + 3 * sepL j := rfl

theorem sepR_ge (j : ℕ) : j + 10 ≤ sepR j := by
  dsimp [sepR]; omega

theorem sepLen_ge_add_three : ∀ j : ℕ, j + 3 ≤ sepLen j
  | 0 => le_refl 3
  | j + 1 => by
    have ih := sepLen_ge_add_three j
    have hR := sepR_ge j
    rw [sepLen_succ]; dsimp [sepL]; omega

theorem sepLen_strictMono {j j' : ℕ} (hjj' : j < j') : sepLen j < sepLen j' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjj'
  clear hjj'
  induction d with
  | zero =>
    rw [Nat.add_zero, Nat.add_one, sepLen_succ]
    have := sepLen_ge_add_three j
    have := sepR_ge j
    dsimp [sepL]; omega
  | succ d ih =>
    refine ih.trans ?_
    have heq : j + (d + 1) + 1 = (j + d + 1) + 1 := by omega
    rw [heq]
    have h1 := sepLen_succ (j + d + 1)
    have h2 := sepLen_ge_add_three (j + d + 1)
    have h3 := sepR_ge (j + d + 1)
    dsimp [sepL] at h1
    omega

theorem sepFn_alphabet : ∀ j : ℕ, Alphabet (sepFn j) 3
  | 0 => fun i => by
    dsimp [sepFn, sepStage]
    split_ifs <;> omega
  | j + 1 => fun i => by
    have ih := sepFn_alphabet j
    change 1 ≤ (sepStage (j + 1)).2 i ∧ (sepStage (j + 1)).2 i ≤ 3
    dsimp [sepStage]
    split_ifs
    · exact ih _
    · omega
    · omega
    · exact ih _
    · omega

theorem sepFn_step_prefix (j : ℕ) {i : ℕ} (hi : i < sepLen j) :
    sepFn (j + 1) i = sepFn j i := by
  change (sepStage (j + 1)).2 i = sepFn j i
  dsimp [sepStage]
  change (if i < sepLen j then sepFn j i else _) = sepFn j i
  simp [hi]

theorem sepFn_coherent {j j' : ℕ} (hjj' : j ≤ j') {i : ℕ} (hi : i < sepLen j) :
    sepFn j' i = sepFn j i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjj'
  clear hjj'
  induction d with
  | zero => rfl
  | succ d ih =>
    have hi' : i < sepLen (j + d) := by
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simpa using hi
      · exact hi.trans (sepLen_strictMono (by omega))
    rw [Nat.add_succ, sepFn_step_prefix (j + d) hi', ih]

/-- Infinite partial-quotient sequence `sepD : ℕ → ℤ` in `{1, 2, 3}^ℕ`. -/
def sepD (i : ℕ) : ℤ := sepFn i i

theorem sepD_eq_sepFn (j : ℕ) {i : ℕ} (hi : i < sepLen j) : sepD i = sepFn j i := by
  unfold sepD
  rcases le_total i j with hij | hji
  · have hii : i < sepLen i := lt_of_lt_of_le (by omega) (sepLen_ge_add_three i)
    exact (sepFn_coherent hij hii).symm
  · exact sepFn_coherent hji hi

theorem sepD_alphabet : Alphabet sepD 3 := fun i => sepFn_alphabet i i

theorem sepD_zone1 (j : ℕ) {i : ℕ} (h1 : sepLen j ≤ i) (h2 : i < sepLen j + sepL j) :
    sepD i = 1 := by
  have hi_next : i < sepLen (j + 1) := by
    rw [sepLen_succ]; have := sepLen_ge_add_three j; omega
  rw [sepD_eq_sepFn (j + 1) hi_next]
  change (sepStage (j + 1)).2 i = 1
  dsimp [sepStage]
  have hn1 : ¬ i < (sepStage j).1 := not_lt.mpr h1
  have hy2 : i < (sepStage j).1 + 2 * (20 * (word (sepStage j).2 0 (sepStage j).1 0 0).toNat + j + 10) := h2
  simp only [hn1, ↓reduceIte, hy2]

theorem sepD_zone2 (j : ℕ) {i : ℕ} (h1 : sepLen j + sepL j ≤ i)
    (h2 : i < sepLen j + 2 * sepL j) : sepD i = 3 := by
  have hi_next : i < sepLen (j + 1) := by
    rw [sepLen_succ]; have := sepLen_ge_add_three j; omega
  rw [sepD_eq_sepFn (j + 1) hi_next]
  change (sepStage (j + 1)).2 i = 3
  dsimp [sepStage]
  have hn1 : ¬ i < sepLen j := by omega
  have hn2 : ¬ i < sepLen j + sepL j := not_lt.mpr h1
  have hy3 : i < sepLen j + 2 * sepL j := h2
  change (if i < sepLen j then _ else if i < sepLen j + sepL j then _
    else if i < sepLen j + 2 * sepL j then 3 else _) = 3
  simp only [hn1, hn2, hy3, ↓reduceIte]

theorem sepD_zone3 (j : ℕ) {s : ℕ} (hs : s < sepLen j) :
    sepD (sepLen j + 2 * sepL j + s) = sepD s := by
  let i : ℕ := sepLen j + 2 * sepL j + s
  have hi_next : i < sepLen (j + 1) := by
    dsimp [i]; rw [sepLen_succ]; omega
  rw [sepD_eq_sepFn (j + 1) hi_next, sepD_eq_sepFn j hs]
  change (sepStage (j + 1)).2 i = sepFn j s
  dsimp [sepStage]
  have hn1 : ¬ i < sepLen j := by dsimp [i]; omega
  have hn2 : ¬ i < sepLen j + sepL j := by dsimp [i]; omega
  have hn3 : ¬ i < sepLen j + 2 * sepL j := by dsimp [i]; omega
  have hy4 : i < 2 * sepLen j + 2 * sepL j := by dsimp [i]; omega
  change (if i < sepLen j then _ else if i < sepLen j + sepL j then _
    else if i < sepLen j + 2 * sepL j then _
    else if i < 2 * sepLen j + 2 * sepL j then sepFn j (i - (sepLen j + 2 * sepL j))
    else _) = sepFn j s
  simp only [hn1, hn2, hn3, hy4, ↓reduceIte]
  congr 1; dsimp [i]; omega

theorem sepD_zone4 (j : ℕ) {i : ℕ} (h1 : 2 * sepLen j + 2 * sepL j ≤ i)
    (h2 : i < sepLen (j + 1)) : sepD i = 3 := by
  rw [sepD_eq_sepFn (j + 1) h2]
  change (sepStage (j + 1)).2 i = 3
  dsimp [sepStage]
  have hn1 : ¬ i < sepLen j := by omega
  have hn2 : ¬ i < sepLen j + sepL j := by omega
  have hn3 : ¬ i < sepLen j + 2 * sepL j := by omega
  have hn4 : ¬ i < 2 * sepLen j + 2 * sepL j := not_lt.mpr h1
  change (if i < sepLen j then _ else if i < sepLen j + sepL j then _
    else if i < sepLen j + 2 * sepL j then _
    else if i < 2 * sepLen j + 2 * sepL j then _ else 3) = 3
  simp only [hn1, hn2, hn3, hn4, ↓reduceIte]

theorem sepD_trailing_threes (j' : ℕ) {t : ℕ} (ht : t < sepL j') :
    sepD (sepLen (j' + 1) - 1 - t) = 3 := by
  apply sepD_zone4 j'
  · rw [sepLen_succ]; omega
  · have := sepLen_ge_add_three (j' + 1); omega

/-- `sepD` is recurrent (`IsRecurrentSeq sepD`). -/
theorem sepD_recurrent : IsRecurrentSeq sepD := by
  intro L N
  let j : ℕ := max L N
  refine ⟨sepLen j + 2 * sepL j, ?_, ?_⟩
  · have := sepLen_ge_add_three j; omega
  · intro s hs
    have hs_nj : s < sepLen j := lt_of_lt_of_le hs (le_trans (le_max_left L N) (by
      have := sepLen_ge_add_three j; omega))
    exact sepD_zone3 j hs_nj

/-- `sepD` is not ultimately periodic (`¬ UltimatelyPeriodicSeq sepD`). -/
theorem sepD_not_ultimatelyPeriodic : ¬ UltimatelyPeriodicSeq sepD := by
  rintro ⟨i₀, i₁, hi₀₁, hper⟩
  let p : ℕ := i₁ - i₀
  have hp1 : 1 ≤ p := by omega
  have hstep : ∀ n ≥ i₀, sepD (n + p) = sepD n := by
    intro n hn
    have h := hper (n - i₀)
    have idx1 : i₀ + (n - i₀) = n := by omega
    have idx2 : i₁ + (n - i₀) = n + p := by dsimp [p]; omega
    rw [idx1, idx2] at h
    exact h.symm
  have hmult : ∀ q : ℕ, ∀ n ≥ i₀, sepD (n + q * p) = sepD n := by
    intro q
    induction q with
    | zero => intro n _; simp
    | succ q ih =>
      intro n hn
      rw [show n + (q + 1) * p = (n + q * p) + p by ring, hstep _ (by omega), ih n hn]
  let j : ℕ := i₀ + p
  have hnj_ge : i₀ ≤ sepLen j := by
    have := sepLen_ge_add_three j; omega
  have hLj_gt : p ≤ sepL j := by
    have hL_def : sepL j = 2 * sepR j := rfl
    have hR : j + 10 ≤ sepR j := sepR_ge j
    have hj_def : j = i₀ + p := rfl
    omega
  let target : ℕ := sepLen j + sepL j
  let r : ℕ := (target - sepLen j) % p
  let q : ℕ := (target - sepLen j) / p
  have hr_lt : r < p := Nat.mod_lt _ hp1
  have hdiv : (sepLen j + r) + q * p = target := by
    have hd : q * p + r = target - sepLen j := by
      dsimp [q, r]; rw [mul_comm]; exact Nat.div_add_mod _ p
    dsimp [target] at hd ⊢; omega
  have h1 : sepD target = 1 := by
    rw [← hdiv, hmult q (sepLen j + r) (by omega)]
    exact sepD_zone1 j (Nat.le_add_right _ r) (by omega)
  have h3 : sepD target = 3 := by
    have hLp : 0 < sepL j := by have := sepR_ge j; dsimp [sepL]; omega
    exact sepD_zone2 j (le_refl target) (by dsimp [target]; omega)
  omega

/-- The explicit recurrent separation witness `sepVal = value sepD ∈ (0, 1) ∩ Bad₃`. -/
noncomputable def sepVal : ℝ := value sepD

theorem sepVal_props :
    0 < sepVal ∧ sepVal < 1 ∧ ⌊sepVal⌋ = 0 ∧
      gaussD (sepVal - (⌊sepVal⌋ : ℝ)) = sepD ∧
      IsBadlyApproximable sepVal ∧ Nonquadratic sepVal := by
  rcases sepD_alphabet.exists_expansion with ⟨x, hx⟩
  have hv : sepVal = x 0 := hx.value_eq sepD_alphabet
  have hpos : 0 < sepVal := by rw [hv]; exact expansion_pos hx 0
  have hlt1 : sepVal < 1 := by rw [hv]; exact expansion_lt_one hx sepD_alphabet 0
  have hfl : ⌊sepVal⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; exact hpos.le, by norm_num; exact hlt1⟩
  have hgd : gaussD (sepVal - (⌊sepVal⌋ : ℝ)) = sepD := by
    rw [hfl, Int.cast_zero, sub_zero, hv]
    exact (eq_gauss_of_expansion sepD_alphabet hx).2.symm
  have hbad : IsBadlyApproximable sepVal := by
    refine isBadlyApproximable_of_alphabet sepD_alphabet ?_
    rw [hfl, Int.cast_zero, sub_zero]; rfl
  have hnq : Nonquadratic sepVal :=
    (nonquadratic_iff_not_ultimatelyPeriodic sepD_alphabet).mpr sepD_not_ultimatelyPeriodic
  exact ⟨hpos, hlt1, hfl, hgd, hbad, hnq⟩

/-! ## Section 4: Eliminating Zones 1, 2, 3, 4 Against Mirror Homographies -/

/-- Unified elimination of two-run prefix zones (Zones 1, 2, and 4): given `Nonquadratic γ` and
`a, b ∈ {1, 2, 3}`, there exists a threshold `T₀ : ℕ` such that for every `T ≥ T₀`, `m ≥ 2 * T`,
and `s : ℕ`, if the reversed prefix of `sepD` of length `m` begins with `a^s ++ b^(2 * T)`, then
`|γ - q_{m-1} / q_m| > K / q_m²`. -/
private theorem no_two_run_prefix_approx {γ K : ℝ} (hγ_nq : Nonquadratic γ) (hK : 0 < K)
    {a b : ℤ} (ha : 1 ≤ a ∧ a ≤ 3) (hb : 1 ≤ b ∧ b ≤ 3) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ m ≥ 2 * T, ∀ s : ℕ, s + 2 * T ≤ m →
      (∀ i < s, sepD (m - 1 - i) = a) →
      (∀ i : ℕ, s ≤ i → i < s + 2 * T → sepD (m - 1 - i) = b) →
      K / ((word sepD 0 m 0 0 : ℝ) ^ 2) <
        |γ - (word sepD 0 m 0 1 : ℝ) / (word sepD 0 m 0 0 : ℝ)| := by
  let d_a : ℕ → ℤ := fun _ => a
  have hd_a_alph : Alphabet d_a 3 := fun _ => ha
  have hd_a_per : UltimatelyPeriodicSeq d_a := ⟨0, 1, zero_lt_one, fun _ => rfl⟩
  have hγ_ne_a : γ ≠ value d_a := fun heq =>
    ((nonquadratic_iff_not_ultimatelyPeriodic hd_a_alph).not.mpr (not_not.mpr hd_a_per))
      (heq ▸ hγ_nq)
  let δ_a : ℝ := |γ - value d_a|
  have hδ_a_pos : 0 < δ_a := abs_pos.mpr (sub_ne_zero.mpr hγ_ne_a)
  let S₁ : ℕ := ⌈6 / δ_a⌉₊ + 1
  have hS₁_pos : 1 ≤ 2 * S₁ := by dsimp [S₁]; omega
  let d_ab (s : ℕ) : ℕ → ℤ := fun i => if i < s then a else b
  have hd_ab_alph : ∀ s, Alphabet (d_ab s) 3 := fun s i => by
    dsimp [d_ab]; split_ifs
    · exact ha
    · exact hb
  have hδ_ab_pos : ∀ s : ℕ, 0 < |γ - value (d_ab s)| := by
    intro s
    have hper : UltimatelyPeriodicSeq (d_ab s) :=
      ⟨s, s + 1, Nat.lt_succ_self s, fun k => by
        dsimp [d_ab]
        have h1 : ¬ s + k < s := by omega
        have h2 : ¬ s + 1 + k < s := by omega
        simp [h1, h2]⟩
    have hne : γ ≠ value (d_ab s) := fun heq =>
      ((nonquadratic_iff_not_ultimatelyPeriodic (hd_ab_alph s)).not.mpr (not_not.mpr hper))
        (heq ▸ hγ_nq)
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  let δ_min : ℝ := (Finset.range (2 * S₁)).inf' (Finset.nonempty_range_iff.mpr (by omega))
    (fun s => |γ - value (d_ab s)|)
  have hδ_min_pos : 0 < δ_min :=
    (Finset.lt_inf'_iff _).mpr (fun s _ => hδ_ab_pos s)
  let δ : ℝ := min δ_a δ_min
  have hδ_pos : 0 < δ := lt_min hδ_a_pos hδ_min_pos
  let T₀ : ℕ := ⌈(K + 3) / (δ / 3)⌉₊ + 1
  refine ⟨T₀, fun T hT m hm s hsm ha_run hb_run => ?_⟩
  let d_rev : ℕ → ℤ := fun i => if i < m then sepD (m - 1 - i) else 1
  have hd_rev_alph : Alphabet d_rev 3 := fun i => by
    dsimp [d_rev]; split_ifs
    · exact sepD_alphabet _
    · exact ⟨le_refl 1, by decide⟩
  let ym : ℝ := (word sepD 0 m 0 1 : ℝ) / (word sepD 0 m 0 0 : ℝ)
  have hym_center : (center d_rev 0 m : ℝ) = ym :=
    center_rev_eq_ratio (fun i hi => by simp [d_rev, hi])
  have h4_gt_n : ∀ n : ℕ, (n : ℝ) < (4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
  have h4T_pos : (0 : ℝ) < (4 : ℝ) ^ T := by positivity
  have hqm2_ge : (4 : ℝ) ^ T ≤ (word sepD 0 m 0 0 : ℝ) ^ 2 :=
    four_pow_le_word_sq sepD_alphabet hm
  have hK_lt : K / ((word sepD 0 m 0 0 : ℝ) ^ 2) < δ / 3 := by
    have h1 : K / ((word sepD 0 m 0 0 : ℝ) ^ 2) ≤ K / ((4 : ℝ) ^ T) :=
      div_le_div_of_nonneg_left hK.le h4T_pos hqm2_ge
    have hT_big : (K + 3) / (δ / 3) < (4 : ℝ) ^ T := by
      have hc1 : (K + 3) / (δ / 3) ≤ (⌈(K + 3) / (δ / 3)⌉₊ : ℝ) := Nat.le_ceil _
      have hc2 : (⌈(K + 3) / (δ / 3)⌉₊ : ℝ) < (T : ℝ) := by
        have : ⌈(K + 3) / (δ / 3)⌉₊ < T := lt_of_lt_of_le (Nat.lt_succ_self _) hT
        exact_mod_cast this
      exact (hc1.trans_lt hc2).trans (h4_gt_n T)
    have h2 : K + 3 < (4 : ℝ) ^ T * (δ / 3) := (div_lt_iff₀ (by positivity)).mp hT_big
    have h3 : K / ((4 : ℝ) ^ T) < δ / 3 := by
      rw [div_lt_iff₀ h4T_pos]
      linarith [mul_comm ((4 : ℝ) ^ T) (δ / 3)]
    exact h1.trans_lt h3
  have h2_4T_lt : 2 / ((4 : ℝ) ^ T) < δ / 3 := by
    have hT_big : (K + 3) / (δ / 3) < (4 : ℝ) ^ T := by
      have hc1 : (K + 3) / (δ / 3) ≤ (⌈(K + 3) / (δ / 3)⌉₊ : ℝ) := Nat.le_ceil _
      have hc2 : (⌈(K + 3) / (δ / 3)⌉₊ : ℝ) < (T : ℝ) := by
        have : ⌈(K + 3) / (δ / 3)⌉₊ < T := lt_of_lt_of_le (Nat.lt_succ_self _) hT
        exact_mod_cast this
      exact (hc1.trans_lt hc2).trans (h4_gt_n T)
    have h2 : K + 3 < (δ / 3) * (4 : ℝ) ^ T := by
      have := (div_lt_iff₀ (by positivity)).mp hT_big
      linarith
    rw [div_lt_iff₀ h4T_pos]
    linarith
  by_cases hs_big : 2 * S₁ ≤ s
  · have h2S_m : 2 * S₁ ≤ m := by omega
    have hpref_a : ∀ i < 2 * S₁, d_a i = d_rev i := by
      intro i hi
      have him : i < m := lt_of_lt_of_le hi h2S_m
      simp only [d_a, d_rev, him, ↓reduceIte]
      exact (ha_run i (lt_of_lt_of_le hi hs_big)).symm
    have hcl_a : |value d_a - ym| ≤ 2 / ((4 : ℝ) ^ S₁) := by
      rw [← hym_center]
      have h1 := abs_value_sub_center_le_of_prefix_eq hd_a_alph hd_rev_alph h2S_m hpref_a
      have hqS : (4 : ℝ) ^ S₁ ≤ (word d_a 0 (2 * S₁) 0 0 : ℝ) ^ 2 :=
        four_pow_le_word_sq hd_a_alph (le_refl _)
      exact h1.trans (div_le_div_of_nonneg_left zero_le_two (by positivity) hqS)
    have h2_4S : 2 / ((4 : ℝ) ^ S₁) < δ_a / 3 := by
      have hc1 : 6 / δ_a < (S₁ : ℝ) := by
        have hceil : 6 / δ_a ≤ (⌈6 / δ_a⌉₊ : ℝ) := Nat.le_ceil _
        have hlt : (⌈6 / δ_a⌉₊ : ℝ) < (S₁ : ℝ) := by dsimp [S₁]; push_cast; linarith
        exact hceil.trans_lt hlt
      have hc2 : 6 / δ_a < (4 : ℝ) ^ S₁ := hc1.trans (h4_gt_n S₁)
      have hc3 : 6 < (4 : ℝ) ^ S₁ * δ_a := (div_lt_iff₀ hδ_a_pos).mp hc2
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have htri : δ_a ≤ |γ - ym| + |value d_a - ym| := by
      dsimp [δ_a]
      have hid : γ - value d_a = (γ - ym) - (value d_a - ym) := by ring
      rw [hid]
      exact abs_sub _ _
    have hδ_le_a : δ ≤ δ_a := min_le_left _ _
    linarith
  · have hs_mem : s ∈ Finset.range (2 * S₁) := Finset.mem_range.mpr (not_le.mp hs_big)
    have hδ_le_ab : δ ≤ |γ - value (d_ab s)| :=
      (min_le_right _ _).trans (Finset.inf'_le _ hs_mem)
    have hpref_ab : ∀ i < s + 2 * T, d_ab s i = d_rev i := by
      intro i hi
      have him : i < m := lt_of_lt_of_le hi hsm
      simp only [d_ab, d_rev, him, ↓reduceIte]
      split_ifs with his
      · exact (ha_run i his).symm
      · exact (hb_run i (not_lt.mp his) hi).symm
    have hcl_ab : |value (d_ab s) - ym| ≤ 2 / ((4 : ℝ) ^ T) := by
      rw [← hym_center]
      have h1 := abs_value_sub_center_le_of_prefix_eq (hd_ab_alph s) hd_rev_alph hsm hpref_ab
      have hqT : (4 : ℝ) ^ T ≤ (word (d_ab s) 0 (s + 2 * T) 0 0 : ℝ) ^ 2 :=
        four_pow_le_word_sq (hd_ab_alph s) (by omega)
      exact h1.trans (div_le_div_of_nonneg_left zero_le_two h4T_pos hqT)
    have htri : |γ - value (d_ab s)| ≤ |γ - ym| + |value (d_ab s) - ym| := by
      have hid : γ - value (d_ab s) = (γ - ym) - (value (d_ab s) - ym) := by ring
      rw [hid]
      exact abs_sub _ _
    linarith

/-- Prefix-tail approximation of an invertible rational homography of `sepVal` by replacing
`sepD` after `sepLen j` with the constant tail `1^∞`. -/
private lemma sepVal_tail_one_homography_approx
    (A B C D : ℤ) (γ : ℝ) (j : ℕ)
    (hden : (C : ℝ) * sepVal + (D : ℝ) ≠ 0)
    (hγ_eq : γ = ((A : ℝ) * sepVal + (B : ℝ)) / ((C : ℝ) * sepVal + (D : ℝ)))
    (hC_lt : 4 * (|(C : ℝ)| + 1) / |(C : ℝ) * sepVal + (D : ℝ)| < (4 : ℝ) ^ j) :
    let ξ := value (fun i => if i < sepLen j then sepD i else 1)
    (C : ℝ) * ξ + (D : ℝ) ≠ 0 ∧
      |γ - ((A : ℝ) * ξ + (B : ℝ)) / ((C : ℝ) * ξ + (D : ℝ))| ≤
        (4 * |((A * D - B * C : ℤ) : ℝ)| / (|(C : ℝ) * sepVal + (D : ℝ)| ^ 2)) /
          ((4 : ℝ) ^ sepR j) := by
  let Δ : ℤ := A * D - B * C
  let den₀ : ℝ := |(C : ℝ) * sepVal + (D : ℝ)|
  have hden₀_pos : 0 < den₀ := abs_pos.mpr hden
  have h4j_pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  set nj : ℕ := sepLen j
  set Rj : ℕ := sepR j
  set Lj : ℕ := sepL j
  have hLj_eq : Lj = 2 * Rj := rfl
  have hRj_ge_j : j + 10 ≤ Rj := sepR_ge j
  have h4Rj_pos : (0 : ℝ) < (4 : ℝ) ^ Rj := by positivity
  have h4j_le_4Rj : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ Rj :=
    pow_le_pow_right₀ (by norm_num) (by omega : j ≤ Rj)
  let d_ξ : ℕ → ℤ := fun i => if i < nj then sepD i else 1
  have hd_ξ_alph : Alphabet d_ξ 3 := fun i => by
    dsimp [d_ξ]; split_ifs
    · exact sepD_alphabet i
    · exact ⟨le_refl 1, by decide⟩
  let ξ : ℝ := value d_ξ
  have hpref_ξ : ∀ i < nj + Lj, sepD i = d_ξ i := by
    intro i hi
    dsimp [d_ξ]
    split_ifs with hlt
    · rfl
    · exact sepD_zone1 j (not_lt.mp hlt) hi
  have hsep_ξ_dist : |sepVal - ξ| ≤ 2 / ((4 : ℝ) ^ Rj) := by
    rcases hd_ξ_alph.exists_expansion with ⟨z, hz⟩
    have hz0 : ξ = z 0 := hz.value_eq hd_ξ_alph
    rcases sepD_alphabet.exists_expansion with ⟨x, hx⟩
    have hx0 : sepVal = x 0 := hx.value_eq sepD_alphabet
    have hw_ξ : word sepD 0 (nj + Lj) = word d_ξ 0 (nj + Lj) :=
      word_congr (fun t ht => by simpa using hpref_ξ t ht)
    have hc_eq : center sepD 0 (nj + Lj) = center d_ξ 0 (nj + Lj) := by
      unfold center normalized ContinuedFractions.q product; rw [hw_ξ]
    have hq1 : (ContinuedFractions.q sepD 0 (nj + Lj) : ℝ) = (word sepD 0 (nj + Lj) 0 0 : ℝ) := by
      simp [ContinuedFractions.q, product]
    have hq2 : (ContinuedFractions.q d_ξ 0 (nj + Lj) : ℝ) = (word sepD 0 (nj + Lj) 0 0 : ℝ) := by
      simp [ContinuedFractions.q, product, ← hw_ξ]
    have hc1 := hx.close sepD_alphabet 0 (nj + Lj)
    have hc2 := hz.close hd_ξ_alph 0 (nj + Lj)
    rw [← hx0, hq1, inv_pow, ← one_div] at hc1
    rw [← hz0, ← hc_eq, hq2, inv_pow, ← one_div] at hc2
    have hlow : (4 : ℝ) ^ Rj ≤ (word sepD 0 (nj + Lj) 0 0 : ℝ) ^ 2 :=
      four_pow_le_word_sq sepD_alphabet (by dsimp [Lj]; omega)
    have htri : |sepVal - ξ| ≤
        |sepVal - (center sepD 0 (nj + Lj) : ℝ)| + |ξ - (center sepD 0 (nj + Lj) : ℝ)| := by
      have hid : sepVal - ξ = (sepVal - (center sepD 0 (nj + Lj) : ℝ)) -
          (ξ - (center sepD 0 (nj + Lj) : ℝ)) := by ring
      rw [hid]; exact abs_sub _ _
    have hsum : |sepVal - ξ| ≤ 2 / ((word sepD 0 (nj + Lj) 0 0 : ℝ) ^ 2) := by
      have : 1 / ((word sepD 0 (nj + Lj) 0 0 : ℝ) ^ 2) +
          1 / ((word sepD 0 (nj + Lj) 0 0 : ℝ) ^ 2) =
          2 / ((word sepD 0 (nj + Lj) 0 0 : ℝ) ^ 2) := by ring
      linarith
    exact hsum.trans (div_le_div_of_nonneg_left zero_le_two h4Rj_pos hlow)
  have hden_ξ_lb : den₀ / 2 ≤ |(C : ℝ) * ξ + (D : ℝ)| := by
    have hdiff : |(C : ℝ) * (sepVal - ξ)| ≤ den₀ / 2 := by
      rw [abs_mul]
      have h1 : |(C : ℝ)| * |sepVal - ξ| ≤ (|(C : ℝ)| + 1) * (2 / ((4 : ℝ) ^ j)) := by
        have hd1 : |sepVal - ξ| ≤ 2 / ((4 : ℝ) ^ j) :=
          hsep_ξ_dist.trans (div_le_div_of_nonneg_left zero_le_two h4j_pos h4j_le_4Rj)
        exact mul_le_mul (by linarith) hd1 (abs_nonneg _) (by positivity)
      have h3 : 4 * (|(C : ℝ)| + 1) < (4 : ℝ) ^ j * den₀ := (div_lt_iff₀ hden₀_pos).mp hC_lt
      have h4 : (|(C : ℝ)| + 1) * (2 / ((4 : ℝ) ^ j)) ≤ den₀ / 2 := by
        rw [show (|(C : ℝ)| + 1) * (2 / ((4 : ℝ) ^ j)) = (2 * (|(C : ℝ)| + 1)) / ((4 : ℝ) ^ j) by ring,
          div_le_div_iff₀ h4j_pos zero_lt_two]
        linarith
      exact h1.trans h4
    have htri : den₀ ≤ |(C : ℝ) * ξ + (D : ℝ)| + |(C : ℝ) * (sepVal - ξ)| := by
      dsimp [den₀]
      have hid : (C : ℝ) * sepVal + (D : ℝ) = ((C : ℝ) * ξ + (D : ℝ)) + (C : ℝ) * (sepVal - ξ) := by ring
      rw [hid]; exact abs_add_le _ _
    linarith
  have hden_ξ_ne : (C : ℝ) * ξ + (D : ℝ) ≠ 0 := by
    intro hz; rw [hz, abs_zero] at hden_ξ_lb; linarith
  let γ_ξ : ℝ := ((A : ℝ) * ξ + (B : ℝ)) / ((C : ℝ) * ξ + (D : ℝ))
  have hγ_ξ_dist : |γ - γ_ξ| ≤ (4 * |(Δ : ℝ)| / (den₀ ^ 2)) / ((4 : ℝ) ^ Rj) := by
    have hmob : γ - γ_ξ = ((Δ : ℝ) * (sepVal - ξ)) /
        (((C : ℝ) * sepVal + (D : ℝ)) * ((C : ℝ) * ξ + (D : ℝ))) := by
      rw [hγ_eq, eq_div_iff (mul_ne_zero hden hden_ξ_ne)]
      dsimp [γ_ξ, Δ]; push_cast
      calc
        (((A : ℝ) * sepVal + (B : ℝ)) / ((C : ℝ) * sepVal + (D : ℝ)) -
            ((A : ℝ) * ξ + (B : ℝ)) / ((C : ℝ) * ξ + (D : ℝ))) *
            (((C : ℝ) * sepVal + (D : ℝ)) * ((C : ℝ) * ξ + (D : ℝ)))
            = (((A : ℝ) * sepVal + (B : ℝ)) / ((C : ℝ) * sepVal + (D : ℝ)) * ((C : ℝ) * sepVal + (D : ℝ))) *
                ((C : ℝ) * ξ + (D : ℝ)) -
              (((A : ℝ) * ξ + (B : ℝ)) / ((C : ℝ) * ξ + (D : ℝ)) * ((C : ℝ) * ξ + (D : ℝ))) *
                ((C : ℝ) * sepVal + (D : ℝ)) := by ring
        _ = ((A : ℝ) * sepVal + (B : ℝ)) * ((C : ℝ) * ξ + (D : ℝ)) -
              ((A : ℝ) * ξ + (B : ℝ)) * ((C : ℝ) * sepVal + (D : ℝ)) := by
              rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden_ξ_ne]
        _ = ((A : ℝ) * (D : ℝ) - (B : ℝ) * (C : ℝ)) * (sepVal - ξ) := by ring
    rw [hmob, abs_div, abs_mul, abs_mul]
    have hden_prod : den₀ * (den₀ / 2) ≤ den₀ * |(C : ℝ) * ξ + (D : ℝ)| :=
      mul_le_mul_of_nonneg_left hden_ξ_lb hden₀_pos.le
    calc
      (|(Δ : ℝ)| * |sepVal - ξ|) / (den₀ * |(C : ℝ) * ξ + (D : ℝ)|)
          ≤ (|(Δ : ℝ)| * (2 / ((4 : ℝ) ^ Rj))) / (den₀ * (den₀ / 2)) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hsep_ξ_dist (abs_nonneg _))
              (by positivity) hden_prod
      _ = (4 * |(Δ : ℝ)| / (den₀ ^ 2)) / ((4 : ℝ) ^ Rj) := by
            field_simp [hden₀_pos.ne', h4Rj_pos.ne']; ring
  exact ⟨hden_ξ_ne, hγ_ξ_dist⟩

/-- Pure algebraic/analytic contradiction between the resultant lower bound `1 ≤ |M² - 65 Δ²|`
and the upper bound `|4 e² P(θ) P(y₂)| < 1`. -/
private lemma resultant_contradiction_bound
    (a b c e f g Δ : ℤ) (H Qr C_dist Rpow jpow θ γ_ξ : ℝ)
    (hdet : Δ ≠ 0) (he_ne : e ≠ 0)
    (hQr_pos : 1 ≤ Qr) (hC_dist_pos : 0 < C_dist)
    (hjpow_pos : 0 < jpow) (hj_le_R : jpow ≤ Rpow)
    (hP_root : (a : ℝ) * γ_ξ ^ 2 + (b : ℝ) * γ_ξ + (c : ℝ) = 0)
    (hP_disc : b ^ 2 - 4 * a * c = 5 * Δ ^ 2)
    (ha_le : |(a : ℝ)| ≤ 6 * H ^ 2 * Qr ^ 2)
    (hb_le : |(b : ℝ)| ≤ 6 * H ^ 2 * Qr ^ 2)
    (hc_le : |(c : ℝ)| ≤ 6 * H ^ 2 * Qr ^ 2)
    (hQ_root : (e : ℝ) * θ ^ 2 + (f : ℝ) * θ + (g : ℝ) = 0)
    (hQ_disc : f ^ 2 - 4 * e * g = 13)
    (he_le : |(e : ℝ)| ≤ 10 * Qr ^ 2)
    (hf_le : |(f : ℝ)| ≤ 10 * Qr ^ 2)
    (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hθ_γξ_dist : |θ - γ_ξ| ≤ C_dist / Rpow)
    (hC_lt_j : C_dist < jpow)
    (hBig_lt_j : 7680000 * H ^ 4 * C_dist < jpow)
    (hQ12_div : Qr ^ 12 / Rpow ≤ 1 / jpow) : False := by
  have hRpow_pos : 0 < Rpow := hjpow_pos.trans_le hj_le_R
  let P_poly : ℝ → ℝ := fun y => (a : ℝ) * y ^ 2 + (b : ℝ) * y + (c : ℝ)
  have he_ne_r : (e : ℝ) ≠ 0 := by exact_mod_cast he_ne
  let y₂ : ℝ := -(f : ℝ) / (e : ℝ) - θ
  have hres := resultant_quad_identity (a : ℝ) (b : ℝ) (c : ℝ) (e : ℝ) (f : ℝ) (g : ℝ) θ hQ_root he_ne_r
  change 4 * (e : ℝ) ^ 2 * P_poly θ * P_poly y₂ = _ at hres
  let M_int : ℤ := 2 * a * g - b * f + 2 * c * e
  have hres_int : 4 * (e : ℝ) ^ 2 * P_poly θ * P_poly y₂ = ((M_int ^ 2 - 65 * Δ ^ 2 : ℤ) : ℝ) := by
    rw [hres]
    have hd1 : (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) = 5 * (Δ : ℝ) ^ 2 := by
      have h1 : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) = ((5 * Δ ^ 2 : ℤ) : ℝ) := by rw [hP_disc]
      push_cast at h1; exact h1
    have hd2 : (f : ℝ) ^ 2 - 4 * (e : ℝ) * (g : ℝ) = 13 := by
      have : ((f ^ 2 - 4 * e * g : ℤ) : ℝ) = 13 := by exact_mod_cast hQ_disc
      push_cast at this; exact this
    rw [hd1, hd2]
    dsimp [M_int]; push_cast; ring
  have hres_lb : (1 : ℝ) ≤ |4 * (e : ℝ) ^ 2 * P_poly θ * P_poly y₂| := by
    rw [hres_int, ← Int.cast_abs]
    have hnz : M_int ^ 2 - 65 * Δ ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (sq_ne_65_mul_sq_int hdet)
    exact_mod_cast Int.one_le_abs hnz
  have hθ_abs : |θ| ≤ 1 := by rw [abs_of_pos hθ_pos]; exact hθ_lt1.le
  have hγξ_abs : |γ_ξ| ≤ 2 := by
    have hd1 : |θ - γ_ξ| ≤ 1 := by
      have h1 : C_dist / Rpow ≤ C_dist / jpow :=
        div_le_div_of_nonneg_left hC_dist_pos.le hjpow_pos hj_le_R
      have h3 : C_dist / jpow ≤ 1 := (div_le_one hjpow_pos).mpr hC_lt_j.le
      exact (hθ_γξ_dist.trans h1).trans h3
    have ht : |γ_ξ| ≤ |θ| + |θ - γ_ξ| := by
      have hid : γ_ξ = θ - (θ - γ_ξ) := by ring
      conv_lhs => rw [hid]
      exact abs_sub _ _
    linarith
  have hPθ_ub : |P_poly θ| ≤ 24 * H ^ 2 * Qr ^ 2 * (C_dist / Rpow) := by
    have hP0 : P_poly γ_ξ = 0 := hP_root
    have hdiff : P_poly θ = ((a : ℝ) * (θ + γ_ξ) + (b : ℝ)) * (θ - γ_ξ) := by
      calc P_poly θ = P_poly θ - P_poly γ_ξ := by rw [hP0, sub_zero]
        _ = ((a : ℝ) * (θ + γ_ξ) + (b : ℝ)) * (θ - γ_ξ) := by dsimp [P_poly]; ring
    rw [hdiff, abs_mul]
    have hfac : |(a : ℝ) * (θ + γ_ξ) + (b : ℝ)| ≤ 24 * H ^ 2 * Qr ^ 2 := by
      have ht1 := abs_add_le ((a : ℝ) * (θ + γ_ξ)) (b : ℝ)
      rw [abs_mul] at ht1
      have ht2 : |θ + γ_ξ| ≤ 3 := (abs_add_le θ γ_ξ).trans (by linarith)
      have ha3 : |(a : ℝ)| * |θ + γ_ξ| ≤ 18 * H ^ 2 * Qr ^ 2 := by
        calc |(a : ℝ)| * |θ + γ_ξ| ≤ (6 * H ^ 2 * Qr ^ 2) * 3 :=
              mul_le_mul ha_le ht2 (abs_nonneg _) (by positivity)
          _ = 18 * H ^ 2 * Qr ^ 2 := by ring
      have hHQ2 : 0 ≤ H ^ 2 * Qr ^ 2 := by positivity
      linarith
    exact mul_le_mul hfac hθ_γξ_dist (abs_nonneg _) (by positivity)
  have hy₂_abs : |y₂| ≤ 11 * Qr ^ 2 := by
    have he1 : (1 : ℝ) ≤ |(e : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs he_ne
    have hf_div : |(f : ℝ) / (e : ℝ)| ≤ 10 * Qr ^ 2 := by
      rw [abs_div]
      calc |(f : ℝ)| / |(e : ℝ)| ≤ (10 * Qr ^ 2) / 1 :=
        div_le_div₀ (by positivity) hf_le zero_lt_one he1
        _ = 10 * Qr ^ 2 := div_one _
    have ht : |y₂| ≤ |(f : ℝ) / (e : ℝ)| + |θ| := by
      dsimp [y₂]
      rw [show -(f : ℝ) / (e : ℝ) - θ = -((f : ℝ) / (e : ℝ)) - θ by ring]
      exact (abs_sub _ _).trans_eq (by rw [abs_neg])
    have h1Q2 : (1 : ℝ) ≤ Qr ^ 2 := by
      have := mul_le_mul hQr_pos hQr_pos zero_le_one (by positivity)
      linarith [sq Qr]
    linarith
  have hPy₂_ub : |P_poly y₂| ≤ 800 * H ^ 2 * Qr ^ 6 := by
    dsimp [P_poly]
    have ht1 := abs_add_le ((a : ℝ) * y₂ ^ 2 + (b : ℝ) * y₂) (c : ℝ)
    have ht2 := abs_add_le ((a : ℝ) * y₂ ^ 2) ((b : ℝ) * y₂)
    rw [abs_mul, abs_pow] at ht2
    have hb_mul : |(b : ℝ) * y₂| = |(b : ℝ)| * |y₂| := abs_mul _ _
    rw [hb_mul] at ht2
    have hy₂_sq : |y₂| ^ 2 ≤ 121 * Qr ^ 4 := by
      have hm := mul_le_mul hy₂_abs hy₂_abs (abs_nonneg _) (by positivity)
      exact (sq |y₂|).trans_le (hm.trans_eq (by ring))
    have ht_a : |(a : ℝ)| * |y₂| ^ 2 ≤ 726 * H ^ 2 * Qr ^ 6 := by
      calc |(a : ℝ)| * |y₂| ^ 2 ≤ (6 * H ^ 2 * Qr ^ 2) * (121 * Qr ^ 4) :=
            mul_le_mul ha_le hy₂_sq (by positivity) (by positivity)
        _ = 726 * H ^ 2 * Qr ^ 6 := by ring
    have hQ4_le_Q6 : Qr ^ 4 ≤ Qr ^ 6 := pow_le_pow_right₀ hQr_pos (by decide)
    have ht_b : |(b : ℝ)| * |y₂| ≤ 66 * H ^ 2 * Qr ^ 6 := by
      calc |(b : ℝ)| * |y₂| ≤ (6 * H ^ 2 * Qr ^ 2) * (11 * Qr ^ 2) :=
            mul_le_mul hb_le hy₂_abs (abs_nonneg _) (by positivity)
        _ = 66 * H ^ 2 * Qr ^ 4 := by ring
        _ ≤ 66 * H ^ 2 * Qr ^ 6 := mul_le_mul_of_nonneg_left hQ4_le_Q6 (by positivity)
    have hQ2_le_Q6 : Qr ^ 2 ≤ Qr ^ 6 := pow_le_pow_right₀ hQr_pos (by decide)
    have ht_c : |(c : ℝ)| ≤ 6 * H ^ 2 * Qr ^ 6 :=
      hc_le.trans (mul_le_mul_of_nonneg_left hQ2_le_Q6 (by positivity))
    have hHQ6 : 0 ≤ H ^ 2 * Qr ^ 6 := by positivity
    linarith
  have h4e2_ub : |4 * (e : ℝ) ^ 2| ≤ 400 * Qr ^ 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
    have hm := mul_le_mul he_le he_le (abs_nonneg _) (by positivity)
    have hsq : |(e : ℝ)| ^ 2 ≤ 100 * Qr ^ 4 :=
      (sq |(e : ℝ)|).trans_le (hm.trans_eq (by ring))
    linarith
  have htot_ub : |4 * (e : ℝ) ^ 2 * P_poly θ * P_poly y₂| < 1 := by
    have hm1 : |4 * (e : ℝ) ^ 2| * |P_poly θ| ≤
        (400 * Qr ^ 4) * (24 * H ^ 2 * Qr ^ 2 * (C_dist / Rpow)) :=
      mul_le_mul h4e2_ub hPθ_ub (abs_nonneg _) (by positivity)
    have hm2 : (|4 * (e : ℝ) ^ 2| * |P_poly θ|) * |P_poly y₂| ≤
        ((400 * Qr ^ 4) * (24 * H ^ 2 * Qr ^ 2 * (C_dist / Rpow))) *
          (800 * H ^ 2 * Qr ^ 6) :=
      mul_le_mul hm1 hPy₂_ub (abs_nonneg _) (by positivity)
    have halg : ((400 * Qr ^ 4) * (24 * H ^ 2 * Qr ^ 2 * (C_dist / Rpow))) *
        (800 * H ^ 2 * Qr ^ 6) =
        (7680000 * H ^ 4 * C_dist) * (Qr ^ 12 / Rpow) := by ring
    have hm3 : |4 * (e : ℝ) ^ 2 * P_poly θ * P_poly y₂| ≤
        (7680000 * H ^ 4 * C_dist) * (1 / jpow) := by
      rw [abs_mul, abs_mul]
      exact (hm2.trans_eq halg).trans
        (mul_le_mul_of_nonneg_left hQ12_div (by positivity))
    have hlt1 : (7680000 * H ^ 4 * C_dist) * (1 / jpow) < 1 := by
      rw [mul_one_div, div_lt_one hjpow_pos]
      exact hBig_lt_j
    exact hm3.trans_lt hlt1
  linarith

/-- Zone 3 elimination via the `ℚ(√5)` vs. `ℚ(√13)` resultant lower bound (`M² - 65 Δ² ≠ 0`). -/
private theorem no_zone3_mirror_approx {γ K : ℝ} (hγ : IsRationalHomographyOf sepVal γ)
    (hK : 0 < K) :
    ∃ J₃ : ℕ, ∀ j ≥ J₃, ∀ m' : ℕ, 1 ≤ m' → m' ≤ sepLen j →
      let m := sepLen j + 2 * sepL j + m'
      K / ((word sepD 0 m 0 0 : ℝ) ^ 2) <
        |γ - (word sepD 0 m 0 1 : ℝ) / (word sepD 0 m 0 0 : ℝ)| := by
  rcases hγ.exists_int_coeffs with ⟨A, B, C, D, hdet, hden, hγ_eq⟩
  let Δ : ℤ := A * D - B * C
  let den₀ : ℝ := |(C : ℝ) * sepVal + (D : ℝ)|
  have hden₀_pos : 0 < den₀ := abs_pos.mpr hden
  let H : ℝ := |(A : ℝ)| + |(B : ℝ)| + |(C : ℝ)| + |(D : ℝ)| + 1
  have hH_pos : 1 ≤ H := by
    dsimp [H]
    linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ), abs_nonneg (C : ℝ), abs_nonneg (D : ℝ)]
  let C_dist : ℝ := 2 + K + 4 * |(Δ : ℝ)| / (den₀ ^ 2)
  have hC_dist_pos : 0 < C_dist := by positivity
  let BigC : ℝ := 7680000 * (H ^ 4) * C_dist + 4 * (|(C : ℝ)| + 1) / den₀ + C_dist + 2
  let J₃ : ℕ := ⌈BigC⌉₊ + 1
  refine ⟨J₃, fun j hj m' hm'1 hm'nj => ?_⟩
  intro m
  by_contra hle_approx
  push Not at hle_approx
  have h4_gt_n : ∀ n : ℕ, (n : ℝ) < (4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
  have hBig_lt_4j : BigC < (4 : ℝ) ^ j := by
    have hc1 : BigC ≤ (⌈BigC⌉₊ : ℝ) := Nat.le_ceil _
    have hc2 : (⌈BigC⌉₊ : ℝ) < (j : ℝ) := by
      have : ⌈BigC⌉₊ < j := lt_of_lt_of_le (Nat.lt_succ_self _) hj
      exact_mod_cast this
    exact (hc1.trans_lt hc2).trans (h4_gt_n j)
  have h4j_pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  set nj : ℕ := sepLen j
  set Rj : ℕ := sepR j
  set Lj : ℕ := sepL j
  have hLj_eq : Lj = 2 * Rj := rfl
  set Qz : ℤ := word sepD 0 nj 0 0
  have hQz_pos : 1 ≤ Qz := word_00_one_le_of_one_le (fun i => (sepD_alphabet i).1) 0 nj
  have hQz_pos_r : (1 : ℝ) ≤ (Qz : ℝ) := by exact_mod_cast hQz_pos
  have hQj_eq : (word (sepFn j) 0 nj 0 0).toNat = Qz.toNat := by
    have hw : word (sepFn j) 0 nj = word sepD 0 nj :=
      word_congr (fun t ht => by rw [zero_add]; exact (sepD_eq_sepFn j ht).symm)
    rw [hw]
  have hQj_cast : ((word (sepFn j) 0 nj 0 0).toNat : ℤ) = Qz := by
    rw [hQj_eq]; exact Int.toNat_of_nonneg (by omega)
  have hRj_ge_j : j + 10 ≤ Rj := sepR_ge j
  have h4Rj_pos : (0 : ℝ) < (4 : ℝ) ^ Rj := by positivity
  have h4j_le_4Rj : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ Rj :=
    pow_le_pow_right₀ (by norm_num) (by omega : j ≤ Rj)
  have hC_lt : 4 * (|(C : ℝ)| + 1) / den₀ < (4 : ℝ) ^ j := by
    have : 4 * (|(C : ℝ)| + 1) / den₀ ≤ BigC := by
      dsimp [BigC]; have hp : 0 ≤ 7680000 * (H ^ 4) * C_dist := (by positivity); linarith
    exact this.trans_lt hBig_lt_4j
  rcases sepVal_tail_one_homography_approx A B C D γ j hden hγ_eq hC_lt with
    ⟨hden_ξ_ne, hγ_ξ_dist⟩
  let ξ : ℝ := value (fun i => if i < nj then sepD i else 1)
  let γ_ξ : ℝ := ((A : ℝ) * ξ + (B : ℝ)) / ((C : ℝ) * ξ + (D : ℝ))
  rcases homography_tail_one_quad (A := A) (B := B) (C := C) (D := D) sepD_alphabet nj hden_ξ_ne with
    ⟨a, b, c, hP_root, hP_disc, ha_le, hb_le, hc_le⟩
  change |(a : ℝ)| ≤ 6 * H ^ 2 * (Qz : ℝ) ^ 2 at ha_le
  change |(b : ℝ)| ≤ 6 * H ^ 2 * (Qz : ℝ) ^ 2 at hb_le
  change |(c : ℝ)| ≤ 6 * H ^ 2 * (Qz : ℝ) ^ 2 at hc_le
  rcases reversed_tail_three_quad sepD_alphabet hm'nj with
    ⟨e, f, g, he_ne, hθ_pos, hθ_lt1, hQ_root, hQ_disc, he_le, hf_le, _⟩
  let d_θ : ℕ → ℤ := fun i => if i < m' then sepD (m' - 1 - i) else 3
  have hd_θ_alph : Alphabet d_θ 3 := fun i => by
    dsimp [d_θ]; split_ifs
    · exact sepD_alphabet _
    · exact ⟨by decide, le_refl 3⟩
  let θ : ℝ := value d_θ
  let ym : ℝ := (word sepD 0 m 0 1 : ℝ) / (word sepD 0 m 0 0 : ℝ)
  let d_rev : ℕ → ℤ := fun i => if i < m then sepD (m - 1 - i) else 1
  have hd_rev_alph : Alphabet d_rev 3 := fun i => by
    dsimp [d_rev]; split_ifs
    · exact sepD_alphabet _
    · exact ⟨le_refl 1, by decide⟩
  have hym_center : (center d_rev 0 m : ℝ) = ym :=
    center_rev_eq_ratio (fun i hi => by simp [d_rev, hi])
  have hpref_θ : ∀ i < m' + Lj, d_θ i = d_rev i := by
    intro i hi
    have him : i < m := by dsimp [m]; omega
    simp only [d_θ, d_rev, him, ↓reduceIte]
    split_ifs with him'
    · have idx : m - 1 - i = nj + 2 * Lj + (m' - 1 - i) := by dsimp [m]; omega
      rw [idx, sepD_zone3 j (by omega : m' - 1 - i < nj)]
    · apply (sepD_zone2 j ?_ ?_).symm
      · dsimp [m]; omega
      · dsimp [m]; omega
  have hθ_ym_dist : |θ - ym| ≤ 2 / ((4 : ℝ) ^ Rj) := by
    rw [← hym_center]
    have h1 := abs_value_sub_center_le_of_prefix_eq hd_θ_alph hd_rev_alph
      (by dsimp [m]; omega : m' + Lj ≤ m) hpref_θ
    have hlow : (4 : ℝ) ^ Rj ≤ (word d_θ 0 (m' + Lj) 0 0 : ℝ) ^ 2 :=
      four_pow_le_word_sq hd_θ_alph (by dsimp [Lj]; omega)
    exact h1.trans (div_le_div_of_nonneg_left zero_le_two h4Rj_pos hlow)
  have hγ_ym_dist : |γ - ym| ≤ K / ((4 : ℝ) ^ Rj) := by
    have hlow : (4 : ℝ) ^ Rj ≤ (word sepD 0 m 0 0 : ℝ) ^ 2 :=
      four_pow_le_word_sq sepD_alphabet (by dsimp [m, Lj]; omega)
    exact hle_approx.trans (div_le_div_of_nonneg_left hK.le h4Rj_pos hlow)
  have hθ_γξ_dist : |θ - γ_ξ| ≤ C_dist / ((4 : ℝ) ^ Rj) := by
    have htri1 : |θ - γ_ξ| ≤ |θ - ym| + |ym - γ_ξ| := abs_sub_le θ ym γ_ξ
    have htri2 : |ym - γ_ξ| ≤ |γ - ym| + |γ - γ_ξ| := by
      rw [abs_sub_comm ym γ_ξ]
      have hid : γ_ξ - ym = (γ - ym) - (γ - γ_ξ) := by ring
      rw [hid]; exact abs_sub _ _
    have hsum : 2 / ((4 : ℝ) ^ Rj) + K / ((4 : ℝ) ^ Rj) +
        (4 * |(Δ : ℝ)| / (den₀ ^ 2)) / ((4 : ℝ) ^ Rj) = C_dist / ((4 : ℝ) ^ Rj) := by
      dsimp [C_dist]; ring
    change |γ - γ_ξ| ≤ (4 * |(Δ : ℝ)| / (den₀ ^ 2)) / ((4 : ℝ) ^ Rj) at hγ_ξ_dist
    linarith
  have hQ12_div : (Qz : ℝ) ^ 12 / ((4 : ℝ) ^ Rj) ≤ 1 / ((4 : ℝ) ^ j) := by
    let Qnat : ℕ := (word (sepFn j) 0 nj 0 0).toNat
    have hQn_cast : (Qnat : ℝ) = (Qz : ℝ) := by exact_mod_cast hQj_cast
    have hQ_lt_2Q : (Qnat : ℝ) ≤ (2 : ℝ) ^ Qnat := by
      have : Qnat < 2 ^ Qnat := Nat.lt_two_pow_self
      exact_mod_cast this.le
    have hQ12 : (Qz : ℝ) ^ 12 ≤ (4 : ℝ) ^ (6 * Qnat) := by
      rw [← hQn_cast]
      calc (Qnat : ℝ) ^ 12 ≤ ((2 : ℝ) ^ Qnat) ^ 12 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Qnat) hQ_lt_2Q 12
        _ = ((2 : ℝ) ^ 2) ^ (6 * Qnat) := by
            rw [← pow_mul, ← pow_mul]; congr 1; omega
        _ = (4 : ℝ) ^ (6 * Qnat) := by norm_num
    have hRj_ge_6Q : 6 * Qnat + j ≤ Rj := by
      dsimp [Rj, sepR, Qnat, nj]; omega
    have hpow_le : (4 : ℝ) ^ (6 * Qnat) * (4 : ℝ) ^ j ≤ (4 : ℝ) ^ Rj := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hRj_ge_6Q
    rw [div_le_div_iff₀ h4Rj_pos h4j_pos, one_mul]
    exact (mul_le_mul_of_nonneg_right hQ12 h4j_pos.le).trans hpow_le
  have hC_lt_j : C_dist < (4 : ℝ) ^ j := by
    have : C_dist ≤ BigC := by
      dsimp [BigC]
      have hp : 0 ≤ 7680000 * (H ^ 4) * C_dist + 4 * (|(C : ℝ)| + 1) / den₀ := by positivity
      linarith
    exact this.trans_lt hBig_lt_4j
  have hBig_lt_j : 7680000 * H ^ 4 * C_dist < (4 : ℝ) ^ j := by
    have : 7680000 * H ^ 4 * C_dist < BigC := by
      dsimp [BigC]
      have hp : 0 ≤ 4 * (|(C : ℝ)| + 1) / den₀ := by positivity
      linarith
    exact this.trans hBig_lt_4j
  exact resultant_contradiction_bound a b c e f g Δ H (Qz : ℝ) C_dist
    ((4 : ℝ) ^ Rj) ((4 : ℝ) ^ j) θ γ_ξ hdet he_ne hQz_pos_r hC_dist_pos
    h4j_pos h4j_le_4Rj hP_root hP_disc ha_le hb_le hc_le hQ_root hQ_disc
    he_le hf_le hθ_pos hθ_lt1 hθ_γξ_dist hC_lt_j hBig_lt_j hQ12_div

/-- No invertible rational homography `γ` of `sepVal` can approximate `q_{m-1} / q_m` within
`K / q_m²` infinitely often (refuting Condition (iv) of Headline Theorem 1). -/
theorem sepVal_no_mirror_homography :
    ¬ (∃ γ : ℝ, IsRationalHomographyOf sepVal γ ∧ ∃ K : ℝ, 0 < K ∧
      ∃ᶠ m : ℕ in atTop,
        |γ - (word (gaussD (sepVal - (⌊sepVal⌋ : ℝ))) 0 m 0 1 : ℝ) /
          (word (gaussD (sepVal - (⌊sepVal⌋ : ℝ))) 0 m 0 0 : ℝ)| ≤
          K / ((word (gaussD (sepVal - (⌊sepVal⌋ : ℝ))) 0 m 0 0 : ℝ) ^ 2)) := by
  rintro ⟨γ, hγ, K, hK, hfreq⟩
  rcases sepVal_props with ⟨_, _, _, hgd, _, hsep_nq⟩
  rw [hgd] at hfreq
  have hγ_nq : Nonquadratic γ := hγ.nonquadratic hsep_nq
  rcases no_two_run_prefix_approx hγ_nq hK (a := 1) (b := 3)
    ⟨le_refl 1, by decide⟩ ⟨by decide, le_refl 3⟩ with ⟨T₁, hZone1⟩
  rcases no_two_run_prefix_approx hγ_nq hK (a := 3) (b := 1)
    ⟨by decide, le_refl 3⟩ ⟨le_refl 1, by decide⟩ with ⟨T₂, hZone2⟩
  rcases no_two_run_prefix_approx hγ_nq hK (a := 3) (b := 3)
    ⟨by decide, le_refl 3⟩ ⟨by decide, le_refl 3⟩ with ⟨T₄, hZone4⟩
  rcases no_zone3_mirror_approx hγ hK with ⟨J₃, hZone3⟩
  let J : ℕ := max (max T₁ T₂) (max T₄ J₃) + 1
  rcases (Filter.frequently_atTop.mp hfreq (sepLen J)) with ⟨m, hm_ge, hm_approx⟩
  have hex_j : ∃ k : ℕ, m < sepLen (k + 1) :=
    ⟨m, lt_of_lt_of_le (by omega : m < m + 4) (sepLen_ge_add_three (m + 1))⟩
  classical
  let j : ℕ := Nat.find hex_j
  have hm_lt_next : m < sepLen (j + 1) := Nat.find_spec hex_j
  have hm_ge_nj : sepLen j ≤ m := by
    cases hb_j : j with
    | zero =>
      have : 3 ≤ sepLen J := le_trans (by omega : 3 ≤ J + 3) (sepLen_ge_add_three J)
      rw [sepLen_zero]; omega
    | succ j' =>
      have hnot : ¬ m < sepLen (j' + 1) := Nat.find_min hex_j (by omega : j' < j)
      omega
  have hj_ge_J : J ≤ j := by
    by_contra hlt_J
    have hsucc_le : j + 1 ≤ J := by omega
    have hlen_le : sepLen (j + 1) ≤ sepLen J := by
      rcases eq_or_lt_of_le hsucc_le with heq | hlt
      · rw [heq]
      · exact (sepLen_strictMono hlt).le
    omega
  have hj_pos : 1 ≤ j := by dsimp [J] at hj_ge_J; omega
  let j' : ℕ := j - 1
  have hj_eq : j = j' + 1 := by dsimp [j']; omega
  rw [hj_eq] at hm_lt_next hm_ge_nj hj_ge_J
  set nj : ℕ := sepLen (j' + 1)
  set Lj : ℕ := sepL (j' + 1)
  have hnext_eq : sepLen (j' + 1 + 1) = 2 * nj + 3 * Lj := sepLen_succ (j' + 1)
  have hnj_eq : nj = 2 * sepLen j' + 3 * (2 * sepR j') := sepLen_succ j'
  have hLj_def : Lj = 2 * sepR (j' + 1) := rfl
  have hLj'_def : sepL j' = 2 * sepR j' := rfl
  by_cases hz1 : m ≤ nj + Lj
  · let s : ℕ := m - nj
    have hT₁ : T₁ ≤ sepR j' := by
      have : T₁ ≤ j' + 10 := by dsimp [J] at hj_ge_J; omega
      exact this.trans (sepR_ge j')
    have hlt := hZone1 (sepR j') hT₁ m
      (by omega)
      s
      (by dsimp [s]; omega)
      (fun i hi => by
        apply sepD_zone1 (j' + 1)
        · dsimp [s] at hi; omega
        · dsimp [s] at hi; omega)
      (fun i his hi => by
        have idx : m - 1 - i = sepLen (j' + 1) - 1 - (i - s) := by dsimp [s] at *; omega
        rw [idx]
        exact sepD_trailing_threes j' (by dsimp [s] at *; omega))
    exact absurd hm_approx (not_le_of_gt hlt)
  · by_cases hz2 : m ≤ nj + 2 * Lj
    · let t : ℕ := m - (nj + Lj)
      have hT₂ : T₂ ≤ sepR (j' + 1) := by
        have : T₂ ≤ j' + 1 + 10 := by dsimp [J] at hj_ge_J; omega
        exact this.trans (sepR_ge (j' + 1))
      have hlt := hZone2 (sepR (j' + 1)) hT₂ m
        (by omega)
        t
        (by dsimp [t]; omega)
        (fun i hi => by
          apply sepD_zone2 (j' + 1)
          · dsimp [t] at *; omega
          · dsimp [t] at *; omega)
        (fun i hit hi => by
          apply sepD_zone1 (j' + 1)
          · dsimp [t] at *; omega
          · dsimp [t] at *; omega)
      exact absurd hm_approx (not_le_of_gt hlt)
    · by_cases hz3 : m ≤ 2 * nj + 2 * Lj
      · let m' : ℕ := m - (nj + 2 * Lj)
        have hm_eq : m = nj + 2 * Lj + m' := by dsimp [m']; omega
        have hJ₃ : J₃ ≤ j' + 1 := by dsimp [J] at hj_ge_J; omega
        have hlt := hZone3 (j' + 1) hJ₃ m' (by dsimp [m']; omega) (by dsimp [m']; omega)
        dsimp only at hlt
        rw [← hm_eq] at hlt
        exact absurd hm_approx (not_le_of_gt hlt)
      · let t : ℕ := m - (2 * nj + 2 * Lj)
        have hT₄ : T₄ ≤ sepR j' := by
          have : T₄ ≤ j' + 10 := by dsimp [J] at hj_ge_J; omega
          exact this.trans (sepR_ge j')
        have hlt := hZone4 (sepR j') hT₄ m
          (by omega)
          t
          (by dsimp [t]; omega)
          (fun i hi => by
            apply sepD_zone4 (j' + 1)
            · dsimp [t] at *; omega
            · omega)
          (fun i hit hi => by
            have h1 : m - 1 - i = nj + 2 * Lj + (nj - 1 - (i - t)) := by
              dsimp [t] at *; omega
            rw [h1, sepD_zone3 (j' + 1) (by dsimp [t] at *; omega)]
            exact sepD_trailing_threes j' (by dsimp [t] at *; omega))
        exact absurd hm_approx (not_le_of_gt hlt)

/-! ## Section 5: Headline Theorem 3 — Strict Separation Between Question 2 and `PGL₂(ℚ)` -/

/-- Every `ℚ`-linearly independent rational homography `β` of `sepVal` fails optimal quadratic-rate
simultaneous approximation (`liminf_{q → ∞} q² · ‖q · sepVal‖ · ‖q · β‖ = +∞`). -/
theorem sepVal_no_independent_homography_quadraticLittlewood {β : ℝ}
    (hβ : IsRationalHomographyOf sepVal β)
    (hli : LinearIndependent ℚ (![1, sepVal, β] : Fin 3 → ℝ)) :
    ¬ QuadraticLittlewoodBounded sepVal β := by
  intro hql
  rcases sepVal_props with ⟨_, _, _, _, hbad, hnq⟩
  have hchar := homography_quadraticLittlewood_characterization hbad hnq
  have hP1 : ∃ β' : ℝ, IsRationalHomographyOf sepVal β' ∧
      LinearIndependent ℚ (![1, sepVal, β'] : Fin 3 → ℝ) ∧
      QuadraticLittlewoodBounded sepVal β' :=
    ⟨β, hβ, hli, hql⟩
  have hP4 := hchar.2.2.mp (hchar.2.1.mp (hchar.1.mp hP1))
  exact sepVal_no_mirror_homography hP4

/-- In particular, the reciprocal pair `(sepVal, sepVal⁻¹)` fails
`QuadraticLittlewoodBounded sepVal sepVal⁻¹`. -/
theorem sepVal_not_quadraticLittlewood_inv :
    ¬ QuadraticLittlewoodBounded sepVal sepVal⁻¹ := by
  intro hql
  rcases sepVal_props with ⟨_, _, _, _, hbad, hnq⟩
  have hchar := homography_quadraticLittlewood_characterization hbad hnq
  exact sepVal_no_mirror_homography (hchar.2.2.mp hql)

/-- **Headline Theorem 3 (Strict Separation Between Adamczewski–Bugeaud Question 2 and
Section 4 Rational-Homography Pairs)**:
The explicit recurrent number `sepVal ∈ (0, 1) ∩ Bad₃` is non-quadratic and satisfies:
1. `Alphabet (gaussD (sepVal - ⌊sepVal⌋)) 3`, `IsBadlyApproximable sepVal`, and `Nonquadratic sepVal`;
2. **Complete failure of the `PGL₂(ℚ)` orbit**: for *every* `ℚ`-linearly independent invertible
   rational homography `β` of `sepVal` (and in particular for `β = sepVal⁻¹`),
   `¬ QuadraticLittlewoodBounded sepVal β`;
3. **Continuum-cardinality success of Question 2 in `Bad₃` with constant `≤ 1`**: the set of
   `ℚ`-linearly independent witnesses `β ∈ (0, 1) ∩ Bad₃` satisfying
   `∀ N, ∃ q ≥ max N 1, q² · ‖q · sepVal‖ · ‖q · β‖ ≤ 1` has exact cardinality
   **`Cardinal.continuum`**. -/
theorem homography_question2_strict_separation :
    0 < sepVal ∧ sepVal < 1 ∧
      IsBadlyApproximable sepVal ∧
      Nonquadratic sepVal ∧
      Alphabet (gaussD (sepVal - (⌊sepVal⌋ : ℝ))) 3 ∧
      ¬ QuadraticLittlewoodBounded sepVal sepVal⁻¹ ∧
      (∀ β : ℝ, IsRationalHomographyOf sepVal β →
        LinearIndependent ℚ (![1, sepVal, β] : Fin 3 → ℝ) →
        ¬ QuadraticLittlewoodBounded sepVal β) ∧
      #{β : ℝ | 0 < β ∧ β < 1 ∧ IsBadlyApproximable β ∧
        Alphabet (gaussD (β - (⌊β⌋ : ℝ))) 3 ∧
        LinearIndependent ℚ (![1, sepVal, β] : Fin 3 → ℝ) ∧
        ¬ IsRationalHomographyOf sepVal β ∧
        QuadraticLittlewoodBounded sepVal β ∧
        (∀ N : ℕ, ∃ q : ℕ, max N 1 ≤ q ∧
          (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * sepVal) * nearestIntDist ((q : ℝ) * β) ≤ 1)} =
        continuum := by
  rcases sepVal_props with ⟨h0, h1, _, hgd, hbad, hnq⟩
  refine ⟨h0, h1, hbad, hnq, hgd ▸ sepD_alphabet, sepVal_not_quadraticLittlewood_inv,
    fun β hβ hli => sepVal_no_independent_homography_quadraticLittlewood hβ hli, ?_⟩
  have hd_rec : IsRecurrentSeq (gaussD (sepVal - (⌊sepVal⌋ : ℝ))) := hgd ▸ sepD_recurrent
  have hd_alph : Alphabet (gaussD (sepVal - (⌊sepVal⌋ : ℝ))) 3 := hgd ▸ sepD_alphabet
  rcases cantorVal_quadraticLittlewood_le_one hbad hnq hd_rec with ⟨hd_nper, hle1⟩
  let f : (ℕ → Bool) → ℝ := cantorVal hd_rec hd_nper
  have hf_inj : Function.Injective f := cantorVal_injective hd_rec hd_nper hd_alph
  let E : Set ℝ := {β : ℝ | ¬ LinearIndependent ℚ (![1, sepVal, β] : Fin 3 → ℝ) ∨
    IsRationalHomographyOf sepVal β}
  have hE : E.Countable := countable_dependent_or_homography hbad.irrational
  set W : Set ℝ := {β : ℝ | 0 < β ∧ β < 1 ∧ IsBadlyApproximable β ∧
    Alphabet (gaussD (β - (⌊β⌋ : ℝ))) 3 ∧
    LinearIndependent ℚ (![1, sepVal, β] : Fin 3 → ℝ) ∧
    ¬ IsRationalHomographyOf sepVal β ∧
    QuadraticLittlewoodBounded sepVal β ∧
    (∀ N : ℕ, ∃ q : ℕ, max N 1 ≤ q ∧
      (q : ℝ) ^ 2 * nearestIntDist ((q : ℝ) * sepVal) * nearestIntDist ((q : ℝ) * β) ≤ 1)}
  have hsub : Set.range f \ E ⊆ W := by
    rintro β ⟨⟨ω, rfl⟩, hnotE⟩
    have hp := cantorVal_props hd_rec hd_nper hd_alph ω
    have hli : LinearIndependent ℚ (![1, sepVal, f ω] : Fin 3 → ℝ) := by
      by_contra hdep; exact hnotE (Or.inl hdep)
    have hnhom : ¬ IsRationalHomographyOf sepVal (f ω) := fun hhom => hnotE (Or.inr hhom)
    exact ⟨hp.1, hp.2.1, hp.2.2.2.2.2, hp.2.2.2.2.1, hli, hnhom, ⟨1, hle1 ω⟩, hle1 ω⟩
  refine le_antisymm (mk_real ▸ mk_set_le W) ?_
  have hrange : #(Set.range f) = continuum := by
    have h1 := Cardinal.mk_range_eq_of_injective hf_inj
    simp only [Cardinal.lift_id, Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool,
      Cardinal.two_power_aleph0] at h1
    exact h1
  by_contra hlt
  push Not at hlt
  have hdiff_lt : #(↑(Set.range f \ E)) < continuum :=
    lt_of_le_of_lt (mk_le_mk_of_subset hsub) hlt
  have hE_lt : #E < continuum := (hE.le_aleph0).trans_lt aleph0_lt_continuum
  have hunion : Set.range f ⊆ (Set.range f \ E) ∪ E := fun x hx => by
    by_cases hxE : x ∈ E
    · exact Or.inr hxE
    · exact Or.inl ⟨hx, hxE⟩
  have hle_add : continuum ≤ #(↑(Set.range f \ E)) + #E := by
    rw [← hrange]
    exact (mk_le_mk_of_subset hunion).trans (mk_union_le _ _)
  have hadd_lt : #(↑(Set.range f \ E)) + #E < continuum :=
    Cardinal.add_lt_of_lt aleph0_lt_continuum.le hdiff_lt hE_lt
  exact not_lt_of_ge hle_add hadd_lt

end TruthMines.QuadraticLittlewood
