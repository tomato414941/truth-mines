/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil.Representations

/-!
# Local Archimedean `L`-, `ε`-, and `γ`-Factors

This module defines Langlands's `λ`-constant `λ_{ℂ/ℝ}(ψ_{ℝ, a}) = (sgn a) i` and the
Tate–Langlands local `L`-, `ε`-, and `γ`-factors for continuous semisimple finite-dimensional
complex representations of `W_ℂ` and `W_ℝ`, built directly on Mathlib's `Complex.Gammaℝ` and
`Complex.Gammaℂ`.

It establishes Theorems 3.6 and 3.7(3) following:

* A. W. Knapp, *Local Langlands Correspondence: The Archimedean Case*,
  Proc. Sympos. Pure Math. 55, Part 2 (1994), §3.
* J. Tate, *Number Theoretic Background*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §3.1–§3.4.
* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §5.3.

This is an independent MIT-licensed formalization following the cited
literature; the topic selection and scope were inspired by the archimedean
Weil group and local factor development in
`https://github.com/constantterm/gln` (commit `9924a353`).
-/

@[expose] public section

open scoped Topology

namespace TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil

/-! ### Langlands's `λ`-constant for `ℂ / ℝ` -/

/-- Langlands's `λ`-constant `λ_{ℂ/ℝ}(ψ_{ℝ, a}) = (sgn a) i` (Tate 1979, (3.4.3)). -/
noncomputable def langlandsLambda (a : ℝˣ) : ℂ :=
  signC (a : ℝ) * Complex.I

lemma langlandsLambda_sq (a : ℝˣ) : langlandsLambda a ^ 2 = -1 := by
  rw [langlandsLambda, mul_pow, signC_sq, Complex.I_sq, one_mul]

lemma norm_langlandsLambda (a : ℝˣ) : ‖langlandsLambda a‖ = 1 := by
  rw [langlandsLambda, norm_mul, Complex.norm_I, mul_one]
  by_cases ha : (a : ℝ) < 0 <;> simp [signC, ha]

lemma langlandsLambda_ne_zero (a : ℝˣ) : langlandsLambda a ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_langlandsLambda]; exact one_ne_zero)

lemma langlandsLambda_mul_neg (a : ℝˣ) :
    langlandsLambda a * langlandsLambda (-a) = 1 := by
  have hs : signC (-(a : ℝ)) = -signC (a : ℝ) := by
    by_cases ha : (a : ℝ) < 0
    · have hna : ¬ (-(a : ℝ) < 0) := by linarith
      simp [signC, ha, hna]
    · have hpos : 0 < (a : ℝ) := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero.symm
      have hna : -(a : ℝ) < 0 := by linarith
      simp [signC, ha, hna]
  rw [langlandsLambda, langlandsLambda, Units.val_neg, hs]
  calc signC (a : ℝ) * Complex.I * (-signC (a : ℝ) * Complex.I)
      = -(signC (a : ℝ) ^ 2 * Complex.I ^ 2) := by ring
    _ = 1 := by rw [signC_sq, Complex.I_sq]; norm_num

/-! ### Local factors on irreducible representations -/

/-- Local `L`-factor of `χ_{n, t}` over `ℂ`: `Γ_ℂ(s + t + |n|/2)`. -/
noncomputable def LFactorIrredC (n : ℤ) (t s : ℂ) : ℂ :=
  Complex.Gammaℂ (s + t + (n.natAbs : ℂ) / 2)

/-- Local `ε`-factor of `χ_{n, t}` over `ℂ` with respect to `ψ_{ℂ, a}`:
`(a / |a|)^n |a|^{2(s + t - 1/2)} i^{|n|}`. -/
noncomputable def epsFactorIrredC (n : ℤ) (t s : ℂ) (a : ℂˣ) : ℂ :=
  (complexChar n (s + t - 1 / 2) a : ℂ) * Complex.I ^ n.natAbs

/-- Local `γ`-factor of `χ_{n, t}` over `ℂ` with respect to `ψ_{ℂ, a}`. -/
noncomputable def gammaFactorIrredC (n : ℤ) (t s : ℂ) (a : ℂˣ) : ℂ :=
  epsFactorIrredC n t s a * LFactorIrredC (-n) (-t) (1 - s) / LFactorIrredC n t s

/-- Local `L`-factor of `η̃_{δ, t}` over `ℝ`: `Γ_ℝ(s + t + δ)`. -/
noncomputable def LFactorIrredR1 (δ : ZMod 2) (t s : ℂ) : ℂ :=
  Complex.Gammaℝ (s + t + (δ.val : ℂ))

/-- Local `ε`-factor of `η̃_{δ, t}` over `ℝ` with respect to `ψ_{ℝ, a}`:
`(sgn a)^δ |a|^{s + t - 1/2} i^δ`. -/
noncomputable def epsFactorIrredR1 (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) : ℂ :=
  (realChar δ (s + t - 1 / 2) a : ℂ) * Complex.I ^ δ.val

/-- Local `γ`-factor of `η̃_{δ, t}` over `ℝ` with respect to `ψ_{ℝ, a}`. -/
noncomputable def gammaFactorIrredR1 (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) : ℂ :=
  epsFactorIrredR1 δ t s a * LFactorIrredR1 δ (-t) (1 - s) / LFactorIrredR1 δ t s

/-- Local `L`-factor of `I(n, t)` over `ℝ`: `Γ_ℂ(s + t + |n|/2)`. -/
noncomputable def LFactorIrredR2 (n : ℤ) (t s : ℂ) : ℂ :=
  Complex.Gammaℂ (s + t + (n.natAbs : ℂ) / 2)

/-- Local `ε`-factor of `I(n, t)` over `ℝ` with respect to `ψ_{ℝ, a}`:
`(sgn a)^{n+1} |a|^{2(s + t - 1/2)} i^{|n|+1}`. -/
noncomputable def epsFactorIrredR2 (n : ℤ) (t s : ℂ) (a : ℝˣ) : ℂ :=
  (realChar ((n : ZMod 2) + 1) (2 * (s + t - 1 / 2)) a : ℂ) * Complex.I ^ (n.natAbs + 1)

/-- Local `γ`-factor of `I(n, t)` over `ℝ` with respect to `ψ_{ℝ, a}`. -/
noncomputable def gammaFactorIrredR2 (n : ℤ) (t s : ℂ) (a : ℝˣ) : ℂ :=
  epsFactorIrredR2 n t s a * LFactorIrredR2 n (-t) (1 - s) / LFactorIrredR2 n t s

/-- Local `L`-factor of an indexed irreducible representation of `W_ℝ`. -/
noncomputable def LFactorIrredR : IrredParamR → ℂ → ℂ
  | Sum.inl (δ, t), s => LFactorIrredR1 δ t s
  | Sum.inr (n, t), s => LFactorIrredR2 (n : ℤ) t s

/-- Local `ε`-factor of an indexed irreducible representation of `W_ℝ`. -/
noncomputable def epsFactorIrredR : IrredParamR → ℂ → ℝˣ → ℂ
  | Sum.inl (δ, t), s, a => epsFactorIrredR1 δ t s a
  | Sum.inr (n, t), s, a => epsFactorIrredR2 (n : ℤ) t s a

/-- Dual parameter on `IrredParamC`: `χ_{n, t} ↦ χ_{-n, -t}`. -/
def dualParamC (p : IrredParamC) : IrredParamC := (-p.1, -p.2)

/-- Dual parameter on `IrredParamR`: `η̃_{δ, t} ↦ η̃_{δ, -t}`, `I(n, t) ↦ I(n, -t)`. -/
def dualParamR : IrredParamR → IrredParamR
  | Sum.inl (δ, t) => Sum.inl (δ, -t)
  | Sum.inr (n, t) => Sum.inr (n, -t)

/-- Norm-twist parameter on `IrredParamC`: `χ_{n, t} ↦ χ_{n, t + s₀}`. -/
def twistParamC (s₀ : ℂ) (p : IrredParamC) : IrredParamC := (p.1, p.2 + s₀)

/-- Norm-twist parameter on `IrredParamR`. -/
def twistParamR (s₀ : ℂ) : IrredParamR → IrredParamR
  | Sum.inl (δ, t) => Sum.inl (δ, t + s₀)
  | Sum.inr (n, t) => Sum.inr (n, t + s₀)

/-- Sign-twist parameter on `IrredParamR`. -/
def twistSgnParamR : IrredParamR → IrredParamR
  | Sum.inl (δ, t) => Sum.inl (δ + 1, t)
  | Sum.inr (n, t) => Sum.inr (n, t)

/-- Determinant character value on `a ∈ Fˣ` for an irreducible parameter. -/
noncomputable def detIrredC (p : IrredParamC) (a : ℂˣ) : ℂ :=
  (complexChar p.1 p.2 a : ℂ)

noncomputable def detIrredR : IrredParamR → ℝˣ → ℂ
  | Sum.inl (δ, t), a => (realChar δ t a : ℂ)
  | Sum.inr (n, t), a => (realChar ((n : ZMod 2) + 1) (2 * t) a : ℂ)

/-- Induction multiset `Ind_{W_ℂ}^{W_ℝ}(χ_{n, t})`. -/
def indParam (p : IrredParamC) : Multiset IrredParamR :=
  if h : p.1 = 0 then {Sum.inl (0, p.2), Sum.inl (1, p.2)}
  else {Sum.inr (⟨p.1.natAbs, Int.natAbs_pos.mpr h⟩, p.2)}

/-- Restriction multiset `Res_{W_ℂ}^{W_ℝ}(p)`. -/
def resParam : IrredParamR → Multiset IrredParamC
  | Sum.inl (_, t) => {(0, t)}
  | Sum.inr (n, t) => {((n : ℤ), t), (-(n : ℤ), t)}

/-! ### Helper identities on `ℤ` and `ZMod 2` signs -/

private lemma neg_one_zpow_natAbs (n : ℤ) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
  rcases le_or_gt 0 n with h | h
  · conv_lhs => rw [← Int.natAbs_of_nonneg h]
    exact zpow_natCast (-1 : ℂ) n.natAbs
  · have hneg : n = -(n.natAbs : ℤ) := by omega
    rw [hneg, zpow_neg, zpow_natCast]
    rcases Nat.even_or_odd n.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul]; norm_num
    · rw [hk, pow_add, pow_mul, Int.natAbs_neg, Int.natAbs_natCast, pow_add, pow_mul]
      norm_num

private lemma signC_pow_int_eq_zmod2 (a : ℝˣ) (n : ℤ) :
    signC (a : ℝ) ^ n = signC (a : ℝ) ^ ((n : ZMod 2).val) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : ((k + k : ℤ) : ZMod 2) = 0 := by
      have : (k + k : ℤ) = 2 * k := by ring
      rw [this]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
    rw [hmod, ZMod.val_zero, pow_zero, show k + k = 2 * k by ring, zpow_mul]
    simp [signC_sq]
  · have hmod : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
      push_cast; simp [show (2 : ZMod 2) = 0 by decide]
    rw [hmod, ZMod.val_one, pow_one, zpow_add_one₀ (by
      by_cases ha : (a : ℝ) < 0 <;> simp [signC, ha]), zpow_mul]
    simp [signC_sq]

private lemma zmod2_val_cases (δ : ZMod 2) : δ = 0 ∨ δ = 1 := by
  fin_cases δ
  · left; rfl
  · right; rfl

private lemma realChar_neg_one_zmod2 (δ : ZMod 2) (t : ℂ) :
    (realChar δ t (-1) : ℂ) = (-1 : ℂ) ^ δ.val := by
  simp [realChar_coe, signC]

/-! ### Core identities on the three irreducible families (Theorem 3.6) -/

-- Analyticity and nonvanishing
lemma differentiable_LFactorIrredC_inv (n : ℤ) (t : ℂ) :
    Differentiable ℂ (fun s => (LFactorIrredC n t s)⁻¹) := by
  unfold LFactorIrredC
  exact Complex.differentiable_Gammaℂ_inv.comp (by fun_prop)

lemma differentiable_LFactorIrredR1_inv (δ : ZMod 2) (t : ℂ) :
    Differentiable ℂ (fun s => (LFactorIrredR1 δ t s)⁻¹) := by
  unfold LFactorIrredR1
  exact Complex.differentiable_Gammaℝ_inv.comp (by fun_prop)

lemma differentiable_LFactorIrredR2_inv (n : ℤ) (t : ℂ) :
    Differentiable ℂ (fun s => (LFactorIrredR2 n t s)⁻¹) := by
  unfold LFactorIrredR2
  exact Complex.differentiable_Gammaℂ_inv.comp (by fun_prop)

lemma LFactorIrredC_ne_zero_of_re_pos (n : ℤ) (t s : ℂ)
    (h : 0 < (s + t + (n.natAbs : ℂ) / 2).re) : LFactorIrredC n t s ≠ 0 := by
  rw [LFactorIrredC, Complex.Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _)) (Complex.Gamma_ne_zero_of_re_pos h)

lemma LFactorIrredR1_ne_zero_of_re_pos (δ : ZMod 2) (t s : ℂ)
    (h : 0 < (s + t + (δ.val : ℂ)).re) : LFactorIrredR1 δ t s ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos h

lemma LFactorIrredR2_ne_zero_of_re_pos (n : ℤ) (t s : ℂ)
    (h : 0 < (s + t + (n.natAbs : ℂ) / 2).re) : LFactorIrredR2 n t s ≠ 0 :=
  LFactorIrredC_ne_zero_of_re_pos n t s h

lemma differentiable_epsFactorIrredC (n : ℤ) (t : ℂ) (a : ℂˣ) :
    Differentiable ℂ (fun s => epsFactorIrredC n t s a) := by
  have heq : (fun s => epsFactorIrredC n t s a) = fun s =>
      ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n *
        Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) * Complex.I ^ n.natAbs := by
    ext s; simp [epsFactorIrredC, complexChar_coe]
  rw [heq]; fun_prop

lemma differentiable_epsFactorIrredR1 (δ : ZMod 2) (t : ℂ) (a : ℝˣ) :
    Differentiable ℂ (fun s => epsFactorIrredR1 δ t s a) := by
  have heq : (fun s => epsFactorIrredR1 δ t s a) = fun s =>
      signC (a : ℝ) ^ δ.val *
        Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ δ.val := by
    ext s; simp [epsFactorIrredR1, realChar_coe]
  rw [heq]; fun_prop

lemma differentiable_epsFactorIrredR2 (n : ℤ) (t : ℂ) (a : ℝˣ) :
    Differentiable ℂ (fun s => epsFactorIrredR2 n t s a) := by
  have heq : (fun s => epsFactorIrredR2 n t s a) = fun s =>
      signC (a : ℝ) ^ ((n : ZMod 2) + 1).val *
        Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ (n.natAbs + 1) := by
    ext s; simp [epsFactorIrredR2, realChar_coe]
  rw [heq]; fun_prop

lemma epsFactorIrredC_ne_zero (n : ℤ) (t s : ℂ) (a : ℂˣ) : epsFactorIrredC n t s a ≠ 0 :=
  mul_ne_zero (complexChar n (s + t - 1 / 2) a).ne_zero (pow_ne_zero _ Complex.I_ne_zero)

lemma epsFactorIrredR1_ne_zero (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) : epsFactorIrredR1 δ t s a ≠ 0 :=
  mul_ne_zero (realChar δ (s + t - 1 / 2) a).ne_zero (pow_ne_zero _ Complex.I_ne_zero)

lemma epsFactorIrredR2_ne_zero (n : ℤ) (t s : ℂ) (a : ℝˣ) : epsFactorIrredR2 n t s a ≠ 0 :=
  mul_ne_zero (realChar ((n : ZMod 2) + 1) (2 * (s + t - 1 / 2)) a).ne_zero
    (pow_ne_zero _ Complex.I_ne_zero)

lemma norm_epsFactorIrredC_half (n : ℤ) {t : ℂ} (ht : t.re = 0) (a : ℂˣ) :
    ‖epsFactorIrredC n t (1 / 2) a‖ = 1 := by
  simp only [epsFactorIrredC, add_sub_cancel_left, complexChar_coe, norm_mul, norm_pow,
    norm_zpow, norm_div, Complex.norm_real, norm_norm, Complex.norm_I, one_pow, mul_one]
  rw [div_self (norm_ne_zero_iff.mpr a.ne_zero), one_zpow, one_mul, Complex.norm_exp]
  simp [ht]

lemma norm_epsFactorIrredR1_half (δ : ZMod 2) {t : ℂ} (ht : t.re = 0) (a : ℝˣ) :
    ‖epsFactorIrredR1 δ t (1 / 2) a‖ = 1 := by
  simp only [epsFactorIrredR1, add_sub_cancel_left, realChar_coe, norm_mul, norm_pow,
    Complex.norm_I, one_pow, mul_one, Complex.norm_exp]
  have hs : ‖signC (a : ℝ)‖ = 1 := by by_cases ha : (a : ℝ) < 0 <;> simp [signC, ha]
  simp [hs, ht]

lemma norm_epsFactorIrredR2_half (n : ℤ) {t : ℂ} (ht : t.re = 0) (a : ℝˣ) :
    ‖epsFactorIrredR2 n t (1 / 2) a‖ = 1 := by
  simp only [epsFactorIrredR2, add_sub_cancel_left, realChar_coe, norm_mul, norm_pow,
    Complex.norm_I, one_pow, mul_one, Complex.norm_exp]
  have hs : ‖signC (a : ℝ)‖ = 1 := by by_cases ha : (a : ℝ) < 0 <;> simp [signC, ha]
  simp [hs, ht]

-- Additive-character scaling (Theorem 3.6(5))
lemma epsFactorIrredC_scale (n : ℤ) (t s : ℂ) (a : ℂˣ) :
    epsFactorIrredC n t s a =
      detIrredC (n, t) a * ((normAbsC (a : ℂ) : ℝ) : ℂ) ^ (s - 1 / 2) *
        epsFactorIrredC n t s 1 := by
  simp only [epsFactorIrredC, detIrredC, map_one, Units.val_one, one_mul,
    complexChar_coe, normAbsC_eq_norm_sq]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr a.ne_zero)).ne'),
    ← Complex.ofReal_log (sq_nonneg _), Real.log_pow]
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) =
      Complex.exp (2 * t * (Real.log ‖(a : ℂ)‖ : ℂ)) *
        Complex.exp (((((2 : ℕ) * Real.log ‖(a : ℂ)‖ : ℝ) : ℂ) * (s - 1 / 2))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

lemma epsFactorIrredR1_scale (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR1 δ t s a =
      detIrredR (Sum.inl (δ, t)) a * ((|(a : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2) *
        epsFactorIrredR1 δ t s 1 := by
  simp only [epsFactorIrredR1, detIrredR, map_one, Units.val_one, one_mul, realChar_coe]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast abs_ne_zero.mpr a.ne_zero),
    ← Complex.ofReal_log (abs_nonneg _)]
  have hexp : Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) =
      Complex.exp (t * (Real.log |(a : ℝ)| : ℂ)) *
        Complex.exp ((Real.log |(a : ℝ)| : ℂ) * (s - 1 / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

lemma epsFactorIrredR2_scale (n : ℕ+) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR2 (n : ℤ) t s a =
      detIrredR (Sum.inr (n, t)) a *
        ((|(a : ℝ)| : ℝ) : ℂ) ^ (2 * (s - 1 / 2)) *
        epsFactorIrredR2 (n : ℤ) t s 1 := by
  simp only [epsFactorIrredR2, detIrredR, map_one, Units.val_one, one_mul, realChar_coe]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast abs_ne_zero.mpr a.ne_zero),
    ← Complex.ofReal_log (abs_nonneg _)]
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) =
      Complex.exp (2 * t * (Real.log |(a : ℝ)| : ℂ)) *
        Complex.exp ((Real.log |(a : ℝ)| : ℂ) * (2 * (s - 1 / 2))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; simp only [Int.natAbs_natCast, Int.cast_natCast]; ring

-- Duality / involution identities (Theorem 3.6(6))
lemma epsFactorIrredC_mul_dual_neg (n : ℤ) (t s : ℂ) (a : ℂˣ) :
    epsFactorIrredC n t s a * epsFactorIrredC (-n) (-t) (1 - s) (-a) = 1 := by
  simp only [epsFactorIrredC, complexChar_coe, Units.val_neg, norm_neg, Int.natAbs_neg]
  have hI : Complex.I ^ n.natAbs * Complex.I ^ n.natAbs = (-1 : ℂ) ^ n.natAbs := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  have hsign : ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * (-(a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n) =
      (-1 : ℂ) ^ n := by
    rw [neg_div, zpow_neg, show -((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) = (-1 : ℂ) * ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) by ring,
      mul_zpow, mul_inv, ← mul_assoc,
      show ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * ((-1 : ℂ) ^ n)⁻¹ = ((-1 : ℂ) ^ n)⁻¹ * ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n by ring]
    rw [show ((-1 : ℂ) ^ n)⁻¹ * ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * (((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n)⁻¹ =
        ((-1 : ℂ) ^ n)⁻¹ * 1 by
          rw [mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ (div_ne_zero a.ne_zero
            (by exact_mod_cast norm_ne_zero_iff.mpr a.ne_zero)))]]
    rw [mul_one]
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring, zpow_mul]; norm_num
    · rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) *
      Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show 2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ) +
      2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ) = 0 by ring, Complex.exp_zero]
  calc ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) * Complex.I ^ n.natAbs *
          ((-(a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) * Complex.I ^ n.natAbs)
      = (((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * (-(a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n)) *
          (Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ))) *
          (Complex.I ^ n.natAbs * Complex.I ^ n.natAbs) := by ring
    _ = (-1 : ℂ) ^ n * 1 * (-1 : ℂ) ^ n.natAbs := by rw [hsign, hexp, hI]
    _ = (-1 : ℂ) ^ n.natAbs * (-1 : ℂ) ^ n.natAbs := by rw [mul_one, neg_one_zpow_natAbs]
    _ = 1 := by rw [← mul_pow]; norm_num

lemma epsFactorIrredR1_mul_dual_neg (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR1 δ t s a * epsFactorIrredR1 δ (-t) (1 - s) (-a) = 1 := by
  simp only [epsFactorIrredR1, realChar_coe, Units.val_neg, abs_neg]
  have hs : signC (-(a : ℝ)) = -signC (a : ℝ) := by
    by_cases ha : (a : ℝ) < 0
    · have hna : ¬ (-(a : ℝ) < 0) := by linarith
      simp [signC, ha, hna]
    · have hpos : 0 < (a : ℝ) := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero.symm
      have hna : -(a : ℝ) < 0 := by linarith
      simp [signC, ha, hna]
  have hexp : Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) = 1 := by
    rw [← Complex.exp_add, show (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) +
      (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) = 0 by ring, Complex.exp_zero]
  have hI : Complex.I ^ δ.val * Complex.I ^ δ.val = (-1 : ℂ) ^ δ.val := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  rw [hs]
  calc signC (a : ℝ) ^ δ.val * Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ δ.val *
          ((-signC (a : ℝ)) ^ δ.val * Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.I ^ δ.val)
      = (signC (a : ℝ) * (-signC (a : ℝ))) ^ δ.val *
          (Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ))) *
          (Complex.I ^ δ.val * Complex.I ^ δ.val) := by rw [mul_pow]; ring
    _ = (-1 : ℂ) ^ δ.val * 1 * (-1 : ℂ) ^ δ.val := by
        rw [show signC (a : ℝ) * (-signC (a : ℝ)) = -(signC (a : ℝ) ^ 2) by ring,
          signC_sq, hexp, hI]
    _ = 1 := by rw [mul_one, ← mul_pow]; norm_num

lemma epsFactorIrredR2_mul_dual_neg (n : ℤ) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR2 n t s a * epsFactorIrredR2 n (-t) (1 - s) (-a) = 1 := by
  simp only [epsFactorIrredR2, realChar_coe, Units.val_neg, abs_neg]
  have hs : signC (-(a : ℝ)) = -signC (a : ℝ) := by
    by_cases ha : (a : ℝ) < 0
    · have hna : ¬ (-(a : ℝ) < 0) := by linarith
      simp [signC, ha, hna]
    · have hpos : 0 < (a : ℝ) := lt_of_le_of_ne (not_lt.mp ha) a.ne_zero.symm
      have hna : -(a : ℝ) < 0 := by linarith
      simp [signC, ha, hna]
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) = 1 := by
    rw [← Complex.exp_add, show 2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) +
      2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) = 0 by ring, Complex.exp_zero]
  have hI : Complex.I ^ (n.natAbs + 1) * Complex.I ^ (n.natAbs + 1) = (-1 : ℂ) ^ (n.natAbs + 1) := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  have hpar : (-1 : ℂ) ^ ((n : ZMod 2) + 1).val = (-1 : ℂ) ^ (n.natAbs + 1) := by
    have := signC_pow_int_eq_zmod2 (-1) (n + 1)
    rw [show signC ((-1 : ℝˣ) : ℝ) = -1 by simp [signC]] at this
    rw [show (((n + 1 : ℤ) : ZMod 2)) = (n : ZMod 2) + 1 by push_cast; rfl] at this
    rw [← this, neg_one_zpow_natAbs]
    have hmod_eq : (n + 1).natAbs % 2 = (n.natAbs + 1) % 2 := by omega
    have hpow_mod : ∀ m : ℕ, (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m % 2) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m 2]
      rw [pow_add, pow_mul]; norm_num
    rw [hpow_mod (n + 1).natAbs, hpow_mod (n.natAbs + 1), hmod_eq]
  rw [hs]
  calc signC (a : ℝ) ^ ((n : ZMod 2) + 1).val *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ (n.natAbs + 1) *
          ((-signC (a : ℝ)) ^ ((n : ZMod 2) + 1).val *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.I ^ (n.natAbs + 1))
      = (signC (a : ℝ) * (-signC (a : ℝ))) ^ ((n : ZMod 2) + 1).val *
          (Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ))) *
          (Complex.I ^ (n.natAbs + 1) * Complex.I ^ (n.natAbs + 1)) := by rw [mul_pow]; ring
    _ = (-1 : ℂ) ^ ((n : ZMod 2) + 1).val * 1 * (-1 : ℂ) ^ (n.natAbs + 1) := by
        rw [show signC (a : ℝ) * (-signC (a : ℝ)) = -(signC (a : ℝ) ^ 2) by ring,
          signC_sq, hexp, hI]
    _ = (-1 : ℂ) ^ (n.natAbs + 1) * (-1 : ℂ) ^ (n.natAbs + 1) := by rw [mul_one, hpar]
    _ = 1 := by rw [← mul_pow]; norm_num

-- Induction and restriction compatibility (Theorem 3.6(7))
lemma epsFactorIrredR2_eq_lambda_mul_epsFactorIrredC (n : ℤ) (t s : ℂ) (a : ℝˣ) :
    langlandsLambda a * epsFactorIrredC n t s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
      epsFactorIrredR2 n t s a := by
  simp only [langlandsLambda, epsFactorIrredC, epsFactorIrredR2, complexChar_coe, realChar_coe,
    Units.coe_map, MonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe, Complex.norm_real]
  have hdiv : (a : ℂ) / (‖(a : ℝ)‖ : ℂ) = signC (a : ℝ) := by
    rw [Real.norm_eq_abs, signC_eq_div_abs a.ne_zero]
  rw [hdiv, Real.norm_eq_abs, signC_pow_int_eq_zmod2 a n]
  have hval : signC (a : ℝ) * signC (a : ℝ) ^ (n : ZMod 2).val =
      signC (a : ℝ) ^ ((n : ZMod 2) + 1).val := by
    rcases zmod2_val_cases (n : ZMod 2) with h | h <;> rw [h]
    · simp [show (1 : ZMod 2).val = 1 by decide]
    · simp [show (1 + 1 : ZMod 2) = 0 by decide, show (1 : ZMod 2).val = 1 by decide, ← sq, signC_sq]
  calc signC (a : ℝ) * Complex.I *
          (signC (a : ℝ) ^ (n : ZMod 2).val *
            Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ n.natAbs)
      = (signC (a : ℝ) * signC (a : ℝ) ^ (n : ZMod 2).val) *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
          (Complex.I ^ n.natAbs * Complex.I) := by ring
    _ = signC (a : ℝ) ^ ((n : ZMod 2) + 1).val *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
          Complex.I ^ (n.natAbs + 1) := by rw [hval, ← pow_succ]

lemma epsFactorIrredR1_pair_eq_lambda_mul_epsFactorIrredC (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR1 0 t s a * epsFactorIrredR1 1 t s a =
      langlandsLambda a * epsFactorIrredC 0 t s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
  simp only [epsFactorIrredR1, langlandsLambda, epsFactorIrredC,
    realChar_coe, complexChar_coe, ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide,
    pow_zero, pow_one, one_mul, mul_one, Int.natAbs_zero, zpow_zero, Units.coe_map,
    MonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  have hexp : Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) =
      Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [show Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      (signC (a : ℝ) * Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I) =
      signC (a : ℝ) * Complex.I *
        (Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
          Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ))) by ring, hexp]

lemma LFactorIrredR1_pair_eq_LFactorIrredC (t s : ℂ) :
    LFactorIrredR1 0 t s * LFactorIrredR1 1 t s = LFactorIrredC 0 t s := by
  simp only [LFactorIrredR1, LFactorIrredC, ZMod.val_zero,
    show (1 : ZMod 2).val = 1 by decide, Nat.cast_zero, Nat.cast_one, add_zero,
    Int.natAbs_zero, zero_div]
  exact Complex.Gammaℝ_mul_Gammaℝ_add_one (s + t)

/-! ### Classical specializations (Theorem 3.6(8)) -/

@[simp] lemma LFactorIrredR1_trivial (s : ℂ) :
    LFactorIrredR1 0 0 s = Complex.Gammaℝ s := by
  simp [LFactorIrredR1]

@[simp] lemma epsFactorIrredR1_trivial (s : ℂ) :
    epsFactorIrredR1 0 0 s 1 = 1 := by
  simp [epsFactorIrredR1]

@[simp] lemma LFactorIrredR1_sgn (s : ℂ) :
    LFactorIrredR1 1 0 s = Complex.Gammaℝ (s + 1) := by
  simp [LFactorIrredR1, show (1 : ZMod 2).val = 1 by decide]

@[simp] lemma epsFactorIrredR1_sgn (s : ℂ) :
    epsFactorIrredR1 1 0 s 1 = Complex.I := by
  simp [epsFactorIrredR1, show (1 : ZMod 2).val = 1 by decide]

lemma LFactorIrredR2_discrete_series {k : ℕ} (hk : 2 ≤ k) (s : ℂ) :
    LFactorIrredR2 ((k : ℤ) - 1) 0 s = Complex.Gammaℂ (s + ((k : ℂ) - 1) / 2) := by
  simp only [LFactorIrredR2, add_zero]
  have : (((k : ℤ) - 1).natAbs : ℂ) = (k : ℂ) - 1 := by
    rw [show ((k : ℤ) - 1).natAbs = k - 1 by omega, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [this]

lemma epsFactorIrredR2_discrete_series {k : ℕ} (hk : 2 ≤ k) (s : ℂ) :
    epsFactorIrredR2 ((k : ℤ) - 1) 0 s 1 = Complex.I ^ k := by
  simp only [epsFactorIrredR2, map_one, Units.val_one, one_mul]
  rw [show ((k : ℤ) - 1).natAbs + 1 = k by omega]

/-! ### Explicit pole locations and simple-pole residues (Theorem 3.6(3)) -/

/-- Zeros of `Γ_ℂ(s)⁻¹` are precisely the nonpositive integers `s = -k` (`k : ℕ`). -/
lemma Gammaℂ_eq_zero_iff (s : ℂ) :
    Complex.Gammaℂ s = 0 ↔ ∃ k : ℕ, s = -(k : ℂ) := by
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_eq_zero,
    Complex.Gammaℝ_eq_zero_iff, Complex.Gammaℝ_eq_zero_iff]
  constructor
  · rintro (⟨m, rfl⟩ | ⟨m, hm⟩)
    · exact ⟨2 * m, by push_cast; ring⟩
    · refine ⟨2 * m + 1, ?_⟩
      have : s = -(2 * (m : ℂ)) - 1 := eq_sub_of_add_eq hm
      rw [this]; push_cast; ring
  · rintro ⟨k, rfl⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; exact ⟨m, by push_cast; ring⟩
    · right; exact ⟨m, by push_cast; ring⟩

lemma LFactorIrredC_inv_eq_zero_iff (n : ℤ) (t s : ℂ) :
    (LFactorIrredC n t s)⁻¹ = 0 ↔ ∃ k : ℕ, s = -t - (n.natAbs : ℂ) / 2 - (k : ℂ) := by
  rw [inv_eq_zero, LFactorIrredC, Gammaℂ_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

lemma LFactorIrredR1_inv_eq_zero_iff (δ : ZMod 2) (t s : ℂ) :
    (LFactorIrredR1 δ t s)⁻¹ = 0 ↔ ∃ k : ℕ, s = -t - (δ.val : ℂ) - 2 * (k : ℂ) := by
  rw [inv_eq_zero, LFactorIrredR1, Complex.Gammaℝ_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

lemma LFactorIrredR2_inv_eq_zero_iff (n : ℤ) (t s : ℂ) :
    (LFactorIrredR2 n t s)⁻¹ = 0 ↔ ∃ k : ℕ, s = -t - (n.natAbs : ℂ) / 2 - (k : ℂ) :=
  LFactorIrredC_inv_eq_zero_iff n t s

/-- `Γ_ℝ` has a simple pole at every nonpositive even integer `-2k`. -/
lemma Gammaℝ_simple_pole (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto (fun s : ℂ => (s + 2 * (k : ℂ)) * Complex.Gammaℝ s)
        (𝓝[≠] (-(2 * (k : ℂ)))) (𝓝 c) := by
  induction k with
  | zero =>
    refine ⟨2, two_ne_zero, ?_⟩
    simpa using Complex.Gammaℝ_residue_zero
  | succ k ih =>
    obtain ⟨c, hc, htend⟩ := ih
    refine ⟨-(2 * (Real.pi : ℂ) * c) / (2 * ((k : ℂ) + 1)), ?_, ?_⟩
    · refine div_ne_zero ?_ ?_
      · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
          (by exact_mod_cast Real.pi_ne_zero)) hc)
      · exact_mod_cast (by positivity : (0 : ℝ) < 2 * (k + 1)).ne'
    · have hshift : Filter.Tendsto (fun s : ℂ => s + 2)
          (𝓝[≠] (-(2 * ((k + 1 : ℕ) : ℂ)))) (𝓝[≠] (-(2 * (k : ℂ)))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hlim : -(2 * ((k + 1 : ℕ) : ℂ)) + 2 = -(2 * (k : ℂ)) := by push_cast; ring
          have hc : Continuous (fun s : ℂ => s + 2) := continuous_id.add continuous_const
          have hc' := (hc.tendsto (-(2 * ((k + 1 : ℕ) : ℂ)))).mono_left
            (nhdsWithin_le_nhds (s := ({-(2 * ((k + 1 : ℕ) : ℂ))}ᶜ : Set ℂ)))
          rwa [hlim] at hc'
        · filter_upwards [self_mem_nhdsWithin] with s hs
          change s + 2 ≠ -(2 * (k : ℂ))
          intro heq
          exact hs (show s = -(2 * ((k + 1 : ℕ) : ℂ)) by push_cast at heq ⊢; linear_combination heq)
      have hcomp := htend.comp hshift
      have hden : Filter.Tendsto (fun s : ℂ => s)
          (𝓝[≠] (-(2 * ((k + 1 : ℕ) : ℂ)))) (𝓝 (-(2 * ((k : ℂ) + 1)))) := by
        have h : Filter.Tendsto (fun s : ℂ => s)
            (𝓝[≠] (-(2 * ((k + 1 : ℕ) : ℂ)))) (𝓝 (-(2 * ((k + 1 : ℕ) : ℂ)))) :=
          Filter.Tendsto.mono_left Filter.tendsto_id
            (nhdsWithin_le_nhds (s := ({-(2 * ((k + 1 : ℕ) : ℂ))}ᶜ : Set ℂ)))
        exact h.mono_right (le_of_eq (congrArg 𝓝 (by push_cast; ring)))
      have hne_lim : (-(2 * ((k : ℂ) + 1))) ≠ 0 := by
        have : (0 : ℝ) < 2 * (k + 1) := by positivity
        exact neg_ne_zero.mpr (by exact_mod_cast this.ne')
      have hquot := (hcomp.const_mul (2 * (Real.pi : ℂ))).div hden hne_lim
      have hlim_eq : 2 * (Real.pi : ℂ) * c / -(2 * ((k : ℂ) + 1)) =
          -(2 * (Real.pi : ℂ) * c) / (2 * ((k : ℂ) + 1)) := by rw [div_neg, neg_div]
      rw [hlim_eq] at hquot
      refine hquot.congr' ?_
      have hmem : ∀ᶠ s : ℂ in 𝓝[≠] (-(2 * ((k + 1 : ℕ) : ℂ))), s ≠ 0 := by
        have hne' : (-(2 * ((k + 1 : ℕ) : ℂ))) ≠ 0 := by
          rwa [show -(2 * ((k + 1 : ℕ) : ℂ)) = -(2 * ((k : ℂ) + 1)) by push_cast; ring]
        exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hne')
      filter_upwards [hmem] with s hs
      have hg := Complex.Gammaℝ_add_two hs
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      change 2 * (Real.pi : ℂ) * ((s + 2 + 2 * (k : ℂ)) * Complex.Gammaℝ (s + 2)) / s =
        (s + 2 * ((k + 1 : ℕ) : ℂ)) * Complex.Gammaℝ s
      rw [hg, show s + 2 + 2 * (k : ℂ) = s + 2 * ((k + 1 : ℕ) : ℂ) by push_cast; ring]
      field_simp [hs, hpi_ne]

/-- `Γ_ℂ` has a simple pole at every nonpositive integer `-k`. -/
lemma Gammaℂ_simple_pole (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto (fun s : ℂ => (s + (k : ℂ)) * Complex.Gammaℂ s)
        (𝓝[≠] (-(k : ℂ))) (𝓝 c) := by
  induction k with
  | zero =>
    refine ⟨2, two_ne_zero, ?_⟩
    have h1 : Filter.Tendsto (fun s : ℂ => Complex.Gammaℝ (s + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have hcont : ContinuousAt Complex.Gammaℝ (1 : ℂ) := by
        have hpos : Complex.Gammaℝ 1 ≠ 0 := by rw [Complex.Gammaℝ_one]; exact one_ne_zero
        have hd : DifferentiableAt ℂ (fun s => (Complex.Gammaℝ s)⁻¹) 1 :=
          Complex.differentiable_Gammaℝ_inv 1
        have hinv : ContinuousAt (fun s => ((Complex.Gammaℝ s)⁻¹)⁻¹) 1 :=
          (hd.inv (inv_ne_zero hpos)).continuousAt
        exact hinv.congr (Filter.Eventually.of_forall fun s => inv_inv (Complex.Gammaℝ s))
      have hlim : Filter.Tendsto (fun s : ℂ => s + 1) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
        have hc : Continuous (fun s : ℂ => s + 1) := continuous_id.add continuous_const
        simpa using (hc.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)}ᶜ : Set ℂ)))
      have hcomp := hcont.tendsto.comp hlim
      rwa [Complex.Gammaℝ_one] at hcomp
    have hmul := Complex.Gammaℝ_residue_zero.mul h1
    rw [mul_one] at hmul
    simp only [Nat.cast_zero, neg_zero, add_zero]
    refine hmul.congr fun s => ?_
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    ring
  | succ k ih =>
    obtain ⟨c, hc, htend⟩ := ih
    refine ⟨-(2 * (Real.pi : ℂ) * c) / ((k : ℂ) + 1), ?_, ?_⟩
    · refine div_ne_zero ?_ ?_
      · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
          (by exact_mod_cast Real.pi_ne_zero)) hc)
      · exact_mod_cast (by positivity : (0 : ℝ) < k + 1).ne'
    · have hshift : Filter.Tendsto (fun s : ℂ => s + 1)
          (𝓝[≠] (-((k + 1 : ℕ) : ℂ))) (𝓝[≠] (-(k : ℂ))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hlim : -((k + 1 : ℕ) : ℂ) + 1 = -(k : ℂ) := by push_cast; ring
          have hc : Continuous (fun s : ℂ => s + 1) := continuous_id.add continuous_const
          simpa [hlim] using (hc.tendsto (-((k + 1 : ℕ) : ℂ))).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          change s + 1 ≠ -(k : ℂ)
          intro heq
          exact hs (show s = -((k + 1 : ℕ) : ℂ) by push_cast at heq ⊢; linear_combination heq)
      have hcomp := htend.comp hshift
      have hden : Filter.Tendsto (fun s : ℂ => s)
          (𝓝[≠] (-((k + 1 : ℕ) : ℂ))) (𝓝 (-((k : ℂ) + 1))) := by
        have h : Filter.Tendsto (fun s : ℂ => s)
            (𝓝[≠] (-((k + 1 : ℕ) : ℂ))) (𝓝 (-((k + 1 : ℕ) : ℂ))) :=
          Filter.Tendsto.mono_left Filter.tendsto_id
            (nhdsWithin_le_nhds (s := ({-((k + 1 : ℕ) : ℂ)}ᶜ : Set ℂ)))
        exact h.mono_right (le_of_eq (congrArg 𝓝 (by push_cast; ring)))
      have hne_lim : (-((k : ℂ) + 1)) ≠ 0 :=
        neg_ne_zero.mpr (by exact_mod_cast (by positivity : (0 : ℝ) < k + 1).ne')
      have hquot := (hcomp.const_mul (2 * (Real.pi : ℂ))).div hden hne_lim
      have hlim_eq : 2 * (Real.pi : ℂ) * c / -((k : ℂ) + 1) =
          -(2 * (Real.pi : ℂ) * c) / ((k : ℂ) + 1) := by rw [div_neg, neg_div]
      rw [hlim_eq] at hquot
      refine hquot.congr' ?_
      have hmem : ∀ᶠ s : ℂ in 𝓝[≠] (-((k + 1 : ℕ) : ℂ)), s ≠ 0 := by
        have hne' : (-((k + 1 : ℕ) : ℂ)) ≠ 0 := by
          rwa [show -((k + 1 : ℕ) : ℂ) = -((k : ℂ) + 1) by push_cast; ring]
        exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hne')
      filter_upwards [hmem] with s hs
      have hg := Complex.Gammaℂ_add_one hs
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      change 2 * (Real.pi : ℂ) * ((s + 1 + (k : ℂ)) * Complex.Gammaℂ (s + 1)) / s =
        (s + ((k + 1 : ℕ) : ℂ)) * Complex.Gammaℂ s
      rw [hg, show s + 1 + (k : ℂ) = s + ((k + 1 : ℕ) : ℂ) by push_cast; ring]
      field_simp [hs, hpi_ne]

lemma LFactorIrredC_simple_pole (n : ℤ) (t : ℂ) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto
        (fun s : ℂ => (s - (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))) * LFactorIrredC n t s)
        (𝓝[≠] (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))) (𝓝 c) := by
  obtain ⟨c, hc, htend⟩ := Gammaℂ_simple_pole k
  refine ⟨c, hc, ?_⟩
  have hshift : Filter.Tendsto (fun s : ℂ => s + t + (n.natAbs : ℂ) / 2)
      (𝓝[≠] (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))) (𝓝[≠] (-(k : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hlim : (-t - (n.natAbs : ℂ) / 2 - (k : ℂ)) + t + (n.natAbs : ℂ) / 2 = -(k : ℂ) := by ring
      have hc : Continuous (fun s : ℂ => s + t + (n.natAbs : ℂ) / 2) :=
        (continuous_id.add continuous_const).add continuous_const
      have hc' := (hc.tendsto (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))).mono_left
        (nhdsWithin_le_nhds (s := ({-t - (n.natAbs : ℂ) / 2 - (k : ℂ)}ᶜ : Set ℂ)))
      rwa [hlim] at hc'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s + t + (n.natAbs : ℂ) / 2 ≠ -(k : ℂ)
      intro heq
      exact hs (show s = -t - (n.natAbs : ℂ) / 2 - (k : ℂ) by linear_combination heq)
  refine (htend.comp hshift).congr fun s => ?_
  simp only [Function.comp_apply, LFactorIrredC]
  congr 1; ring

lemma LFactorIrredR1_simple_pole (δ : ZMod 2) (t : ℂ) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto
        (fun s : ℂ => (s - (-t - (δ.val : ℂ) - 2 * (k : ℂ))) * LFactorIrredR1 δ t s)
        (𝓝[≠] (-t - (δ.val : ℂ) - 2 * (k : ℂ))) (𝓝 c) := by
  obtain ⟨c, hc, htend⟩ := Gammaℝ_simple_pole k
  refine ⟨c, hc, ?_⟩
  have hshift : Filter.Tendsto (fun s : ℂ => s + t + (δ.val : ℂ))
      (𝓝[≠] (-t - (δ.val : ℂ) - 2 * (k : ℂ))) (𝓝[≠] (-(2 * (k : ℂ)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hlim : (-t - (δ.val : ℂ) - 2 * (k : ℂ)) + t + (δ.val : ℂ) = -(2 * (k : ℂ)) := by ring
      have hc : Continuous (fun s : ℂ => s + t + (δ.val : ℂ)) :=
        (continuous_id.add continuous_const).add continuous_const
      have hc' := (hc.tendsto (-t - (δ.val : ℂ) - 2 * (k : ℂ))).mono_left
        (nhdsWithin_le_nhds (s := ({-t - (δ.val : ℂ) - 2 * (k : ℂ)}ᶜ : Set ℂ)))
      rwa [hlim] at hc'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s + t + (δ.val : ℂ) ≠ -(2 * (k : ℂ))
      intro heq
      exact hs (show s = -t - (δ.val : ℂ) - 2 * (k : ℂ) by linear_combination heq)
  refine (htend.comp hshift).congr fun s => ?_
  simp only [Function.comp_apply, LFactorIrredR1]
  congr 1; ring

lemma LFactorIrredR2_simple_pole (n : ℤ) (t : ℂ) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto
        (fun s : ℂ => (s - (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))) * LFactorIrredR2 n t s)
        (𝓝[≠] (-t - (n.natAbs : ℂ) / 2 - (k : ℂ))) (𝓝 c) :=
  LFactorIrredC_simple_pole n t k

/-! ### Multiset extensions of local factors -/

/-- Local `L`-factor on a multiset of complex irreducible parameters. -/
noncomputable def LFactorMultisetC (m : Multiset IrredParamC) (s : ℂ) : ℂ :=
  (m.map fun p => LFactorIrredC p.1 p.2 s).prod

/-- Local `ε`-factor on a multiset of complex irreducible parameters. -/
noncomputable def epsFactorMultisetC (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) : ℂ :=
  (m.map fun p => epsFactorIrredC p.1 p.2 s a).prod

/-- Local `γ`-factor on a multiset of complex irreducible parameters. -/
noncomputable def gammaFactorMultisetC (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) : ℂ :=
  epsFactorMultisetC m s a * LFactorMultisetC (m.map dualParamC) (1 - s) / LFactorMultisetC m s

/-- Determinant character value on a multiset of complex irreducible parameters. -/
noncomputable def detMultisetC (m : Multiset IrredParamC) (a : ℂˣ) : ℂ :=
  (m.map fun p => detIrredC p a).prod

/-- Local `L`-factor on a multiset of real irreducible parameters. -/
noncomputable def LFactorMultisetR (m : Multiset IrredParamR) (s : ℂ) : ℂ :=
  (m.map fun p => LFactorIrredR p s).prod

/-- Local `ε`-factor on a multiset of real irreducible parameters. -/
noncomputable def epsFactorMultisetR (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) : ℂ :=
  (m.map fun p => epsFactorIrredR p s a).prod

/-- Local `γ`-factor on a multiset of real irreducible parameters. -/
noncomputable def gammaFactorMultisetR (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) : ℂ :=
  epsFactorMultisetR m s a * LFactorMultisetR (m.map dualParamR) (1 - s) / LFactorMultisetR m s

/-- Determinant character value on a multiset of real irreducible parameters. -/
noncomputable def detMultisetR (m : Multiset IrredParamR) (a : ℝˣ) : ℂ :=
  (m.map fun p => detIrredR p a).prod

/-- Induction of a multiset of `W_ℂ`-parameters to `W_ℝ`. -/
def indMultiset (m : Multiset IrredParamC) : Multiset IrredParamR :=
  m.bind indParam

/-- Restriction of a multiset of `W_ℝ`-parameters to `W_ℂ`. -/
def resMultiset (m : Multiset IrredParamR) : Multiset IrredParamC :=
  m.bind resParam

/-- Parameter `t` of an irreducible `W_ℝ`-representation. -/
def IrredParamR.paramT : IrredParamR → ℂ
  | Sum.inl (_, t) => t
  | Sum.inr (_, t) => t

@[simp] lemma LFactorMultisetC_zero (s : ℂ) : LFactorMultisetC 0 s = 1 := rfl
@[simp] lemma LFactorMultisetC_cons (p : IrredParamC) (m : Multiset IrredParamC) (s : ℂ) :
    LFactorMultisetC (p ::ₘ m) s = LFactorIrredC p.1 p.2 s * LFactorMultisetC m s := by
  simp [LFactorMultisetC]
@[simp] lemma LFactorMultisetC_singleton (p : IrredParamC) (s : ℂ) :
    LFactorMultisetC {p} s = LFactorIrredC p.1 p.2 s := by
  simp [LFactorMultisetC]
@[simp] lemma LFactorMultisetC_add (m₁ m₂ : Multiset IrredParamC) (s : ℂ) :
    LFactorMultisetC (m₁ + m₂) s = LFactorMultisetC m₁ s * LFactorMultisetC m₂ s := by
  simp [LFactorMultisetC]

@[simp] lemma epsFactorMultisetC_zero (s : ℂ) (a : ℂˣ) : epsFactorMultisetC 0 s a = 1 := rfl
@[simp] lemma epsFactorMultisetC_cons (p : IrredParamC) (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC (p ::ₘ m) s a = epsFactorIrredC p.1 p.2 s a * epsFactorMultisetC m s a := by
  simp [epsFactorMultisetC]
@[simp] lemma epsFactorMultisetC_singleton (p : IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC {p} s a = epsFactorIrredC p.1 p.2 s a := by
  simp [epsFactorMultisetC]
@[simp] lemma epsFactorMultisetC_add (m₁ m₂ : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC (m₁ + m₂) s a = epsFactorMultisetC m₁ s a * epsFactorMultisetC m₂ s a := by
  simp [epsFactorMultisetC]

@[simp] lemma gammaFactorMultisetC_zero (s : ℂ) (a : ℂˣ) : gammaFactorMultisetC 0 s a = 1 := by
  simp [gammaFactorMultisetC]
@[simp] lemma gammaFactorMultisetC_add (m₁ m₂ : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    gammaFactorMultisetC (m₁ + m₂) s a =
      gammaFactorMultisetC m₁ s a * gammaFactorMultisetC m₂ s a := by
  simp only [gammaFactorMultisetC, Multiset.map_add, epsFactorMultisetC_add, LFactorMultisetC_add]
  ring

@[simp] lemma LFactorMultisetR_zero (s : ℂ) : LFactorMultisetR 0 s = 1 := rfl
@[simp] lemma LFactorMultisetR_cons (p : IrredParamR) (m : Multiset IrredParamR) (s : ℂ) :
    LFactorMultisetR (p ::ₘ m) s = LFactorIrredR p s * LFactorMultisetR m s := by
  simp [LFactorMultisetR]
@[simp] lemma LFactorMultisetR_singleton (p : IrredParamR) (s : ℂ) :
    LFactorMultisetR {p} s = LFactorIrredR p s := by
  simp [LFactorMultisetR]
@[simp] lemma LFactorMultisetR_add (m₁ m₂ : Multiset IrredParamR) (s : ℂ) :
    LFactorMultisetR (m₁ + m₂) s = LFactorMultisetR m₁ s * LFactorMultisetR m₂ s := by
  simp [LFactorMultisetR]

@[simp] lemma epsFactorMultisetR_zero (s : ℂ) (a : ℝˣ) : epsFactorMultisetR 0 s a = 1 := rfl
@[simp] lemma epsFactorMultisetR_cons (p : IrredParamR) (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR (p ::ₘ m) s a = epsFactorIrredR p s a * epsFactorMultisetR m s a := by
  simp [epsFactorMultisetR]
@[simp] lemma epsFactorMultisetR_singleton (p : IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR {p} s a = epsFactorIrredR p s a := by
  simp [epsFactorMultisetR]
@[simp] lemma epsFactorMultisetR_add (m₁ m₂ : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR (m₁ + m₂) s a = epsFactorMultisetR m₁ s a * epsFactorMultisetR m₂ s a := by
  simp [epsFactorMultisetR]

@[simp] lemma gammaFactorMultisetR_zero (s : ℂ) (a : ℝˣ) : gammaFactorMultisetR 0 s a = 1 := by
  simp [gammaFactorMultisetR]
@[simp] lemma gammaFactorMultisetR_add (m₁ m₂ : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    gammaFactorMultisetR (m₁ + m₂) s a =
      gammaFactorMultisetR m₁ s a * gammaFactorMultisetR m₂ s a := by
  simp only [gammaFactorMultisetR, Multiset.map_add, epsFactorMultisetR_add, LFactorMultisetR_add]
  ring

@[simp] lemma detMultisetC_zero (a : ℂˣ) : detMultisetC 0 a = 1 := rfl
@[simp] lemma detMultisetC_cons (p : IrredParamC) (m : Multiset IrredParamC) (a : ℂˣ) :
    detMultisetC (p ::ₘ m) a = detIrredC p a * detMultisetC m a := by
  simp [detMultisetC]
@[simp] lemma detMultisetR_zero (a : ℝˣ) : detMultisetR 0 a = 1 := rfl
@[simp] lemma detMultisetR_cons (p : IrredParamR) (m : Multiset IrredParamR) (a : ℝˣ) :
    detMultisetR (p ::ₘ m) a = detIrredR p a * detMultisetR m a := by
  simp [detMultisetR]

-- Same-`a` duality on irreducible families
lemma epsFactorIrredC_mul_dual (n : ℤ) (t s : ℂ) (a : ℂˣ) :
    epsFactorIrredC n t s a * epsFactorIrredC (-n) (-t) (1 - s) a = detIrredC (n, t) (-1) := by
  simp only [epsFactorIrredC, detIrredC, complexChar_coe, Units.val_neg, Units.val_one,
    norm_neg, norm_one, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, Int.natAbs_neg]
  have hcancel : ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n) = 1 := by
    rw [← zpow_add₀ (div_ne_zero a.ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr a.ne_zero)),
      add_neg_cancel, zpow_zero]
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) *
      Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show 2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ) +
      2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ) = 0 by ring, Complex.exp_zero]
  have hI : Complex.I ^ n.natAbs * Complex.I ^ n.natAbs = (-1 : ℂ) ^ n.natAbs := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  calc ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) * Complex.I ^ n.natAbs *
          (((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) *
            Complex.I ^ n.natAbs)
      = (((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ n * ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (-n)) *
          (Complex.exp (2 * (s + t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ)) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log ‖(a : ℂ)‖ : ℂ))) *
          (Complex.I ^ n.natAbs * Complex.I ^ n.natAbs) := by ring
    _ = (-1 : ℂ) ^ n.natAbs := by rw [hcancel, hexp, hI, one_mul, one_mul]
    _ = (-1 : ℂ) ^ n := (neg_one_zpow_natAbs n).symm
    _ = (-1 / ((1 : ℝ) : ℂ)) ^ n := by simp

lemma epsFactorIrredR1_mul_dual (δ : ZMod 2) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR1 δ t s a * epsFactorIrredR1 δ (-t) (1 - s) a =
      detIrredR (Sum.inl (δ, t)) (-1) := by
  simp only [epsFactorIrredR1, detIrredR, realChar_coe, Units.val_neg, Units.val_one,
    abs_neg, abs_one, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hs : signC (a : ℝ) ^ δ.val * signC (a : ℝ) ^ δ.val = 1 := by
    rw [← mul_pow, ← sq, signC_sq, one_pow]
  have hexp : Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) = 1 := by
    rw [← Complex.exp_add, show (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) +
      (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) = 0 by ring, Complex.exp_zero]
  have hI : Complex.I ^ δ.val * Complex.I ^ δ.val = (-1 : ℂ) ^ δ.val := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  have hsneg : signC (-1 : ℝ) = -1 := by simp [signC]
  calc signC (a : ℝ) ^ δ.val * Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ δ.val *
          (signC (a : ℝ) ^ δ.val * Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.I ^ δ.val)
      = (signC (a : ℝ) ^ δ.val * signC (a : ℝ) ^ δ.val) *
          (Complex.exp ((s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.exp ((1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ))) *
          (Complex.I ^ δ.val * Complex.I ^ δ.val) := by ring
    _ = (-1 : ℂ) ^ δ.val := by rw [hs, hexp, hI, one_mul, one_mul]
    _ = signC (-1 : ℝ) ^ δ.val := by rw [hsneg]

lemma epsFactorIrredR2_mul_dual (n : ℕ+) (t s : ℂ) (a : ℝˣ) :
    epsFactorIrredR2 (n : ℤ) t s a * epsFactorIrredR2 (n : ℤ) (-t) (1 - s) a =
      detIrredR (Sum.inr (n, t)) (-1) := by
  simp only [epsFactorIrredR2, detIrredR, realChar_coe, Units.val_neg, Units.val_one,
    abs_neg, abs_one, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Int.natAbs_natCast]
  have hs : signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val *
      signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val = 1 := by
    rw [← mul_pow, ← sq, signC_sq, one_pow]
  have hexp : Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
      Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) = 1 := by
    rw [← Complex.exp_add, show 2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) +
      2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ) = 0 by ring, Complex.exp_zero]
  have hI : Complex.I ^ ((n : ℕ) + 1) * Complex.I ^ ((n : ℕ) + 1) = (-1 : ℂ) ^ ((n : ℕ) + 1) := by
    rw [← mul_pow, ← sq, Complex.I_sq]
  have hpar : (-1 : ℂ) ^ ((n : ℕ) + 1) = signC (-1 : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val := by
    have := signC_pow_int_eq_zmod2 (-1) ((n : ℤ) + 1)
    rw [show signC ((-1 : ℝˣ) : ℝ) = -1 by simp [signC]] at this
    rw [show (((n : ℤ) + 1 : ℤ) : ZMod 2) = ((n : ℤ) : ZMod 2) + 1 by push_cast; rfl] at this
    rw [show signC (-1 : ℝ) = -1 by simp [signC], ← this,
      show (n : ℤ) + 1 = (((n : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  calc signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val *
          Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) * Complex.I ^ ((n : ℕ) + 1) *
          (signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.I ^ ((n : ℕ) + 1))
      = (signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val *
            signC (a : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val) *
          (Complex.exp (2 * (s + t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ)) *
            Complex.exp (2 * (1 - s + -t - 1 / 2) * (Real.log |(a : ℝ)| : ℂ))) *
          (Complex.I ^ ((n : ℕ) + 1) * Complex.I ^ ((n : ℕ) + 1)) := by ring
    _ = signC (-1 : ℝ) ^ (((n : ℤ) : ZMod 2) + 1).val := by rw [hs, hexp, hI, one_mul, one_mul, hpar]

-- Analyticity, nonvanishing, and root-number modulus on multisets (Theorem 3.6(3))
theorem differentiable_LFactorMultisetC_inv (m : Multiset IrredParamC) :
    Differentiable ℂ (fun s => (LFactorMultisetC m s)⁻¹) := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiable_const]
  | cons p m ih =>
    have heq : (fun s => (LFactorMultisetC (p ::ₘ m) s)⁻¹) =
        fun s => (LFactorIrredC p.1 p.2 s)⁻¹ * (LFactorMultisetC m s)⁻¹ := by
      ext s; simp only [LFactorMultisetC_cons, mul_inv]
    rw [heq]; exact (differentiable_LFactorIrredC_inv p.1 p.2).mul ih

theorem differentiable_LFactorMultisetR_inv (m : Multiset IrredParamR) :
    Differentiable ℂ (fun s => (LFactorMultisetR m s)⁻¹) := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiable_const]
  | cons p m ih =>
    have heq : (fun s => (LFactorMultisetR (p ::ₘ m) s)⁻¹) =
        fun s => (LFactorIrredR p s)⁻¹ * (LFactorMultisetR m s)⁻¹ := by
      ext s; simp only [LFactorMultisetR_cons, mul_inv]
    rw [heq]
    refine Differentiable.mul ?_ ih
    cases p with
    | inl dt => exact differentiable_LFactorIrredR1_inv dt.1 dt.2
    | inr nt => exact differentiable_LFactorIrredR2_inv (nt.1 : ℤ) nt.2

theorem LFactorMultisetC_ne_zero_of_re_pos (m : Multiset IrredParamC) (s : ℂ)
    (h : ∀ p ∈ m, 0 < (s + p.2).re) : LFactorMultisetC m s ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [LFactorMultisetC_cons]
    refine mul_ne_zero (LFactorIrredC_ne_zero_of_re_pos p.1 p.2 s ?_)
      (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))
    have hp := h p (Multiset.mem_cons_self _ _)
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re] at hp ⊢
    linarith [Nat.cast_nonneg (α := ℝ) p.1.natAbs]

theorem LFactorMultisetR_ne_zero_of_re_pos (m : Multiset IrredParamR) (s : ℂ)
    (h : ∀ p ∈ m, 0 < (s + p.paramT).re) : LFactorMultisetR m s ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [LFactorMultisetR_cons]
    refine mul_ne_zero ?_ (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))
    have hp := h p (Multiset.mem_cons_self _ _)
    cases p with
    | inl dt =>
      simp only [LFactorIrredR]
      refine LFactorIrredR1_ne_zero_of_re_pos dt.1 dt.2 s ?_
      simp only [IrredParamR.paramT, Complex.add_re, Complex.natCast_re] at hp ⊢
      linarith [Nat.cast_nonneg (α := ℝ) dt.1.val]
    | inr nt =>
      simp only [LFactorIrredR]
      refine LFactorIrredR2_ne_zero_of_re_pos (nt.1 : ℤ) nt.2 s ?_
      simp only [IrredParamR.paramT, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re] at hp ⊢
      linarith [Nat.cast_nonneg (α := ℝ) ((nt.1 : ℤ).natAbs)]

theorem differentiable_epsFactorMultisetC (m : Multiset IrredParamC) (a : ℂˣ) :
    Differentiable ℂ (fun s => epsFactorMultisetC m s a) := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiable_const]
  | cons p m ih =>
    have heq : (fun s => epsFactorMultisetC (p ::ₘ m) s a) =
        fun s => epsFactorIrredC p.1 p.2 s a * epsFactorMultisetC m s a :=
      funext fun s => epsFactorMultisetC_cons p m s a
    rw [heq]; exact (differentiable_epsFactorIrredC p.1 p.2 a).mul ih

theorem differentiable_epsFactorMultisetR (m : Multiset IrredParamR) (a : ℝˣ) :
    Differentiable ℂ (fun s => epsFactorMultisetR m s a) := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiable_const]
  | cons p m ih =>
    have hhead : Differentiable ℂ (fun s => epsFactorIrredR p s a) := by
      cases p with
      | inl dt => exact differentiable_epsFactorIrredR1 dt.1 dt.2 a
      | inr nt => exact differentiable_epsFactorIrredR2 (nt.1 : ℤ) nt.2 a
    have heq : (fun s => epsFactorMultisetR (p ::ₘ m) s a) =
        fun s => epsFactorIrredR p s a * epsFactorMultisetR m s a :=
      funext fun s => epsFactorMultisetR_cons p m s a
    rw [heq]; exact hhead.mul ih

theorem epsFactorMultisetC_ne_zero (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC m s a ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetC_cons]; exact mul_ne_zero (epsFactorIrredC_ne_zero p.1 p.2 s a) ih

theorem epsFactorMultisetR_ne_zero (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR m s a ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetR_cons]; refine mul_ne_zero ?_ ih
    cases p with
    | inl dt => exact epsFactorIrredR1_ne_zero dt.1 dt.2 s a
    | inr nt => exact epsFactorIrredR2_ne_zero (nt.1 : ℤ) nt.2 s a

theorem norm_epsFactorMultisetC_half (m : Multiset IrredParamC)
    (hu : ∀ p ∈ m, p.2.re = 0) (a : ℂˣ) : ‖epsFactorMultisetC m (1 / 2) a‖ = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetC_cons, norm_mul,
      norm_epsFactorIrredC_half p.1 (hu p (Multiset.mem_cons_self _ _)) a,
      ih fun q hq => hu q (Multiset.mem_cons_of_mem hq), mul_one]

theorem norm_epsFactorMultisetR_half (m : Multiset IrredParamR)
    (hu : ∀ p ∈ m, p.paramT.re = 0) (a : ℝˣ) : ‖epsFactorMultisetR m (1 / 2) a‖ = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetR_cons, norm_mul,
      ih fun q hq => hu q (Multiset.mem_cons_of_mem hq), mul_one]
    have hp := hu p (Multiset.mem_cons_self _ _)
    cases p with
    | inl dt => exact norm_epsFactorIrredR1_half dt.1 hp a
    | inr nt => exact norm_epsFactorIrredR2_half (nt.1 : ℤ) hp a

-- Norm-twist shift (Theorem 3.6(4))
theorem LFactorMultisetC_twist (m : Multiset IrredParamC) (s s₀ : ℂ) :
    LFactorMultisetC (m.map (twistParamC s₀)) s = LFactorMultisetC m (s + s₀) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, LFactorMultisetC_cons, ih, twistParamC, LFactorIrredC]
    congr 2; ring

theorem epsFactorMultisetC_twist (m : Multiset IrredParamC) (s s₀ : ℂ) (a : ℂˣ) :
    epsFactorMultisetC (m.map (twistParamC s₀)) s a = epsFactorMultisetC m (s + s₀) a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetC_cons, ih, twistParamC, epsFactorIrredC]
    congr 3; ring

theorem LFactorMultisetR_twist (m : Multiset IrredParamR) (s s₀ : ℂ) :
    LFactorMultisetR (m.map (twistParamR s₀)) s = LFactorMultisetR m (s + s₀) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, LFactorMultisetR_cons, ih]
    congr 1; cases p <;> simp [twistParamR, LFactorIrredR, LFactorIrredR1, LFactorIrredR2] <;> ring_nf

theorem epsFactorMultisetR_twist (m : Multiset IrredParamR) (s s₀ : ℂ) (a : ℝˣ) :
    epsFactorMultisetR (m.map (twistParamR s₀)) s a = epsFactorMultisetR m (s + s₀) a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetR_cons, ih]
    congr 1
    cases p with
    | inl dt =>
      simp only [twistParamR, epsFactorIrredR, epsFactorIrredR1]
      congr 3; ring
    | inr nt =>
      simp only [twistParamR, epsFactorIrredR, epsFactorIrredR2]
      congr 3; ring

-- Additive-character scaling (Theorem 3.6(5))
theorem epsFactorMultisetC_scale (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC m s a =
      detMultisetC m a * (((normAbsC (a : ℂ) : ℝ) : ℂ) ^ (s - 1 / 2)) ^ m.card *
        epsFactorMultisetC m s 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetC_cons, detMultisetC_cons, epsFactorMultisetC_cons,
      Multiset.card_cons, pow_succ, epsFactorIrredC_scale p.1 p.2 s a, ih]
    ring

theorem epsFactorMultisetR_scale (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR m s a =
      detMultisetR m a *
        (((|(a : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2)) ^ (m.map IrredParamR.weight).sum *
        epsFactorMultisetR m s 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    rw [epsFactorMultisetR_cons, detMultisetR_cons, epsFactorMultisetR_cons,
      Multiset.map_cons, Multiset.sum_cons, pow_add, ih]
    cases p with
    | inl dt =>
      simp only [epsFactorIrredR, IrredParamR.weight, pow_one, epsFactorIrredR1_scale dt.1 dt.2 s a]
      ring
    | inr nt =>
      have hsq : ((|(a : ℝ)| : ℝ) : ℂ) ^ (2 * (s - 1 / 2)) =
          (((|(a : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2)) ^ 2 := by
        rw [sq, ← Complex.cpow_add _ _ (by exact_mod_cast abs_ne_zero.mpr a.ne_zero)]
        congr 1; ring
      simp only [epsFactorIrredR, IrredParamR.weight, epsFactorIrredR2_scale nt.1 nt.2 s a, hsq]
      ring

-- Duality identities (Theorem 3.6(6))
theorem epsFactorMultisetC_mul_dual_neg (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC m s a * epsFactorMultisetC (m.map dualParamC) (1 - s) (-a) = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetC_cons, dualParamC]
    calc epsFactorIrredC p.1 p.2 s a * epsFactorMultisetC m s a *
            (epsFactorIrredC (-p.1) (-p.2) (1 - s) (-a) * epsFactorMultisetC (m.map dualParamC) (1 - s) (-a))
        = (epsFactorIrredC p.1 p.2 s a * epsFactorIrredC (-p.1) (-p.2) (1 - s) (-a)) *
            (epsFactorMultisetC m s a * epsFactorMultisetC (m.map dualParamC) (1 - s) (-a)) := by ring
      _ = 1 := by rw [epsFactorIrredC_mul_dual_neg, ih, one_mul]

theorem epsFactorMultisetC_mul_dual (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ) :
    epsFactorMultisetC m s a * epsFactorMultisetC (m.map dualParamC) (1 - s) a =
      detMultisetC m (-1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetC_cons, detMultisetC_cons, dualParamC]
    calc epsFactorIrredC p.1 p.2 s a * epsFactorMultisetC m s a *
            (epsFactorIrredC (-p.1) (-p.2) (1 - s) a * epsFactorMultisetC (m.map dualParamC) (1 - s) a)
        = (epsFactorIrredC p.1 p.2 s a * epsFactorIrredC (-p.1) (-p.2) (1 - s) a) *
            (epsFactorMultisetC m s a * epsFactorMultisetC (m.map dualParamC) (1 - s) a) := by ring
      _ = detIrredC p (-1) * detMultisetC m (-1) := by rw [epsFactorIrredC_mul_dual, ih]

theorem epsFactorMultisetR_mul_dual_neg (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR m s a * epsFactorMultisetR (m.map dualParamR) (1 - s) (-a) = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetR_cons]
    have hhead : epsFactorIrredR p s a * epsFactorIrredR (dualParamR p) (1 - s) (-a) = 1 := by
      cases p with
      | inl dt => exact epsFactorIrredR1_mul_dual_neg dt.1 dt.2 s a
      | inr nt => exact epsFactorIrredR2_mul_dual_neg (nt.1 : ℤ) nt.2 s a
    calc epsFactorIrredR p s a * epsFactorMultisetR m s a *
            (epsFactorIrredR (dualParamR p) (1 - s) (-a) * epsFactorMultisetR (m.map dualParamR) (1 - s) (-a))
        = (epsFactorIrredR p s a * epsFactorIrredR (dualParamR p) (1 - s) (-a)) *
            (epsFactorMultisetR m s a * epsFactorMultisetR (m.map dualParamR) (1 - s) (-a)) := by ring
      _ = 1 := by rw [hhead, ih, one_mul]

theorem epsFactorMultisetR_mul_dual (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR m s a * epsFactorMultisetR (m.map dualParamR) (1 - s) a =
      detMultisetR m (-1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
    simp only [Multiset.map_cons, epsFactorMultisetR_cons, detMultisetR_cons]
    have hhead : epsFactorIrredR p s a * epsFactorIrredR (dualParamR p) (1 - s) a =
        detIrredR p (-1) := by
      cases p with
      | inl dt => exact epsFactorIrredR1_mul_dual dt.1 dt.2 s a
      | inr nt => exact epsFactorIrredR2_mul_dual nt.1 nt.2 s a
    calc epsFactorIrredR p s a * epsFactorMultisetR m s a *
            (epsFactorIrredR (dualParamR p) (1 - s) a * epsFactorMultisetR (m.map dualParamR) (1 - s) a)
        = (epsFactorIrredR p s a * epsFactorIrredR (dualParamR p) (1 - s) a) *
            (epsFactorMultisetR m s a * epsFactorMultisetR (m.map dualParamR) (1 - s) a) := by ring
      _ = detIrredR p (-1) * detMultisetR m (-1) := by rw [hhead, ih]

theorem gammaFactorMultisetC_mul_dual_neg (m : Multiset IrredParamC) (s : ℂ) (a : ℂˣ)
    (h1 : LFactorMultisetC m s ≠ 0) (h2 : LFactorMultisetC (m.map dualParamC) (1 - s) ≠ 0) :
    gammaFactorMultisetC m s a * gammaFactorMultisetC (m.map dualParamC) (1 - s) (-a) = 1 := by
  have hd : (m.map dualParamC).map dualParamC = m := by
    simp [Multiset.map_map, Function.comp_def, dualParamC]
  rw [gammaFactorMultisetC, gammaFactorMultisetC, hd, show 1 - (1 - s) = s by ring]
  have he := epsFactorMultisetC_mul_dual_neg m s a
  field_simp [h1, h2]
  exact he

theorem gammaFactorMultisetR_mul_dual_neg (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ)
    (h1 : LFactorMultisetR m s ≠ 0) (h2 : LFactorMultisetR (m.map dualParamR) (1 - s) ≠ 0) :
    gammaFactorMultisetR m s a * gammaFactorMultisetR (m.map dualParamR) (1 - s) (-a) = 1 := by
  have hd : (m.map dualParamR).map dualParamR = m := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id m]
    congr 1; funext p; cases p <;> simp [dualParamR]
  rw [gammaFactorMultisetR, gammaFactorMultisetR, hd, show 1 - (1 - s) = s by ring]
  have he := epsFactorMultisetR_mul_dual_neg m s a
  field_simp [h1, h2]
  exact he

-- Induction and restriction compatibility on multisets (Theorem 3.6(7))
theorem LFactorMultisetR_indMultiset (m : Multiset IrredParamC) (s : ℂ) :
    LFactorMultisetR (indMultiset m) s = LFactorMultisetC m s := by
  induction m using Multiset.induction_on with
  | empty => simp [indMultiset]
  | cons p m ih =>
    have hcons : indMultiset (p ::ₘ m) = indParam p + indMultiset m := by simp [indMultiset]
    rw [hcons, LFactorMultisetR_add, LFactorMultisetC_cons, ih]
    congr 1
    by_cases h0 : p.1 = 0
    · rw [indParam, dite_eq_left h0, Multiset.insert_eq_cons, LFactorMultisetR_cons,
        LFactorMultisetR_singleton]
      simp only [LFactorIrredR, h0]
      exact LFactorIrredR1_pair_eq_LFactorIrredC p.2 s
    · rw [indParam, dite_eq_right h0, LFactorMultisetR_singleton]
      simp [LFactorIrredR, LFactorIrredR2, LFactorIrredC]

theorem epsFactorMultisetR_indMultiset (m : Multiset IrredParamC) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR (indMultiset m) s a =
      langlandsLambda a ^ m.card *
        epsFactorMultisetC m s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
  induction m using Multiset.induction_on with
  | empty => simp [indMultiset]
  | cons p m ih =>
    have hcons : indMultiset (p ::ₘ m) = indParam p + indMultiset m := by simp [indMultiset]
    rw [hcons, epsFactorMultisetR_add, epsFactorMultisetC_cons, Multiset.card_cons, pow_succ', ih]
    have hhead : epsFactorMultisetR (indParam p) s a =
        langlandsLambda a * epsFactorIrredC p.1 p.2 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
      by_cases h0 : p.1 = 0
      · rw [indParam, dite_eq_left h0, Multiset.insert_eq_cons, epsFactorMultisetR_cons,
          epsFactorMultisetR_singleton]
        simp only [epsFactorIrredR, h0]
        exact epsFactorIrredR1_pair_eq_lambda_mul_epsFactorIrredC p.2 s a
      · rw [indParam, dite_eq_right h0, epsFactorMultisetR_singleton]
        simp only [epsFactorIrredR]
        change epsFactorIrredR2 (p.1.natAbs : ℤ) p.2 s a = _
        rw [← epsFactorIrredR2_eq_lambda_mul_epsFactorIrredC (p.1.natAbs : ℤ) p.2 s a]
        have hpar : (((p.1.natAbs : ℤ) : ZMod 2) + 1) = ((p.1 : ZMod 2) + 1) := by
          congr 1
          rcases Int.even_or_odd p.1 with ⟨k, hk⟩ | ⟨k, hk⟩
          · have h1 : (p.1 : ZMod 2) = 0 := by
              rw [hk, show k + k = 2 * k by ring]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
            have h2 : ((p.1.natAbs : ℤ) : ZMod 2) = 0 := by
              have hev : Even p.1.natAbs := ⟨k.natAbs, by omega⟩
              obtain ⟨j, hj⟩ := hev
              rw [hj, show j + j = 2 * j by omega]
              push_cast; simp [show (2 : ZMod 2) = 0 by decide]
            rw [h1, h2]
          · have h1 : (p.1 : ZMod 2) = 1 := by
              rw [hk]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
            have h2 : ((p.1.natAbs : ℤ) : ZMod 2) = 1 := by
              have hod : Odd p.1.natAbs := ⟨p.1.natAbs / 2, by omega⟩
              obtain ⟨j, hj⟩ := hod; rw [hj]; push_cast; simp [show (2 : ZMod 2) = 0 by decide]
            rw [h1, h2]
        rw [show epsFactorIrredC (p.1.natAbs : ℤ) p.2 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
            epsFactorIrredC p.1 p.2 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) by
          simp only [epsFactorIrredC, complexChar_coe, Int.natAbs_natCast, Units.coe_map,
            MonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
          rw [← signC_eq_div_abs a.ne_zero]
          have hs : signC (a : ℝ) ^ (p.1.natAbs : ℤ) = signC (a : ℝ) ^ p.1 := by
            rw [signC_pow_int_eq_zmod2, signC_pow_int_eq_zmod2]
            have hp0 := congrArg (fun x : ZMod 2 => x - 1) hpar
            simp only [add_sub_cancel_right] at hp0
            rw [hp0]
          rw [hs]]
    rw [hhead]; ring

theorem epsFactorMultisetR_indMultiset_degree_zero (m₁ m₂ : Multiset IrredParamC)
    (hcard : m₁.card = m₂.card) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetR (indMultiset m₁) s a / epsFactorMultisetR (indMultiset m₂) s a =
      epsFactorMultisetC m₁ s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) /
        epsFactorMultisetC m₂ s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
  rw [epsFactorMultisetR_indMultiset, epsFactorMultisetR_indMultiset, hcard]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (langlandsLambda_ne_zero a))

theorem LFactorMultisetC_resMultiset (m : Multiset IrredParamR) (s : ℂ) :
    LFactorMultisetC (resMultiset m) s =
      LFactorMultisetR m s * LFactorMultisetR (m.map twistSgnParamR) s := by
  induction m using Multiset.induction_on with
  | empty => simp [resMultiset]
  | cons p m ih =>
    have hcons : resMultiset (p ::ₘ m) = resParam p + resMultiset m := by simp [resMultiset]
    rw [hcons, LFactorMultisetC_add, Multiset.map_cons, LFactorMultisetR_cons,
      LFactorMultisetR_cons, ih]
    have hhead : LFactorMultisetC (resParam p) s =
        LFactorIrredR p s * LFactorIrredR (twistSgnParamR p) s := by
      cases p with
      | inl dt =>
        rcases dt with ⟨δ, t⟩
        simp only [resParam, twistSgnParamR, LFactorMultisetC_singleton, LFactorIrredR]
        rcases zmod2_val_cases δ with rfl | rfl
        · simpa [zero_add] using (LFactorIrredR1_pair_eq_LFactorIrredC t s).symm
        · rw [show (1 + 1 : ZMod 2) = 0 by decide, mul_comm]
          exact (LFactorIrredR1_pair_eq_LFactorIrredC t s).symm
      | inr nt =>
        rcases nt with ⟨n, t⟩
        simp [resParam, twistSgnParamR, Multiset.insert_eq_cons, LFactorMultisetC_cons,
          LFactorMultisetC_singleton, LFactorIrredR, LFactorIrredR2, LFactorIrredC, Int.natAbs_neg]
    rw [hhead]; ring

theorem epsFactorMultisetC_resMultiset (m : Multiset IrredParamR) (s : ℂ) (a : ℝˣ) :
    epsFactorMultisetC (resMultiset m) s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
      (langlandsLambda a)⁻¹ ^ (m.map IrredParamR.weight).sum *
        epsFactorMultisetR m s a * epsFactorMultisetR (m.map twistSgnParamR) s a := by
  induction m using Multiset.induction_on with
  | empty => simp [resMultiset]
  | cons p m ih =>
    have hcons : resMultiset (p ::ₘ m) = resParam p + resMultiset m := by simp [resMultiset]
    rw [hcons, epsFactorMultisetC_add, Multiset.map_cons, Multiset.map_cons,
      Multiset.sum_cons, pow_add, epsFactorMultisetR_cons, epsFactorMultisetR_cons, ih]
    have hhead : epsFactorMultisetC (resParam p) s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
        (langlandsLambda a)⁻¹ ^ p.weight *
          epsFactorIrredR p s a * epsFactorIrredR (twistSgnParamR p) s a := by
      have hlam := langlandsLambda_ne_zero a
      cases p with
      | inl dt =>
        rcases dt with ⟨δ, t⟩
        simp only [resParam, twistSgnParamR, IrredParamR.weight, pow_one,
          epsFactorMultisetC_singleton, epsFactorIrredR]
        have hpair : epsFactorIrredR1 δ t s a * epsFactorIrredR1 (δ + 1) t s a =
            langlandsLambda a * epsFactorIrredC 0 t s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
          rcases zmod2_val_cases δ with rfl | rfl
          · simpa [zero_add] using epsFactorIrredR1_pair_eq_lambda_mul_epsFactorIrredC t s a
          · rw [show (1 + 1 : ZMod 2) = 0 by decide, mul_comm]
            exact epsFactorIrredR1_pair_eq_lambda_mul_epsFactorIrredC t s a
        rw [mul_assoc, hpair, inv_mul_cancel_left₀ hlam]
      | inr nt =>
        rcases nt with ⟨n, t⟩
        simp only [resParam, twistSgnParamR, IrredParamR.weight, Multiset.insert_eq_cons,
          epsFactorMultisetC_cons, epsFactorMultisetC_singleton, epsFactorIrredR]
        rw [← epsFactorIrredR2_eq_lambda_mul_epsFactorIrredC (n : ℤ) t s a]
        have hneg : epsFactorIrredC (-(n : ℤ)) t s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) =
            epsFactorIrredC (n : ℤ) t s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) := by
          simp only [epsFactorIrredC, complexChar_coe, Int.natAbs_neg, Units.coe_map,
            MonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
          have hdiv : ((a : ℝ) : ℂ) / ((|(a : ℝ)| : ℝ) : ℂ) = signC (a : ℝ) :=
            (signC_eq_div_abs a.ne_zero).symm
          rw [hdiv]
          have hs : signC (a : ℝ) ^ (-(n : ℤ)) = signC (a : ℝ) ^ (n : ℤ) := by
            rw [zpow_neg, show (signC (a : ℝ) ^ (n : ℤ))⁻¹ = signC (a : ℝ) ^ (n : ℤ) by
              have hsq : signC (a : ℝ) ^ (n : ℤ) * signC (a : ℝ) ^ (n : ℤ) = 1 := by
                rw [← zpow_add₀ (by by_cases ha : (a : ℝ) < 0 <;> simp [signC, ha]),
                  show (n : ℤ) + n = 2 * n by ring, zpow_mul]; simp [signC_sq]
              exact inv_eq_of_mul_eq_one_left hsq]
          rw [hs]
        rw [hneg]
        field_simp [hlam]
    rw [hhead]; ring

/-! ### Representation-level local factors (Theorem 3.6(1)–(2)) -/

/-- Direct sum (product) representation on `V × W`. -/
def repProd {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ₁ : Representation ℂ G V) (ρ₂ : Representation ℂ G W) : Representation ℂ G (V × W) where
  toFun g := (ρ₁ g).prodMap (ρ₂ g)
  map_one' := by apply LinearMap.ext; rintro ⟨v, w⟩; simp
  map_mul' g₁ g₂ := by apply LinearMap.ext; rintro ⟨v, w⟩; simp

lemma repProd_isContinuous {G V W : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    {ρ₁ : Representation ℂ G V} {ρ₂ : Representation ℂ G W}
    (h₁ : IsContinuousRep ρ₁) (h₂ : IsContinuousRep ρ₂) :
    IsContinuousRep (repProd ρ₁ ρ₂) := fun ⟨v, w⟩ =>
  (h₁ v).prodMk (h₂ w)

/-- Unique multiset of irreducible parameters attached to a continuous finite-dimensional
semisimple representation of `W_ℂ` (Theorem 3.5(3)). -/
noncomputable def paramOfRepC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) : Multiset IrredParamC :=
  Classical.choose (existsUnique_multiset_complex ρ hcont hss)

/-- Unique multiset of irreducible parameters attached to a continuous finite-dimensional
semisimple representation of `W_ℝ` (Theorem 3.5(3)). -/
noncomputable def paramOfRepR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) : Multiset IrredParamR :=
  Classical.choose (existsUnique_multiset_real ρ hcont hss)

lemma paramOfRepC_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ ComplexWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ ComplexWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) :
    paramOfRepC ρ₁ h₁ hs₁ = paramOfRepC ρ₂ h₂ hs₂ := by
  obtain ⟨e₁⟩ := (Classical.choose_spec (existsUnique_multiset_complex ρ₁ h₁ hs₁)).1
  exact (Classical.choose_spec (existsUnique_multiset_complex ρ₂ h₂ hs₂)).2 _
    ⟨e.symm.trans e₁⟩

lemma paramOfRepR_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ RealWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ RealWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) :
    paramOfRepR ρ₁ h₁ hs₁ = paramOfRepR ρ₂ h₂ hs₂ := by
  obtain ⟨e₁⟩ := (Classical.choose_spec (existsUnique_multiset_real ρ₁ h₁ hs₁)).1
  exact (Classical.choose_spec (existsUnique_multiset_real ρ₂ h₂ hs₂)).2 _
    ⟨e.symm.trans e₁⟩

/-- Local `L`-factor of a continuous finite-dimensional semisimple representation of `W_ℂ`. -/
noncomputable def LFactorC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) : ℂ :=
  LFactorMultisetC (paramOfRepC ρ hcont hss) s

/-- Local `ε`-factor of a continuous finite-dimensional semisimple representation of `W_ℂ`. -/
noncomputable def epsFactorC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) (a : ℂˣ) : ℂ :=
  epsFactorMultisetC (paramOfRepC ρ hcont hss) s a

/-- Local `γ`-factor of a continuous finite-dimensional semisimple representation of `W_ℂ`. -/
noncomputable def gammaFactorC {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ ComplexWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) (a : ℂˣ) : ℂ :=
  gammaFactorMultisetC (paramOfRepC ρ hcont hss) s a

/-- Local `L`-factor of a continuous finite-dimensional semisimple representation of `W_ℝ`. -/
noncomputable def LFactorR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) : ℂ :=
  LFactorMultisetR (paramOfRepR ρ hcont hss) s

/-- Local `ε`-factor of a continuous finite-dimensional semisimple representation of `W_ℝ`. -/
noncomputable def epsFactorR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) (a : ℝˣ) : ℂ :=
  epsFactorMultisetR (paramOfRepR ρ hcont hss) s a

/-- Local `γ`-factor of a continuous finite-dimensional semisimple representation of `W_ℝ`. -/
noncomputable def gammaFactorR {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    (ρ : Representation ℂ RealWeil V) (hcont : IsContinuousRep ρ)
    (hss : ρ.IsSemisimpleRepresentation) (s : ℂ) (a : ℝˣ) : ℂ :=
  gammaFactorMultisetR (paramOfRepR ρ hcont hss) s a

-- Theorem 3.6(1): Isomorphism invariance
theorem LFactorC_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ ComplexWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ ComplexWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) :
    LFactorC ρ₁ h₁ hs₁ s = LFactorC ρ₂ h₂ hs₂ s := by
  rw [LFactorC, LFactorC, paramOfRepC_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

theorem epsFactorC_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ ComplexWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ ComplexWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) (a : ℂˣ) :
    epsFactorC ρ₁ h₁ hs₁ s a = epsFactorC ρ₂ h₂ hs₂ s a := by
  rw [epsFactorC, epsFactorC, paramOfRepC_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

theorem gammaFactorC_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ ComplexWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ ComplexWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) (a : ℂˣ) :
    gammaFactorC ρ₁ h₁ hs₁ s a = gammaFactorC ρ₂ h₂ hs₂ s a := by
  rw [gammaFactorC, gammaFactorC, paramOfRepC_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

theorem LFactorR_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ RealWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ RealWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) :
    LFactorR ρ₁ h₁ hs₁ s = LFactorR ρ₂ h₂ hs₂ s := by
  rw [LFactorR, LFactorR, paramOfRepR_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

theorem epsFactorR_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ RealWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ RealWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) (a : ℝˣ) :
    epsFactorR ρ₁ h₁ hs₁ s a = epsFactorR ρ₂ h₂ hs₂ s a := by
  rw [epsFactorR, epsFactorR, paramOfRepR_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

theorem gammaFactorR_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [FiniteDimensional ℂ V] [T2Space V]
    [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] [T2Space W]
    {ρ₁ : Representation ℂ RealWeil V} (h₁ : IsContinuousRep ρ₁) (hs₁ : ρ₁.IsSemisimpleRepresentation)
    {ρ₂ : Representation ℂ RealWeil W} (h₂ : IsContinuousRep ρ₂) (hs₂ : ρ₂.IsSemisimpleRepresentation)
    (e : ρ₁.Equiv ρ₂) (s : ℂ) (a : ℝˣ) :
    gammaFactorR ρ₁ h₁ hs₁ s a = gammaFactorR ρ₂ h₂ hs₂ s a := by
  rw [gammaFactorR, gammaFactorR, paramOfRepR_eq_of_equiv h₁ hs₁ h₂ hs₂ e]

/-! ### Uniqueness of `(L, ε)` on semisimple representations (Theorem 3.7(3)) -/

/-- Theorem 3.7(3): any pair `(L', ε')` of isomorphism-invariant assignments on
`SemisimpleRepC` and `SemisimpleRepR` that is multiplicative on direct sums (via multisets),
satisfies `L'(Ind ρ) = L'(ρ)` and degree-0 inductivity for `ε'`, and agrees with `(L, ε)` on
all 1-dimensional quasicharacters of `W_ℂ` and `W_ℝ` coincides identically with `(L, ε)`. -/
theorem localFactors_unique
    (L'C : ∀ {d : ℕ}, SemisimpleRepC d → ℂ → ℂ)
    (L'R : ∀ {d : ℕ}, SemisimpleRepR d → ℂ → ℂ)
    (eps'C : ∀ {d : ℕ}, SemisimpleRepC d → ℂ → ℂˣ → ℂ)
    (eps'R : ∀ {d : ℕ}, SemisimpleRepR d → ℂ → ℝˣ → ℂ)
    (hLC_inv : ∀ {d : ℕ} (ρ₁ ρ₂ : SemisimpleRepC d), Nonempty (ρ₁.1.Equiv ρ₂.1) → ∀ s, L'C ρ₁ s = L'C ρ₂ s)
    (hLR_inv : ∀ {d : ℕ} (ρ₁ ρ₂ : SemisimpleRepR d), Nonempty (ρ₁.1.Equiv ρ₂.1) → ∀ s, L'R ρ₁ s = L'R ρ₂ s)
    (hEC_inv : ∀ {d : ℕ} (ρ₁ ρ₂ : SemisimpleRepC d), Nonempty (ρ₁.1.Equiv ρ₂.1) → ∀ s a, eps'C ρ₁ s a = eps'C ρ₂ s a)
    (hER_inv : ∀ {d : ℕ} (ρ₁ ρ₂ : SemisimpleRepR d), Nonempty (ρ₁.1.Equiv ρ₂.1) → ∀ s a, eps'R ρ₁ s a = eps'R ρ₂ s a)
    (hLC_zero : ∀ s, L'C (Quotient.out (semisimpleParamEquivC 0 |>.symm ⟨0, rfl⟩)) s = 1)
    (hLR_zero : ∀ s, L'R (Quotient.out (semisimpleParamEquivR 0 |>.symm ⟨0, rfl⟩)) s = 1)
    (hEC_zero : ∀ s a, eps'C (Quotient.out (semisimpleParamEquivC 0 |>.symm ⟨0, rfl⟩)) s a = 1)
    (hER_zero : ∀ s a, eps'R (Quotient.out (semisimpleParamEquivR 0 |>.symm ⟨0, rfl⟩)) s a = 1)
    (hLC_add : ∀ (m₁ m₂ : Multiset IrredParamC) s,
      L'C (Quotient.out (semisimpleParamEquivC (m₁ + m₂).card |>.symm ⟨m₁ + m₂, rfl⟩)) s =
        L'C (Quotient.out (semisimpleParamEquivC m₁.card |>.symm ⟨m₁, rfl⟩)) s *
          L'C (Quotient.out (semisimpleParamEquivC m₂.card |>.symm ⟨m₂, rfl⟩)) s)
    (hLR_add : ∀ (m₁ m₂ : Multiset IrredParamR) s,
      L'R (Quotient.out (semisimpleParamEquivR ((m₁ + m₂).map IrredParamR.weight).sum |>.symm ⟨m₁ + m₂, rfl⟩)) s =
        L'R (Quotient.out (semisimpleParamEquivR (m₁.map IrredParamR.weight).sum |>.symm ⟨m₁, rfl⟩)) s *
          L'R (Quotient.out (semisimpleParamEquivR (m₂.map IrredParamR.weight).sum |>.symm ⟨m₂, rfl⟩)) s)
    (hEC_add : ∀ (m₁ m₂ : Multiset IrredParamC) s a,
      eps'C (Quotient.out (semisimpleParamEquivC (m₁ + m₂).card |>.symm ⟨m₁ + m₂, rfl⟩)) s a =
        eps'C (Quotient.out (semisimpleParamEquivC m₁.card |>.symm ⟨m₁, rfl⟩)) s a *
          eps'C (Quotient.out (semisimpleParamEquivC m₂.card |>.symm ⟨m₂, rfl⟩)) s a)
    (hER_add : ∀ (m₁ m₂ : Multiset IrredParamR) s a,
      eps'R (Quotient.out (semisimpleParamEquivR ((m₁ + m₂).map IrredParamR.weight).sum |>.symm ⟨m₁ + m₂, rfl⟩)) s a =
        eps'R (Quotient.out (semisimpleParamEquivR (m₁.map IrredParamR.weight).sum |>.symm ⟨m₁, rfl⟩)) s a *
          eps'R (Quotient.out (semisimpleParamEquivR (m₂.map IrredParamR.weight).sum |>.symm ⟨m₂, rfl⟩)) s a)
    (hL_ind : ∀ (m : Multiset IrredParamC) s,
      L'R (Quotient.out (semisimpleParamEquivR ((indMultiset m).map IrredParamR.weight).sum |>.symm ⟨indMultiset m, rfl⟩)) s =
        L'C (Quotient.out (semisimpleParamEquivC m.card |>.symm ⟨m, rfl⟩)) s)
    (hE_ind0 : ∀ (m₁ m₂ : Multiset IrredParamC), m₁.card = m₂.card → ∀ s a,
      eps'R (Quotient.out (semisimpleParamEquivR ((indMultiset m₁).map IrredParamR.weight).sum |>.symm ⟨indMultiset m₁, rfl⟩)) s a /
        eps'R (Quotient.out (semisimpleParamEquivR ((indMultiset m₂).map IrredParamR.weight).sum |>.symm ⟨indMultiset m₂, rfl⟩)) s a =
      eps'C (Quotient.out (semisimpleParamEquivC m₁.card |>.symm ⟨m₁, rfl⟩)) s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) /
        eps'C (Quotient.out (semisimpleParamEquivC m₂.card |>.symm ⟨m₂, rfl⟩)) s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a))
    (hLC_one : ∀ (p : IrredParamC) s,
      L'C (Quotient.out (semisimpleParamEquivC ({p} : Multiset IrredParamC).card |>.symm ⟨{p}, rfl⟩)) s =
        LFactorIrredC p.1 p.2 s)
    (hLR_one : ∀ (δ : ZMod 2) (t s : ℂ),
      L'R (Quotient.out (semisimpleParamEquivR (({Sum.inl (δ, t)} : Multiset IrredParamR).map IrredParamR.weight).sum |>.symm
        ⟨{Sum.inl (δ, t)}, rfl⟩)) s = LFactorIrredR1 δ t s)
    (hEC_one : ∀ (p : IrredParamC) s a,
      eps'C (Quotient.out (semisimpleParamEquivC ({p} : Multiset IrredParamC).card |>.symm ⟨{p}, rfl⟩)) s a =
        epsFactorIrredC p.1 p.2 s a)
    (hER_one : ∀ (δ : ZMod 2) (t s : ℂ) (a : ℝˣ),
      eps'R (Quotient.out (semisimpleParamEquivR (({Sum.inl (δ, t)} : Multiset IrredParamR).map IrredParamR.weight).sum |>.symm
        ⟨{Sum.inl (δ, t)}, rfl⟩)) s a = epsFactorIrredR1 δ t s a) :
    (∀ {d : ℕ} (ρ : SemisimpleRepC d) s, L'C ρ s = LFactorC ρ.1 ρ.2.1 ρ.2.2 s) ∧
    (∀ {d : ℕ} (ρ : SemisimpleRepR d) s, L'R ρ s = LFactorR ρ.1 ρ.2.1 ρ.2.2 s) ∧
    (∀ {d : ℕ} (ρ : SemisimpleRepC d) s a, eps'C ρ s a = epsFactorC ρ.1 ρ.2.1 ρ.2.2 s a) ∧
    (∀ {d : ℕ} (ρ : SemisimpleRepR d) s a, eps'R ρ s a = epsFactorR ρ.1 ρ.2.1 ρ.2.2 s a) := by
  have hLC_m : ∀ (m : Multiset IrredParamC) s,
      L'C (Quotient.out (semisimpleParamEquivC m.card |>.symm ⟨m, rfl⟩)) s = LFactorMultisetC m s := by
    intro m s
    induction m using Multiset.induction_on with
    | empty => exact hLC_zero s
    | cons p m ih =>
      have hcons : p ::ₘ m = {p} + m := (Multiset.singleton_add p m).symm
      rw [show L'C (Quotient.out (semisimpleParamEquivC (p ::ₘ m).card |>.symm ⟨p ::ₘ m, rfl⟩)) s =
          L'C (Quotient.out (semisimpleParamEquivC ({p} + m).card |>.symm ⟨{p} + m, rfl⟩)) s by
        congr!, hLC_add {p} m s, hLC_one p s, ih]
      simp [LFactorMultisetC_cons]
  have hEC_m : ∀ (m : Multiset IrredParamC) s a,
      eps'C (Quotient.out (semisimpleParamEquivC m.card |>.symm ⟨m, rfl⟩)) s a =
        epsFactorMultisetC m s a := by
    intro m s a
    induction m using Multiset.induction_on with
    | empty => exact hEC_zero s a
    | cons p m ih =>
      rw [show eps'C (Quotient.out (semisimpleParamEquivC (p ::ₘ m).card |>.symm ⟨p ::ₘ m, rfl⟩)) s a =
          eps'C (Quotient.out (semisimpleParamEquivC ({p} + m).card |>.symm ⟨{p} + m, rfl⟩)) s a by
        congr!, hEC_add {p} m s a, hEC_one p s a, ih]
      simp [epsFactorMultisetC_cons]
  have hR_eq : ∀ {m₁ m₂ : Multiset IrredParamR} (_ : m₁ = m₂) (s : ℂ),
      L'R (Quotient.out (semisimpleParamEquivR (m₁.map IrredParamR.weight).sum |>.symm ⟨m₁, rfl⟩)) s =
        L'R (Quotient.out (semisimpleParamEquivR (m₂.map IrredParamR.weight).sum |>.symm ⟨m₂, rfl⟩)) s := by
    rintro m _ rfl s; rfl
  have hER_eq : ∀ {m₁ m₂ : Multiset IrredParamR} (_ : m₁ = m₂) (s : ℂ) (a : ℝˣ),
      eps'R (Quotient.out (semisimpleParamEquivR (m₁.map IrredParamR.weight).sum |>.symm ⟨m₁, rfl⟩)) s a =
        eps'R (Quotient.out (semisimpleParamEquivR (m₂.map IrredParamR.weight).sum |>.symm ⟨m₂, rfl⟩)) s a := by
    rintro m _ rfl s a; rfl
  have hLR_m : ∀ (m : Multiset IrredParamR) s,
      L'R (Quotient.out (semisimpleParamEquivR (m.map IrredParamR.weight).sum |>.symm ⟨m, rfl⟩)) s =
        LFactorMultisetR m s := by
    intro m s
    induction m using Multiset.induction_on with
    | empty => exact hLR_zero s
    | cons p m ih =>
      rw [hR_eq (show p ::ₘ m = {p} + m from (Multiset.singleton_add p m).symm) s,
        hLR_add {p} m s, ih, LFactorMultisetR_cons]
      congr 1
      cases p with
      | inl dt => exact hLR_one dt.1 dt.2 s
      | inr nt =>
        have hi : indMultiset {((nt.1 : ℤ), nt.2)} = {Sum.inr nt} := by
          simp only [indMultiset, Multiset.singleton_bind, indParam,
            Int.natCast_eq_zero, PNat.ne_zero, ↓reduceDIte]
          exact congrArg (fun x => ({Sum.inr x} : Multiset IrredParamR))
            (Prod.ext (PNat.eq (Int.natAbs_natCast nt.1)) rfl)
        have hind := hL_ind {((nt.1 : ℤ), nt.2)} s
        rw [hLC_one _ s] at hind
        rw [hR_eq hi.symm s, hind]; simp [LFactorIrredR, LFactorIrredR2, LFactorIrredC]
  have hER_m : ∀ (m : Multiset IrredParamR) s a,
      eps'R (Quotient.out (semisimpleParamEquivR (m.map IrredParamR.weight).sum |>.symm ⟨m, rfl⟩)) s a =
        epsFactorMultisetR m s a := by
    intro m s a
    induction m using Multiset.induction_on with
    | empty => exact hER_zero s a
    | cons p m ih =>
      rw [hER_eq (show p ::ₘ m = {p} + m from (Multiset.singleton_add p m).symm) s a,
        hER_add {p} m s a, ih, epsFactorMultisetR_cons]
      congr 1
      cases p with
      | inl dt => exact hER_one dt.1 dt.2 s a
      | inr nt =>
        let p₁ : IrredParamC := ((nt.1 : ℤ), nt.2)
        let p₀ : IrredParamC := (0, 0)
        have hind := hE_ind0 {p₁} {p₀} (by simp) s a
        rw [hEC_one p₁ s _, hEC_one p₀ s _] at hind
        have hi₁ : indMultiset {p₁} = {Sum.inr nt} := by
          simp only [indMultiset, Multiset.singleton_bind, p₁, indParam,
            Int.natCast_eq_zero, PNat.ne_zero, ↓reduceDIte]
          exact congrArg (fun x => ({Sum.inr x} : Multiset IrredParamR))
            (Prod.ext (PNat.eq (Int.natAbs_natCast nt.1)) rfl)
        have hi₀ : indMultiset {p₀} = {Sum.inl (0, 0)} + {Sum.inl (1, 0)} := by
          simp [indMultiset, indParam, p₀]
        have hval₀ : eps'R (Quotient.out (semisimpleParamEquivR ((indMultiset {p₀}).map IrredParamR.weight).sum |>.symm
              ⟨indMultiset {p₀}, rfl⟩)) s a =
            epsFactorIrredR1 0 0 s a * epsFactorIrredR1 1 0 s a := by
          rw [hER_eq hi₀ s a, hER_add, hER_one, hER_one]
        rw [hER_eq hi₁.symm s a]
        rw [hval₀, epsFactorIrredR1_pair_eq_lambda_mul_epsFactorIrredC 0 s a] at hind
        have hden_ne : langlandsLambda a * epsFactorIrredC 0 0 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) ≠ 0 :=
          mul_ne_zero (langlandsLambda_ne_zero a) (epsFactorIrredC_ne_zero 0 0 s _)
        have h0_ne : epsFactorIrredC 0 0 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) ≠ 0 :=
          epsFactorIrredC_ne_zero 0 0 s _
        have hmul := (div_eq_iff hden_ne).mp hind
        rw [hmul, show epsFactorIrredC p₁.1 p₁.2 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) /
            epsFactorIrredC 0 0 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) *
            (langlandsLambda a * epsFactorIrredC 0 0 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a)) =
            langlandsLambda a * epsFactorIrredC p₁.1 p₁.2 s (Units.map (Complex.ofRealHom : ℝ →* ℂ) a) by
          field_simp [h0_ne]]
        exact epsFactorIrredR2_eq_lambda_mul_epsFactorIrredC (nt.1 : ℤ) nt.2 s a
  -- Transport from canonical `Quotient.out` to arbitrary `ρ : SemisimpleRepC d` / `SemisimpleRepR d`.
  have hrepC : ∀ {d : ℕ} (ρ : SemisimpleRepC d),
      ∃ (heq : (paramOfRepC ρ.1 ρ.2.1 ρ.2.2).card = d),
        Nonempty (ρ.1.Equiv (Quotient.out (semisimpleParamEquivC d |>.symm ⟨paramOfRepC ρ.1 ρ.2.1 ρ.2.2, heq⟩)).1) := by
    intro d ρ
    let m := semisimpleParamEquivC d (Quotient.mk _ ρ)
    have hm_eq : m.1 = paramOfRepC ρ.1 ρ.2.1 ρ.2.2 := rfl
    refine ⟨hm_eq ▸ m.2, ?_⟩
    have hq : Quotient.mk (instSetoidSemisimpleRepC d)
        (Quotient.out (semisimpleParamEquivC d |>.symm ⟨paramOfRepC ρ.1 ρ.2.1 ρ.2.2, hm_eq ▸ m.2⟩)) =
        Quotient.mk _ ρ := by
      rw [Quotient.out_eq]
      exact (semisimpleParamEquivC d).symm_apply_apply (Quotient.mk _ ρ)
    exact (Quotient.exact hq).elim fun e => ⟨e.symm⟩
  have hrepR : ∀ {d : ℕ} (ρ : SemisimpleRepR d),
      ∃ (heq : ((paramOfRepR ρ.1 ρ.2.1 ρ.2.2).map IrredParamR.weight).sum = d),
        Nonempty (ρ.1.Equiv (Quotient.out (semisimpleParamEquivR d |>.symm ⟨paramOfRepR ρ.1 ρ.2.1 ρ.2.2, heq⟩)).1) := by
    intro d ρ
    let m := semisimpleParamEquivR d (Quotient.mk _ ρ)
    have hm_eq : m.1 = paramOfRepR ρ.1 ρ.2.1 ρ.2.2 := rfl
    refine ⟨hm_eq ▸ m.2, ?_⟩
    have hq : Quotient.mk (instSetoidSemisimpleRepR d)
        (Quotient.out (semisimpleParamEquivR d |>.symm ⟨paramOfRepR ρ.1 ρ.2.1 ρ.2.2, hm_eq ▸ m.2⟩)) =
        Quotient.mk _ ρ := by
      rw [Quotient.out_eq]
      exact (semisimpleParamEquivR d).symm_apply_apply (Quotient.mk _ ρ)
    exact (Quotient.exact hq).elim fun e => ⟨e.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d ρ s
    obtain ⟨heq, he⟩ := hrepC ρ
    rw [hLC_inv _ _ he s]
    unfold LFactorC
    generalize hm : paramOfRepC ρ.1 ρ.2.1 ρ.2.2 = m at heq he ⊢
    subst heq; exact hLC_m m s
  · intro d ρ s
    obtain ⟨heq, he⟩ := hrepR ρ
    rw [hLR_inv _ _ he s]
    unfold LFactorR
    generalize hm : paramOfRepR ρ.1 ρ.2.1 ρ.2.2 = m at heq he ⊢
    subst heq; exact hLR_m m s
  · intro d ρ s a
    obtain ⟨heq, he⟩ := hrepC ρ
    rw [hEC_inv _ _ he s a]
    unfold epsFactorC
    generalize hm : paramOfRepC ρ.1 ρ.2.1 ρ.2.2 = m at heq he ⊢
    subst heq; exact hEC_m m s a
  · intro d ρ s a
    obtain ⟨heq, he⟩ := hrepR ρ
    rw [hER_inv _ _ he s a]
    unfold epsFactorR
    generalize hm : paramOfRepR ρ.1 ρ.2.1 ρ.2.2 = m at heq he ⊢
    subst heq; exact hER_m m s a

end TruthMines.Core.NumberTheory.Automorphic.ArchimedeanWeil
