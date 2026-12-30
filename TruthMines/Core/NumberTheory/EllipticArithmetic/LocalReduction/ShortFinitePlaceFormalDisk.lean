module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.UltrametricFormalDisk
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ShortPointMaps
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-model formal discs over finite places of number fields

The identity disc on the genuine short Weierstrass point group over a number
field is the pullback of the bounded ultrametric disc in its completion.
Every point has a positive multiple in this disc at every finite place,
and a single positive multiple simultaneously works at all bad places.
The existing local doubling identity for the positive logarithm gives the
finite-place contribution to global height telescoping.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped BigOperators
open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

theorem finitePlace_intCast_le_one {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (n : ℤ) :
    v (n : L) ≤ 1 := by
  exact (show IsNonarchimedean (fun x : L => v x) from FinitePlace.add_le v).apply_intCast_le_one
    (by simp) (map_one v) (map_neg_eq_map v)

private theorem finitePlace_mul_le_one {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a * b) ≤ 1 := by
  rw [map_mul]
  nlinarith [apply_nonneg v a, apply_nonneg v b]

theorem finitePlace_add_eq_left_of_lt {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {a b : L} (h : v b < v a) :
    v (a + b) = v a := by
  exact (show IsNonarchimedean (fun x : L => v x) from FinitePlace.add_le v).add_eq_left_of_lt
    (map_neg_eq_map v) h

theorem finitePlace_eq_toNNReal_valuation {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) (x : L) :
    v x = ((WithZeroMulInt.toNNReal
      (ne_of_gt (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal
        v.maximalIdeal))))
      (v.maximalIdeal.valuation L x) : ℝ) := by
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_def,
    FinitePlace.embedding_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

/-- Membership in the `v`-adic formal disk `E₁(L_v) ∩ E(L) = {O} ∪ {(x, y) ∈ E(L) : 1 < v x}`. -/
def inFinitePlaceFormalDisk {L : Type*} [Field L] [NumberField L]
    (A B : ℤ) (v : FinitePlace L)
    (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) : Prop :=
  P = 0 ∨ ∃ x y hns, P = Point.some x y hns ∧ 1 < v x

theorem inFinitePlaceFormalDisk_add {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    (A B : ℤ) (v : FinitePlace L)
    {P₁ P₂ : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (h₁ : inFinitePlaceFormalDisk A B v P₁) (h₂ : inFinitePlaceFormalDisk A B v P₂) :
    inFinitePlaceFormalDisk A B v (P₁ + P₂) := by
  classical
  let Lv := v.maximalIdeal.adicCompletion L
  let emb : L →+* Lv := FinitePlace.embedding v.maximalIdeal
  have : CharZero Lv := charZero_of_injective_ringHom emb.injective
  have hnorm_eq : ∀ x : L, ‖emb x‖ = v x := FinitePlace.norm_embedding_eq v
  have hA : ‖(A : Lv)‖ ≤ 1 := by
    rw [← map_intCast emb A, hnorm_eq]; exact finitePlace_intCast_le_one v A
  have hB : ‖(B : Lv)‖ ≤ 1 := by
    rw [← map_intCast emb B, hnorm_eq]; exact finitePlace_intCast_le_one v B
  let r₀ : ℝ := Real.sqrt (1 / 2)
  have hr₀_0 : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₀_1 : r₀ < 1 := by
    dsimp [r₀]
    rw [Real.sqrt_lt' zero_lt_one]
    norm_num
  have hto_disk : ∀ {Q : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point},
      inFinitePlaceFormalDisk A B v Q →
      inUltrametricFormalDisk (A : Lv) (B : Lv) r₀ (mapShortPointRingHom A B emb Q) := by
    intro Q hQ
    rcases hQ with rfl | ⟨x, y, hns, rfl, hvx⟩
    · exact Or.inl (map_zero (mapShortPointRingHom A B emb))
    · rw [mapShortPointRingHom_some]
      have hx_gt : 1 < ‖emb x‖ := by rwa [hnorm_eq]
      have hx_ge2 : 2 ≤ ‖emb x‖ :=
        FinitePlace.two_le_norm_of_one_lt_norm L (emb x) hx_gt
      have hns_v := shortNonsingular_map emb hns
      obtain ⟨_, _, _, hz_sq, _, _, _⟩ :=
        ultrametric_norm_y_sq_eq_cube_of_one_lt hA hB hns_v.1 hx_gt
      have hz_le : ‖-emb x / emb y‖ ≤ r₀ := by
        have hsq_le : ‖-emb x / emb y‖ ^ 2 ≤ r₀ ^ 2 := by
          rw [hz_sq]
          dsimp [r₀]
          rw [Real.sq_sqrt (by norm_num), one_div]
          exact inv_anti₀ (by norm_num) hx_ge2
        nlinarith [norm_nonneg (-emb x / emb y), hr₀_0]
      refine Or.inr ⟨emb x, emb y, hns_v, rfl, hx_gt, ?_⟩
      simpa only [nativeZ_some] using hz_le
  have hsum := (ultrametricFormalDisk_add hA hB hr₀_0 hr₀_1 (hto_disk h₁) (hto_disk h₂)).1
  rw [← map_add (mapShortPointRingHom A B emb) P₁ P₂] at hsum
  rcases hPP : P₁ + P₂ with _ | ⟨x₃, y₃, hns₃⟩
  · exact Or.inl rfl
  · rw [hPP, mapShortPointRingHom_some] at hsum
    rcases hsum with h0 | ⟨x', y', _, hpt, hx', _⟩
    · exact nomatch h0
    · obtain ⟨rfl, _⟩ := Point.some.inj hpt
      rw [hnorm_eq] at hx'
      exact Or.inr ⟨x₃, y₃, hns₃, rfl, hx'⟩

/-- The `v`-adic formal disk `E₁(L_v) ∩ E(L)` as an `AddSubgroup` of `E(L)`. -/
def finitePlaceFormalDiskSubgroup {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    (A B : ℤ) (v : FinitePlace L) :
    AddSubgroup (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point where
  carrier := {P | inFinitePlaceFormalDisk A B v P}
  zero_mem' := Or.inl rfl
  add_mem' := inFinitePlaceFormalDisk_add A B v
  neg_mem' := by
    intro P hP
    rcases hP with rfl | ⟨x, y, hns, rfl, hvx⟩
    · exact Or.inl neg_zero
    · rw [Affine.Point.neg_some]
      exact Or.inr ⟨x, _, _, rfl, hvx⟩

private theorem cubic_disc_bezout_identity {R : Type*} [CommRing R] (A B x : R) :
    (27 * B - 18 * A * x) * (x ^ 3 + A * x + B) +
      (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2) * (3 * x ^ 2 + A) =
      4 * A ^ 3 + 27 * B ^ 2 := by
  ring

private theorem double_num_bezout_identity {R : Type*} [CommRing R] (A B x : R) :
    (3 * x ^ 2 + 4 * A) * ((x ^ 2 - A) ^ 2 - 8 * B * x) +
      (-3 * x ^ 3 + 5 * A * x + 27 * B) * (x ^ 3 + A * x + B) =
      4 * A ^ 3 + 27 * B ^ 2 := by
  ring

private theorem short_equation_iff {F : Type*} [Field F] {A B : ℤ} {x y : F} :
    (shortWeierstrassCurve (A : F) (B : F)).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + (A : F) * x + (B : F) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortWeierstrassCurve]
  simp only [zero_mul, add_zero]

private theorem short_disc_int_ne_zero {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] :
    4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  intro h0
  have hΔ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ =
      -16 * ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortWeierstrassCurve]
    ring
  have hne : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 := hEll.isUnit.ne_zero
  rw [h0, Int.cast_zero, mul_zero] at hΔ
  exact hne hΔ

private theorem exists_int_quotient_close {L : Type*} [Field L] [NumberField L]
    (v : FinitePlace L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : Finite (𝓞 L ⧸ (v.maximalIdeal.asIdeal ^ (K + 1))))
      (π_v : {x : L // v x ≤ 1} → 𝓞 L ⧸ (v.maximalIdeal.asIdeal ^ (K + 1))),
      ∀ a b : {x : L // v x ≤ 1}, π_v a = π_v b → v (a.1 - b.1) < ε := by
  classical
  have hb_gt1 : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  have hb_ne0 : (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ≠ 0 :=
    ne_of_gt (zero_lt_one.trans hb_gt1)
  have hb_real_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast hb_gt1
  have hinv_lt1 : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹) < 1 :=
    inv_lt_one_of_one_lt₀ hb_real_gt1
  have hinv_nn : 0 ≤ ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹) :=
    inv_nonneg.mpr (zero_le_one.trans hb_real_gt1.le)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hinv_lt1
  have hI_ne : v.maximalIdeal.asIdeal ^ (K + 1) ≠ ⊥ :=
    pow_ne_zero (K + 1) v.maximalIdeal.ne_bot
  have hfinQ : Finite (𝓞 L ⧸ (v.maximalIdeal.asIdeal ^ (K + 1))) :=
    Ring.HasFiniteQuotients.finiteQuotient hI_ne
  let γ_u : (WithZero (Multiplicative ℤ))ˣ :=
    Units.mk0 (WithZero.exp (-((K + 1 : ℕ) : ℤ))) WithZero.exp_ne_zero
  have hval_le_one : ∀ x : {x : L // v x ≤ 1}, v.maximalIdeal.valuation L x.1 ≤ 1 := by
    intro ⟨x₀, hx₀⟩
    by_contra hnot
    push Not at hnot
    have hmono : (WithZeroMulInt.toNNReal hb_ne0 1 : ℝ) <
        (WithZeroMulInt.toNNReal hb_ne0 (v.maximalIdeal.valuation L x₀) : ℝ) := by
      exact_mod_cast WithZeroMulInt.toNNReal_strictMono hb_gt1 hnot
    have h1 : (WithZeroMulInt.toNNReal hb_ne0 1 : ℝ) = 1 := by simp
    have hvx : v x₀ = (WithZeroMulInt.toNNReal hb_ne0 (v.maximalIdeal.valuation L x₀) : ℝ) :=
      finitePlace_eq_toNNReal_valuation v x₀
    linarith
  have hex_approx : ∀ x : {x : L // v x ≤ 1},
      ∃ a : 𝓞 L, v.maximalIdeal.valuation L (algebraMap (𝓞 L) L a - x.1) <
        (γ_u : WithZero (Multiplicative ℤ)) :=
    fun x ↦ v.maximalIdeal.exists_valuation_sub_lt_of_integer (hval_le_one x) γ_u
  choose approxFn happroxFn using hex_approx
  have hto_real_bound : ∀ {y : L},
      v.maximalIdeal.valuation L y ≤ WithZero.exp (-((K + 1 : ℕ) : ℤ)) →
      v y < ε := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; simpa using hε
    · have hmono : (WithZeroMulInt.toNNReal hb_ne0 (v.maximalIdeal.valuation L y) : ℝ) ≤
          (WithZeroMulInt.toNNReal hb_ne0 (WithZero.exp (-((K + 1 : ℕ) : ℤ))) : ℝ) := by
        exact_mod_cast (WithZeroMulInt.toNNReal_strictMono hb_gt1).monotone hy
      have hexp_val : (WithZeroMulInt.toNNReal hb_ne0 (WithZero.exp (-((K + 1 : ℕ) : ℤ))) : ℝ) =
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹) ^ (K + 1) := by
        rw [WithZeroMulInt.toNNReal_neg_apply hb_ne0 WithZero.exp_ne_zero, WithZero.log_exp,
          NNReal.coe_zpow, _root_.zpow_neg, zpow_natCast, inv_pow]
        rfl
      have hpow_le : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹) ^ (K + 1) ≤
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹) ^ K := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hinv_nn K) hinv_lt1.le
      rw [finitePlace_eq_toNNReal_valuation v y]
      exact (hmono.trans (hexp_val ▸ hpow_le)).trans_lt hK
  refine ⟨K, hfinQ, fun x ↦ Ideal.Quotient.mk (v.maximalIdeal.asIdeal ^ (K + 1)) (approxFn x),
    fun a b hquot ↦ ?_⟩
  have hmem : approxFn a - approxFn b ∈ v.maximalIdeal.asIdeal ^ (K + 1) :=
    Ideal.Quotient.eq.mp hquot
  have hval_diff : v.maximalIdeal.valuation L
      (algebraMap (𝓞 L) L (approxFn a) - algebraMap (𝓞 L) L (approxFn b)) ≤
      WithZero.exp (-((K + 1 : ℕ) : ℤ)) := by
    rw [← map_sub, HeightOneSpectrum.valuation_of_algebraMap]
    exact (v.maximalIdeal.intValuation_le_pow_iff_mem (approxFn a - approxFn b) (K + 1)).mpr hmem
  have hv_ab : v (algebraMap (𝓞 L) L (approxFn a) - algebraMap (𝓞 L) L (approxFn b)) < ε :=
    hto_real_bound hval_diff
  have hv_a : v (-(algebraMap (𝓞 L) L (approxFn a) - a.1)) < ε := by
    rw [map_neg_eq_map]; exact hto_real_bound (happroxFn a).le
  have hv_b : v (algebraMap (𝓞 L) L (approxFn b) - b.1) < ε :=
    hto_real_bound (happroxFn b).le
  have hdecomp : a.1 - b.1 =
      (-(algebraMap (𝓞 L) L (approxFn a) - a.1)) +
      ((algebraMap (𝓞 L) L (approxFn a) - algebraMap (𝓞 L) L (approxFn b)) +
        (algebraMap (𝓞 L) L (approxFn b) - b.1)) := by
    ring
  rw [hdecomp]
  refine (FinitePlace.add_le v _ _).trans_lt (max_lt hv_a ?_)
  exact (FinitePlace.add_le v _ _).trans_lt (max_lt hv_ab hv_b)

/-- At **every** finite place `v : FinitePlace L` (good or bad, odd or dyadic), every point `P` on
`shortWeierstrassCurve (A : L) (B : L)` has a positive multiple `N • P` (`1 ≤ N`) lying in
`finitePlaceFormalDiskSubgroup A B v`. -/
theorem exists_pos_nsmul_mem_formalDisk_at_place {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (v : FinitePlace L) (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) :
    ∃ N : ℕ, 1 ≤ N ∧ N • P ∈ finitePlaceFormalDiskSubgroup A B v := by
  classical
  by_contra hnone
  push Not at hnone
  let Δ₀ : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  have hΔ₀_ne : (Δ₀ : L) ≠ 0 := Int.cast_ne_zero.mpr short_disc_int_ne_zero
  have h2_ne : (2 : L) ≠ 0 := two_ne_zero
  have hv2_pos : 0 < v (2 : L) :=
    lt_of_le_of_ne (apply_nonneg v _) (Ne.symm ((map_ne_zero v).mpr h2_ne))
  have hvΔ_pos : 0 < v (Δ₀ : L) :=
    lt_of_le_of_ne (apply_nonneg v _) (Ne.symm ((map_ne_zero v).mpr hΔ₀_ne))
  have hv2_le1 : v (2 : L) ≤ 1 := by simpa using finitePlace_intCast_le_one v 2
  have hvΔ_le1 : v (Δ₀ : L) ≤ 1 := finitePlace_intCast_le_one v Δ₀
  let δ : ℝ := v (2 : L) * v (Δ₀ : L)
  have hδ_pos : 0 < δ := mul_pos hv2_pos hvΔ_pos
  have hδ_le_Δ : δ ≤ v (Δ₀ : L) := mul_le_of_le_one_left hvΔ_pos.le hv2_le1
  have hδ_le1 : δ ≤ 1 := hδ_le_Δ.trans hvΔ_le1
  -- For every `m ≥ 1`, `m • P = Point.some x_m y_m h_m` with `v x_m ≤ 1`, `v y_m ≤ 1`, `δ ≤ v (2 * y_m)`:
  have hpt : ∀ m : ℕ, 1 ≤ m →
      ∃ x y hns, m • P = Point.some x y hns ∧ v x ≤ 1 ∧ v y ≤ 1 ∧ δ ≤ v (2 * y) := by
    intro m hm
    rcases hmP : m • P with _ | ⟨x, y, hns⟩
    · exact (hnone m hm (by rw [hmP]; exact Or.inl rfl)).elim
    have hvx : v x ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact hnone m hm (Or.inr ⟨x, y, hns, hmP, hgt⟩)
    have hcubic : y ^ 2 = x ^ 3 + (A : L) * x + (B : L) :=
      short_equation_iff.mp hns.1
    have hvA : v (A : L) ≤ 1 := finitePlace_intCast_le_one v A
    have hvB : v (B : L) ≤ 1 := finitePlace_intCast_le_one v B
    have hv_xpow : ∀ d : ℕ, v (x ^ d) ≤ 1 := fun d ↦ by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg v x) hvx
    have hv_Apow : ∀ d : ℕ, v ((A : L) ^ d) ≤ 1 := fun d ↦ by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) hvA
    have hv_ysq : v (y ^ 2) ≤ 1 := by
      rw [hcubic]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ hvB)
      exact (FinitePlace.add_le v _ _).trans (max_le (hv_xpow 3) (finitePlace_mul_le_one v hvA hvx))
    have hvy : v y ≤ 1 := by
      rw [map_pow] at hv_ysq
      nlinarith [apply_nonneg v y]
    have h2m_not : (2 : ℕ) • (Point.some x y hns : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) ∉
        finitePlaceFormalDiskSubgroup A B v := by
      have hmul : (2 : ℕ) • (Point.some x y hns) = (2 * m) • P := by
        rw [← hmP, mul_nsmul']
      rw [hmul]
      exact hnone (2 * m) (by omega)
    have hy_ne0 : y ≠ 0 := by
      intro hy0
      apply h2m_not
      rw [two_nsmul, Affine.Point.add_of_Y_eq (rfl : x = x)
        (by simp [Affine.negY, shortWeierstrassCurve, hy0])]
      exact Or.inl rfl
    have h2y_ne0 : y ≠ (shortWeierstrassCurve (A : L) (B : L)).toAffine.negY x y := by
      dsimp [Affine.negY, shortWeierstrassCurve]
      simp only [zero_mul]
      intro hneg
      exact hy_ne0 (mul_left_cancel₀ (two_ne_zero : (2 : L) ≠ 0) (by linear_combination hneg))
    have hdouble_eq := Affine.Point.add_of_Y_ne (x₁ := x) (x₂ := x) (y₁ := y) (y₂ := y)
      (h₁ := hns) (h₂ := hns) h2y_ne0
    rw [← two_nsmul] at hdouble_eq
    set lam := (shortWeierstrassCurve (A : L) (B : L)).toAffine.slope x x y y
    have hlam_val : lam = (3 * x ^ 2 + (A : L)) / (2 * y) := by
      dsimp [lam]
      rw [Affine.slope_of_Y_ne (rfl : x = x) h2y_ne0]
      dsimp [shortWeierstrassCurve]
      ring_nf
    have hv_addX_le1 : v ((shortWeierstrassCurve (A : L) (B : L)).toAffine.addX x x lam) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact h2m_not (Or.inr ⟨_, _, _, hdouble_eq, hgt⟩)
    have haddX_val : (shortWeierstrassCurve (A : L) (B : L)).toAffine.addX x x lam =
        lam ^ 2 - 2 * x := by
      dsimp [Affine.addX, shortWeierstrassCurve]; ring
    have hv_lam_le1 : v lam ≤ 1 := by
      by_contra hlam_gt
      push Not at hlam_gt
      have hv_2x : v (-(2 * x)) ≤ 1 := by
        rw [map_neg_eq_map]
        exact finitePlace_mul_le_one v hv2_le1 hvx
      have hv_lamsq : 1 < v (lam ^ 2) := by
        rw [map_pow]; nlinarith [apply_nonneg v lam]
      have hv_sum : v (lam ^ 2 + (-(2 * x))) = v (lam ^ 2) :=
        finitePlace_add_eq_left_of_lt v (hv_2x.trans_lt hv_lamsq)
      rw [haddX_val, sub_eq_add_neg, hv_sum] at hv_addX_le1
      linarith
    have hv_num_le_2y : v (3 * x ^ 2 + (A : L)) ≤ v (2 * y) := by
      have hv2y_pos : 0 < v (2 * y) :=
        lt_of_le_of_ne (apply_nonneg v _)
          (Ne.symm ((map_ne_zero v).mpr (mul_ne_zero two_ne_zero hy_ne0)))
      rw [hlam_val, map_div₀, div_le_one hv2y_pos] at hv_lam_le1
      exact hv_lam_le1
    have hbez : (Δ₀ : L) =
        ((27 : L) * (B : L) - 18 * (A : L) * x) * (y ^ 2) +
          (6 * (A : L) * x ^ 2 - 9 * (B : L) * x + 4 * (A : L) ^ 2) * (3 * x ^ 2 + (A : L)) := by
      rw [hcubic]
      dsimp [Δ₀]
      push_cast
      exact (cubic_disc_bezout_identity (A : L) (B : L) x).symm
    have hnat_le1 : ∀ c : ℕ, v (c : L) ≤ 1 := fun c ↦ by
      simpa using finitePlace_intCast_le_one v (c : ℤ)
    have hc1_le1 : v ((27 : L) * (B : L) - 18 * (A : L) * x) ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · exact finitePlace_mul_le_one v (by simpa using hnat_le1 27) hvB
      · rw [map_neg_eq_map, mul_assoc]
        exact finitePlace_mul_le_one v (by simpa using hnat_le1 18)
          (finitePlace_mul_le_one v hvA hvx)
    have hc2_le1 : v (6 * (A : L) * x ^ 2 - 9 * (B : L) * x + 4 * (A : L) ^ 2) ≤ 1 := by
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · rw [sub_eq_add_neg]
        refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
        · rw [mul_assoc]
          exact finitePlace_mul_le_one v (by simpa using hnat_le1 6)
            (finitePlace_mul_le_one v hvA (hv_xpow 2))
        · rw [map_neg_eq_map, mul_assoc]
          exact finitePlace_mul_le_one v (by simpa using hnat_le1 9)
            (finitePlace_mul_le_one v hvB hvx)
      · exact finitePlace_mul_le_one v (by simpa using hnat_le1 4) (hv_Apow 2)
    have hvΔ_le_max : v (Δ₀ : L) ≤ max (v (y ^ 2)) (v (3 * x ^ 2 + (A : L))) := by
      conv_lhs => rw [hbez]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg v _) hc1_le1).trans (le_max_left _ _)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg v _) hc2_le1).trans (le_max_right _ _)
    have hδ_le_2y : δ ≤ v (2 * y) := by
      rcases max_choice (v (y ^ 2)) (v (3 * x ^ 2 + (A : L))) with hm1 | hm2
      · rw [hm1, map_pow] at hvΔ_le_max
        have hvy_ge : v (Δ₀ : L) ≤ v y :=
          hvΔ_le_max.trans (by nlinarith [apply_nonneg v y, hvy])
        rw [map_mul]
        exact mul_le_mul_of_nonneg_left hvy_ge hv2_pos.le
      · rw [hm2] at hvΔ_le_max
        exact hδ_le_Δ.trans (hvΔ_le_max.trans hv_num_le_2y)
    exact ⟨x, y, hns, rfl, hvx, hvy, hδ_le_2y⟩
  -- Finite pigeonhole on `(x_{k+1}, y_{k+1})` with proximity threshold `ε = (1/4) * δ^2`:
  let ε : ℝ := (1 / 4 : ℝ) * δ ^ 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K_q, hfinQ, π_v, hπ_v⟩ := exists_int_quotient_close v hε_pos
  let Q_typ := 𝓞 L ⧸ (v.maximalIdeal.asIdeal ^ (K_q + 1))
  have : Finite Q_typ := hfinQ
  have : Finite (Q_typ × Q_typ) := inferInstance
  choose xSeq ySeq hnsSeq hptSeq hvxSeq hvySeq h2ySeq using fun k : ℕ ↦ hpt (k + 1) (by omega)
  obtain ⟨i, j, hij_ne, hpair_eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (π_v ⟨xSeq k, hvxSeq k⟩, π_v ⟨ySeq k, hvySeq k⟩) : ℕ → Q_typ × Q_typ)
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hpair_eq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  have hclose_x : v (xSeq j - xSeq i) < ε :=
    hπ_v ⟨xSeq j, hvxSeq j⟩ ⟨xSeq i, hvxSeq i⟩ (Prod.mk.inj hpair_eq.symm).1
  have hclose_y : v (ySeq j - ySeq i) < ε :=
    hπ_v ⟨ySeq j, hvySeq j⟩ ⟨ySeq i, hvySeq i⟩ (Prod.mk.inj hpair_eq.symm).2
  have hε_lt_δ : ε < δ := by
    dsimp [ε]
    nlinarith [hδ_pos, hδ_le1]
  have hv_ysum : δ ≤ v (ySeq j + ySeq i) := by
    have hrw : ySeq j + ySeq i = 2 * ySeq i + (ySeq j - ySeq i) := by ring
    rw [hrw, finitePlace_add_eq_left_of_lt v (hclose_y.trans (hε_lt_δ.trans_le (h2ySeq i)))]
    exact h2ySeq i
  have hdiff_nsmul : ((j + 1) - (i + 1)) • P = (j + 1) • P - (i + 1) • P :=
    sub_nsmul P (by omega : i + 1 ≤ j + 1)
  have hji_ge1 : 1 ≤ (j + 1) - (i + 1) := by omega
  by_cases hxeq : xSeq j = xSeq i
  · have hc_j : (ySeq j) ^ 2 = (xSeq j) ^ 3 + (A : L) * (xSeq j) + (B : L) :=
      short_equation_iff.mp (hnsSeq j).1
    have hc_i : (ySeq i) ^ 2 = (xSeq i) ^ 3 + (A : L) * (xSeq i) + (B : L) :=
      short_equation_iff.mp (hnsSeq i).1
    have hysq_eq : (ySeq j - ySeq i) * (ySeq j + ySeq i) = 0 := by
      have h1 : (ySeq j) ^ 2 = (ySeq i) ^ 2 := by rw [hc_j, hxeq, hc_i]
      linear_combination h1
    have hsum_ne0 : ySeq j + ySeq i ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv_ysum; linarith
    have hyeq : ySeq j = ySeq i := sub_eq_zero.mp ((mul_eq_zero.mp hysq_eq).resolve_right hsum_ne0)
    have hpt_eq : (j + 1) • P = (i + 1) • P := by
      rw [hptSeq j, hptSeq i]; congr 1
    exact hnone ((j + 1) - (i + 1)) hji_ge1
      (by rw [hdiff_nsmul, hpt_eq, sub_self]; exact Or.inl rfl)
  · have hneg_eq := Affine.Point.neg_some (hnsSeq i)
    rcases hneg_pt : -(Point.some (xSeq i) (ySeq i) (hnsSeq i)) with _ | ⟨x_n, y_n, hns_n⟩
    · rw [hneg_pt] at hneg_eq; exact nomatch hneg_eq
    obtain ⟨hx_n, hy_n⟩ := Point.some.inj (hneg_pt.symm.trans hneg_eq)
    subst hx_n hy_n
    have hchord_raw := Affine.Point.add_of_X_ne (h₁ := hnsSeq j) (h₂ := hns_n) hxeq
    have hchord_pt :=
      calc (j + 1) • P - (i + 1) • P
          = Point.some (xSeq j) (ySeq j) (hnsSeq j) +
              Point.some (xSeq i)
                ((shortWeierstrassCurve (A : L) (B : L)).toAffine.negY (xSeq i) (ySeq i)) hns_n := by
            rw [sub_eq_add_neg, hptSeq j, hptSeq i, hneg_pt]
        _ = _ := hchord_raw
    have hnegY_eq : (shortWeierstrassCurve (A : L) (B : L)).toAffine.negY (xSeq i) (ySeq i) =
        -ySeq i := by
      dsimp [Affine.negY, shortWeierstrassCurve]; ring
    set lam := (shortWeierstrassCurve (A : L) (B : L)).toAffine.slope (xSeq j) (xSeq i) (ySeq j)
      ((shortWeierstrassCurve (A : L) (B : L)).toAffine.negY (xSeq i) (ySeq i))
    have hlam_eq : lam = (ySeq j + ySeq i) / (xSeq j - xSeq i) := by
      dsimp only [lam]
      rw [hnegY_eq, Affine.slope_of_X_ne hxeq]
      ring
    have hv_dx_pos : 0 < v (xSeq j - xSeq i) :=
      lt_of_le_of_ne (apply_nonneg v _)
        (Ne.symm ((map_ne_zero v).mpr (sub_ne_zero.mpr hxeq)))
    have hv_lam_gt1 : 1 < v lam := by
      rw [hlam_eq, map_div₀, one_lt_div hv_dx_pos]
      exact hclose_x.trans_le (hε_lt_δ.le.trans hv_ysum)
    have hv_lamsq_gt1 : 1 < v (lam ^ 2) := by
      rw [map_pow]; nlinarith [apply_nonneg v lam]
    have hv_xsum_le1 : v (-(xSeq j + xSeq i)) ≤ 1 := by
      rw [map_neg_eq_map]
      exact (FinitePlace.add_le v _ _).trans (max_le (hvxSeq j) (hvxSeq i))
    have haddX_eq : (shortWeierstrassCurve (A : L) (B : L)).toAffine.addX (xSeq j) (xSeq i) lam =
        lam ^ 2 + (-(xSeq j + xSeq i)) := by
      dsimp [Affine.addX, shortWeierstrassCurve]; ring
    have hv_xnew : 1 < v ((shortWeierstrassCurve (A : L) (B : L)).toAffine.addX (xSeq j) (xSeq i) lam) := by
      rw [haddX_eq, finitePlace_add_eq_left_of_lt v (hv_xsum_le1.trans_lt hv_lamsq_gt1)]
      exact hv_lamsq_gt1
    exact hnone ((j + 1) - (i + 1)) hji_ge1
      (Or.inr ⟨_, _, _, hdiff_nsmul.trans hchord_pt, hv_xnew⟩)

/-- Simultaneous bad-place formal-disk clearing across all finite places `v : FinitePlace L` with
`v (2 * (4 A³ + 27 B²)) < 1`. -/
theorem exists_pos_nsmul_mem_bad_formalDisk {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ v : FinitePlace L, v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
        N • P ∈ finitePlaceFormalDiskSubgroup A B v := by
  classical
  let D_bad : ℤ := 2 * (4 * A ^ 3 + 27 * B ^ 2)
  have hD_ne : (D_bad : L) ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero two_ne_zero short_disc_int_ne_zero)
  have hfin_bad : ({v : FinitePlace L | v (D_bad : L) < 1}).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hD_ne).subset fun v hv ↦ ?_
    change v (D_bad : L) ≠ 1
    exact ne_of_lt hv
  let S_bad : Finset (FinitePlace L) := hfin_bad.toFinset
  choose nFn hnFn_ge1 hnFn_mem using fun v : FinitePlace L ↦
    exists_pos_nsmul_mem_formalDisk_at_place (A := A) (B := B) v P
  refine ⟨∏ v ∈ S_bad, nFn v, ?_, fun v hv ↦ ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun v _ ↦ by linarith [hnFn_ge1 v]))
  · have hv_mem : v ∈ S_bad := hfin_bad.mem_toFinset.mpr hv
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem nFn hv_mem
    rw [hk, mul_comm, mul_nsmul']
    exact nsmul_mem (hnFn_mem v) k

/-- **Exact Local Doubling Formula at All Finite Places `v : FinitePlace L`**:
For `T = (x, y)` on `y² = x³ + A x + B` with `2 • T = (x₂, y₂)` and `1 < v x` at every bad place,
`Real.posLog (v x₂) = 4 * Real.posLog (v x) - 2 * Real.log (v (2 * y))` holds unconditionally at
every `v : FinitePlace L`. -/
theorem finitePlace_posLog_double_eq {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    {A B : ℤ} {x y x₂ y₂ : L}
    {hns : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Nonsingular x y}
    {hns₂ : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Nonsingular x₂ y₂}
    (h2 : (2 : ℕ) • (Point.some x y hns : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point) =
      Point.some x₂ y₂ hns₂)
    (v : FinitePlace L)
    (hbad : v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 → 1 < v x) :
    Real.posLog (v x₂) = 4 * Real.posLog (v x) - 2 * Real.log (v (2 * y)) := by
  have hy_ne0 : y ≠ 0 := by
    intro hy0
    rw [two_nsmul, Affine.Point.add_of_Y_eq (rfl : x = x)
      (by simp [Affine.negY, shortWeierstrassCurve, hy0])] at h2
    exact nomatch h2
  have h2y_ne : y ≠ (shortWeierstrassCurve (A : L) (B : L)).toAffine.negY x y := by
    dsimp [Affine.negY, shortWeierstrassCurve]
    simp only [zero_mul]
    intro hneg
    exact hy_ne0 (mul_left_cancel₀ (two_ne_zero : (2 : L) ≠ 0) (by linear_combination hneg))
  have h2_pt := Affine.Point.add_of_Y_ne (x₁ := x) (x₂ := x) (y₁ := y) (y₂ := y)
    (h₁ := hns) (h₂ := hns) h2y_ne
  rw [← two_nsmul] at h2_pt
  have hcubic : y ^ 2 = x ^ 3 + (A : L) * x + (B : L) :=
    short_equation_iff.mp hns.1
  have h2y_ne0 : (2 : L) * y ≠ 0 := mul_ne_zero two_ne_zero hy_ne0
  have hx₂_formula : x₂ = ((x ^ 2 - (A : L)) ^ 2 - 8 * (B : L) * x) / (2 * y) ^ 2 := by
    have hx_eq : x₂ = (shortWeierstrassCurve (A : L) (B : L)).toAffine.addX x x
        ((shortWeierstrassCurve (A : L) (B : L)).toAffine.slope x x y y) :=
      (Point.some.inj (h2.symm.trans h2_pt)).1
    rw [hx_eq, Affine.slope_of_Y_ne (rfl : x = x) h2y_ne]
    dsimp [Affine.addX, Affine.negY, shortWeierstrassCurve]
    simp only [zero_mul, add_zero, sub_zero, sub_neg_eq_add]
    have hyy : y + y = 2 * y := by ring
    rw [hyy]
    field_simp [h2y_ne0]
    linear_combination -8 * x * hcubic
  have hvA : v (A : L) ≤ 1 := finitePlace_intCast_le_one v A
  have hvB : v (B : L) ≤ 1 := finitePlace_intCast_le_one v B
  have hv2y_pos : 0 < v (2 * y) :=
    lt_of_le_of_ne (apply_nonneg v _) (Ne.symm ((map_ne_zero v).mpr h2y_ne0))
  have hposLog_ge1 : ∀ {t : ℝ}, 1 ≤ t → Real.posLog t = Real.log t := fun {t} ht ↦
    Real.posLog_eq_log ((abs_of_nonneg (zero_le_one.trans ht)).symm ▸ ht)
  by_cases hvx : 1 < v x
  · -- Case 1 (`1 < v x`): `v ((x^2 - A)^2 - 8 B x) = (v x)^4` and `1 < v x₂`:
    have hvx_pos : 0 < v x := zero_lt_one.trans hvx
    have hvx2_lt_x4 : (v x) ^ 2 < (v x) ^ 4 := by
      have hx2_gt1 : 1 < (v x) ^ 2 := by nlinarith
      have hx2_pos : 0 < (v x) ^ 2 := sq_pos_of_pos hvx_pos
      calc (v x) ^ 2 = (v x) ^ 2 * 1 := (mul_one _).symm
        _ < (v x) ^ 2 * (v x) ^ 2 := mul_lt_mul_of_pos_left hx2_gt1 hx2_pos
        _ = (v x) ^ 4 := by ring
    have hrem_num : v (-2 * (A : L) * x ^ 2 - 8 * (B : L) * x + (A : L) ^ 2) < v (x ^ 4) := by
      rw [map_pow]
      have hle_x2 : v (-2 * (A : L) * x ^ 2 - 8 * (B : L) * x + (A : L) ^ 2) ≤ (v x) ^ 2 := by
        refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
        · rw [sub_eq_add_neg]
          refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
          · have h2A : v (-2 * (A : L)) ≤ 1 :=
              finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v (-2)) hvA
            rw [map_mul, map_pow]
            exact mul_le_of_le_one_left (pow_nonneg hvx_pos.le 2) h2A
          · rw [map_neg_eq_map]
            have h8B : v (8 * (B : L)) ≤ 1 :=
              finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 8) hvB
            rw [map_mul]
            exact (mul_le_of_le_one_left hvx_pos.le h8B).trans (by nlinarith)
        · rw [map_pow]
          exact (pow_le_one₀ (apply_nonneg v _) hvA).trans (by nlinarith)
      exact hle_x2.trans_lt hvx2_lt_x4
    have hv_num : v ((x ^ 2 - (A : L)) ^ 2 - 8 * (B : L) * x) = (v x) ^ 4 := by
      have hrw : (x ^ 2 - (A : L)) ^ 2 - 8 * (B : L) * x =
          x ^ 4 + (-2 * (A : L) * x ^ 2 - 8 * (B : L) * x + (A : L) ^ 2) := by ring
      rw [hrw, finitePlace_add_eq_left_of_lt v hrem_num, map_pow]
    have hv_ysq : v (y ^ 2) = (v x) ^ 3 := by
      have hrem_y : v ((A : L) * x + (B : L)) < v (x ^ 3) := by
        rw [map_pow]
        have hle_x : v ((A : L) * x + (B : L)) ≤ v x := by
          refine (FinitePlace.add_le v _ _).trans (max_le ?_ (hvB.trans hvx.le))
          rw [map_mul]; exact mul_le_of_le_one_left hvx_pos.le hvA
        have hx_lt_x3 : v x < (v x) ^ 3 := by
          have hx2_gt1 : 1 < (v x) ^ 2 := by nlinarith
          calc v x = v x * 1 := (mul_one _).symm
            _ < v x * (v x) ^ 2 := mul_lt_mul_of_pos_left hx2_gt1 hvx_pos
            _ = (v x) ^ 3 := by ring
        exact hle_x.trans_lt hx_lt_x3
      rw [hcubic, add_assoc, finitePlace_add_eq_left_of_lt v hrem_y, map_pow]
    have hv_x₂_val : v x₂ = (v x) ^ 4 / (v (2 * y)) ^ 2 := by
      rw [hx₂_formula, map_div₀, hv_num, map_pow]
    have hv_x₂_gt1 : 1 < v x₂ := by
      have hv2_le1 : v (2 : L) ≤ 1 := by simpa using finitePlace_intCast_le_one v 2
      have hden_le : (v (2 * y)) ^ 2 ≤ (v x) ^ 3 := by
        rw [map_mul, mul_pow, ← map_pow v y 2, hv_ysq]
        exact mul_le_of_le_one_left (pow_nonneg hvx_pos.le 3)
          (pow_le_one₀ (apply_nonneg v _) hv2_le1)
      have hx3_lt_x4 : (v x) ^ 3 < (v x) ^ 4 := by
        calc (v x) ^ 3 = (v x) ^ 3 * 1 := (mul_one _).symm
          _ < (v x) ^ 3 * v x := mul_lt_mul_of_pos_left hvx (pow_pos hvx_pos 3)
          _ = (v x) ^ 4 := by ring
      rw [hv_x₂_val, one_lt_div (sq_pos_of_pos hv2y_pos)]
      exact hden_le.trans_lt hx3_lt_x4
    rw [hposLog_ge1 hv_x₂_gt1.le, hposLog_ge1 hvx.le, hv_x₂_val,
      Real.log_div (pow_ne_zero 4 hvx_pos.ne') (pow_ne_zero 2 hv2y_pos.ne'),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  · -- Case 2 (`v x ≤ 1`): good odd place (`v 2 = 1`, `v (4 A³ + 27 B²) = 1`):
    push Not at hvx
    have hnot_bad : ¬ v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 :=
      fun hb ↦ not_lt.mpr hvx (hbad hb)
    push Not at hnot_bad
    have hgood_eq1 : v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) = 1 :=
      le_antisymm (finitePlace_intCast_le_one v _) hnot_bad
    rw [Int.cast_mul, Int.cast_ofNat, map_mul] at hgood_eq1
    have hv2_le1 : v (2 : L) ≤ 1 := by simpa using finitePlace_intCast_le_one v 2
    have hvΔ_le1 : v ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : L) ≤ 1 :=
      finitePlace_intCast_le_one v _
    have hv2_eq1 : v (2 : L) = 1 := by
      by_contra hne
      have hlt : v (2 : L) < 1 := lt_of_le_of_ne hv2_le1 hne
      have hprod_lt : v (2 : L) * v ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : L) < 1 :=
        (mul_le_of_le_one_right (apply_nonneg v _) hvΔ_le1).trans_lt hlt
      linarith
    have hvΔ_eq1 : v ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : L) = 1 := by
      rw [hv2_eq1, one_mul] at hgood_eq1; exact hgood_eq1
    have hpos_vx0 : Real.posLog (v x) = 0 := by
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v x)]
      exact hvx
    have hv_xpow : ∀ d : ℕ, v (x ^ d) ≤ 1 := fun d ↦ by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg v x) hvx
    set numX : L := (x ^ 2 - (A : L)) ^ 2 - 8 * (B : L) * x
    have hv_numX_le1 : v numX ≤ 1 := by
      dsimp [numX]
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · rw [map_pow, sub_eq_add_neg]
        refine pow_le_one₀ (apply_nonneg v _) ((FinitePlace.add_le v _ _).trans
          (max_le (hv_xpow 2) (by simpa [map_neg_eq_map] using hvA)))
      · rw [map_neg_eq_map, mul_assoc]
        exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 8)
          (finitePlace_mul_le_one v hvB hvx)
    have hv_ysq_le1 : v (y ^ 2) ≤ 1 := by
      rw [hcubic]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ hvB)
      exact (FinitePlace.add_le v _ _).trans
        (max_le (hv_xpow 3) (finitePlace_mul_le_one v hvA hvx))
    have hbez_num : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : L) =
        (3 * x ^ 2 + 4 * (A : L)) * numX +
          (-3 * x ^ 3 + 5 * (A : L) * x + 27 * (B : L)) * (y ^ 2) := by
      rw [hcubic]
      dsimp [numX]
      push_cast
      exact (double_num_bezout_identity (A : L) (B : L) x).symm
    have hc1_le1 : v (3 * x ^ 2 + 4 * (A : L)) ≤ 1 := by
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 3) (hv_xpow 2)
      · exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 4) hvA
    have hc2_le1 : v (-3 * x ^ 3 + 5 * (A : L) * x + 27 * (B : L)) ≤ 1 := by
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
        · exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v (-3)) (hv_xpow 3)
        · rw [mul_assoc]
          exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 5)
            (finitePlace_mul_le_one v hvA hvx)
      · exact finitePlace_mul_le_one v (by simpa using finitePlace_intCast_le_one v 27) hvB
    have hmax_eq1 : max (v numX) (v (y ^ 2)) = 1 := by
      apply le_antisymm (max_le hv_numX_le1 hv_ysq_le1)
      rw [← hvΔ_eq1, hbez_num]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg v _) hc1_le1).trans (le_max_left _ _)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg v _) hc2_le1).trans (le_max_right _ _)
    by_cases hv_ysq1 : v (y ^ 2) = 1
    · have hvy1 : v y = 1 := by
        rw [map_pow] at hv_ysq1
        nlinarith [apply_nonneg v y]
      have hv2y1 : v (2 * y) = 1 := by rw [map_mul, hv2_eq1, hvy1, one_mul]
      have hv_x₂_le1 : v x₂ ≤ 1 := by
        rw [hx₂_formula, map_div₀, map_pow, hv2y1, one_pow, div_one]
        exact hv_numX_le1
      have hpos_x₂0 : Real.posLog (v x₂) = 0 := by
        rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v x₂)]
        exact hv_x₂_le1
      rw [hpos_x₂0, hpos_vx0, hv2y1, Real.log_one]
      ring
    · have hv_ysq_lt1 : v (y ^ 2) < 1 := lt_of_le_of_ne hv_ysq_le1 hv_ysq1
      have hv_numX1 : v numX = 1 := by
        rcases max_choice (v numX) (v (y ^ 2)) with hm | hm
        · rwa [hm] at hmax_eq1
        · rw [hm] at hmax_eq1; linarith
      have hv2y_le1 : v (2 * y) ≤ 1 := by
        rw [map_pow] at hv_ysq_le1
        have hvy_le1 : v y ≤ 1 := by nlinarith [apply_nonneg v y]
        rw [map_mul, hv2_eq1, one_mul]
        exact hvy_le1
      have hv_x₂_val : v x₂ = ((v (2 * y)) ^ 2)⁻¹ := by
        rw [hx₂_formula, map_div₀, hv_numX1, map_pow, one_div]
      have hv_x₂_ge1 : 1 ≤ v x₂ := by
        rw [hv_x₂_val, one_le_inv₀ (sq_pos_of_pos hv2y_pos)]
        exact pow_le_one₀ hv2y_pos.le hv2y_le1
      rw [hposLog_ge1 hv_x₂_ge1, hpos_vx0, hv_x₂_val, Real.log_inv, Real.log_pow]
      push_cast; ring

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end
