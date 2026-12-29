module

public import TruthMines.Results.FiniteDimensionalRotationStability.Statement
public import TruthMines.Results.FiniteDimensionalRotationStability.LpBanachMazur
public import TruthMines.Results.FiniteDimensionalRotationStability.CompactConvex
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3 (Part 1): General even-exponent plane obstruction (`p = 2k ≥ 4`)

For every `k ≥ 2`, `p = 2k`, `m = k + 1`, and `𝕂 ∈ {ℝ, ℂ}`:
- `evenPlaneGen 𝕂 k` and `oddPlaneGen 𝕂 k` are injective and isometric, defining a linear
  isometry `u : range (evenPlaneGen 𝕂 k) ≃ₗᵢ[𝕂] range (oddPlaneGen 𝕂 k)` in `ℓ_{2k}^{k+1}`.
- No contraction `T : ℓ_{2k}^{k+1} →L[𝕂] ℓ_{2k}^{k+1}` extends `u`.
- There exists a minimum-norm linear extension `T₀` with `1 < ‖T₀‖ = minLinearExtensionNorm 𝕂 u`.
-/

open scoped ENNReal BigOperators
open Polynomial

@[expose] public section

namespace TruthMines.Results.FiniteDimensionalRotationStability

section EvenPlanes

/-- Alternating binomial sum of monomials of degree `d < n` vanishes. -/
private lemma alternating_choose_pow_sum_eq_zero :
    ∀ (n d : ℕ), d < n →
      ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ j) * (Nat.choose n j : ℝ) * (j : ℝ) ^ d = 0 := by
  intro n
  induction n with
  | zero => intro d hd; omega
  | succ n ih =>
    intro d hd
    cases d with
    | zero =>
      have h := add_pow (-1 : ℝ) 1 (n + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at h
      simpa only [pow_zero, mul_one, one_mul, mul_comm] using h.symm
    | succ d' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d'), mul_zero, add_zero]
      have hstep : ∀ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (j + 1) * (Nat.choose (n + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (d' + 1) =
            -((n + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * ((j : ℝ) + 1) ^ d') := by
        intro j _
        have hch_nat : Nat.choose (n + 1) (j + 1) * (j + 1) = (n + 1) * Nat.choose n j := by
          have h1 := Nat.add_one_mul_choose_eq n j
          linarith
        have hch : (Nat.choose (n + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) =
            ((n : ℝ) + 1) * (Nat.choose n j : ℝ) := by
          exact_mod_cast hch_nat
        rw [pow_succ, pow_succ]
        push_cast
        linear_combination (-1 : ℝ) ^ j * ((j : ℝ) + 1) ^ d' * (-hch)
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      suffices hinner : ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * ((j : ℝ) + 1) ^ d' = 0 by
        rw [hinner, mul_zero]
      have hexp : ∀ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * ((j : ℝ) + 1) ^ d' =
            ∑ r ∈ Finset.range (d' + 1),
              (Nat.choose d' r : ℝ) * ((-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * (j : ℝ) ^ r) := by
        intro j _
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [one_pow, mul_one]; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.mul_sum, ih r (by
        have := Finset.mem_range.mp hr; omega), mul_zero]

/-- Alternating binomial sum of any polynomial of degree `< n` vanishes. -/
private lemma alternating_choose_poly_sum_eq_zero {n : ℕ} (P : ℝ[X]) (hdeg : P.natDegree < n) :
    ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ j) * (Nat.choose n j : ℝ) * P.eval (j : ℝ) = 0 := by
  have heval : ∀ j ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ j) * (Nat.choose n j : ℝ) * P.eval (j : ℝ) =
        ∑ r ∈ Finset.range (P.natDegree + 1),
          P.coeff r * (((-1 : ℝ) ^ j) * (Nat.choose n j : ℝ) * (j : ℝ) ^ r) := by
    intro j _
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_congr rfl heval, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [← Finset.mul_sum, alternating_choose_pow_sum_eq_zero n r (by
    have := Finset.mem_range.mp hr; omega), mul_zero]

lemma evenWeight_nonneg (k j : ℕ) : 0 ≤ evenWeight k j := by
  unfold evenWeight; positivity

lemma evenWeight_pow {k j : ℕ} (_hk : 1 ≤ k) :
    evenWeight k j ^ (2 * k) = (Nat.choose (2 * k + 1) j : ℝ) := by
  unfold evenWeight
  exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

lemma evenWeight_pos {k j : ℕ} (_hk : 1 ≤ k) (hj : j ≤ 2 * k + 1) :
    0 < evenWeight k j := by
  unfold evenWeight
  exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.choose_pos hj) _

lemma norm_pow_two_mul_pi {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (f : PiLp ((2 * k : ℕ) : ℝ≥0∞) (fun _ : ι => 𝕂)) :
    ‖f‖ ^ (2 * k) = ∑ i : ι, ‖f i‖ ^ (2 * k) := by
  have hp_toReal : (((2 * k : ℕ) : ℝ≥0∞)).toReal = ((2 * k : ℕ) : ℝ) := by simp
  have hp_pos : 0 < (((2 * k : ℕ) : ℝ≥0∞)).toReal := by rw [hp_toReal]; positivity
  rw [PiLp.norm_eq_sum hp_pos, hp_toReal]
  have hS : 0 ≤ ∑ i : ι, ‖f i‖ ^ ((2 * k : ℕ) : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  rw [one_div, Real.rpow_inv_natCast_pow hS (by omega)]
  simp only [Real.rpow_natCast]

lemma evenPlaneGen_injective {𝕂 : Type*} [RCLike 𝕂] {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (evenPlaneGen 𝕂 k) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h0 := congrArg (fun f : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) => f ⟨0, by omega⟩) hz
  have h1 := congrArg (fun f : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) => f ⟨1, by omega⟩) hz
  simp only [evenPlaneGen, evenPlaneMapGen, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, PiLp.zero_apply, mul_zero, Nat.cast_zero, zero_mul, add_zero] at h0 h1
  have hw0 : ((evenWeight k 0 : ℝ) : 𝕂) ≠ 0 := by
    rw [RCLike.ofReal_ne_zero]; exact (evenWeight_pos (by omega) (by omega)).ne'
  have hw2 : ((evenWeight k 2 : ℝ) : 𝕂) ≠ 0 := by
    rw [RCLike.ofReal_ne_zero]; exact (evenWeight_pos (by omega) (by omega)).ne'
  have hz1 : z.1 = 0 := (mul_eq_zero.mp h0).resolve_left hw0
  rw [hz1, zero_add] at h1
  have hz2' : ((2 : ℕ) : 𝕂) * z.2 = 0 := (mul_eq_zero.mp h1).resolve_left hw2
  have hz2 : z.2 = 0 := (mul_eq_zero.mp hz2').resolve_left (by norm_num)
  exact Prod.ext hz1 hz2

lemma oddPlaneGen_injective {𝕂 : Type*} [RCLike 𝕂] {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (oddPlaneGen 𝕂 k) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h0 := congrArg (fun f : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) => f ⟨0, by omega⟩) hz
  have h1 := congrArg (fun f : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) => f ⟨1, by omega⟩) hz
  simp only [oddPlaneGen, evenPlaneMapGen, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, PiLp.zero_apply] at h0 h1
  have hw1 : ((evenWeight k 1 : ℝ) : 𝕂) ≠ 0 := by
    rw [RCLike.ofReal_ne_zero]; exact (evenWeight_pos (by omega) (by omega)).ne'
  have hw3 : ((evenWeight k 3 : ℝ) : 𝕂) ≠ 0 := by
    rw [RCLike.ofReal_ne_zero]; exact (evenWeight_pos (by omega) (by omega)).ne'
  have heq0 : z.1 + ((1 : ℕ) : 𝕂) * z.2 = 0 := (mul_eq_zero.mp h0).resolve_left hw1
  have heq1 : z.1 + ((3 : ℕ) : 𝕂) * z.2 = 0 := (mul_eq_zero.mp h1).resolve_left hw3
  have h2z2 : (2 : 𝕂) * z.2 = 0 := by
    push_cast at heq0 heq1
    linear_combination heq1 - heq0
  have hz2 : z.2 = 0 := (mul_eq_zero.mp h2z2).resolve_left two_ne_zero
  have hz1 : z.1 = 0 := by push_cast at heq0; rw [hz2, mul_zero, add_zero] at heq0; exact heq0
  exact Prod.ext hz1 hz2

/-- General even-exponent isometry: `‖J_o z‖_{2k} = ‖J_e z‖_{2k}` for all `z ∈ 𝕂²`. -/
theorem norm_oddPlaneGen_eq_norm_evenPlaneGen {𝕂 : Type*} [RCLike 𝕂] {k : ℕ} (hk : 1 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))] (z : 𝕂 × 𝕂) :
    ‖oddPlaneGen 𝕂 k z‖ = ‖evenPlaneGen 𝕂 k z‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : 2 * k ≠ 0)).mp ?_
  rw [norm_pow_two_mul_pi hk, norm_pow_two_mul_pi hk]
  set a : ℝ := RCLike.re z.1
  set b : ℝ := RCLike.re z.2
  set c : ℝ := RCLike.im z.1
  set d : ℝ := RCLike.im z.2
  let Q : ℝ[X] := C (a ^ 2 + c ^ 2) + C (2 * (a * b + c * d)) * X + C (b ^ 2 + d ^ 2) * X ^ 2
  let P : ℝ[X] := Q ^ k
  have hQ_deg : Q.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hP_deg : P.natDegree < 2 * k + 1 := by
    have h1 : P.natDegree ≤ k * Q.natDegree := Polynomial.natDegree_pow_le
    have h2 : k * Q.natDegree ≤ k * 2 := Nat.mul_le_mul_left k hQ_deg
    omega
  have hP_eval : ∀ j : ℕ, P.eval (j : ℝ) = ‖z.1 + (j : 𝕂) * z.2‖ ^ (2 * k) := by
    intro j
    have hsq : ‖z.1 + (j : 𝕂) * z.2‖ ^ 2 = Q.eval (j : ℝ) := by
      rw [RCLike.norm_sq_eq_def]
      simp only [Q, eval_add, eval_mul, eval_C, eval_X, eval_pow, map_add, RCLike.mul_re,
        RCLike.mul_im, RCLike.natCast_re, RCLike.natCast_im, a, b, c, d]
      ring
    rw [show 2 * k = 2 * k from rfl, pow_mul, hsq]
    simp [P]
  have halt := alternating_choose_poly_sum_eq_zero P hP_deg
  -- Split `range (2 * k + 2)` into even `2 * i` and odd `2 * i + 1`
  have hsplit : ∑ j ∈ Finset.range (2 * k + 2),
      ((-1 : ℝ) ^ j) * (Nat.choose (2 * k + 1) j : ℝ) * P.eval (j : ℝ) =
      (∑ i : Fin (k + 1), (Nat.choose (2 * k + 1) (2 * i.1) : ℝ) * P.eval ((2 * i.1 : ℕ) : ℝ)) -
      (∑ i : Fin (k + 1), (Nat.choose (2 * k + 1) (2 * i.1 + 1) : ℝ) * P.eval ((2 * i.1 + 1 : ℕ) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (n := 2 * k + 2)]
    let e : Fin (k + 1) ⊕ Fin (k + 1) ≃ Fin (2 * k + 2) :=
      { toFun := Sum.elim (fun i => ⟨2 * i.1, by omega⟩) (fun i => ⟨2 * i.1 + 1, by omega⟩)
        invFun := fun j =>
          if h : j.1 % 2 = 0 then Sum.inl ⟨j.1 / 2, by omega⟩
          else Sum.inr ⟨j.1 / 2, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl i => simp [Nat.mul_mod_right]
          | inr i =>
            have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
            simp only [Sum.elim_inr, hmod, ↓reduceDIte, Sum.inr.injEq]
            ext; dsimp; omega
        right_inv := fun j => by
          by_cases h : j.1 % 2 = 0
          · simp only [h, ↓reduceDIte, Sum.elim_inl]; ext; dsimp; omega
          · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, pow_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, pow_succ, pow_mul]
  rw [hsplit, sub_eq_zero] at halt
  have heven_term : ∀ i : Fin (k + 1),
      ‖evenPlaneGen 𝕂 k z i‖ ^ (2 * k) =
        (Nat.choose (2 * k + 1) (2 * i.1) : ℝ) * P.eval ((2 * i.1 : ℕ) : ℝ) := fun i => by
    simp only [evenPlaneGen, evenPlaneMapGen, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (evenWeight_nonneg k _), mul_pow,
      evenWeight_pow hk, hP_eval]
  have hodd_term : ∀ i : Fin (k + 1),
      ‖oddPlaneGen 𝕂 k z i‖ ^ (2 * k) =
        (Nat.choose (2 * k + 1) (2 * i.1 + 1) : ℝ) * P.eval ((2 * i.1 + 1 : ℕ) : ℝ) := fun i => by
    simp only [oddPlaneGen, evenPlaneMapGen, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (evenWeight_nonneg k _), mul_pow,
      evenWeight_pow hk, hP_eval]
  simp_rw [hodd_term, heven_term]
  exact halt.symm

/-- Directional derivative of `ε ↦ ‖(a : 𝕂) + (ε : 𝕂) * w‖ ^ (2 * k)` at `ε = 0`. -/
private lemma hasDerivAt_norm_real_add_smul_pow {𝕂 : Type*} [RCLike 𝕂] (k : ℕ) (hk : 1 ≤ k)
    (a : ℝ) (w : 𝕂) :
    HasDerivAt (fun ε : ℝ => ‖((a : ℝ) : 𝕂) + ((ε : ℝ) : 𝕂) * w‖ ^ (2 * k))
      ((2 * k : ℕ) * a ^ (2 * k - 1) * RCLike.re w) 0 := by
  have heq : (fun ε : ℝ => ‖((a : ℝ) : 𝕂) + ((ε : ℝ) : 𝕂) * w‖ ^ (2 * k)) =
      (fun ε : ℝ => ((a + RCLike.re w * ε) ^ 2 + (RCLike.im w * ε) ^ 2) ^ k) := by
    ext ε
    have hsq : ‖((a : ℝ) : 𝕂) + ((ε : ℝ) : 𝕂) * w‖ ^ 2 =
        (a + RCLike.re w * ε) ^ 2 + (RCLike.im w * ε) ^ 2 := by
      rw [RCLike.norm_sq_eq_def]
      simp only [map_add, RCLike.ofReal_re, RCLike.ofReal_im, RCLike.mul_re, RCLike.mul_im,
        zero_mul, sub_zero, add_zero, zero_add]
      ring
    rw [pow_mul, hsq]
  rw [heq]
  have h1 : HasDerivAt (fun ε : ℝ => a + RCLike.re w * ε) (RCLike.re w) 0 := by
    simpa using HasDerivAt.const_add a (HasDerivAt.mul (hasDerivAt_const (0 : ℝ) (RCLike.re w)) (hasDerivAt_id (0 : ℝ)))
  have h2 : HasDerivAt (fun ε : ℝ => (a + RCLike.re w * ε) ^ 2) (2 * a * RCLike.re w) 0 := by
    have := HasDerivAt.fun_pow h1 2
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h3 : HasDerivAt (fun ε : ℝ => (RCLike.im w * ε) ^ 2) 0 0 := by
    have := HasDerivAt.fun_pow (HasDerivAt.mul (hasDerivAt_const (0 : ℝ) (RCLike.im w)) (hasDerivAt_id (0 : ℝ))) 2
    simpa using this
  have hsum : HasDerivAt (fun ε : ℝ => (a + RCLike.re w * ε) ^ 2 + (RCLike.im w * ε) ^ 2)
      (2 * a * RCLike.re w) 0 := by
    simpa using HasDerivAt.fun_add h2 h3
  have hpow := HasDerivAt.fun_pow hsum k
  convert hpow using 1
  simp only [mul_zero, add_zero, zero_pow two_ne_zero]
  have hpow_eq : (a ^ 2) ^ (k - 1) * a = a ^ (2 * k - 1) := by
    rw [← pow_mul, ← pow_succ]
    congr 1; omega
  push_cast
  linear_combination 2 * (k : ℝ) * RCLike.re w * hpow_eq.symm

/-- No contractive linear map on `ℓ_{2k}^{k+1}` (`k ≥ 2`) extends `J_e z ↦ J_o z`. -/
theorem not_exists_contractive_extension_gen {𝕂 : Type*} [RCLike 𝕂] {k : ℕ} (hk : 2 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))] :
    ¬ ∃ T : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
        LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1),
      ‖T‖ ≤ 1 ∧ ∀ z : 𝕂 × 𝕂, T (evenPlaneGen 𝕂 k z) = oddPlaneGen 𝕂 k z := by
  rintro ⟨T, hT1, hT⟩
  let p : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
  let e₀ : LpSpace 𝕂 p (k + 1) := WithLp.toLp p (Pi.single ⟨0, by omega⟩ (1 : 𝕂))
  set v : LpSpace 𝕂 p (k + 1) := T e₀
  let α : Fin (k + 1) → ℝ := fun i =>
    evenWeight k (2 * i.1 + 1) ^ (2 * k - 1) * RCLike.re (v i)
  have hpoly_val : ∀ t : ℝ,
      ∑ i : Fin (k + 1), α i * (1 + (2 * i.1 + 1 : ℝ) * t) ^ (2 * k - 1) = 1 := by
    intro t
    let z : 𝕂 × 𝕂 := (1, (t : 𝕂))
    let g : ℝ → ℝ := fun ε =>
      ‖evenPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • e₀‖ ^ (2 * k) -
      ‖oddPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • v‖ ^ (2 * k)
    have hg_nonneg : ∀ ε : ℝ, 0 ≤ g ε := by
      intro ε
      dsimp only [g]
      have himg : T (evenPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • e₀) =
          oddPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • v := by
        rw [map_add, map_smul, hT z]
      have hle : ‖oddPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • v‖ ≤
          ‖evenPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • e₀‖ := by
        rw [← himg]
        calc ‖T (evenPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • e₀)‖
            ≤ ‖T‖ * ‖evenPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • e₀‖ := T.le_opNorm _
          _ ≤ 1 * ‖evenPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • e₀‖ :=
              mul_le_mul_of_nonneg_right hT1 (norm_nonneg _)
          _ = ‖evenPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • e₀‖ := one_mul _
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hle (2 * k)
      linarith
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      simp [norm_oddPlaneGen_eq_norm_evenPlaneGen (by omega : 1 ≤ k) z]
    have hmin : IsLocalMin g 0 :=
      Filter.Eventually.of_forall fun ε => by rw [hg0]; exact hg_nonneg ε
    have hderiv_even : HasDerivAt (fun ε : ℝ => ‖evenPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • e₀‖ ^ (2 * k))
        ((2 * k : ℕ) : ℝ) 0 := by
      have heq : (fun ε : ℝ => ‖evenPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • e₀‖ ^ (2 * k)) =
          (fun ε : ℝ => ∑ i : Fin (k + 1),
            ‖((evenWeight k (2 * i.1) * (1 + (2 * i.1 : ℝ) * t) : ℝ) : 𝕂) +
              ((ε : ℝ) : 𝕂) * e₀ i‖ ^ (2 * k)) := by
        ext ε
        rw [norm_pow_two_mul_pi (by omega : 1 ≤ k)]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, evenPlaneGen, evenPlaneMapGen,
          LinearMap.coe_mk, AddHom.coe_mk, z]
        push_cast; ring
      rw [heq]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        hasDerivAt_norm_real_add_smul_pow k (by omega)
          (evenWeight k (2 * i.1) * (1 + (2 * i.1 : ℝ) * t)) (e₀ i)
      convert hsum using 1
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · have hw0 : evenWeight k 0 = 1 := by unfold evenWeight; simp
        simp [e₀, hw0]
      · intro i _ hi
        have h0 : e₀ i = 0 := by simp only [e₀, Pi.single_apply]; rw [ite_eq_right hi]
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hderiv_odd : HasDerivAt (fun ε : ℝ => ‖oddPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • v‖ ^ (2 * k))
        (∑ i : Fin (k + 1), ((2 * k : ℕ) : ℝ) *
          (evenWeight k (2 * i.1 + 1) * (1 + (2 * i.1 + 1 : ℝ) * t)) ^ (2 * k - 1) *
          RCLike.re (v i)) 0 := by
      have heq : (fun ε : ℝ => ‖oddPlaneGen 𝕂 k z + ((ε : ℝ) : 𝕂) • v‖ ^ (2 * k)) =
          (fun ε : ℝ => ∑ i : Fin (k + 1),
            ‖((evenWeight k (2 * i.1 + 1) * (1 + (2 * i.1 + 1 : ℝ) * t) : ℝ) : 𝕂) +
              ((ε : ℝ) : 𝕂) * v i‖ ^ (2 * k)) := by
        ext ε
        rw [norm_pow_two_mul_pi (by omega : 1 ≤ k)]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, oddPlaneGen, evenPlaneMapGen,
          LinearMap.coe_mk, AddHom.coe_mk, z]
        push_cast; ring
      rw [heq]
      exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        hasDerivAt_norm_real_add_smul_pow k (by omega)
          (evenWeight k (2 * i.1 + 1) * (1 + (2 * i.1 + 1 : ℝ) * t)) (v i)
    have hderiv_g := HasDerivAt.fun_sub hderiv_even hderiv_odd
    have hzero : deriv g 0 = 0 := hmin.deriv_eq_zero
    rw [hderiv_g.deriv] at hzero
    have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum_eq : ((2 * k : ℕ) : ℝ) *
        ∑ i : Fin (k + 1), α i * (1 + (2 * i.1 + 1 : ℝ) * t) ^ (2 * k - 1) =
        ((2 * k : ℕ) : ℝ) * 1 := by
      rw [Finset.mul_sum, mul_one]
      have hterm : ∀ i : Fin (k + 1),
          ((2 * k : ℕ) : ℝ) * (α i * (1 + (2 * i.1 + 1 : ℝ) * t) ^ (2 * k - 1)) =
            ((2 * k : ℕ) : ℝ) *
              (evenWeight k (2 * i.1 + 1) * (1 + (2 * i.1 + 1 : ℝ) * t)) ^ (2 * k - 1) *
              RCLike.re (v i) := fun i => by
        dsimp only [α]; rw [mul_pow]; ring
      simp_rw [hterm]
      linarith
    exact mul_left_cancel₀ h2k_ne hsum_eq
  -- Upgrade pointwise identity to polynomial identity in `ℝ[X]`
  let P : ℝ[X] := ∑ i : Fin (k + 1), C (α i) * (1 + C (2 * i.1 + 1 : ℝ) * X) ^ (2 * k - 1)
  have hP_eq : P = 1 := by
    apply Polynomial.funext
    intro t
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
    exact hpoly_val t
  -- Coefficient `r = 0` gives `∑ α i = 1`
  have hcoeff0 : ∑ i : Fin (k + 1), α i = 1 := by
    have h := congrArg (fun Q : ℝ[X] => Q.coeff 0) hP_eq
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_one_zero] at h
    have hc : ∀ i : Fin (k + 1),
        ((1 + C (2 * i.1 + 1 : ℝ) * X) ^ (2 * k - 1)).coeff 0 = 1 := fun i => by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_one, eval_mul, eval_X, mul_zero,
        add_zero, one_pow]
    simpa only [hc, mul_one] using h
  -- Coefficients `1 ≤ r ≤ k + 1` give `∑ α i * (2*i + 1)^r = 0`
  have hcoeff_r : ∀ r : ℕ, 1 ≤ r → r ≤ k + 1 →
      ∑ i : Fin (k + 1), α i * (2 * i.1 + 1 : ℝ) ^ r = 0 := by
    intro r hr1 hrk
    have h := congrArg (fun Q : ℝ[X] => Q.coeff r) hP_eq
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_one, show r ≠ 0 by omega, ↓reduceIte] at h
    have hbin : ∀ i : Fin (k + 1),
        ((1 + C (2 * i.1 + 1 : ℝ) * X) ^ (2 * k - 1)).coeff r =
          (Nat.choose (2 * k - 1) r : ℝ) * (2 * i.1 + 1 : ℝ) ^ r := by
      intro i
      rw [add_comm (1 : ℝ[X]), add_pow]
      simp only [one_pow, mul_one, finsetSum_coeff]
      rw [Finset.sum_eq_single r]
      · rw [mul_pow, ← C_pow, ← C_eq_natCast, mul_assoc, mul_comm (X ^ r), ← mul_assoc,
          ← map_mul, coeff_C_mul, coeff_X_pow_self, mul_one, mul_comm]
      · intro m _ hmr
        rw [mul_pow, ← C_pow, ← C_eq_natCast, mul_assoc, mul_comm (X ^ m), ← mul_assoc,
          ← map_mul, coeff_C_mul, coeff_X_pow, ite_eq_right hmr.symm, mul_zero]
      · intro hnot
        exfalso; apply hnot; rw [Finset.mem_range]; omega
    simp_rw [hbin] at h
    have hfact : (Nat.choose (2 * k - 1) r : ℝ) *
        ∑ i : Fin (k + 1), α i * (2 * i.1 + 1 : ℝ) ^ r = 0 := by
      rw [Finset.mul_sum]
      simpa only [mul_left_comm] using h
    have hch_pos : (Nat.choose (2 * k - 1) r : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : r ≤ 2 * k - 1)).ne'
    exact (mul_eq_zero.mp hfact).resolve_left hch_pos
  -- Annihilate each `α i₀` via Lagrange polynomial of degree `k`
  have hα_zero : ∀ i₀ : Fin (k + 1), α i₀ = 0 := by
    intro i₀
    let Q : ℝ[X] := ∏ j ∈ Finset.univ.erase i₀, (X - C (2 * j.1 + 1 : ℝ))
    have hQ_deg : Q.natDegree ≤ k := by
      have h1 : Q.natDegree ≤ ∑ j ∈ Finset.univ.erase i₀, (X - C (2 * j.1 + 1 : ℝ)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      have h2 : ∀ j ∈ Finset.univ.erase i₀, (X - C (2 * j.1 + 1 : ℝ)).natDegree ≤ 1 := fun j _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
      calc Q.natDegree ≤ ∑ _j ∈ Finset.univ.erase i₀, 1 := h1.trans (Finset.sum_le_sum h2)
        _ = (Finset.univ.erase i₀).card := by simp
        _ = k := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
    have hQ_sum : ∑ i : Fin (k + 1), (α i * (2 * i.1 + 1 : ℝ)) * Q.eval (2 * i.1 + 1 : ℝ) = 0 := by
      have heval : ∀ i : Fin (k + 1),
          (α i * (2 * i.1 + 1 : ℝ)) * Q.eval (2 * i.1 + 1 : ℝ) =
            ∑ m ∈ Finset.range (Q.natDegree + 1),
              Q.coeff m * (α i * (2 * i.1 + 1 : ℝ) ^ (m + 1)) := by
        intro i
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [pow_succ]; ring
      simp_rw [heval]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [← Finset.mul_sum, hcoeff_r (m + 1) (by omega) (by
        have := Finset.mem_range.mp hm; omega), mul_zero]
    rw [Finset.sum_eq_single i₀] at hQ_sum
    · have hQ_eval_ne : Q.eval (2 * i₀.1 + 1 : ℝ) ≠ 0 := by
        simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        have hval_ne : (j.1 : ℝ) ≠ (i₀.1 : ℝ) := by
          intro h; exact hne (Fin.ext (by exact_mod_cast h))
        intro hsub; apply hval_ne; linarith
      have h1 : α i₀ * (2 * i₀.1 + 1 : ℝ) = 0 := (mul_eq_zero.mp hQ_sum).resolve_right hQ_eval_ne
      exact (mul_eq_zero.mp h1).resolve_right (by positivity)
    · intro i _ hi
      have hQ_zero : Q.eval (2 * i.1 + 1 : ℝ) = 0 := by
        simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (sub_self _)
      rw [hQ_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  simp only [hα_zero, Finset.sum_const_zero] at hcoeff0
  norm_num at hcoeff0

/-- The explicit linear isometry `u_k : range J_e ≃ₗᵢ[𝕂] range J_o` in `ℓ_{2k}^{k+1}` (`k ≥ 2`). -/
noncomputable def evenPlaneIsometry (𝕂 : Type*) [RCLike 𝕂] (k : ℕ) (hk : 2 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))] :
    LinearMap.range (evenPlaneGen 𝕂 k) ≃ₗᵢ[𝕂] LinearMap.range (oddPlaneGen 𝕂 k) :=
  let e1 : (𝕂 × 𝕂) ≃ₗ[𝕂] LinearMap.range (evenPlaneGen 𝕂 k) :=
    LinearEquiv.ofInjective (evenPlaneGen 𝕂 k) (evenPlaneGen_injective hk)
  let e2 : (𝕂 × 𝕂) ≃ₗ[𝕂] LinearMap.range (oddPlaneGen 𝕂 k) :=
    LinearEquiv.ofInjective (oddPlaneGen 𝕂 k) (oddPlaneGen_injective hk)
  { e1.symm.trans e2 with
    norm_map' := fun x => by
      obtain ⟨z, hz⟩ := x.2
      have hx : x = e1 z := Subtype.ext hz.symm
      rw [hx]
      change ‖oddPlaneGen 𝕂 k (e1.symm (e1 z))‖ = ‖evenPlaneGen 𝕂 k z‖
      rw [e1.symm_apply_apply]
      exact norm_oddPlaneGen_eq_norm_evenPlaneGen (by omega) z }

lemma evenPlaneIsometry_apply (𝕂 : Type*) [RCLike 𝕂] {k : ℕ} (hk : 2 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))] (z : 𝕂 × 𝕂) :
    ((evenPlaneIsometry 𝕂 k hk ⟨evenPlaneGen 𝕂 k z, LinearMap.mem_range_self _ z⟩) :
      LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1)) = oddPlaneGen 𝕂 k z := by
  dsimp only [evenPlaneIsometry]
  change oddPlaneGen 𝕂 k ((LinearEquiv.ofInjective (evenPlaneGen 𝕂 k) (evenPlaneGen_injective hk)).symm
    ((LinearEquiv.ofInjective (evenPlaneGen 𝕂 k) (evenPlaneGen_injective hk)) z)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Existence of a minimum-norm linear extension `T₀` of `evenPlaneIsometry 𝕂 k hk`, with
`1 < ‖T₀‖ = minLinearExtensionNorm`. -/
theorem exists_min_extension_evenPlane (𝕂 : Type*) [RCLike 𝕂] {k : ℕ} (hk : 2 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))] :
    let X := LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1)
    let u := evenPlaneIsometry 𝕂 k hk
    let uMap := (LinearMap.range (oddPlaneGen 𝕂 k)).subtype.comp u.toLinearMap
    ∃ T₀ : X →L[𝕂] X,
      (∀ x : LinearMap.range (evenPlaneGen 𝕂 k), T₀ (x : X) = (u x : X)) ∧
      1 < ‖T₀‖ ∧
      minLinearExtensionNorm 𝕂 uMap = ‖T₀‖ := by
  intro X u uMap
  -- Construct an initial continuous linear extension via a complementary subspace
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (evenPlaneGen 𝕂 k))
  let P : X →ₗ[𝕂] LinearMap.range (evenPlaneGen 𝕂 k) :=
    Submodule.projectionOnto _ W hW
  let T_init : X →L[𝕂] X := (uMap.comp P).toContinuousLinearMap
  have hT_init : ∀ x : LinearMap.range (evenPlaneGen 𝕂 k), T_init (x : X) = (u x : X) := fun x => by
    change uMap (P (x : X)) = (u x : X)
    dsimp only [P]; rw [Submodule.projectionOnto_apply_left hW x]; rfl
  -- Compactness of `{ T | T extends u ∧ ‖T‖ ≤ ‖T_init‖ }`
  have : FiniteDimensional ℝ 𝕂 := finiteDimensional_real_of_rclike 𝕂
  have : FiniteDimensional ℝ (X →L[𝕂] X) := Module.Finite.trans 𝕂 (X →L[𝕂] X)
  have : ProperSpace (X →L[𝕂] X) := FiniteDimensional.proper ℝ (X →L[𝕂] X)
  let Ext : Set (X →L[𝕂] X) := { T | ∀ x : LinearMap.range (evenPlaneGen 𝕂 k), T (x : X) = (u x : X) }
  have hExt_closed : IsClosed Ext := by
    have : Ext = ⋂ x : LinearMap.range (evenPlaneGen 𝕂 k),
        { T : X →L[𝕂] X | T (x : X) = (u x : X) } := by ext T; simp [Ext]
    rw [this]
    exact isClosed_iInter fun x => isClosed_eq (ContinuousLinearMap.apply 𝕂 X (x : X)).continuous
      continuous_const
  let K : Set (X →L[𝕂] X) := Ext ∩ Metric.closedBall 0 ‖T_init‖
  have hK_comp : IsCompact K := (isCompact_closedBall 0 ‖T_init‖).inter_left hExt_closed
  have hK_ne : K.Nonempty := ⟨T_init, hT_init, by simp [Metric.mem_closedBall]⟩
  obtain ⟨T₀, hT₀_mem, hT₀_min⟩ := hK_comp.exists_isMinOn hK_ne continuous_norm.continuousOn
  have hT₀_ext : ∀ x : LinearMap.range (evenPlaneGen 𝕂 k), T₀ (x : X) = (u x : X) := hT₀_mem.1
  have hT₀_le : ∀ T : X →L[𝕂] X,
      (∀ x : LinearMap.range (evenPlaneGen 𝕂 k), T (x : X) = (u x : X)) → ‖T₀‖ ≤ ‖T‖ := by
    intro T hT
    rcases le_or_gt ‖T‖ ‖T_init‖ with hle | hgt
    · exact hT₀_min ⟨hT, by simpa [Metric.mem_closedBall] using hle⟩
    · exact (hT₀_min ⟨hT_init, by simp [Metric.mem_closedBall]⟩).trans hgt.le
  have hT₀_gt1 : 1 < ‖T₀‖ := by
    by_contra hle
    push Not at hle
    refine not_exists_contractive_extension_gen (𝕂 := 𝕂) hk ⟨T₀, hle, fun z => ?_⟩
    have h1 := hT₀_ext ⟨evenPlaneGen 𝕂 k z, LinearMap.mem_range_self _ z⟩
    rwa [evenPlaneIsometry_apply] at h1
  refine ⟨T₀, hT₀_ext, hT₀_gt1, le_antisymm ?_ ?_⟩
  · exact minLinearExtensionNorm_le T₀ hT₀_ext
  · exact le_minLinearExtensionNorm ⟨T₀, hT₀_ext⟩ hT₀_le

end EvenPlanes

end TruthMines.Results.FiniteDimensionalRotationStability
