module

public import TruthMines.SprungChromaticConjectures.CuspFormSignedExistence
public import TruthMines.SprungPositiveSlopeValuations.CriticalSlopeFiniteInvariant

/-!
# Algebraic-Integer Hecke Eigenform Period Lifting, Positive-Slope Rigid-Analytic `Log_{α,β}`
  Equivalence, and Cyclotomic Valuation Bridge on `CuspForm (Gamma0 N) 2`

Bridges Mathlib's weight-2 cusp form space `CuspForm (CongruenceSubgroup.Gamma0 N) 2` with
arbitrary algebraic-integer Hecke `T_p`-eigenvalue `a_p : ℂ` (`IsIntegral ℤ a_p`) and arbitrary
fractional positive slope `0 < v_p(ι a_p) < ∞` (`ι a_p ≠ 0`, `‖ι a_p‖ < 1`) directly to the
compact-coefficient uniform cyclotomic valuation engine and the critical-slope finite invariant
`(First D k, offset D k)` (`0 sorry`):

1. **`PositiveSlopeRecoveryAndCubic`**: Extends Sprung's integral reciprocal-system recovery,
   uniqueness, simultaneous nonvanishing, and 4-jet `ℂ_[p]`-linear independence from integer
   `p`-divisible traces `(p : O p) ∣ a` to **all** positive-slope elements `a : O p` with
   `0 < ‖inc p a‖ < 1` via upper-triangularization along the Frobenius roots of `Y^2 - a Y + p = 0`
   in `ℂ_[p]`.
2. **`CompactAlgebraicIntegerLift`**: Constructs for any `IsIntegral ℤ a_p` and `ι : ℂ →+* ℂ_[p]`
   a compact `ℤ_[p]`-subring `R_sub ⊆ O p` containing `ι(ℤ[a_p])`, decomposes the finite-rank
   `Γ₀(N)` modular-symbol `ℤ`-span over `ℚ(a_p)` with cleared denominators in `ℤ[a_p]`, lifts each
   coordinate distribution via `SignedReciprocity.lift_exists` over `R_sub⟦X⟧`, and proves that all
   coefficients of the resulting unique bounded signed pair `V ∈ ℂ_[p]⟦X⟧²` lie in a compact
   period subset `Λ_per ⊂ ℂ_[p]`.
3. **`PositiveSlopeRigidSprungLog`**: Extends Sprung's `2 × 2` rigid-analytic logarithm matrix
   `Log_{α,β}(1 + X)` on `OpenUnitDiscSeries ℂ_[p]` to all positive slopes `‖a‖ < 1` using
   divided-difference norm bounds `‖(A_const⁻¹)^n‖ ≤ p · ρ^n` (`1 ≤ ρ < p`), and proves the
   two-way (`↔`) primitive-root evaluation equivalence with `InterpolationPos`.
4. **`StepMatrixToCuspSignedBridge` & `AlgebraicEigenformPositiveSlope`**: Identifies
   `(CuspSigned.product p a V (n + 1)).1` at every primitive `p^{n+1}`-th root `z = ι(e(u / p^{n+1}))`
   with `UniformValuation.P a 1 z n (-V.1) (-V.2)`, combining `valuation_of_isCompact_coeffs`,
   `FiniteInvariant.all_slopes`, `FiniteInvariant.tower_independence`, and
   `FrickeForms.primitive_nonvanishing` directly on `f : CuspForm (CongruenceSubgroup.Gamma0 N) 2`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungPositiveSlopeValuations

open PowerSeries Matrix Filter Topology
open scoped PowerSeries.WithPiTopology BigOperators
open TruthMines.SprungChromaticConjectures
open TruthMines.SprungChromaticConjectures.SignedReciprocity
open TruthMines.SprungChromaticConjectures.BoundedKernel
open TruthMines.SprungChromaticConjectures.PeriodLift
open TruthMines.SprungChromaticConjectures.CuspSigned

/-! ## Section 1: Positive-Slope Recovery, Uniqueness, Nonvanishing, and 4-Jet Linear Independence -/

namespace PositiveSlopeRecoveryAndCubic

variable {p : ℕ} [Fact p.Prime]

lemma norm_p_eq_inv (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ :=
  TruthMines.SprungChromaticConjectures.padicComplex_norm_p p

lemma norm_p_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_p_eq_inv p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- For any `a' : ℂ_[p]` with `‖a'‖ < 1`, the Frobenius polynomial `Y^2 - a' Y + p` splits in `ℂ_[p]`
with two roots `α, β` satisfying `α + β = a'`, `α * β = p`, `α ≠ 0`, `β ≠ 0`, `‖α‖ < 1`, `‖β‖ < 1`. -/
lemma exists_frobenius_roots_lt_one {a' : ℂ_[p]} (ha_lt : ‖a'‖ < 1) :
    ∃ α β : ℂ_[p], α + β = a' ∧ α * β = (p : ℂ_[p]) ∧
      α ≠ 0 ∧ β ≠ 0 ∧ ‖α‖ < 1 ∧ ‖β‖ < 1 := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let P : Polynomial ℂ_[p] :=
    Polynomial.X ^ 2 - Polynomial.C a' * Polynomial.X + Polynomial.C (p : ℂ_[p])
  have hdeg : P.degree ≠ 0 := by
    intro hd
    have hn : P.natDegree = 0 := by rw [Polynomial.natDegree, hd]; rfl
    have hev : Polynomial.eval 0 P = Polynomial.eval 1 P := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval_C]
      conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval_C]
    have h0 : Polynomial.eval 0 P = (p : ℂ_[p]) := by simp [P]
    have h1 : Polynomial.eval 1 P = 1 - a' + (p : ℂ_[p]) := by simp [P]
    rw [h0, h1] at hev
    have ha1 : a' = 1 := by linear_combination hev
    rw [ha1, norm_one] at ha_lt
    exact lt_irrefl 1 ha_lt
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root P hdeg
  have hα_eq : α ^ 2 - a' * α + (p : ℂ_[p]) = 0 := by
    simpa [Polynomial.IsRoot.def, P] using hα_root
  let β : ℂ_[p] := a' - α
  have hsum : α + β = a' := by simp [β]
  have hprod : α * β = (p : ℂ_[p]) := by
    dsimp [β]; linear_combination -hα_eq
  have hα_ne : α ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, mul_zero])
  have hnorm_lt : ∀ {x y : ℂ_[p]}, x + y = a' → x * y = (p : ℂ_[p]) → ‖x‖ < 1 := by
    intro x y hs hxy
    by_contra! hx_ge
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx_ge
    have hy_lt : ‖y‖ < ‖x‖ := by
      have hmul : ‖x‖ * ‖y‖ = ‖(p : ℂ_[p])‖ := by rw [← norm_mul, hxy]
      have hy_eq : ‖y‖ = ‖(p : ℂ_[p])‖ / ‖x‖ := (eq_div_iff hx_pos.ne').mpr (by linarith)
      rw [hy_eq]
      calc ‖(p : ℂ_[p])‖ / ‖x‖
          ≤ ‖(p : ℂ_[p])‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hx_ge
        _ = ‖(p : ℂ_[p])‖ := div_one _
        _ < 1 := norm_p_lt_one p
        _ ≤ ‖x‖ := hx_ge
    have hdom : ‖x + y‖ = ‖x‖ := by
      rw [add_comm]
      exact RootValues.dominant hy_lt
    rw [hs] at hdom
    linarith
  exact ⟨α, β, hsum, hprod, hα_ne, hβ_ne,
    hnorm_lt hsum hprod, hnorm_lt (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hprod)⟩

/-- Positive-slope replacement for `SignedReciprocity.recover` over `O p`: holds for **every**
`a : O p` with `‖inc p a‖ < 1` (arbitrary fractional positive slope `0 < v_p(a) ≤ ∞`). -/
lemma recover_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1)
    (u : ℕ → O p × O p) (hu : ∀ n, u (n + 1) = base (p : O p) a (u n))
    (hd : ∀ n, Both ((p : O p) ^ n) (u n)) : u 0 = 0 := by
  obtain ⟨α, β, hsum, hprod, hα_ne, hβ_ne, hα_lt, hβ_lt⟩ := exists_frobenius_roots_lt_one ha_lt
  let x : ℕ → ℂ_[p] := fun n ↦ inc p (u n).1
  let y : ℕ → ℂ_[p] := fun n ↦ inc p (u n).2
  have hstep : ∀ n, x (n + 1) = inc p a * x n - (p : ℂ_[p]) * y n ∧ y (n + 1) = x n := by
    intro n
    have h1 := congrArg (fun q : O p × O p ↦ inc p q.1) (hu n)
    have h2 := congrArg (fun q : O p × O p ↦ inc p q.2) (hu n)
    dsimp [x, y] at h1 h2 ⊢
    rw [h1, h2]
    simp [base]
  have hbound : ∀ n, ‖x n‖ ≤ (‖α‖ * ‖β‖) ^ n ∧ ‖y n‖ ≤ (‖α‖ * ‖β‖) ^ n := by
    intro n
    have hp_ab : ‖(p : ℂ_[p])‖ = ‖α‖ * ‖β‖ := by rw [← hprod, norm_mul]
    obtain ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := hd n
    have hx1 : x n = (p : ℂ_[p]) ^ n * inc p z1 := by
      dsimp [x]; rw [hz1, map_mul, map_pow, map_natCast]
    have hy1 : y n = (p : ℂ_[p]) ^ n * inc p z2 := by
      dsimp [y]; rw [hz2, map_mul, map_pow, map_natCast]
    constructor
    · rw [hx1, norm_mul, norm_pow, hp_ab]
      exact mul_le_of_le_one_right (by positivity) (inc_bound z1)
    · rw [hy1, norm_mul, norm_pow, hp_ab]
      exact mul_le_of_le_one_right (by positivity) (inc_bound z2)
  let w : ℕ → ℂ_[p] := fun n ↦ x n - β * y n
  have hw_pow : ∀ n, w n = α ^ n * w 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        dsimp [w]
        rw [(hstep n).1, (hstep n).2, ← hsum, ← hprod]
        calc (α + β) * x n - α * β * y n - β * x n
            = α * w n := by dsimp [w]; ring
          _ = α * (α ^ n * w 0) := by rw [ih]
          _ = α ^ (n + 1) * w 0 := by rw [pow_succ']; ring
  have hw0 : w 0 = 0 := by
    rw [← norm_le_zero_iff]
    apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg β) hβ_lt)
    intro n
    have hαn_pos : 0 < ‖α‖ ^ n := pow_pos (norm_pos_iff.mpr hα_ne) n
    apply le_of_mul_le_mul_left _ hαn_pos
    calc ‖α‖ ^ n * ‖w 0‖
        = ‖α ^ n * w 0‖ := by rw [norm_mul, norm_pow]
      _ = ‖w n‖ := by rw [← hw_pow n]
      _ ≤ max ‖x n‖ ‖β * y n‖ := by
          dsimp [w]; rw [sub_eq_add_neg]
          simpa using IsUltrametricDist.norm_add_le_max (x n) (-(β * y n))
      _ ≤ (‖α‖ * ‖β‖) ^ n := by
          refine max_le (hbound n).1 ?_
          rw [norm_mul]
          calc ‖β‖ * ‖y n‖ ≤ 1 * (‖α‖ * ‖β‖) ^ n :=
                mul_le_mul hβ_lt.le (hbound n).2 (norm_nonneg _) zero_le_one
            _ = (‖α‖ * ‖β‖) ^ n := one_mul _
      _ = ‖α‖ ^ n * ‖β‖ ^ n := mul_pow _ _ _
  have hxy : ∀ n, x n = β * y n := fun n ↦ sub_eq_zero.mp
    (by rw [show x n - β * y n = w n from rfl, hw_pow n, hw0, mul_zero])
  have hy_pow : ∀ n, y n = β ^ n * y 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [(hstep n).2, hxy n, ih, pow_succ']; ring
  have hy0 : y 0 = 0 := by
    rw [← norm_le_zero_iff]
    apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt)
    intro n
    have hβn_pos : 0 < ‖β‖ ^ n := pow_pos (norm_pos_iff.mpr hβ_ne) n
    apply le_of_mul_le_mul_left _ hβn_pos
    calc ‖β‖ ^ n * ‖y 0‖
        = ‖β ^ n * y 0‖ := by rw [norm_mul, norm_pow]
      _ = ‖y n‖ := by rw [← hy_pow n]
      _ ≤ (‖α‖ * ‖β‖) ^ n := (hbound n).2
      _ = ‖β‖ ^ n * ‖α‖ ^ n := by rw [mul_pow, mul_comm]
  have hx0 : x 0 = 0 := by rw [hxy 0, hy0, mul_zero]
  exact Prod.ext (inc_inj p (by simpa [x] using hx0)) (inc_inj p (by simpa [y] using hy0))

lemma charZero_O (p : ℕ) [Fact p.Prime] : CharZero (O p) :=
  ⟨fun m n hm ↦ Nat.cast_injective (R := ℂ_[p]) (by simpa using congrArg (inc p) hm)⟩

lemma system_jet_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1)
    {u : (O p)⟦X⟧} {w : (O p)⟦X⟧ × (O p)⟦X⟧}
    (h : System p a u w) (hb : vals w ≠ 0) :
    constantCoeff u = 1 ∧ jet (p : O p) a (coeff 1 u) 1 w = 0 := by
  have hz := recover_of_norm_lt_one ha_lt
    (fun n ↦ (1 - constantCoeff u) • vals (walk p a w n))
    (by
      intro n
      rw [walk_zero]
      apply Prod.ext
      · simp [base]; ring
      · simp [base])
    (fun _ ↦ both_low h)
  rw [walk] at hz
  have hu := (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hb)).symm
  refine ⟨hu, ?_⟩
  have hj := recover_of_norm_lt_one ha_lt
    (fun n ↦ jet (p : O p) a (coeff 1 u) ((p : O p) ^ n) (walk p a w n))
    (jet_step p a (coeff 1 u) w) (fun _ ↦ jet_div h hu)
  rwa [pow_zero, walk] at hj

theorem both_signed_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1) (ha0 : a ≠ 0)
    {u f g : (O p)⟦X⟧} (h : System p a u (f, g)) (hn : f ≠ 0 ∨ g ≠ 0) :
    f ≠ 0 ∧ g ≠ 0 := by
  have _ : CharZero (O p) := charZero_O p
  have hp : (p : O p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨r, b, c, rfl, rfl, hv, hs⟩ := strip hp h hn
  have hh := starts hp ha0 (by norm_num) hv (system_jet_of_norm_lt_one ha_lt hs hv).2
  have hb := ne_zero_of_coeff_zero_or_one_ne_zero hh.1
  have hc := ne_zero_of_coeff_zero_or_one_ne_zero hh.2
  have hx := pow_ne_zero r (PowerSeries.X_ne_zero (R := O p))
  exact ⟨mul_ne_zero hx hb, mul_ne_zero hx hc⟩

theorem homogeneous_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1) {V : Pair p}
    (h : ∀ m, ∀ z : ℂ_[p], ∀ hz : IsPrimitiveRoot z (p ^ (m + 1)),
      evaluateO z (root_small hz.pow_eq_one) (BoundedKernel.row p a V (m + 1)) = 0) :
    V = 0 := by
  have _ : CharZero (O p) := charZero_O p
  have hR : Reflection p a 0 V := by
    intro m z hz
    rw [zero_mul, sub_zero]
    exact h m z hz
  have hS := reflect_system hR
  obtain ⟨f, g⟩ := V
  by_contra hw
  have hn : f ≠ 0 ∨ g ≠ 0 := by
    by_contra! e
    exact hw (Prod.ext e.1 e.2)
  have hp : (p : O p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨r, b, c, _, _, hv, hs⟩ := strip hp hS hn
  have he := (system_jet_of_norm_lt_one ha_lt hs hv).1
  simp at he

theorem injection_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1) {V U : Pair p}
    (h : ∀ m, ∀ z : ℂ_[p], ∀ hz : IsPrimitiveRoot z (p ^ (m + 1)),
      evaluateO z (root_small hz.pow_eq_one) (BoundedKernel.row p a V (m + 1)) =
      evaluateO z (root_small hz.pow_eq_one) (BoundedKernel.row p a U (m + 1))) : V = U := by
  apply sub_eq_zero.mp
  apply homogeneous_of_norm_lt_one ha_lt
  intro m z hz
  rw [BoundedKernel.row_sub, map_sub, h m z hz, sub_self]

theorem nonzero_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1) (ha0 : a ≠ 0)
    {u : (O p)⟦X⟧} {V : Pair p} (h : Reflection p a u V)
    (hn : ∀ j, ∃ k, BoundedKernel.row p a V (j + 2 * k) ≠ 0) :
    V.1 ≠ 0 ∧ V.2 ≠ 0 := by
  obtain ⟨f, g⟩ := V
  have hv : f ≠ 0 ∨ g ≠ 0 := by
    obtain ⟨k, hk⟩ := hn 0
    by_contra! hz
    apply hk
    rw [hz.1, hz.2]
    have ht (i : ℕ) : walk p a (0, 0) i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => simp [walk, ih]
    simp only [BoundedKernel.row, ht, Prod.snd_zero, neg_zero]
  exact both_signed_of_norm_lt_one ha_lt ha0 (reflect_system h) hv

open SignedReciprocity.Cubic in
lemma ell_O_ne_zero {a : O p} (ha_lt : ‖inc p a‖ < 1) :
    ell (p : O p) a ≠ 0 := by
  intro h0
  have hC : inc p (ell (p : O p) a) = 0 := by rw [h0, map_zero]
  have hp_lt : ‖(p : ℂ_[p])‖ < 1 := norm_p_lt_one p
  let q : ℂ_[p] := p
  let a' : ℂ_[p] := inc p a
  have hexp : inc p (ell (p : O p) a) =
      (1 + (q ^ 2 + q)) * (1 + (2 * q ^ 3 + q ^ 6 - a' ^ 2 * q ^ 2)) := by
    simp only [ell, map_mul, map_add, map_sub, map_pow, map_one, map_natCast]
    dsimp [q, a']
    ring
  rw [hexp] at hC
  have h1_lt : ‖q ^ 2 + q‖ < ‖(1 : ℂ_[p])‖ := by
    rw [norm_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hp_lt)
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hp_lt (by decide)
  have hf1_ne : 1 + (q ^ 2 + q) ≠ 0 := by
    intro hz
    have hnorm := RootValues.dominant h1_lt
    rw [add_comm, hz, norm_zero, norm_one] at hnorm
    exact zero_ne_one hnorm
  have h2_lt : ‖2 * q ^ 3 + q ^ 6 - a' ^ 2 * q ^ 2‖ < ‖(1 : ℂ_[p])‖ := by
    rw [norm_one, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul, norm_pow]
        have h2_le : ‖(2 : ℂ_[p])‖ ≤ 1 := norm_natCast_le_one_ultra (K := ℂ_[p]) 2
        calc ‖(2 : ℂ_[p])‖ * ‖q‖ ^ 3 ≤ 1 * ‖q‖ ^ 3 :=
              mul_le_mul_of_nonneg_right h2_le (by positivity)
          _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (norm_nonneg q) hp_lt (by decide)
      · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hp_lt (by decide)
    · rw [norm_neg, norm_mul, norm_pow, norm_pow]
      have ha2 : ‖a'‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg a') ha_lt.le
      calc ‖a'‖ ^ 2 * ‖q‖ ^ 2 ≤ 1 * ‖q‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ha2 (by positivity)
        _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (norm_nonneg q) hp_lt (by decide)
  have hf2_ne : 1 + (2 * q ^ 3 + q ^ 6 - a' ^ 2 * q ^ 2) ≠ 0 := by
    intro hz
    have hnorm := RootValues.dominant h2_lt
    rw [add_comm, hz, norm_zero, norm_one] at hnorm
    exact zero_ne_one hnorm
  exact mul_ne_zero hf1_ne hf2_ne hC

open SignedReciprocity.Cubic in
lemma defect_O_ne_zero {a : O p} (ha_lt : ‖inc p a‖ < 1) :
    defect (p : O p) a ≠ 0 := by
  intro h0
  have hC : inc p (defect (p : O p) a) = 0 := by rw [h0, map_zero]
  have hp : p.Prime := Fact.out
  have hp_lt : ‖(p : ℂ_[p])‖ < 1 := norm_p_lt_one p
  have hval : inc p (defect (p : O p) a) = defect (p : ℂ_[p]) (inc p a) := by
    simp [defect, l, m, map_ofNat]
  rw [hval] at hC
  by_cases hp2 : p = 2
  · subst hp2
    let a' : ℂ_[2] := inc 2 a
    have hC2 : defect (2 : ℂ_[2]) a' = 0 := by simpa [a'] using hC
    have hid : defect (2 : ℂ_[2]) a' =
        (2 : ℂ_[2]) * ((-1 : ℂ_[2]) + ((2 : ℂ_[2]) * (-940 + 969 * a' ^ 2 - 28 * a' ^ 4))) := by
      unfold defect l m; ring
    rw [hid] at hC2
    have h2_ne : (2 : ℂ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    have hunit0 : (-1 : ℂ_[2]) + ((2 : ℂ_[2]) * (-940 + 969 * a' ^ 2 - 28 * a' ^ 4)) = 0 :=
      (mul_eq_zero.mp hC2).resolve_left h2_ne
    have ha'_lt : ‖a'‖ < 1 := ha_lt
    have hrem_le : ‖(-940 : ℂ_[2]) + 969 * a' ^ 2 - 28 * a' ^ 4‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · exact norm_intCast_le_one_ultra (K := ℂ_[2]) (-940)
        · rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (by positivity)
            (norm_natCast_le_one_ultra (K := ℂ_[2]) 969)).trans
            (pow_le_one₀ (norm_nonneg a') ha'_lt.le)
      · rw [norm_neg, norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity)
          (norm_natCast_le_one_ultra (K := ℂ_[2]) 28)).trans
          (pow_le_one₀ (norm_nonneg a') ha'_lt.le)
    have hlt : ‖(2 : ℂ_[2]) * (-940 + 969 * a' ^ 2 - 28 * a' ^ 4)‖ < ‖(-1 : ℂ_[2])‖ := by
      rw [norm_neg, norm_one, norm_mul]
      calc ‖(2 : ℂ_[2])‖ * ‖(-940 : ℂ_[2]) + 969 * a' ^ 2 - 28 * a' ^ 4‖
          ≤ ‖(2 : ℂ_[2])‖ * 1 := mul_le_mul_of_nonneg_left hrem_le (norm_nonneg _)
        _ < 1 := by rw [mul_one]; simpa using hp_lt
    have hdom := RootValues.dominant hlt
    rw [add_comm, hunit0, norm_zero, norm_neg, norm_one] at hdom
    exact zero_ne_one hdom
  · have hp_odd : ¬ 2 ∣ p := fun hd ↦
      hp2 (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
    have h2_norm_one : ‖(2 : ℂ_[p])‖ = 1 := by
      apply le_antisymm (norm_natCast_le_one_ultra (K := ℂ_[p]) 2)
      have hnot_even : ¬ Even p := by rwa [even_iff_two_dvd]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 2 * k + 1 := Nat.not_even_iff_odd.mp hnot_even
      have h1 : (1 : ℂ_[p]) = (p : ℂ_[p]) - (2 : ℂ_[p]) * (k : ℂ_[p]) := by
        have hp_eq : (p : ℂ_[p]) = 2 * (k : ℂ_[p]) + 1 := by exact_mod_cast hk
        linear_combination -hp_eq
      have hle : (1 : ℝ) ≤ max ‖(p : ℂ_[p])‖ (‖(2 : ℂ_[p])‖ * ‖(k : ℂ_[p])‖) := by
        calc (1 : ℝ) = ‖(1 : ℂ_[p])‖ := norm_one.symm
          _ = ‖(p : ℂ_[p]) + -((2 : ℂ_[p]) * (k : ℂ_[p]))‖ := by rw [h1, sub_eq_add_neg]
          _ ≤ max ‖(p : ℂ_[p])‖ ‖-((2 : ℂ_[p]) * (k : ℂ_[p]))‖ :=
              IsUltrametricDist.norm_add_le_max _ _
          _ = max ‖(p : ℂ_[p])‖ (‖(2 : ℂ_[p])‖ * ‖(k : ℂ_[p])‖) := by rw [norm_neg, norm_mul]
      rcases max_choice ‖(p : ℂ_[p])‖ (‖(2 : ℂ_[p])‖ * ‖(k : ℂ_[p])‖) with hm | hm
      · rw [hm] at hle; linarith
      · rw [hm] at hle
        calc (1 : ℝ) ≤ ‖(2 : ℂ_[p])‖ * ‖(k : ℂ_[p])‖ := hle
          _ ≤ ‖(2 : ℂ_[p])‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_natCast_le_one_ultra (K := ℂ_[p]) k) (norm_nonneg _)
          _ = ‖(2 : ℂ_[p])‖ := mul_one _
    let qO : O p := (p : O p)
    let l1O : O p := a ^ 2 * (qO ^ 3 + qO ^ 2 + qO) - qO ^ 5 + qO ^ 4 - 3 * qO ^ 3 - qO - 1
    let m1O : O p :=
      a ^ 2 * (qO ^ 4 + qO ^ 3 + qO ^ 2) - qO ^ 6 + qO ^ 5 - 2 * qO ^ 4 + qO ^ 3 - qO ^ 2 + 2 * qO - 2
    let PO : O p :=
      a ^ 2 * (l qO a) ^ 2 - qO * l qO a * m qO a + (m qO a) ^ 2 +
        (1 - a ^ 2) * (-m1O + 2 * l1O + qO * l1O * m1O)
    have hdef_O : defect qO a = (-2 : O p) + (2 * a ^ 2 + qO * PO) := by
      have hl_O : l qO a = -1 + qO * l1O := by unfold l l1O; ring
      have hm_O : m qO a = 2 + qO * m1O := by unfold m m1O; ring
      dsimp [PO]; unfold defect; rw [hl_O, hm_O]; ring
    have hdef_C := congrArg (inc p) hdef_O
    have hinc_def : inc p (defect qO a) = defect (p : ℂ_[p]) (inc p a) := by
      simp [defect, l, m, qO, map_ofNat]
    rw [hinc_def] at hdef_C
    simp only [map_add, map_neg, map_ofNat, map_mul, map_pow, map_natCast, qO] at hdef_C
    rw [hdef_C] at hC
    have hlt : ‖(2 : ℂ_[p]) * (inc p a) ^ 2 + (p : ℂ_[p]) * inc p PO‖ < ‖(-2 : ℂ_[p])‖ := by
      rw [norm_neg, h2_norm_one]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul, h2_norm_one, one_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) ha_lt (by decide)
      · rw [norm_mul]
        calc ‖(p : ℂ_[p])‖ * ‖inc p PO‖
            ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (inc_bound PO) (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact hp_lt
    have hdom := RootValues.dominant hlt
    rw [add_comm, hC, norm_zero, norm_neg, h2_norm_one] at hdom
    exact zero_ne_one hdom

open SignedReciprocity.Cubic in
lemma clear_proj_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1)
    (f : J (O p) → O p) (hf : ∀ x : J (O p), ∀ d : O p, con d ∣ x → d ∣ f x)
    (u : ℕ → J (O p) × J (O p))
    (hu : ∀ n, proj f (u (n + 1)) = base (p : O p) a (proj f (u n)))
    (hd : ∀ n, Both (con ((p : O p) ^ n)) (u n)) (n : ℕ) :
    f (u n).1 = 0 ∧ f (u n).2 = 0 := by
  have he : ∀ k, proj f (u k) = 0 := by
    intro k
    induction k with
    | zero =>
        exact recover_of_norm_lt_one ha_lt (fun i ↦ proj f (u i)) hu
          (fun i ↦ ⟨hf _ _ (hd i).1, hf _ _ (hd i).2⟩)
    | succ k ih => simp [hu, ih, base]
  exact ⟨congrArg Prod.fst (he n), congrArg Prod.snd (he n)⟩

open SignedReciprocity.Cubic in
lemma recover_four_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1)
    (u : ℕ → J (O p) × J (O p))
    (hu : ∀ n, u (n + 1) = base (Cubic.factor (p : O p) ((p : O p) ^ n)) (con a) (u n))
    (hd : ∀ n, Both (con ((p : O p) ^ n)) (u n)) : u 0 = 0 := by
  have hb := clear_proj_of_norm_lt_one ha_lt J.b (fun x q h ↦ (con_dvd q x h).1) u (by
    intro n; rw [hu]
    simp only [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, Cubic.factor]) hd
  have hd' := clear_proj_of_norm_lt_one ha_lt J.d (fun x q h ↦ (con_dvd q x h).2.1) u (by
    intro n; rw [hu]
    simp [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, Cubic.factor, (hb n).2]) hd
  have he := clear_proj_of_norm_lt_one ha_lt J.e (fun x q h ↦ (con_dvd q x h).2.2.1) u (by
    intro n; rw [hu]
    simp [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, Cubic.factor, (hb n).2, (hd' n).2]) hd
  have hh := clear_proj_of_norm_lt_one ha_lt J.h (fun x q h ↦ (con_dvd q x h).2.2.2) u (by
    intro n; rw [hu]
    simp [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, Cubic.factor, (hb n).2, (hd' n).2,
      (he n).2]) hd
  exact Prod.ext (J.ext (hb 0).1 (hd' 0).1 (he 0).1 (hh 0).1)
    (J.ext (hb 0).2 (hd' 0).2 (he 0).2 (hh 0).2)

open SignedReciprocity.Cubic in
lemma transfer_wedge_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1)
    {u : (O p)⟦X⟧} {w : (O p)⟦X⟧ × (O p)⟦X⟧}
    (hw : System p a u w) (hv : vals w ≠ 0) (x y : O p)
    (h : X ^ 4 ∣ C x * w.2 - C y * w.1) :
    obstruction (p : O p) a x y = 0 := by
  let vec n := mix (p : O p) a ((p : O p) ^ n) (left p a w n) (right p a u w n)
  have hm0 := recover_four_of_norm_lt_one ha_lt vec (by
    intro n; simp only [vec, pow_succ, left_step, right_step, mix_step])
    (fun n ↦ mix_dvd _ _ _ _ _ (match_dvd (show Match p a u w w from hw) n))
  have hm : mix (p : O p) a 1 (take w.1, take w.2) (take (u * rev w.1), take (u * rev w.2)) = 0 := by
    simpa only [vec, pow_zero, left, right, walk] using hm0
  have hr := take_four h
  rw [map_sub, map_mul, map_mul, take_C, take_C] at hr
  have hh : X ^ 4 ∣ rev (C x * w.2 - C y * w.1) := by
    apply dvd_trans _ (map_dvd rev h)
    rw [map_pow, revX, mul_pow]
    exact dvd_mul_right _ _
  have hs := take_four (dvd_mul_of_dvd_right hh u)
  rw [map_sub, map_mul rev, map_mul rev, revC, revC, mul_sub,
    mul_left_comm u, mul_left_comm u, map_sub, map_mul take (C x), map_mul take (C y),
    take_C, take_C] at hs
  have ho := wedge_id (con x) (con y) (con (scale (p : O p) a))
    (take w.1) (take w.2) (take (u * rev w.1)) (take (u * rev w.2))
    (v11 (p : O p) a 1) (v12 (p : O p) a 1) (v21 (p : O p) a 1) (v22 (p : O p) a 1)
    (congrArg Prod.fst hm) (congrArg Prod.snd hm) hr hs
  have hu := (system_jet_of_norm_lt_one ha_lt hw hv).1
  by_cases hb : constantCoeff w.1 = 0
  · refine J.cancel ?_ ho.2
    change constantCoeff (u * rev w.2) ≠ 0
    rw [map_mul, hu, one_mul, (rev_low _).1]
    exact fun he ↦ hv (Prod.ext hb he)
  · refine J.cancel ?_ ho.1
    change constantCoeff (u * rev w.1) ≠ 0
    rwa [map_mul, hu, one_mul, (rev_low _).1]

open SignedReciprocity.Cubic in
/-- 4-jet `RankTwo` `ℂ_[p]`-linear independence over `O p` for **all** positive slopes
`0 < ‖inc p a‖ < 1`. -/
theorem four_of_norm_lt_one {a : O p} (ha_lt : ‖inc p a‖ < 1) (ha' : a ≠ 0)
    {u : (O p)⟦X⟧} {w : Pair p}
    (h : System p a u w) (hn : w.1 ≠ 0 ∨ w.2 ≠ 0) : ∃ r, RankTwo w r := by
  have _ : CharZero (O p) := charZero_O p
  obtain ⟨f, g⟩ := w
  have hp_prime : p.Prime := Fact.out
  have hp : (p : O p) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hp2_1 : (p : O p) ^ 2 - 1 ≠ 0 := by
    intro h0
    have h1 : (p : O p) ^ 2 = 1 := sub_eq_zero.mp h0
    have hnat : p ^ 2 = 1 := by exact_mod_cast h1
    have := hp_prime.two_le
    nlinarith
  have hell : ell (p : O p) a ≠ 0 := ell_O_ne_zero ha_lt
  have hdef : defect (p : O p) a ≠ 0 := defect_O_ne_zero ha_lt
  obtain ⟨r, b, c, rfl, rfl, hv, hs⟩ := strip hp h hn
  have hsep_rank : ∃ j : ℕ, j ≤ 3 ∧
      constantCoeff b * coeff j c ≠ constantCoeff c * coeff j b := by
    by_contra! hh
    apply hv
    have he : X ^ 4 ∣ C (constantCoeff b) * c - C (constantCoeff c) * b := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [map_sub, coeff_C_mul, coeff_C_mul, hh i (by omega), sub_self]
    have hobs := transfer_wedge_of_norm_lt_one ha_lt hs hv (constantCoeff b) (constantCoeff c) he
    have h₁ := congrArg J.d hobs
    rw [obstruction_one] at h₁
    have hfirst : Cubic.first (p : O p) a (constantCoeff b) (constantCoeff c) = 0 :=
      (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero (by norm_num) hell)
    have hy0 : constantCoeff c = 0 := by
      by_contra hy
      have h₃ := congrArg J.h hobs
      rw [obstruction_three, hfirst, mul_zero, zero_add] at h₃
      have hlast : last (p : O p) a (constantCoeff b) (constantCoeff c) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (by norm_num))).resolve_left
          (mul_ne_zero (mul_ne_zero hp hp2_1) hy)
      have hk := first_last (p : O p) a (constantCoeff b) (constantCoeff c)
      rw [hfirst, hlast, mul_zero, mul_zero, zero_sub, neg_eq_zero] at hk
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha' hp) (pow_ne_zero 2 hy)) hdef hk
    have hx0 : constantCoeff b = 0 := by
      rw [hy0] at hfirst
      have hx2 : a * constantCoeff b ^ 2 = 0 := by simpa [Cubic.first] using hfirst
      have hsq0 : constantCoeff b * constantCoeff b = 0 := by
        rw [← sq]
        exact (mul_eq_zero.mp hx2).resolve_left ha'
      exact mul_self_eq_zero.mp hsq0
    exact Prod.ext hx0 hy0
  obtain ⟨j, hj, he⟩ := hsep_rank
  refine ⟨r, j, hj, ?_⟩
  have hc (x : (O p)⟦X⟧) : coeff r (X ^ r * x) = constantCoeff x := by
    simpa using coeff_X_pow_mul x r 0
  dsimp only
  rw [add_comm r j, hc, hc, coeff_X_pow_mul, coeff_X_pow_mul]
  exact he

end PositiveSlopeRecoveryAndCubic

/-! ## Section 2: Compact Algebraic-Integer Subring in `ℂ_[p]` and Denominator-Cleared Period Lifting -/

namespace CompactAlgebraicIntegerLift

variable {p : ℕ} [Fact p.Prime]

lemma isometry_includeZ (p : ℕ) [Fact p.Prime] : Isometry (includeZ p) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact PadicComplex.norm_extends' p ((x - y : ℤ_[p]) : ℚ_[p])

lemma continuous_includeZ (p : ℕ) [Fact p.Prime] : Continuous (includeZ p) :=
  (isometry_includeZ p).continuous

private lemma monic_natDegree_pos_of_eval₂_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {P : Polynomial ℤ} (hP_monic : P.Monic) {x : R}
    (hP_eval : Polynomial.eval₂ (algebraMap ℤ R) x P = 0) :
    0 < P.natDegree := by
  by_contra! hd0
  have hd_eq : P.natDegree = 0 := Nat.eq_zero_of_le_zero hd0
  have hP_C : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd_eq
  have hc0 : P.coeff 0 = 1 := by rw [← hd_eq]; exact hP_monic.coeff_natDegree
  rw [hP_C, hc0, map_one, Polynomial.eval₂_one] at hP_eval
  exact one_ne_zero hP_eval

/-- Every algebraic integer `x ∈ ℂ` (`IsIntegral ℤ x`) maps into the valuation subring `O p`
under any ring embedding `ι : ℂ →+* ℂ_[p]`. -/
lemma norm_le_one_of_isIntegral_int {x : ℂ} (hx : IsIntegral ℤ x) (ι : ℂ →+* ℂ_[p]) :
    ‖ι x‖ ≤ 1 := by
  obtain ⟨P, hP_monic, hP_eval⟩ := hx
  by_contra! hgt
  let d := P.natDegree
  let y := ι x
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hgt
  have hd_pos : 0 < d := monic_natDegree_pos_of_eval₂_eq_zero hP_monic hP_eval
  have hy_eq : y ^ d = -∑ k ∈ Finset.range d, (P.coeff k : ℂ_[p]) * y ^ k := by
    have hmap := congrArg ι hP_eval
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ] at hmap
    have hlead : ι ((algebraMap ℤ ℂ) (P.coeff d) * x ^ d) = y ^ d := by
      have hcd : P.coeff d = 1 := hP_monic.coeff_natDegree
      simp [hcd, y]
    rw [hlead] at hmap
    have hsum_cast :
        (∑ k ∈ Finset.range d, ι ((algebraMap ℤ ℂ) (P.coeff k) * x ^ k)) =
          ∑ k ∈ Finset.range d, (P.coeff k : ℂ_[p]) * y ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ by simp [y]
    rw [hsum_cast] at hmap
    linear_combination hmap
  have hpow_bound : ‖y ^ d‖ ≤ ‖y‖ ^ (d - 1) := by
    rw [hy_eq, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [norm_mul, norm_pow]
    calc ‖(P.coeff k : ℂ_[p])‖ * ‖y‖ ^ k
        ≤ 1 * ‖y‖ ^ (d - 1) :=
          mul_le_mul (norm_intCast_le_one_ultra (K := ℂ_[p]) _)
            (pow_le_pow_right₀ hgt.le (by omega)) (by positivity) zero_le_one
      _ = ‖y‖ ^ (d - 1) := one_mul _
  rw [norm_pow] at hpow_bound
  have hstrict : ‖y‖ ^ (d - 1) < ‖y‖ ^ d :=
    pow_lt_pow_right₀ hgt (Nat.sub_lt hd_pos Nat.one_pos)
  exact not_lt_of_ge hpow_bound hstrict

/-- Compact subring of `ℂ_[p]` spanned over `ℤ_[p]` by `{1, ι a_p, ..., (ι a_p)^{d-1}}` for an
algebraic integer `a_p : ℂ` (`IsIntegral ℤ a_p`). -/
theorem exists_compact_subring_containing_adjoin
    {a_p : ℂ} (ha_int : IsIntegral ℤ a_p) (ι : ℂ →+* ℂ_[p]) :
    ∃ R_sub : Subring ℂ_[p],
      IsCompact (R_sub : Set ℂ_[p]) ∧
      (∀ z ∈ R_sub, ‖z‖ ≤ 1) ∧
      (∀ w ∈ Algebra.adjoin ℤ ({a_p} : Set ℂ), ι w ∈ R_sub) := by
  obtain ⟨P, hP_monic, hP_eval⟩ := ha_int
  let d := P.natDegree
  have hd_pos : 0 < d := monic_natDegree_pos_of_eval₂_eq_zero hP_monic hP_eval
  let y : ℂ_[p] := ι a_p
  have hy_le : ‖y‖ ≤ 1 := norm_le_one_of_isIntegral_int ⟨P, hP_monic, hP_eval⟩ ι
  let Φ : (Fin d → ℤ_[p]) → ℂ_[p] := fun u ↦ ∑ i : Fin d, includeZ p (u i) * y ^ i.1
  have hΦ_cont : Continuous Φ := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((continuous_includeZ p).comp (continuous_apply i)).mul continuous_const
  let S_set : Set ℂ_[p] := Set.range Φ
  have hS_compact : IsCompact S_set := isCompact_range hΦ_cont
  have hS_norm : ∀ z ∈ S_set, ‖z‖ ≤ 1 := by
    rintro _ ⟨u, rfl⟩
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (norm_include (u i))).trans
      (pow_le_one₀ (norm_nonneg y) hy_le)
  have h0_mem : (0 : ℂ_[p]) ∈ S_set := ⟨0, by simp [Φ]⟩
  have hadd_mem : ∀ {z₁ z₂}, z₁ ∈ S_set → z₂ ∈ S_set → z₁ + z₂ ∈ S_set := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨u + v, ?_⟩
    dsimp [Φ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [add_mul]
  have hneg_mem : ∀ {z}, z ∈ S_set → -z ∈ S_set := by
    rintro _ ⟨u, rfl⟩
    refine ⟨-u, ?_⟩
    dsimp [Φ]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hsmul_Z : ∀ (c : ℤ_[p]) {z}, z ∈ S_set → includeZ p c * z ∈ S_set := by
    rintro c _ ⟨u, rfl⟩
    refine ⟨fun i ↦ c * u i, ?_⟩
    dsimp [Φ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
  have hsum_mem : ∀ {ι_idx : Type} (s : Finset ι_idx) (g : ι_idx → ℂ_[p]),
      (∀ i ∈ s, g i ∈ S_set) → (∑ i ∈ s, g i) ∈ S_set := by
    classical
    intro ι_idx s g hg
    induction s using Finset.induction_on with
    | empty => simpa using h0_mem
    | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd_mem (hg a (Finset.mem_insert_self a t))
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hbasis_mem : ∀ (k : ℕ) (hk : k < d), y ^ k ∈ S_set := by
    intro k hk
    classical
    refine ⟨fun i ↦ if i.1 = k then 1 else 0, ?_⟩
    dsimp [Φ]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : b.1 ≠ k := fun he ↦ hb (Fin.ext he)
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have h1_mem : (1 : ℂ_[p]) ∈ S_set := by
    simpa using hbasis_mem 0 hd_pos
  have hyd_mem : y ^ d ∈ S_set := by
    have hmap := congrArg ι hP_eval
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ] at hmap
    have hlead : ι ((algebraMap ℤ ℂ) (P.coeff d) * a_p ^ d) = y ^ d := by
      rw [hP_monic.coeff_natDegree]; simp [y]
    rw [hlead] at hmap
    have hy_eq : y ^ d = ∑ k ∈ Finset.range d, includeZ p (-(P.coeff k : ℤ_[p])) * y ^ k := by
      have hcast :
          (∑ k ∈ Finset.range d, ι ((algebraMap ℤ ℂ) (P.coeff k) * a_p ^ k)) =
            ∑ k ∈ Finset.range d, includeZ p (P.coeff k : ℤ_[p]) * y ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ by simp [y]
      rw [hcast] at hmap
      have hneg_sum :
          (∑ k ∈ Finset.range d, includeZ p (-(P.coeff k : ℤ_[p])) * y ^ k) =
            -(∑ k ∈ Finset.range d, includeZ p (P.coeff k : ℤ_[p]) * y ^ k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hneg_sum]
      linear_combination hmap
    rw [hy_eq]
    refine hsum_mem (Finset.range d) _ fun k hk ↦ ?_
    exact hsmul_Z _ (hbasis_mem k (Finset.mem_range.mp hk))
  have hmul_y : ∀ {z}, z ∈ S_set → y * z ∈ S_set := by
    rintro _ ⟨u, rfl⟩
    dsimp [Φ]
    rw [Finset.mul_sum]
    refine hsum_mem (Finset.univ : Finset (Fin d)) _ fun i _ ↦ ?_
    rw [mul_left_comm, ← pow_succ']
    refine hsmul_Z (u i) ?_
    by_cases hlt : i.1 + 1 < d
    · exact hbasis_mem (i.1 + 1) hlt
    · have heq : i.1 + 1 = d := by omega
      rw [heq]; exact hyd_mem
  have hmul_ypow : ∀ (m : ℕ) {z}, z ∈ S_set → y ^ m * z ∈ S_set := by
    intro m
    induction m with
    | zero => intro z hz; simpa using hz
    | succ m ih =>
        intro z hz
        rw [pow_succ', mul_assoc]
        exact hmul_y (ih hz)
  have hmul_mem : ∀ {z₁ z₂}, z₁ ∈ S_set → z₂ ∈ S_set → z₁ * z₂ ∈ S_set := by
    rintro _ z₂ ⟨u, rfl⟩ hz₂
    dsimp [Φ]
    rw [Finset.sum_mul]
    refine hsum_mem (Finset.univ : Finset (Fin d)) _ fun i _ ↦ ?_
    rw [mul_assoc]
    exact hsmul_Z (u i) (hmul_ypow i.1 hz₂)
  let R_sub : Subring ℂ_[p] :=
    { carrier := S_set
      mul_mem' := hmul_mem
      one_mem' := h1_mem
      add_mem' := hadd_mem
      zero_mem' := h0_mem
      neg_mem' := hneg_mem }
  refine ⟨R_sub, hS_compact, hS_norm, ?_⟩
  intro w hw
  refine Algebra.adjoin_induction (hx := hw) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change y ∈ S_set
    simpa using hmul_y h1_mem
  · intro r
    change ι (algebraMap ℤ ℂ r) ∈ S_set
    have hr : ι (algebraMap ℤ ℂ r) = includeZ p (r : ℤ_[p]) * 1 := by simp
    rw [hr]
    exact hsmul_Z (r : ℤ_[p]) h1_mem
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [map_add]; exact R_sub.add_mem hx₁ hx₂
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [map_mul]; exact R_sub.mul_mem hx₁ hx₂

/-- Clearing rational denominators in `ℚ(a_p)` into `ℤ[a_p]` when `IsIntegral ℤ a_p`. -/
lemma exists_pos_nat_mul_mem_adjoin_int {a_p : ℂ} (ha_int : IsIntegral ℤ a_p)
    {z : ℂ} (hz : z ∈ IntermediateField.adjoin ℚ ({a_p} : Set ℂ)) :
    ∃ m : ℕ, 0 < m ∧ (m : ℂ) * z ∈ Algebra.adjoin ℤ ({a_p} : Set ℂ) := by
  have ha_alg : IsAlgebraic ℚ a_p := by
    obtain ⟨P, hPm, hPe⟩ := ha_int
    refine isAlgebraic_iff_isIntegral.mpr ⟨P.map (Int.castRingHom ℚ), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hPe
  have hmem_sub : z ∈ (IntermediateField.adjoin ℚ ({a_p} : Set ℂ)).toSubalgebra := hz
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha_alg,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem_sub
  obtain ⟨Q, hQ⟩ := hmem_sub
  have hz_eq : z = Polynomial.aeval a_p Q := hQ.symm
  rw [hz_eq]
  let m : ℕ := ∏ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).den
  have hm_pos : 0 < m :=
    Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (Q.coeff i).den_nz
  refine ⟨m, hm_pos, ?_⟩
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi ↦ ?_
  have hdvd : (Q.coeff i).den ∣ m := Finset.dvd_prod_of_mem _ hi
  obtain ⟨k, hk⟩ := hdvd
  have hrat : (m : ℚ) * Q.coeff i = ((k : ℤ) * (Q.coeff i).num : ℤ) := by
    rw [hk, Nat.cast_mul, mul_comm (↑(Q.coeff i).den : ℚ) (k : ℚ), mul_assoc,
      mul_comm (↑(Q.coeff i).den : ℚ) (Q.coeff i), Rat.mul_den_eq_num]
    push_cast; ring
  have hC : (m : ℂ) * (algebraMap ℚ ℂ (Q.coeff i) * a_p ^ i) =
      (((k : ℤ) * (Q.coeff i).num : ℤ) : ℂ) * a_p ^ i := by
    rw [← mul_assoc]
    have h1 : (m : ℂ) * algebraMap ℚ ℂ (Q.coeff i) = (((k : ℤ) * (Q.coeff i).num : ℤ) : ℂ) := by
      simpa using congrArg (algebraMap ℚ ℂ) hrat
    rw [h1]
  rw [Algebra.smul_def, hC]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton a_p)) i)

/-- Decomposes any `ℤ`-spanned table satisfying `HeckeTrace.Distribution p a_p F` (`IsIntegral ℤ a_p`)
into `Fin k` coordinate tables taking values in `ℤ[a_p]` that each satisfy the exact scalar
distribution relation for `a_p`. -/
lemma coordinates_adjoin {S : Set ℂ} (hS : S.Finite) {F : Table p ℂ}
    (hF : ∀ n x, F n x ∈ Submodule.span ℤ S)
    {a_p : ℂ} (ha_int : IsIntegral ℤ a_p) (h : HeckeTrace.Distribution p a_p F) :
    ∃ (k : ℕ) (t : Fin k → ℂ) (c : Fin k → Table p (Algebra.adjoin ℤ ({a_p} : Set ℂ))),
      (∀ j, HeckeTrace.Distribution p ⟨a_p, Algebra.subset_adjoin (Set.mem_singleton a_p)⟩ (c j)) ∧
      (∀ n x, F n x = ∑ j : Fin k, (c j n x : ℂ) * t j) := by
  classical
  let K := IntermediateField.adjoin ℚ ({a_p} : Set ℂ)
  let aK : K := ⟨a_p, IntermediateField.mem_adjoin_simple_self ℚ a_p⟩
  let VK := Submodule.span K S
  let _ : Module.Finite K VK := Module.Finite.span_of_finite K hS
  let k := Module.finrank K VK
  let β := Module.finBasis K VK
  have hZ_sub_VK : ∀ {w : ℂ}, w ∈ Submodule.span ℤ S → w ∈ VK := by
    intro w hw
    have hle : Submodule.span ℤ S ≤ VK.restrictScalars ℤ := by
      rw [Submodule.span_le]
      intro s hs
      exact Submodule.subset_span hs
    exact hle hw
  let S_fin : Finset ℂ := hS.toFinset
  have hclear_pair : ∀ (s : S_fin) (j : Fin k),
      ∃ m : ℕ, 0 < m ∧
        (m : ℂ) * ((β.coord j ⟨s.1, Submodule.subset_span (hS.mem_toFinset.mp s.2)⟩ : K) : ℂ) ∈
          Algebra.adjoin ℤ ({a_p} : Set ℂ) := by
    intro s j
    exact exists_pos_nat_mul_mem_adjoin_int ha_int (β.coord j _).2
  choose m_fn hm_pos hm_mem using hclear_pair
  let D : ℕ := ∏ p_idx : S_fin × Fin k, m_fn p_idx.1 p_idx.2
  have hD_pos : 0 < D :=
    Finset.prod_pos fun p_idx _ ↦ hm_pos p_idx.1 p_idx.2
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hD_gen : ∀ (s : ℂ) (hs : s ∈ S) (j : Fin k),
      (D : ℂ) * ((β.coord j ⟨s, Submodule.subset_span hs⟩ : K) : ℂ) ∈
        Algebra.adjoin ℤ ({a_p} : Set ℂ) := by
    intro s hs j
    let sf : S_fin := ⟨s, hS.mem_toFinset.mpr hs⟩
    have hdvd : m_fn sf j ∣ D :=
      Finset.dvd_prod_of_mem (fun q : S_fin × Fin k ↦ m_fn q.1 q.2) (Finset.mem_univ (sf, j))
    obtain ⟨q_nat, hq⟩ := hdvd
    rw [hq, Nat.cast_mul, mul_comm (m_fn sf j : ℂ) (q_nat : ℂ), mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (q_nat : ℤ)) (hm_mem sf j)
  let R0 := Algebra.adjoin ℤ ({a_p} : Set ℂ)
  have hD_span : ∀ (w : ℂ) (hw : w ∈ Submodule.span ℤ S) (j : Fin k),
      (D : ℂ) * ((β.coord j ⟨w, hZ_sub_VK hw⟩ : K) : ℂ) ∈ R0 := by
    intro w hw j
    induction hw using Submodule.span_induction with
    | mem s hs => exact hD_gen s hs j
    | zero =>
        have hz0 : (⟨(0 : ℂ), hZ_sub_VK (Submodule.zero_mem _)⟩ : VK) = 0 := rfl
        rw [hz0, map_zero, ZeroMemClass.coe_zero, mul_zero]
        exact R0.zero_mem
    | add x y hx hy ihx ihy =>
        have hadd : (⟨x + y, hZ_sub_VK (Submodule.add_mem _ hx hy)⟩ : VK) =
            ⟨x, hZ_sub_VK hx⟩ + ⟨y, hZ_sub_VK hy⟩ := rfl
        rw [hadd, map_add, AddMemClass.coe_add, mul_add]
        exact R0.add_mem ihx ihy
    | smul r x hx ihx =>
        let xV : VK := ⟨x, hZ_sub_VK hx⟩
        have hsmul : (⟨r • x, hZ_sub_VK (Submodule.smul_mem _ r hx)⟩ : VK) =
            (r : K) • xV := by
          apply Subtype.ext
          change r • x = (r : ℂ) * x
          exact zsmul_eq_mul x r
        rw [hsmul, map_smul, smul_eq_mul]
        change (D : ℂ) * ((r : ℂ) * ((β.coord j xV : K) : ℂ)) ∈ R0
        rw [← mul_assoc, mul_comm (D : ℂ) (r : ℂ), mul_assoc]
        exact R0.mul_mem (Subalgebra.algebraMap_mem _ r) ihx
  let B (n : ℕ) (x : ZMod (p ^ n)) : VK := ⟨F n x, hZ_sub_VK (hF n x)⟩
  have hB_dist (n : ℕ) (x : ZMod (p ^ (n + 1))) :
      ∑ y : ZMod p, B (n + 2) (HeckeTrace.up x y) =
        aK • B (n + 1) x - B n (HeckeTrace.down p n x) := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_sub]
    change ∑ y : ZMod p, F (n + 2) (HeckeTrace.up x y) =
      a_p * F (n + 1) x - F n (HeckeTrace.down p n x)
    exact h n x
  let c (j : Fin k) (n : ℕ) (x : ZMod (p ^ n)) : R0 :=
    ⟨(D : ℂ) * ((β.coord j (B n x) : K) : ℂ), hD_span (F n x) (hF n x) j⟩
  let t (j : Fin k) : ℂ := (D : ℂ)⁻¹ * (β j : ℂ)
  refine ⟨k, t, c, ?_, ?_⟩
  · intro j n x
    apply Subtype.ext
    have he := congrArg (fun u_v : VK ↦ (D : ℂ) * ((β.coord j u_v : K) : ℂ)) (hB_dist n x)
    rw [map_sum, map_sub, map_smul, smul_eq_mul] at he
    rw [AddSubmonoidClass.coe_finsetSum]
    change (∑ y : ZMod p, (D : ℂ) * ((β.coord j (B (n + 2) (HeckeTrace.up x y)) : K) : ℂ)) =
      a_p * ((D : ℂ) * ((β.coord j (B (n + 1) x) : K) : ℂ)) -
        (D : ℂ) * ((β.coord j (B n (HeckeTrace.down p n x)) : K) : ℂ)
    have hsum_cast :
        ((∑ y : ZMod p, β.coord j (B (n + 2) (HeckeTrace.up x y)) : K) : ℂ) =
          ∑ y : ZMod p, ((β.coord j (B (n + 2) (HeckeTrace.up x y)) : K) : ℂ) :=
      map_sum (IntermediateField.val K) _ _
    have hsub_cast :
        ((aK * β.coord j (B (n + 1) x) - β.coord j (B n (HeckeTrace.down p n x)) : K) : ℂ) =
          a_p * ((β.coord j (B (n + 1) x) : K) : ℂ) -
            ((β.coord j (B n (HeckeTrace.down p n x)) : K) : ℂ) := rfl
    rw [hsum_cast, Finset.mul_sum, hsub_cast] at he
    rw [he]
    ring
  · intro n x
    have he := congrArg (fun u_v : VK ↦ (u_v : ℂ)) (β.sum_repr (B n x))
    rw [Submodule.coe_sum] at he
    change (∑ j : Fin k, ((β.repr (B n x) j • β j : VK) : ℂ)) = F n x at he
    rw [← he]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((β.coord j (B n x) : K) : ℂ) * (β j : ℂ) =
      ((D : ℂ) * ((β.coord j (B n x) : K) : ℂ)) * ((D : ℂ)⁻¹ * (β j : ℂ))
    field_simp [hD_ne]

/-- Positive-slope generalization of `PeriodLift.Data` for any `a : O p`. -/
def DataPos (F : Table p ℂ) (ι : ℂ →+* ℂ_[p]) (d : ℂ_[p]) (a : O p) (V : Pair p) : Prop :=
  ∀ n, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
    valueO (ι (ZMod.stdAddChar u_idx)) (BoundedKernel.row p a V (n + 1)) =
      d * ι (FrickeInterpolation.dft (F (n + 1)) u_idx)

/-- Positive-slope generalization of `CuspSigned.Interpolation` for any `a : ℂ_[p]`. -/
def InterpolationPos (F : Table p ℂ) (ι : ℂ →+* ℂ_[p]) (a : ℂ_[p]) (V : SeriesPair p) : Prop :=
  Bounded V ∧ ∀ n, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
    At (ι (ZMod.stdAddChar u_idx)) (CuspSigned.product p a V (n + 1)).1
      (ι (FrickeInterpolation.dft (F (n + 1)) u_idx)) ∧
    At (ι (ZMod.stdAddChar u_idx)) (CuspSigned.product p a V (n + 1)).2 0

lemma first_pos {a : O p} {d : ℂ_[p]} (V : Pair p) (n : ℕ) :
    (CuspSigned.product p (inc p a) (upPair d V) n).1 =
      lift d (BoundedKernel.row p a V n) := by
  suffices h : walk p (inc p a) (upPair d V) n =
      upPair d (walk p a V n) by
    rw [CuspSigned.product_eq, h]
    dsimp only [upPair, lift, BoundedKernel.row]
    rw [RingHom.map_neg, mul_neg]
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [walk, ih, walk]
      apply Prod.ext
      · simp only [upPair, lift, map_sub, map_mul, geom, map_sum,
          map_pow, map_add, map_one, PowerSeries.map_X, PowerSeries.map_C]
        ring
      · rfl

lemma second_pos {a : O p} {d : ℂ_[p]} {n : ℕ} {z : ℂ_[p]}
    (hz : IsPrimitiveRoot z (p ^ (n + 1))) (V : Pair p) :
    At z (CuspSigned.product p (inc p a) (upPair d V) (n + 1)).2 0 := by
  have he : geom p (p ^ n) * lift d (BoundedKernel.row p a V n) =
      lift d (geom p (p ^ n) * BoundedKernel.row p a V n) := by
    simp only [lift, geom, map_mul, map_sum, map_pow, map_add, map_one, PowerSeries.map_X]
    ring
  change At z (geom p (p ^ n) * (CuspSigned.product p (inc p a) (upPair d V) n).1) 0
  rw [first_pos, he]
  have hs := root_small hz.pow_eq_one
  have hd : valueO z (geom p (p ^ n) * BoundedKernel.row p a V n) = 0 := by
    change evaluateO z hs _ = _
    rw [map_mul, eval_geomO hz, zero_mul]
  have hh := at_lift (d := d) hs (geom p (p ^ n) * BoundedKernel.row p a V n)
  rw [hd, mul_zero] at hh
  exact hh

lemma iff_dataPos {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]} {a : O p} {U : Pair p}
    (hd : d ≠ 0) :
    InterpolationPos F ι (inc p a) (upPair d U) ↔ DataPos F ι d a U := by
  constructor
  · intro h n u_idx hu
    have hz := (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
    have hf := (h.2 n u_idx hu).1
    rw [first_pos] at hf
    have ht := at_lift (d := d) (root_small hz.pow_eq_one) (BoundedKernel.row p a U (n + 1))
    rw [← HasSum.unique ht hf, mul_inv_cancel_left₀ hd]
  · intro h
    refine ⟨bounded _ _, ?_⟩
    intro n u_idx hu
    have hz := (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
    refine ⟨?_, second_pos hz U⟩
    rw [first_pos, ← inv_mul_cancel_left₀ hd (ι (FrickeInterpolation.dft (F (n + 1)) u_idx)),
      ← h n u_idx hu]
    exact at_lift (root_small hz.pow_eq_one) _

theorem dataPos_unique {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]} {a : O p}
    (ha_lt : ‖inc p a‖ < 1) {V U : Pair p}
    (hV : DataPos F ι d a V) (hU : DataPos F ι d a U) : V = U := by
  apply PositiveSlopeRecoveryAndCubic.injection_of_norm_lt_one ha_lt
  intro n z hz
  obtain ⟨u_idx, hu', rfl⟩ := as_character ι hz
  exact (hV n u_idx hu').trans (hU n u_idx hu').symm

theorem interpolationPos_unique {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {a' : ℂ_[p]}
    (ha_lt : ‖a'‖ < 1) {V U : SeriesPair p}
    (hV : InterpolationPos F ι a' V) (hU : InterpolationPos F ι a' U) : V = U := by
  let aO : O p := ⟨a', ha_lt.le⟩
  have ha_eq : inc p aO = a' := rfl
  rw [← ha_eq] at hV hU
  obtain ⟨d, hd, V', U', rfl, rfl⟩ := common_scale hV.1 hU.1
  exact congrArg (upPair d)
    (dataPos_unique (a := aO) ha_lt ((iff_dataPos hd).mp hV) ((iff_dataPos hd).mp hU))

/-- Lifts a single coordinate distribution over a compact subring `R_sub ⊆ O p` to `Pair p` with
every coefficient remaining inside `R_sub`. -/
lemma one_coordinate_compactSubring {R_sub : Subring ℂ_[p]}
    (hR_compact : IsCompact (R_sub : Set ℂ_[p]))
    (hR_norm : ∀ z ∈ R_sub, ‖z‖ ≤ 1)
    {aR : R_sub} {b : Table p R_sub}
    (hb : HeckeTrace.Distribution p aR b) (ι : ℂ →+* ℂ_[p]) :
    let toO : R_sub →+* O p :=
      { toFun := fun x ↦ ⟨x.1, hR_norm x.1 x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    ∃ W_R : R_sub⟦X⟧ × R_sub⟦X⟧,
      ∀ n, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
        valueO (ι (ZMod.stdAddChar u_idx))
          (BoundedKernel.row p (toO aR)
            (PowerSeries.map toO (-W_R.1), PowerSeries.map toO (-W_R.2)) (n + 1)) =
          ∑ x : ZMod (p ^ (n + 1)), (b (n + 1) x : ℂ_[p]) * ι (ZMod.stdAddChar (x * u_idx)) := by
  intro toO
  let _ : CompactSpace R_sub := isCompact_iff_compactSpace.mp hR_compact
  obtain ⟨W_R, hW_R⟩ := SignedReciprocity.lift_exists (HeckeTrace.to_queue hb)
  refine ⟨W_R, ?_⟩
  intro n u_idx hu
  have hz := (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
  have hs := root_small hz.pow_eq_one
  let mapO : R_sub⟦X⟧ →+* (O p)⟦X⟧ := PowerSeries.map toO
  have hwalk_map : ∀ m : ℕ,
      walk p (toO aR) (mapO (-W_R.1), mapO (-W_R.2)) m =
        (mapO (walk p aR (-W_R) m).1, mapO (walk p aR (-W_R) m).2) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [walk, ih, walk]
        apply Prod.ext
        · simp only [mapO, map_sub, map_mul, PowerSeries.map_C, geom, map_sum, map_pow, map_add,
            map_one, PowerSeries.map_X]
        · rfl
  have hrow_eq :
      BoundedKernel.row p (toO aR) (mapO (-W_R.1), mapO (-W_R.2)) (n + 1) =
        mapO (walk p aR W_R (n + 1)).2 := by
    rw [BoundedKernel.row, hwalk_map (n + 1), walk_neg]
    simp [mapO]
  change evaluateO _ hs (BoundedKernel.row p (toO aR) (mapO (-W_R.1), mapO (-W_R.2)) (n + 1)) = _
  rw [hrow_eq]
  obtain ⟨B, hB⟩ := hW_R (n + 1)
  have hB_O := congrArg mapO hB
  rw [map_sub, map_mul] at hB_O
  have hval := congrArg (evaluateO (ι (ZMod.stdAddChar u_idx)) hs) hB_O
  have homega_zero : evaluateO (ι (ZMod.stdAddChar u_idx)) hs (mapO (omega p (n + 1))) = 0 := by
    have hmap_om : mapO (omega p (n + 1)) = omega (R := O p) p (n + 1) := by
      simp [mapO, omega]
    rw [hmap_om, omega, map_sub, map_pow, eval_xO, map_one, hz.pow_eq_one, sub_self]
  rw [map_sub, map_mul, homega_zero, zero_mul, sub_eq_zero] at hval
  rw [hval]
  unfold HeckeTrace.groupElement
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, map_mul, PowerSeries.map_C, eval_CO, map_pow, map_pow, map_add, map_one,
    PowerSeries.map_X, eval_xO, ← map_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val]
  rfl

lemma row_sum_pos {I : Type} (S : Finset I) {a : O p} (u : I → O p) (W : I → Pair p) (n : ℕ) :
    BoundedKernel.row p a (∑ j ∈ S, mult (u j) (W j)) n =
      ∑ j ∈ S, C (u j) * BoundedKernel.row p a (W j) n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h : BoundedKernel.row p a (0 - 0) n =
          BoundedKernel.row p a 0 n - BoundedKernel.row p a 0 n := BoundedKernel.row_sub n
      simpa using h
  | @insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, BoundedKernel.row_add,
        BoundedKernel.row_mult, ih]

/-- **Algebraic-Integer Period-Free Lifting Theorem with Compact Coefficient Lattice**:
for any finite-`ℤ`-span table `F : Table p ℂ` satisfying `Distribution p a_p F` with
`IsIntegral ℤ a_p`, and any `ι : ℂ →+* ℂ_[p]`, there exist `d ≠ 0`, `U : Pair p` (`DataPos F ι d aO U`),
and a **compact** subset `Λ_per ⊂ ℂ_[p]` containing every coefficient of `(upPair d U).1`,
`(upPair d U).2`, `-(upPair d U).1`, and `-(upPair d U).2`. -/
theorem lift_table_algebraic {S : Set ℂ} (hS : S.Finite) {F : Table p ℂ}
    (hF : ∀ n x, F n x ∈ Submodule.span ℤ S)
    {a_p : ℂ} (ha_int : IsIntegral ℤ a_p) (h : HeckeTrace.Distribution p a_p F)
    (ι : ℂ →+* ℂ_[p]) :
    let aO : O p := ⟨ι a_p, norm_le_one_of_isIntegral_int ha_int ι⟩
    ∃ (d : ℂ_[p]), d ≠ 0 ∧
      ∃ (U : Pair p) (Λ_per : Set ℂ_[p]),
        IsCompact Λ_per ∧
        DataPos F ι d aO U ∧
        (∀ m : ℕ, coeff m (upPair d U).1 ∈ Λ_per ∧ coeff m (upPair d U).2 ∈ Λ_per ∧
          coeff m (-(upPair d U).1) ∈ Λ_per ∧ coeff m (-(upPair d U).2) ∈ Λ_per) := by
  intro aO
  obtain ⟨R_sub, hR_compact, hR_norm, hR_adj⟩ := exists_compact_subring_containing_adjoin ha_int ι
  obtain ⟨k, t, c, hc_dist, hF_sum⟩ := coordinates_adjoin hS hF ha_int h
  let toO : R_sub →+* O p :=
    { toFun := fun x ↦ ⟨x.1, hR_norm x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let aR : R_sub := ⟨ι a_p, hR_adj a_p (Algebra.subset_adjoin (Set.mem_singleton a_p))⟩
  let bR (j : Fin k) : Table p R_sub := fun n x ↦ ⟨ι (c j n x).1, hR_adj _ (c j n x).2⟩
  have hbR_dist : ∀ j : Fin k, HeckeTrace.Distribution p aR (bR j) := by
    intro j n x
    apply Subtype.ext
    have hj := congrArg (fun q : Algebra.adjoin ℤ ({a_p} : Set ℂ) ↦ ι q.1) (hc_dist j n x)
    rw [AddSubmonoidClass.coe_finsetSum, map_sum] at hj
    rw [AddSubmonoidClass.coe_finsetSum]
    simpa [bR, aR] using hj
  choose W_R hW_R using fun j : Fin k ↦
    one_coordinate_compactSubring hR_compact hR_norm (hbR_dist j) ι
  let W (j : Fin k) : Pair p :=
    (PowerSeries.map toO (-(W_R j).1), PowerSeries.map toO (-(W_R j).2))
  obtain ⟨d, hd, u, hu⟩ := PeriodLift.rescale (fun j : Fin k ↦ ι (t j))
  let U : Pair p := ∑ j : Fin k, mult (u j) (W j)
  have hU_data : DataPos F ι d aO U := by
    intro n u_idx hu_unit
    have hz := (FrickeInterpolation.root_char u_idx hu_unit).map_of_injective ι.injective
    have hs := root_small hz.pow_eq_one
    change evaluateO _ hs (BoundedKernel.row p aO (∑ j : Fin k, mult (u j) (W j)) (n + 1)) = _
    rw [row_sum_pos, map_sum]
    have he (j : Fin k) :
        evaluateO _ hs (BoundedKernel.row p aO (W j) (n + 1)) =
          ∑ x : ZMod (p ^ (n + 1)), (bR j (n + 1) x : ℂ_[p]) * ι (ZMod.stdAddChar (x * u_idx)) :=
      hW_R j n u_idx hu_unit
    have hF_ι : ∀ m x, ι (F m x) = ∑ j : Fin k, ι (t j) * (bR j m x : ℂ_[p]) := by
      intro m x
      rw [hF_sum m x, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, mul_comm]
    simp only [map_mul, eval_CO, hu, he, FrickeInterpolation.dft, map_sum, hF_ι,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  let _ : CompactSpace R_sub := isCompact_iff_compactSpace.mp hR_compact
  let Ψ : (Fin k → R_sub) → ℂ_[p] := fun r ↦ ∑ j : Fin k, (d⁻¹ * inc p (u j)) * (r j : ℂ_[p])
  have hΨ_cont : Continuous Ψ := by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))
  let Λ_pos : Set ℂ_[p] := Set.range Ψ
  let Λ_neg : Set ℂ_[p] := Set.range (fun r ↦ -Ψ r)
  let Λ_per : Set ℂ_[p] := Λ_pos ∪ Λ_neg
  have hΛ_compact : IsCompact Λ_per :=
    (isCompact_range hΨ_cont).union (isCompact_range hΨ_cont.neg)
  have hcoeff_U1 : ∀ m : ℕ, coeff m (upPair d U).1 = Ψ (fun j ↦ coeff m (-(W_R j).1)) := by
    intro m
    dsimp [upPair, lift, U, W, mult, Ψ]
    rw [coeff_C_mul, coeff_map, Prod.fst_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_C_mul, coeff_map, map_mul, mul_assoc]
    rfl
  have hcoeff_U2 : ∀ m : ℕ, coeff m (upPair d U).2 = Ψ (fun j ↦ coeff m (-(W_R j).2)) := by
    intro m
    dsimp [upPair, lift, U, W, mult, Ψ]
    rw [coeff_C_mul, coeff_map, Prod.snd_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_C_mul, coeff_map, map_mul, mul_assoc]
    rfl
  refine ⟨d, hd, U, Λ_per, hΛ_compact, hU_data, fun m ↦ ?_⟩
  refine ⟨Or.inl ⟨_, (hcoeff_U1 m).symm⟩, Or.inl ⟨_, (hcoeff_U2 m).symm⟩, ?_, ?_⟩
  · rw [map_neg, hcoeff_U1 m]; exact Or.inr ⟨_, rfl⟩
  · rw [map_neg, hcoeff_U2 m]; exact Or.inr ⟨_, rfl⟩

end CompactAlgebraicIntegerLift

/-! ## Section 3: Positive-Slope Rigid-Analytic `Log_{α,β}(1 + X)` on `OpenUnitDiscSeries ℂ_[p]` -/

namespace PositiveSlopeRigidSprungLog

/-- Uncompleted basis-change matrix `Ỹ(a) = [[0, 1], [-1, -a]]` for arbitrary `a : ℂ_[p]`,
matching `sprungYtilde` (`[w.1, w.2] * Ỹ(a) = [-w.2, w.1 - a w.2]`). -/
def sprungYtildePos {p : ℕ} [Fact p.Prime] (a : ℂ_[p]) : Matrix (Fin 2) (Fin 2) ℂ_[p] :=
  !![0, 1; -1, -a]

/-- Constant limit step matrix `A_const(p, a) = [[a, p], [-1, 0]]` for arbitrary `a : ℂ_[p]`. -/
def sprungConstMatrixPos (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) : Matrix (Fin 2) (Fin 2) ℂ_[p] :=
  !![a, (p : ℂ_[p]); -1, 0]

/-- Inverse `A_const(p, a)⁻¹ = p⁻¹ [[0, -p], [1, a]]` for arbitrary `a : ℂ_[p]`. -/
def sprungConstMatrixInvPos (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) : Matrix (Fin 2) (Fin 2) ℂ_[p] :=
  (p : ℂ_[p])⁻¹ • !![(0 : ℂ_[p]), -(p : ℂ_[p]); 1, a]

lemma sprungConstMatrixPos_mul_inv (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) :
    sprungConstMatrixPos p a * sprungConstMatrixInvPos p a = 1 := by
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sprungConstMatrixPos, sprungConstMatrixInvPos, Matrix.mul_apply, Fin.sum_univ_two, hp_ne]

/-- Step matrix `A_{i+1}(X) = [[a, Φ_{i+1}(1 + X)], [-1, 0]] ∈ M₂(OpenUnitDiscSeries ℂ_[p])`. -/
def sprungStepDiscPos (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) (i : ℕ) :
    Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries ℂ_[p]) :=
  !![discC a, sprungPhiDisc p i; -1, 0]

/-- Finite zero-finding matrix `H_n(X) = Ỹ(a) A_1(X) ⋯ A_n(X) ∈ M₂(OpenUnitDiscSeries ℂ_[p])`. -/
def sprungHnDiscPos (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) :
    ℕ → Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries ℂ_[p])
  | 0 => (sprungYtildePos a).map discC
  | n + 1 => sprungHnDiscPos p a n * sprungStepDiscPos p a n

/-- Normalized finite approximation `H_n(X) A_const(p, a)^{-n} ∈ M₂(OpenUnitDiscSeries ℂ_[p])`. -/
def sprungH0ApproxPos (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries ℂ_[p]) :=
  sprungHnDiscPos p a n * ((sprungConstMatrixInvPos p a) ^ n).map discC

variable {p : ℕ} [Fact p.Prime]

lemma discNorm_sprungStepDiscPos_le_one {a : ℂ_[p]} (ha_le : ‖a‖ ≤ 1) (i : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i₁ i₂ : Fin 2) :
    discNorm (sprungStepDiscPos p a i i₁ i₂) r ≤ 1 := by
  fin_cases i₁ <;> fin_cases i₂
  · change discNorm (discC a) r ≤ 1
    rw [discNorm_C _ hr0 hr1]; exact ha_le
  · exact discNorm_sprungPhiDisc_le_one p i hr0 hr1
  · change discNorm (-1 : OpenUnitDiscSeries ℂ_[p]) r ≤ 1
    rw [discNorm_neg, discNorm_one hr0 hr1]
  · change discNorm (0 : OpenUnitDiscSeries ℂ_[p]) r ≤ 1
    rw [discNorm_zero]; exact zero_le_one

lemma discNorm_sprungHnDiscPos_le_one {a : ℂ_[p]} (ha_le : ‖a‖ ≤ 1) (n : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i₁ i₂ : Fin 2) :
    discNorm (sprungHnDiscPos p a n i₁ i₂) r ≤ 1 := by
  induction n generalizing i₁ i₂ with
  | zero =>
      fin_cases i₁ <;> fin_cases i₂ <;>
        simp [sprungHnDiscPos, sprungYtildePos, discNorm_C _ hr0 hr1, ha_le]
  | succ n ih =>
      change discNorm (∑ k : Fin 2, sprungHnDiscPos p a n i₁ k * sprungStepDiscPos p a n k i₂) r ≤ 1
      refine discNorm_sum_le _ _ hr0 hr1 zero_le_one fun k _ ↦ ?_
      rw [discNorm_mul _ _ hr0 hr1]
      calc discNorm (sprungHnDiscPos p a n i₁ k) r * discNorm (sprungStepDiscPos p a n k i₂) r
          ≤ 1 * 1 := mul_le_mul (ih i₁ k) (discNorm_sprungStepDiscPos_le_one ha_le n hr0 hr1 k i₂)
              (discNorm_nonneg _ hr0 hr1) zero_le_one
        _ = 1 := one_mul 1

private def divDiffSeq (ξ η : ℂ_[p]) : ℕ → ℂ_[p]
  | 0 => 0
  | n + 1 => ∑ j ∈ Finset.range (n + 1), ξ ^ j * η ^ (n - j)

/-- Ultrametric divided-difference bound `‖(A_const(p, a)⁻¹)^n‖ ≤ p · ρ^n` with `1 ≤ ρ < p`
for every positive-slope `a : ℂ_[p]` (`‖a‖ < 1`), valid whether or not the Frobenius roots are
distinct. -/
lemma exists_norm_sprungConstMatrixInvPos_pow_le {a : ℂ_[p]} (ha_lt : ‖a‖ < 1) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ρ < (p : ℝ) ∧
      ∀ (n : ℕ) (i j : Fin 2), ‖(sprungConstMatrixInvPos p a ^ n) i j‖ ≤ (p : ℝ) * ρ ^ n := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnorm_pinv : ‖(p : ℂ_[p])⁻¹‖ = (p : ℝ) := by
    rw [norm_inv, padicComplex_norm_p p, inv_inv]
  obtain ⟨α, β, hsum, hprod, hα_ne, hβ_ne, hα_lt, hβ_lt⟩ :=
    PositiveSlopeRecoveryAndCubic.exists_frobenius_roots_lt_one (p := p) ha_lt
  let ξ : ℂ_[p] := α⁻¹
  let η : ℂ_[p] := β⁻¹
  have hξ_norm : ‖ξ‖ = (p : ℝ) * ‖β‖ := by
    dsimp [ξ]
    have hα_pos : (0 : ℝ) < ‖α‖ := norm_pos_iff.mpr hα_ne
    have h1 : ‖α‖ * ‖β‖ = (p : ℝ)⁻¹ := by rw [← norm_mul, hprod, padicComplex_norm_p p]
    rw [norm_inv]
    apply mul_left_cancel₀ hα_pos.ne'
    rw [mul_inv_cancel₀ hα_pos.ne']
    calc (1 : ℝ) = (p : ℝ) * (p : ℝ)⁻¹ := (mul_inv_cancel₀ hp_pos.ne').symm
      _ = (p : ℝ) * (‖α‖ * ‖β‖) := by rw [← h1]
      _ = ‖α‖ * ((p : ℝ) * ‖β‖) := by ring
  have hη_norm : ‖η‖ = (p : ℝ) * ‖α‖ := by
    dsimp [η]
    have hβ_pos : (0 : ℝ) < ‖β‖ := norm_pos_iff.mpr hβ_ne
    have h1 : ‖α‖ * ‖β‖ = (p : ℝ)⁻¹ := by rw [← norm_mul, hprod, padicComplex_norm_p p]
    rw [norm_inv]
    apply mul_left_cancel₀ hβ_pos.ne'
    rw [mul_inv_cancel₀ hβ_pos.ne']
    calc (1 : ℝ) = (p : ℝ) * (p : ℝ)⁻¹ := (mul_inv_cancel₀ hp_pos.ne').symm
      _ = (p : ℝ) * (‖α‖ * ‖β‖) := by rw [← h1]
      _ = ‖β‖ * ((p : ℝ) * ‖α‖) := by ring
  let ρ : ℝ := max ‖ξ‖ ‖η‖
  have hρ_lt_p : ρ < (p : ℝ) := by
    refine max_lt ?_ ?_
    · rw [hξ_norm]; calc (p : ℝ) * ‖β‖ < (p : ℝ) * 1 := mul_lt_mul_of_pos_left hβ_lt hp_pos
        _ = (p : ℝ) := mul_one _
    · rw [hη_norm]; calc (p : ℝ) * ‖α‖ < (p : ℝ) * 1 := mul_lt_mul_of_pos_left hα_lt hp_pos
        _ = (p : ℝ) := mul_one _
  have hρ_ge1 : 1 ≤ ρ := by
    by_contra! hlt1
    have hξ_lt1 : ‖ξ‖ < 1 := (le_max_left _ _).trans_lt hlt1
    have hη_lt1 : ‖η‖ < 1 := (le_max_right _ _).trans_lt hlt1
    have hmul : ‖ξ‖ * ‖η‖ < 1 := by nlinarith [norm_nonneg ξ, norm_nonneg η]
    have hprod_inv : ξ * η = (p : ℂ_[p])⁻¹ := by
      dsimp [ξ, η]; rw [← mul_inv, hprod]
    have hnorm_prod : ‖ξ‖ * ‖η‖ = (p : ℝ) := by rw [← norm_mul, hprod_inv, hnorm_pinv]
    linarith
  have hξ_sum : ξ + η = (p : ℂ_[p])⁻¹ * a := by
    dsimp [ξ, η]; rw [← hprod, ← hsum]; field_simp [hα_ne, hβ_ne]; ring
  have hξ_prod : ξ * η = (p : ℂ_[p])⁻¹ := by
    dsimp [ξ, η]; rw [← mul_inv, hprod]
  let X_mat := sprungConstMatrixInvPos p a
  have hCH : X_mat ^ 2 = (ξ + η) • X_mat - (ξ * η) • (1 : Matrix (Fin 2) (Fin 2) ℂ_[p]) := by
    rw [hξ_sum, hξ_prod, sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [X_mat, sprungConstMatrixInvPos, Matrix.mul_apply, Fin.sum_univ_two];
       try (field_simp [hp_ne]; ring))
  let d_seq := divDiffSeq ξ η
  let c_seq : ℕ → ℂ_[p] := fun n ↦ match n with
    | 0 => 1
    | m + 1 => -(ξ * η) * d_seq m
  have hd_rec : ∀ n : ℕ, c_seq n + (ξ + η) * d_seq n = d_seq (n + 1) := by
    intro n
    cases n with
    | zero => simp [c_seq, d_seq, divDiffSeq]
    | succ m =>
        change -(ξ * η) * d_seq m + (ξ + η) * (∑ j ∈ Finset.range (m + 1), ξ ^ j * η ^ (m - j)) =
          ∑ j ∈ Finset.range (m + 2), ξ ^ j * η ^ (m + 1 - j)
        have h1 : ξ * (∑ j ∈ Finset.range (m + 1), ξ ^ j * η ^ (m - j)) =
            ∑ j ∈ Finset.range (m + 1), ξ ^ (j + 1) * η ^ (m + 1 - (j + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← pow_succ']
        have h2 : η * (∑ j ∈ Finset.range (m + 1), ξ ^ j * η ^ (m - j)) =
            η ^ (m + 1) + ξ * η * d_seq m := by
          rw [Finset.mul_sum, Finset.sum_range_succ']
          simp only [pow_zero, one_mul, Nat.sub_zero]
          have h3 : (∑ k ∈ Finset.range m, η * (ξ ^ (k + 1) * η ^ (m - (k + 1)))) =
              ξ * η * d_seq m := by
            cases m with
            | zero => simp [d_seq, divDiffSeq]
            | succ r =>
                dsimp [d_seq, divDiffSeq]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Nat.succ_sub_succ_eq_sub, pow_succ']
                ring
          rw [h3, ← pow_succ', add_comm]
        have h4 : ∑ j ∈ Finset.range (m + 2), ξ ^ j * η ^ (m + 1 - j) =
            (∑ j ∈ Finset.range (m + 1), ξ ^ (j + 1) * η ^ (m + 1 - (j + 1))) + η ^ (m + 1) := by
          rw [Finset.sum_range_succ']
          simp
        rw [add_mul, h1, h2, h4]
        ring
  have hpow_rep : ∀ n : ℕ,
      X_mat ^ n = c_seq n • (1 : Matrix (Fin 2) (Fin 2) ℂ_[p]) + d_seq n • X_mat := by
    intro n
    induction n with
    | zero => simp [c_seq, d_seq, divDiffSeq]
    | succ n ih =>
        rw [pow_succ, ih, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
          ← sq, hCH, smul_sub, smul_smul, smul_smul, ← hd_rec n]
        ext i j
        simp [c_seq]
        ring
  have hd_norm : ∀ n : ℕ, ‖d_seq n‖ ≤ ρ ^ n := by
    intro n
    cases n with
    | zero => simp [d_seq, divDiffSeq]
    | succ m =>
        dsimp [d_seq, divDiffSeq]
        have hρ_pos : 0 ≤ ρ ^ (m + 1) := pow_nonneg (zero_le_one.trans hρ_ge1) _
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ_pos fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖ξ‖ ^ j * ‖η‖ ^ (m - j)
            ≤ ρ ^ j * ρ ^ (m - j) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) j)
                (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) (m - j))
                (by positivity) (pow_nonneg (zero_le_one.trans hρ_ge1) j)
          _ = ρ ^ m := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          _ ≤ ρ ^ (m + 1) := pow_le_pow_right₀ hρ_ge1 (Nat.le_succ m)
  have hc_norm : ∀ n : ℕ, ‖c_seq n‖ ≤ (p : ℝ) * ρ ^ n := by
    intro n
    cases n with
    | zero =>
        dsimp [c_seq]
        rw [norm_one, pow_zero, mul_one]
        exact hp_ge1
    | succ m =>
        dsimp [c_seq]
        rw [norm_mul, norm_neg, hξ_prod, hnorm_pinv]
        exact mul_le_mul_of_nonneg_left
          ((hd_norm m).trans (pow_le_pow_right₀ hρ_ge1 (Nat.le_succ m))) hp_pos.le
  have hX_norm : ∀ i j : Fin 2, ‖X_mat i j‖ ≤ (p : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, X_mat, sprungConstMatrixInvPos, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
    · simp [hp_pos.le]
    · rw [mul_neg, inv_mul_cancel₀ hp_ne, norm_neg, norm_one]; exact hp_ge1
    · rw [mul_one, hnorm_pinv]
    · rw [norm_mul, hnorm_pinv]; exact mul_le_of_le_one_right hp_pos.le ha_lt.le
  refine ⟨ρ, hρ_ge1, hρ_lt_p, fun n i j ↦ ?_⟩
  rw [hpow_rep n]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    have h1_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ_[p]) i j‖ ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp
    calc ‖c_seq n‖ * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ_[p]) i j‖
        ≤ ((p : ℝ) * ρ ^ n) * 1 := mul_le_mul (hc_norm n) h1_le (norm_nonneg _) (by positivity)
      _ = (p : ℝ) * ρ ^ n := mul_one _
  · rw [norm_mul]
    calc ‖d_seq n‖ * ‖X_mat i j‖
        ≤ ρ ^ n * (p : ℝ) := mul_le_mul (hd_norm n) (hX_norm i j) (norm_nonneg _)
            (pow_nonneg (zero_le_one.trans hρ_ge1) n)
      _ = (p : ℝ) * ρ ^ n := mul_comm _ _

/-- **Positive-Slope Sprung Convergence Lemma**:
for any `a : ℂ_[p]` with `‖a‖ < 1` (all positive slopes `0 < v_p(a) ≤ ∞`), `H_n(X) A_const(p, a)^{-n}`
has summable `discNorm` increments on every closed subdisc `|z| ≤ r < 1`. -/
theorem summable_sprungH0ApproxPos_diff {a : ℂ_[p]} (ha_lt : ‖a‖ < 1) (i j : Fin 2)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦
      discNorm (sprungH0ApproxPos p a (n + 1) i j - sprungH0ApproxPos p a n i j) r := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  obtain ⟨ρ, hρ_ge1, hρ_lt_p, hA_bound⟩ := exists_norm_sprungConstMatrixInvPos_pow_le (p := p) ha_lt
  have hdiff_le : ∀ n : ℕ,
      discNorm (sprungH0ApproxPos p a (n + 1) i j - sprungH0ApproxPos p a n i j) r ≤
        discNorm (discOmega (K := ℂ_[p]) p n) r * ((p : ℝ) * ρ ^ (n + 1)) := by
    intro n
    have hstep_eq :
        sprungH0ApproxPos p a (n + 1) - sprungH0ApproxPos p a n =
          sprungHnDiscPos p a n *
            (sprungStepDiscPos p a n - (sprungConstMatrixPos p a).map discC) *
            ((sprungConstMatrixInvPos p a) ^ (n + 1)).map discC := by
      change sprungHnDiscPos p a n * sprungStepDiscPos p a n *
          ((sprungConstMatrixInvPos p a) ^ (n + 1)).map discC -
            sprungHnDiscPos p a n * ((sprungConstMatrixInvPos p a) ^ n).map discC = _
      have hA_inv : (sprungConstMatrixPos p a).map (discC (K := ℂ_[p])) *
          ((sprungConstMatrixInvPos p a) ^ (n + 1)).map (discC (K := ℂ_[p])) =
            ((sprungConstMatrixInvPos p a) ^ n).map (discC (K := ℂ_[p])) := by
        rw [pow_succ', matrix_map_discC_mul, ← Matrix.mul_assoc, ← matrix_map_discC_mul,
          sprungConstMatrixPos_mul_inv p a]
        have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ_[p]).map (discC (K := ℂ_[p])) = 1 := by
          ext i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> simp [discC]
        rw [h1, Matrix.one_mul]
      rw [Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc (sprungHnDiscPos p a n) ((sprungConstMatrixPos p a).map discC), hA_inv]
    have hentry :
        sprungH0ApproxPos p a (n + 1) i j - sprungH0ApproxPos p a n i j =
          sprungHnDiscPos p a n i 0 * (sprungPhiDisc p n - discC (p : ℂ_[p])) *
            discC (((sprungConstMatrixInvPos p a) ^ (n + 1)) 1 j) := by
      have h1 := congrFun (congrFun hstep_eq i) j
      rw [Matrix.sub_apply] at h1
      rw [h1]
      simp [Matrix.mul_apply, Fin.sum_univ_two, sprungStepDiscPos, sprungConstMatrixPos, discC]
    rw [hentry, discNorm_mul _ _ hr0 hr1, discNorm_mul _ _ hr0 hr1, discNorm_C _ hr0 hr1]
    have hH := discNorm_sprungHnDiscPos_le_one (p := p) ha_lt.le n hr0 hr1 i 0
    have hPhi := discNorm_sprungPhiDisc_sub_p_le (K := ℂ_[p]) p n hr0 hr1
    have hA := hA_bound (n + 1) 1 j
    calc discNorm (sprungHnDiscPos p a n i 0) r *
          discNorm (sprungPhiDisc p n - discC (p : ℂ_[p])) r *
          ‖(sprungConstMatrixInvPos p a ^ (n + 1)) 1 j‖
        ≤ (1 * discNorm (discOmega (K := ℂ_[p]) p n) r) * ((p : ℝ) * ρ ^ (n + 1)) := by
          refine mul_le_mul (mul_le_mul hH hPhi (discNorm_nonneg _ hr0 hr1) zero_le_one) hA
            (norm_nonneg _) (mul_nonneg zero_le_one (discNorm_nonneg _ hr0 hr1))
      _ = discNorm (discOmega (K := ℂ_[p]) p n) r * ((p : ℝ) * ρ ^ (n + 1)) := by rw [one_mul]
  let q := max (p : ℝ)⁻¹ (r ^ (p - 1))
  have hq0 : 0 ≤ q := le_max_of_le_left hp_inv_pos.le
  have hq1 : q < 1 := max_lt hp_inv_lt (pow_lt_one₀ hr0.le hr1 (by have := hp.two_le; omega))
  have hlim0 : Tendsto (fun k : ℕ ↦ q ^ k * r) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const r
  obtain ⟨N, hN_lt⟩ := Filter.eventually_atTop.mp
    (hlim0.eventually (gt_mem_nhds (pow_pos hp_inv_pos 2)))
  have hN : discNorm (discOmega (K := ℂ_[p]) p N) r ≤ ((p : ℝ)⁻¹) ^ 2 :=
    (discNorm_discOmega_geometric_le hp (padicComplex_norm_p p) N hr0 hr1).trans (hN_lt N le_rfl).le
  rw [← summable_nat_add_iff N]
  let ratio : ℝ := ρ / (p : ℝ)
  have hratio_nonneg : 0 ≤ ratio := div_nonneg (zero_le_one.trans hρ_ge1) hp_pos.le
  have hratio_lt1 : ratio < 1 := (div_lt_one hp_pos).mpr hρ_lt_p
  let C_const : ℝ := ((p : ℝ)⁻¹) ^ 2 * (p : ℝ) * ρ ^ (N + 1)
  refine Summable.of_nonneg_of_le (fun _ ↦ discNorm_nonneg _ hr0 hr1) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one hratio_nonneg hratio_lt1).mul_left C_const)
  have h1 := hdiff_le (t + N)
  have h2 := discNorm_discOmega_phase2_le hp (padicComplex_norm_p p) hr0 hr1 hN t
  calc discNorm (sprungH0ApproxPos p a (t + N + 1) i j - sprungH0ApproxPos p a (t + N) i j) r
      ≤ discNorm (discOmega (K := ℂ_[p]) p (N + t)) r * ((p : ℝ) * ρ ^ (N + t + 1)) := by
        simpa only [Nat.add_comm t N, Nat.add_assoc] using h1
    _ ≤ ((p : ℝ)⁻¹) ^ (t + 2) * ((p : ℝ) * ρ ^ (N + t + 1)) :=
        mul_le_mul_of_nonneg_right h2
          (mul_nonneg hp_pos.le (pow_nonneg (zero_le_one.trans hρ_ge1) _))
    _ = C_const * ratio ^ t := by
        dsimp [C_const, ratio]
        rw [pow_add ((p : ℝ)⁻¹) t 2, show N + t + 1 = (N + 1) + t by omega, pow_add ρ (N + 1) t,
          div_pow, inv_pow]
        field_simp [hp_pos.ne']

/-- Unshifted positive-slope rigid-analytic limit matrix `H_0(X) = lim_{n → ∞} H_n(X) A^{-n}`. -/
def sprungH0MatrixPos (p : ℕ) [Fact p.Prime] {a : ℂ_[p]} (ha_lt : ‖a‖ < 1) :
    Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries ℂ_[p]) :=
  fun i j ↦ discLimitOfSummableDiff (fun n ↦ sprungH0ApproxPos p a n i j)
    (summable_sprungH0ApproxPos_diff ha_lt i j)

/-- Positive-slope rigid-analytic matrix `H(X) = lim_{n → ∞} H_n(X) A^{-(n + c(p))}`. -/
def sprungHMatrixPos (p : ℕ) [Fact p.Prime] {a : ℂ_[p]} (ha_lt : ‖a‖ < 1) :
    Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries ℂ_[p]) :=
  sprungH0MatrixPos p ha_lt * ((sprungConstMatrixInvPos p a) ^ sprungCExp p).map discC

/-- Positive-slope `2 × 2` rigid-analytic logarithm matrix
`Log_{α,β}(1 + X) = H(X) [[1, 1], [-α⁻¹, -β⁻¹]] ∈ M₂(OpenUnitDiscSeries ℂ_[p])`
([Sprung 2012, Definition 6.8](https://arxiv.org/pdf/0903.3419#page=16);
[Sprung 2017, §2–§3](https://msp.org/ant/2017/11-4/ant-v11-n4-p04-p.pdf)). -/
def sprungLogMatrixPos (p : ℕ) [Fact p.Prime] {a : ℂ_[p]} (ha_lt : ‖a‖ < 1) (α β : ℂ_[p]) :
    Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries ℂ_[p]) :=
  sprungHMatrixPos p ha_lt * (!![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]).map discC

theorem evalDisc_sprungH0MatrixPos_of_pow_eq_one {a : ℂ_[p]} (ha_lt : ‖a‖ < 1)
    {m : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ (p ^ m) = 1) (hz : ‖ζ - 1‖ < 1) :
    (sprungH0MatrixPos p ha_lt).map (evalDiscHom hz) =
      (sprungHnDiscPos p a m).map (evalDiscHom hz) *
        (sprungConstMatrixInvPos p a) ^ m := by
  have hstep_eval : ∀ k : ℕ, m ≤ k →
      (sprungStepDiscPos p a k).map (evalDiscHom hz) = sprungConstMatrixPos p a := by
    intro k hmk
    have hζk : ζ ^ (p ^ k) = 1 := by
      have hk : k = m + (k - m) := (Nat.add_sub_of_le hmk).symm
      rw [hk, pow_add, pow_mul, hζ, one_pow]
    have hphi : evalDiscHom hz (sprungPhiDisc (K := ℂ_[p]) p k) = (p : ℂ_[p]) := by
      unfold sprungPhiDisc
      rw [map_sum]
      have h1x : evalDiscHom hz (1 + discX ℂ_[p]) = ζ := by
        rw [map_add, map_one, evalDiscHom_X]; ring
      have hterm : ∀ h ∈ Finset.range p,
          evalDiscHom hz ((1 + discX ℂ_[p]) ^ (p ^ k * h)) = (1 : ℂ_[p]) := by
        intro h _
        rw [map_pow, h1x, pow_mul, hζk, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [sprungStepDiscPos, sprungConstMatrixPos, hphi]
  have hconst_from_m : ∀ k : ℕ, m ≤ k →
      (sprungH0ApproxPos p a k).map (evalDiscHom hz) =
        (sprungHnDiscPos p a m).map (evalDiscHom hz) *
          (sprungConstMatrixInvPos p a) ^ m := by
    have hmap_const : ∀ M : Matrix (Fin 2) (Fin 2) ℂ_[p],
        (M.map (discC (K := ℂ_[p]))).map (evalDiscHom hz) = M := by
      intro M; ext r s; simp
    intro k hmk
    induction k, hmk using Nat.le_induction with
    | base =>
        unfold sprungH0ApproxPos
        rw [matrix_map_ringHom_mul (evalDiscHom hz), hmap_const]
    | succ k _ ih =>
        change ((sprungHnDiscPos p a k * sprungStepDiscPos p a k) *
          ((sprungConstMatrixInvPos p a) ^ (k + 1)).map discC).map (evalDiscHom hz) = _
        rw [matrix_map_ringHom_mul (evalDiscHom hz), matrix_map_ringHom_mul (evalDiscHom hz),
          hstep_eval k ‹m ≤ k›, hmap_const, pow_succ', ← Matrix.mul_assoc,
          Matrix.mul_assoc _ (sprungConstMatrixPos p a),
          sprungConstMatrixPos_mul_inv p a, Matrix.mul_one]
        unfold sprungH0ApproxPos at ih
        rw [matrix_map_ringHom_mul (evalDiscHom hz), hmap_const] at ih
        exact ih
  ext i j
  have htend := tendsto_evalDisc_discLimit
    (fun n ↦ sprungH0ApproxPos p a n i j)
    (summable_sprungH0ApproxPos_diff ha_lt i j) hz
  have hev : Tendsto (fun n ↦ evalDiscHom hz (sprungH0ApproxPos p a n i j)) atTop
      (nhds (((sprungHnDiscPos p a m).map (evalDiscHom hz) *
        (sprungConstMatrixInvPos p a) ^ m) i j)) := by
    refine tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨m, fun k hmk ↦ ?_⟩)
    simpa using congrFun (congrFun (hconst_from_m k hmk) i) j
  unfold sprungH0MatrixPos
  exact tendsto_nhds_unique htend hev

lemma sprungConstMatrixInvPos_pow_eigenmatrix {a α β : ℂ_[p]}
    (hsum : α + β = a) (hprod : α * β = (p : ℂ_[p])) :
    ∀ k : ℕ,
      (sprungConstMatrixInvPos p a) ^ k * !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹] =
        !![(α⁻¹) ^ k, (β⁻¹) ^ k; -(α⁻¹) ^ (k + 1), -(β⁻¹) ^ (k + 1)] := by
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hα_ne : α ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, mul_zero])
  have hstep : ∀ u w : ℂ_[p],
      sprungConstMatrixInvPos p a * !![u, w; -α⁻¹ * u, -β⁻¹ * w] =
        !![α⁻¹ * u, β⁻¹ * w; -(α⁻¹ * (α⁻¹ * u)), -(β⁻¹ * (β⁻¹ * w))] := by
    intro u w
    ext i j
    fin_cases i <;> fin_cases j
    · simp [sprungConstMatrixInvPos, Matrix.mul_apply, Fin.sum_univ_two, hp_ne]
    · simp [sprungConstMatrixInvPos, Matrix.mul_apply, Fin.sum_univ_two, hp_ne]
    · simp [sprungConstMatrixInvPos, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hprod, ← hsum]; field_simp [hα_ne, hβ_ne]; ring
    · simp [sprungConstMatrixInvPos, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hprod, ← hsum]; field_simp [hα_ne, hβ_ne]; ring
  intro k
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih]
      have h1 := hstep ((α⁻¹) ^ k) ((β⁻¹) ^ k)
      have hfmt :
          !![(α⁻¹) ^ k, (β⁻¹) ^ k; -(α⁻¹) ^ (k + 1), -(β⁻¹) ^ (k + 1)] =
            !![(α⁻¹) ^ k, (β⁻¹) ^ k; -α⁻¹ * (α⁻¹) ^ k, -β⁻¹ * (β⁻¹) ^ k] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']
      rw [hfmt, h1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']

lemma row_mul_sprungHnDiscPos_val_eq_product (a : ℂ_[p])
    {V : SeriesPair p} (hB : Bounded V) (m : ℕ) :
    ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
        sprungHnDiscPos p a m) 0).1 =
      (CuspSigned.product p a V m).1 ∧
    ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
        sprungHnDiscPos p a m) 1).1 =
      (CuspSigned.product p a V m).2 := by
  induction m with
  | zero =>
      have hV1 : (boundedFirstToDisc hB).1 = V.1 := rfl
      have hV2 : (boundedSecondToDisc hB).1 = V.2 := rfl
      constructor
      · simp [sprungHnDiscPos, sprungYtildePos, vecMul, dotProduct, Fin.sum_univ_two,
          CuspSigned.product, hV1, hV2]
      · simp [sprungHnDiscPos, sprungYtildePos, vecMul, dotProduct, Fin.sum_univ_two,
          CuspSigned.product, hV1, hV2]
        ring
  | succ m ih =>
      let r : Fin 2 → OpenUnitDiscSeries ℂ_[p] :=
        ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ* sprungHnDiscPos p a m
      have hvec_mul :
          ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
              (sprungHnDiscPos p a m * sprungStepDiscPos p a m) =
            r ᵥ* sprungStepDiscPos p a m :=
        (Matrix.vecMul_vecMul _ _ _).symm
      change ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          (sprungHnDiscPos p a m * sprungStepDiscPos p a m)) 0).1 = _ ∧
        ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          (sprungHnDiscPos p a m * sprungStepDiscPos p a m)) 1).1 = _
      rw [hvec_mul]
      have ih0 : (r 0).1 = (CuspSigned.product p a V m).1 := ih.1
      have ih1 : (r 1).1 = (CuspSigned.product p a V m).2 := ih.2
      constructor
      · simp [sprungStepDiscPos, vecMul, dotProduct, Fin.sum_univ_two, CuspSigned.product]
        rw [ih0, ih1]; ring
      · simp [sprungStepDiscPos, vecMul, dotProduct, Fin.sum_univ_two, CuspSigned.product,
          sprungPhiSeries, SignedReciprocity.geom]
        rw [ih0]; ring

/-- Rigid-analytic `sprungLogMatrixPos` evaluation predicate for `V` against `F` at positive slope
`‖a‖ < 1` and Frobenius roots `(α, β)`. -/
def RigidLogInterpolationPos
    (F : Table p ℂ) (ι : ℂ →+* ℂ_[p]) {a : ℂ_[p]} (ha_lt : ‖a‖ < 1)
    (α β : ℂ_[p]) (V : SeriesPair p) : Prop :=
  ∃ hB : Bounded V,
    ∀ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))) (hu : IsUnit u_idx),
      let hs := root_small
        (((FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective).pow_eq_one)
      ![evalDiscHom hs (boundedFirstToDisc hB),
          evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
          (sprungLogMatrixPos p ha_lt α β).map (evalDiscHom hs) =
        ![(α⁻¹) ^ (n + 1 + sprungCExp p) * ι (FrickeInterpolation.dft (F (n + 1)) u_idx),
          (β⁻¹) ^ (n + 1 + sprungCExp p) * ι (FrickeInterpolation.dft (F (n + 1)) u_idx)]

/-- **Two-Way (`↔`) Primitive-Root Evaluation Equivalence for Positive-Slope `Log_{α,β}(1 + X)`**:
for any `a : ℂ_[p]` with `‖a‖ < 1` and distinct roots `α, β ∈ ℂ_[p]` of `Y^2 - a Y + p = 0`,
`InterpolationPos F ι a V` is equivalent to evaluation against `sprungLogMatrixPos` at all
primitive `p^{n+1}`-th roots of unity. -/
theorem rigid_sprungLogMatrixPos_bounded_interpolation_iff
    {a : ℂ_[p]} (ha_lt : ‖a‖ < 1)
    {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {V : SeriesPair p}
    {α β : ℂ_[p]} (hsum : α + β = a) (hprod : α * β = (p : ℂ_[p])) (hdiff : α ≠ β) :
    CompactAlgebraicIntegerLift.InterpolationPos F ι a V ↔
      RigidLogInterpolationPos F ι ha_lt α β V := by
  unfold RigidLogInterpolationPos
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hα_ne : α ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, mul_zero])
  have hmap_const : ∀ {z : ℂ_[p]} (hs : ‖z - 1‖ < 1) (M : Matrix (Fin 2) (Fin 2) ℂ_[p]),
      (M.map (discC (K := ℂ_[p]))).map (evalDiscHom hs) = M := by
    intro z hs M; ext i j; simp
  have hlog_eval : ∀ (n : ℕ) (z : ℂ_[p]) (hz : IsPrimitiveRoot z (p ^ (n + 1))),
      let hs := root_small hz.pow_eq_one
      (sprungLogMatrixPos p ha_lt α β).map (evalDiscHom hs) =
        (sprungHnDiscPos p a (n + 1)).map (evalDiscHom hs) *
          !![(α⁻¹) ^ (n + 1 + sprungCExp p), (β⁻¹) ^ (n + 1 + sprungCExp p);
             -(α⁻¹) ^ (n + 1 + sprungCExp p + 1), -(β⁻¹) ^ (n + 1 + sprungCExp p + 1)] := by
    intro n z hz hs
    unfold sprungLogMatrixPos sprungHMatrixPos
    rw [matrix_map_ringHom_mul (evalDiscHom hs), matrix_map_ringHom_mul (evalDiscHom hs),
      hmap_const hs, hmap_const hs,
      evalDisc_sprungH0MatrixPos_of_pow_eq_one ha_lt hz.pow_eq_one hs]
    have hpow_comb :
        ((sprungHnDiscPos p a (n + 1)).map (evalDiscHom hs) *
            (sprungConstMatrixInvPos p a) ^ (n + 1)) *
          (sprungConstMatrixInvPos p a) ^ sprungCExp p *
          !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹] =
        (sprungHnDiscPos p a (n + 1)).map (evalDiscHom hs) *
          ((sprungConstMatrixInvPos p a) ^ (n + 1 + sprungCExp p) *
            !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]) := by
      rw [pow_add (sprungConstMatrixInvPos p a) (n + 1) (sprungCExp p)]
      simp only [Matrix.mul_assoc]
    rw [hpow_comb, sprungConstMatrixInvPos_pow_eigenmatrix hsum hprod (n + 1 + sprungCExp p)]
  have hrow_disc_eval : ∀ (hB : Bounded V) (n : ℕ) {z : ℂ_[p]} (hs : ‖z - 1‖ < 1),
      ![evalDiscHom hs (boundedFirstToDisc hB), evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
          (sprungHnDiscPos p a (n + 1)).map (evalDiscHom hs) =
        ![evalDiscHom hs ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
            sprungHnDiscPos p a (n + 1)) 0),
          evalDiscHom hs ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
            sprungHnDiscPos p a (n + 1)) 1)] := by
    intro hB n z hs
    ext j
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  constructor
  · rintro ⟨hB, hAt⟩
    refine ⟨hB, fun n u_idx hu ↦ ?_⟩
    have hz : IsPrimitiveRoot (ι (ZMod.stdAddChar u_idx)) (p ^ (n + 1)) :=
      (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
    let hs := root_small hz.pow_eq_one
    dsimp only
    rw [hlog_eval n _ hz, ← Matrix.vecMul_vecMul, hrow_disc_eval hB n hs]
    let R := ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
      sprungHnDiscPos p a (n + 1)
    obtain ⟨hr0, hr1⟩ := row_mul_sprungHnDiscPos_val_eq_product a hB (n + 1)
    obtain ⟨h1, h2⟩ := hAt n u_idx hu
    rw [← hr0, cuspSignedAt_iff_evalDiscHom (R 0) hs] at h1
    rw [← hr1, cuspSignedAt_iff_evalDiscHom (R 1) hs] at h2
    change ![evalDiscHom hs (R 0), evalDiscHom hs (R 1)] ᵥ* _ = _
    rw [h1, h2]
    ext j
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, mul_comm]
  · rintro ⟨hB, hlog⟩
    refine ⟨hB, fun n u_idx hu ↦ ?_⟩
    have hz : IsPrimitiveRoot (ι (ZMod.stdAddChar u_idx)) (p ^ (n + 1)) :=
      (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
    let hs := root_small hz.pow_eq_one
    have heq := hlog n u_idx hu
    dsimp only at heq
    rw [hlog_eval n _ hz, ← Matrix.vecMul_vecMul, hrow_disc_eval hB n hs] at heq
    let R := ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
      sprungHnDiscPos p a (n + 1)
    let k := n + 1 + sprungCExp p
    let u₁ := evalDiscHom hs (R 0)
    let u₂ := evalDiscHom hs (R 1)
    let Fz := ι (FrickeInterpolation.dft (F (n + 1)) u_idx)
    have hc0 : u₁ * (α⁻¹) ^ k + u₂ * (-(α⁻¹) ^ (k + 1)) = (α⁻¹) ^ k * Fz := by
      simpa [u₁, u₂, Fz, R, k, vecMul, dotProduct, Fin.sum_univ_two] using congrFun heq 0
    have hc1 : u₁ * (β⁻¹) ^ k + u₂ * (-(β⁻¹) ^ (k + 1)) = (β⁻¹) ^ k * Fz := by
      simpa [u₁, u₂, Fz, R, k, vecMul, dotProduct, Fin.sum_univ_two] using congrFun heq 1
    have hαk_ne : (α⁻¹) ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero hα_ne)
    have hβk_ne : (β⁻¹) ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero hβ_ne)
    have heqα : u₁ - α⁻¹ * u₂ = Fz := by
      apply mul_left_cancel₀ hαk_ne
      calc (α⁻¹) ^ k * (u₁ - α⁻¹ * u₂)
          = u₁ * (α⁻¹) ^ k + u₂ * (-(α⁻¹) ^ (k + 1)) := by rw [pow_succ']; ring
        _ = (α⁻¹) ^ k * Fz := hc0
    have heqβ : u₁ - β⁻¹ * u₂ = Fz := by
      apply mul_left_cancel₀ hβk_ne
      calc (β⁻¹) ^ k * (u₁ - β⁻¹ * u₂)
          = u₁ * (β⁻¹) ^ k + u₂ * (-(β⁻¹) ^ (k + 1)) := by rw [pow_succ']; ring
        _ = (β⁻¹) ^ k * Fz := hc1
    have hdiff_inv : α⁻¹ - β⁻¹ ≠ 0 :=
      sub_ne_zero.mpr fun hinv ↦ hdiff (inv_injective hinv)
    have hu₂ : u₂ = 0 := by
      have hsub : (β⁻¹ - α⁻¹) * u₂ = 0 := by linear_combination heqα - heqβ
      have hba : β⁻¹ - α⁻¹ ≠ 0 := fun h0 ↦ hdiff_inv (by linear_combination -h0)
      exact (mul_eq_zero.mp hsub).resolve_left hba
    have hu₁ : u₁ = Fz := by rw [hu₂, mul_zero, sub_zero] at heqα; exact heqα
    obtain ⟨hr0, hr1⟩ := row_mul_sprungHnDiscPos_val_eq_product a hB (n + 1)
    rw [← hr0, cuspSignedAt_iff_evalDiscHom (R 0) hs,
      ← hr1, cuspSignedAt_iff_evalDiscHom (R 1) hs]
    exact ⟨hu₁, hu₂⟩

end PositiveSlopeRigidSprungLog

/-! ## Section 4: Exact Step-Matrix Evaluation Identity Between `CuspSigned.product` and
  `UniformValuation.P` -/

namespace StepMatrixToCuspSignedBridge

variable {p : ℕ} [Fact p.Prime]

open PositiveSlopeRigidSprungLog

lemma evalDiscHom_neg_eq_tailValue {g : OpenUnitDiscSeries ℂ_[p]} {z : ℂ_[p]} (hs : ‖z - 1‖ < 1) :
    TailEstimate.value z (fun k ↦ coeff k (-g.1)) = -evalDiscHom hs g := by
  have h1 : CuspSigned.At z (-g).1 (evalDiscHom hs (-g)) :=
    (summable_evalDisc (-g) hs).hasSum
  have h2 : (-g).1 = -g.1 := rfl
  rw [h2, map_neg] at h1
  unfold TailEstimate.value TailEstimate.term
  exact h1.tsum_eq

/-- Exact `2 × 2` matrix evaluation identity linking `sprungHnDiscPos` at `z - 1` to
`SprungStepValuation.product a 1 n z` for all `n ≥ 0` and `‖z - 1‖ < 1`. -/
lemma eval_row_sprungHnDiscPos_eq_vecMul_stepProduct (a : ℂ_[p])
    {V : SeriesPair p} (hB : Bounded V) {z : ℂ_[p]} (hs : ‖z - 1‖ < 1) (n : ℕ) :
    ![-evalDiscHom hs (boundedFirstToDisc hB), -evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
        SprungStepValuation.product a 1 n z =
      ![evalDiscHom hs ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          sprungHnDiscPos p a (n + 1)) 0),
        evalDiscHom hs ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          sprungHnDiscPos p a n) 0)] := by
  let u_eval (m : ℕ) : ℂ_[p] :=
    evalDiscHom hs ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
      sprungHnDiscPos p a m) 0)
  change ![-evalDiscHom hs (boundedFirstToDisc hB), -evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
      SprungStepValuation.product a 1 n z = ![u_eval (n + 1), u_eval n]
  have hu0 : u_eval 0 = -evalDiscHom hs (boundedSecondToDisc hB) := by
    have h0 : ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
        sprungHnDiscPos p a 0) 0) = -boundedSecondToDisc hB := by
      apply Subtype.ext
      rw [(row_mul_sprungHnDiscPos_val_eq_product a hB 0).1]
      rfl
    dsimp [u_eval]; rw [h0, map_neg]
  have hu1 : u_eval 1 = -evalDiscHom hs (boundedFirstToDisc hB) := by
    have h1 : ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
        sprungHnDiscPos p a 1) 0) = -boundedFirstToDisc hB := by
      apply Subtype.ext
      rw [(row_mul_sprungHnDiscPos_val_eq_product a hB 1).1]
      change C a * (-V.2) - (V.1 - C a * V.2) = -V.1
      ring
    dsimp [u_eval]; rw [h1, map_neg]
  have hphi_eval : ∀ k : ℕ,
      evalDiscHom hs (sprungPhiDisc (K := ℂ_[p]) p k) = RootValues.phi p (z ^ (p ^ k)) := by
    intro k
    unfold sprungPhiDisc RootValues.phi
    rw [map_sum]
    have h1x : evalDiscHom hs (1 + discX ℂ_[p]) = z := by
      rw [map_add, map_one, evalDiscHom_X]; ring
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, h1x, pow_mul]
  have hstep_u : ∀ k : ℕ,
      ![u_eval (k + 1), u_eval k] ᵥ* SprungStepValuation.step a 1 (z ^ (p ^ k)) =
        ![u_eval (k + 2), u_eval (k + 1)] := by
    intro k
    let Rk := ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ* sprungHnDiscPos p a k
    let Rk1 := ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ* sprungHnDiscPos p a (k + 1)
    have hRk1 : Rk1 = Rk ᵥ* sprungStepDiscPos p a k :=
      (Matrix.vecMul_vecMul _ _ _).symm
    have hRk2 : (![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ* sprungHnDiscPos p a (k + 2)) =
        Rk1 ᵥ* sprungStepDiscPos p a (k + 1) :=
      (Matrix.vecMul_vecMul _ _ _).symm
    have hu_k1_1 : evalDiscHom hs (Rk1 1) = RootValues.phi p (z ^ (p ^ k)) * u_eval k := by
      have hcomp : Rk1 1 = Rk 0 * sprungPhiDisc (K := ℂ_[p]) p k := by
        rw [hRk1]; simp [sprungStepDiscPos, vecMul, dotProduct, Fin.sum_univ_two]
      rw [hcomp, map_mul, hphi_eval k, mul_comm]
    have hu_k2_0 :
        u_eval (k + 2) = a * u_eval (k + 1) - RootValues.phi p (z ^ (p ^ k)) * u_eval k := by
      have hcomp : ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          sprungHnDiscPos p a (k + 2)) 0) = Rk1 0 * discC a - Rk1 1 := by
        rw [hRk2]
        simp only [Matrix.cons_val_zero, sprungStepDiscPos, vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      dsimp [u_eval]
      rw [hcomp, map_sub, map_mul, evalDiscHom_C, hu_k1_1, mul_comm]
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, SprungStepValuation.step, vecMul, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
      rw [hu_k2_0]; ring
    · simp [SprungStepValuation.step, vecMul, dotProduct, Fin.sum_univ_two]
  have hprod_right : ∀ (k : ℕ) (w : ℂ_[p]),
      SprungStepValuation.product a 1 (k + 1) w =
        SprungStepValuation.product a 1 k w * SprungStepValuation.step a 1 (w ^ (p ^ k)) := by
    intro k
    induction k with
    | zero => intro w; simp [SprungStepValuation.product]
    | succ k ih =>
        intro w
        calc SprungStepValuation.product a 1 (k + 2) w
            = SprungStepValuation.step a 1 w * SprungStepValuation.product a 1 (k + 1) (w ^ p) := rfl
          _ = SprungStepValuation.step a 1 w *
                (SprungStepValuation.product a 1 k (w ^ p) *
                  SprungStepValuation.step a 1 ((w ^ p) ^ (p ^ k))) := by rw [ih (w ^ p)]
          _ = (SprungStepValuation.step a 1 w * SprungStepValuation.product a 1 k (w ^ p)) *
                SprungStepValuation.step a 1 (w ^ (p ^ (k + 1))) := by
              rw [Matrix.mul_assoc, ← pow_mul, ← pow_succ']
          _ = SprungStepValuation.product a 1 (k + 1) w *
                SprungStepValuation.step a 1 (w ^ (p ^ (k + 1))) := rfl
  induction n with
  | zero =>
      rw [show SprungStepValuation.product a 1 0 z = 1 from rfl, Matrix.vecMul_one, hu0, hu1]
  | succ n ih =>
      rw [hprod_right n z, ← Matrix.vecMul_vecMul, ih, hstep_u n]

/-- **Exact Evaluation Identity Between `UniformValuation.P` and `InterpolationPos`**:
for any `InterpolationPos F ι a V`, at every level `n ≥ 0` and every unit `u_idx ∈ (ℤ/p^{n+1}ℤ)^×`
(`z = ι(e(u_idx / p^{n+1}))`),
`UniformValuation.P a 1 z n (coeff · (-V.1)) (coeff · (-V.2)) = ι (dft (F (n + 1)) u_idx)`. -/
theorem uniformValuationP_eq_dft_of_interpolationPos
    {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {a : ℂ_[p]} {V : SeriesPair p}
    (hI : CompactAlgebraicIntegerLift.InterpolationPos F ι a V)
    (n : ℕ) (u_idx : ZMod (p ^ (n + 1))) (hu : IsUnit u_idx) :
    UniformValuation.P a 1 (ι (ZMod.stdAddChar u_idx)) n
        (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) =
      ι (FrickeInterpolation.dft (F (n + 1)) u_idx) := by
  obtain ⟨hB, hAt⟩ := hI
  let z := ι (ZMod.stdAddChar u_idx)
  have hz : IsPrimitiveRoot z (p ^ (n + 1)) :=
    (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
  have hs : ‖z - 1‖ < 1 := root_small hz.pow_eq_one
  have hrow := congrFun (eval_row_sprungHnDiscPos_eq_vecMul_stepProduct a hB hs n) 0
  dsimp only [Matrix.cons_val_zero] at hrow
  have hf_val : TailEstimate.value z (fun k ↦ coeff k (-V.1)) =
      -evalDiscHom hs (boundedFirstToDisc hB) :=
    evalDiscHom_neg_eq_tailValue (g := boundedFirstToDisc hB) hs
  have hg_val : TailEstimate.value z (fun k ↦ coeff k (-V.2)) =
      -evalDiscHom hs (boundedSecondToDisc hB) :=
    evalDiscHom_neg_eq_tailValue (g := boundedSecondToDisc hB) hs
  have hP_lhs : UniformValuation.P a 1 z n (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) =
      (![-evalDiscHom hs (boundedFirstToDisc hB), -evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
        SprungStepValuation.product a 1 n z) 0 := by
    unfold UniformValuation.P UniformWeights.top UniformWeights.bot
    rw [hf_val, hg_val]
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  rw [hP_lhs, hrow]
  obtain ⟨hr0, _⟩ := row_mul_sprungHnDiscPos_val_eq_product a hB (n + 1)
  have h1 := (hAt n u_idx hu).1
  rw [← hr0, cuspSignedAt_iff_evalDiscHom _ hs] at h1
  exact h1

end StepMatrixToCuspSignedBridge

/-! ## Section 5: Canonical Unit Charts for All Primes `p ≥ 2` and Algebraic-Integer Hecke
  Eigenforms on `CuspForm (CongruenceSubgroup.Gamma0 N) 2` -/

namespace AlgebraicEigenformPositiveSlope

open CongruenceSubgroup UpperHalfPlane
open CompactAlgebraicIntegerLift PositiveSlopeRigidSprungLog StepMatrixToCuspSignedBridge

/-- Canonical base exponent `c(p)` (`2` at `p = 2`, `1` at odd primes `p ≥ 3`). -/
def canonicalC (p : ℕ) : ℕ := if p = 2 then 2 else 1

/-- Canonical pro-`p` unit generator `g(p) = 1 + p^{c(p)}` (`5` at `p = 2`, `1 + p` at `p ≥ 3`). -/
def canonicalG (p : ℕ) : ℕ := 1 + p ^ canonicalC p

lemma binomial_lte_all_primes (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ r : ℕ, (canonicalG p) ^ (p ^ n) = 1 + p ^ (canonicalC p + n) * (1 + p * r) := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    simpa [canonicalG, canonicalC] using
      FrickeInterpolation.binomial (p := 2) (c := 2) (Or.inl ⟨rfl, rfl⟩) n
  · have hc : canonicalC p = 1 := by simp [canonicalC, hp2]
    have hg : canonicalG p = 1 + p := by simp [canonicalG, hc]
    rw [hc, hg]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
        obtain ⟨r, hr⟩ := ih
        rw [pow_succ p n, pow_mul, hr]
        let M : ℕ := p ^ (1 + n) * (1 + p * r)
        have hexp : (1 + M) ^ p =
            1 + p * M + ∑ j ∈ ((Finset.range (p + 1)).erase 0).erase 1, p.choose j * M ^ j := by
          rw [add_comm 1 M, add_pow]
          have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
          rw [← Finset.add_sum_erase _ _ h0]
          have h1 : (1 : ℕ) ∈ (Finset.range (p + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨Nat.one_ne_zero, Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.add_sum_erase _ _ h1]
          simp only [pow_zero, Nat.choose_zero_right, one_pow, mul_one, pow_one,
            Nat.choose_one_right, add_assoc]
          congr 2
          · simp [mul_comm]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [mul_comm]
        have hdvd_tail :
            p ^ (3 + n) ∣ ∑ j ∈ ((Finset.range (p + 1)).erase 0).erase 1, p.choose j * M ^ j := by
          refine Finset.dvd_sum fun j hj ↦ ?_
          have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj2 : 2 ≤ j := by omega
          by_cases hjeq2 : j = 2
          · subst hjeq2
            have hdvd_ch : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) (by omega)
            have hdvd_M2 : p ^ (2 + 2 * n) ∣ M ^ 2 := by
              dsimp [M]
              rw [mul_pow, ← pow_mul, show (1 + n) * 2 = 2 + 2 * n by omega]
              exact dvd_mul_right _ _
            have hmul : p * p ^ (2 + 2 * n) ∣ p.choose 2 * M ^ 2 := mul_dvd_mul hdvd_ch hdvd_M2
            rw [← pow_succ'] at hmul
            exact dvd_trans (pow_dvd_pow p (by omega)) hmul
          · have hj3 : 3 ≤ j := by omega
            have hdvd_Mj : p ^ ((1 + n) * j) ∣ M ^ j := by
              dsimp [M]; rw [mul_pow, ← pow_mul]; exact dvd_mul_right _ _
            have hle : 3 + n ≤ (1 + n) * j := by
              calc 3 + n ≤ 3 + 3 * n := by omega
                _ = (1 + n) * 3 := by ring
                _ ≤ (1 + n) * j := Nat.mul_le_mul_left (1 + n) hj3
            exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p hle) hdvd_Mj) _
        obtain ⟨q_tail, hq_tail⟩ := hdvd_tail
        refine ⟨r + q_tail, ?_⟩
        change (1 + M) ^ p = 1 + p ^ (1 + (n + 1)) * (1 + p * (r + q_tail))
        rw [hexp, hq_tail]
        dsimp [M]
        rw [show 3 + n = (2 + n) + 1 by omega, show 1 + (n + 1) = 2 + n by omega,
          pow_succ p (2 + n), show 2 + n = (1 + n) + 1 by omega, pow_succ' p (1 + n)]
        ring

/-- Every prime `p ≥ 2` admits the canonical pro-`p` LTE unit chart `(canonicalC p, canonicalG p)`. -/
theorem canonical_chart_all_primes (p : ℕ) [Fact p.Prime] :
    FrickeInterpolation.Chart p (canonicalC p) (canonicalG p) := by
  intro n
  have hp := Fact.out (p := p.Prime)
  have h1 : (↑(canonicalG p) : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n) = 1 := by
    rw [← Nat.cast_pow, (binomial_lte_all_primes p n).choose_spec]
    simp
  apply IsPrimitiveRoot.iff_orderOf.mpr
  obtain ⟨k, _, e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
  by_cases he : k = n
  · rwa [he] at e
  have h0 := orderOf_dvd_iff_pow_eq_one.mp
    (show orderOf (↑(canonicalG p) : ZMod (p ^ (canonicalC p + n))) ∣ p ^ k by rw [e])
  obtain ⟨r, hr⟩ := binomial_lte_all_primes p k
  rw [← Nat.cast_pow, hr, Nat.cast_add, Nat.cast_one, add_eq_left,
    ZMod.natCast_eq_zero_iff] at h0
  have h2 := dvd_trans (pow_dvd_pow p (show canonicalC p + k + 1 ≤ canonicalC p + n by omega)) h0
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h2
  have h3 := (Nat.dvd_add_left (dvd_mul_right p r)).mp h2
  exact False.elim (hp.not_dvd_one h3)

/-- At `p ∈ {2, 3}`, `(canonicalC p)` satisfies `FrickeInterpolation.Small p (canonicalC p)`. -/
lemma small_canonicalC {p : ℕ} (hp : p = 2 ∨ p = 3) :
    FrickeInterpolation.Small p (canonicalC p) := by
  rcases hp with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Intrinsic cyclotomic modular-symbol table attached to `f : CuspForm (Gamma0 N) 2` under
Fricke eigenvalue `w`, parity sign `e`, and unit chart `(c, g)`. -/
abbrev cuspSymbolTable (p N : ℕ) [Fact p.Prime] [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (w e : ℂ) (g c : ℕ) : Table p ℂ :=
  PeriodLift.cuspTable p (FrickeForms.coeffs f) (FrickeForms.kappa N) w e N g c

/-- Equivalence between textbook Fourier growth `‖c_m(f)‖^8 ≤ C^8 · m^5` on `qExpansion 1 f` and
`SplitSymbol.Coeff (FrickeForms.coeffs f) C`. -/
lemma coeff_of_qExpansion_growth {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} {C : ℝ}
    (hC : 0 < C)
    (hnorm : coeff 1 (qExpansion 1 f) = 1)
    (hgrow : ∀ m : ℕ, m ≠ 0 → ‖coeff m (qExpansion 1 f)‖ ^ 8 ≤ C ^ 8 * (m : ℝ) ^ 5) :
    SplitSymbol.Coeff (FrickeForms.coeffs f) C := by
  refine ⟨hC, ?_, ?_⟩
  · unfold FrickeForms.coeffs
    rw [Nat.zero_add, hnorm, Nat.cast_zero, zero_add, div_one]
  · intro n
    unfold FrickeForms.coeffs
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnorm_den : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      have h1 : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
      rw [← h1, Complex.norm_natCast]
      push_cast; rfl
    rw [norm_div, hnorm_den, div_pow]
    have hm := hgrow (n + 1) (Nat.succ_ne_zero n)
    rw [Nat.cast_add, Nat.cast_one] at hm
    have hpow8 : (((n : ℝ) + 1) ^ 8)⁻¹ * ((n : ℝ) + 1) ^ 3 = (((n : ℝ) + 1) ^ 5)⁻¹ := by
      field_simp [hn1_pos.ne']
    calc ‖coeff (n + 1) (qExpansion 1 f)‖ ^ 8 / ((n : ℝ) + 1) ^ 8 * ((n : ℝ) + 1) ^ 3
        = ‖coeff (n + 1) (qExpansion 1 f)‖ ^ 8 * ((((n : ℝ) + 1) ^ 8)⁻¹ * ((n : ℝ) + 1) ^ 3) := by
          rw [div_eq_mul_inv, mul_assoc]
      _ = ‖coeff (n + 1) (qExpansion 1 f)‖ ^ 8 * (((n : ℝ) + 1) ^ 5)⁻¹ := by rw [hpow8]
      _ ≤ (C ^ 8 * ((n : ℝ) + 1) ^ 5) * (((n : ℝ) + 1) ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = C ^ 8 := by field_simp [hn1_pos.ne']

/-- Complex-eigenvalue Hecke `T_p` distribution relation on `cuspSymbolTable` directly from the
textbook `qExpansion 1 f` `T_p`-recurrence `c_{p m}(f) = a_p c_m(f) - 1_{p ∣ m} p c_{m / p}(f)`. -/
lemma signed_trace_of_qExpansion_hecke {p N c g : ℕ} [Fact p.Prime] [NeZero N]
    {f : CuspForm (Gamma0 N) 2} {C : ℝ} {w e a_p : ℂ}
    (ha : SplitSymbol.Coeff (FrickeForms.coeffs f) C)
    (hN : ¬ p ∣ N) (H : FrickeInterpolation.Chart p c g)
    (hhecke : ∀ m : ℕ, m ≠ 0 →
      coeff (p * m) (qExpansion 1 f) =
        a_p * coeff m (qExpansion 1 f) -
          if p ∣ m then (p : ℂ) * coeff (m / p) (qExpansion 1 f) else 0) :
    HeckeTrace.Distribution p a_p (cuspSymbolTable p N f w e g c) := by
  have hp : p.Prime := Fact.out
  have hp_C_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpad : ∀ k : ℕ, (p : ℂ) * HeckeTrace.pad (FrickeForms.coeffs f) (p * k) =
      a_p * HeckeTrace.pad (FrickeForms.coeffs f) k -
        if p ∣ k then HeckeTrace.pad (FrickeForms.coeffs f) (k / p) else 0 := by
    intro k
    cases k with
    | zero => simp [HeckeTrace.pad]
    | succ m =>
        have hm_ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
        have hm_C_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
        have hpm_pos : 0 < p * (m + 1) := Nat.mul_pos hp.pos (Nat.succ_pos m)
        obtain ⟨r_pm, hr_pm⟩ := Nat.exists_eq_succ_of_ne_zero hpm_pos.ne'
        have hpad_lhs : (p : ℂ) * HeckeTrace.pad (FrickeForms.coeffs f) (p * (m + 1)) =
            coeff (p * (m + 1)) (qExpansion 1 f) / ((m + 1 : ℕ) : ℂ) := by
          rw [hr_pm]
          change (p : ℂ) * FrickeForms.coeffs f r_pm = coeff (r_pm + 1) (qExpansion 1 f) / ((m + 1 : ℕ) : ℂ)
          unfold FrickeForms.coeffs
          have hcast : ((r_pm : ℂ) + 1) = (p : ℂ) * ((m + 1 : ℕ) : ℂ) := by
            have h1 : r_pm + 1 = p * (m + 1) := hr_pm.symm
            exact_mod_cast h1
          rw [hcast]
          field_simp [hp_C_ne, hm_C_ne]
        have hpad_mid : HeckeTrace.pad (FrickeForms.coeffs f) (m + 1) =
            coeff (m + 1) (qExpansion 1 f) / ((m + 1 : ℕ) : ℂ) := by
          unfold HeckeTrace.pad FrickeForms.coeffs
          push_cast; rfl
        rw [hpad_lhs, hpad_mid, hhecke (m + 1) hm_ne]
        split_ifs with hdvd
        · obtain ⟨q_div, hq_div⟩ := hdvd
          have hq_ne : q_div ≠ 0 := fun h0 ↦ hm_ne (by rw [hq_div, h0, mul_zero])
          have hdiv_eq : (m + 1) / p = q_div := by
            rw [hq_div, Nat.mul_div_cancel_left _ hp.pos]
          rw [hdiv_eq]
          obtain ⟨q_pred, hq_pred⟩ := Nat.exists_eq_succ_of_ne_zero hq_ne
          rw [hq_pred]
          change (a_p * coeff (m + 1) (qExpansion 1 f) - (p : ℂ) * coeff (q_pred + 1) (qExpansion 1 f)) /
              ((m + 1 : ℕ) : ℂ) =
            a_p * (coeff (m + 1) (qExpansion 1 f) / ((m + 1 : ℕ) : ℂ)) -
              FrickeForms.coeffs f q_pred
          unfold FrickeForms.coeffs
          have hm_cast : ((m + 1 : ℕ) : ℂ) = (p : ℂ) * ((q_pred : ℂ) + 1) := by
            have h1 : m + 1 = p * (q_pred + 1) := by rw [hq_div, hq_pred]
            exact_mod_cast h1
          have hqp_ne : (q_pred : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q_pred
          rw [hm_cast]
          field_simp [hp_C_ne, hqp_ne]
        · simp [mul_div_assoc]
  have hk_pos : 0 < FrickeForms.kappa N := FrickeForms.kappa_pos N
  have hdist_piece : ∀ {n : ℕ} (x : ZMod (p ^ (n + 1))),
      ∑ y : ZMod p, HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (HeckeTrace.up x y) =
        a_p * HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) x -
          HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (HeckeTrace.down p n x) := by
    intro n x
    apply (HeckeTrace.orbit_sum ha hk_pos x).unique
    refine (((HeckeTrace.amp_sum ha hk_pos x).mul_left a_p).sub
      (HeckeTrace.down_sum ha hk_pos x)).congr_fun fun j ↦ ?_
    rw [hpad j, sub_mul, mul_assoc]
    rfl
  have hraw_trace : ∀ {n : ℕ} (x : ZMod (p ^ (n + 1))) (hx : IsUnit x),
      ∑ y : ZMod p, FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
          (FrickeInterpolation.fricke N _) (HeckeTrace.up x y) =
        a_p * FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
            (FrickeInterpolation.fricke N _) x -
          FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
            (FrickeInterpolation.fricke N _) (HeckeTrace.down p n x) := by
    intro n x hx
    let fn := fun i ↦ HeckeTrace.inversePoint N (HeckeTrace.up x i)
    have hfn_inj : Function.Injective fn := fun i j he ↦
      HeckeTrace.up_right x
        (HeckeTrace.inverse_inj (HeckeTrace.up_unit hx i) (HeckeTrace.up_unit hx j) hN he)
    have hfn_down : ∀ i : ZMod p, HeckeTrace.down p (n + 1) (fn i) = HeckeTrace.inversePoint N x := by
      intro i; dsimp [fn]; rw [HeckeTrace.inverse_down (HeckeTrace.up_unit hx i) hN, HeckeTrace.down_up]
    change ∑ y : ZMod p, (HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (HeckeTrace.up x y) +
        w * HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (fn y)) =
      a_p * (HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) x +
          w * HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (HeckeTrace.inversePoint N x)) -
        (HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N) (HeckeTrace.down p n x) +
          w * HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N)
            (HeckeTrace.inversePoint N (HeckeTrace.down p n x)))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      HeckeTrace.spread (HeckeTrace.inversePoint N x) fn hfn_inj hfn_down
        (HeckeTrace.piece (FrickeForms.coeffs f) (FrickeForms.kappa N)),
      hdist_piece x, hdist_piece (HeckeTrace.inversePoint N x), HeckeTrace.inverse_down hx hN]
    ring
  intro n x
  unfold cuspSymbolTable PeriodLift.cuspTable FrickeInterpolation.baseValues
    FrickeInterpolation.values FrickeInterpolation.parity
  let fn := fun i ↦ FrickeInterpolation.coord g c (HeckeTrace.up x i)
  have hfn_inj : Function.Injective fn := (H.inj _).comp (HeckeTrace.up_right x)
  have hfn_down : ∀ i : ZMod p,
      HeckeTrace.down p (c + (n + 1)) (fn i) = FrickeInterpolation.coord g c x := by
    intro i; dsimp [fn]; rw [HeckeTrace.chart_down H, HeckeTrace.down_up]
  have hfn_neg_inj : Function.Injective (fun i ↦ -fn i) := neg_injective.comp hfn_inj
  have hfn_neg_down : ∀ i : ZMod p,
      HeckeTrace.down p (c + (n + 1)) (-fn i) = -FrickeInterpolation.coord g c x := by
    intro i; rw [map_neg, hfn_down]
  let RF (k : ℕ) (y : ZMod (p ^ k)) :=
    FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
      (FrickeInterpolation.fricke N _) y
  change ∑ i : ZMod p, (RF _ (fn i) + e * RF _ (-fn i)) =
    a_p * (RF _ (FrickeInterpolation.coord g c x) + e * RF _ (-FrickeInterpolation.coord g c x)) -
      (RF _ (FrickeInterpolation.coord g c (HeckeTrace.down p n x)) +
        e * RF _ (-FrickeInterpolation.coord g c (HeckeTrace.down p n x)))
  erw [Finset.sum_add_distrib, ← Finset.mul_sum,
    HeckeTrace.spread _ _ hfn_inj hfn_down (RF _),
    HeckeTrace.spread _ _ hfn_neg_inj hfn_neg_down (RF _)]
  dsimp [RF]
  erw [hraw_trace _ (H.unit x), hraw_trace _ (H.unit x).neg, map_neg, HeckeTrace.chart_down H]
  ring!

lemma dataPos_reflect {p : ℕ} [Fact p.Prime] {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]}
    {d : ℂ_[p]} {a : O p} {V : Pair p} {u : ℤ_[p]⟦X⟧}
    (h : DataPos F ι d a V) (hr : ∀ n, PeriodLift.Rel F ι u n) :
    Reflection p a (PowerSeries.map (ofZ p) u) V := by
  intro n z hz
  obtain ⟨u_idx, hu, rfl⟩ := as_character ι hz
  rw [map_sub, sub_eq_zero, map_mul]
  change valueO _ _ = valueO _ _ * valueO _ _
  rw [PeriodLift.extend_eval, eval_revO hz.pow_eq_one, ← map_inv₀, ← AddChar.map_neg_eq_inv,
    h n u_idx hu, h n _ hu.neg, hr n u_idx hu]
  ring

/-- Non-triviality equivalence: for a positive-slope bounded signed interpolant `V`, `V ≠ (0, 0)`
holds if and only if `(coeff · (-V.1)) ≠ 0 ∨ (coeff · (-V.2)) ≠ 0`, which holds if and only if at
least one primitive cyclotomic twisted cusp-form sum `dft (F (n + 1)) u_idx` is nonzero. -/
lemma seriesPair_nonvanishing_iff_exists_dft_ne_zero {p : ℕ} [Fact p.Prime]
    {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {a' : ℂ_[p]} (ha_lt : ‖a'‖ < 1)
    {V : SeriesPair p} (hI : InterpolationPos F ι a' V) :
    ((fun k ↦ coeff k (-V.1)) ≠ 0 ∨ (fun k ↦ coeff k (-V.2)) ≠ 0) ↔
      ∃ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx ∧
        FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0 := by
  have hcoeff_iff : ((fun k ↦ coeff k (-V.1)) ≠ 0 ∨ (fun k ↦ coeff k (-V.2)) ≠ 0) ↔ V ≠ 0 := by
    constructor
    · rintro (h1 | h2) hV0
      · apply h1; subst hV0; ext k; simp
      · apply h2; subst hV0; ext k; simp
    · intro hV
      by_contra! hboth
      apply hV
      apply Prod.ext
      · apply neg_eq_zero.mp; ext k; simpa using congrFun hboth.1 k
      · apply neg_eq_zero.mp; ext k; simpa using congrFun hboth.2 k
  rw [hcoeff_iff]
  constructor
  · intro hV_ne
    by_contra! hall0
    apply hV_ne
    have h0_interp : InterpolationPos F ι a' 0 := by
      refine ⟨⟨0, fun _ ↦ by simp⟩, fun n u_idx hu ↦ ?_⟩
      rw [hall0 n u_idx hu, map_zero]
      have hprod0 : ∀ m : ℕ, CuspSigned.product p a' 0 m = (0, 0) := by
        intro m
        induction m with
        | zero => simp [CuspSigned.product]
        | succ m ih => simp [CuspSigned.product, ih]
      rw [hprod0 (n + 1)]
      exact ⟨by simp [CuspSigned.At], by simp [CuspSigned.At]⟩
    exact interpolationPos_unique ha_lt hI h0_interp
  · rintro ⟨n, u_idx, hu, hdft_ne⟩ hV0
    subst hV0
    have heq := uniformValuationP_eq_dft_of_interpolationPos hI n u_idx hu
    have hP0 : UniformValuation.P a' 1 (ι (ZMod.stdAddChar u_idx)) n
        (fun k ↦ coeff k (-(0 : SeriesPair p).1))
        (fun k ↦ coeff k (-(0 : SeriesPair p).2)) = 0 := by
      have hf0 : (fun k ↦ coeff k (-(0 : SeriesPair p).1)) = 0 := by ext k; simp
      have hg0 : (fun k ↦ coeff k (-(0 : SeriesPair p).2)) = 0 := by ext k; simp
      rw [hf0, hg0]
      simp [UniformValuation.P, UniformWeights.top, UniformWeights.bot,
        TailEstimate.value, TailEstimate.term]
    rw [hP0] at heq
    exact ((map_ne_zero ι).mpr hdft_ne) heq.symm

lemma positive_slope_of_norm_lt_one {p : ℕ} [Fact p.Prime] {a' : ℂ_[p]}
    (ha_nz : a' ≠ 0) (ha_lt : ‖a'‖ < 1) :
    0 < RootValues.v a' := by
  have h1 : RootValues.v (1 : ℂ_[p]) < RootValues.v a' :=
    (RootValues.vlt one_ne_zero ha_nz).mpr (by simpa using ha_lt)
  have hv1 : RootValues.v (1 : ℂ_[p]) = 0 := by simp [RootValues.v]
  rwa [hv1] at h1

lemma prediction_P_ne_zero {p n i j : ℕ} [Fact p.Prime] {a e z : ℂ_[p]} {f g : ℕ → ℂ_[p]}
    (h : SprungStepValuation.Prediction p n a e z f g i j) :
    UniformValuation.P a e z n f g ≠ 0 :=
  h.1

/-- Tower-independent finite critical-slope invariant package for any positive-slope `a' ∈ ℂ_[p]`
(`a' ≠ 0`, `‖a'‖ < 1`). -/
def CriticalSlopeInvariantPackage {p : ℕ} [Fact p.Prime] {a' : ℂ_[p]}
    (ha_nz : a' ≠ 0) (ha_lt : ‖a'‖ < 1) : Prop :=
  ∀ Z : SprungStepValuation.Tower p,
    let D := SprungStepValuation.factors Z ha_nz
      (positive_slope_of_norm_lt_one ha_nz ha_lt) (norm_one (α := ℂ_[p]))
    (∀ k' : ℕ, 1 ≤ k' → 2 * RootValues.v D.a = RootValues.depth p k' →
      FiniteInvariant.First D k') ∧
    ∃ k : ℕ,
      FiniteInvariant.First D k ∧
      FiniteInvariant.Growth D k ∧
      (∀ m m' : ℕ,
        FiniteInvariant.offset D k = FrobeniusStep.L p (k + 2 * m + 2) →
        FiniteInvariant.offset D k = FrobeniusStep.L p (k + 2 * m' + 2) → m = m') ∧
      (FiniteInvariant.offset D k = 0 ↔ ∀ m : ℕ, CriticalDichotomy.Tie D (k + 2 * m)) ∧
      (FiniteInvariant.offset D k = 0 ↔ ∃ᶠ m : ℕ in atTop, CriticalDichotomy.Tie D (k + 2 * m)) ∧
      (∀ W : SprungStepValuation.Tower p,
        let DW := SprungStepValuation.factors W ha_nz
          (positive_slope_of_norm_lt_one ha_nz ha_lt) (norm_one (α := ℂ_[p]))
        FiniteInvariant.First DW k ∧ FiniteInvariant.offset DW k = FiniteInvariant.offset D k)

theorem criticalSlopeInvariantPackage_holds {p : ℕ} [Fact p.Prime] {a' : ℂ_[p]}
    (ha_nz : a' ≠ 0) (ha_lt : ‖a'‖ < 1) :
    CriticalSlopeInvariantPackage ha_nz ha_lt := by
  intro Z
  let hs_pos := positive_slope_of_norm_lt_one ha_nz ha_lt
  obtain ⟨k, hk, hgrow, htest1, htest2⟩ :=
    FiniteInvariant.all_slopes Z ha_nz hs_pos (norm_one (α := ℂ_[p]))
  refine ⟨fun _ hk1 hcrit ↦ FiniteInvariant.critical hk1 hcrit,
    k, hk, hgrow, fun _ _ hm hm' ↦ FiniteInvariant.unique_exception hm hm',
    htest1, htest2, fun W ↦ ?_⟩
  exact ⟨hk, (FiniteInvariant.tower_independence Z W ha_nz hs_pos (norm_one (α := ℂ_[p])) hk).symm⟩

/-- Uniform cyclotomic `p`-adic valuation law from compact-coefficient signed interpolation on an
arbitrary abstract symbol table `F : Table p ℂ`. -/
lemma abstract_table_val_law
    {p : ℕ} [Fact p.Prime] {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]} {a' : ℂ_[p]}
    (ha_nz : a' ≠ 0) (ha_lt : ‖a'‖ < 1)
    {V : SeriesPair p} {Λ_per : Set ℂ_[p]} (hΛ_compact : IsCompact Λ_per)
    (hI : InterpolationPos F ι a' V)
    (hΛ_neg1 : ∀ m : ℕ, coeff m (-V.1) ∈ Λ_per)
    (hΛ_neg2 : ∀ m : ℕ, coeff m (-V.2) ∈ Λ_per)
    (hP_eval : ∀ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx →
      UniformValuation.P a' 1 (ι (ZMod.stdAddChar u_idx)) n
        (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) =
          ι (FrickeInterpolation.dft (F (n + 1)) u_idx)) :
    (∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
      FrickeInterpolation.dft (F (m₀ + 1)) u₀ ≠ 0) →
    ∃ (i j N₀ : ℕ),
      ((fun k ↦ coeff k (-V.1)) = 0 ∨ TailEstimate.Leading (fun k ↦ coeff k (-V.1)) i) ∧
      ((fun k ↦ coeff k (-V.2)) = 0 ∨ TailEstimate.Leading (fun k ↦ coeff k (-V.2)) j) ∧
      ∀ n ≥ N₀, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
        FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0 ∧
        SprungStepValuation.Prediction p n a' 1 (ι (ZMod.stdAddChar u_idx))
          (fun k ↦ coeff k (-V.1)) (fun k ↦ coeff k (-V.2)) i j ∧
        ∀ u_idx' : ZMod (p ^ (n + 1)), IsUnit u_idx' →
          RootValues.v (ι (FrickeInterpolation.dft (F (n + 1)) u_idx)) =
            RootValues.v (ι (FrickeInterpolation.dft (F (n + 1)) u_idx')) := by
  intro hex_nz
  have hs_pos : 0 < RootValues.v a' := positive_slope_of_norm_lt_one ha_nz ha_lt
  have hne_pair :
      (fun k ↦ coeff k (-V.1)) ≠ 0 ∨ (fun k ↦ coeff k (-V.2)) ≠ 0 :=
    (seriesPair_nonvanishing_iff_exists_dft_ne_zero ha_lt hI).mpr hex_nz
  obtain ⟨i, j, N₀, hfi, hgj, hval⟩ :=
    valuation_of_isCompact_coeffs ha_nz hs_pos (norm_one (α := ℂ_[p])) hΛ_compact
      hΛ_neg1 hΛ_neg2 hne_pair
  refine ⟨i, j, N₀, hfi, hgj, fun n hn u_idx hu ↦ ?_⟩
  have hz := (FrickeInterpolation.root_char u_idx hu).map_of_injective ι.injective
  obtain ⟨hpred, hunif⟩ := hval n hn _ hz
  have hP_eq := hP_eval n u_idx hu
  have hdft_nz : FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0 := by
    intro h0
    refine prediction_P_ne_zero hpred ?_
    rw [hP_eq, h0, map_zero]
  refine ⟨hdft_nz, hpred, fun u_idx' hu' ↦ ?_⟩
  have hz' := (FrickeInterpolation.root_char u_idx' hu').map_of_injective ι.injective
  rw [← hP_eq, ← hP_eval n u_idx' hu']
  exact hunif _ hz'

/-- Fractional positive-slope simultaneous chromatic nonvanishing and `ℂ_[p]`-linear independence
from reflection coherence and co-final primitive nonvanishing on an abstract table `F : Table p ℂ`. -/
lemma abstract_table_small_law
    {p : ℕ} [Fact p.Prime] {F : Table p ℂ} {ι : ℂ →+* ℂ_[p]}
    {d : ℂ_[p]} (hd : d ≠ 0) {aO : O p} (haO_lt : ‖inc p aO‖ < 1) (haO_ne : aO ≠ 0)
    {U : Pair p} (hU_data : DataPos F ι d aO U)
    {P_small : Prop}
    (hcoh : P_small → ∃ u_mult : ℤ_[p]⟦X⟧, ∀ n, PeriodLift.Rel F ι u_mult n)
    (hprim_small : P_small →
      ∀ j : ℕ, ∃ K_cut : ℕ, ∀ k ≥ K_cut, ∀ n : ℕ, n = 9 + j + 64 * k →
        ∃ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx ∧
          FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0) :
    P_small →
      (upPair d U).1 ≠ 0 ∧ (upPair d U).2 ≠ 0 ∧
      (∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
        PowerSeries.C c₁ * (upPair d U).1 + PowerSeries.C c₂ * (upPair d U).2 ≠ 0) ∧
      ∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
        FrickeInterpolation.dft (F (m₀ + 1)) u₀ ≠ 0 := by
  intro hsmall
  obtain ⟨u_mult, hu_rel⟩ := hcoh hsmall
  have hrefl : Reflection p aO (PowerSeries.map (ofZ p) u_mult) U :=
    dataPos_reflect hU_data hu_rel
  have hhn : ∀ j : ℕ, ∃ k_step : ℕ, BoundedKernel.row p aO U (j + 2 * k_step) ≠ 0 := by
    intro j
    obtain ⟨K_cut, hK_cut⟩ := hprim_small hsmall j
    obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = 9 + j + 64 * K_cut := ⟨9 + j + 64 * K_cut, rfl⟩
    obtain ⟨u_idx, hu_unit, hdft_ne⟩ := hK_cut K_cut (le_refl _) n hn_def
    have hx := mul_ne_zero hd ((map_ne_zero ι).mpr hdft_ne)
    refine ⟨5 + 32 * K_cut, ?_⟩
    rw [show j + 2 * (5 + 32 * K_cut) = n + 1 by omega]
    intro hz0
    apply hx
    have heq := hU_data n u_idx hu_unit
    have hs := root_small
      ((FrickeInterpolation.root_char u_idx hu_unit).map_of_injective ι.injective).pow_eq_one
    have heval0 : valueO (ι (ZMod.stdAddChar u_idx)) (BoundedKernel.row p aO U (n + 1)) = 0 := by
      change evaluateO _ hs (BoundedKernel.row p aO U (n + 1)) = 0
      rw [hz0]
      exact map_zero (evaluateO _ hs)
    exact heq.symm.trans heval0
  obtain ⟨hU1, hU2⟩ :=
    PositiveSlopeRecoveryAndCubic.nonzero_of_norm_lt_one haO_lt haO_ne hrefl hhn
  have hsys : System p aO (PowerSeries.map (ofZ p) u_mult) U :=
    BoundedKernel.reflect_system hrefl
  obtain ⟨r_jet, hr_jet⟩ :=
    PositiveSlopeRecoveryAndCubic.four_of_norm_lt_one haO_lt haO_ne hsys (Or.inl hU1)
  obtain ⟨K0, hK0⟩ := hprim_small hsmall 0
  obtain ⟨m0, hm0_def⟩ : ∃ m0 : ℕ, m0 = 9 + 0 + 64 * K0 := ⟨9 + 0 + 64 * K0, rfl⟩
  obtain ⟨u0, hu0_unit, hdft0_ne⟩ := hK0 K0 (le_refl _) m0 hm0_def
  exact ⟨CuspSigned.lift_ne_zero hd hU1, CuspSigned.lift_ne_zero hd hU2,
    CuspSigned.linear_ne_zero_upPair hd hr_jet,
    m0, u0, hu0_unit, hdft0_ne⟩

end AlgebraicEigenformPositiveSlope

end TruthMines.SprungPositiveSlopeValuations
end
