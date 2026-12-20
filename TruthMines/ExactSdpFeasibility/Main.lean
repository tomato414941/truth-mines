module

public import TruthMines.ExactSdpFeasibility.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative Resolution of the Pataki–Touzov Regular Facial Reduction Question

Gábor Pataki and Aleksandr Touzov, *"How Do Exponential Size Solutions Arise in Semidefinite
Programming?"*, *SIAM Journal on Optimization* 34(1):977–1005 (2024), Section 4, p. 1003
(`arXiv:2103.00041v2`), ask whether all semidefinite programs with exponentially large solutions
have the regularized form `(P')` (up to matrix congruence or Definition 2 reformulations), i.e.,
whether large-size solutions in semidefinite programs can always be certified using a regular
facial reduction sequence.

This module proves that the answer is **no**, even for strictly primal-feasible integer
semidefinite programs with entries in `{-2, -1, 0, 1, 2}`, linearly independent constraint
matrices, compact feasible spectrahedra, and strictly positive definite integer dual-orthogonal
witnesses (dual singularity degree `k = 0`), and establishes that the forced doubly-exponential
magnitude of feasible solutions at `k = 0` is instead governed by a doubly-exponential lower
bound on the spectral condition number `λ_max(Y) / λ_min(Y)` of every interior dual-orthogonal
matrix `Y ∈ L^⊥ ∩ S_{++}^n`.
-/

@[expose] public section

namespace TruthMines.ExactSdpFeasibility

open Matrix

private lemma ten_mul_two_pow_le_two_pow_add_four (r : ℕ) :
    10 * 2 ^ r ≤ 2 ^ (r + 4) := by
  rw [pow_add]
  norm_num
  linarith [Nat.zero_le (2 ^ r)]

/-- **Main Counterexample & Dual Condition-Number Theorem (`d`-indexed explicit form)**:
for every `d : ℕ` (tower height `r = d + 2 ≥ 2`), `P = compactKhachiyanSDP d` is an explicit
integer semidefinite program in `m = 3 * (d + 2) + 5` variables and matrix order
`n = 4 * (d + 2) + 7` satisfying simultaneously:

1. All entries of `A_i` and `B` lie in `{-2, -1, 0, 1, 2}` (`EntryBound 2`).
2. Constraint matrices `A_0, ..., A_{m-1}` are linearly independent over `ℝ`.
3. `P` is strictly feasible over `ℤ` (hence over `ℚ` and `ℝ`; primal singularity degree `0`).
4. `P` admits an integer strictly positive definite dual-orthogonal matrix `Y₀ ∈ L^⊥ ∩ S_{++}^n(ℤ)`
   (hence `L ∩ S_+^n(ℝ) = {0}` and dual singularity degree `k = 0`).
5. The real feasible spectrahedron `F(P)` is compact in `ℝ^m`.
6. Every real feasible point `x ∈ F(P)` satisfies the two-sided doubly-exponential bounds
   `∃ i, 2^(2^(d + 1)) ≤ x i` and `∀ i, |x i| ≤ 2^(10 * 2^(d + 2)) ≤ 2^(2^(d + 6))`.
7. Every rational feasible point `q ∈ ℚ^m` has Schrijver / Pataki–Touzov bit-size
   `vecBitSize q ≥ 2^(d + 1) + 3 * m + 1`.
8. **No** affine reformulation `P'` of `P` (and in particular no Pataki–Touzov Definition 2
   reformulation and no congruence transformation) admits a nontrivial regular facial reduction
   sequence.
9. **Every** strictly positive definite dual-orthogonal witness `Y ∈ L^⊥ ∩ S_{++}^n(ℝ)` has
   spectral condition number
   $$\frac{\lambda_{\max}(Y)}{\lambda_{\min}(Y)} \ge \frac{2^{2^{d+1}}}{2 n^2}.$$ -/
theorem compactKhachiyanSDP_main_properties (d : ℕ) :
    let P := compactKhachiyanSDP d
    P.EntryBound 2 ∧
      P.toRealSDP.Indep ∧
      P.StrictlyIntFeasible (strictPrimalIntWitness d) ∧
      P.toRealSDP.StrictlyDualFeasible ((strictDualIntWitness d).map (Int.cast : ℤ → ℝ)) ∧
      P.toRealSDP.TrivialLinearPSDIntersection ∧
      IsCompact P.toRealSDP.feasibleSet ∧
      (∀ x : Fin (numVars d) → ℝ,
        P.toRealSDP.Feasible x →
          (∃ i : Fin (numVars d), (2 : ℝ) ^ (2 ^ (d + 1)) ≤ x i) ∧
            ∀ i : Fin (numVars d), |x i| ≤ (2 : ℝ) ^ (2 ^ (d + 6))) ∧
      (∀ q : Fin (numVars d) → ℚ,
        P.RatFeasible q → 2 ^ (d + 1) + 3 * numVars d + 1 ≤ vecBitSize q) ∧
      (∀ P' : RealSDP (numVars d) (matDim d),
        P.toRealSDP.AffineReformulation P' → ¬ P'.HasNontrivialRegularFacialReduction) ∧
      (∀ (Y : Matrix (Fin (matDim d)) (Fin (matDim d)) ℝ)
          (hY : P.toRealSDP.StrictlyDualFeasible Y),
        ∃ i_min i_max : Fin (matDim d),
          0 < hY.1.isHermitian.eigenvalues i_min ∧
          (2 : ℝ) ^ (2 ^ (d + 1)) / (2 * (matDim d : ℝ) ^ 2) ≤
            hY.1.isHermitian.eigenvalues i_max / hY.1.isHermitian.eigenvalues i_min) := by
  dsimp only
  have hEB := compactKhachiyanSDP_entryBound d
  have hInd := compactKhachiyanSDP_indep d
  have hPrim := compactKhachiyanSDP_strictlyIntFeasible d
  have hDual := compactKhachiyanSDP_strictlyDualFeasible d
  refine ⟨hEB, hInd, hPrim, hDual, hDual.trivialLinearPSDIntersection,
    compactKhachiyanSDP_isCompact_feasibleSet d, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨⟨varEquiv d vW, (compactKhachiyanSDP_lower_bounds d hx).2.1⟩, fun i => ?_⟩
    have hup := compactKhachiyanSDP_upper_bounds d hx i
    have hexp : (2 : ℝ) ^ (10 * 2 ^ (d + 2)) ≤ (2 : ℝ) ^ (2 ^ (d + 6)) := by
      have hle : 10 * 2 ^ (d + 2) ≤ 2 ^ ((d + 2) + 4) :=
        ten_mul_two_pow_le_two_pow_add_four (d + 2)
      simpa [Nat.add_assoc] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    exact hup.trans hexp
  · intro q hq
    exact compactKhachiyanSDP_ratBitSize_lower_bound d hq
  · intro P' href
    exact hDual.not_hasNontrivialRegularFacialReduction_of_affineReformulation href
  · intro Y hY
    have hn_pos : 0 < matDim d := by unfold matDim; omega
    have hB_bound : ∀ a b : Fin (matDim d), |(compactKhachiyanSDP d).toRealSDP.B a b| ≤ (2 : ℝ) := by
      intro a b
      have hb : |((compactKhachiyanSDP d).B a b : ℝ)| ≤ 2 := by
        exact_mod_cast hEB.2 a b
      simpa [IntSDP.toRealSDP] using hb
    have hx_feas : (compactKhachiyanSDP d).toRealSDP.Feasible
        (fun i => (strictPrimalIntWitness d i : ℝ)) :=
      hPrim.feasible
    have htr_low :
        (2 : ℝ) ^ (2 ^ (d + 1)) ≤
          ((compactKhachiyanSDP d).toRealSDP.eval
            (fun i => (strictPrimalIntWitness d i : ℝ))).trace :=
      (compactKhachiyanSDP_lower_bounds d hx_feas).2.2
    obtain ⟨i_min, i_max, hmin_pos, hleft, hright⟩ :=
      dual_spectral_condition_bound hn_pos (by norm_num : (0 : ℝ) ≤ 2) hB_bound hx_feas hY
    refine ⟨i_min, i_max, hmin_pos, ?_⟩
    have hcomb :
        (2 : ℝ) ^ (2 ^ (d + 1)) * hY.1.isHermitian.eigenvalues i_min ≤
          (2 * (matDim d : ℝ) ^ 2) * hY.1.isHermitian.eigenvalues i_max := by
      have h1 :
          (2 : ℝ) ^ (2 ^ (d + 1)) * hY.1.isHermitian.eigenvalues i_min ≤
            ((compactKhachiyanSDP d).toRealSDP.eval
              (fun i => (strictPrimalIntWitness d i : ℝ))).trace *
              hY.1.isHermitian.eigenvalues i_min :=
        mul_le_mul_of_nonneg_right htr_low hmin_pos.le
      exact h1.trans (hleft.trans hright)
    have hden_pos : (0 : ℝ) < 2 * (matDim d : ℝ) ^ 2 := by
      have : (0 : ℝ) < (matDim d : ℝ) := Nat.cast_pos.mpr hn_pos
      positivity
    rw [div_le_div_iff₀ hden_pos hmin_pos]
    linarith

/-- **Uniform Parameterized Counterexample for Every Scale `r ≥ 2`**:
for every integer `r ≥ 2`, there exists an explicit integer semidefinite program
`P : IntSDP (3 * r + 5) (4 * r + 7)` with entries in `{-2, -1, 0, 1, 2}`, linearly independent
constraint matrices, strict integer primal feasibility, compact feasible set, two-sided
doubly-exponential feasible bounds `[2^(2^(r - 1)), 2^(2^(r + 4))]`, rational bit-size at least
`2^(r - 1) + 3 * (3 * r + 5) + 1`, zero dual singularity degree under all Pataki–Touzov
Definition 2 (and affine) reformulations, and doubly-exponential spectral condition number on
every interior dual-orthogonal matrix. -/
theorem pataki_touzov_question_counterexample_family (r : ℕ) (hr : 2 ≤ r) :
    ∃ P : IntSDP (3 * r + 5) (4 * r + 7),
      P.EntryBound 2 ∧
      P.toRealSDP.Indep ∧
      (∃ z : Fin (3 * r + 5) → ℤ, P.StrictlyIntFeasible z) ∧
      (∃ Y₀ : Matrix (Fin (4 * r + 7)) (Fin (4 * r + 7)) ℤ,
        P.toRealSDP.StrictlyDualFeasible (Y₀.map (Int.cast : ℤ → ℝ))) ∧
      P.toRealSDP.TrivialLinearPSDIntersection ∧
      IsCompact P.toRealSDP.feasibleSet ∧
      (∀ x : Fin (3 * r + 5) → ℝ,
        P.toRealSDP.Feasible x →
          (∃ i : Fin (3 * r + 5), (2 : ℝ) ^ (2 ^ (r - 1)) ≤ x i) ∧
            ∀ i : Fin (3 * r + 5), |x i| ≤ (2 : ℝ) ^ (2 ^ (r + 4))) ∧
      (∀ q : Fin (3 * r + 5) → ℚ,
        P.RatFeasible q → 2 ^ (r - 1) + 3 * (3 * r + 5) + 1 ≤ vecBitSize q) ∧
      (∀ P' : RealSDP (3 * r + 5) (4 * r + 7),
        P.toRealSDP.Reformulation P' → ¬ P'.HasNontrivialRegularFacialReduction) ∧
      (∀ P' : RealSDP (3 * r + 5) (4 * r + 7),
        P.toRealSDP.AffineReformulation P' → ¬ P'.HasNontrivialRegularFacialReduction) ∧
      (∀ (Y : Matrix (Fin (4 * r + 7)) (Fin (4 * r + 7)) ℝ)
          (hY : P.toRealSDP.StrictlyDualFeasible Y),
        ∃ i_min i_max : Fin (4 * r + 7),
          0 < hY.1.isHermitian.eigenvalues i_min ∧
          (2 : ℝ) ^ (2 ^ (r - 1)) / (2 * ((4 * r + 7 : ℕ) : ℝ) ^ 2) ≤
            hY.1.isHermitian.eigenvalues i_max / hY.1.isHermitian.eigenvalues i_min) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hmain := compactKhachiyanSDP_main_properties d
  rcases hmain with
    ⟨hEB, hInd, hPrim, hDual, hTriv, hComp, hReal, hRat, hNoAff, hCond⟩
  refine ⟨compactKhachiyanSDP d, hEB, hInd, ⟨strictPrimalIntWitness d, hPrim⟩,
    ⟨strictDualIntWitness d, hDual⟩, hTriv, hComp, ?_, hRat, ?_, hNoAff, ?_⟩
  · intro x hx
    simpa [show d + 2 - 1 = d + 1 by omega, show d + 2 + 4 = d + 6 by omega] using hReal x hx
  · intro P' href
    exact (compactKhachiyanSDP_strictlyDualFeasible d).not_hasNontrivialRegularFacialReduction_of_reformulation href
  · intro Y hY
    simpa [matDim, show d + 2 - 1 = d + 1 by omega] using hCond Y hY

/-- **Asymptotic Negative Resolution of Pataki–Touzov (2024, §4)**:
at arbitrarily large dimensions (`m ≥ N₀`, `n ≥ N₀`), there exist strictly integer-feasible
bounded-coefficient integer SDPs (`EntryBound 2`, linearly independent constraint matrices,
compact feasible set) in which every rational feasible solution requires exponential bit-size
`≥ 2^(m / 6)` and every real feasible solution has doubly-exponential norm `≥ 2^(2^(m / 6))`,
yet **no** congruence transformation, Pataki–Touzov Definition 2 reformulation, or affine
reformulation yields any nontrivial regular facial reduction sequence. -/
theorem asymptotic_counterexample_to_pataki_touzov (N₀ : ℕ) :
    ∃ (m n : ℕ) (P : IntSDP m n),
      N₀ ≤ m ∧
      N₀ ≤ n ∧
      P.EntryBound 2 ∧
      P.toRealSDP.Indep ∧
      (∃ q : Fin m → ℚ, P.StrictlyRatFeasible q) ∧
      IsCompact P.toRealSDP.feasibleSet ∧
      (∀ x : Fin m → ℝ, P.toRealSDP.Feasible x →
        ∃ i : Fin m, (2 : ℝ) ^ (2 ^ (m / 6)) ≤ x i) ∧
      (∀ q : Fin m → ℚ, P.RatFeasible q → 2 ^ (m / 6) ≤ vecBitSize q) ∧
      (∀ P' : RealSDP m n,
        P.toRealSDP.CongruenceReformulation P' → ¬ P'.HasNontrivialRegularFacialReduction) ∧
      (∀ P' : RealSDP m n,
        P.toRealSDP.Reformulation P' → ¬ P'.HasNontrivialRegularFacialReduction) ∧
      (∀ P' : RealSDP m n,
        P.toRealSDP.AffineReformulation P' → ¬ P'.HasNontrivialRegularFacialReduction) := by
  let r : ℕ := N₀ + 3
  have hr : 2 ≤ r := by omega
  obtain ⟨P, hEB, hInd, ⟨z, hz⟩, ⟨Y₀, hDual⟩, _, hComp, hReal, hRat, hNoRef, hNoAff, _⟩ :=
    pataki_touzov_question_counterexample_family r hr
  have hm_div : (3 * r + 5) / 6 ≤ r - 1 := by omega
  refine ⟨3 * r + 5, 4 * r + 7, P, by omega, by omega, hEB, hInd,
    ⟨fun i => (z i : ℚ), hz.strictlyRatFeasible⟩, hComp, ?_, ?_, ?_, hNoRef, hNoAff⟩
  · intro x hx
    obtain ⟨⟨i, hi⟩, _⟩ := hReal x hx
    refine ⟨i, ?_⟩
    have hpow1 : 2 ^ ((3 * r + 5) / 6) ≤ 2 ^ (r - 1) :=
      Nat.pow_le_pow_right (by decide) hm_div
    have hpow2 : (2 : ℝ) ^ (2 ^ ((3 * r + 5) / 6)) ≤ (2 : ℝ) ^ (2 ^ (r - 1)) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpow1
    exact hpow2.trans hi
  · intro q hq
    have hb := hRat q hq
    have hpow1 : 2 ^ ((3 * r + 5) / 6) ≤ 2 ^ (r - 1) :=
      Nat.pow_le_pow_right (by decide) hm_div
    omega
  · intro P' hcong
    exact hDual.not_hasNontrivialRegularFacialReduction_of_congruence hcong

/-- Formal statement of the Pataki–Touzov (2024, §4) regular facial reduction certification
hypothesis: that at least eventually (above any dimension threshold `N₀`), every strictly
rationally feasible integer SDP with entries bounded by `2` whose rational feasible solutions
all have exponential bit-size `≥ 2^(m / 6)` admits a Pataki–Touzov Definition 2 reformulation
carrying a nontrivial regular facial reduction sequence. -/
def PatakiTouzovRegularFacialReductionHypothesis : Prop :=
  ∃ N₀ : ℕ,
    ∀ (m n : ℕ), N₀ ≤ m → N₀ ≤ n →
      ∀ P : IntSDP m n,
        P.EntryBound 2 →
        (∃ q : Fin m → ℚ, P.StrictlyRatFeasible q) →
        (∀ q : Fin m → ℚ, P.RatFeasible q → 2 ^ (m / 6) ≤ vecBitSize q) →
        ∃ P' : RealSDP m n,
          P.toRealSDP.Reformulation P' ∧ P'.HasNontrivialRegularFacialReduction

/-- **Negative Answer to the Pataki–Touzov (2024, §4) Open Question**:
`PatakiTouzovRegularFacialReductionHypothesis` is false. -/
theorem pataki_touzov_regular_facial_reduction_false :
    ¬ PatakiTouzovRegularFacialReductionHypothesis := by
  rintro ⟨N₀, hHyp⟩
  obtain ⟨m, n, P, hm, hn, hEB, _, hStrictRat, _, _, hRat, _, hNoRef, _⟩ :=
    asymptotic_counterexample_to_pataki_touzov N₀
  obtain ⟨P', href, hNontriv⟩ := hHyp m n hm hn P hEB hStrictRat hRat
  exact hNoRef P' href hNontriv

end TruthMines.ExactSdpFeasibility
