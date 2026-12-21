module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TruthMines.PerfectCompletenessQPCP.Defs

/-!
# Dummy-Path Majorization and Kernel-Preserving Jordan Reflection Amplification

Establishes the two operator-theoretic pillars of the perfect-completeness adaptive-to-non-adaptive
quantum PCP compiler:

1. **Dummy Maximally-Mixed Path Majorization (`pathOutcomeProb_le_two_pow_mul_dummyPathProb`)**:
   Running the adaptive verifier `V` on a dummy maximally mixed state `(I_2 / 2)^{\otimes M}`
   (realizable with `q` local Bell pairs and **zero** queries to the quantum proof `ξ`) samples
   each distinct query path `wires : Fin q ↪ Fin M` with probability `Q(wires)` satisfying
   `V.pathOutcomeProb ξ wires false ≤ 2 ^ q * Q(wires)` for **every** `M`-qubit density matrix `ξ`.
2. **Kernel-Preserving Jordan Two-Projector Amplification (`jordan_reflection_ker_zero` and
   `jordan_reflection_amplified_lower`)**:
   Given orthogonal projectors `Π_in` and `Π_rej` and a block-encoding unitary `U`, the Jordan
   reflection iterate `W = (2 Π_in - 1) * Uᴴ * (1 - 2 Π_rej) * U` fixes every kernel vector
   (`Π_rej * U * v = 0 ⟹ Π_rej * U * W^K * v = 0` for **every** `K : ℕ`, guaranteeing exact
   `c = 1` completeness regardless of the iteration count `K`), while choosing the integer-threshold
   step count `optimalGroverSteps B` amplifies every positive eigenvalue `λ ∈ [0, B]` of the
   projected rejection operator `(Π_in * Uᴴ * Π_rej * U * Π_in)` to at least `(2 / (9 * B)) * λ`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## Dummy Maximally-Mixed Path Sampling Distribution -/

/-- Maximally mixed `M`-qubit density matrix `2^{-M} • I_{2^M}`. -/
def maximallyMixedState (M : ℕ) : Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  (((1 : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) • (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)

/-- Proof-independent path sampling probability `Q(wires)` obtained by running `V` on the maximally
mixed state (equivalently on `q` local dummy Bell-pair halves). -/
def dummyPathProb {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (wires : Fin q ↪ Fin M) : ℝ :=
  V.pathProb (maximallyMixedState M) wires

/-- Every `M`-qubit density matrix `ξ` has path-rejection probability along `wires` bounded by
`2 ^ q` times the proof-independent dummy path probability `dummyPathProb V wires`. -/
theorem pathOutcomeProb_le_two_pow_mul_dummyPathProb {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ)
    (wires : Fin q ↪ Fin M) :
    V.pathOutcomeProb ξ wires false ≤ (2 : ℝ) ^ q * dummyPathProb V wires := by
  sorry

/-! ## Two-Projector Jordan Reflection Operator and Exact Kernel Invariance -/

/-- Single Jordan/Grover reflection step `W = (2 P_in - 1) * Uᴴ * (1 - 2 P_rej) * U` associated
with initial-workspace projector `P_in`, reject-branch projector `P_rej`, and unitary `U`. -/
def jordanStep {α : Type*} [Fintype α] [DecidableEq α]
    (P_in P_rej U : Matrix α α ℂ) : Matrix α α ℂ :=
  ((2 : ℂ) • P_in - 1) * Uᴴ * (1 - (2 : ℂ) • P_rej) * U

/-- Exact kernel preservation of Jordan reflection amplification: any state `v` lying in the image
of `P_in` (`P_in *ᵥ v = v`) that triggers zero rejection (`(P_rej * U) *ᵥ v = 0`) is fixed by
`(jordanStep P_in P_rej U) ^ K` and continues to trigger **identically zero** rejection after `K`
amplification steps for **every** natural number `K : ℕ` (even if `K` comes from an arbitrary or
noisy path-probability estimate). -/
theorem jordan_reflection_ker_zero {α : Type*} [Fintype α] [DecidableEq α]
    (P_in P_rej U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ)
    (v : α → ℂ) (hv_in : P_in *ᵥ v = v) (hv_ker : (P_rej * U) *ᵥ v = 0) :
    ∀ K : ℕ, (P_rej * U * (jordanStep P_in P_rej U) ^ K) *ᵥ v = 0 := by
  have hstep : jordanStep P_in P_rej U *ᵥ v = v := by
    have hU_unit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have h1 : (Uᴴ * (1 - (2 : ℂ) • P_rej) * U) *ᵥ v = v := by
      calc
        (Uᴴ * (1 - (2 : ℂ) • P_rej) * U) *ᵥ v
            = Uᴴ *ᵥ ((1 - (2 : ℂ) • P_rej) *ᵥ (U *ᵥ v)) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ (U *ᵥ v - (2 : ℂ) • (P_rej *ᵥ (U *ᵥ v))) := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        _ = Uᴴ *ᵥ (U *ᵥ v) := by
              have hrej : P_rej *ᵥ (U *ᵥ v) = 0 := by
                simpa [Matrix.mulVec_mulVec] using hv_ker
              simp [hrej]
        _ = v := by
              rw [Matrix.mulVec_mulVec, hU_unit, Matrix.one_mulVec]
    calc
      jordanStep P_in P_rej U *ᵥ v
          = ((2 : ℂ) • P_in - 1) *ᵥ ((Uᴴ * (1 - (2 : ℂ) • P_rej) * U) *ᵥ v) := by
            unfold jordanStep
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((2 : ℂ) • P_in - 1) *ᵥ v := by rw [h1]
      _ = (2 : ℂ) • (P_in *ᵥ v) - v := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (2 : ℂ) • v - v := by rw [hv_in]
      _ = v := by
            ext i
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
  have hpow : ∀ K : ℕ, ((jordanStep P_in P_rej U) ^ K) *ᵥ v = v := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hstep]
  intro K
  rw [← Matrix.mulVec_mulVec, hpow K]
  exact hv_ker

/-- Integer-threshold Grover iteration schedule `K(N, T, q)` determined purely by integer
comparisons `(2 r + 3)^2 * 2^(q + 1) * N ≤ 2 * T` on `N ∈ {0, …, T}` hits among `T` dummy trials. -/
def integerGroverSteps (q T N : ℕ) : ℕ :=
  if N = 0 then 0
  else
    ((Finset.range (T + 1)).filter fun r =>
      (2 * r + 3) ^ 2 * 2 ^ (q + 1) * N ≤ 2 * T).card

/-- Trigonometric amplification lower bound matching `integerGroverSteps`: for every `N ≥ 1` and
`T ≥ 1`, let `B = min 1 ((2^(q+1) * N : ℝ) / T)` and `K = integerGroverSteps q T N`; then for
every eigenvalue `λ ∈ [0, B]`, `sin((2 K + 1) * arcsin(√λ))^2 ≥ (2 / (9 * B)) * λ`. -/
theorem sin_sq_integerGroverSteps_ge {q T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N)
    {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlamB : lam ≤ min 1 (((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ))) :
    let B := min 1 (((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ))
    let K := integerGroverSteps q T N
    (2 / (9 * B)) * lam ≤
      Real.sin ((2 * (K : ℝ) + 1) * Real.arcsin (Real.sqrt lam)) ^ 2 := by
  sorry

/-- Operator-level Jordan amplification lower bound: for self-adjoint idempotent projectors
`Π_in, Π_rej`, unitary `U`, and positive count `1 ≤ N ≤ T`, if every state in `Im(Π_in)` has
rejection expectation `≤ B = min 1 (2^(q+1) N / T)`, then `K = integerGroverSteps q T N` steps of
`jordanStep Π_in Π_rej U` amplify the rejection operator on `Im(Π_in)` by at least `2 / (9 * B)`. -/
theorem jordan_reflection_amplified_lower {α : Type*} [Fintype α] [DecidableEq α]
    (P_in P_rej U : Matrix α α ℂ)
    (hP_in_idem : P_in * P_in = P_in) (hP_in_herm : P_in.IsHermitian)
    (hP_rej_idem : P_rej * P_rej = P_rej) (hP_rej_herm : P_rej.IsHermitian)
    (hU : U ∈ Matrix.unitaryGroup α ℂ)
    {q T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N)
    (h_norm : ∀ v : α → ℂ, P_in *ᵥ v = v →
      let R := P_in * Uᴴ * P_rej * U * P_in
      (star v ⬝ᵥ (R *ᵥ v)).re ≤
        min 1 (((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ)) * (star v ⬝ᵥ v).re) :
    ∀ ρ : Matrix α α ℂ, IsDensityMatrix ρ → P_in * ρ * P_in = ρ →
      let B := min 1 (((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ))
      let K := integerGroverSteps q T N
      let W := jordanStep P_in P_rej U
      let A_raw := P_rej * U * P_in
      let A_amp := P_rej * U * (W ^ K) * P_in
      (2 / (9 * B)) * (A_rawᴴ * A_raw * ρ).trace.re ≤
        (A_ampᴴ * A_amp * ρ).trace.re := by
  sorry

/-- Elementary Chebyshev concentration for `T` independent Bernoulli(`Q`) dummy trials: whenever
`0 < τ ≤ Q ≤ 1` and `8 ≤ τ * T`, the binomial hit count `N ~ Binomial(T, Q)` falls in the two-sided
multiplicative window `[T * Q / 2, 3 * T * Q / 2]` with probability at least `1 / 2`. -/
theorem chebyshev_binomial_window {T : ℕ} {Q τ : ℝ}
    (hτ : 0 < τ) (hQ : τ ≤ Q) (hQ1 : Q ≤ 1) (hT : 8 ≤ τ * (T : ℝ)) :
    (1 : ℝ) / 2 ≤
      ∑ b : Fin T → Bool,
        (∏ i : Fin T, if b i then Q else (1 - Q)) *
          (if (T : ℝ) * Q / 2 ≤ ((Finset.univ.filter fun i => b i).card : ℝ) ∧
              ((Finset.univ.filter fun i => b i).card : ℝ) ≤ 3 * (T : ℝ) * Q / 2
            then 1 else 0) := by
  sorry

end TruthMines.PerfectCompletenessQPCP
end
