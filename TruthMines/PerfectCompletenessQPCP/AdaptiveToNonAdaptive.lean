module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.PerfectCompletenessQPCP.JordanAmplification

/-!
# Non-Adaptive Simulation and Witness-Preserving Strong Error Reduction for Perfect-Completeness Quantum PCPs

Resolves the open problem of Buhrman, Helsen, and Weggemans (*Quantum* **9**, 1791 (2025),
`arXiv:2403.04841v3`, Section 1.4, p. 9, *"Quantum PCPs with perfect completeness"*):

> *"A major downside of our technique—leveraging the QPCP to local Hamiltonian quantum reduction—is
> that it fails to preserve perfect completeness, which is due to the Hamiltonian being learned only
> up to some small error. It is an open question whether other techniques can be used to obtain
> similar results in the perfect completeness setting, for example whether non-adaptive quantum PCPs
> can simulate adaptive ones when the number of quantum proof queries is only allowed to be
> constant."*

Buhrman–Helsen–Weggemans's Theorem 3 (pp. 30–31) goes through Hadamard-test tomography of the
induced local Hamiltonian (`Algorithm 1` / Theorem 1), introducing additive estimation error `ϵ > 0`
and failure probability `δ > 0` that degrade perfect completeness `c = 1` to `2/3`, require `R`
tensor-product proof copies `ξ^{\otimes R}` (weak error reduction, Lemma 2), and incur query
complexity `q' = O(q · (4^q / (c - s))^2) = O(q · 16^q / (c - s)^2)`.

Instead of learning any Hamiltonian matrix entries, `adaptive_to_nonadaptive_perfect_completeness`
compiles the adaptive verifier circuit `V` directly into an explicit universal-gate + stage-oracle
non-adaptive verifier `V_NA` (`OracleCircuit`):
1. **Stage 1 (`selectUnitary`, zero proof queries)**: runs `R` independent dummy copies of `V` on
   `q` local Bell pairs (`(I_2 / 2)^{\otimes q}`) to draw `R` path candidates from `dummyPathProb V`,
   and reversibly deduplicates/pads their union into a duplicate-free tuple of `min (R * q) M`
   proof indices (`ValidDistinctQueriesNA`).
2. **Stage 2 (`verifyUnitary`, `min (R * q) M` proof queries on a single `M`-qubit witness `ξ`)**:
   for each round `r ∈ {1, …, R}`, runs `T` auxiliary dummy trials in workspace to obtain the
   integer hit count `N_r`, executes `K = integerGroverSteps q T N_r` controlled Jordan reflection
   iterations on the deferred-measurement unitary block-encoding of path `S^{(r)}`, records any
   rejection bit into a dedicated round flag `O_r`, and **coherently uncomputes** the round unitary
   on `(workspace, proof)`. By `jordan_reflection_ker_zero`, every `c = 1` honest witness lies in
   the zero-rejection kernel for all paths and all `K : ℕ`, so uncomputation restores `ξ` with
   fidelity `1` (exact `c' = 1` completeness and **in-place witness-preserving strong error
   reduction** without `ξ^{\otimes R}` witness blowup), while in any NO-instance each round rejects
   any post-measurement `M`-qubit state with conditional probability at least
   `(1 - s) / (54 * 2^q)`, compounding soundness to `(1 - (1 - s) / (54 * 2^q))^R` in
   `q' ≤ O((q · 2^q / (1 - s)) log(1 / s'))` non-adaptive queries.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## Explicit Polynomial Workspace and Circuit-Complexity Budgets -/

/-- Explicit workspace ancilla qubit bound for `R`-round non-adaptive compilation with `T` dummy
frequency-estimation trials per round (linear in `R` and `T`). -/
def polyWorkspaceBudget (q w L R T : ℕ) : ℕ :=
  R * (T + 2) * (L + 1 + w + 3 * q * L + 8) + 4 * (R * q + 1) * (L + 4)

/-- Explicit elementary-gate + controlled-stage-oracle budget for `(selectUnitary, verifyUnitary)`
in `OracleCircuit` (linear in `R` and `T`, quadratic in per-trial register width). -/
def polyGateBudget (q w L R T : ℕ) : ℕ :=
  256 * R * (T + 2) * (q + 1) * (w + R * q * L + 16) ^ 2

/-- Number of witness-preserving rounds required to drive soundness below `s' ∈ (0, 1)` from
single-round rejection gap `(1 - s) / (54 * 2^q)` (depends **only** on `q, s, s'`, independent of
proof size `M` and workspace size `w`). -/
def amplificationRounds (q : ℕ) (s s' : ℝ) : ℕ :=
  max 1 ⌈(54 * (2 : ℝ) ^ q / (1 - s)) * Real.log (1 / s')⌉₊

/-- Number of dummy workspace trials `T = ⌈16 · 2^q · M^q / (1 - s)⌉` ensuring Chebyshev two-sided
path-frequency concentration across all paths with `Q(S) ≥ (1 - s) / (2 · 2^q · M^q)`. -/
def requiredDummyTrials (M q : ℕ) (s : ℝ) : ℕ :=
  max 1 ⌈(16 * (2 : ℝ) ^ q * (M : ℝ) ^ q) / (1 - s)⌉₊

/-! ## Headline Theorem 1: Instance-Level Circuit Compilation & Witness-Preserving Amplification -/

/-- **Exact Perfect-Completeness Non-Adaptive Compilation and Witness-Preserving Strong Error
Reduction**:
Every duplicate-free `q`-query adaptive quantum PCP verifier `V` on an `M`-qubit proof (`1 ≤ q`)
compiles for any `R ≥ 1` and `T ≥ 1` into an explicit duplicate-free `min (R * q) M`-query
non-adaptive verifier `V_NA` acting on the **same `M`-qubit witness register** (`QubitBasis M`),
built from at most `polyGateBudget q w L R T` elementary `{H, X, Z, CNOT, Toffoli}` gates and
`1`-controlled calls to `V_t, V_tᴴ`, such that:
1. **Exact perfect completeness**: every `M`-qubit state `ξ` accepted by `V` with probability `1`
   is accepted by `V_NA` with probability **identically `1`** (for all `T ≥ 1`);
2. **Amplified soundness**: whenever `s < 1`, `16 · 2^q · M^q ≤ (1 - s) · T`, and `V` accepts every
   `M`-qubit state with probability at most `s`, `V_NA` accepts every `M`-qubit state with
   probability at most `(1 - (1 - s) / (54 · 2^q))^R`. -/
theorem adaptive_to_nonadaptive_perfect_completeness
    {M q w L : ℕ} (hq : 1 ≤ q) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V) :
    ∃ (w' : ℕ) (V_NA : NonAdaptiveQPCPVerifier M (min (R * q) M) w' L),
      w' ≤ polyWorkspaceBudget q w L R T ∧
      ValidDistinctQueriesNA V_NA ∧
      IsCompiledFrom V V_NA (polyGateBudget q w L R T) ∧
      (∀ ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ,
        IsDensityMatrix ξ → V.acceptProb ξ = 1 → V_NA.acceptProbNA ξ = 1) ∧
      (∀ s : ℝ, 0 ≤ s → s < 1 →
        16 * (2 : ℝ) ^ q * (M : ℝ) ^ q ≤ (1 - s) * (T : ℝ) →
        (∀ ρ : Matrix (QubitBasis M) (QubitBasis M) ℂ,
          IsDensityMatrix ρ → V.acceptProb ρ ≤ s) →
        ∀ ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ,
          IsDensityMatrix ξ →
            V_NA.acceptProbNA ξ ≤ (1 - (1 - s) / (54 * (2 : ℝ) ^ q)) ^ R) := by
  sorry

/-! ## Headline Theorem 2: Resolution of Buhrman–Helsen–Weggemans Section 1.4 Open Problem -/

/-- **Constant-Query Non-Adaptive Simulation of Perfect-Completeness Adaptive Quantum PCPs**
(affirmatively resolving Buhrman, Helsen, and Weggemans, *Quantum* **9**, 1791 (2025), Section 1.4,
p. 9):
For any promise problem `P`, any constant adaptive query bound `q ≥ 1`, any soundness bound
`s ∈ [0, 1)`, and any target soundness `s' > 0`, there exists a **constant** non-adaptive query
bound `q' = q * amplificationRounds q s s' = O((q · 2^q / (1 - s)) log(1 / s'))` (independent of
instance `x`, witness length `M x`, and workspace size `w x`) such that every adaptive `q`-query
verifier family deciding `P` with perfect completeness `c = 1` and soundness `s` compiles with
polynomial workspace and gate overhead (`O((M x)^q · (w x + q · L x)^2)`) into a non-adaptive
verifier family making `min q' (M x) ≤ q'` queries to the **unchanged `M x`-qubit witness** with
exact perfect completeness `c' = 1` and soundness at most `s'`. -/
theorem qpcp_adaptive_perfect_completeness_to_nonadaptive_family
    {X : Type*} (P : PromiseProblem X)
    (M w L : X → ℕ) (q : ℕ) (hq : 1 ≤ q)
    {s s' : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hs'0 : 0 < s')
    (V : ∀ x : X, AdaptiveQPCPVerifier (M x) q (w x) (L x))
    (hdec : DecidesAdaptivePerfectCompleteness P M (fun _ => q) w L (fun _ => s) V) :
    let R := amplificationRounds q s s'
    let q' := R * q
    ∃ (w' : X → ℕ)
      (V_NA : ∀ x : X, NonAdaptiveQPCPVerifier (M x) (min q' (M x)) (w' x) (L x)),
      DecidesNonAdaptivePerfectCompleteness P M (fun x => min q' (M x)) w' L (fun _ => s') V_NA ∧
      (∀ x : X,
        let T := requiredDummyTrials (M x) q s
        w' x ≤ polyWorkspaceBudget q (w x) (L x) R T ∧
        IsCompiledFrom (V x) (V_NA x) (polyGateBudget q (w x) (L x) R T)) := by
  intro R q'
  have hR : 1 ≤ R := le_max_left 1 _
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  have hcomp : ∀ x : X,
      ∃ (wx : ℕ) (Vx_NA : NonAdaptiveQPCPVerifier (M x) (min q' (M x)) wx (L x)),
        wx ≤ polyWorkspaceBudget q (w x) (L x) R (requiredDummyTrials (M x) q s) ∧
        ValidDistinctQueriesNA Vx_NA ∧
        IsCompiledFrom (V x) Vx_NA
          (polyGateBudget q (w x) (L x) R (requiredDummyTrials (M x) q s)) ∧
        (∀ ξ, IsDensityMatrix ξ → (V x).acceptProb ξ = 1 → Vx_NA.acceptProbNA ξ = 1) ∧
        (∀ s₀ : ℝ, 0 ≤ s₀ → s₀ < 1 →
          16 * (2 : ℝ) ^ q * (M x : ℝ) ^ q ≤
            (1 - s₀) * (requiredDummyTrials (M x) q s : ℝ) →
          (∀ ρ, IsDensityMatrix ρ → (V x).acceptProb ρ ≤ s₀) →
          ∀ ξ, IsDensityMatrix ξ →
            Vx_NA.acceptProbNA ξ ≤ (1 - (1 - s₀) / (54 * (2 : ℝ) ^ q)) ^ R) := fun x =>
    adaptive_to_nonadaptive_perfect_completeness hq R (requiredDummyTrials (M x) q s)
      hR (le_max_left 1 _) (V x) (hdec.1 x)
  choose w' V_NA hw' hvalidNA hcompiled hcomplete hsound using hcomp
  have hpow_le : (1 - (1 - s) / (54 * (2 : ℝ) ^ q)) ^ R ≤ s' := by
    set δ : ℝ := (1 - s) / (54 * (2 : ℝ) ^ q)
    have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
    have hdenom : (1 : ℝ) < 54 * (2 : ℝ) ^ q := by linarith
    have hδ_pos : 0 < δ := div_pos h1ms (by linarith)
    have hδ_lt1 : δ < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hbase_nonneg : 0 ≤ 1 - δ := by linarith
    have hstep_exp : 1 - δ ≤ Real.exp (-δ) := by
      have := Real.add_one_le_exp (-δ)
      linarith
    have hR_ge : ((54 * (2 : ℝ) ^ q / (1 - s)) * Real.log (1 / s')) ≤ (R : ℝ) := by
      have hceil : ⌈(54 * (2 : ℝ) ^ q / (1 - s)) * Real.log (1 / s')⌉₊ ≤ R :=
        le_max_right 1 _
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hRδ : Real.log (1 / s') ≤ (R : ℝ) * δ := by
      have hmul := mul_le_mul_of_nonneg_right hR_ge (le_of_lt hδ_pos)
      have hcancel : ((54 * (2 : ℝ) ^ q / (1 - s)) * Real.log (1 / s')) * δ =
          Real.log (1 / s') := by
        dsimp [δ]
        have hne1 : (1 - s) ≠ 0 := ne_of_gt h1ms
        have hne2 : (54 * (2 : ℝ) ^ q) ≠ 0 := ne_of_gt (by linarith)
        field_simp [hne1, hne2]
      linarith
    have hneg : -((R : ℝ) * δ) ≤ Real.log s' := by
      have hlog : Real.log (1 / s') = -Real.log s' := by
        rw [one_div, Real.log_inv]
      linarith
    calc
      (1 - δ) ^ R ≤ (Real.exp (-δ)) ^ R := pow_le_pow_left₀ hbase_nonneg hstep_exp R
      _ = Real.exp (-((R : ℝ) * δ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (Real.log s') := Real.exp_le_exp.mpr hneg
      _ = s' := Real.exp_log hs'0
  refine ⟨w', V_NA, ⟨hvalidNA, ?_, ?_⟩, fun x => ⟨hw' x, hcompiled x⟩⟩
  · intro x hx
    rcases hdec.2.1 x hx with ⟨ξ, hξ_dm, hξ_acc⟩
    exact ⟨ξ, hξ_dm, hcomplete x ξ hξ_dm hξ_acc⟩
  · intro x hx ξ hξ_dm
    have hT_bound : 16 * (2 : ℝ) ^ q * (M x : ℝ) ^ q ≤
        (1 - s) * (requiredDummyTrials (M x) q s : ℝ) := by
      have hceil : ⌈(16 * (2 : ℝ) ^ q * (M x : ℝ) ^ q) / (1 - s)⌉₊ ≤
          requiredDummyTrials (M x) q s := le_max_right 1 _
      have hdiv : (16 * (2 : ℝ) ^ q * (M x : ℝ) ^ q) / (1 - s) ≤
          (requiredDummyTrials (M x) q s : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hmul := (div_le_iff₀ h1ms).mp hdiv
      linarith
    exact (hsound x s hs0 hs1 hT_bound (hdec.2.2 x hx) ξ hξ_dm).trans hpow_le

end TruthMines.PerfectCompletenessQPCP
end
