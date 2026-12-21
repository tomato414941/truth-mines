# Constant-Query `P`-Uniform Non-Adaptive Simulation and Witness-Preserving Strong Error Reduction for Perfect-Completeness Quantum PCPs

## External Open Problem Resolved

In the proof-checking formulation of the Quantum PCP Conjecture
(Aharonov, Arad, and Vidick, *ACM SIGACT News* **44**(2), 47–79 (2013),
[`arXiv:1309.7495`](https://arxiv.org/abs/1309.7495)), Buhrman, Helsen, and Weggemans
(*Quantum* **9**, 1791 (July 11, 2025), [`arXiv:2403.04841v3`](https://arxiv.org/abs/2403.04841),
[`doi:10.22331/q-2025-07-11-1791`](https://doi.org/10.22331/q-2025-07-11-1791)) introduced the
general adaptive quantum PCP model (`Definition 4`, p. 12; `Definition 5`, p. 13) and proved that
constant-query non-adaptive quantum PCPs (`Definition 4a`, p. 12; `Definition 5a`, p. 13) can
simulate adaptive ones with imperfect completeness (`Theorem 3`, pp. 30–31: completeness $2/3$,
soundness $1/3$). Because their reduction learns every matrix entry of the induced $q$-local
Hamiltonian via Hadamard tests (`Theorem 1` / `Algorithm 1`, pp. 20–22), it unavoidably introduces
additive tomography error $\epsilon > 0$ and failure probability $\delta > 0$, destroying
**perfect completeness** ($c = 1$, corresponding to frustration-free quantum verification /
$\mathrm{QMA}_1$). In **Section 1.4 (*"Quantum PCPs with perfect completeness"*, p. 9)**, Buhrman,
Helsen, and Weggemans explicitly pose:

> *"A major downside of our technique—leveraging the QPCP to local Hamiltonian quantum reduction—is
> that it fails to preserve perfect completeness, which is due to the Hamiltonian being learned only
> up to some small error. It is an open question whether other techniques can be used to obtain
> similar results in the perfect completeness setting, for example whether non-adaptive quantum PCPs
> can simulate adaptive ones when the number of quantum proof queries is only allowed to be
> constant."*

In the immediately following paragraph of **Section 1.4 (*"Strong error reduction"*, p. 9; cf.
`Claim 1`, p. 14, and `Appendix A`, pp. 48–50)**, they also observe that witness-preserving strong
error reduction (amplifying soundness on a **single** $M$-qubit witness copy $\xi$ without
requesting $R$ tensor-product copies $\xi^{\otimes R}$ as in `Lemma 2`, pp. 13–14) was known only
for already *non-adaptive* verifiers.

This package **affirmatively resolves** Buhrman, Helsen, and Weggemans's Section 1.4 open problem
under `Definitions 4, 4a, 5, and 5a`—and simultaneously establishes **exact single-copy witness
restoration** (`outputWitnessState ξ = ξ` on $c = 1$ witnesses) and an **exponential improvement in
non-adaptive query complexity**—by bypassing Hamiltonian tomography completely.

## Summary of Main Results and Comparison with Closest Prior Art

| Feature | Buhrman–Helsen–Weggemans (*Quantum* **9**, 1791 (2025), Theorem 3 & Claim 1) | `TruthMines.PerfectCompletenessQPCP` (`uniform_adaptive_to_nonadaptive_perfect_completeness` & `compileGateNonAdaptive_simulation`) |
| :--- | :--- | :--- |
| **Input adaptive completeness $c = 1$** | Degraded to $c' = 2/3$ (Hadamard-test learning error $\epsilon > 0$ and failure $\delta > 0$) | **Preserved with zero error ($c' = 1$)** |
| **Non-adaptive query count $q'$** | $O\!\left(q \left(\dfrac{4^q}{c - s}\right)^2\right) = O\!\left(\dfrac{q \cdot 16^q}{(c - s)^2}\right)$ | $\min(R q, M) \le R q = O\!\left(\dfrac{q \cdot 2^q}{1 - s} \log \dfrac{1}{s'}\right)$ |
| **Quantum witness register & restoration** | Blown up from $M$ to $R \cdot M$ qubits via $\xi^{\otimes R}$ (`Lemma 2` weak error reduction) | **Unchanged single $M$-qubit witness $\xi$, restored untouched (`outputWitnessState ξ = ξ`) on $c = 1$** |
| **Elementary gate set & circuit uniformity** | Randomized Hadamard-test tomography + Kitaev energy estimation | **Zero-error `UnivGate` $=\{H, S, S^\dagger, T, T^\dagger, X, Z, \mathrm{CNOT}, \mathrm{Toffoli}\}$ generated in polynomial time by a finite-stack `TM2` (`[∀ k, Fintype (tm.Γ k)]`)** |

### Main Theorems

1. **`uniform_adaptive_to_nonadaptive_perfect_completeness`** ([`AdaptiveToNonAdaptive.lean`](AdaptiveToNonAdaptive.lean)):
   For every constant query count $q \ge 1$, every soundness $s \in [0, 1)$, every target soundness
   $s' > 0$, and every bitstring promise problem $P : \mathrm{PromiseProblem}\;(\mathrm{List}\;\mathrm{Bool})$,
   $$\mathrm{UniformAdaptiveQPCP1}\;q\;(\lambda \_.\, s)\;P \;\Longrightarrow\; \mathrm{UniformNonAdaptiveQPCP1}\;(\mathrm{amplificationRounds}\;q\;s\;s' \cdot q)\;(\lambda \_.\, s')\;P,$$
   with explicit `Polynomial ℕ` bounds in input length $n = |x|$, lossless flat `CircuitSym`
   serialization (`encodeGateAdaptive_injective`, `encodeGateNonAdaptive_injective`), genuine
   polynomial-time circuit generation `FinStackTM2ComputableInPolyTime` (`Turing.TM2ComputableInPolyTime`
   together with `[∀ k, Fintype (tm.Γ k)]` on every internal stack), exact perfect completeness
   $c' = 1$, and exact single-copy witness restoration `outputWitnessState ξ = ξ`.
2. **`compileGateNonAdaptive_simulation`** ([`AdaptiveToNonAdaptive.lean`](AdaptiveToNonAdaptive.lean)):
   Instance-level zero-error `UnivGate` compilation theorem establishing duplicate-free in-range
   queries (`ValidDistinctQueriesNA`), explicit `{+, *}`-polynomial gate bounds, exact completeness
   and untouched witness restoration, a **pointwise single-state rejection lower bound**
   $$\frac{p_{\mathrm{rej}}(\xi) - 8 \cdot 2^q M^q / T}{27 \cdot 2^q} \;\le\; p_{\mathrm{rej}}^{\mathrm{NA}}(\xi)$$
   valid for **every** $M$-qubit density matrix $\xi$, and $R$-round exponential soundness decay
   $\left(1 - \frac{1 - s}{54 \cdot 2^q}\right)^R$.
3. **`qpcp_adaptive_perfect_completeness_to_nonadaptive_family`** ([`AdaptiveToNonAdaptive.lean`](AdaptiveToNonAdaptive.lean)):
   Black-box compilation for arbitrary indexed verifier families by instantiating the fixed
   verifier-independent computable templates `(selectTemplate, verifyTemplate)` via
   `compileNonAdaptive`.
4. **`adaptiveBasisSwitch_uniformAdaptiveQPCP1` & `adaptiveBasisSwitch_nonvacuity`** ([`AdaptiveWitness.lean`](AdaptiveWitness.lean)):
   Constructs an infinite bitstring promise problem `adaptiveBasisSwitchPromise` (`yes` and `no`
   both infinite) and a `FinStackTM2`-generated $2$-query adaptive basis-switching verifier family
   `adaptiveBasisSwitchGateGen` that is **genuinely adaptive across every $x \in \mathrm{yes}$**
   (querying path $(0, 1)$ with probability $1$ on $|0^M\rangle$ and $0$ on $|1^M\rangle$) and
   instantiates both `uniform_adaptive_to_nonadaptive_perfect_completeness` and
   `qpcp_adaptive_perfect_completeness_to_nonadaptive_family`.

### Scope Note on Query Distribution vs. BHW25 Remark 3

Our compiled non-adaptive verifier matches Buhrman–Helsen–Weggemans `Definition 4a` (p. 12) and
`Definition 5a` (p. 13) verbatim: `selectUnitary` ($W_1$) acts solely on the verifier workspace
(touching **zero** proof qubits), a single PVM simultaneously measures all $q'$ index registers to
produce an in-range, duplicate-free tuple $J : \mathrm{Fin}\;q' \hookrightarrow \mathrm{Fin}\;M$
(`ValidDistinctQueriesNA`), and `verifyUnitary` ($W_2$) touches only those $q'$ selected proof
qubits. The induced query distribution is input-dependent (sampling $R$ independent local Bell-pair
dummy trials of $V_x$, retaining all $R$ ordered paths in `selPathWire`, and reversibly
deduplicating and $< M$-padding their union to $q' = \min(R q, M)$ distinct indices) rather than
uniform over a fixed deterministic subset of $\binom{[M]}{q'}$ as in BHW25 `Remark 3` (p. 31); in a
black-box stage-oracle model, an input-independent uniform distribution over $\binom{[M]}{q'}$
cannot hit a concentrated adaptive query path with constant query complexity.

## Module Architecture (`15` Submodules, `0` `sorry`)

1. **[`Defs.lean`](Defs.lean)**: Qubit registers, mixed density matrices (`IsDensityMatrix`),
   `AdaptiveQPCPVerifier` (`Definition 4`), `NonAdaptiveQPCPVerifier` (`Definition 4a`),
   post-execution reduced witness state `outputWitnessState`, fixed circuit templates
   (`TemplateStep` / `TemplateCircuit`), and concrete `UnivGate` verifiers (`GateAdaptiveVerifier`,
   `GateNonAdaptiveVerifier`) with flat `CircuitSym` serialization.
2. **[`JordanAmplification.lean`](JordanAmplification.lean)**: Dummy maximally-mixed path
   majorization $p_{\mathrm{rej}}(\xi; S) \le 2^q Q(S)$, exact kernel invariance
   $P_{\mathrm{rej}} U W^K v = 0$ for all $K \in \mathbb{N}$ (`jordan_reflection_ker_zero`),
   direct integer-comparator Jordan angle analysis on $K = \mathrm{integerGroverSteps}\;q\;T\;N$
   (`sin_sq_integerGroverSteps_ge`, handling $K = 0$ directly and bounding
   $(2K + 1)\arcsin\sqrt{\lambda} \le \frac{\pi}{2\sqrt{2}} < \frac{\pi}{2}$ for $K \ge 1$ via
   $(2K + 1)^2 \cdot 2^{q+1} N \le 2T$ and $\arcsin u \le \frac{\pi}{2} u$), and Chebyshev
   binomial concentration (`chebyshev_binomial_window`).
3. **[`GateSemantics.lean`](GateSemantics.lean)**: Unitary semantics of `UnivGate` and
   `TemplateStep` (`evalUnivCircuit`, `evalTemplateCircuit`) and Kraus trace identities for
   `acceptProbNA`, `rejectProbNA`, and `outputWitnessState`.
4. **[`ReversiblePrimitives.lean`](ReversiblePrimitives.lean)**: Clean-ancilla reversible equality,
   comparison, increment, modular arithmetic, and controlled-SWAP subcircuits.
5. **[`CircuitLayout.lean`](CircuitLayout.lean)**: Disjoint workspace wire layout
   (`compiledWorkspaceWidth`) separating retained path history `selPathWire`, deduplication
   scratch, verification frequency-estimation trials, per-round simulation blocks, and round flags.
6. **[`ClassicalSubcircuits.lean`](ClassicalSubcircuits.lean)**: Fixed verifier-independent
   templates `selectTemplate` and `verifyTemplate` together with `{+, *}`-polynomial length bounds
   `selectTemplatePolyBound` and `verifyTemplatePolyBound`.
7. **[`CircuitSemantics.lean`](CircuitSemantics.lean)**: Bell-pair dummy trial unitary semantics
   reproducing `dummyPathProb` without touching the proof register.
8. **[`SelectSemantics.lean`](SelectSemantics.lean)**: Proof that `selectTemplate` satisfies
   `ValidDistinctQueriesNA`, retains all $R$ independent dummy paths in `selPathWire`, and covers
   every sampled wire inside the deduplicated $q'$-tuple $J$.
9. **[`RoundKraus.lean`](RoundKraus.lean)**: Single-round routed block-encoding unitary, local
   Jordan iterate Kraus operators, and the single-round pass CP map `singleRoundPassMap`.
10. **[`VerifySemantics.lean`](VerifySemantics.lean)**: Full `verifyTemplate` semantics,
    $R$-round Kraus factorization across retained orthogonal `selPathWire` branches, exact
    completeness and single-copy witness restoration `outputWitnessState ξ = ξ`, pointwise
    rejection lower bound, and multi-round soundness decay.
11. **[`UniformGateCompiler.lean`](UniformGateCompiler.lean)**: Exact zero-error `1`-controlled
    `UnivGate` synthesis (`ctrlUnivGate`, $\le 7$ gates per elementary gate via borrowed clean
    scratch wire `ctrlScratchWire`), `compileGateNonAdaptive`, and monotonicity of template bounds.
12. **[`PolyTimeUniformity.lean`](PolyTimeUniformity.lean)**: Finite-stack `TM2` composition
    library (`FinStackTM2ComputableInPolyTime` enforcing `[∀ k, Fintype (tm.Γ k)]`), balanced-tree
    working alphabet `TreeSym`, bounded `forLoop` combinator, `natClog2`, polynomial evaluator, and
    `ctrlExpandRaw`.
13. **[`UniformCompilerTM.lean`](UniformCompilerTM.lean)**: Lossless `CircuitSym` serializations
    (`encodeGateAdaptive_injective`, `encodeGateNonAdaptive_injective`,
    `encodeTimedGateAdaptive_injective`), `compileGateNonAdaptive_finStackTM2ComputableInPolyTime`,
    `composeUniformCompilerTM`, and `UniformAdaptiveQPCP1` / `UniformNonAdaptiveQPCP1`
    (`Definitions 5 & 5a`).
14. **[`AdaptiveToNonAdaptive.lean`](AdaptiveToNonAdaptive.lean)**: Main theorems
    `compileGateNonAdaptive_simulation`,
    `qpcp_adaptive_perfect_completeness_to_nonadaptive_family`, and
    `uniform_adaptive_to_nonadaptive_perfect_completeness`.
15. **[`AdaptiveWitness.lean`](AdaptiveWitness.lean)**: Infinite bitstring promise problem
    `adaptiveBasisSwitchPromise`, `FinStackTM2`-generated $2$-query adaptive basis-switching
    verifier family `adaptiveBasisSwitchGateGen`, `adaptiveBasisSwitch_uniformAdaptiveQPCP1`, and
    `adaptiveBasisSwitch_nonvacuity`.
