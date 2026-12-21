module

public import TruthMines.PerfectCompletenessQPCP.Defs
public import TruthMines.PerfectCompletenessQPCP.JordanAmplification
public import TruthMines.PerfectCompletenessQPCP.GateSemantics
public import TruthMines.PerfectCompletenessQPCP.ReversiblePrimitives
public import TruthMines.PerfectCompletenessQPCP.CircuitLayout
public import TruthMines.PerfectCompletenessQPCP.ClassicalSubcircuits
public import TruthMines.PerfectCompletenessQPCP.CircuitSemantics
public import TruthMines.PerfectCompletenessQPCP.SelectSemantics
public import TruthMines.PerfectCompletenessQPCP.RoundKraus
public import TruthMines.PerfectCompletenessQPCP.VerifySemantics
public import TruthMines.PerfectCompletenessQPCP.UniformGateCompiler
public import TruthMines.PerfectCompletenessQPCP.PolyTimeUniformity
public import TruthMines.PerfectCompletenessQPCP.UniformCompilerTM
public import TruthMines.PerfectCompletenessQPCP.AdaptiveToNonAdaptive
public import TruthMines.PerfectCompletenessQPCP.AdaptiveWitness

/-!
# Perfect-Completeness Quantum PCPs: Constant-Query `P`-Uniform Non-Adaptive Simulation and Witness-Preserving Strong Error Reduction

Root entry point for `TruthMines.PerfectCompletenessQPCP`, affirmatively resolving the open problem
of Buhrman, Helsen, and Weggemans (*Quantum* **9**, 1791 (July 11, 2025), `arXiv:2403.04841v3`,
Section 1.4, p. 9, *"Quantum PCPs with perfect completeness"*) under Definitions 4, 4a, 5, and 5a:

* **`uniform_adaptive_to_nonadaptive_perfect_completeness`**: every bitstring promise problem in
  `UniformAdaptiveQPCP1 q (fun _ => s)` (`q ≥ 1`, `0 ≤ s < 1`) lies in
  `UniformNonAdaptiveQPCP1 (amplificationRounds q s s' * q) (fun _ => s')` (`s' > 0`), with
  zero-error elementary gate synthesis over `UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}`,
  genuine polynomial-time circuit generation on a finite-stack `TM2` (`[∀ k, Fintype (tm.Γ k)]`)
  over lossless `CircuitSym` serialization, explicit `Polynomial ℕ` register and gate bounds in
  `n = x.length`, exact perfect completeness `c' = 1`, and untouched single-copy quantum witnesses
  (`outputWitnessState ξ = ξ`).
* **`compileGateNonAdaptive_simulation` and `qpcp_adaptive_perfect_completeness_to_nonadaptive_family`**:
  concrete gate-level pointwise rejection lower bounds, exact witness restoration, and fixed
  verifier-independent template compilation `(selectTemplate, verifyTemplate)`.
* **`adaptiveBasisSwitch_nonvacuity`**: infinite `P`-uniform non-vacuity and genuine-adaptivity
  witness family (`yes` and `no` both infinite, `pathProb = 1` vs `0` across every YES instance).
-/
