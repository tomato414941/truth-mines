module

public import TruthMines.PerfectCompletenessQPCP.Defs
public import TruthMines.PerfectCompletenessQPCP.JordanAmplification
public import TruthMines.PerfectCompletenessQPCP.AdaptiveToNonAdaptive
public import TruthMines.PerfectCompletenessQPCP.AdaptiveWitness

/-!
# Perfect-Completeness Quantum PCPs: Non-Adaptive Simulation and Witness-Preserving Strong Error Reduction

Root entry point for `TruthMines.PerfectCompletenessQPCP`, affirmatively resolving the open problem
of Buhrman, Helsen, and Weggemans (*Quantum* **9**, 1791 (2025), `arXiv:2403.04841v3`, Section 1.4,
p. 9) on whether non-adaptive quantum PCPs can simulate adaptive quantum PCPs with a constant number
of quantum proof queries while preserving exact perfect completeness (`c = 1`), and simultaneously
establishing witness-preserving strong error reduction (`QubitBasis M` unchanged) via deferred
measurement, dummy maximally-mixed path sampling, and kernel-preserving Jordan reflections.
-/
