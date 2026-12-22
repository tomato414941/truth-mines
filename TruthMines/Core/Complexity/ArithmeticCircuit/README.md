# Division-free arithmetic gate DAGs

This is the circuit representation already used by the
[tetrahedron tensor package](../../../TetrahedronCircuitExponent/README.md),
now available without importing that application. The namespace is
`TruthMines.Core.Complexity.DivisionFree`.

* [Basic.lean](Basic.lean) defines the topologically ordered gate DAG, wires, formal multivariate-polynomial semantics, and single- and multiple-output circuits over the same DAG. A wire may be reused; evaluating the formal polynomial is stronger than comparing it as a function on the base ring.
* [Composition.lean](Composition.lean) gives the original splice, pairing, finite combination and output-reindexing operations with their formal values and gate counts.
* [Accumulation.lean](Accumulation.lean) supplies the two recurrences already used by the four accumulator programs: append a gate for the sum or scaled product, or append a multiply/add pair for the weighted sum or dot product. A weighted linear form over any finite variable type is obtained from the same multiply/add program. The previous gate order, wires and output are preserved, not just the final polynomial.

Over a commutative ring `K`, evaluate a shared single-output circuit `c` at supplied inputs `v : V → K` with Mathlib's `MvPolynomial.eval v c.eval`. For ordinary Boolean and-inverter graphs, Lean's [`Std.Sat.AIG.denote assignment entry`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Std/Sat/AIG/Basic.lean) already provides evaluation. The [existing bit encoding](../../Probability/ProbabilisticPolynomials.lean) sends a supplied Boolean AND value to multiplication of the input bits; no graph or evaluator is redefined.

This module does not define the [different notion of a circuit in an algebraic matroid](../../Algebra/Polynomial/Circuit.lean).

## Parallel evaluation of a supplied arithmetic expression (in progress)

[BrentEvaluation.lean](BrentEvaluation.lean) gives the exact finite-processor target as
`Brent.FiniteProcessorEvaluation`, a **proposition, not yet a theorem**. The input is
Lean's addition/multiplication expression syntax with counted atom occurrences. Its
formal polynomial agrees with the standard evaluator on every supplied input.
The result must be one shared circuit, chosen before any input values or number of
processors. Its variable type contains only atom names that occur syntactically
in that particular expression (including occurrences canceled by ring arithmetic);
adding gates cannot request an unrelated input. Only +/× gates are permitted.

[ProcessorSchedule.lean](ProcessorSchedule.lean) checks actual predecessor wires and
distinct hardware slots. [LayerScheduling.lean](LayerScheduling.lean) proves that a
schedule of `m` gates in `t` unrestricted layers can be run on every `p > 0`
processors in `u` ticks with `u * p ≤ m + (p - 1) * t`.
This is the scheduling part of [Brent, 1974, §5, Theorem 2](https://maths-people.anu.edu.au/~brent/pd/rpb022.pdf).
[BrentDecomposition.lean](BrentDecomposition.lean) proves both balanced-cut lemmas
with their formal polynomial identities. [BrentTimeBudget.lean](BrentTimeBudget.lean)
proves the five-, three- and four-tick reserves with exact integer inequalities,
and checks the final comparison with the real logarithm.
What remains is the construction of a single circuit with at most `2(n-1)` gates
and depth at most `4 log₂ n` for **every** expression. The intended proof follows
the paired value/affine-coefficient construction in [Brent, 1973, §§2, 4](https://maths-people.anu.edu.au/~brent/pd/rpb018i.pdf).

## Migration from the tensor application

Formerly the declarations were under `TruthMines.TetrahedronCircuitExponent` after importing
`TruthMines.TetrahedronCircuitExponent.Circuit`. To use the same wire, DAG, evaluation,
and composition APIs, change that import and namespace:

```lean
import TruthMines.Core.Complexity.ArithmeticCircuit.Composition

open TruthMines.Core.Complexity.DivisionFree
#check MultiCircuit.eval_splice
```

The existing [Kronecker vector circuit](../../../TetrahedronCircuitExponent/KroneckerVectorCircuit.lean) uses this smaller interface directly; importing its program and formal evaluation proof no longer imports any tensor-rank or tensor-exponent theorem. It uses Mathlib's `Fin.consEquiv` directly rather than maintaining a second copy. The existing [rectangular matrix multiplication module](../../../TetrahedronCircuitExponent/RectangularMatMul.lean) imports the shared circuit layer for weighted forms and composition; it no longer depends on the application file that also defines the asymptotic circuit exponent.
