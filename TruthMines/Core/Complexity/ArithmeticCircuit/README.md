# Division-free arithmetic gate DAGs

This is the circuit representation already used by the
[tetrahedron tensor package](../../../TetrahedronCircuitExponent/README.md),
now available without importing that application. The namespace is
`TruthMines.Core.Complexity.DivisionFree`.

* [Basic.lean](Basic.lean) defines the topologically ordered gate DAG, wires, formal multivariate-polynomial semantics, and single- and multiple-output circuits over the same DAG. A wire may be reused; evaluating the formal polynomial is stronger than comparing it as a function on the base ring.
* [Composition.lean](Composition.lean) gives the original splice, pairing, finite combination, output-reindexing and weighted-input combination operations, together with their formal values and gate counts. It imports no tensor application.

Over a commutative ring `K`, evaluate a shared single-output circuit `c` at supplied inputs `v : V → K` with Mathlib's `MvPolynomial.eval v c.eval`. For ordinary Boolean and-inverter graphs, Lean's [`Std.Sat.AIG.denote assignment entry`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Std/Sat/AIG/Basic.lean) already provides evaluation. With an assignment supplied, the [existing bit encoding](../../Probability/ProbabilisticPolynomials.lean) maps the value of an AND gate to the product of its two input bits in any commutative ring. This is a statement about the specified inputs, not an identification of different formal polynomials: over the two-element field, for example, `X²` and `X` agree on all points. No duplicate Boolean graph, evaluator, or conversion of whole circuits is introduced here.

This module does not define the [different notion of a circuit in an algebraic matroid](../../Algebra/Polynomial/Circuit.lean).


## Migration from the tensor application

Formerly the declarations were under `TruthMines.TetrahedronCircuitExponent` after importing
`TruthMines.TetrahedronCircuitExponent.Circuit`. To use the same wire, DAG, evaluation,
and composition APIs, change that import and namespace:

```lean
import TruthMines.Core.Complexity.ArithmeticCircuit.Composition

open TruthMines.Core.Complexity.DivisionFree
#check MultiCircuit.eval_splice
```

The existing [Kronecker vector circuit](../../../TetrahedronCircuitExponent/KroneckerVectorCircuit.lean) uses this smaller interface directly; importing its program and formal evaluation proof no longer imports any tensor-rank or tensor-exponent theorem. Its original application namespace and declaration names have not changed.
