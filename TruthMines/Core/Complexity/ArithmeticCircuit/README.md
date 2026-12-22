# Division-free arithmetic gate DAGs

This is the circuit representation already used by the
[tetrahedron tensor package](../../../TetrahedronCircuitExponent/README.md),
now available without importing that application. The namespace is
`TruthMines.Core.Complexity.DivisionFree`.

* [Basic.lean](Basic.lean) defines the topologically ordered gate DAG, wires, formal multivariate-polynomial semantics, and single- and multiple-output circuits over the same DAG. A wire may be reused; evaluating the formal polynomial is stronger than comparing it as a function on the base ring.
* [Composition.lean](Composition.lean) gives the original splice, pairing, finite combination, and output-reindexing operations, together with their formal values and gate counts. It imports no tensor application.

Over a commutative ring `K`, evaluate a shared single-output circuit `c` at supplied inputs `v : V → K` with Mathlib's `MvPolynomial.eval v c.eval`. For ordinary Boolean and-inverter graphs, Lean's `Std.Sat.AIG.denote assignment entry` already provides evaluation; no duplicate Boolean graph or evaluator is introduced here.

This module does not define the [different notion of a circuit in an algebraic matroid](../../Algebra/Polynomial/Circuit.lean).
