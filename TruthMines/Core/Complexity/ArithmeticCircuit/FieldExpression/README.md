# Parallel evaluation with partial field division

Foundation draft for the arithmetic-circuit part of the approved
`circuit-and-proof-complexity` track. This targets Richard P. Brent,
[*The Parallel Evaluation of General Arithmetic Expressions*](https://maths-people.anu.edu.au/~brent/pd/rpb022.pdf),
J. ACM 21 (1974), 201–206, Corollary 1. This is a published classical
forward-evaluation theorem, not an open-problem result.

## Exact target (not yet proved)

`FieldExpression.FiniteProcessorRationalEvaluation K V` is currently a
`Prop`, **not** a proved theorem. For any supplied expression of `n` atom
occurrences over a field, build one shared addition/multiplication DAG with
two ordered outputs, before any input assignment or processor count is known.
On the domain of the original expression, their quotient gives its value;
a single atom is returned directly. There are no inputs outside the syntactic
names in the term or constants other than 0 and 1. The target bounds total
work by `10(n−1)`, and time by `4 log₂ n + 10(n−1)/p` for every positive
processor count. The final division, when present, is included in both bounds.

## Checked now

- `Semantics.lean`: use Mathlib's `FirstOrder.Language.Term.realize` both
  for a semantics that rejects an undefined operand or division by zero,
  and for its pair of homogeneous coordinates. `sound` proves that a
  defined input has its correct value and nonzero denominator.
- `Target.lean`: use Mathlib's `Term.varFinset` and `Term.restrictVar` and
  the shared `MultiCircuit` and `CircuitDag.ProcessorSchedule` types.
  `evaluate_ports` proves operational correctness for any circuit producing
  the two specified formal polynomials; it does **not** assume synthesis in
  the statement of the target.
- `Projective.lean`: `pathMatrix_mulVec` treats the two operand positions of
  division separately. `lateEntry_eq` factors each entry of the ordered
  outer/node/inner matrix product so the sibling coordinates can arrive two
  gate layers later than the two context matrices.

- `Decomposition.lean` gives exact reconstruction of the original ordered term
  after a subtree cut or a cut on a designated root-to-occurrence path, and
  identifies the matrix action for the complete path. Repeated names do not
  identify two different occurrences.
- `Budget.lean` proves the integer work recurrences and the separate four-
  and two-tick reserves for the field version, then applies the actual layer
  scheduler and adds one last division tick.
- `Registers.lean`, `Templates.lean`, `Packing.lean`, `Stencils.lean`,
  and `MatrixAssembly.lean` compile all four entries onto the same existing
  physical gate array. The generic, one-elementary-context, one-identity,
  and two-identity combinations respectively need at most 28, 12, 8, and
  zero new gates. `Elementary.lean` also gives the exact four returned wires
  in the zero-gate case, on any previously computed sibling.

The domain implication is deliberately one-way: on the supplied atom values
1 and 0, the partial expression `1/(1/0)` is undefined, although its
homogeneous output is `(0,1)`. A final nonzero-denominator test is insufficient.

## Route to the complete bound

Simultaneously synthesize two value ports and four ports for a single
distinguished occurrence. Split a value tree at the first node reaching
`ceil((n+1)/2)`; for a marked context split on its actual root-to-hole path.
The matrix formulas above allow the two contexts to finish four ticks earlier
than the coefficient deadline while a possibly large sibling finishes only
two ticks earlier. Fold fixed 0/1 coefficients when creating real gates,
including the identity context and each of the four elementary single-sibling
matrices. Prove and compose the gate budgets
`max(0,10n−19)` and `max(0,10n−29)`. Use the existing wire-respecting
layer scheduler and add the final division tick, rather than counting an
unscheduled readout as free.

The arbitrary-size value and marked-context synthesis induction, including
its exact small-size base constructions, is not yet kernel-checked. No division-elimination
identity, numerical stability, or sharper time bound on undefined inputs is
claimed.
