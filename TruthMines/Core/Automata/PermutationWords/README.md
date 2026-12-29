# Permutation words in finite automata

The existing automaton model in `Automata.Basic` supports these shared
permutation-word constructions.

- `Basic`: injective-letter subalphabet (`Letter`), forward automaton,
  transitivity of the permutation letters, and a single-letter defect bound.
- `Orbits`: finite positive-word subset orbit, invariance and connectivity
  under permutation words, shortest escape from a forbidden set, incidence
  counting and an overlap bound.
- `Letters`: inverse permutation-letter automaton, word reversal,
  transitivity backwards, and singular-letter costs controlling the image defect.

The modules contain the original proof machinery used by
`TransitiveReset`, `OrbitReset`, and `SubcubicSynchronization`, now in a
single Core namespace. The problem-specific recursive reset thresholds,
placement arguments, and final estimates remain in the result packages.
