# The Boolean hierarchy oracle problem

The [manuscript](Proof.md) gives a proposed solution to [Fortnow, Problem 5.4](https://lance.fortnow.com/papers/files/open-oracle-survey.pdf). It constructs a recursive oracle with a finite Boolean hierarchy equal to DP and strictly below PH. The construction gives stronger uniform separations and uses two slots with independent locations. A single-query hypothesis would be a different assumption.

## Machine verification

The following Lean modules verify the finite resampling estimate at the heart of the argument.

* [Endpoint](../TruthMines/BooleanOracle/Endpoint.lean) proves the linear coefficient bound from a finite grid using Lagrange interpolation.
* [Selection](../TruthMines/BooleanOracle/Selection.lean) proves the relevant identities and degree bound for averaging over independent selectors.
* [Exchange](../TruthMines/BooleanOracle/Exchange.lean) proves that replacement on any fixed union of the adaptively chosen sets preserves uniform measure. The map exchanges two independent copies and need not be an involution.
* [Stability](../TruthMines/BooleanOracle/Stability.lean) gives `simultaneous_resampling`. It quantifies over a finite family of tests and varying masking rules. The hypothesis is an explicit aggregate approximation budget. The conclusion chooses one assignment for all tests. The bound for a test is conditional on its overlap at that assignment.

The manuscript supplies the approximation budget via the standard Fourier theorem for shallow circuits. That theorem, the oracle coding and the final class separation are outside this initial Lean result. The formal statement has no oracle-complexity axiom.
