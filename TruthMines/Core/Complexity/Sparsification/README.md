# Sparsification lemma

This package proves the combinatorial sparsification theorem of
R. Impagliazzo, R. Paturi, and F. Zane,
[Which Problems Have Strongly Exponential Complexity?](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiZane_2001_jcss.pdf),
JCSS 63 (2001), 512–530, §2, Theorem 1 (pp. 519–523) and its CNF
specialization Corollary 1. It gives a reusable, general finite-family
sparsification theorem rather than a new complexity separation.

* `ipz_sparsification` in Theorem.lean (namespace
  `TruthMines.Core.Complexity.Sparsification`) gives, for every fixed
  width k and ε > 0, a uniform constant C and a list of length at most
  exp(ε n) for every k-set family on an n-element universe. Each leaf
  is a restriction of the original family in the source's sense,
  has at most C n sets, and has occurrence at most C at every point.
  Every cover of the original family covers at least one leaf, and
  conversely; this holds pointwise for all covers. Empty input clauses
  are covered by the empty list. Use ε log 2 for the base-two form.
* `ipz_native_cnf` in CNF.lean is the corresponding native
  `CookLevin.CNF` theorem. Every assignment has the same truth value
  as the disjunction of the returned linear-size bounded-width formulas.
  Numeric variable names and repeated literals/clauses are arbitrary;
  n is the number of distinct used variable names.
* `Tree.cover_indicator` gives a signed pointwise inclusion–exclusion
  extension with the third intersection branch. The same exponential
  leaf bound applies, so downstream exact counting can avoid any
  disjointness assumption.
* `exists_chosen_candidate` in Search.lean gives a finite priority search through
  hearts contained in actual clauses, at most 2^k per clause.
  `ipz_tree_search_bound` bounds the number of bounded-width
  subset comparisons and clause scans in the full priority tree by a
  polynomial in n times exp(ε n), including rejected candidates.

The proof follows the weak-sunflower reduction with smallest clause and
then smallest petal size. It tracks all introduced clauses along each
branch, proves that removed clauses cannot be reintroduced, and bounds
removal through point load at the time of deletion. Exponential tuning
uses a weighted leaf sum (1,z,z)/(1+2z), rather than asymptotic estimates
of binomial coefficients. The third branch is included solely for the
signed counting identity; it does not change the covering equivalence.

The tree theorem formalizes the finite combinatorial work accounting, not
a separate low-level finite-stack Turing-machine implementation. In
particular this classical foundation does not claim to resolve ETH or
SETH, or to prove running-time bounds for any later SAT algorithm.

The definitions use actual Mathlib finite sets, finite types, and
`CookLevin` formula semantics. No external source code or additional
dependency is used.
