# Arbitrarily long canonical Betti prefixes do not determine the next term

Target: the second question in Mohsen Asgharzadeh, [On the initial Betti numbers](https://arxiv.org/html/1912.10864v2#S1), Problem 1.1. We address determination from the previous numerical data, not the distinct strict monotonicity question. For every N >= 0, seek two non-Gorenstein finite-dimensional local commutative rational algebras with rational residue field, identical canonical-module Betti numbers in degrees 0 through N, and different degree N+1.

## Proposed proof, mathematical argument

For e >= 2, let A_e = Q ⊕ Q^e with square-zero radical. Its ordinary canonical module is the Q-dual, with action (a phi)(b)=phi(ab). It has e generators (dual to the radical); the kernel of the minimal free cover is a semisimple vector space of dimension e^2-1. The residue field has Betti series 1/(1-et), hence the canonical module has Poincare series

    I_e(t) = e + (e^2-1)t/(1-et) = (e-t)/(1-et).

A finite tensor product over Q of such augmented local algebras is an actual finite-dimensional local algebra with residue Q: its augmentation ideal is the sum of the extended nilpotent augmentation ideals, hence nilpotent. The canonical dual is the tensor product of the ordinary duals (finite-dimensional duality, multiplication action compatible). Tensoring their actual minimal free resolutions over Q and taking the ordinary total complex therefore gives a minimal free resolution of that dual; exactness follows from the field splitting/Kunneth argument. Thus the canonical Betti generating functions multiply.

Fix N. Let

    f(X) = X (X-1)^2 product_(m=1)^N (X-2^m)(2^m X-1).

Write f(X)=sum c_i X^i with integral coefficients. Take E_+ (respectively E_-) to contain c_i positive copies (respectively -c_i negative copies) of 2^i. Because f has factor X and f(1)=f'(1)=0, both lists are nonempty, every factor size is at least 2, their cardinalities agree and the products of their sizes agree. The tensor products indexed by these lists thus have nontrivial canonical Betti number in degree 0 and equal degree-zero values.

For a list E, normalize the series by its constant product and clear denominators. The two cross-products are products of (1-xt), with roots lists obtained by taking reciprocals of E_+ and E_- respectively together with the original sizes in the opposite list. The difference of their m-th power sums is f(2^(-m))-f(2^m). This vanishes for 1<=m<=N. At m=N+1 the difference is nonzero: if g=f/X has degree d=2N+2, its displayed factors give g(1/x)=x^(-d)g(x), so f(1/x)=x^(-d-2)f(x), and f(2^(N+1))>0. Newton identities over Q give equality of all cross-product coefficients of degrees <=N and inequality in degree N+1. Multiplication by the common-unit denominator series preserves this exact first differing coefficient. This settles the non-determination question at every index, with an explicit arithmetic construction, not an example at just one index.

## Prior art, checked 2026-12-27

The exact source is Asgharzadeh, arXiv:1912.10864v2, Problem 1.1. The public GEWU problem registry math-orp-0449 identifies the determination question independently; it is separate from the unresolved strict monotonicity question. Classical minimal-multiplicity computations of I_e and ordinary tensor product of free resolutions are ingredients, not claimed new. Scoped literature searches for arbitrary initial matching canonical Betti numbers, next-term non-determination, and Asgharzadeh Problem 1.1 have not found this all-index construction. Kimura arXiv:2610.29309v1 investigates strict increase/ratios and exponential growth, not this determination problem. The precise mathematical delta is arbitrary prescribed common prefix length with divergence at the very next coefficient, by the reciprocal-moment polynomial construction. Formal verification is in progress; this is not a complete PR.
