# Abelian elliptic Euler projection

This subtree implements the actual good-prime abelian Artin projection
for elliptic curves over number fields. The underlying classical
identities are Artin's induction/direct-sum formalism; see Dokchitser,
Evans and Wiersema, *On a BSD-type formula for L-values of Artin twists
of elliptic curves*, §2.5, equations (1)–(2)
([arXiv:1905.04282](https://arxiv.org/abs/1905.04282)),
and T. and V. Dokchitser, *Regulator constants and the parity
conjecture*, Example 2.6 ([arXiv:0709.2852](https://arxiv.org/abs/0709.2852)).
The former gives the direct-sum and induced-trivial identities;
the latter states their elliptic application over arbitrary number
fields. Our explicit construction is the imprimitive abelian
specialization, with a finite central-unit correction.

* [GoodEulerProjection](GoodEulerProjection.lean) proves the exact
  factorization at every good integral-model base place. The extension
  may be ramified there; a ramified norm-kernel Hecke character has
  local Euler value zero. The finite-field factors use the actual
  reciprocal-root powers of the original curve, not independent
  Satake data or a selected sequence of traces.
* [HeckeEulerProduct](HeckeEulerProduct.lean) defines the indicated
  scaled actual elliptic local polynomials and their Euler products.
  These are the genuine imprimitive Hecke twists when the finite
  omissions contain the discriminant primes of the chosen actual
  integral model. At a bad place an arbitrary scaled polynomial is
  not identified with the full Artin tensor local polynomial.
  The products converge and are nonzero for Re(s)>3/2; changing
  finite omissions changes them by a finite analytic unit on
  Re(s)>1/2. The genuine abelian projection includes the ratio of
  omitted ordinary base and extension factors explicitly.
* [CentralOrders](CentralOrders.lean) uses genuine meromorphic
  continuations agreeing with these Euler products. Conjugate
  characters have equal orders at the central point by Hermitian
  reflection. The actual extension order is the base order plus
  the nontrivial twist orders. For odd-degree abelian extensions
  the difference is even; if all nontrivial continuations are
  holomorphic at the central point, it is nonnegative.

The projection and convergence theorems are unconditional. The central
order conclusions do not assert the existence of the continuations
or their holomorphy; these are stated mathematical hypotheses.
No modularity theorem, functional equation, bad-place Artin tensor
identity, or general BSD result is claimed here.
