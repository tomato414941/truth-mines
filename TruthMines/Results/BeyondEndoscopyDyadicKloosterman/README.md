# Beyond Endoscopy Kloosterman Dirichlet series over arbitrary number fields

## Result and scope

The theorem `unconditional_beyond_endoscopy_kloosterman_dirichlet_series_holds`
proves the exact statement frozen in [Statement.lean](Statement.lean). For
every number field, every nonzero integral principal determinant parameter
`c`, every choice of local uniformizers and every choice of residue-class
representatives, the modified-Hilbert-symbol Kloosterman series has the
unconditional (unordered) double sum
$$
4^{[K:\mathbf Q]}\frac{\zeta_K(2z)}{\zeta_K(z+1)}
\prod_{\mathfrak p\mid(c)}
\sum_{j=0}^{v_{\mathfrak p}(c)} N\mathfrak p^{-jz},
\qquad \Re z>1/2.
$$
It is unchanged by multiplying `c` by a global unit. The whole-plane
meromorphic continuation is analytic on `Re(z)>0` except for the simple
pole at `1/2`. Its nonzero residue is exactly
$$
\frac{4^{[K:\mathbf Q]}\kappa_K}{2\zeta_K(3/2)}
\prod_{\mathfrak p\mid(c)}\sum_{j=0}^{v_{\mathfrak p}(c)}
N\mathfrak p^{-j/2},
$$
where $\kappa_K$ is the Dedekind-zeta class number residue. The factor
`1/2` is the Jacobian of `2z`.

The removal is **(Hyp-split)** in the evaluation in Emory–Espinosa–Kundu–Wong,
not the unrelated ideal-class constraint **(Hyp-div)** in their original
global trace-formula setup. We do not assert a full beyond-endoscopy trace
formula, functorial transfer, or any nonprincipal determinant parametrization.
The local even-discriminant condition is the genuine square congruence
modulo $4\mathcal O_v$, not a congruence modulo the square of a dyadic
uniformizer. Thus it applies at arbitrary dyadic ramification and inertia.
The theorem also includes literal pointwise independence of the summands
before any residue sum, for all integral (c), and permits singular
discriminants $\Delta=0$.

## Proof structure

* `DyadicConicHensel`, `DyadicConicIntegral`, and `DyadicSquareShift`:
  the sign defined by the actual projective conic is identified with the
  integral square criterion for a unit congruent to a square modulo 4.
  The proof uses the normalized Hensel equation over the actual complete
  DVR, including at dyadic places.
* `DyadicPlaces`, `DyadicLocalValuation`, `DyadicSummandInvariance`:
  compare genuine global ideal powers with the local valuations and prove
  uniformizer and coset invariance summand by summand.
* `QuadraticIdealCount`, `QuadraticSimpleRoots`,
  `QuadraticPowerQuotient`, `QuadraticRepeatedRoots`,
  `QuadraticReducedCoefficients`: identify the degree-one monic-shift
  stratum of the genuine ideal count with roots modulo a DVR power.
  A unit discriminant gives simple-root lifts. A repeated residue root
  gives either no overorder step or the exact two-degree normalized
  recurrence. This includes `Δ = 0`.
* `CompletionResiduePowers`, `IdealZetaCompletionComparison`,
  `PointwiseQuadraticBridge`: identify actual global, localized, and
  completed residue powers, and prove that the rank-two reduced ideal
  coefficient equals the weighted restricted-conic sum at every trace
  and every prime power.
* `GlobalKloostermanFactorization`, `LocalKloostermanSum`,
  `LocalKloostermanGrouping`: exact CRT factorization and finite grouping,
  retaining the dyadic modulus $4\mathfrak a\mathfrak d^2$ and comparing
  with the existing rank-two averaged ideal-zeta coefficient.
* `LocalKloostermanEstimates`, `LocalPairEuler`, `AbsoluteEulerTail`,
  `GlobalPairEuler`: the actual local Kloosterman sums have crude bounds
  at all primes and a two-root support bound for positive overorder
  exponents at primes not dividing `2c`. The existing genuine first
  averaged coefficient gives exact cancellation there. These prove a
  summable total absolute mass outside `(0,0)` over all prime places.
  Two independent ideal exponents are encoded by finite-support pairs
  before the analytic Euler expansion, not assumed to converge after
  grouping.
* `KloostermanContinuation`: the finite geometric factors are entire
  polynomials in  $q^{-z}$, with the normalized zeta continuation and
  the ordinary class-number residue. `Solution.lean` joins all clauses
  without extra assumptions.

## Primary references and prior art

* Melissa Emory, Malors Espinosa-Lara, Debanjana Kundu, and Tian An Wong,
  [Beyond Endoscopy via Poisson Summation for GL(2, K)](https://arxiv.org/abs/2404.10139v2),
  Definitions 7.3, 7.6, 8.12, 9.2, Remark 7.7, Remark 9.1, Theorem 9.3,
  and §2.6.4. The rank-two double Dirichlet series in their completely split
  dyadic case, with the original series in the half-plane Re(z) > 1, is
  the starting point. Their §2.6.4 explains the unsolved computation at
  arbitrary primes above 2. The present proof replaces that computation
  by exact normalized quadratic overorder recurrences.
* Malors Espinosa,
  [The Multiplicative Formula of Langlands for Orbital Integrals in GL(2)](https://arxiv.org/abs/2402.08013v1),
  Proposition 9. The quadratic overorder discriminant congruence here
  uses the modulus 4 even at ramified dyadic primes.
* J.-P. Serre, *A Course in Arithmetic*, Ch. III, §1.1. The quadratic Hilbert
  symbol is defined by solvability of its projective conic.
* Hatice Boylan and Nils-Peter Skoruppa,
  [A classical approach to relative quadratic extensions](https://arxiv.org/abs/2208.03515),
  Theorems 14 and 17. Their quadratic-discriminant character and associated
  ideal-count formula are important prior art for the nonsingular local
  coefficient comparison. The present theorem uses the literal restricted
  Hilbert-conic BE summands, also at the singular discriminant.
* Taiwang Deng and Malors Espinosa,
  [Yun's zeta function and the overorder zeta function for Gorenstein cubic orders](https://arxiv.org/abs/2608.22431v1),
  Theorems 1.1–1.2 and §10. Their uniform cubic local calculation uses
  overorder weights and averaged Hermite-normal-form congruences, and the
  authors point to the same strategy for the rational rank-two setting.
  Its explicit local series is defined through cubic orders over the
  p-adic integers, rather than the literal restricted-conic summands with
  arbitrary dyadic ramification considered here. This is relevant
  structural prior art; the general ideal-count machinery is not a new
  claim of this package.
* [HigherRankBeyondEndoscopy](../HigherRankBeyondEndoscopy/README.md),
  previously adopted in this repository, proves the genuine averaged
  monogenic ideal-zeta coefficients and their Euler series at every rank.
  We directly reuse its rank-two specialization, local ideal
  decompositions, first coefficient, and absolute Euler expansion.
  We do not claim novelty for that already evaluated grouped series:
  the additional mathematical content in this package is the pointwise
  conic/overorder bridge with arbitrary dyadic behavior, and the
  convergence of the original double ideal series without grouping.

The [statement](Statement.lean) is the source of truth for the exact scope.
