# Complex-time continuation on a cyclic Wilson transfer space

**Foundation track:** `yang-mills-gauge-qft` (Osterwalder–Schrader transfer semigroups). This is a lattice theorem at fixed unit time spacing. It makes no statement about a continuum limit, a mass gap, Lorentz covariance, or the full relativistic reconstruction theorem.

## Exact target

Given an even-time periodic infinite-volume Wilson limit at nonnegative coupling and a continuous gauge-invariant observable in a finite future window, use its existing physical cyclic transfer space and its actual time spectral measure `ν`. Construct a contractive operator family `B(z)` there for `Re z ≥ 0`. It obeys the additive semigroup law, has adjoint `B(conj z)`, is holomorphic in operator norm in the open half-plane, and is strongly continuous on the closed half-plane. On the fixed space of `B(0)`, its imaginary boundary gives a strongly continuous group of linear isometric equivalences. Every positive integer power agrees with the actual physical transfer on every vector in the cyclic space, not just on the generating observable.

The endpoint matters. At spectral coordinate `λ > 0` the multiplier is `exp(z log λ)`; at `λ = 0` it is zero even at time zero. Thus `ker B(0) = ker T` on the cyclic space. In particular `B(0) = 1` exactly when `ν({0}) = 0`. The actual reflected Wilson autocorrelations at positive integer times equal the corresponding integrals. At time zero the missing contribution is exactly `ν({0})`. The nonzero **transfer-coordinate** sector does not discard the possible vacuum coordinate `λ = 1`.

## Formalization and proof

`ComplexTimeKernel` works on Mathlib's `unitInterval` and genuine `Lp ℂ 2 ν`, constructing a bounded multiplication operator by the Hölder product. `ComplexTimeModel` states the operator, boundary-unitary and cyclic intertwining properties. `ComplexTimeSpecification` states the target directly for the already constructed Wilson limit. The statement uses the single spectral measure and closed cyclic space of [the temporal spectral theorem](https://github.com/tomato414941/truth-mines/pull/1046). It does not posit a Hamiltonian or assume an analytic continuation.

The operator identities follow almost everywhere from the pointwise multiplier. Dominated convergence with majorant `4‖f(λ)‖²` gives strong continuity including the boundary. At interior real part `r > 0`, the Taylor remainder is uniformly bounded by `(4/r)² ‖h‖²` when `‖h‖ < r/2`, since `E = −log λ ≥ 0` and `E² exp(−rE/2) ≤ (4/r)²`. This gives differentiability in **operator norm**. The two boundary multipliers at opposite imaginary times multiply to the support projection; their restrictions to its fixed space are inverse isometries. Conjugate by the existing cyclic unitary to obtain the assertions on the physical space.

### Classical context

[Jørgensen and Ólafsson, Corollary 3.7(1),(3)](https://arxiv.org/pdf/funct-an/9707001#page=8) treats the contractive holomorphic semigroup and its unitary boundary in reflection-positive representation theory. [Teschl, §5.1, Theorem 5.1](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=135) gives the spectral unitary evolution. Here the starting input is a *discrete*, possibly non-injective positive transfer. The target is its one-parameter spectral continuation, not the general Lie-group extension theorem.
