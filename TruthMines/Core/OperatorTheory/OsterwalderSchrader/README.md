# Osterwalder–Schrader quantization

This module formalizes classical operator quantization, not the Yang–Mills mass gap or continuum Wightman reconstruction. It belongs to the approved `yang-mills-gauge-qft` foundation track.

* `Completion` equips a type copy of a complex module with the seminorm given by a Mathlib positive semidefinite Hermitian form, then completes it. The canonical linear map is dense and its kernel consists exactly of null vectors.
* `BoundedOrbit` proves that a symmetric operator on a possibly nonseparated pre-Hilbert space whose forward orbits are individually bounded is contractive, with no continuity or operator bound assumed.
* `Reflection` gives a reflection-positive space, its physical Hilbert completion, a forward-invariant reflection-compatible ambient unitary, and the exact completed transfer target `ForwardUnitary.Quantization`.
* `Transfer` proves existence and uniqueness of the completed self-adjoint contraction, bounding physical orbits by the original ambient norm.
* `Semigroup` derives a strongly continuous semigroup of positive self-adjoint contractions for a reflection-positive one-parameter unitary group. Positivity follows by splitting each time in half; strong continuity passes from the dense observable vectors using the uniform contraction bound.
* `EuclideanMeasure` builds actual Koopman pullbacks on Mathlib `L²(μ)` and identifies every shifted correlation `∫ conjugate(F(θx)) G(τ_t x) dμ` with a matrix coefficient of the completed transfer. Here measure preservation, the original integral site positivity, invariance of the positive-time subspace forward, and strong continuity on ambient `L²` are inputs; none of the conclusions about the physical semigroup is assumed.
* The downstream `YangMills4DPlaquetteCorrelationLength.SitePhysicalHilbert` constructs the completed Hilbert space of the actual SU(N) Wilson site reflection for all even temporal extents and real couplings, including a unit vacuum. It makes no translation-invariance claim for the positive half of a finite circle.

### Cyclic spectral reconstruction

For a positive discrete-time transfer, `CyclicMeasure` evaluates the real continuous
functional calculus in a vector and represents it by a finite positive measure on [0,1].
`TimeMomentUniqueness` uses density of real polynomials to distinguish all finite measures
by their complete time moments. The representation target in `CyclicModel` is an isometric
linear equivalence from complex L² onto the closed span of all time translates of that
vector. It intertwines the original transfer and the pointwise coordinate multiplier.
This is the cyclic formulation of the spectral theorem, not a pure-point expansion; the zero
observable needs no special normalization. The observable's diagonal integer-time
correlations identify this cyclic sector only.

See [Teschl, *Mathematical Methods in Quantum Mechanics*, §3.1,
(3.33)–(3.34)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=105)
and the actual positive Wilson transfer constructed in
[#1034](https://github.com/tomato414941/truth-mines/pull/1034).
This application makes no claim about a continuum limit or a nonzero mass gap.

References: [Neeb and Ólafsson, *Reflection positive one-parameter groups and dilations*](https://arxiv.org/abs/1312.6161), Definition 2.1, Lemma 2.2, Example 2.3, Definition 3.1 and Proposition 3.2; [Osterwalder and Seiler, *Gauge field theories on a lattice*, Ann. Phys. 110 (1978), 440–471](https://doi.org/10.1016/0003-4916(78)90039-8).

The finite-channel Hankel quotient in [PR #504](https://github.com/tomato414941/truth-mines/pull/504) is algebraic and prior to metric completion. We do not redeclare that Gram construction. The [shared Haar consolidation](https://github.com/tomato414941/truth-mines/pull/1026) preserves the existing Wilson site-reflection interface from [#978](https://github.com/tomato414941/truth-mines/pull/978); none of its Haar, gauge configuration, measure, or reflection definitions is rebuilt here.

For a physical time evolution of the *lattice* model one must additionally construct a forward-invariant positive-time algebra (for instance in a genuine infinite-time limit), or a slab kernel with the requisite composition and positivity. A finite circle with a selected positive half by itself supplies neither assertion. For a discrete reflected unitary, uniqueness, self-adjointness and contractivity hold without half-times; operator positivity is asserted here for continuous nonnegative time.
