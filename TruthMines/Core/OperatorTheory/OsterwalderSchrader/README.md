# Osterwalder–Schrader quantization

This module formalizes classical operator quantization, not the Yang–Mills mass gap or continuum Wightman reconstruction. It belongs to the approved `yang-mills-gauge-qft` foundation track.

* `Completion` equips a type copy of a complex module with the seminorm given by a Mathlib positive semidefinite Hermitian form, then completes it. The canonical linear map is dense and its kernel consists exactly of null vectors.
* `BoundedOrbit` proves that a symmetric operator on a possibly nonseparated pre-Hilbert space whose forward orbits are individually bounded is contractive, with no continuity or operator bound assumed.
* `Reflection` gives a reflection-positive space, its physical Hilbert completion, a forward-invariant reflection-compatible ambient unitary, and the exact completed transfer target `ForwardUnitary.Quantization`.
* `Transfer` proves existence and uniqueness of the completed self-adjoint contraction, bounding physical orbits by the original ambient norm.
* `Semigroup` derives a strongly continuous semigroup of positive self-adjoint contractions for a reflection-positive one-parameter unitary group. Positivity follows by splitting each time in half; strong continuity passes from the dense observable vectors using the uniform contraction bound.
* The downstream `YangMills4DPlaquetteCorrelationLength.SitePhysicalHilbert` constructs the completed Hilbert space of the actual SU(N) Wilson site reflection for all even temporal extents and real couplings, including a unit vacuum. It makes no translation-invariance claim for the positive half of a finite circle.

References: [Neeb and Ólafsson, *Reflection positive one-parameter groups and dilations*](https://arxiv.org/abs/1312.6161), Definition 2.1, Lemma 2.2 and Proposition 2.5; [Osterwalder and Seiler, *Gauge field theories on a lattice*, Ann. Phys. 110 (1978), 440–471](https://doi.org/10.1016/0003-4916(78)90039-8).

The finite-channel Hankel quotient in [PR #504](https://github.com/tomato414941/truth-mines/pull/504) is algebraic and prior to metric completion. We do not redeclare that Gram construction. The [shared Haar consolidation](https://github.com/tomato414941/truth-mines/pull/1026) preserves the existing Wilson site-reflection interface from [#978](https://github.com/tomato414941/truth-mines/pull/978); none of its Haar, gauge configuration, measure, or reflection definitions is rebuilt here.
