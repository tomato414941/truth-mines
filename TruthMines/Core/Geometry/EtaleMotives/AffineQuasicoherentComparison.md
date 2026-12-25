# Affine quasi-coherent module comparisons

[AffineQuasicoherentComparison](AffineQuasicoherentComparison.lean) proves
both assertions of the Stacks Project, [Lemma 26.7.3
(tag 01I9)](https://stacks.math.columbia.edu/tag/01I9), for arbitrary
commutative rings and ring homomorphisms. The pullback and direct image
are the actual Mathlib `Scheme.Modules.pullback` and
`Scheme.Modules.pushforward` along `Spec.map`. The comparison uses the
natural isomorphism `gammaPushforwardIso` of genuine global sections
with restriction of scalars, its adjunction mate `tildePullbackIso`,
and the existing Mathlib localization/counit theorem to construct
`tildePushforwardIso`. Both maps preserve the genuine quasi-coherence
predicate.

The full-subcategory functors `qcPullback` and `qcPushforward` restrict
the actual scheme-module functors to the native quasi-coherent objects.
The `qcPullbackTildeIso`, `qcPushforwardTildeIso`,
`qcPullbackGammaIso`, and `qcPushforwardGammaIso` natural isomorphisms
identify them with extension/restriction of scalars under Mathlib's
canonical `tildeEquiv`, in both directions. No new notion of a module
sheaf or quasi-coherence is introduced. This is the affine functorial
comparison, not a claim of fpqc effective descent for arbitrary
quasi-coherent sheaves.
