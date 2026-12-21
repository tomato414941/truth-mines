# Elliptic arithmetic, modular symbols and Iwasawa theory

Maintainer-approved Core foundation track: **elliptic-iwasawa**.
No new open-problem result is claimed.

## First interface: arithmetic descent

- **ContinuousCohomology.lean** realizes continuous H¹ as the image of
  locally constant Mathlib one-cocycles in Mathlib H¹. It reuses the
  abstract inflation–restriction complex; the theorem here is exactness
  after restricting to the continuous classes.
- **GaloisPoints.lean** supplies the discrete coefficient module of
  nonsingular Mathlib Weierstrass points over the algebraic numbers,
  with the absolute Galois action from Core Arith. The point at infinity
  is preserved, and the base-field points identify with the invariants.
- **Descent.lean** applies the continuous exact sequence to the actual
  point module. Future Selmer local conditions can use this H¹ and
  restrict along the existing local and global Galois maps.

Classical reference: Brian Conrad, [Galois representations, Proposition
0.107](https://math.stanford.edu/~conrad/252Page/handouts/galoisrep.pdf#page=49).
The continuous coefficient action means each orbit map is locally
constant when points have the discrete topology. No finiteness of that
module is assumed. Quotient groups use the quotient topology.

## Agreed boundary for the modular side

The following paths give the shared organization for follow-up PRs;
they do not declare unfinished results in Lean.

- **ModularCurves/Gamma0Cusps.lean** will use Mathlib's cusp orbits for
  Gamma0 at positive integral level, in the existing real GL₂ action.
  Its classical target is the standard classification of cusp labels
  and the cusp-width formula.
- **ModularSymbols/** will use those same cusps and Mathlib's modular
  forms, not a second cusp or modular form model.
- **LFunction/** will use Mathlib's WeierstrassCurve.LSeries and
  cusp-form Mellin transforms. A continuation must agree with the
  original L-series on its half-plane of convergence. It must not use
  a raw evaluation of that series at the central point as a proxy.

The arithmetic and modular modules do not import one another to define
their basic objects. Both use Mathlib's Weierstrass model when a curve
appears. Later compatibility can use the existing Core places, adele,
and local/global arithmetic interfaces, and the Automorphic namespace
once available.
