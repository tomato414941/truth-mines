# Local automorphic foundations for GL(n)

This package implements the local structures for the maintainer-approved
`gln-automorphic` track. It reuses Mathlib's matrix general linear group,
valuations and representation invariants and Core's existing finite places
and adele ring.

- `LocalGL.lean` defines the upper triangular Borel, the embedded integral
  subgroup, the Iwasawa decomposition statement and the adelic evaluation map.
- `Spherical.lean` defines finite-place fixed vectors and the multiset
  convention for Satake eigenvalue data and its inverse Euler polynomial.
  The existence of Satake parameters for unramified representations and the
  Satake isomorphism are not part of this initial interface.

The first proof target is the standard Iwasawa decomposition for all matrix
ranks, with the same valuation ring used by Core's adeles. See
[Satake, §8.2](https://www.numdam.org/item/PMIHES_1963__18__5_0.pdf).
