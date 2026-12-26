# Corrected folds of generic binary Cayley graphs

The single main result is `full_generic_primary_correspondence`, proving
`Claim.full_generic_primary_correspondence` in `Solution.lean`.

Let `K(w)` be the critical group of a connected weighted binary Cayley
multigraph with generator multiplicities `w`. Write `K₂(w)` for its entire
2-primary subgroup. A graph of rank `d` is generic if the sum of its
multiset of generators in `(Z/2)^d` is nonzero (Gao–Marx-Kuo–McDonald–Yuen,
Definition 2.1). The theorem is the following two-way correspondence,
for every `d ≥ 0`:

* If `w` is connected and generic of rank `d+1`, there is a connected
  loopless nongeneric multigraph `q` of rank `d` with
  `2 K₂(w) ≅ K₂(q)` as finite Abelian groups.
* Conversely, every connected nongeneric `q` of rank `d` has such a
  realization from a connected loopless generic `w` of rank `d+1`
  whose multiplicities have gcd one.

The smaller graph is a **corrected** fold: it need not be the ordinary
quotient graph. No equality of odd-primary groups or computation of the
whole sandpile group of an arbitrary code quotient is asserted. Loops in
the input have no effect. The specification uses the genuine integral
Laplacian on vertex functions, degree-zero divisors modulo its image,
and the actual subgroup of classes killed by a power of two. It does
not identify a fixed modular quotient with the full critical group.

## Mathematical mechanism

Split the binary group along its generator sum, with remaining group
`W`, and write the group ring in the basis `1,x`, where `x=[1]-1` and
`x²=-2x`. The true Laplacian is `U+xV`. Here `U` is the projected
Laplacian, while `V` is the negative sum of the generators crossing the
first binary coordinate. Its augmentation is odd; consequently `V` is
a unit over every finite ring of 2-power precision.

The Laplacian multiplication sends `(a,b)` to
`(Ua, Va+(U-2V)b)`. Eliminating the second coordinate gives the
augmentation-preserving cokernel isomorphism with the residual operator
`2U-U² V⁻¹`. Since the projected generator sum is zero, the reduction
of `U` belongs to the square of the binary augmentation ideal. The
integral coefficientwise half-square `U²/2` exists, and the residual is
`2D` with `D=U-(U²/2)V⁻¹`. Both `D` and its mod-two reduction have the
required augmentation properties. Every such `D` modulo a power of
2 is the Laplacian of a connected loopless nongeneric graph: lift each
negative nonzero-direction coefficient to a strictly positive integer
multiplicity and recover the zero coefficient from augmentation.

For the converse, choose the new first direction to have multiplicity
one and all other generators within `W`. Then `V=-1`, and the residual
halved operator is `F(U)=U+U²/2`. The inverse of `F` over all finite
binary precisions is the substantial additional construction. On the
binary augmentation-square ideal `Q`, the map `u ↦ u+γ(u)`, where
`γ` is the lift-independent half-square modulo two, is surjective:
for `u=a+xb`, its components are `a+γ(a)` and `(1+a)b`, and
`(1+a)²=1`. This gives the induction on the binary group rank. At
a higher precision `m=2^k`, the exact change is

```
F(P+mH)=F(P)+m(1+P)H+m²H²/2.
```

The residual binary correction is therefore solved by the same unit
`1+P mod 2`. Induction lifts to every precision with genuine integral
augmentation-zero representatives, preserving the nongeneric parity.

Finally, the paper argument at arbitrary finite precision is promoted
to the full primary groups, not merely to matching orders or matching
mod-four ranks. The maximum principle gives that the rational kernel
of the connected Laplacian is exactly the constants, and rational
range plus denominator clearing proves finiteness of the genuine
critical group. Integral degree-zero reduction identifies its modular
quotients with the modular Laplacian quotients. Doubling the relation
subgroup loses exactly one power of two. On finite primary groups a
stable finite quotient determines the entire group: if the quotient
at precision `2^(k+1)` is already killed by `2^k`, iteration of
`2^k P=2^(k+1)P` forces `2^k P=0`. In the reverse direction this
also establishes stability of the initially unknown larger graph.

The proof files follow these steps: `Coordinates`, `Quadratic`,
`DividedSquare`, `GraphRing`, `IntegralLift`, `Residue`,
`CokernelReduction`, `FinitePrecision`, `IntegralCritical`,
`FiniteCritical`, `Primary`, `Solution`.

## External mathematical delta

* Gao, Marx-Kuo, McDonald and Yuen, [Sandpile Groups of Cayley Graphs
  of F₂ʳ](https://arxiv.org/abs/1912.06919v3), Definition 2.1,
  Theorems 1.1 and 2.9, Proposition 2.12 and Remark 2.13: the generic
  count of nontrivial even factors, a nongeneric bound and the
  mod-two folded-cube observation. The theorem here controls all
  higher exponents as a group correspondence for arbitrary mixed
  generators, rather than only the count of even factors.
* Luengo, [The Dancing Sand Theorem](https://hexagonmath.org/abs/2610.00205),
  version 12, Theorem DW and Section 10.8: the exact full-primary
  fold law for ordinary hypercubes and their antipodal folds.
  Section 11.1 asks about computing the two-parts of other cube
  quotients, noting the special nature of the antipode. We neither
  claim the already-proved hypercube result nor solve that full
  computation question. Instead we establish an all-rank corrected
  quotient theorem for arbitrary generic binary multigraphs, with a
  constructive converse covering every connected nongeneric graph.
  The explicit correction `U-(U²/2)V⁻¹` and its inverse-lifting
  realization are not supplied by the antipodal-fold theorem.
* Betzer, [Sandpile groups of Cayley graphs over F₂ʳ: Sylow-2
  structure, isospectral counterexamples, and Boolean incidence
  algebra](https://doi.org/10.5281/zenodo.22065778), Sections 11.5–11.10:
  isospectral nongeneric examples and the behavior of the parity
  rank. No isospectral or fixed-rank bound is claimed here.
* Cox–Steib, [arXiv-style preprint 2612.01138v1](https://hexagonmath.org/pdf/2612.01138v1),
  Lemmas 14.2–14.5 and Example 3.12: binary augmentation-algebra rank
  bounds. These concern binary-rank information, not an isomorphism
  of full primary groups or realization of every nongeneric graph
  by an inverse half-square transformation.

The directly inspected sources include the published Gao et al. paper,
Luengo's version-12 theorem and open-questions text, Betzer's manuscript,
and the Cox–Steib preprint. Topic-scoped literature and public
formalization searches were refreshed on 26 December 2026. No
external code is used. Search coverage is not an assertion of exhaustive
bibliographic novelty; in particular unpublished results may exist.
