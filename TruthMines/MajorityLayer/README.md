# Exponential layer bounds for mixed modular majority

[Layer.lean](Layer.lean) and [Main.lean](Main.lean) prove **implications from the planar tensor inequalities** in [Prices.lean](Prices.lean). The external input comes from [Euclidean geometry in the asymptotic spectrum of tensors, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L60) and its [copying proposition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex#L47-L117). The specialization is detailed below. The Lean proofs here do not establish the existence of the prices.

## Results

Write $t=\lfloor n/247296\rfloor$. Let $K$ be a field in which $2\ne0$. On binary inputs put

$$

 f(x)=\sum_{i=1}^s a_i 1_{V_i}(x)(-1)^{Q_i(x)}

$$

with arbitrary binary affine subspaces $V_i$, coefficients in $K$ and binary quadratics $Q_i$. Suppose $f$ vanishes at every weight less than $w$, where $n/3\le w\le2n/3$. Then $f$ is nonzero on at most a fraction $(s^2+1)2^{-t}$ of the layer of weight $w$.

Over the three-element field this gives $2^t\le (s+2)^{32}$ for [the mixed model](Defs.lean) computing majority, with ties accepted. Here $s$ bounds the number of inputs to the outer OR or AND, the number of summands in each top modular test, and the number of affine subspace indicators in each middle ternary residue. The binary residue may be any dense quadratic. A middle output is an arbitrary table of the two residues, with values modulo three. A top test is an arbitrary table of the sum modulo three. We take the OR of nonzero tests, or its negation.

The [modulus-six specialization](Six.lean) uses natural wire multiplicities, then actual reductions modulo six and three. It includes an OR or AND of $\mathrm{MOD}_3\circ\mathrm{MOD}_6\circ\mathrm{AND}_2$ circuits of total size $s$, with negations, constants and repeated wires (allow an extra constant gate if needed). For the middle zero test reduce the incoming integer sum both modulo two and modulo three. A conjunction of two affine binary tests is quadratic over the binary field and an indicator of a flat. Thus the same bound allows arbitrary parity tests, including literals and their complements, as inputs to those conjunctions. Repeated occurrences of one gate combine into a coefficient. Output negations and outgoing coefficients are absorbed in the tables. An AND uses the complements of the top tests.

There is no symmetry or sparsity assumption on the binary quadratic forms. This treats a restricted case of [TCS-1056](https://vaclavrozhon.github.io/TCS500/index.html#TCS-1056). Arbitrary depth remains open. Neither the constant degree hypothesis for AND nor the case of general modulus-six gates at both levels follows. The proof needs exact vanishing below a layer. It does not apply to bounded-error approximations.

## The external input

The [external statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L60) allows any field. Its scalar field is the field $K$ of coefficients here. In particular $K$ can be the three-element field itself. The real Hilbert space in the statement is used only for positions. Use the spectral point $R$ on $A=(144,17)$, $B=(-144,17)$, $A'=-A$, $B'=-B$ and $O=(0,0)$ over $K$. Adjoin one-dimensional unused factors. The [width is the half-perimeter](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L84-L94) $322$. On the triangle $A,B,O$ take $T=R^{322}$. The same $T$ applies on $A',B',O$ by distance invariance. The following checks explain the hypotheses collected in `PlanarLaws`.

* [Spectral points](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex#L9-L36) are nonnegative. Multiplicativity gives the square rule. Contracting two triangles at the origin uses a local bilinear pairing regarded as a linear map on the paired legs. Thus the rectangle value to power $322$ is at most the product of the two triangle values. Folding a direct sum gives both addition inequalities.
* A shared label of size $q$ at specified sites contributes $q^d$ to the $322$nd power, with $d$ the width of those sites. The triangle network is a local image of two wires and one three-party diagonal, with lengths $145,145$ and width $289$. The tree network uses three wires of lengths $288,34,34$. Their local maps are displayed as explicit sums in the definitions.
* For copying from $AA'$ start by appending $u(a)$ and $v(a')$ to the local basis indices. A nonzero entry has $u(a)=v(a')$ by the support premise. The opposite pair has width $290$. Appending the same label at $B$ produces a triangle of side lengths $290,288,34$ and width $306$. Appending it at $B'$ gives width $322$. By the [copying proposition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex#L47-L117) the two increments are $16$ and $16$. Discarding the extra local copies at $AA'$ is a local map. Thus on taking powers $322$, the factor is at most $q^{32}$ for an alphabet of size $q$. For $BB'$ exchange the two pairs. The proposition works over the original field. Its proof uses price-preserving field extension for interpolation and integer exponents for the degenerations.
* The four corners alone have the full width $322$. A diagonal restriction of length $m$ therefore certifies $R\ge m$. The four local maps may select basis indices, and one further local scaling makes the nonzero diagonal entries equal to one. Empty index sets cause no problem. Set the price functions to zero on zero tensors, including arrays with an empty factor. All laws are only required for finite bases. Extend the functions by zero on other types.

No assumed inequality mentions phases, codes, Boolean inputs or majority.

## Proof

### Two copies of a phase

On binary spaces $X,Y,Z$ with product $V$, consider an individual summand on a translate of a subspace $W\le V$. For two inputs take their difference and keep the first input. This is a local coordinate change. The product of the two signs is now a linear character of the first input times a sign depending on the difference. For a fixed difference $u\in W$ the Fourier labels of the first input lie in $B(u,-)+W^\perp$, where $B$ is the polar form. Thus the pairs of differences and Fourier labels form a linear space of size $|V|$. Concretely, for a summand $c1_{a+W}(-1)^Q$ the term indexed by $u\in W,\ell\in W^\perp$ contributes at $v,v'$ only for $v'=u+v$. Its value there is

$$

 \frac{c^2}{|W^\perp|}(-1)^{Q(u)+Q(0)+\ell(a)}(-1)^{B(u,v)+\ell(v)}.

$$

Summing in $\ell$ checks membership of $v$ in the translate by character orthogonality. The denominator is a power of two. In [Fourier.lean](Fourier.lean) and [PhasePrice.lean](PhasePrice.lean) the difference tests and characters are themselves the local maps, so the expansion gives the original square directly.
### Cost of a linear relation

[Project that space](Relation.lean) onto the first two parties. Its relation splits into disjoint complete bipartite components, all of equal dimensions. Write $J$ for the set of components, $I,L$ for the two fibers. Then $|I||J|\le |X|^2$, $|L||J|\le |Y|^2$, $|I||J||L|\le |V|$. All coefficients at the third party can be arbitrary functions of those three indices. The triangle network bound gives

$$

 T(\text{phase})^2\le (|I||L|)^{145}|J|^{289}
 \le (|X||Y|)^{288}|V|.

$$

### Controlled permutations

Put $b=2^t$, $r=322t$, $k=64r$. Use a [binary linear code](Code.lean) from $r$ to $k$ bits of distance at least $k/4$. For a uniform linear map and a fixed nonzero message the expectation of two to the number of zero coordinates is $(3/2)^k$. Summing over messages proves existence. For each control $c$ exchange the corresponding positions in two $k$-bit strings where its code bit is one. Use $X=(c,x)$, $Y=y$, $Z=(u,v)$, with $(x,y)$ the exchanged output of $(u,v)$. The triangle estimate is $T^2\le(b^{37409})^{322}$.
### Gluing

Glue two copies of a graph-supported sum across $Z$. The idea of reflection and gluing comes from [Liu and Zhou, Section 2](https://arxiv.org/pdf/2612.02236#page=4), and separated controls are related to [Labib and Russo, Section 3](https://arxiv.org/pdf/2612.22763#page=5). Each of the $s^2$ pairs costs at most $b^{37409}$ in $R$. For fixed unequal controls at least $k/4$ positions are exchanged in the relative permutation. Hence at most $2^{2k-k/4}$ left index pairs $(y,x')$ occur. Across the top edge send the pair, and down the two vertical edges send the two lower data indices. This is a tree network of value at most $b^{36608}$ for arbitrary coefficients. All unequal pairs together cost at most $b^{36608+644}$. Subtract them to retain a weighted diagonal across opposite corners. The sign is placed in a local tree factor. The remaining coefficients are squares of the graph weights, by injectivity at fixed control. The two copying inequalities turn it into a four-party diagonal with value at least the number of nonzero graph entries. The factor paid is $(|X||Y|)^{32/322}=b^{4128}$. Since $|X||Y|=b^{41538}$, the fraction of nonzero entries is at most $(s^2+1)/b$. Arbitrary holes and arbitrary nonzero weights are permitted.
### Layer encoding

For a control bit $a$ and two pairs of data bits require $x+y=u+v$ and $x=u+a(u+v)$. Use one affine bit for the first equality. For the second use indicators of $x+u=0$, $x+v=0$, $x+u+a=0$ and $x+v+a=1$. Exactly three of those four pass when the second equality holds, and only one otherwise. The word of length $5k$ achieves weight $4k$ precisely on the graph. Pad by $w-4k$ ones and $n-w-k$ zeros, both nonnegative since $12k\le n$. Averaging over coordinate permutations transfers the graph bound to the uniform layer.
### Circuits

A mixed table can be expanded in the two binary characters and interpolated in the ternary residue in degree two. A top table also needs only degree two. Products add quadratic exponents and intersect flats. The OR cover uses the layer bound and a union bound. For an AND complement the inputs and the output tests. The first covered weight is then $\lfloor n/2\rfloor+1$, whereas the ordinary OR case uses $\lceil n/2\rceil$. The proof handles $n<247296$ directly from the claimed bound.

The [table expansion](Mixed.lean) costs $L(s)=1+s+s^2$ for a univariate table applied to a sum of length $s$. A mixed summand takes $2L(s)$ terms and a top test takes $M(s)=L(2sL(s))$. Thus the covering estimate gives $2^t\le s(M(s)^2+1)\le(s+2)^{32}$.

## Comparison and scope

* [Ryan's field theorem](https://github.com/jackryan225/exponential-stabilizer-rank/blob/59987755919e4cd4906cb2a8ac5a85a9c39595db/unconditional/Solution.lean#L42-L50) already gives exponential stabilizer rank for the full tensor powers of a T state, including in characteristic three after adjoining an eighth root. A lower bound for **one exact majority output** in a class closed under restrictions and small linear combinations can be obtained from that theorem. Pad the input to obtain all thresholds on a smaller cube and interpolate the T-state weight profile by their differences. This observation does not turn a one-sided sum with unspecified weights and arbitrary holes into such a profile. The layer estimate is what handles an outer unbounded AND or OR of tests with no individual symmetry. [Liu and Zhou](https://arxiv.org/abs/2612.02236) and [Labib and Russo](https://arxiv.org/abs/2612.22763) address exact and approximate complex stabilizer rank. The argument here is exact and does not need a tripartite classification theorem.
* [Denadai, Theorems 32.6 and 32.7](https://zenodo.org/records/24842354) impose a sub-square-root bound on the number of summands coming from the other characteristic. [Tomar, Theorem 3.3](https://arxiv.org/pdf/2612.00720#page=12) concerns inner product with weighted symmetric bottom gates. [Pago](https://arxiv.org/abs/2604.04760) studies block symmetry. [STACS 2025](https://arxiv.org/abs/2311.17440) and [MFCS 2026](https://arxiv.org/abs/2607.10236) address the related AND problem. The target here is the central layer of majority itself.
* An [external formalization of spectral-plane existence](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean#L65-L71) has a different interface. This package does not import it or claim a kernel-checked bridge. The input here is the finite consequence of the paper described above.

## Proof map

* [Prices](Prices.lean) and [Defs](Defs.lean) give the hypotheses and model.
* [Fourier](Fourier.lean), [Relation](Relation.lean), [PhasePrice](PhasePrice.lean) give the one-phase bound.
* [Rectangle](Rectangle.lean), [Gluing](Gluing.lean), [GraphBound](GraphBound.lean) give both cut estimates and the density bound for a supported graph.
* [Code](Code.lean), [Swaps](Swaps.lean), [Affine](Affine.lean), [Encoding](Encoding.lean), [Average](Average.lean) transfer this bound to the cube in [Layer](Layer.lean).
* [Algebra](Algebra.lean), [Mixed](Mixed.lean), [Six](Six.lean), [Main](Main.lean) apply the bound to the modular gates.
