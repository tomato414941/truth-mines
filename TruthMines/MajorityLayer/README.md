# A layer bound towards majority versus composite modular circuits

Draft. The target in [Main.lean](Main.lean) is a pair of **implications from the planar tensor inequalities** in [Prices.lean](Prices.lean). Those inequalities specialize [Euclidean geometry in the asymptotic spectrum of tensors, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) and the [copying proposition](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex). They are not formalized existence results here. The proofs of the implications are in progress.

## Target

Write $t=\lfloor n/247296\rfloor$. Let $K$ be a field in which $2\ne0$. On binary inputs put

$$
 f(x)=\sum_{i=1}^s a_i 1_{V_i}(x)(-1)^{Q_i(x)}
$$

with arbitrary binary affine subspaces $V_i$, coefficients in $K$ and binary quadratics $Q_i$. Suppose $f$ vanishes at every weight less than $w$, where $n/3\le w\le2n/3$. Then $f$ is nonzero on at most a fraction $(s^2+1)2^{-t}$ of the layer of weight $w$.

Over the three-element field this would give $2^t\le (s+2)^{32}$ for [the mixed model](Defs.lean) computing majority, with ties accepted. Here $s$ bounds the number of inputs to the outer OR or AND, the number of summands in each top modular test, and the number of affine subspace indicators in each middle ternary residue. The binary residue may be any dense quadratic. A middle output is an arbitrary table of the two residues, with values modulo three. A top test is an arbitrary table of the sum modulo three. We take the OR of nonzero tests, or its negation.

In particular this includes an OR or AND of $\mathrm{MOD}_3\circ\mathrm{MOD}_6\circ\mathrm{AND}_2$ circuits of total size $s$, with negations, constants and repeated wires (allow an extra constant gate if needed). For the middle zero test reduce the incoming integer sum both modulo two and modulo three. A conjunction of at most two literals is quadratic over the binary field and an indicator of a flat. Repeated occurrences of one gate combine into a coefficient. Output negations and outgoing coefficients are absorbed in the tables. An AND uses the complements of the top tests.

There is no symmetry or sparsity assumption on the binary quadratic forms. This is a restricted case of [TCS-1056](https://vaclavrozhon.github.io/TCS500/index.html#TCS-1056), not a resolution for arbitrary depth. Neither the constant degree hypothesis for AND nor the case of general modulus-six gates at both levels follows. The proof needs exact vanishing below a layer. It does not apply to bounded-error approximations.

## The external input

Use the spectral point $R$ on $A=(144,17)$, $B=(-144,17)$, $A'=-A$, $B'=-B$ and $O=(0,0)$ over $K$. Adjoin one-dimensional unused factors. The width is the half-perimeter $322$. On the triangle $A,B,O$ take $T=R^{322}$. The same $T$ applies on $A',B',O$ by distance invariance. These are the fields of the hypothesis `PlanarLaws`:

* Both functions are nonnegative. Multiplicativity gives the square rule. Contracting two triangles at the origin uses a local bilinear pairing regarded as a linear map on the paired legs. Thus the rectangle value to power $322$ is at most the product of the two triangle values. Folding a direct sum gives both addition inequalities.
* A shared label of size $q$ at specified sites contributes $q^d$ to the $322$nd power, with $d$ the width of those sites. The triangle network is a local image of two wires and one three-party diagonal, with lengths $145,145$ and width $289$. The tree network uses three wires of lengths $288,34,34$. Their local maps are displayed as explicit sums in the definitions.
* Copying a label from either opposite pair to the two remaining corners costs the width increment $322-290=32$, applying the copying proposition twice. A label given by functions of the local indices can first be appended there by local maps. A nonzero diagonal of length $m$ selected by local index maps gives value at least $m$ by restriction and rescaling. Zero-size arrays can be assigned value zero.

No assumed inequality mentions phases, codes, Boolean inputs or majority.

## Proof strategy

1. **Two copies of a phase.** On binary spaces $X,Y,Z$ with product $V$, consider an individual summand on a translate of a subspace $W\le V$. In two copies replace the second input by the difference from the first, a local operation. The product of the two signs is now linear in the first input up to a sign depending on the difference. For a fixed difference $u\in W$ the Fourier labels of the first input lie in $B(u,-)+W^\perp$, where $B$ is the polar form. Thus the pairs of differences and Fourier labels form a linear space of size $|V|$. This uses only character orthogonality and invertibility of two.
2. Project that space onto the first two parties. Its relation splits into disjoint complete bipartite components, all of equal dimensions. Write $J$ for the set of components, $I,L$ for the two fibers. Then $|I||J|\le |X|^2$, $|L||J|\le |Y|^2$, $|I||J||L|\le |V|$. All coefficients at the third party can be arbitrary functions of those three indices. The triangle network bound gives
$$
 T(\text{phase})^2\le (|I||L|)^{145}|J|^{289}
 \le (|X||Y|)^{288}|V|.
$$
3. **Controlled permutations.** Put $b=2^t$, $r=322t$, $k=64r$. Use a binary linear code from $r$ to $k$ bits of distance at least $k/4$. For a uniform linear map and a fixed nonzero message the expectation of two to the number of zero coordinates is $(3/2)^k$. Summing over messages proves existence. For each control $c$ exchange the corresponding positions in two $k$-bit strings where its code bit is one. Use $X=(c,x)$, $Y=y$, $Z=(u,v)$, with $(x,y)$ the exchanged output of $(u,v)$. The triangle estimate is $T^2\le(b^{37409})^{322}$.
4. **Glue two copies** of a graph-supported sum across $Z$. The idea of reflection and gluing comes from [Liu and Zhou, Section 2](https://arxiv.org/pdf/2612.02236#page=4), and separated controls are related to [Labib and Russo, Section 3](https://arxiv.org/pdf/2612.22763#page=5). Each of the $s^2$ pairs costs at most $b^{37409}$ in $R$. For fixed unequal controls at least $k/4$ positions are exchanged in the relative permutation. Hence at most $2^{2k-k/4}$ left index pairs $(y,x')$ occur. Across the top edge send the pair, and down the two vertical edges send the two lower data indices. This is a tree network of value at most $b^{36608}$ for arbitrary coefficients. All unequal pairs together cost at most $b^{36608+644}$. Subtract them to retain a weighted diagonal across opposite corners. The two copying inequalities turn it into a four-party diagonal with value at least the number of nonzero graph entries. The factor paid is $(|X||Y|)^{32/322}=b^{4128}$. Since $|X||Y|=b^{41538}$, the fraction of nonzero entries is at most $(s^2+1)/b$. Arbitrary holes and arbitrary nonzero weights are permitted.
5. **Layer encoding.** For a control bit $a$ and two pairs of data bits require $x+y=u+v$ and $x=u+a(u+v)$. Use one affine bit for the first equality. For the second use indicators of $x+u=0$, $x+v=0$, $x+u+a=0$ and $x+v+a=1$. Exactly three of those four pass when the second equality holds, and only one otherwise. The word of length $5k$ achieves weight $4k$ precisely on the graph. Pad by constants to the required weight and length. Averaging over coordinate permutations transfers the graph bound to the uniform layer.
6. **Circuits.** A mixed table can be expanded in the two binary characters and interpolated in the ternary residue in degree two. A top table also needs only degree two. Products add quadratic exponents and intersect flats. The OR cover uses the layer bound and a union bound. For an AND complement the inputs and the output tests.

## Comparison

[STACS 2025](https://arxiv.org/abs/2311.17440) and [MFCS 2026](https://arxiv.org/abs/2607.10236) discuss the related AND problem and its restrictions. [Pago](https://arxiv.org/abs/2604.04760) uses block symmetry. The stabilizer results above work over the complex numbers. Here the desired field includes characteristic three, and a graph can have arbitrary missing entries and arbitrary weights. The two-copy Fourier calculation avoids invoking a classification of tripartite stabilizer states.
