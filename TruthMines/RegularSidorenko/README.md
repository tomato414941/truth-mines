# Regular completion for Sidorenko's inequality

The question is whether requiring every vertex of a bipartite **pattern** to have the same degree can prevent a violation. Regularity of the **host** alone is well studied, for example in [Coregliano and Razborov](https://arxiv.org/abs/2108.06599). In the [twelve-vertex construction of Mira](https://hexagonmath.org/pdf/2612.02907v1), the host is regular and the pattern has degrees three and four.

## The theorem

Let $X$ be a finite probability space with positive masses $\mu$. Let $W\ge 0$ have row means one, and write $Th(x)=\sum_y\mu(y)W(x,y)h(y)$. Suppose $d\ge 2$ and

$$
\|Th\|_d < 1 \qquad
\text{for every nonconstant } h\ge 0
\text{ with } \|h\|_{d/(d-1)}=1 .
$$

If any simple bipartite pattern of maximum degree at most $d$ has density below one in $W$, so does a simple $d$-regular bipartite pattern in **the same** $W$. See `regular_completion` in [Completion.lean](Completion.lean).

In [Basic.lean](Basic.lean) the input is written $h=f^{d-1}$, so that $\mathbb E f^d=1$. Both parts of a pattern are disjoint copies of a finite type $V$. One can pad a smaller part with isolated vertices. The maps $\ell,r:E\to V$ must give distinct pairs of endpoints. On each side the list of missing incidences supplies exactly $d-\deg(v)$ occurrences of each vertex $v$. The definitions `fills` and `regular` express these multiplicities by equality of sums against all natural-valued functions on $V$. Singleton indicators read off individual multiplicities. Density averages over all vertex maps with independent labels, allowing coincidences.

## Why the completion works

A matching can create strong correlations, so adding edges individually need not preserve a deficit. The proof bounds a whole matching by one-variable tests, then adds isolated vertices to control all the tests simultaneously.

1. **One matching.** Fix two words $x,y$ of length $N>0$. Let $p$ be the empirical distribution of $y$ and $f=(p/\mu)^{1/d}$. Each word with those frequencies occurs $\prod_z (Np_z)!$ times among permutations of $y$. Give a word $z$ the weight $\prod_i\mu(z_i) f(z_i)^{d-1}$. On this frequency class the weight is constant and positive. In the weighted sum of edge products, extending from this class to all words gives $\prod_i T(f^{d-1})(x_i)$. Using the factorial bound in [Matching.lean](Matching.lean) gives

   $$
   \mathbb E_\sigma \prod_i W(x_i,y_{\sigma(i)})
   \le [e(N+1)]^{|X|}\prod_i T(f^{d-1})(x_i) f(y_i).
   $$

   Sum the right side over all possible frequency tables so the tests can be chosen independently of the words. There are at most $(N+1)^{|X|}$ tables.

2. **The block.** Index missing incidences by $P$ on each side. Use groups indexed by binary strings on $P\times [d]$. Each group contains $d$ copies of the input pattern and $m$ layers, each with a fresh pair of isolated vertices per $u\in P$. For each group $g$, index $u$ and copy $i$, form a list of the missing left incidence $u$ on copy $i$ and one left vertex indexed by $u$ in each layer. The corresponding right list is in the group obtained by flipping bit $(u,i)$ of $g$. Take $n$ copies of the entire block. For each $(g,u,i)$, independently match the two lists across all copies, using a permutation of $n(m+1)$ slots.

3. **Degrees and simplicity.** Each missing incidence is used once and each fresh vertex is used $d$ times. Original edges stay within a group. For every added edge the two groups identify the flipped bit, hence the matching. Within a matching the left slots are distinct vertices. [Pattern.lean](Pattern.lean) also identifies the density of this edge list with the sum used in the matching estimate.

4. **Uniform control.** The one-variable tests in one block give $A(f)F(f)^m$, where $A$ is the contribution of the original copies and $F$ the contribution of one layer. Here $f$ denotes the tuple of tests. At the all-one tuple, $A$ is a positive integer power of the input density, strictly below one. Within a layer, each pair of fresh vertices contributes the expectation of the product of $d$ terms $T(f_b^{d-1})(x)f_{b'}(y)$ with independent $x,y$. The arithmetic-geometric mean inequality bounds this by the average of their $d$-th moments. These are at most one, strictly so whenever the left test is nonconstant. Every test occurs on the left. Thus $0\le F\le1$ with equality at the upper end only at the all-one tuple. By continuity and compactness, a single $m$ makes $A F^m\le\rho<1$ everywhere. See [Block.lean](Block.lean) and [Uniform.lean](Uniform.lean).

5. **Replication.** With $m$ fixed, the number of matchings to choose independently is fixed. For any fixed tuple of tests the sum factors over the $n$ copies. [Gluing.lean](Gluing.lean) bounds the expected density by a polynomial in $n$ times $\rho^n$. For some $n$ this is below one, giving the required deterministic choice.

The induced norm in step 4 also appears in [Galanis, Štefankovič and Vigoda, section 3](https://www.cs.rochester.edu/u/stefanko/Publications-new/J31.pdf) for random regular bipartite graphs. Here prescribed copies of an arbitrary deficient pattern remain intact and the additional vertices force contraction away from the constant tests.

## A finite simple graph test in degree four

For a regular simple host $G$ of positive density $p$, put $W=\mathbf{1}_{E(G)}/p$ and let $J$ be the all-one kernel. [Fourth.lean](Fourth.lean) uses the polynomial inequality

$$
10^8\,\mathbb E\left[\big((T-J)(uv)\big)^4\right]
  \le (\mathbb E u^2)^2\,\mathbb E v^4
$$

for all real $u,v$. This is the bound $\|T-J\|_{4/3\to4}\le 1/100$ in factored form. Hölder gives one implication. For the other, factor any input $h$ as $\operatorname{sgn}(h)|h|^{2/3}\cdot |h|^{1/3}$.

For $f\ge0$ with $\mathbb E f^4=1$ and $f\ne 1$, let $a=\mathbb E f^3$. The proof uses $\mathbb E(f^2-1)^2\le4(1-a)$ and factors $f^3-1$ as $(f^2-1)(f^2+f+1)/(f+1)$. For $b=T(f^3)-a$ this gives $10^4\,\mathbb E b^4\le(1-a)^2$ and $\mathbb E b=0$. Expanding the fourth power gives $\mathbb E(a+b)^4<1$ even for $a$ arbitrarily close to one.

[Incidence.lean](Incidence.lean) checks the endpoints in equation (1) of Mira and gives `four_regular_of_incidence`. Its hypotheses include **both** the centered bound for $G$ and $t(H,G)<p^{20}$ for that incidence graph. Its conclusion gives a simple 4-regular bipartite pattern $R$ with $t(R,G)<p^{|E(R)|}$. The formal development leaves the two host-specific estimates as explicit hypotheses.
