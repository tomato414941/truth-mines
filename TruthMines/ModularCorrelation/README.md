# Exponential correlation bounds for modular counting over finite fields

This module is the base case of [MixedCut](../MixedCut/README.md). It claims no new result. For every fixed period its statement follows from published work, as explained under Context. It is proved here directly so that the bound for mixed covers of majority has a complete formal proof.

## Statement

Let $K$ be a finite field of size $q$ and let $m\ge2$ be an integer nonzero in $K$. Let $P$ be any polynomial over $K$ of degree at most $d$, $d\ge1$, on $n$ inputs. Take $x$ uniformly in $\{0,1\}^n$ and put $R=|x|\bmod m$. Set

$$
 D=(q-1)d,\qquad L=2(16mD)^2,\qquad
 \epsilon=(m-1)(31/32)^{\lfloor n/L\rfloor}.
$$

We prove the two inequalities

$$
 \begin{aligned}
 m\Pr[g(P(x))=R]&\le1+\epsilon,\\
 |\mathbb E f(P(x))u(R)|&\le\epsilon .
 \end{aligned}
$$

Here $g:K\to\mathbb Z/m\mathbb Z$ is arbitrary. The complex tests $f,u$ have absolute value at most one and $\sum_{j=0}^{m-1}u(j)=0$. For instance $u(j)=\omega^j$ for a root of unity $\omega\ne1$ with $\omega^m=1$. There is no symmetry or sparsity condition on $P$. For $q=3$ and $m=5$ the block length is $51200d^2$. This is the case that MixedCut uses.

## Context

**The classical sums.** For coprime periods these are the exponential sums of [Bourgain](https://doi.org/10.1016/j.crma.2005.03.008) and of [Green, Roy and Straubing](https://doi.org/10.1016/j.crma.2005.07.011). The bound of [Chattopadhyay](https://eccc.weizmann.ac.il/report/2006/107/) for a polynomial of degree $d$ modulo $p$ against counting modulo $m$ is $\exp(-\Omega(n/(p2^{p-1})^d))$. These bounds give nothing once $d\ge\log_2 n$. [Chattopadhyay and Lovett, in the paragraph after their Theorem 6](https://www.tcs.tifr.res.in/~arkadev/linear_composite_1-4-11_full.pdf#page=5), asked for exponentially small upper bounds when the degree exceeds $\log n$, even when the modulus of the polynomial is prime.

**The barrier was broken in 2026.** [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, Theorem 3.3 and Corollary 3.4](https://arxiv.org/pdf/2609.28839#page=8) prove that the XOR of $k$ copies of a versatile function on blocks of $\ell$ bits has correlation at most $(4D/\sqrt\ell)^k$ with every Boolean table of a polynomial of degree $d$ over a finite field, where $D=(q-1)d$. A Boolean function on $\ell=2t+1$ bits is versatile when both of its level sets are interpolating sets for the polynomials of degree at most $t$ (their Lemma 3.1). Majority is versatile over every field, and parity is versatile in odd characteristic (their Lemma 3.2). The second fact is the case $m=2$ of the statement above.

**Every fixed period follows from that theorem.** A reviewer of [#1187](https://github.com/tomato414941/truth-mines/pull/1187) gave the following reduction. It is not formalized here. Let $r\ge2$ be coprime to the characteristic, let $\omega$ have order $r$, and let $U$ be the polynomials of degree at most $t$ on a block of $\ell=2t+1$ bits.

1. Every residue class of the weight modulo $r$ is an independent set of evaluation points for $U$. Over an extension field with a primitive $r$-th root of unity $\lambda$ the products $\lambda^{\sum_{i\in S}x_i}$ form a basis of all functions. On one residue class the product for $S$ is a scalar times the inverse product for the complement of $S$, and one of the two sets has at most $t$ elements.
2. $U$ is its own orthogonal complement for the pairing $\sum_x(-1)^{|x|}u(x)v(x)$. Hence the complement of an interpolating set is interpolating.
3. Rotate the phase $\varphi=\omega^{|x|}$ so that its most frequent value is $1$. Choose an interpolating set greedily in decreasing order of $\operatorname{Re}\varphi$. It contains the whole first residue class, and every initial segment of the order has at least half of its points in the set. Let $h$ be $+1$ on the set and $-1$ off it. Then $h$ is versatile, and summation by parts gives $\operatorname{Re}\mathbb E[h\varphi]\ge c$ with $c=(1-\cos(2\pi/r))/r$.
4. Write $\varphi=ch+R$. Then $\mathbb E|R|\le\sqrt{1-c^2}$. Expand the product of the block phases, fix the blocks that carry $R$, and apply the XOR theorem to the others. For a Boolean table the correlation is at most $(\sqrt{1-c^2}+4cD/\sqrt\ell)^k$. A bounded complex table is an average of Boolean ones in its real and imaginary parts.

With $\ell\ge256D^2/c^2$ the block factor is at most $1-c^2/4$, so the sum is $\exp(-\Omega_r(n/D^2))$. This holds in every characteristic coprime to $r$, including two.

**Characteristic two.** [Hosseini and Viola, Theorem 1](https://arxiv.org/pdf/2612.35411#page=2), posted on 21 December 2026, determine the maximum of $|\mathbb E(-1)^{P(x)}e^{i\theta|x|}|$ over binary polynomials of degree at most $d$ up to the factor $2/\pi$, for every angle. Their introduction says that the six authors above "also obtain an exponential upper bound with modular counting functions" and cites the first revision of ECCC report TR26-208. We could not read that revision: the ECCC server was unavailable on 22 December 2026. Version 2 on arXiv, of 11 October 2026, states only the case of parity. Nothing here depends on the answer, since the reduction above uses only the published lemmas.

**How the statement proved here compares.** The reduction gives block length about $256D^2/c^2$ and block factor $1-c^2/4$. For period three this is $1024D^2$ and $15/16$, which is better than our $4608D^2$ and $31/32$. From period five on our constants are better, because $c$ is about $2\pi^2/r^3$: in the exponent the reduction loses about $r^{12}$ where we lose $m^2$. For a fixed period this is a difference of constants. We do not claim it as a result.

Our proof adapts the basis rewriting method of [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, §2](https://arxiv.org/pdf/2609.28839#page=4) to $m$ residue classes at once, without passing through a versatile function. For $m\ge3$ the block does not split into two halves interpolated by the same Hamming ball, and the $m$ residue classes need not have equal size. We use a common **partial** list of monomials independent on each of the $m$ residue classes, with enough room inside that list for multiplication. The prefix condition below gives that list. We can complete the basis arbitrarily. A second change is to measure room by two constraints. A predictor for the whole residue then lets us retain only one of $m$ labels on a selected block.

The theorem concerns one polynomial over a field. It makes no assertion for a polynomial over a composite residue ring.

## 1. Common monomials on the residue classes

Write $x_A$ for the product of the variables in $A$ and identify an input with its support. Take an ordered list of $L$ coordinates. Put
$$
 v=16mD,\qquad N=v^2,\qquad L=2N,\qquad M=N-4mD,\qquad b=6D+1.
$$
For a subset $A$ define its excess
$$
 e(A)=\max_J(2|A\cap J|-|J|)
$$
over prefixes $J$ of the ordered coordinates, including the empty prefix. Use the list
$$
 \mathcal G=\{A:|A|\le M,\ e(A)\le b\}.
$$
We claim that $(x_A)_{A\in\mathcal G}$ is linearly independent **on every residue class of weight modulo** $m$.

First, on any $t\ge m(a+1)$ coordinates a multilinear polynomial of degree at most $a$ vanishing on a prescribed residue class is identically zero. For $a=0$ that class is nonempty. For $a>0$ pick any set $W$ of $m$ coordinates, set them all to one and subtract the specialization with them all zero. This difference vanishes on the same residue class in the remaining coordinates, and has degree at most $a-1$. It vanishes identically by induction. For every $(a-1)$-set $S$ outside $W$, the coefficient of $x_S$ in the difference is
$$
 \sum_{i\in W} c_{S\cup\{i\}},
$$
where $c$ are the original coefficients. For fixed $S$ these sums are zero for all $m$-sets outside $S$. At least $m+1$ coordinates are available. By exchanging one coordinate all the entries in the sum are equal. Since $m\ne0$ in $K$ they are zero. This eliminates the top degree. Apply induction to the lower degree on all $t$ variables.

Now suppose there is a nonzero dependence on one residue class. Of the nonzero coefficients of highest degree $a$ choose $A$ minimizing the sum of its coordinate indices. Think of $A$ as a string of ones and zeros in the remaining coordinates.

While $a>b$, there is a zero at $j$ with a later one. Otherwise the ones form an initial segment, contradicting $e(A)\le b$. Choose $i$ to be the **first remaining one after** $j$. Removing this pair cannot increase the maximum prefix excess. Prefixes ending before $j$ or after the pair see no change, and the intervening positions are all zeros, so no new maximum arises there. An arbitrary later one need not work.

Subtract the restriction with $x_i=0,x_j=1$ from the restriction with $x_i=1,x_j=0$. This preserves vanishing with the target residue decreased by one. The degree goes down by at least one and the coefficient at $A\setminus\{i\}$ is still $c_A\ne0$, since the exchanged set has smaller index sum. The new set again minimizes the index sum at top degree. Indeed a nonzero new coefficient of size $a-1$ comes from adding either $i$ or $j$ to its index set. The chosen set continues to have excess at most $b$ in the remaining coordinates.

After these steps the residual degree is at most $b$ and at least $L-2M=8mD\ge m(b+1)$ coordinates remain. This contradicts the first part and proves independence.

## 2. Room for multiplication

For each $A\in\mathcal G$ use $m$ basis labels with functions
$$
 x_A,\quad x_A 1_{\{|x|\equiv r\bmod m\}}\quad (1\le r<m).
$$
These functions are independent. Restrict first to residue zero and then to each remaining residue, using the preceding result. Complete arbitrarily to a basis of the block function space. Call the first label at $A$ plain. Give all $m$ labels at $A$ the same room
$$
 R_A=\min(M-|A|,\lfloor(b-e(A))/2\rfloor).
$$
Additional basis labels have room zero. A label is low if its room is at least $2D+1$ and high otherwise.

There are at least $2^L/32$ low labels. Indeed, the sets of low labels have $|A|\le M-2D-1$ and $e(A)\le2D-1$. For every subset of this size range violating the excess bound, flip membership on the shortest prefix where the excess reaches $2D$. This reduces the size by $2D$ and is injective, since the first prefix reaching excess $-2D$ in the result recovers the flip. Thus at least
$$
 \sum_{j=M-4D}^{M-2D-1}\binom{2N}{j}
$$
different sets remain. These $2D$ levels are within $6mD$ of $N$. Each binomial is at least half the central one, by multiplying consecutive ratios, each at least $1-2(6mD)/N$, and using $2(6mD)^2/N\le1/2$. Also $\binom{2N}{N}\ge 4^N/(2\sqrt N)$ by induction using consecutive central ratios. Multiply by $m$ labels per set to get the assertion.

When multiplying a basis function by a monomial on $s$ coordinates and an optional residue indicator, the room can fall by at most $s$. If it was at least $s$ and the label was from $\mathcal G$, use the union of monomial supports. Its size goes up by at most $s$ and its prefix excess by at most $2s$, and the residue product is expanded using the $m$ labels at that union. This never **increases** room. In all other cases the old room is at most $s$ and we can use the full basis. In particular a high-to-low transition requires the old room to be at most $s$.

Use the score
$$
 w=2R+(2D+1)1_{\rm high}.
$$
After the multiplication each resulting term has score at least $w-2s$, with an extra gain of at least $2D+1$ for a change of status. For low-to-high this is the new bonus. For high-to-low the new room is at least $2D+1$ while the old room was at most $s$, which pays for losing the bonus and still gives the extra gain.

## 3. Rewriting the products

Partition the inputs into $k=\lfloor n/L\rfloor$ full blocks and fix all remaining bits. Write $H=g(P(x))$ with the weight contribution of the fixed bits subtracted modulo $m$. Each indicator $1_{\{H=a\}}$ is a polynomial over $K$ of degree at most $D$ in the free bits. If the fixed support has size $t$, sum $1-(P-c)^{q-1}$ over $c\in K$ with $g(c)=a+t\bmod m$. Each original variable reads a block bit or a constant. Substitution and reduction of positive powers of Boolean bits to first powers cannot increase the degree.

Work on the agreement set $E$ where $H$ equals the sum of the block residues. Take all products of the block bases. Retain the product when all blocks are high, or when the **first** low label is plain. These products span every function on $E$.

To see this, consider a discarded product. At its first low block $j$ the label is $x_A 1_{\{|x^{(j)}|\equiv r\}}$. On $E$ replace the indicator by
$$
 \sum_{(t_i)_{i\ne j}}
 1_{\{H=r+\sum_{i\ne j}t_i\}}\prod_{i\ne j}1_{\{|x^{(i)}|\equiv t_i\}} .
$$
Expand the first indicator in monomials. Each monomial adds local degrees $s_i$ of sum at most $D$. Block $j$ still has enough room to take the union, and the new label there is plain. Use the preceding multiplication rule on all other blocks. Any discarded term produced must have a different set of low blocks. Its total score has therefore strictly increased, since $2D+1>2\sum_i s_i$. Inducting from maximum total score down proves the spanning claim, as products of the full bases span before restriction.

Among products with some low label the fraction retained is exactly $1/m$. The all-high fraction is at most $(31/32)^k$. Hence
$$
 m |E|\le 2^{kL}(1+(m-1)(31/32)^k).
$$
Summing over all assignments of the fixed bits proves the prediction inequality. This includes $k=0$, when every product is retained and the bound is the trivial one.

## 4. From agreement to correlation

For each value $a\in K$, let $c_{aj}$ count inputs with $P(x)=a$ and $R=j$. Choose $g(a)$ maximizing this count, with maximum $c_a$. Since $u$ has sum zero, in the complex sum one can replace $c_{aj}$ by $c_{aj}-c_a$. Its absolute value is therefore at most
$$
 \sum_{a,j}(c_a-c_{aj})=m\sum_a c_a-2^n \le 2^n\epsilon.
$$
This proves the second bound.

## Lean guide

[Main.lean](Main.lean) states the results using unnormalized counts and sums, with all $2^n$ supports present once. [Defs.lean](Defs.lean) defines these statistics. The two theorems are `residue_prediction` and `modular_correlation`. MixedCut uses the second one.

- [Independent.lean](Independent.lean) proves simultaneous independence by combining [the short-degree argument](Short.lean), [pair differences](Pair.lean) and [prefix control](Walk.lean).
- [Band.lean](Band.lean), [Room.lean](Room.lean) and [Fraction.lean](Fraction.lean) give the count and margin estimates. [Block.lean](Block.lean) extends the partial family to a basis.
- [Expansion.lean](Expansion.lean), [Identity.lean](Identity.lean) and [Span.lean](Span.lean) prove the agreement bound assuming only low-degree representations of the residue indicators on the agreement set.
- [Restriction.lean](Restriction.lean), [Interpolation.lean](Interpolation.lean), [Packing.lean](Packing.lean) and [Prediction.lean](Prediction.lean) supply this hypothesis from an ordinary multivariate polynomial, including the fixed bits. [Correlation.lean](Correlation.lean) carries out the final maximization and subtraction.
