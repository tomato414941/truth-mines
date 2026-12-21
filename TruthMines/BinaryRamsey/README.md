# How many cliques survive an ordered binary pairing?

## A converse for a Ramsey construction

[Bradač, §3, Lemma 3.1 and Theorems 1.4–1.5](https://arxiv.org/abs/2605.28793v3)
uses pairs of binary vectors $x_i,y_i$ with $x_i^\top y_i=1$ in dimension $s-1$.
For $i<j$ the edge is blue if $x_i^\top y_j=1$. A red $s$-clique would give
a unit lower triangular matrix of rank $s$. To improve the lower bound in
[Erdős problem 77](https://www.erdosproblems.com/77) by this construction,
one could try to reduce the number of blue cliques by changing the labels,
their frequencies and their order simultaneously.

Let $s\ge 1$, $a\ge 0$ and $k=s+a$. Let $M$ be any binary matrix on
$n$ ordered positions, with diagonal one and rank less than $s$ over
$\mathbb F_2$. Write $B_k$ for the number of $k$-subsets on which
every entry strictly above the diagonal is one. The rank formulation
allows all pairings above, since $M=XY^\top$ has rank at most $s-1$.
Conversely a rank factorization gives such labels, padding with zeros if
necessary. Repetitions are allowed. Positions in a clique are distinct.

[Main.lean](Main.lean) proves **ordered_pairing_bound**. There is an absolute
$c>0$ such that

$$
 k!\,2^{\binom{s}{2}+sa} B_k
 \ \ge\ c^{a+1}\big(n-(s+1)(a+1)2^s\big)_+^{\,k}.
$$

[Sampling.lean](Sampling.lean) proves **independent_pairing_bound**. Use an
arbitrary probability distribution on a finite label set carrying such a matrix.
Draw $k$ labels independently in order, allowing equal labels. With an absolute
$c'>0$ the probability $P_k$ of an all-blue sample satisfies

$$
 P_k\ \ge\ (c')^{a+1} 2^{-\binom{s}{2}-sa}.
$$

There is no lower bound on the population size in the second assertion.

## Consequences and scope

On the diagonal $k=s$, the deterministic bound gives at least a constant
fraction of the fair random count once $n\ge 2s(s+1)2^s$. For independent
sampling the expected blue count on $N$ vertices is exactly $\binom Nk P_k$,
so the first-moment test cannot certify any
$N\ge (1+\varepsilon)(k/e)2^{(k-1)/2}$ for fixed $\varepsilon>0$ and
large $k$. Indeed, Stirling's formula gives
$\binom Nk 2^{-\binom k2}\ge(1-o(1))(1+\varepsilon)^k/\sqrt{2\pi k}$
in this range. This rules out even an unbounded factor as in
[Erdős problem 1029](https://www.erdosproblems.com/1029) by optimizing
the law in this test. For $k\ge s$ the bound gives

$$
 -k^{-1}\log_2 P_k \ \le\ s-s^2/(2k)+O(1).
$$

This matches the leading exponent of Bradač's construction for fixed $k/s$
and the diagonal first-moment threshold up to a $1+o(1)$ factor.
These asymptotic interpretations use elementary estimates outside the Lean
statement. The absolute constants in the proof are very small.

[Grenfell, Theorem 1](https://hexagonmath.org/2612.04848v1) gives a sharp
typical threshold for independent **uniform** labels with arbitrary tournaments
and two-bit randomized rules. Here the rule reads one ordered bit, and the
count is uniform in the choice and placement of labels. The
[finite-type first-moment obstruction](https://isitsolved.com/journal/2611.00166/a-first-moment-obstruction-for-finite-type-colorings)
treats symmetric type probabilities with $\exp(O(\sqrt{k}))$ types in its
diagonal conclusion. Our matrices may be asymmetric. The complete binary
pairing space already has $(2^{s-1}-1)2^{s-2}$ labels for $s\ge2$.

This result leaves open the typical threshold for arbitrary weights,
exceptional samples and selection algorithms using more than the first moment.
It gives no new bound on the unrestricted diagonal Ramsey number or its limit.

## Proof

Add the all-ones matrix to $M$. We count ordered zero cliques for a
zero-diagonal matrix of rank at most $d=s$. Write
$L=(d+1)(a+1)2^d$, $E(d,a)=\binom d2+da$ and $k=d+a$.
[Induction.lean](Induction.lean) inducts on $d$ and then on the number
of positions. The coefficient is $c_d^{a+1}$ with
$c_d=c(d+2)/(d+1)$. For $d<2^{24}$ a column type occurring at least
$n/2^d$ times already gives a zero clique of that size. For larger $d$
it suffices to consider $n>L$. Put $m=\lfloor\log_2 d\rfloor+1$,
$\delta=2^{-4m}$ and $u=n2^{-\lceil d/2\rceil-12m}$.

* **Frequent columns.** Suppose a fraction at least $\delta^3$ of the
  positions have column multiplicity at least $u$. Retain the earlier half
  of each such class and reserve the rest. [Short.lean](Short.lean)
  proves that any set of size at least $t[4(d+2)]^r$ contains at least
  $t^r$ zero cliques of length $r$ for real $t\ge1$. Indeed, too many
  first positions with fewer than $t[4(d+2)]^{r-1}$ later zero neighbors
  would allow greedy selection of $d+2$ positions with upper entries
  one, impossible by rank. Apply this with $r=64m$ and
  $t=n2^{-(m+3)r-12m-2}$ to the retained positions. Each prefix extends
  with any $k-r$ reserved copies of its last column. Entries from the
  prefix to these copies and among the copies vanish. The prefix is
  recovered as the first $r$ positions of the extension.
  [Parameters.lean](Parameters.lean) verifies that
  $((m+3)r+12m+2)r+(\lceil d/2\rceil+12m+2)(k-r)\le E(d,a)$,
  which pays for the extension. Reverse the order and transpose for
  frequent rows.
* **Diffuse rows and columns.** Discard the exceptional classes for
  the discrepancy estimate only. For remaining row and column sets
  $X,Y$, [Fourier.lean](Fourier.lean) bounds the absolute sum of
  $(-1)^{M'_{ij}}$ for the toggled matrix $M'$ by
  $u\sqrt{2^d |X||Y|}$ using character orthogonality on the row space.
  With an initial segment of size $\lceil\delta n\rceil$,
  [Diffuse.lean](Diffuse.lean) finds a fraction at least $1-3\delta$
  of that segment with nonzero row and at least $(1-4\delta)n/2$
  zero entries in the suffix. Restriction to these zeros drops rank by
  at least one. [Peel.lean](Peel.lean) combines cliques wholly in the
  suffix with those using exactly one such initial position.
  The identity $E(d,a)-E(d-1,a)=k-1$ pays for halving the host.
  [Payment.lean](Payment.lean) checks the remaining losses against the
  ratio $c_{d-1}/c_d$ and the reserve $L$.

Finally pull the matrix back along every independent sample of length $n$.
Rank cannot increase under this pullback, even with repeats. Averaging
the deterministic count gives $\binom nk P_k$. Choosing $n>2kL$
ensures $(n-L)^k\ge n^k/2$, so $k!\binom nk\le n^k$ gives $c'=c/2$.
