# Seven-variable quadratics on progression-uniform sets

**Draft.** The targets in [Main.lean](Main.lean) concern
[Green's Problem 99(i)](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=47).
For a nonempty Zariski open set of integral quadratics in seven variables,
the goal is an error $o(X^5)$, uniformly in the level, whenever the
balanced indicator of $A$ has sums $o(X)$ on all progressions in $[1,X]$.
No quantitative decay of the discrepancy is assumed.

[Pei](https://arxiv.org/abs/2612.23857) treats seven prime variables. The
five correlations in his Section 7 are the starting point here. His
saving uses a Gowers approximation for the prime weights in Section 8.
Our proposed saving for complete sums is uniform for arbitrary bounded
product weights. The power saving is in the mean absolute value over
primitive numerators. A single numerator can behave very differently.

## Geometry

Use five variables and two further variables. Write $a,b$ for the rows
coupling them, $L_i$ for the coordinate rows and $N_i$ for the rows of
the Hessian of the first five variables. Work on the kernel of $a,b$.
The tests in [Problem.lean](Problem.lean) require that

* $L_i,L_j,N_i$ are a basis for distinct $i,j$ and the coefficient of
  $L_j$ in $N_j$ is nonzero.
* The first three $L$ rows and the first three $N$ rows are separately
  bases. In these bases each of the two remaining rows of the respective
  system has three nonzero coefficients.
* With $l_{ki},n_{ki}$ the latter coefficients, the ratios
  $l_{3i}n_{4i}/(n_{3i}l_{4i})$ are pairwise distinct (indices start at zero).

Each test just clears denominators. The [kernel-checked example](Witness.lean) has
$a=(1,1,1,1,0)$ and $b=(1,2,-1,0,1)$, with the first block of the
quadratic given by the upper triangular matrix
$$
\begin{pmatrix}
1&0&2&-1&2\\0&1&1&2&0\\0&0&-2&2&-2\\0&0&0&-2&1\\0&0&0&0&-2
\end{pmatrix}.
$$

## Proof plan for the complete sum

Write $R=\mathbb Z/q$ and $H=\ker(a,b)$ in $R^5$. Use normalized
correlations $A_i(u,v)=|\mathbb E_z f_i(z+u)\overline{f_i(z)}e_q(vz)|$.
For the complete sum normalized by $q^7$, Cauchy in the last two variables
and differencing give
$$
 |T_r|^2\le q^{-5}\sum_{x\in H}\prod_i A_i(F_i(r,x)),\qquad
 F_i(r,x)=(x_i,rN_ix).
$$
Here and below $r$ runs over units. For fixed $u$, the sum of $A_i(u,v)^2$
over $v$ is at most one. For a pair of different indices, prescribing
$F_i=(u,v)$ and $F_j=(u',v')$ fixes $r$ up to $O(\gcd(cu+du',q))$
choices by the first basis test, with $d\ne0$. Given $r$, the vector
has bounded multiplicity by the same test. Thus two squared factors
sum to $q^{2+o(1)}$ over $(r,x)$. Four factors suffice by Cauchy.
The estimate also works with a weight equal to the size of the
annihilator of $x$, since it is at most $\gcd(u,q)$. These bounds
allow arbitrary moduli, including powers of primes dividing the minors.

Suppose the power saving fails along a sequence. Discard small factors
using the four-factor bound and discard rows with more than
$q^{1+o(1)}$ terms by Cauchy in $r$. This leaves a set $E$ of
$q^{2-o(1)}$ pairs in which all five correlations are $q^{-o(1)}$ or
larger, with at most $q^{1+o(1)}$ elements per numerator.

**Additive structure.** Pass to a subset of the same exponent on which
each image $S_i=F_i(E)$ has small doubling. Indeed, the pair bound
controls the multiplicity over each point by $q^{1+o(1)}$. The
time-frequency translates indexed by any large subset of a large
correlation set have a common correlation with the original vector.
Their Gram matrix gives many edges with differences in a second large
correlation set. A dense graph argument, counting paths of length four,
gives the required subset. Repeat for all five images. Fixed sums and
differences now have size at most $q^{1+o(1)}$ by Plünnecke–Ruzsa
and vertical fibers at most $q^{o(1)}$ by translating by $S_i$.

**Triple sums must be large.** Put $B=\{(x,rx):(r,x)\in E\}$.
Count triples with prescribed numerators $r,s,t$, restricting their
pairwise differences to have annihilators of size $q^{o(1)}$. This
retains $q^{6-o(1)}$ inputs. To collide under addition in $B+B+B$,
their differences $d,e,f$ must satisfy
$$
 d+e+f=0,\qquad (s-t)e=(t-r)d.
$$
Write $g$ for the size of the annihilator of $d$. For fixed $r,d$,
there are at most $q^{1+o(1)}/g$ choices of $e$, since a small
nonzero integer multiple of $e$ belongs to the cyclic span of $d$.
Both $e$ and $f$ have annihilators of size at most $gq^{o(1)}$.
Their vertical fiber bounds and the $N$ basis therefore give at most
$gq^{o(1)}$ choices each for $s,t$. Each of the three differences costs
at most $q^{1+o(1)}$ representations at its prescribed numerator.
The weighted pair bound applied to $S_i-S_i$ gives
$\sum_{r,d}g\le q^{2+o(1)}$. Thus collisions total at most
$q^{6+o(1)}$, summed over numerator triples with collisions counted
within each triple. Cauchy gives $|B+B+B|\ge q^{3-o(1)}$.

**Triple sums must be small.** On $B+B+B$ the first three projections
$(L_i x,N_i y)$ determine $(x,y)$ up to bounded multiplicity.
Consequently a $q^{-o(1)}$ fraction of the Cartesian product of the
three triple sumsets satisfy both remaining linear constraints.
Fix one free coordinate and use the other two, $i,j$. For each of
$k=3,4$ the two images under
$D_{ki}=\operatorname{diag}(l_{ki},n_{ki})$ and $D_{kj}$ must have
large overlap up to reflection and translation, by pigeonholing the
output in the corresponding small triple sumset. Use integer matrices
after clearing denominators. Ruzsa's triangle inequality therefore
relates the two dilations of $S_i$ through $S_j$. After alignment of
the first coordinates the second coordinates have distinct multipliers.
Their differences give a vertical set inside a small sumset, so $S_i$
has only $q^{o(1)}$ second coordinates. Doing this for the first three
indices leaves at most $q^{1+o(1)}$ possible pairs $(r,x)$, a contradiction.

## Passing to integers

Use discrete Fourier inversion with modulus a sufficiently large
constant times $X^2$. Dirichlet approximation gives
$\alpha=r/q+\beta/X^2$, $q\le X$, $|\beta|\le X/q$.
For small $|\beta|$, separate the residual phase by discrete summation
by parts in each monomial. The cost is polynomial in $1+|\beta|$.
The complete estimate controls large denominators, and progression
discrepancy handles bounded denominators and bounded offsets.

For $|\beta|\asymp J\ge 1$ a separate estimate is needed. Use a
nonnegative Fourier majorant for the two Cauchy variables to impose
$\|\alpha a x\|,\|\alpha b x\|\ll 1/X$ on the differences. Bin each
correlation frequency at spacing $1/X$. The squared maxima over bins
have bounded sum for each shift. For fixed $x_i,x_j$ and two bins the
same relation as in the complete case bounds the possible numerators,
up to a bounded enlargement. In a unit offset interval each numerator
has boundedly many sampled frequencies. Each of $a x,b x,N_i x$ has
$O(X/(qJ))$ choices by spacing. The pair estimate and Cauchy give
a bound $q^{-1+o(1)}J^{-3/2}$ per unit offset interval after summing
the normalized absolute values over numerators. This is summable in
the region $J\ge q^\kappa$ for any fixed $\kappa>0$.
