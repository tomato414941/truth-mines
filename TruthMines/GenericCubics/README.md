# Generic cubics on progression-uniform sets

**Draft.** The target in [Main.lean](Main.lean) is an upper bound for
[Green's Problem 99(ii), pp. 46–47](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=47).
We aim to prove that 28 variables suffice for an additive error
$o(X^{25})$, uniform in the level, given discrepancy $o(X)$ on
progressions. The minimum number of variables could be smaller.

## Geometry

Split the variables into ten $x$ coordinates and eighteen $y$ coordinates.
Let $P$ denote the symmetric polar trilinear form of the top degree
part of the cubic $Q$. For $h\in\mathbb Z^{10}$, let $A_h$ be the
$28\times18$ matrix given by
$$
 (A_hu)\cdot z=P((h,0),(0,u),z).
$$
The mixed difference of $Q$ by $(h,0)$ and $(0,u)$ has this as its
linear part. We use **all 28 outputs**, including the ten in the first
block.

The condition in [Problem.lean](Problem.lean) is that the entries of
$A_h u$ multiplied by monomials of degree 17 in $h$ span all polynomials
of bidegree $(18,1)$ over the rationals. This is the full-rank locus
of a finite matrix of coefficients, hence Zariski open. The definition
uses integer linear combinations and clearing denominators.

For nonemptiness take the sum of the cubes of the rows of a Vandermonde
matrix on 28 distinct positive integer nodes, applied to the variables.
Write the row forms as $L_i(x)+R_i(y)$. By invertibility, the entries
of $A_h u$ span the products $L_i(h)R_i(u)$. Expand any degree 18
monomial in $h$ into products of 18 distinct $L_i$ by avoiding previously
used indices at each step. This works since any ten rows in the first
block span its dual. Any eighteen rows in the second block span its dual
as well, so the final $u$ factor can use an index already present.

Clearing denominators gives a fixed $C$ such that
$\|h\|_\infty\|u\|_\infty\le C\|A_h u\|_\infty$.
For primitive $h$, $A_hu\equiv0\bmod q$ implies $q\mid C u_j$ for
every $j$ by taking the gcd of the pure powers $h_i^{18}$.

## Plan for the analytic estimate

Sample the frequencies $k/L$ at a period $L=M X^3$ large enough for
exact inversion. Write $S(k)$ for the exponential sum normalised by
$X^{28}$ with arbitrary bounded product weights. We seek a counting
bound at each integer scale $s\ge1$. Put $H=s^9$, $U=s^{10}$ and
first assume $C s^{29}\le X^2$ for a sufficiently large constant.
We aim to obtain $|S(k)|\ll s^{-45}$ except when
$$
 1\le q\le s^{11},\qquad |q k-r L|\ll s^{30}
$$
for some integers $q,r$. This exception comprises $O(s^{41})$ samples.

**Differencing.** Cauchy in the second block and averaging shifts of the
first block over a box of side $H$ leave a quadratic phase in $y$.
Take absolute values in the shift before the next Cauchy step. For a
fixed shift, squaring and differencing in $y$ now leaves linear phases
with frequencies $k A_h u$. We need
$$
 |S(k)|^2\ll H^{-10}\sum_{\|h\|_\infty\le H}
    (N(A_h,X)/X^{18})^{1/2},
$$
where $N(B,R)$ counts vectors $u$ of size $O(R)$ with every component
of $kBu$ within $O(L R/X^2)$ of a multiple of $L$. To avoid logarithmic
losses, use positive Fourier majorants with compact Fourier support,
averaged over translations in a box of side $X$.

**Shrinking and transposition.** We need the rectangular shrinking
principle of [Schindler, Lemma 3.1](https://doi.org/10.5802/jtnb.876)
in the form
$$
 \frac{N(A_h,X)}{X^{18}}\ll \frac{N(A_h,U)}{U^{18}}+
   \frac{N(A_h^\top,U)}{U^{28}}.
$$
A finite proof uses character orthogonality and two small boxes. First
compare the two normalised counts at scale $X$ by a Fourier majorant.
Lift each vector to $(u,z)$ with $kA_hu-Lz$ small, and similarly
$(w,b)$ for the transpose. For small enough constants we have
$u\cdot b=z\cdot w$ over the integers. Thus modulo an integer of size
$X/U$ at least one of the two images has size at most that modulus
to the power of the corresponding input dimension. Subtract within a
residue class and divide to shrink both the vector and its error.

**Rational approximation.** Take a reduced approximation with
$q\ll X^2/U$ and $D=|qk-rL|\ll XU$, with the denominator constant
sufficiently small. Since $HU^2=s^{29}$, both shrunken counts force
$$
 q\mid Bu,\qquad D\|Bu\|_\infty\ll q X U
$$
for the respective matrix $B$. For $q>s^{11}$ the congruence suffices.
Put $g=\gcd(h_1,\ldots,h_{10})$ for $h\ne0$. In the direct system the
coordinates are restricted to multiples of $q/\gcd(q,Cg)$. In the
transpose system one needs the corresponding box estimate with ten
extra free coordinates. This follows by reducing to modulus
$q/\gcd(q,g)$ and bounding a subgroup in a box by successive coordinate
fibers. The average of $g^9$ for nonzero $h$ is $O(H)$, so after
the square root we get $O(U^{-9}+H/q^9)=O(s^{-90})$. The zero shift
costs $O(H^{-10})$.

For $q\le s^{11}$ the approximation already suffices when
$X\ll s^{20}$. Otherwise repeat the argument with first shift size $X$.
If $D$ exceeds a sufficiently large multiple of $s^{30}$, then the
real size constraint forces $\|Bu\|_\infty\ll X/s^9$. Shifts of this
size or smaller have density $O(s^{-90})$. For larger shifts the
lower bound on $A_h$ allows only boundedly many choices in the direct
system and $O(U^{10})$ choices for the transpose.

**Summation.** Use the scales $s=t^2$. If the box is too small for a
scale, the entire period has size $O(t^{87})$. Otherwise the exception
has size $O(t^{82})$. Partition samples by their first exceptional
scale and use the preceding bound $O((t-1)^{-90})$. The resulting
tail is summable. On the finitely many remaining scales use progression
discrepancy on one balanced coordinate by summation by parts. Replace
the indicators by constants one coordinate at a time.

