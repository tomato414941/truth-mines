# Generic cubics on progression-uniform sets

**28 variables suffice** in the generic cubic problem of
[Green, Problem 99(ii), pp. 46–47](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=47).
The minimum remains open.

Write $[X]=\{1,\ldots,X\}$. For a fixed integral cubic $Q$ in the
nonempty open set below, put $R_Q(A,n)=\#\{p\in A^{28}:Q(p)=n\}$. If
$A\subseteq[X]$, $\alpha=|A|/X$ and
$$
\sup_{P\subseteq [X]\text{ progression}} \left||P\cap A|-\alpha |P|\right|=o(X),
$$
then [twenty_eight_variables](Main.lean) gives
$$
\sup_{n\in\mathbb Z} |R_Q(A,n)-\alpha^{28} R_Q([X],n)|=o(X^{25}).
$$
This is additive error on the cubic scale. A relative asymptotic follows
when the predicted count is bounded below by a positive constant times
$X^{25}$. Density can vary with $X$. The Lean statement gives the
$\varepsilon,\delta$ version for every $X>0$, testing residue classes
up to a cutoff. Each test is a progression or empty, and a general
progression is a difference of two tests. The proof first gives
[one_cancellation](Inversion.lean) for complex product weights of modulus
at most one with cancellation on progressions in just one coordinate.

## Geometry

Split the variables into ten $x$ coordinates and eighteen $y$ coordinates.
Let $P$ denote the symmetric polar trilinear form of the top degree
part of $Q$. For $h\in\mathbb Z^{10}$, define the $28\times18$ matrix $A_h$
by
$$
 (A_hu)\cdot z=P((h,0),(0,u),z).
$$
This is the linear part of the mixed difference of $Q$ by $(h,0)$ and
$(0,u)$. The proof uses all 28 coefficients. The array of top-degree
coefficients in [Problem.lean](Problem.lean) can be nonsymmetric.
Polarization sums over all permutations, so this matrix depends only
on the polynomial. Lower-order terms are unrestricted.

The condition `Form.Generic` is that the entries of $A_h u$ multiplied
by monomials of degree 17 in $h$ span all polynomials of bidegree
$(18,1)$ over the rationals. This is the full-rank locus of a finite
matrix of coefficients, hence Zariski open. The identification with
the Lean predicate is elementary. Its inductive rules give precisely the
rational combinations taking integral polynomial values, by clearing a
common denominator. Multiplication by a coordinate increases the first
degree by one. Conversely each generating product is obtained by 17
such multiplications from a base entry. Polynomial identities can be
tested on all integer inputs since the integer lattice is Zariski dense.
The formal theorem uses the explicit spanning condition and proves its
nonemptiness directly.

For the [witness](Witness.lean) take the sum of the cubes of the rows of
a Vandermonde matrix on nodes $1,\ldots,28$ applied to the variables.
Write the row forms as $L_i(x)+R_i(y)$. By invertibility, the entries
of $A_h u$ span the products $L_i(h)R_i(u)$. Expand any degree 18
monomial in $h$ into products of 18 distinct $L_i$ by avoiding previously
used indices at each step. This works since any ten rows in the first
block span its dual. Any eighteen rows in the second block span its dual
as well, so the final $u$ factor can use an index already present.

[Clearing denominators](Certificates.lean) gives a fixed $C$ such that
$\|h\|_\infty\|u\|_\infty\le C\|A_h u\|_\infty$.
For primitive $h$, $A_hu\equiv0\bmod q$ implies $q\mid C u_j$ for
every $j$ by taking the gcd of the pure powers $h_i^{18}$.

## Frequency estimate

Sample $k/L$ at $L=4096TX$, $T=M X^2$, where $M$ is an integer larger
than the [Lipschitz constant](Variation.lean) of $Q$ on the unit box.
For each represented level the period exceeds the diameter of all
polynomial values, so inversion is exact. Other levels give zero
directly. Let $S(k)$ be the sum of $e(kQ/L)$ with arbitrary weights
$f(x)g(y)$ of modulus at most one, divided by $X^{28}$.

[Full.decay](Differencing.lean) gives the following bound at each
integer scale $s\ge1$. Put $H=s^9$, $U=s^{10}$. If $B s^{29}\le X^2$
for a sufficiently large constant $B$ depending only on the form and
$M$, then $|S(k)|\ll s^{-45}$ except possibly when
$$
 1\le q\le s^{11},\qquad |q k-r L|\le B s^{30}
$$
for some integers $q,r$. This exception comprises $O(s^{41})$ samples.

**Differencing.** Write $N(A)$ for the number of $u$ with
$\|u\|_\infty\le X$ and every component of $kAu$ within $4T$ of a multiple
of $L$. [Cauchy in the second block](FirstShift.lean) and averaging
first-block translations over $[H]^{10}$ lead to
$$
 |S(k)|^2\ll H^{-10}\sum_{\|h\|_\infty\le H}
    (N(A_h)/X^{18})^{1/2}.
$$
Indeed, for each first shift take absolute values in $x$ and apply
Cauchy again. The resulting [second difference](Cross.lean) leaves
a linear phase with frequency $kA_hu$ in the full $(x,y)$ space.

The [positive majorant](Majorant.lean) in $d$ coordinates is
$w(y)=4T^{-2d}|\sum_{t\in[T]^d} e(y\cdot t/L)|^2$. It dominates one
on the centered box of radius $X$, has mass $4(4096X)^d$, and has
Fourier support in the box of radius $T$. In the second block use
its average over translations by $[X]^{18}$. Orthogonality restricts
the modular shift $u$ to frequencies $kA_hu$ of size at most $2T$ modulo
$L$. To bound the mass of allowed $u$, fix the argument of the
unaveraged kernel. Any two allowed translates differ by an integer
vector counted by $N(A_h)$. This [translation count](Overlap.lean)
keeps the estimate free of logarithmic losses.

**Shrinking and transposition.** Define $N_U(A)$ using radius $2U$ on
the input and $8TU/X$ on the error. We prove a finite form of the
rectangular shrinking principle of
[Schindler, Lemma 3.1](https://doi.org/10.5802/jtnb.876),
$$
 \frac{N(A_h)}{X^{18}}\ll \frac{N_U(A_h)}{U^{18}}+
   \frac{N_U(A_h^\top)}{U^{28}}.
$$
First, [Fourier comparison](Transpose.lean) bounds the normalized
count by a constant times the normalized transpose count. On each
admissible input a short character sum over the output box has
absolute value at least half the box volume. Square and sum against
the majorant. Orthogonality leaves only differences counted by the
transpose system.

Lift admissible vectors to $(u,z)$ with $kA_hu-Lz$ small, and
similarly $(w,b)$ for the transpose. The integer $L(u\cdot b-z\cdot w)$
has absolute value at most $4(18+28)TX<L$, so it vanishes. Modulo
$m=\lfloor X/U\rfloor+1$ the two images are [orthogonal](Lift.lean)
after exchanging the two blocks and negating one. Their sizes multiply
to at most $m^{46}$. At least one image has size at most $m$ to the
power of the input dimension. [Subtract within a fiber and divide by
$m$](Shrink.lean) to shrink both the vector and its error.

**Rational approximation.** Take a reduced approximation with
$qU\le X^2$ and $D=|qk-rL|\le 8192MXU$. Since $HU^2=s^{29}$, both
shrunken counts force
$$
 q\mid Au,\qquad D\|Au\|_\infty\le 8 q M X U
$$
for the respective matrix $A$. The proof in [NoWrap.lean](NoWrap.lean)
bounds the possible multiple of $L$ strictly below $L$ in absolute value.

For $q\ge s^{11}$ the congruence suffices. Put $g=\gcd(h_1,\ldots,h_{10})$
for $h\ne0$. At modulus $q'=q/\gcd(q,g)$ the primitive direct kernel
has size at most $C^{18}$, and the transpose kernel has size at most
$C^{18}(q')^{10}$ by character orthogonality. [Successive coordinate
projections](SubgroupBox.lean) give the bound
$O(U^b(1+U/q')^{18})$ in the small box, with $b=0$ or $10$.
The [average of $g^9$](Contents.lean) is $O(H)$, so after the square root
we get $O(U^{-9}+H/q^9)=O(s^{-90})$. The zero shift costs $O(H^{-10})$.

For $q\le s^{11}$ the approximation already suffices when
$X\ll s^{20}$. Otherwise repeat the argument with first shift size $X$.
If $D$ exceeds $B s^{30}$, then the real size constraint forces
$\|Au\|_\infty\le X/s^9$. Shifts of this size or smaller have density
$O(s^{-90})$. For larger shifts the lower bound on $A_h$ allows only
boundedly many direct inputs. For the transpose, [pack translates](Packing.lean)
of the admissible set by $\lfloor c A_h v/\|h\|_\infty\rfloor$ with
$\|v\|_\infty\le U$. Taking the dot product of a putative collision
with $A_h(v-v')$ shows the translates are disjoint for fixed large
$c$. They fit in an $O(U)$ box in 28 dimensions, giving $O(U^{10})$
admissible inputs.

**Summation.** Use the scales $s=t^2$. If the box is too small for a
scale, the entire period has size $O(t^{87})$. Otherwise the exception
has size $O(t^{82})$ since each numerator for denominator $q$ costs
$O(1+B s^{30}/q)$ samples. On the new exceptions at the next scale
we still have $O(t^{-90})$ decay from the current scale. This gives
a [summable tail](Tail.lean). On any fixed initial scale the exceptions
have bounded $q,D$, including small boxes by using the exact rational
$k/L$. [One-dimensional summation by parts](MajorLine.lean) now uses
progression discrepancy on one balanced coordinate. Invert and
[replace the indicators](Replace.lean) by constants one at a time.

## Comparison

Green suggests adapting [Cook–Magyar](https://arxiv.org/abs/1312.6309)
for some unspecified number of variables. In the prime-variable
literature [Liu–Zhao, Lemma 6.1 and §7](https://arxiv.org/pdf/2105.12956#page=18)
allow arbitrary bounded weights for a pointwise estimate associated
with a mixed monomial. The resulting saving is of order $Q^{-1/8}$
up to log factors for a cubic at their cutoff $Q$. Their integrated
estimate uses stronger dimension hypotheses and prime weights. Here
both blocks can carry arbitrary bounded weights for the minor-frequency
bound, which is summable in 28 variables. The progression assumption
enters only for the remaining bounded rational descriptions.
