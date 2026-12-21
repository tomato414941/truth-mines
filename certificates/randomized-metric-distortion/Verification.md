# Finite verification of the group score

Equation numbers refer to the [mathematical reduction](README.md).
[verify.cpp](verify.cpp) uses signed integers, including 128-bit products.
The [manifest](manifest.toml) enables overflow and undefined behavior checks
with recovery disabled, and library assertions. Acceptance uses no numerical
tolerance. All rounded quantities in the proof are explicit upper bounds.

## Matching the Lean statement

[Certificate.lean](../../TruthMines/MetricVoting/GroupScores/Certificate.lean)
defines `Tables.Checks`. Take $L=\lambda$ and the remaining fields as
below, extending all tables constantly off their domains. The positive
part interpolant in (4) is at least the actual positive part, since $A$
is affine on each interval and the positive part is convex. This only
strengthens the first check, as $D(d-t)\ge0$.

For `inc_Q` and `inc_net`, translating an interval to the right increases
the integral of a nondecreasing function. The derivatives of $Q$ and
`net K` are $X$ and $A-KX$. The latter is a convex combination of $A$
and $A-(5/52)X$, both nondecreasing by the endpoint differences.
At $K=5/52$ the derivative is nonpositive at 1, hence everywhere.
This gives `net_sign` and $X\ge(52/5)A$. Integrating from $x$ to $x+t$
and using monotonicity of $A$ gives `Q_lower`.

The predicate `Boxes` allows arbitrary labels, with at most three terms.
Order by size, break ties arbitrarily, and extend weights by zero away
from the given finite set. Every order induced by an injective key is
among the six tested orders. If there are fewer than three terms their
sizes sum to one, so $u=0$. Pad to three with $s=0$, $q=z=1$, extending
any given ordering. This leaves every original prefix mass unchanged
and adds a nonnegative correction $wA(1)=w$ per dummy in (12). With three
terms, the extra $h(u)$ is at most (10) by monotonicity, and it is zero
if any $z_i<1$. Thus (13) suffices with the same weights throughout all the
universal quantifiers in `Boxes`.

## Inputs and elementary conditions

Let $n=60$, $N=4n=240$, $V=10^{10}$. [score.txt](score.txt) contains
the following integers in order.

| Rows | Entries | Denominator |
|---|---|---|
| 1 | $\lambda,D$ | $nV,V$ respectively |
| $n+1$ | $A,W,T,X$ at $i/n$, $0\le i\le n$ | $nV$ |
| $N+1$ | $k,c,t$ at $i/N$, $0\le i\le N$ | $V$ |

Interpolate linearly and take $d=1+k+c$. `readScore` verifies the bound
on $\lambda$, endpoints, signs and differences, refining the first mesh
to denominator $U=NV$ for function values. The checks for $e$ extend
by linear interpolation because $A<0$ through $1/2$ and $e=0$ thereafter.
To require $t\ge0$ wherever $A\ge0$, check both ends of any interval where
the right endpoint has nonnegative $A$. For (9) the left side minus the
right side is convex on every mesh interval, since its second derivative is
$A'-(5/52)X'\ge0$. Testing the endpoints therefore suffices.

The primitives $Q,J$ use denominator $2NU$. For example, with integer
entries $X_i,Q_i$, $Q_{i+1}=Q_i+X_i+X_{i+1}$. On an interval
$(i+u)/N$, $0\le u\le1$, the numerator of $Q$ is

$$
 Q_i+2u X_i+u^2(X_{i+1}-X_i).
$$

The second file, [weights.txt](weights.txt), supplies the weights and
subdivisions used for (13) below. All other data, including $h$, are derived.

## Passing from cells to grid points

Subdivide by keeping each piecewise argument between consecutive mesh
points. Include all boundary faces. In mesh units, each vertex solves
a full-rank system with integer right hand sides. `vertices` verifies
that every possible full-rank row selection has determinant $\pm1$,
by enumerating subsets of the indicated rows up to sign and expanding
minors one row at a time. Thus the vertices are grid points. This works
also on a lower-dimensional face, using its tight equalities. Every point
of each bounded cell is a convex combination of its vertices.

For the first line of (4), in coordinates $q,b$, the rows are
$q,b,q-b$, since $q+s=1+q-b$. For the second line of (4) and for (8),
in coordinates $q,b,z$, they are

$$
 q,\ b,\ z,\ q+z-b,\ q-b,\ z-b.
$$

This includes the order constraints and the bound $b\ge3/4$ in (8).
Using $s=1-b$ as a loop index in (8) changes no grid. The rows for (13)
are described below.

For a polynomial of degree at most $j$ on a cell, use its symmetric
multi-affine polar form in $j$ arguments. A product of affine functions
is polarized by averaging their assignments to the arguments, padding by
ones as needed. This has the original polynomial on the diagonal. Applying
a convex combination in every slot expresses a value as an average over
vertex tuples **with repetitions**. The checks include all tuples of grid
points satisfying the constraints and differing by at most one mesh unit
in each piecewise argument. In particular every required vertex tuple occurs.

### Scalar inequalities (4)

`scalar` tests both degree-two differences, left minus right, on pairs.
The variables called `b,q,z` and `d,l,g` there are the two grid points.
A sentinel $z=-1$ uses the first line. By symmetry one may take the first
$b$ no larger than the second. Adjacency is enforced also for $y=q+z-b$,
using $z=1$ mathematically for the first line.

The mixed value of $Q$ at adjacent endpoints is $Q_i+X_i$ in numerator
units by the displayed quadratic above. Coincident arguments use $Q_i$.
The corresponding mixed value for $J$ is $J_i-A_i$. These are `qmix` and
`jmix`. For the multiplier terms, `one` and `two` use $b$ from one
point and the rank arguments from the other, in both orders. The two
differences use denominators $2NUV^2$ and $2NUV$ respectively. All
30,385,762 tested coefficients must be nonnegative.

### Small groups (8)

At size index $i=Ns$ put $d_i=100N+891i$. The required upper bound is
$100 i F-d_i I\le d_i h$, with zero in place of $h$ for nonleaders.
`Mix` gives the polar values of $F,I$ in units $1/(2NU)$.
`small` tests triples in lexicographic order, taking
$P_1,P_2,P_3$ of size indices $i_1,i_2,i_3$. It sums the following
three terms, cycling the indices,

$$
 100 i_1 F(P_2,P_3)-d_{i_1}I(P_2,P_3).
$$

This sum $v$ is three times the cubic polar value in numerator units.
For all triples with every $z=1$ it must be nonpositive.
There are 14,204,611 triples in total, including 114,211 of this kind.

To bound all triples by a common nondecreasing piecewise linear $h$,
write $H_i=2NU h(i/N)$. We need

$$
 2v \le \sum_{a=1}^3 d_{i_a}\sum_{b\ne a} H_{i_b}.
$$

With all size indices $i$ this is $v\le3d_i H_i$. For a triple with $j$
indices equal to $i$ and $3-j$ equal to $i-1$, $j=1,2$, the coefficients
of $H_{i-1}$ and $H_i$ are respectively

$$
 (3-j)((2-j)d_{i-1}+j d_i),\qquad
 j((3-j)d_{i-1}+(j-1)d_i).
$$

`mx` stores the maximum $v$ for each such multiset of sizes. Proceed
in increasing $i$, rounding up as necessary and keeping $H_i\ge H_{i-1}$
and $H_i\ge0$. The verifier also requires $H_0=0$ and the final height
bound of §4.

## Partition boxes (13)

Index the three sizes in nondecreasing order. For a resolution $r$
a box has $a_i\le r s_i\le a_i+1$ with integer $a_i$. Start at $r=n$
with every $0\le a_0\le a_1\le a_2<4n/5$ and $\sum a_i\le n$ in
lexicographic order. Read one entry per box in breadth-first order.

- A single `-` subdivides into boxes at $2r$ with lower indices
  $2a_i+\epsilon_i$, using masks $\sum 2^i\epsilon_i=0,\ldots,7$ in order.
  Keep all children with sorted lower indices and sum at most $2r$.
  This covers the required sorted sizes, taking compatible lower halves
  in ties at a midpoint. Subdivision stops by $r=1920$.
- Otherwise read $3\cdot7+1$ integers, with denominator $10^{11}$.
  Each consecutive seven gives a constant $\alpha_i$ and three pairs
  $(\beta_{ij},\gamma_{ij})$ for $j=0,1,2$. The last number is $K$.

In local coordinates $u_j=r s_j-a_j$, take

$$
 w_i=\alpha_i+\sum_j ((1-u_j)\beta_{ij}+u_j\gamma_{ij}),\qquad
 L_i=\sum_j(\beta_{ij}+\gamma_{ij}).
$$

`Cert` checks nonnegativity and $\alpha_i+L_i\le K\le5/52$. The range
of $w_i$ on this box is at most $L_i$. Its dependence on sizes is affine.

For (10) extend $h$ constantly after $1/4$. `boxes` uses an affine
upper bound in $s_0$ by raising the chord over its interval enough to
cover all interior knots. It can also use the constant
$h(1-\sum a_i/r)$, since $h$ is nondecreasing. Either choice bounds
(10) on the box. In a terminal box the verifier drops the sorting
constraint and checks this same affine extra on the enlarged region.

### Geometry within a terminal box

Fix the order in (12), relabeling indices in that order. Choose a possible
leader and let $\theta$ be its top length, or fix $\theta=0$ if none.
The seven coordinates are $\ell_0,\ell_1,\ell_2,\theta,q_0,q_1,q_2$.
The leader has $s_i=\ell_i+\theta$ and $z_i=1-\theta$, while the
others have $s_i=\ell_i$ and $z_i=1$. Require nonnegative coordinates,
the size box, $\sum s_i\le1$ and $q_i+s_i\le1$.

Subdivide at multiples of $1/r$ in the coordinates, sizes, residual
prefixes, and $y_i=q_i+\ell_i$, and split at $q_i=p_i'$. Thus $x_i$
and $x_i+\ell_i$ each stay in a mesh interval, being either a residual
prefix or respectively $q_i$ and $y_i$. Up to sign, all active rows are
among the coordinates, $s_i$, the prefixes of $\ell$ and of $s$, and

$$
 q_i+\ell_i,\qquad q_i+s_i,\qquad q_i-p_i'.
$$

These are exactly the row families tested in `vertices` for each possible
leader and for none. In particular the sizes of every vertex occur at a
corner of the box. At a fixed such corner the remaining rank and top
length indices are integers in the indicated ranges.

### Interpolation for (12)

Three concave functions need upper bounds between knots. Let $R,U_0,U_1$
be concave piecewise linear majorants on the current mesh of, respectively,

$$
 -Q,\qquad J,\qquad 52J+5Q.
$$

These quadratics on each interval lie above their chords by at most
the derivative drop divided by $8r$. `cover` requires each endpoint
to dominate the original value plus this lift for both incident intervals,
and checks discrete concavity of the returned heights. Constructing them
by a rounded upper hull is merely a way to find heights passing these tests.
A majorant of $C_K$ is

$$
 \widehat C_K=(1-52K/5)U_0+(K/5)U_1.
$$

Use denominator $8r^2V$ (`unit`) for the function values in `Mesh`
and $rV$ for derivatives. Thus the lift is the integer derivative drop.
The multiplier between `unit` and $U=NV$ is integral. The fee in `h4`
uses $4\cdot\mathrm{unit}$, which equals $(r/n)^2\cdot 2NU$ and permits
exact linear interpolation at the refined grid points. The partition
comparison uses $20\cdot10^{11}\cdot\mathrm{unit}$.

For any point in a cell, represent it as a mean of vertices. First freeze
$w=w_i$ at the point. In (12), replace $-Q(y)$ by $R(y)$ and
$C_K(x+\ell)$ by $\widehat C_K(x+\ell)$. These replacements increase the
bound. All terms are now affine or convex on the cell. In particular
$-wQ(z)-J(z)=-C_w(z)$ is convex, as are $(K-w)Q(q)$ and $-C_K(x)$.
Thus the modified expression is at most the mean of its vertex values
at frozen $w$.

The coefficient of $w$ in this modified expression is

$$
 P=A(q)-Q(q)+\lambda-T(z)-Q(z)-R(y).
$$

Since $w$ is affine in sizes, changing the frozen weight to the actual
vertex weights costs at most the absolute covariance of $w$ and $P$.
Cauchy–Schwarz and the variance bound by a quarter of the squared range
(center at the midpoint) give the bound $L_i\,\mathrm{range}(P)/4$.

The following **vertex-local** bounds on the range over the full vertex
set of the cell allow fast maximization. For a table $f$ let
$\Delta(f,j)$ be the largest absolute difference from either neighbor,
clamping indices at the two ends. In the next formulas use mesh indices
for $q,y,z$. For a nonleader use

$$
 \Delta(A-Q,q)+\Delta(R,y)
$$

since $z$ is constant. For a possible leader use

$$
 \Delta(A-Q,q)+\Delta(T+Q,z)
 +\max(0,R_q-R_{q-1})+\max(0,R_z-R_{z+1}).
$$

Here extend $R$ by its first and last slopes at the two ends, so that
$R_0-R_{-1}=R_1-R_0$ and $R_r-R_{r+1}=R_{r-1}-R_r$.
Indeed $q\le y\le z$. The two incident slopes at $y$ are bounded above
by the backward slope at $q$ and below by the forward slope at $z$ by
discrete concavity. Thus the positive parts shown bound both possible
directions of variation of $R$.

For every vertex add $L_i/4$ times its range bound to its modified
expression. Because each vertex's bound controls the range over the cell,
the mean of these corrected values bounds (12) throughout. The extra is
affine. It remains to verify the strict upper inequality at grid points.

### Maximization at a size corner

`Check::optimized` maximizes over all orders and possible leaders. Once a
leader's residual length and the order are fixed, the three bottom ranks
can be maximized independently.

- For each nonleader tabulate the maximum for every prefix $p_i'$.
  For $q\le p_i'$ the terms involving $x$ depend only on $p_i'$, so use
  a prefix maximum of the other terms. For $q\ge p_i'$ use a suffix
  maximum with $x=q$.
- For a possible leader $i$ try all four choices of the subset before it.
  The other groups are nonleaders, so the prefix $p_i'$ is fixed.
  Try every $0\le\ell_i\le s_i$ in mesh units. The only terms coupling
  $q_i$ to $\ell_i$ in the corrected expression are

$$
 (K-w_i)R(q_i+\ell_i)+\widehat C_K(\max(q_i,p_i')+\ell_i).
$$

  The range bound for the leader was chosen to preserve this separation.
  By concavity of both tables, for two ranks $q'<q''$ the advantage of
  $q''$ over $q'$ is nonincreasing in $\ell_i$. The smallest maximizing
  rank is therefore nonincreasing. `maximize` scans the full rank range
  for the middle length, then recurses on both halves with the rank
  bounds implied by this monotonicity. It keeps the first rank on ties.

- Without a distinguished leader use all six orders with (10).
  With a distinguished leader use both orders for the two other groups
  whenever both lie on the same side of it. Add the common $-J(1)$ and
  require the overall maximum to be strictly negative.

The certificate yields the following counts. Corners are counted with
multiplicity across boxes, excluding corners of total size greater than one.

| Resolution | Boxes read | Terminal corners checked |
|---:|---:|---:|
| 60 | 6,854 | 46,672 |
| 120 | 4,580 | 31,304 |
| 240 | 5,104 | 35,240 |
| 480 | 5,266 | 39,952 |
| 960 | 1,896 | 15,152 |
| 1920 | 16 | 128 |

No unchecked child or unused weight entry may remain.

## Cross-check of the maximization

The standard check also recomputes **all 46,672 terminal corners** at
$r=60$ with `Check::direct`. It loops over every possible leader, every
top length and every permutation, and maximizes each summand by scanning
every rank with the literal corrected expression. It caches identical
subproblems. Neither the prefix and suffix optimization nor the decreasing
maximizer property is used. It must agree on the exact integer maximum.
There are additional equality tests with zero charges and equal or zero
sizes, including a full unit prefix for which every rank ties.

To extend this comparison to every resolution, compile the same verifier
and append `--exhaustive`. From this directory one can run

```sh
g++ -std=c++20 -O3 -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS verify.cpp -o check
./check score.txt weights.txt --exhaustive
```

This optional audit takes substantially longer than the standard run.
Both use the same integer representations, mesh majorants and inputs.
