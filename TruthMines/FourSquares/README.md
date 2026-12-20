# Polynomial Fourier uniformity and four squares

[Green, Problem 99(iii), pp. 46–47](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=47)
asks for conditions giving the expected count of sums of four squares on dense
subsets of $[X]$. Green highlights small quadratic Fourier coefficients, a
condition that suffices with at least five squares.

## Result

[Theorem `four_squares`](Main.lean) gives a counterexample to sufficiency
even at levels with order $X^2$ representations. For every fixed degree $d$
and $\varepsilon>0$, there are arbitrarily large $X$, a level
$X^2/4\le M\le X^2$ and a partition of $[X]$ into two equal halves with
the following properties.

* The number $R$ of ordered positive four-square representations of $M$
  satisfies $X^2\le R<4X^2$. Every representation lies entirely in the
  second half.
* For **both** halves the balanced indicator has correlation at most
  $\varepsilon X$ with every real polynomial phase of degree at most $d$.
* Even the real Gowers cube sum of order $d+1$ of the sign colouring is at
  most $\varepsilon X^{d+2}$. The [definition](Problem.lean) includes
  degenerate cubes. Replacing the steps by their absolute values chooses
  the leftmost vertex as the base and retains the multiplicity of each
  orientation.

The density prediction for each half is $R/16$. For the first half even
an additive error smaller than $X^2/16$ fails. The construction uses high
powers of two in the level. It leaves open a positive result under a
restriction on those powers, including for levels congruent to 4 modulo 24.

## Arithmetic

[Jacobi's formula](https://people.math.carleton.ca/~williams/papers/pdf/229.pdf)
for signed representations suggests combining many odd prime factors and
a large power of two. The proof here counts positive representations
directly.

1. For an odd prime $p$, send a singular two-by-two matrix to a zero of
   the sum of four squares by an invertible linear change of coordinates.
   The [injection](Cone.lean) supplies $(p^2-1)p+p^2$ distinct points,
   according as the first column is nonzero or zero. This exceeds $p^3$
   by a relative factor of at least $1/(2p)$.
2. The [Chinese remainder argument](Amplification.lean) combines the
   surpluses at distinct primes. Divergence of the prime reciprocal sum
   gives a modulus $q$ with arbitrarily many multiples of $q^3$ points.
   [Lifting](Many.lean) into $[q,2q)^4$ gives positive solutions on at
   most $12q$ possible levels. Pick a level with a large count and double
   all coordinates to reach a level divisible by four.
3. [Dyadic descent](Dyadic.lean) now preserves the count exactly.
   Multiplying the level by four and doubling the box only gives the
   doubled solutions, since a sum of four squares divisible by eight
   has all four coordinates even. [Stop](Level.lean) at the last scale
   where the count is at least the square of the box size. The level
   stays comparable to $X^2$, and a common factor $2P$ of all coordinates
   can be made arbitrarily large.

## The partition

[Colour adjacent pairs](Pairs.lean) with opposite signs. On pairs that
meet the multiples of $2P$, put the multiple in the second half.
Choose all remaining orientations independently. For a cube with
all step lengths at least two, its leftmost vertex is the only one
in its pair. [Flipping that pair](Toggle.lean) cancels the average
unless its orientation is forced. The [total average](Average.lean)
divided by $X^{d+2}$ is $O_d(1/X+1/P)$.

[Squaring](Differences.lean) a polynomial-phase sum replaces its phase
by a polynomial difference of lower degree. Iterating and applying the
[power-mean inequality](PhaseBound.lean) controls every such sum by the
cube sum of order $d+1$. Thus [one orientation](Partition.lean) works
simultaneously for all the phases.
