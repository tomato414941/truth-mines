# Polynomial Fourier uniformity and four squares

[Green, Problem 99(iii), pp. 46–47](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=47)
asks about counting sums of four squares on dense subsets of $[X]$. Green
highlights small quadratic Fourier coefficients, a condition that suffices
with at least five squares.

## Target

For every fixed degree $d$ and every $\varepsilon>0$, find arbitrarily large
$X$, a level $X^2/4\le M\le X^2$ and a partition of $[X]$ into two equal
halves. The number of ordered positive four-square representations of $M$
is in $[X^2,4X^2)$. Every representation lies in the second half to the
fourth power. For **both** halves the balanced indicator has correlation
at most $\varepsilon X$ with every real polynomial phase of degree at most $d$.
Even the real Gowers cube sum of order $d+1$ of the colouring is at most
$\varepsilon X^{d+2}$.

This tests sufficiency on unrestricted levels. The construction uses high
powers of two in the level. It leaves open a positive result under a
restriction on those powers, including for levels congruent to 4 modulo 24.

## Proof plan

1. Produce levels with arbitrarily large representation count divided by
   the level. At an odd prime $p$, the four-square cone has
   $p^3+p^2-p$ points by reduction to singular two-by-two matrices.
   The Chinese remainder theorem multiplies the local counts. Use a
   product $q$ of distinct odd primes and count coordinate tuples in
   $(q,2q]^4$ whose sum of squares is divisible by $q$. The sum of
   reciprocals of primes diverges, so some level has arbitrarily
   many representations compared with $q^2$.
2. Double all coordinates once to reach a level divisible by four.
   From then on multiplying the level by four preserves the count
   exactly, since a sum of four squares divisible by eight has all
   its summands even. Double the box at each step. Stop at the last
   scale where the count is at least the square of the box size.
   The level remains comparable to the square of the box size, and
   every coordinate belongs to a progression of arbitrarily small
   density.
3. Give adjacent pairs of integers opposite colours. On pairs that
   meet the progression, put the multiple in the second half.
   Choose all remaining orientations independently. For a cube with
   all step lengths at least two, its leftmost vertex is the only one
   in its pair. Flipping that pair cancels the average unless forced.
   This gives the cube bound. Iterated Cauchy–Schwarz gives uniform
   cancellation against polynomial phases.
