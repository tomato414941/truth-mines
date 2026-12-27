# A pointwise obstruction to one-sided higher curvature energy estimates

The theorem [`oneSidedObstruction`](Statement.lean) concerns smooth four-dimensional vacuum metrics, with signature $(-+++)$. It tests a proposed differential inequality at a point. It does **not** decide the global breakdown conjecture or weak cosmic censorship.

[Burtscher, Grant and LeFloch](https://arxiv.org/abs/1105.0168) control the uncommuted Bel–Robinson energy under a one-sided bound (Theorem 2.4) and propose a vacuum breakdown conjecture (§4.2). [Senovilla](https://arxiv.org/abs/gr-qc/9906087) gives gravitational superenergy tensors at all derivative orders (Definition 6.1 and Proposition 6.4). Can one extend the one-sided pointwise mechanism up such a hierarchy, allowing arbitrary nonlinear corrections?

## The test

Choose an arbitrary positive integer $k$ and a nonnegative integer $r$. A single ambient $C^1$ map gives the four contravariant frame components of the current. Its inputs in [Statement](Statement) are

* all components of the fully covariant curvature tensor and its ordered covariant derivatives through order $k$,
* the slicing function, the log of the inverse lapse and the symmetrized covariant derivatives of the slicing function of orders $2$ through $r+1$.

The matrix of an orthonormal frame has its future unit normal in row zero. The clock is increasing on that leg, and its spatial derivatives vanish in the frame. Orthogonal projection onto the span of pure powers in component space keeps exactly the symmetric part. In fact its kernel consists of tensors vanishing on every repeated vector, by contraction against the powers. Polarization gives the usual identification. The curvature inputs have **no** such projection.

Require a future causal or zero current and strictly positive time component whenever the highest curvature derivative is nonzero. These tests apply only to realized inputs. Even a sum of squares of the highest components times the unit normal passes these energy tests. No covariance, polynomial structure, homogeneity or numerical coercivity constant is assumed.

Fix the metric, point, tetrad **value**, time and lapse. Take the supremum of the divergence over all local slicings and frames with those fixed values and nonpositive critical root. [Geometry](Statement/Geometry.lean) tests negative semidefiniteness of the quadratic form of Proposition 2.5, divided by the positive lapse. The second fundamental form is $-g(\nabla N,\cdot)$ on spatial vectors. For $r>0$ also test finiteness with the entire normal derivative fixed arbitrarily, with a separate bound permitted for each matrix. Both tests are necessary for a universal pointwise bound in terms of the positive part of the root and fixed geometric data. For $r=0$ only the first test is used.

**No current passes.** The divergence is unbounded above in at least one such test. The bound could even use arbitrary information about the fixed metric. With higher clock inputs the second test prevents hiding unbounded dependence on derivatives of the normal above first order at a fixed deformation. For those currents the theorem does not assert failure solely on the nonpositive cone.

## Proof guide

1. [ClockShift](ClockShift.lean), [ClockProduction](ClockProduction.lean). Perturb the time function by a homogeneous polynomial. Its first nonzero covariant derivative is a prescribed multiple of a pure power. Rebuild a smooth orthonormal frame adapted to the new slices. If the highest clock order is $m\ge2$, perturbing at order $m+1$ preserves the whole normal derivative. Finiteness forces the contraction of the current differential with $v$ on the input $v^{\otimes m}$ to vanish.
2. [RankLines](RankLines.lean), [Elimination](Elimination.lean). Integrate that identity along the line in the highest clock input. Differentiate the line identity from the opposite endpoint while varying $v$. Every component is affine on the line, hence constant by future causality for all real parameters. Remove one clock order at a time on actual observations. The equality holds in neighborhoods, so it preserves the divergence. [FrozenProduction](FrozenProduction.lean) accounts for the common time derivative when the clock value and lapse are frozen and the lapse differential vanishes.
3. [Vacuum](Vacuum.lean), [Samples](Samples.lean). Compute the full curvature of expanding [Robinson–Trautman waves](https://arxiv.org/abs/gr-qc/9907048) (equation 18 with zero cosmological constant and flat wavefront parameter). Quadratic and cubic harmonic polynomials give exact families of curvature measurements at every order. The expansion includes the first connection correction and the penultimate curvature derivative.
4. [ClockProbe](ClockProbe.lean), [TurnProbe](TurnProbe.lean). At the same point of each wave use two equal transverse expansions and four spatial rotation probes. The acceleration is zero and the second fundamental form is $-b\,\mathrm{diag}(1,1,0)$ with $b>0$. The root is exactly zero. The rate of the rotation probes is unrestricted in either sign.
5. [Incompatibility](Incompatibility.lean). At the pure wave causality forces saturation of a null inequality. A variation of the wavefront correction forces a transverse response to equal $k$ times the strictly positive energy. The two cubic polarizations force the same response to be nonpositive by [two mean value arguments](RadialTest.lean). The contradiction uses $k>0$.

The proof is local. It does not impose constant mean curvature or asymptotic boundary conditions. It leaves open arguments with integrated cancellation, estimates restricted to special gauges, nonlocal inputs and methods based on the uncommuted energy alone.
