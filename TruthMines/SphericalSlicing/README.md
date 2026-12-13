# Inverse stability for spherical sliced transport

## Statement

Let $\mu,\nu$ be **arbitrary Borel probabilities** on the unit sphere
$S^n$ of a real inner product space of dimension $n+1$, with $n\ge 2$.
For an ordered uniform orthonormal pair $p=(e,f)$ put

$$
P_p(x)=\frac{(\langle x,e\rangle,\langle x,f\rangle)}
{\sqrt{\langle x,e\rangle^2+\langle x,f\rangle^2}},\qquad
S(\mu,\nu)=\mathbb E_p W_1((P_p)_\#\mu,(P_p)_\#\nu).
$$

The observation is the **oriented** great-circle projection. Both
distances use Euclidean chord cost. There is an explicit finite constant
$C_n>0$ depending only on the intrinsic dimension such that

$$
\boxed{W_1(\mu,\nu)^n\ \le\ C_n S(\mu,\nu).}
$$

[Inverse.lean](Inverse.lean) proves `inverse` and `stabilityCost_pos`.
[SeparationLaw.lean](SeparationLaw.lean) proves `sliced_eq_zero`,
including the implication from vanishing dual distance to equality of
the source measures. There are no density, support separation, or
regularity assumptions.

## Conventions and scope

- [Transport](Transport.lean) uses the Kantorovich–Rubinstein dual
  definition of $W_1$. Tests are ambient 1-Lipschitz real functions
  vanishing at zero. The normalization just subtracts a constant. Every
  1-Lipschitz function on the support extends to the ambient space by
  the McShane formula. The equivalence with the infimum over couplings
  is standard duality, external to this development.
- [Slice](Slice.lean) realizes the projection in $\mathbb C$,
  setting $P_p(x)=0$ when both coordinates vanish. For almost every
  frame this exceptional set has measure zero for either input
  (`slice_unit`). The frame law is Gram–Schmidt on two independent
  standard Gaussians. [Orbit](Orbit.lean) identifies it with the Haar
  orbit of **any** orthonormal pair. Sliced distance is measurable
  by separability of the space of tests.
- A geodesic version with the same exponent follows since
  $d_{\rm chord}\le d_{\rm geo}\le(\pi/2)d_{\rm chord}$ on each
  sphere and circle, for geodesic distance in radians. The displayed
  theorem in Lean uses chord costs throughout.

## How the inverse estimate works

Write $\delta=\mu-\nu$, $H_h(x)=\operatorname{sign}\langle x,h\rangle$,
and take independent standard Gaussian vectors $h,g,y$.
For $|b|\le1$ let

$$
D(b)=\mathbb E_h\Big[\|h\|^{-2}\Big|\int b(x)H_h(x)\,d\delta(x)\Big|\Big].
$$

1. **Build a localized inverse for odd tests.** Write $c=\langle x,y\rangle$,
   $z=y-cx$, $s=\langle h,y\rangle$ and $M=\mathbb E|N(0,1)|$.
   Compress a Gaussian along $y$ and use the regression identity in
   [Ridge](Ridge.lean) to obtain, for $r>0$,

$$
\mathbb E_h H_h(x)\frac{r^2+\|y\|^2}{r^3}s\,e^{-s^2/(2r^2)}
= M\frac{c}{\sqrt{r^2+\|z\|^2}} .
$$

   Pair in $y$ against $F(y)=f(y)/(1+\|y\|^2)$ for odd homogeneous
   $f$ with $\operatorname{Lip}(f)\le5$ and $|f(y)|\le\|y\|$.
   Reflection in $h^\perp$ on the left gives a coefficient bounded
   by $5(1+r^2)/\|h\|^2$ ([Cancellation](Cancellation.lean)).
   This cancellation is what saves one power of the smoothing scale.
   The inverse second moment is finite since $n+1\ge3$.
2. **Localize transversally.** Take $n$ forward differences with
   alternating signs at $r_j=\varepsilon\sqrt{1+j}$. The resulting
   radial factor on the right is $\varepsilon^{-1}K(\|z\|/\varepsilon)$,
   where [Profile](Profile.lean) constructs

$$
K(u)=\frac{1}{\sqrt{\pi}}\int_{\mathbb R}
e^{-(1+u^2)t^2}(1-e^{-t^2})^n\,dt.
$$

   This positive kernel has finite first moment in dimension $n$.
   For $0<\varepsilon\le1$ its rescaled Gaussian mass is at least
   $c_n\varepsilon^n$ and its first moment at most
   $C'_n\varepsilon^{n+1}$ ([Mass](Mass.lean)).
   Replacing $F(cx+z)$ by $F(cx)$ gives a multiple of $f(x)$ plus
   an error controlled by that first moment. Thus [OddEstimate](OddEstimate.lean)
   bounds $\varepsilon^n|\int bf\,d\delta|$ by
   $O_n(\varepsilon(\varepsilon^n+D(b)))$.
3. **Recover even tests.** Multiply the even part of a test by
   $\langle x,g/\|g\|\rangle$ on the sphere and extend homogeneously.
   This gives an admissible odd test. Use $b=H_g$, then average with
   weight $\|g\|$. The multiplier times the coordinate recovers
   $M$ times the original even test. Together with $b=1$ for the
   odd part, [Reconstruction](Reconstruction.lean) reduces the problem
   to $D(1)$ and $\mathbb E_g\|g\|D(H_g)$.
4. **From counts to slices.** On a fixed circle, averaging the absolute
   discrepancy of a diameter or a pair of diameters at fixed relative
   angle costs at most a constant times circle $W_1$. Sign each test
   by its discrepancy, then average to make a Lipschitz test
   ([RandomTest](RandomTest.lean), [Arc](Arc.lean)).
   Haar averaging holds the relative angle and radial weights fixed.
   It bounds both terms of step 3 by constants times $S$
   ([Discrepancy](Discrepancy.lean)).
5. **Optimize.** The resulting inequality
   $\varepsilon^n W_1\le A_n\varepsilon(\varepsilon^n+B_n S)$
   holds for every $0<\varepsilon\le1$ with $A_n\ge1$.
   Take $\varepsilon=W_1/(2A_n)$ when $W_1>0$.

## Relation to earlier results

[Bonet et al., Section 3](https://arxiv.org/abs/2206.08780)
introduce spherical sliced Wasserstein using these projections with
intrinsic circle distance. [Quellmalz, Beinert and Steidl](https://arxiv.org/abs/2304.09092)
study the semicircle transform and prove injectivity for measures on
$S^2$. [Xinran Liu et al., Appendix B](https://openreview.net/pdf/77812c3d355a429a58f6b00d8af0c77f82680b90.pdf)
treat injectivity on continuous densities in general dimension.
We make no priority claim for qualitative injectivity. The new estimate
is a **uniform quantitative inverse** for the full class of probability
measures, with exponent $1/n$.

[Carlier, Figalli, Mérigot and Wang](https://arxiv.org/abs/2510.16465)
prove sharp estimates for **linear** Euclidean slices. Here the circle
observations discard the length of the planar projection and are
discontinuous at its kernel. The missing lengths prevent a direct
application of the linear bound. The earlier [PhaseOverlap](../PhaseOverlap/README.md)
package identifies antipodes and controls the square integrability and
overlap of projected laws. We reuse its Gaussian and rotation
infrastructure. The reconstruction here uses oriented signs and works
also for inputs with atoms and infinite phase energy.
