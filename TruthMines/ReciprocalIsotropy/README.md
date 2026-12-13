# Reciprocal quadratic forms on the sphere and in Gaussian space

Let $v_i$ be finitely many unit vectors in a real Euclidean space, with
no two parallel, and let $w_i>0$ sum to one. Write

$$
X_i=\langle v_i,x\rangle,\qquad U=\sum_i\frac{w_i v_i}{X_i},\qquad
H=\|U\|^{-2},\qquad Z_i=\frac{\sqrt{w_i}}{X_i\|U\|}.
$$

The sampling measure is standard Gaussian or ordinary surface measure on
the unit sphere. Both give zero mass to the exceptional hyperplanes.
On the sphere $H$ is the squared cosine between $x$ and $U$, since
$\langle x,U\rangle=1$. The normals can be linearly dependent and need
not span the space.

## Exact fourth moments and variance

Write $\eta_i=Z_i/\sqrt{w_i}$. Let $Q$ be **any** symmetric array with
zero diagonal, and consider

$$
D_Q=\sum_{i,j}w_iw_j Q_{ij}\eta_i\eta_j .
$$

This has mean zero even conditionally on $H$. For each distinct plane
spanned by a pair of normals, let $B$ be the set of all indices in that
plane and $m_B=\sum_{i\in B}w_i$. Define

$$
d_{ij}=\frac{v_j-\langle v_i,v_j\rangle v_i}{1-\langle v_i,v_j\rangle^2}
\quad (i\ne j),\qquad
F_{iB}=\sum_{j\in B\setminus\{i\}}w_j Q_{ij} d_{ij},\qquad
\Lambda_Q=\sum_B \frac{\sum_{i\in B} w_i\|F_{iB}\|^2}{m_B}.
$$

For either sampling measure and every integer $n\ge0$,

$$
\boxed{\displaystyle \int D_Q^2 H^n =
  \frac{2(2n+1)}{n+1}\Lambda_Q \int H^n .}
$$

In particular the variance is exactly $2\Lambda_Q$ under probability
normalization. For $Q_{ij}=\langle v_i,v_j\rangle$ off the diagonal
we have $D_Q=1-PH$. In an oriented plane the corresponding vector
$F_{iB}$ points along the perpendicular to $v_i$ with scalar coefficient
a weighted cotangent sum. Thus the formula resolves the mean square
polarization defect into the separate contributions of all planes.

See [Variance.lean](Variance.lean) for the integral laws and
[Forces.lean](Forces.lean) for the geometric quantities. The more
detailed pair formula in [Pairing.lean](Pairing.lean) also shows that
the fourth moment for two off-diagonal pairs is zero unless they have
a common index and lie in a common plane.

### How the fourth moment is determined

1. A weighted common rotation gives vanishing for **four independent**
   projections. The product of two cotangent differences has zero
   angular average at every level of the score. Two invariant oriented
   areas cancel the numerators. A translation argument controls the
   four singular factors before averaging.
2. Varying one weight and differentiating the conditional second
   moments gives the projection of each vector contraction
   $\sum_l w_l v_l \int\eta_i\eta_j\eta_k\eta_l H^n$ on each of the
   three normals. For an independent triple these projections vanish
   and the contraction lies in the span of the triple.
3. [Localization.lean](Localization.lean) turns this vector identity
   into individual vanishing whenever **three** normals are independent.
   Expand the fourth vector using a three-dimensional alternating
   bracket. A cyclic sum of the resulting identities is a sum of squares,
   with all cross terms zero by the contractions.
4. Only two-dimensional spans remain. Partial fractions there give the
   pair formula. Contracting twice with the array gives the sum of force
   squares, without any generic-position assumption.

## Conditional matrix identity

For either measure, $H$ has the law of $\langle u,x\rangle^2$ for every
unit vector $u$. In addition,

$$
\int Z_i Z_j f(H) = \delta_{ij}\int f(H)
$$

for every Borel test integrable under that law. This states conditional
isotropy of the reciprocal coordinates given $H$. The integrability of
the left side follows from a uniform bound on the $Z_i$ for the given
arrangement. The main declarations are
`Arrangement.gaussian_isotropy`, `Arrangement.surface_isotropy` and
`Arrangement.Z_integrable` in [Sphere.lean](Sphere.lean).

## Matrix polarization

For any real matrix $Q$ of trace one, put
$P_Q=\sum_{ij}Q_{ij}\sqrt{w_iw_j}/(X_i X_j)$. For every Borel $\varphi$
concave on a convex set containing the positive reals and almost all
values of $P_Q$, with both integrands integrable,

$$
\int\varphi(P_Q)\leq \int\varphi(\langle u,x\rangle^{-2}).
$$

For a strictly concave test, equality holds precisely when
$P_Q=\|U\|^2$ at **every** regular point. This is sharp for every
arrangement since $Q_{ij}=\sqrt{w_iw_j}\langle v_i,v_j\rangle$ attains
equality. The diagonal $Q=\operatorname{diag}(w_i)$ gives the weighted
strong polarization sum $P=\sum_i w_i^2/X_i^2$.
See `Arrangement.matrix_polarization` and `Arrangement.polarization` in
[Polarization.lean](Polarization.lean).

The proof uses $\int(P_Q H-1) f(H)=0$. Localizing a supporting slope in
[Comparison.lean](Comparison.lean) avoids assuming that $P_Q$ or $H^{-1}$
have finite first moments.

## Argument and related results

* [Pillai and Meng](https://arxiv.org/abs/1505.01957) and
  [Liu](https://arxiv.org/abs/2609.00603) give the scalar laws underlying
  this problem. We use a related common rotation of two independent
  Gaussians. The angular cotangent quadrature from
  [CirclePolarization](../CirclePolarization/README.md) yields regression
  against the score $\langle U(x),y\rangle$. Dividing differences of
  ratios by an invariant oriented area extracts the off-diagonal entries.
  Gaussian regression gives the diagonal entries. Bounded windows and
  moment determination recover conditioning on $H$. Polar integration
  transfers the matrix identities to surface measure.
* [Martínez and Ortega-Moreno](https://arxiv.org/abs/2607.24566), Lemma
  4.3, give closely related identities on the **discrete** inverse branches
  of $x\mapsto x-tU(x)$. Integrating their identities against a Gaussian
  in the image variables produces an exponential tilt in $1/H$ and
  suggests another route to these second moments by Laplace inversion.
  [Ouimet and Greaves](https://arxiv.org/abs/2609.20234), Section 2,
  use that change of variables to bound a diagonal Laplace transform.
  The proof here uses no inverse-branch interpolation.
* [Ambrus](https://arxiv.org/abs/2607.26048), Corollaries 5 and 7, gives
  weighted and matrix inequalities at a suitable direction. Here the
  comparison concerns the distributions over all directions.
