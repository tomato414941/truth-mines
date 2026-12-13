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
