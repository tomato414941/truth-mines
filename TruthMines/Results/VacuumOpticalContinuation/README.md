# Continuation from three interior null sections in vacuum

**Theorem** ([statement](Statement.lean), [proof](Solution.lean)).
A shrinking cone in a smooth maximal vacuum development in four spacetime
dimensions has a regular tip under the optical tests below. The whole closed
cross-section tends to the **same point of that development**. In particular
a missing tip is impossible even if there is no tangent spacetime to take a
limit of.

The tests sample squared lengths of connecting fields at affine times
$0,1/4,1/2$ to control an event at time $1$. They allow cancellation
between the two null families. They require an angular finite difference
bound, a weighted volume comparison and a one-sided algebraic inequality
on an auxiliary observer. They put a logarithmically averaged smallness
condition on the paired readings and the acceleration of the slice normal.
There is no input bound on curvature, its flux, the second fundamental form
of the slices or the affine derivatives of the measured lengths.

## The problem

A local obstruction in weak cosmic censorship is the formation of a first
visible singularity in smooth vacuum collapse. See
[Shlapentokh-Rothman, §4.5, questions (1) and (2)](https://doi.org/10.5802/crmeca.284)
and [Luk, §4.4, Conjecture 4.8 and the preceding discussion](https://web.stanford.edu/~jluk/ICMcorrected.pdf).
Even ruling out a bad end at which all available interior models look flat
requires some way to detect concentration right up to the end. Limits on
fixed compact subsets may miss a thin pulse. A finite integral of curvature
squared over a null sheet does not, by Fubini, give a bound on the singled
out generator.

Here we prove a **local breakdown criterion**. We derive the flux estimate
from the vacuum equation, eliminate the undetermined quadratic drift of the
Jacobi lengths, recover the missing endpoint derivative on the specified
generator and prove continuation in the original development. A regular
tip does not imply that distant observers see the entire development.
We do not prove existence of these observations at all candidate naked
singularities, a genericity theorem, trapped surface formation or completeness
of future null infinity.

## Precise test

Write $\tau=-t$. Fix $\Lambda\ge2$. There is a $\delta>0$ depending only
on $\Lambda$. The following data suffice.

### Spacetime and clock

* [History](Statement/History.lean) and [Window](Statement/Window.lean)
  specify an oriented, time-oriented, connected Hausdorff second countable
  smooth vacuum spacetime with a smooth spacelike Cauchy hypersurface.
  Inextendibility is among connected developments retaining that Cauchy
  surface, in the same universe. Future causal curves are locally Lipschitz
  with future nonzero causal velocity almost everywhere in the interior.
* A smooth chart contains $-R\le t<0,\ |x|\le -t$, with $R>0$. The
  slices have future unit normal $N$, lapse in $[1/\Lambda,\Lambda]$,
  shift of norm at most $\Lambda$ and spatial metric between
  $\Lambda^{-1} I$ and $\Lambda I$. The enlarged closed base ball
  of radius $R+\eta$, for some $\eta>0$, is acausal in the spacetime
  and lies on or to the causal future of the Cauchy surface. On the side
  $d(t+|x|)(Z)\ge0$ for future causal $Z$.
* The measurements can take place in a separate smooth vacuum manifold.
  [Clock](Statement/OpticalTest.lean) requires its coordinate metric to
  agree on an open chart with the pullback by the window map and its $N$
  to agree with the ADM unit normal there. All late strictly interior
  events are covered. This allows the sheets to range outside the window.

### A single past region

In the measuring spacetime use the smooth metric connection $D$ with zero
torsion. [Past](Statement/Stress.lean) uses an open region within one
smooth chart, a smooth vector field $T$ of square $-1$ on the region,
smooth $0<h\le1$ and $s>0$ there, and a smooth $0\le\varphi\le1$.
The fields $T,\varphi$ are defined smoothly on the measuring manifold.
The support of $1-\varphi$ is compact in the chart. For each $a>0$ the
portion with $\varphi>0,\ s\ge a$ stays in a compact subset of the
region. The gradient of $s$ is future causal relative to $T$ (zero
allowed).

In an orthonormal frame $(T,e_i)$ at each point, let
$K_{ij}=g(D_{e_i}T,e_j)$ and $a_i=g(D_TT,e_i)$. Test **all** pairs of
real symmetric trace-free three by three matrices $E,B$. Put

$$
M=EE^t+BB^t,\qquad S=\mathrm{tr}\,M,\qquad
F=2\sum_j E_{\cdot j}\times B_{\cdot j},\qquad P=S I-2M .
$$

Require

$$
-\mathrm dh(T)S + \sum_i(\mathrm dh(e_i)-3h a_i)F_i
  +3h\sum_{ij}K_{ij}P_{ij}\ \ge 0 .
$$

This is a positive semidefinite test on a ten-dimensional real space. It
only uses the first jets of $T,h$ and the connection. It allows equality
for nonzero test matrices, twist of $T$, and $h$ tending to zero. The
observer need not be the slice normal.

### Two measurements for each spatial direction

Fix $d>0,\ C,L\ge0$, a function $\rho(\tau)\to0$ from the right
(eventually nonnegative), and a continuous $w\ge0$ on $(0,R]$ satisfying

$$
\limsup_{\alpha\downarrow0}
\frac{1}{\log(R/\alpha)}\int_\alpha^R w(\tau)^2\,\frac{d\tau}{\tau}
<\delta^2 .
$$

For every sufficiently late $\tau>0$, every $|x|<\tau$ and every
$X\perp N$ with $g(X,X)\le1$ at the event $p$ require
$|\tau g(D_NN,X)|\le w(\tau)$. Also choose two measurements as follows,
depending freely on $\tau,x,X$.

1. [Sheet](Statement/Foliation.lean). A smooth scalar $\psi$ on the
   whole past region has future causal gradient there. In another smooth
   chart use coordinates $(z,y,\lambda)$ on a slab
   $[0,b]\times[0,d]^2\times[0,1]$, $b>0$, in that region, with
   $\psi=z$. More precisely the chart input can be packed by any
   Lebesgue-measure preserving homeomorphism from the parameter space to
   $\mathbb R^4$. Let $v$ be the spacetime volume density of the chart
   evaluated at the packed point. On the face $z=0$ require $\varphi=1$.
   No common lower bound on $b$ is used.
2. [Ruling](Statement/Foliation.lean). On an open neighborhood of the face
   use smooth fields $U,Y$ with $D_UU=0$, $[U,Y]=0$, $g(U,Y)=0$.
   On the face the $\lambda$ curves have velocity $U$. Write
   $U=\sigma R_0$, $\nabla\psi=cR_0$, with $R_0$ null,
   $g(T,R_0)=-1$ and $\sigma,c>0$. A constant $\ell$ for this sheet
   must satisfy on the whole face

   $$
   \sigma^4\le\ell^4 c,\qquad 64\ell^4\le\rho(\tau)\, v h .
   $$

   The factor $c$ matters when rescaling the phase. For a regular scaled
   chart with $\sigma$ comparable to $\tau$, $c$ comparable to one and
   $v$ comparable to $\tau^3$, one needs $\tau/\inf h\to0$ there.
3. [Readings](Statement/Readings.lean). At $(0,0,1)$ the point is $p$
   and $Y=X$. Set $f(\lambda,y)=g(Y,Y)$ on the face. Require $f\le2$
   and, for $0<3r\le d$, $y\in[0,r]^2$, $0\le\lambda\le1$,

   $$
   |f(\lambda,0)-3 f(\lambda,y)+3 f(\lambda,2y)-f(\lambda,3y)|
   \le C r^3 .
   $$

   Put $a=4(f(1/4,0)-f(0,0))$, $b'=4(f(1/2,0)-f(1/4,0))$.
   The reading is $P(1)$ where $P(t)=a+(4t-1/2)(b'-a)$.
   This is the derivative of the quadratic interpolant through the
   three sections. The size and angular conditions continue all the
   way to the endpoint.
4. [Pairing](Statement/OpticalTest.lean). Along some curve through $p$
   with velocity $X$, require $\tau N=u_1 U_1+u_2 U_2$ near that point,
   for scalars differentiable there. Here $\tau$ is fixed. At the point,
   $0<u_i\le L$ and $|u_1 P_1(1)+u_2 P_2(1)|\le w(\tau)$.
   No bound on the derivatives of $u_i$ is needed.

For instance if the oscillation among the three samples is at most
$\omega(\tau)$ on both central generators, the last absolute value is at
most $48L\omega(\tau)$. Thus uniform decay of those oscillations suffices
for the reading test with a vanishing continuous majorant, however slow
the decay. Also $0\le f\le2$ gives $|P(1)|\le48$, so if the two
coefficients go uniformly to zero the reading test is automatic with a
vanishing majorant. Acceleration and all the geometric conditions still
apply. These elementary specializations are on paper.

### Conclusion

There exists $p_*\in X_{\rm dev}$ such that every neighborhood of $p_*$
contains the image of the whole cone for all sufficiently small $\tau>0$,
including the lateral boundary. The coordinates and optical frames need
not themselves extend. The contrapositive bounds what a breakdown could
look like in these charts. Even a concentration confined to a vanishingly
short last segment cannot destroy the tip while all these tests hold.

## How the last half of the ray is controlled

### A uniform bound for the flux of a moving sheet

Let $Q$ denote the Bel–Robinson tensor and $J^\flat=Q(\cdot,T,T,T)$.
In the ordered planes $01,02,03,23,31,12$ the vacuum curvature has table
$\left(\begin{smallmatrix}E&B\\B&-E\end{smallmatrix}\right)$.
[Bivectors](Bivectors.lean), [WeylBlocks](WeylBlocks.lean) and
[WorkTable](WorkTable.lean) obtain the table and compute
$Q_{0000}=S$, $Q_{i000}=F_i$ and $Q_{ij00}=Q_{i0j0}=Q_{i00j}=P_{ij}$
in the conventions of Core. Contracting the covariant Leibniz rule,
including the negative time component on raising an index, identifies
$\mathrm{div}(hJ)$ with the displayed sign test evaluated at the actual
curvature ([SignedWork](SignedWork.lean)). This step uses the vacuum
divergence identity.

Let $B_0=\int|\mathrm d\varphi(J)|\,dV_g$ in the past chart. It is
finite by compact support. For an increasing smooth ramp $\chi_a$ from
zero at $a$ to one at $2a$, integrate the divergence of

$$
\chi_\beta(\psi)\,\varphi\,\chi_a(s)\,h J
$$

extended by zero. Truncation makes the extension smooth with compact
support in the region. The sign test and causal gradients leave only
the derivative of $\varphi$ to pay for. Thus the integral with density
$\chi_\beta'(\psi)\varphi\chi_a(s)h\,\mathrm d\psi(J)$ is at most $B_0$.
The density is nonnegative. Restrict to the slab and choose $a$ small
enough for $\chi_a(s)=1$ there. As $\beta\downarrow0$ the derivative
in the first coordinate has unit mass. Continuity on the compact slab
and $\varphi=1$ on the face give

$$
\int_{[0,d]^2}\int_0^1 \mathcal F\,d\lambda\,dy\le B_0,\qquad
\mathcal F=v h\,\mathrm d\psi(J)=v h c\,Q(R_0,T,T,T).
$$

See [FluxSupply](FluxSupply.lean), [ChartSupply](ChartSupply.lean) and
[FaceEnergy](FaceEnergy.lean). Both cutoff scales may depend on the
sheet. The bound does not.

### Eliminating an unmeasured Jacobi velocity

For $Z,Z'\perp R_0$ the screen estimate is

$$
|\mathrm{Rm}(R_0,Z,R_0,Z')|^2
 \le 4 Q(R_0,T,T,T) g(Z,Z) g(Z',Z').
$$

Indeed the double-null contraction of $Q$ in all four slots is twice
the sum of the squared screen components. It is bounded by
$8Q(R_0,T,T,T)$ by positivity with $2T-R_0$ in each successive
slot. [OpticalFrame](OpticalFrame.lean) through [Alpha](Alpha.lean)
include the change of basis and cancellation of the longitudinal parts.

Write $A=D_UY$. Torsion freeness, commutation and geodesicity give
$A\perp U$ and $D_U A=\mathrm{Rm}(U,Y)U$ in the Lean convention.
Put $F=f'$, $H=2g(A,A)$, $\mathcal K=\rho\mathcal F$. On each ray
[Equations](Equations.lean) and [GeometricCost](GeometricCost.lean) give

$$
F'=H+e,\quad H'=j,\quad F^2\le4H,\quad
e^2\le\mathcal K,\quad j^2\le\mathcal K H .
$$

Here $e=2g(D_UA,Y)$, $j=4g(D_UA,A)$. The conversion uses
$64\sigma^4\le\rho v h c$. Write $I=\int H^2$, $k=\int\mathcal K$
over the unit ray and $M^2=\max H$. No boundary condition on $A$
is available. [JacobiCost](JacobiCost.lean) uses

$$
(FH)'\ge H^2/2-5\mathcal K,\qquad
|(H^2)'|\le M(H^2/64+64\mathcal K).
$$

The second estimate compared with a point of maximum and averaged gives
$M^4\le I+M(I/64+64k)$. Splitting at $M=64$ yields
$M^3\le I/32+64k+64^3$. Now $|FH|\le2M^3$ at both ends,
so the first estimate gives $I\le 3000000+1000k$. For $k\le1$
we get $H\le10^6$ and $(\mathrm{osc}\,H)^2\le10^6 k$.
For $k>1$ use the integral bound itself. In either case some constant
$q$ has $\int(H-q)^2\le4\cdot10^6 k$. Cauchy–Schwarz then controls
the half-Hölder seminorm squared of $F-q\lambda$ by $10^7 k$.

Using the two half-ray secants of $f-q\lambda^2/2$ replaces $q$ by
$q_f=4(f(1)-2f(1/2)+f(0))$, with seminorm squared at most $9\cdot10^7 k$.
This temporary choice uses the endpoint to get a transverse finite
difference bound for $f-q_f\lambda^2/2$ with constant $9C$. It will
disappear from the final reading.

### From an angular integral to a prescribed generator

Set $G(y)=9\cdot10^7 k(y)$ and choose $p,m>0$ so

$$
3p\le d,\qquad 9Cp^3\le m,\qquad
9\cdot10^7\rho B_0\le (pm)^2.
$$

For the corrected length $f-q_f\lambda^2/2$ compare two secants on
intervals of lengths $r^{10}$ and $(r/2)^{10}$ about a given time $t$.
The first has left endpoint $t(1-r^{10})$, so the construction works
at either end. At scale $r=2^{-i}$, [Sampling](Sampling.lean) chooses
a single $y\in[0,pr^4]^2$ with
$(pr^4)^2G(jy)\le3(pm)^2$ for $j=1,2,3$. Integrate the sum of
the three dilates to see this. At each sampled generator, both
secants differ from the corrected derivative by at most $2mr$.
The third differences of the two secants cost at most $2mr$ and
$2048mr$. Thus their difference at zero costs at most $2078mr$.
Summation down to zero costs $4156m$. The last passage to the
derivative only uses finiteness of $G(0)$ for this one sheet.

Undoing the correction in [AngularTrace](AngularTrace.lean) gives

$$
|f'(t,0)-(f(1,0)-f(0,0)+q_f(0)(t-1/2))|\le4156m .
$$

If a derivative is within $b$ of an affine function, the two first
quarter-ray slopes are within $b$ of that function at $1/8$ and $3/8$.
Linear extrapolation therefore recovers the derivative anywhere in the
unit interval to within $9b$ ([Interior](Interior.lean)). Thus
$|f'(1,0)-P(1)|\le37404m$. First fix any $m$, then $p$, then take
$\tau$ sufficiently small. The error tends to zero uniformly over all
the events, directions and sheets in the test.

### Back to the original development

Differentiate the pairing identity along the given curve. Both derivatives
of the coefficients disappear on pairing with $X$. Commutation and
metric compatibility give the exact identity

$$
2\tau\,g(D_XN,X)=u_1 f'_1(1,0)+u_2 f'_2(1,0).
$$

[Balance](Balance.lean) and [ProbeBound](ProbeBound.lean) consequently
give $|\tau g(D_XN,X)|\le w+37404Lm$. The spatial form is symmetric
because $N$ is the ADM normal. [ChartRates](ChartRates.lean) through
[Deformation](Deformation.lean) translate the covariant derivative
into coordinate Christoffel symbols, polarize in a spatial orthonormal
frame and add the acceleration. The norm uses the Riemannian metric
$g+2N^\flat\otimes N^\flat$. [ClosedSlice](ClosedSlice.lean) passes
to the closed slices by continuity. Writing $H_{\max}$ for their
deformation maximum, eventually
$\tau H_{\max}(-\tau)\le12w+\epsilon/4$ for any fixed $\epsilon>0$.

Take $\epsilon$ from
[the shrinking-end theorem](../../VacuumShrinkingEndContinuation/Main.lean)
and $\delta=\epsilon/48$. The log average of $\tau^2 H_{\max}^2$
is bounded in the limit by $288\delta^2+\epsilon^2/8<\epsilon^2$.
The contribution of a fixed earlier finite strip vanishes after division
by the logarithm. [LateAverage](LateAverage.lean) and
[Solution](Solution.lean) pass to that theorem.
[ClockBridge](ClockBridge.lean) and [ClockTransfer](ClockTransfer.lean)
give the dictionary from the atlas specification to its development,
Cauchy, maximality and window notions. There is no assumed extension
or uniqueness principle in the test.

## Nonvacuity and range

### Joint Lean witness at equality

The private witness in [Solution](Solution.lean) realizes the hypotheses
together for every $\delta>0$, $\Lambda=2$, $R=1$, using a maximal
Minkowski development. In the measurement coordinates $N=e_0$. In
the open inner cone with $-1/16<t<0$ take

$$
T=\cosh(x^1)e_0+\sinh(x^1)e_1,\qquad h=\exp(-(t+1/16)).
$$

In the boosted frame $K_{11}=\cosh(x^1)$, $a_1=\sinh(x^1)$ with
other components zero. Write $D_1=2S-3M_{11}$. The sign expression
divided by $h$ is $2\cosh(x^1) D_1-4\sinh(x^1) F_1$.
[Shear](Shear.lean) proves $|F_1|\le D_1$ by completing squares with
the trace constraint. For $E=\mathrm{diag}(2,-1,-1), B=0$ the
expression is zero everywhere despite $S>0$. This uses the full
ten-variable sign test even though the actual curvature is zero.

At $p=(-\tau,x)$ take a spatial unit $n$ orthogonal to $x,X$, and
complete it with $E_2,E_3$. For each $l=e_0\pm n$ use the slab

$$
p-z e_0+(\tau/32)
 ((\lambda-1-8y_1-8y_2)l+y_1 E_2+y_2 E_3),
\qquad 0\le z\le\tau,\quad d=1 .
$$

The slant keeps both transverse intervals available arbitrarily near
the side. The density is $(\tau/32)^3$. The phase gradient is $l$,
$c=-g(T,l)\in[1/2,2]$, $\sigma=c\tau/32$, $\ell=\tau/16$.
Here $Y=X$ is constant, $u_1=u_2=16$, $\rho=64\tau$ and $w=0$.
See [Stencil](Stencil.lean), [PanelVolume](PanelVolume.lean) and
[FlatTests](FlatTests.lean).

### A time integral that diverges (paper example)

The following check illustrates the difference between the optical test
and a finite time integral of the deformation **in the given foliation**.
Use Minkowski coordinates $(s,z)$ and the chart inverse

$$
\Phi(-\tau,x)=\big(-(1+A)\tau+\sqrt{A^2\tau^2+|z|^2},z\big),
\qquad z=B x,\quad B=6/5,\quad A\ge100 .
$$

It is smooth with positive Jacobian for $\tau>0$. Each slice is a
hyperboloid with center $o=(-(1+A)\tau,0)$ and radius $r=A\tau$.
Its normal $N=(\Phi-o)/r$ has time component $b$. The lapse is
$n=(1+A)b-A$, the shift $-n x/r$, and the spatial eigenvalues lie
between $B^2/b^2$ and $B^2$. On the cone $b^2\le1+B^2/A^2$.
Thus $\Lambda=2$ works and causal coordinate speed is at most
$n/A+nb/B<1$. Each finite enlarged base is spacelike and acausal
by the graph formula, above the Cauchy surface $s=-2R$. The acceleration
has norm $|\nabla_\Sigma\log n|=(1+A)|z|/(n r^2)\le3/(A\tau)$.
The spatial rate is the induced metric divided by $r$. In particular
the integral in time of its maximum diverges logarithmically.

Take a fixed larger smooth past region about the origin in Minkowski
space with $T=e_0$, $h=1$. For example truncate a backward cone of a
slightly later vertex by an earlier time, use squared proper time to the
vertex as the positive function and turn $\varphi$ off before the base,
with a spatial bump on $1-\varphi$ equal to one on the bounded region.
For the event $p$ and tested $X$, choose a spatial unit vector $m$
orthogonal to $z$ and the spatial part of $X$. Use two future null
cones with vertices $o\mp r(0,m)$. On the hyperboloid section
$m\cdot z=0$ their unit-time generators are $(N\pm(0,m))/N^0$.
A curve in this section with velocity $X$ gives the required pairing
for $U_\pm=\tau b(1,D_\pm)$, with $b=N^0(p)$ held fixed and
$D_\pm$ the respective unit radial directions. Both coefficients are
$N^0/(2b)$ on that curve.

For either vertex use radius $R_0=rb$ at the mark and
$R'=R_0(1+(\lambda-1)/A)$ on the rays. Near the central unit direction
$D_0$ parametrize $D$ by orthogonal projection onto $D_0^\perp$ with
coordinates $(\tau/R_0)y$, $d=1$. The slab map adds
$R'(1,D)-z_0 e_0$ to the vertex, $0\le z_0\le\tau$.
It is a smooth chart inverse on a neighborhood of the slab. The phase
is spatial radius minus elapsed time from the vertex. Smooth the radius
below $R_0/2$ with derivative between zero and one and constant near
zero to get a globally smooth causal level. All slabs approach the
origin since the mark does and the displacements are $O(\tau)$.
We have $c=1$, $\ell=2\tau$ and

$$
v=\frac{\tau b (R')^2(\tau/R_0)^2}
        {\sqrt{1-(\tau/R_0)^2|y|^2}}\ \ge\tau^3/4 .
$$

Thus $\rho=4096\tau$ works. With $V=X_{\rm space}-X^0D_0$, take
$Y=X^0(1,D)+(R'/R_0)(0,V-(D\cdot V)D)$, using spatial radius for
$R'$ off the face. It commutes with $U$, is orthogonal and has
$f=(R'/R_0)^2(|V|^2-(D\cdot V)^2)\le1$. The angular bound follows
even from a quadratic polynomial in $y$, since $V\perp D_0$. Both
readings equal $2g(X,X)/A$. Take $w=3/A$ with $A$ large enough.
Thus even a persistent nonzero scaled spatial rate is allowed. The
example is a statement about the test, with no physical singularity.

### A curved window (paper example)

A nonflat example with both sheets explicit is the regular part of Kasner,
$-dt^2+m_{ij}(t)\,dx^i dx^j$ with
$m_{ii}=(4/3)^2(1+t)^{2p_i}$ and
$(p_1,p_2,p_3)=(-1/3,2/3,2/3)$. Indeed
$\sum p_i=\sum p_i^2=1$ gives vacuum and $p_1(p_1-1)\ne0$ gives
nonzero curvature. Use a small window
ending at time zero in the maximal development of the complete slice
$t=-R$, taking the base in that very Cauchy surface. The Kasner
slab embeds as a development by the maximal Cauchy development theorem.
Indeed $t$ is Cauchy there by the spatial speed bounds on compact time
intervals and completeness of Euclidean space.
The ADM bounds and outflow follow from $I<m<2 I$ on $|t|\le1/16$.

For the measurement use $T=N=\partial_t$,
$h=\exp(-8(t+1/16))$ in $-1/16<t<1/16,\ |x|<1/16-t$.
Use $s=(1/16-t)^2-|x|^2$ and a past transition as above.
Here $|P_{ii}|\le S$ and $3\sum |p_i|/(1+t)<8$, so the sign test
holds. At time $t_0=-\tau$ pick a spatial covector $\xi$ with
$\xi(X)=0$ and $\omega(t_0)=1$ where
$\omega(t)=\sqrt{m(t)^{-1}(\xi,\xi)}$. Use the null gradients of

$$
\psi_\pm=\pm\xi(x-x_0)-\int_{t_0}^t\omega(s)\,ds .
$$

They are geodesic. Multiply by $\tau$ to obtain $U_\pm$ and take
$Y$ spatially and temporally constant with value $X$. The pairing
holds along the straight spatial line with both coefficients $1/2$.
On the central ray solve $dt/d\lambda=\tau\omega$,
$dx/d\lambda=\pm\tau m^{-1}\xi$ backward from the mark. Translate
that ray in space by
$\pm z m(t_0)^{-1}\xi+\tau(y_1 E_1+y_2 E_2)$, where the $E_i$ are
an $m(t_0)$-orthonormal basis of $\ker\xi$. For $b=\tau,d=1$ all
late slabs are inside the region, $\psi_\pm=z$ and
$v=\tau^3\omega\sqrt{\det m(t)/\det m(t_0)}$. Thus $c=\omega$,
$\sigma=\tau\omega$, and constants times $\tau$ suffice for both
$\ell$ and $\rho$. The squared lengths are independent of angle,
bounded by two for small $\tau$ and vary by $O(\tau)$, uniformly
in $\xi,X$. A sufficiently large constant times $\tau$ works for
$w$. This example demonstrates compatibility with curvature. Kasner
is not asymptotically flat.

## Comparison with existing theorems

* [Burtscher–Grant–LeFloch, Theorem 2.4 and §4.2](https://arxiv.org/abs/1105.0168)
  derive a one-sided energy bound and propose a continuation criterion.
  We use the sign on the trace-free matrix space, allow spatial
  differentiation of the weight and integrate against arbitrary causal
  phases in the region. The distinction already appears on the axis of
  the moving witness. There $K=\mathrm{diag}(1,0,0)$, acceleration and
  spatial weight gradient vanish. With their $k=-K$, the critical root
  of (2.8) divided by lapse is one, giving the sufficient growth rate
  three per unit proper time from (2.9). Our rate one suffices there
  and is sharp for this sign test by the displayed nonzero polarization.
  This comparison is pointwise. Our theorem requires additional
  observations and chart geometry. The conjecture in §4.2 remains open
  as far as this argument is concerned.
* [Klainerman–Rodnianski, Theorem 3.6](https://arxiv.org/abs/math/0308123)
  give control including pointwise expansion and integrated shear under
  small initial null data and curvature flux on a sphere-based geodesic
  foliation. Here the recovered quantity is a **directional** derivative
  at the marked point, including shear. We prescribe no initial optical
  derivative and use regularity of the lengths across generators
  throughout the panel. The difference is important for an endpoint
  concentration on one generator. Neither set of hypotheses is being
  inferred from the other.
* [Klainerman–Rodnianski, Theorem 1.1](https://arxiv.org/abs/0801.1709)
  and [Wang, Theorem 1.1](https://arxiv.org/abs/1004.2938) use uniform
  or time-integrated deformation control in a CMC foliation.
  [Parlongue, Theorem 1.1.4](https://arxiv.org/abs/1004.4309) treats a
  maximal foliation, and [Theorem 3.5.1 of the local paper](https://arxiv.org/abs/1107.0473)
  uses time-integrable deformation and a surviving open set in a
  harmonic time foliation. We assume a bounded ADM chart and additional
  optical structure. The cone slices shrink to zero volume. No global
  foliation is continued by this theorem.
* The last step here reuses [the local deformation theorem](https://github.com/tomato414941/truth-mines/pull/993).
  Its small logarithmic average of the maximum of the full normal
  derivative is a conclusion of the optical argument. The earlier
  [similarity](../VacuumSimilarityRigidity/README.md) and
  [characteristic](../VacuumCharacteristicRigidity/README.md) results
  target nonflat profiles in a marked collapse. No limiting profile,
  recurrence or special self-similar gauge is required here.

## Checks on weakening the tests

These are paper calculations. They concern the steps of the proof,
without asserting counterexamples to continuation.

* In Rosen coordinates with transverse metric $(I+\lambda A)^2$,
  take $17A=\left(\begin{smallmatrix}-4&16\\16&4\end{smallmatrix}\right)$.
  This is flat, with determinant of the frame
  $1-16\lambda^2/17>0$. The first squared coordinate length is one at
  $0,1/2$ while its final derivative is $24/17$. A constant length has
  the same two samples. The free quadratic term survives zero curvature.
* For a vacuum pulse use $-2\,du\,dv+a^2 dx^2+b^2dy^2$,
  $s=\exp(n(u-1))$, $z=s/n$, $C=J_0(z)$, $a=C e^z$, $b=C e^{-z}$.
  Bessel's equation gives $C''=-s^2 C$ and
  $a''/a=ns+2sC'/C=-b''/b$. On $0\le u\le1$ as $n\to\infty$,
  $a^2\to1$ uniformly, its reading tends to zero and its derivative
  at one tends to two. All angular differences vanish. The tidal
  cost $\int_0^1 |a''/a|^2 du$ is asymptotic to $n/2$ since
  $C'/C=O(s^2/n)$ uniformly. Uniform lengths cannot replace the
  small integrated curvature cost.
* At the scalar trace step a uniform angular $C^2$ bound permits
  concentration. Sum $h_j\Phi(t/h_j)\Psi(x/\sqrt{h_j})
  \Psi(y/\sqrt{h_j})/N$, $h_j=4^{-j}$, $1\le j\le N$.
  Use smooth cutoffs with $\Phi(t)=t$ up to one, zero from two on,
  $\Psi(0)=1$ supported in $[0,1]$ on the half-line. The second
  angular derivatives stay bounded and the spacetime integral of
  the squared second time derivative is $O(1/N)$ by disjoint time
  supports and scaling. Yet the derivative at $(0,0,0)$ is one,
  also at $(h_N/2,0,0)$. Reverse time to put the defect at the final
  section. This example is scalar only.
