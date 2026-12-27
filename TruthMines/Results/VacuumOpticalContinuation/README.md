# Vacuum continuation from the affine reach of null geodesics

**Theorem** ([statement](Statement.lean), [proof](Solution.lean)).
Consider a shrinking cone in a four-dimensional maximal smooth vacuum
development. Test twelve components in one orthonormal frame per late
interior event. If paired null geodesic families reach sufficiently far
into the past relative to the remaining time, in logarithmic mean and
under the geometric conditions below, the whole closed cone tends to
**one point of that development**. This rules out a missing tip even
when no limiting spacetime is available.

The small quantity is reciprocal affine reach as measured by the slice
normal. There is no smallness test on measured displacements. Neither
curvature flux nor a bound on the second fundamental form or the
acceleration of the normal is given. The geometric assumptions are substantial.

* There must be a controlled ADM chart, a common past region with a
  one-sided sign for a weighted observer current and enough volume on
  the null sheets relative to that weight.
* The two families have to reproduce the normal along a curve through
  each mark. This constrains their first derivatives.
* A scalar Jacobi displacement must have a uniform angular third
  difference bound along the **whole** sheet, including the last
  section. At the far end of the marked ray its absolute value must
  be at most two in the specified normalization.

## The problem

A local obstruction in weak cosmic censorship is the formation of a first
visible singularity in smooth vacuum collapse. See
[Shlapentokh-Rothman, §4.5, questions (1) and (2)](https://doi.org/10.5802/crmeca.284)
and [Luk, §4.4, Conjecture 4.8 and the preceding discussion](https://web.stanford.edu/~jluk/ICMcorrected.pdf).
A continuation test has to detect concentration up to the putative tip.
Compact interior limits may miss a thin pulse. Even a finite integral
of curvature squared over a null sheet gives no bound by Fubini on a
prescribed generator.

For example take the Rosen wave $-2\,du\,dv+a^2 dx^2+b^2dy^2$ with

$$
s=\sqrt n\exp(n(u-1)),\quad z=s/n,\quad C=J_0(z),\quad
a=C e^z,\qquad b=C e^{-z}.
$$

Bessel's equation gives $C''=-s^2 C$ and
$a''/a=ns+2sC'/C=-b''/b$, hence vacuum. For $U=\partial_u$,
$Y=\partial_x/a(1)$ and the parallel axis $Z=\partial_x/a(u)$,
$f=g(Y,Z)$ tends uniformly to one on $[0,1]$ with zero angular
differences. Yet $f'(1)=\sqrt n-1/2+O(1/n)$ and
$\int_0^1|a''/a|^2du\sim n^2/2$ since $C'/C=O(s^2/n)$.
This paper check illustrates an actual vacuum obstruction to inferring
endpoint derivatives from small oscillation alone.

Here we derive the flux estimate, recover the endpoint derivatives and
prove **local continuation**. The tests are sufficient conditions. We
do not prove that all models of collapse admit these measurements,
that singularities are generically unstable or that future null infinity
is complete.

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

### Paired null families

Fix $d>0,\ C\ge0$, a function $\rho(\tau)\to0$ from the right
(eventually nonnegative) and a continuous $w\ge0$ on $(0,R]$ with

$$
\limsup_{\alpha\downarrow0}
\frac{1}{\log(R/\alpha)}\int_\alpha^R w(\tau)^2\,\frac{d\tau}{\tau}
<\delta^2 .
$$

At every sufficiently late $\tau>0$ and every $|x|<\tau$, choose an
orthonormal frame $E_0=N,E_1,E_2,E_3$ at the event $p$. For each input
$D_0=E_i$ ($0\le i\le3$) and output $X=E_j$ ($1\le j\le3$), require
two measurements with the following properties. The frame and the tests
can vary with the event without any regularity in that choice.

1. [Sheet](Statement/Foliation.lean). A smooth scalar $\psi$ on the
   whole past region has future causal gradient there. In another smooth
   chart use coordinates $(z,y,\lambda)$ on a slab
   $[0,b]\times[0,d]^2\times[0,1]$, $b>0$, in that region, with
   $\psi=z$. More precisely the chart input can be packed by any
   Lebesgue-measure preserving homeomorphism from the parameter space to
   $\mathbb R^4$. Let $v$ be the spacetime volume density of the chart
   evaluated at the packed point. On the face $z=0$ require $\varphi=1$.
   No common lower bound on $b$ is used.
2. [Ruling](Statement/Foliation.lean). On an open neighborhood of the
   face take smooth fields $U,Y,Z$, with $U$ null, $D_UU=0$,
   $[U,Y]=0$ and $D_U Z=0$. On the face the $\lambda$ curves have
   velocity $U$, $g(U,Z)=0$ and $g(Z,Z)\le1$. Write
   $U=\sigma R_0$, $\nabla\psi=cR_0$ with $R_0$ null,
   $g(T,R_0)=-1$ and $\sigma,c>0$. Set
   $\nu(Y)=g(Y,Y)+2g(R_0,Y)g(T,Y)$. This is the squared screen
   norm of $Y+g(R_0,Y)T$ plus $g(R_0,Y)^2$. In particular a timelike
   input is allowed. A constant $\ell$ for this sheet must satisfy

   $$
   \sigma^4\nu(Y)\le\ell^4 c,\qquad
   8\ell^4\le\rho(\tau)\, v h
   $$

   everywhere on the face. Scaling the phase by a positive constant
   scales $c$ and $1/v$ alike in the corresponding coordinates.
   For $\sigma\asymp\tau,\ c\asymp1,\ v\asymp\tau^3$ and $\nu$
   bounded above and somewhere bounded below by a positive constant,
   this requires $\tau/\inf h\to0$ on the face.
3. [Displacement](Statement/OpticalTest.lean). At $(0,0,1)$ the point
   is $p$, $Y=D_0$ and $Z=X$. Set $f(\lambda,y)=g(Y,Z)$ on the face.
   Require $|f(0,0)|\le2$ and, for $0<3r\le d$, $y\in[0,r]^2$,
   $0\le\lambda\le1$,

   $$
   |f(\lambda,0)-3 f(\lambda,y)+3 f(\lambda,2y)-f(\lambda,3y)|
   \le C r^3 .
   $$

4. [Pairing](Statement/OpticalTest.lean). Along some curve through
   $p$ with velocity $D_0$, require $\tau N=u_1 U_1+u_2 U_2$ near
   that point for scalars differentiable there, holding $\tau$ fixed.
   At the mark $u_1,u_2>0$ and $u_1+u_2\le w(\tau)$.

To see the meaning of $w$, put $L_i=-g(N,U_i)$ at the mark. The two
positive multiples add to a future timelike vector, so both $U_i$ are
future there relative to $N$. In the frame of $N$ their spatial
directions are opposite, $u_i=\tau/(2L_i)$, and $L_i$ is their past
affine length when the tangent at the mark has unit frequency. For
example, lengths at least $L\tau$ with $1/L<\delta$ suffice for this
part of the test.

### Conclusion

There exists $p_*\in X_{\rm dev}$ such that every neighborhood of $p_*$
contains the image of the whole cone for all sufficiently small $\tau>0$,
including the lateral boundary. The coordinates and optical frames need
not themselves extend. The contrapositive bounds what a breakdown could
look like in these charts. Even a concentration confined to a vanishingly
short last segment cannot destroy the tip while all these tests hold.

## From vacuum to a derivative at the tip of a ray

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
the term with $d\varphi$ on the other side of the inequality. Thus the integral with density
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

### A Jacobi variation transverse to a null surface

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

The time row matters for acceleration. In the adapted frame with
$R_0=T+e_1$, [Beta](Beta.lean) obtains

$$
\sum_{i=2,3}|\mathrm{Rm}(R_0,T,R_0,e_i)|^2
=(E_{12}+B_{13})^2+(E_{13}-B_{12})^2
\le S+F_1=Q(R_0,T,T,T).
$$

For example, $S+F_1$ is $M_{11}$ plus the squared norms of row two of
$E$ plus row three of $B$ and row three of $E$ minus row two of $B$.
Split $Y$ into $Y+g(R_0,Y)T$ and $-g(R_0,Y)T$. The first part is
orthogonal to $R_0$. [Tidal](Tidal.lean) thus gives

$$
|\mathrm{Rm}(R_0,Y,R_0,Z)|^2\le8\nu(Y)Q(R_0,T,T,T).
$$

Along each generator torsion freeness and the transport equations give

$$
f'=g(D_YU,Z),\qquad f''=\mathrm{Rm}(U,Y,U,Z),\qquad
|f''|^2\le \rho(\tau)\,\mathcal F.
$$

The last step uses both volume inequalities. See
[Transport](Transport.lean), [Equations](Equations.lean) and
[GeometricCost](GeometricCost.lean). No derivative of the parallel
axis transverse to the ray has to be estimated.

### From an angular integral to a prescribed generator

Let $G(y)=\int_0^1\rho(\tau)\mathcal F\,d\lambda$. This bounds the
square of the half-Hölder seminorm of $f'$ on each ray by
[Segment](Segment.lean). Fix $m>0$, then choose $p>0$ with
$3p\le d,\ Cp^3\le m$. Take $\tau$ small enough for
$\rho(\tau) B_0\le(pm)^2$.

Compare two secants of $f$ on intervals of lengths $r^{10}$ and
$(r/2)^{10}$ about a given time $t$. The first has left endpoint
$t(1-r^{10})$, so the construction works at either end. At scale
$r=2^{-i}$, [Sampling](Sampling.lean) chooses a single
$y\in[0,pr^4]^2$ with $(pr^4)^2G(jy)\le3(pm)^2$ for $j=1,2,3$.
Integrate the sum of the three dilates to see this. At each sampled
generator both secants differ from its derivative by at most $2mr$.
The third differences of the two secants cost at most $2mr$ and
$2048mr$. Thus their difference at zero costs at most $2078mr$.
Summation costs $4156m$. The passage to the derivative uses only
finiteness of $G(0)$ for this particular sheet. Hence

$$
|f'(t,0)-(f(1,0)-f(0,0))|\le4156m.
$$

See [Secant](Secant.lean), [Trace](Trace.lean) and
[TraceApplication](TraceApplication.lean). The error tends to zero
uniformly. Taking $4156m=1$ suffices here. Since $|f(1,0)|\le1$
and $|f(0,0)|\le2$, the velocity at the mark has absolute value at
most four.

### Back to the original development

Differentiate the pairing along the given curve and pair with $X$.
The coefficient derivatives disappear by orthogonality, giving

$$
\tau\,g(D_{D_0}N,X)=u_1 f'_1(1,0)+u_2 f'_2(1,0).
$$

[Balance](Balance.lean) and [ProbeBound](ProbeBound.lean) bound
all twelve entries by $4w$ in absolute value, including the normal
row. [ChartRates](ChartRates.lean) through
[Deformation](Deformation.lean) translate the covariant derivative
into coordinate Christoffel symbols and combine the entries in the
metric $g+2N^\flat\otimes N^\flat$. [ClosedSlice](ClosedSlice.lean)
passes to the closed slices by continuity. Eventually their maximum
$H_{\max}$ satisfies $\tau H_{\max}(-\tau)\le16w(\tau)$.

Take $\epsilon$ from
[the shrinking-end theorem](../../VacuumShrinkingEndContinuation/Main.lean)
and $\delta=\epsilon/64$. Even allowing an extra $\epsilon/4$ in this
bound, the upper log mean of $\tau^2 H_{\max}^2$ is at most
$512\delta^2+\epsilon^2/8=\epsilon^2/4$. The contribution of a fixed
earlier strip vanishes after division by the logarithm.
[LateAverage](LateAverage.lean) and [Solution](Solution.lean) apply
that theorem. [ClockBridge](ClockBridge.lean) and
[ClockTransfer](ClockTransfer.lean) prove the dictionary in both
directions for the atlas, Cauchy, maximality and window notions.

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

Take $d=\min(1,\delta/64)$, $t_*=\tau/d$ and $t_*<1/8192$.
At $p=(-\tau,x)$ choose a spatial unit $n$ orthogonal to $x$ and
the output axis $X$, then complete it by $A_1,A_2$. For each
$l=e_0\pm n$ use the slab

$$
p-z e_0+(t_*/32)
 ((\lambda-1-8y_1-8y_2)l+y_1 A_1+y_2 A_2),
\qquad 0\le z\le t_* .
$$

The slant keeps both transverse intervals available arbitrarily near
the side. The density is $(t_*/32)^3$. The phase gradient is $l$,
$c=-g(T,l)\in[1/2,2]$, $\sigma=ct_*/32$, $\ell=t_*/8$.
Take the constant fields $Y=E_i,\ Z=E_j$ in the coordinate frame.
Then $\nu\le17$, $u_1=u_2=16d$, $\rho=128t_*$ and $w=32d$.
See [Stencil](Stencil.lean), [PanelVolume](PanelVolume.lean),
[AxisCosts](AxisCosts.lean) and [FlatTests](FlatTests.lean).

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
Choose $L\ge1$ with $1/L<\delta$, then take $A$ sufficiently large
compared with $L$. Below $w=1/L$ and $d=1$. All panels approach the
origin and fit in the region for small $\tau$.

**Spatial diagonal** $D_0=X$. Choose a spatial unit $m$ orthogonal
to $z$ and the spatial part of $X$ at the mark. Use two future cones
with vertices $o\mp r(0,m)$. On the hyperboloid section $m\cdot z=0$
their unit-time generators are $(N\pm(0,m))/N^0$. A curve in this
section with velocity $X$ gives the pairing for
$U_\pm=L\tau b(1,D_\pm)$, with $b=N^0(p)$ fixed and $D_\pm$ the
respective unit radial directions. Both coefficients are $N^0/(2Lb)$.

Use radius $R_0=rb$ at the mark and
$R'=R_0(1+L(\lambda-1)/A)$ on the rays. Near the central unit
direction $D_*$ parametrize $D$ by its projection onto $D_*^\perp$
with coordinates $(\tau/R_0)y$. Add $R'(1,D)-z_0 e_0$ to the
vertex, $0\le z_0\le\tau$. This is a smooth chart inverse near the
slab. Use spatial radius minus elapsed time from the vertex for
the phase. Smooth the radius below $R_0/2$ with derivative between
zero and one, constant near zero, giving a causal level on the whole
region. Here $c=1$ and

$$
v=\frac{L\tau b (R')^2(\tau/R_0)^2}
        {\sqrt{1-(\tau/R_0)^2|y|^2}}\ \ge L\tau^3/4 .
$$

With $V=X_{\rm space}-X^0D_*$ and $W=V-(D\cdot V)D$ take

$$
Y=X^0(1,D)+(R'/R_0)(0,W),\qquad Z=X^0(1,D)+(0,W),
$$

using spatial radius for $R'$ off the face. Here $[U,Y]=0$, $D_UZ=0$
and both fields are orthogonal to $U$. Since $V\perp D_*$ and $|V|=1$, the displacement
$(R'/R_0)(1-(D\cdot V)^2)$ is quadratic in $y$, with far value at
most one. Its endpoint derivative is $L/A$.

**Other entries**, including time input. Take a curve $\gamma(s)$ of
velocity $D_0$ at $p$. Choose a spatial unit $n$ relative to $N$
along it with $n(0)=E_i$ for spatial input and any spatial frame axis
perpendicular to $X$ for time input. Use $n'=g(N',n)N$. Then for
$l(s)=N(s)\pm n(s)$, $|g(l,D_0)|=1$ at zero and $l'(0)=O(1/(A\tau))$,
by the spatial rate and acceleration estimates. The equation

$$
g(l(s),q-\gamma(s))=0
$$

defines $s(q)$ smoothly near the entire face below. Write $l=l(0)$
and use the slab

$$
q=p-z_0N(p)+L\tau(\lambda-1)l+\tau\textstyle\sum y_k A_k ,
$$

where $A_1,A_2$ are an orthonormal screen pair perpendicular to $N(p)$
and $l$, and $0\le z_0\le\tau$. Indeed on the face the derivative of
the implicit equation in $s$ is $-g(l,D_0)+O(1/A)$ uniformly since
$g(l',l)=0$. Take the linear phase $g(l,q-p)$, so $v=L\tau^3$.
The field $U=L\tau l(s(q))$ is geodesic as $s$ is constant on its
rays. Along $\gamma$ this gives the pairing with coefficients $1/(2L)$.

Take constant $Z=X$ and Lie transport $Y$ from the constant value
$D_0$ on the transverse hyperplane at $\lambda=1$. On the face,

$$
Y=D_0+(\lambda-1)L\tau\,l'(0)
 \frac{g(l,D_0)}{g(l,D_0)-\tau\sum y_k g(l'(0),A_k)} .
$$

This follows from $D_U Y=D_Y U$ and $g(l,l')=0$. Thus $Y-D_0=O(L/A)$
and all third angular derivatives of $f$ are uniformly bounded.
The far bound holds for $A$ large. In both constructions
$\nu=O(1),\ c\asymp1,\ \sigma=O(L\tau)$, so fixed multiples of
$\tau$ suffice for $\ell,\rho$, with constants depending on $L,A$.
This realizes persistent nonzero scaled deformation in the given
slicing of a regular spacetime.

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

Their gradients $l_\pm=(\omega,\pm m^{-1}\xi)$ are geodesic. Even
unbounded reach relative to $\tau$ works here. Put $a=\sqrt\tau$,
$U_\pm=a l_\pm$, $w=\sqrt\tau$. The pairing holds throughout a
neighborhood with both coefficients $\tau/(2a\omega(t))$.
For either field $l$ take
$Y=D_0+D_0^t(l(t)-l(t_0))$ in coordinate components. Its time component
is $D_0^t\omega$ since $\omega(t_0)=1$, so it commutes with $U$. Parallel transport $X$ from
$t_0$ to get $Z$. This is an ODE in time, preserving its length one
and orthogonality to $U$.

Solve $dt/d\lambda=a\omega$, $dx/d\lambda=\pm a m^{-1}\xi$
backward from the mark. Translate this ray in space by
$\pm z m(t_0)^{-1}\xi+a(y_1 A_1+y_2 A_2)$ with $A_i$ an
$m(t_0)$-orthonormal basis of $\ker\xi$. For slab width $a$ and $d=1$
all late slabs are inside the region, $\psi_\pm=z$ and
$v=a^3\omega\sqrt{\det m(t)/\det m(t_0)}$. Thus $c=\omega$ and
$\sigma=a\omega$. The normalized directions range over a compact set
and the ODE coefficients in time are uniformly bounded, so $\nu=O(1)$
and $f=g(D_0,X)|_p+O(a)$ independent of angle. Multiples of $a$
suffice for both $\ell$ and $\rho$. This example has genuine curvature
and vanishing log mean of $w^2$. Kasner is not asymptotically flat.

## Where the conditions can fail

These checks on paper concern individual steps and particular choices
of frames.

* **Contraction.** Setting $B=0$ and $E=\mathrm{diag}(2,-1,-1)$
  along any spatial unit $n$ forces
  $-T\log h\ge3K_{nn}-2\mathrm{tr}\,K$. For isotropic contraction
  $K=-\kappa I$ this is $3\kappa$, also sufficient when
  $\nabla_{\rm spatial} h=3h a$. Along a line with $T\tau=-1$,
  $\kappa=c_*/\tau$ forces $h=O(\tau^{3c_*})$. On regular scaled
  panels as above meeting this line one needs $3c_*<1$. Reversing
  Kasner towards its crunch with proper time remaining $\tau$ gives
  $K=-\mathrm{diag}(p_i)/\tau$. Direction one then forces
  $h=O(\tau^3)$, incompatible with those panels. Its comoving metric
  also loses the ADM bounds.
* **Homothetic vacuum interiors.** In
  [Shlapentokh-Rothman, Theorems 1.1, 1.3 and Remark 1.2](https://arxiv.org/abs/2204.09891),
  the metric scales by $r^2$ under $(u,v)\mapsto(ru,rv)$ in the
  interior. The incoming face of the glued construction has limited
  transverse regularity. The smooth past hypothesis across it is
  unavailable. There is a more local obstruction to obtaining the
  tests by simple rescaling, even away from the face. On a fixed
  interior patch where the Weyl tensor is nonzero, choose a normalized
  null direction with $Q(R_0,T,T,T)>0$. One exists since the two
  opposite values sum to $2S>0$. A short regular null panel and
  nondegenerate variation with $\nu>0$ there exist by local geodesic
  flow from a spacelike two-disk. Now the flux and volume inequalities
  would force
  $$
  \int_{[0,d]^2}\int_0^1
      \sigma^4\nu(Y)Q(R_0,T,T,T)\,d\lambda\,dy
     \le \rho B_0/8\longrightarrow0 .
  $$
  On the homothetic copies, with unit fields transported by $r^{-1}$
  times pushforward, $\nu$ is unchanged, $\sigma$ scales by $r$,
  and $Q$ on these normalized fields by $r^{-4}$. The left side
  stays strictly positive. The same obstruction applies to a smooth
  collapse with convergent normalized panels, already on
  a subpanel of fixed positive parameter measure with positive lower
  bounds on $\sigma/r,\nu,r^4Q$. This does not assume the singular
  model itself has the global past or clock. It pinpoints an
  incompatibility of the common flux supply with the ratio test for
  these panels. It gives no construction of paired long panels in
  general collapse.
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
  The rates agree in isotropic contraction with spatially constant lapse
  and weight. This comparison is pointwise. The extra optical and chart
  assumptions leave the general conjecture in §4.2 outside this result.
* [Klainerman–Rodnianski, Theorem 3.6](https://arxiv.org/abs/math/0308123)
  give control including pointwise expansion and integrated shear under
  small initial null data and curvature flux on a sphere-based geodesic
  foliation. Here the recovered quantity is a **directional** derivative
  at the marked point, including shear. We prescribe no initial optical
  derivative and use regularity of the displacements across generators
  throughout the panel. The difference is important for an endpoint
  concentration on one generator. Neither set of hypotheses is being
  inferred from the other. Their [sharp trace theorem and Corollary
  4.6](https://arxiv.org/abs/math/0309459) control integrals along
  generators. Our trace step uses a third angular difference of the
  displacement and the integrated square of its second affine derivative
  to recover a point value of its **first** affine derivative.
* [Klainerman–Rodnianski, Theorem 1.1](https://arxiv.org/abs/0801.1709)
  and [Wang, Theorem 1.1](https://arxiv.org/abs/1004.2938) use uniform
  or time-integrated deformation control in a CMC foliation.
  [Parlongue, Theorem 1.1.4](https://arxiv.org/abs/1004.4309) treats a
  maximal foliation, and [Theorem 3.5.1 of the local paper](https://arxiv.org/abs/1107.0473)
  uses time-integrable deformation and a surviving open set in a
  harmonic time foliation. We assume a bounded ADM chart and additional
  optical structure. The cone slices shrink to zero volume. No global
  foliation is continued by this theorem.
* [Chen, Theorem 1.1](https://arxiv.org/abs/2510.09946) gives harmonic
  coordinate estimates under pointwise Ricci and normalized Lie
  derivative bounds on a relatively compact observer ball. Existence of
  such a ball across the putative tip is unavailable. The CMC spatial
  harmonic article of [Vazquez–Mondal](https://doi.org/10.1063/5.0180076)
  was [retracted](https://doi.org/10.1063/5.0324738). Its author-hosted
  [copy](https://puskar.scholars.harvard.edu/resource/vacuumcontinuationpdf)
  has the same DOI.
* The last step here reuses [the local deformation theorem](https://github.com/tomato414941/truth-mines/pull/993).
  Its small logarithmic average of the maximum of the full normal
  derivative is a conclusion of the optical argument. The pairing
  turns each normal derivative into a weighted sum of two unknown
  derivatives of displacements
  at a point. Neither is supplied by the reach hypothesis. The earlier
  [similarity](../VacuumSimilarityRigidity/README.md) and
  [characteristic](../VacuumCharacteristicRigidity/README.md) results
  target nonflat profiles in a marked collapse. No limiting profile,
  recurrence or special self-similar gauge is required here.
