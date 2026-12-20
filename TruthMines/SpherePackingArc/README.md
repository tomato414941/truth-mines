# An unrestricted Gaussian cancellation estimate for sphere packings

[The finite theorem](Arc.lean) gives exponential cancellation for **arbitrary finite configurations** in real dimension $2m$. [The periodic theorem](Periodic.lean) deduces the required bound for the entire sum over translates or constructs a pair of positive measures with an enlarged normalized gap. Both are unconditional Lean theorems. The final density deduction uses external results to prove a strict asymptotic density bound. That deduction is outside the Lean claim.

## Comparison and notation

[Ten Advances, Chapter 1, Theorem 1.1](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=6) gives the exponent of the Cohn–Elkies linear program. Write $p=2/\pi$. We use [Peng and Wu, version 1.2.0](https://doi.org/10.5281/zenodo.25408059), abbreviated PW. All section references link to the [fixed manuscript](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex) in the authors' [version 1.2.0 release](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/tree/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86). PW obtain the unrestricted upper rate $e/(2\pi)$ in the $2/n$ power and a strict saving for lattices. Their [§11](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L767-L846) uses a dual lattice and separation of differences. For a general configuration many distinct differences can lie in a small ball, even at fixed minimum point separation.

For a family $X=(X_i)_{i=1}^N$, set $K_z(v)=\exp(-\pi z|v|^2)$ and $S_X(z)=\sum_{i,j}K_z(X_i-X_j)$. The intrinsic factor in [Basic.lean](Basic.lean) is

$$
M_X=\max\left(1,\sup_{t>0,\ u\ge0,\ \|u\|_2=1}
\frac{\sum_{i,j} u_i u_j K_t(X_i-X_j)}{1+t^{-m}}\right).
$$

Take $M_\varnothing=1$. The numerator is bounded by $(\sum_i u_i)^2\le N$ for unit vectors. The finite estimate is

$$
a^m |S_X(a+ib)| \le 2M_XN\exp\left(-m(1-b)^2/8\right)
\tag{1}
$$

whenever $0<a\le1/256$ and $e^{-7/(2a)}\le1-b\le a^2/2$. The theorem imposes no separation assumption. Separation enters the application through the following uniform control of $M_X$.

## Proof of the finite estimate

First take $a^2+b^2=1$, $b\ge10a>0$, and set $D=b/a$, $\ell=(1-b)/a=a/(1+b)$. For an ordered pair $x,x'$ put $v=x-x'$ and $u=(x+x')/2$. Use the two sums of Gaussian packets

$
F(w)=K_{\ell/2}(w)\sum_{y\in X}e^{2\pi i\langle y,w\rangle},\qquad
H(w)=\sum_{x,x'\in X}K_{\ell/2}(v)K_{D/2}(w-v)e^{2\pi i\langle u,w\rangle}.
$

Since $D+\ell=1/a$, the product of the two frequency Gaussians is centered at $bv$. The remaining factor in the difference variable is $K_{a/2}(v)$ after including the coefficient of $H$. Thus [the mixed integral](Cross.lean) satisfies

$
\int H\overline F=(2a)^m\sum_y\left|\sum_x K_{a+ib}(x-y)\right|^2
\ge \frac{(2a)^m}{N}|S_X(a+ib)|^2
$

for $N>0$. The empty case is immediate. The squared norm of $F$ is $\ell^{-m}\sum_{x,y}K_{1/\ell}(x-y)\le2M_XN\ell^{-m}$.

In the squared norm of $H$, compare two pairs $x,x'$ and $y,y'$ with corresponding variables $v,u$ and $v',u'$. After removing their coefficients, the modulus of the integral of the packet product is

$
D^{-m}K_{D/4}(v-v')K_{1/D}(u-u')
=D^{-m}K_C(v-v')\sqrt{K_{1/D}(x-y)K_{1/D}(x'-y')},
\qquad C=\frac{D-1/D}4 .
$

The geometric mean is at most the arithmetic mean. Both endpoint terms have the same total by swapping each pair. For the first, fix $x,y$. The matrix in $x',y'$ with entries $K_C(v-v')$ has row and column sums at most $2M_X$. Indeed $C/2\ge1$ and, for *any* center $s$, taking $h_i=K_{C/2}(X_i-s)$ gives

$
\left(\sum_i h_i^2\right)^2
 \le \sum_{i,j}h_ih_jK_{C/2}(X_i-X_j)
 \le 2M_X\sum_i h_i^2.
$

For the first inequality expand the middle summand as $h_i^2h_j^2 e^{\pi C\langle X_i-s,X_j-s\rangle}$. The linear term of the tangent bound $e^u\ge1+u$ sums to a squared norm times $\pi C$. This is [shifted](Shift.lean).

[Weighted Cauchy–Schwarz](Schur.lean) now leaves a quadratic form at $1/D$ on the vector with entries $(\sum_{x'} K_\ell(x-x'))^{1/2}$. Using real control at $1/D$ and $\ell$ yields

$
\|H\|_2^2 \le D^{-m}\,2M_X^3(1+D^m)(1+\ell^{-m})N
\le 8M_X^3N\ell^{-m}.
$

Combining the integral bounds and using $2a\ell=2(1-b)=|a+ib-i|^2$ gives [the circle estimate](Circle.lean), $|z-i|^m |S_X(z)|\le2M_X N$.

For [the analytic step](Strip.lean), write $z=i+1/w$, $w=x+iy$ and take $x\ge12$, $0\le y\le1/2$. The bottom and top edges correspond to $b=1$ and the unit circle. Multiplying $w^{-m}S_X(z)$ by $\exp(-mi\exp(4(12-w)))$ adds a log-modulus term $-m e^{4(12-x)}\sin(4y)$. This is nonpositive throughout the strip. On the left edge it pays for the absolute-value loss $(|w|/x)^m$, since $|w|\le x+y$ and $\sin(4y)\ge y$. For $m\ge1$, choose a right edge past both the evaluation point and $N$. There $|S_X(z)|\le N^2$ suffices. The maximum modulus principle gives

$
|w|^{-m}|S_X(z)|\le 2M_XN\exp\big(m e^{4(12-x)}\sin(4y)\big).
$

For $d=1-b$ and $R=a^2+d^2$ in (1), $x=a/R$ and $y=d/R$ lie in this strip. The hypotheses imply $d\le a/8$ and $80+7/(2a)\le4a/R$, so $32 e^{4(12-x)}\le d$. The exponential cost per $m$ is at most $d^2/(8R)$. Multiplication by $(a|w|)^m$ gains at least $d^2/(2R)$ per $m$ in the exponent, since $(a|w|)^2=1-d^2/R$. This proves (1), including $m=0$ by the absolute-value bound.

## The weighted crossing pair retains the diagonal

Let $m\to\infty$ and take *any* sequence of finite separated sets in dimension $2m$ with lower bounds $r_m$ for the distances between distinct points, where $q_m=\pi r_m^2/m\to p$. We claim

$$
\log M_X=o(m) \tag{2}
$$

uniformly over the sets. The quantifier includes all cardinalities and all nonnegative test vectors in the definition above.

Fix a nonnegative unit vector $u$. Push the off-diagonal weights $u_i u_j$ onto the energies $\pi |X_i-X_j|^2/m$ to obtain a positive measure $\mu$. Separately, push the following positive measure on frequency space onto $\pi|\xi|^2/m$ to obtain $\nu$:

$$
\left|\sum_i u_i e^{2\pi i\langle X_i,\xi\rangle}\right|^2 d\xi .
$$

For $t>0$ the Laplace transforms with kernel $e^{-mtx}$ satisfy

$$
f(t)=\sum_{i\ne j}u_i u_jK_t(X_i-X_j),\qquad
G(t)=t^{-m}\big(1+f(1/t)\big).
$$

Indeed the ordinary Gaussian Fourier integral applied term by term gives the second equality. **The diagonal stays in the Fourier density.** It supplies exactly $\sum u_i^2=1$ inside the parentheses. Only $\mu$ omits the diagonal. Both transforms are finite for every $t>0$, and $\operatorname{supp}\mu\subset[q_m,\infty)$. [Measures.lean](Measures.lean) and [Spectrum.lean](Spectrum.lean) construct these measures and prove the identities. This is the crossing relation of [PW §1](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L156-L182). The dual measure need have neither a gap nor an atom at zero.

If $f=0$ the quotient is at most one. Otherwise $0<L=\sup_{t>0} t^m f(t)<\infty$ by the gap and finiteness. Setting $s=L^{1/m}$ gives normalized transforms $f(sz)$ and $s^{-m}G(z/s)$, with gap at least $s q_m$ and normalized supremum one. These meet *all* hypotheses of [PW Proposition 1](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L208-L248). Thus $\limsup s q_m\le p$. In particular, for each fixed $c>0$, no subsequence of sets and unit vectors can have $L\ge e^{cm}$. Since the quotient defining $M_X$ is at most $(1+Lt^{-m})/(1+t^{-m})\le\max(1,L)$, any failure of (2) would give such a subsequence by taking approximate witnesses to the supremum. Equivalently, one can use a fixed gap strictly between $p$ and $e^c p$ on the offending subsequence, since the support condition is monotone in the specified gap. No dimension-dependent net over test vectors or scales is needed.

[Gap.lean](Gap.lean) proves the precise finite implication used here. For $D\ge1$, if $M_X>D^m$ then there are two positive Borel measures on $\mathbb R$ satisfying the above crossing relation with gap $Dq_m$ and normalized supremum exactly one. The proof dilates the finite configuration by $\sqrt{s}$, constructs both measures and checks integrability and support. It needs no assumption about other configurations.

## Transfer to a fixed periodic arc

The following passage is formalized in [Window.lean](Window.lean) and [Periodic.lean](Periodic.lean). Set

$
U=\{z=a+ib:1/1024<a<1/256,\ e^{-850}<1-|b|<1/2097152\},\qquad
\lambda=e^{-1700}/8 .
$

This is an open neighborhood of both compact subarcs on [the right edge of the PW strip](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L250-L290) with $257\le |Y|\le259$. Indeed for positive height $b=\tanh(\pi Y/2)$ and $a=b/Y$. Then $1-b=2/(e^{\pi Y}+1)$ lies between the displayed bounds, since $700<\pi Y<850$ and $e^{700}\ge700^3/6$. Negative heights give the complex conjugates. Throughout $U$, (1) or its conjugate applies. Subtraction of the diagonal adds at most $Na^m\le Ne^{-\lambda m}$ to the normalized estimate.

Let $P:\mathbb Z^d\to\mathbb R^{2m}$ be an additive period map, and let $X_1,\ldots,X_N$ be arbitrary representatives. Suppose distinct indexed centers $P(v)+X_i$ are separated by at least $\sqrt{mq/\pi}$, $q>0$, $m\ge1$. Define

$
A_z(g)=\sum_{i,j=1}^N K_z(P(g)+X_i-X_j).
$

The theorem **periodic_arc_or_larger_gap** proves that at least one of the following holds.

* For every $z=a+ib\in U$, both the real and complex sums over $g$ converge absolutely, and
  $
  a^m\left|\sum_{g\in\mathbb Z^d} A_z(g)-N\right|\le3N e^{-\lambda m/2}.
  $
* There exists a pair of positive measures satisfying the normalized crossing conditions of PW Proposition 1 with gap $e^{\lambda/2}q$.

To see this, suppose the second alternative fails. The control of each finite restriction is at most $e^{\lambda m/2}$. Retain all translates in the box $\{0,\dots,k\}^d$. For every fixed displacement $g$, the number of pairs with this displacement divided by the box cardinality is at most one and tends to one. [Boxes.lean](Boxes.lean) proves this by squeezing between an interior box and the full box. The averages of the nonnegative $A_a$ over box pairs divided by the box cardinality are bounded by $e^{\lambda m/2}(1+a^{-m})N$. Every partial sum of $A_a$ is therefore bounded by the same constant in the limit. Since $|A_z(g)|\le A_a(g)$, dominated convergence gives the claimed transfer at fixed dimension. This includes arbitrarily many translates. Full rank is allowed and no basis conditioning enters the bound.

## External application to the density exponent

Suppose the unrestricted density has $\limsup\Delta_n^{2/n}=e/(2\pi)$. This is the only endpoint to exclude by [PW §8](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L580-L612). At each dimension on the sequence take a periodic packing within a factor two of the supremum, using the fixed-dimension periodic approximation there. Rescale to minimum separation at least $r=\sqrt n/\pi$. If $\rho$ counts centers per volume, the packing fraction is $\rho V_n(r/2)^n$. Since $nV_n^{2/n}\to 2\pi e$, we have $\log\rho=o(n)$. An odd-dimensional subsequence can be made even by stacking copies at spacing $r$ and dilating by $\sqrt{(n+1)/n}$. The new density of centers is $\rho r^{-1}(n/(n+1))^{(n+1)/2}$, still of logarithm $o(n)$. The resulting separation gives $q=p$.

For the resulting even-dimensional periodic configurations, take the usual per-center primal pair measure with the diagonal omitted and the positive dual measure of [PW §1](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L185-L206). Its zero atom has mass $\rho$. Normalize by $L=\sup_{t>0}t^mf(t)$ as in PW §2. We have $L\ge\rho$ by the limit at zero, and Proposition 1 gives $\limsup pL^{1/m}\le p$. Therefore $L^{1/m}\to1$. Dilation by $L^{1/(2m)}$ gives exactly the conditions needed in [PW §10](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L752-L765):

$$
\sup_{t>0}t^mf(t)=1,\qquad q\to p,\qquad \nu(\{0\})=\rho/L=e^{o(m)}.
$$

Here $f$ and $\nu$ denote the normalized objects. The second alternative of the periodic theorem is impossible infinitely often. Otherwise PW Proposition 1 would give $e^{\lambda/2}p\le p$ along that subsequence. The first alternative now applies. Dividing by $N$ gives the per-center off-diagonal sum $f$. The compact pair of arcs lies strictly inside $U$. Continuity of $Z$ therefore supplies a fixed $\epsilon_1>0$ on which the displaced arcs remain inside $U$. Absorbing the factor three for large $m$, we get

$
(\Re z)^m |f(z)|\le e^{-\eta m},\qquad \eta=\lambda/4,\quad
z=Z(1+\epsilon-iY),\quad 257\le |Y|\le259,\quad |\epsilon|\le\epsilon_1 .
$

The height stays fixed as $m$ grows. This replaces the conclusion of PW §11.

## Why the high arc still gives a strict saving

Here are the changes to the analytic argument, including the order of the small parameters. All objects in this section use the notation of [PW §§12–16](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L847-L1152).

**Boundary data.** In [§12](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L847-L899) take the two endpoints to be $257,259$ and the peak to be $258$. The left datum is

$$
g_\sigma(t)=-\frac{t^2}{1+t^2}+
\frac{t^2(t^2-257^2)(259^2-t^2)}
     {((t^2-258^2)^2+\sigma^2)^2}.
$$

On $|t-258|\le\sigma<1/2$ the numerator of the second term has a strictly positive lower bound and its denominator is $O(\sigma^4)$. The weight $1/(\cosh(\pi t)-1)$ has a strictly positive minimum on $[257.5,258.5]$. Outside the two arcs the negative part is bounded by a fixed integrable majorant after weighting: the denominator stays away from zero there, the numerator vanishes quadratically at zero and the weight decays exponentially at infinity. Hence

$$
d_*=\frac\pi2\int_\mathbb R\frac{g_\sigma(t)}{\cosh(\pi t)-1}\,dt-1
\ge c\sigma^{-3}-C
$$

with fixed $c>0$, however small. Fix $\sigma$ giving $d_*>0$. The rational datum has a pole-free band about the real axis for this fixed $\sigma$. PW's harmonic extension and reflection give $\kappa=1/d_*>0$ and a holomorphic $\psi$ with $\psi(0)=0$, $\psi'(0)=1$, $\Re\psi(1+iy)=-\kappa$ and $\Re\psi(iy)\le-\kappa y^2/(1+y^2)$ off the arcs. Its real part and first three derivatives are bounded on a smaller enlarged strip. These bounds may be large and remain fixed throughout.

**Deformation.** For the kernel $K_{m,\epsilon}$ of [§13](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L900-L1011), let $J_\epsilon$ denote the mismatch between the real part of the primitive and the log of the real part of the argument at the displaced right edge. PW give $J_\epsilon=O(\epsilon^2)$ uniformly. On our arcs the normalized cost is at most

$$
O(\epsilon^2)+\epsilon\sup|\Re\psi|-\eta,
$$

so it is at most $-\eta/2$ for all sufficiently small positive $\epsilon\le\epsilon_1$. Off the arcs and away from zero, the negative boundary term of order $\epsilon$ dominates. Near zero the unchanged expansions at $q=p$, with $Y=y^2/\epsilon$ bounded and $\chi=(\pi/2)^2/3$, give an upper cost after division by $\epsilon^2$ of

$$
-\tfrac12-\kappa Y-\tfrac12(1-\chi Y)_+^2+o(1).
$$

For $Y\to\infty$ and $y\to0$ the term $-\kappa y^2/(1+y^2)$ in the boundary datum suffices. The minimum $c_*$ of $\kappa Y+(1-\chi Y)_+^2/2$ for $Y\ge0$ is positive. Choose $0<\tau<c_*/8$. At fixed small $\epsilon$, convergence $q\to p$ and the uniform Lipschitz bound in §13 absorb the perturbation in $q$. The constant contribution costs $-\kappa\epsilon$. With the fixed contour-window factors absorbed, the entire tilted integral is bounded in modulus by $\exp(-m(1/2+2\tau)\epsilon^2)$.

**Sign and zero atom.** In [§14](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L1012-L1032) the right boundary still costs $-\kappa\epsilon$ on the entire line. The unchanged dual envelope has loss $O(\epsilon^{9/8})+o(1)$ above $x_\epsilon=p-\epsilon^{3/4}$. Hence the integral of the absolute kernel there is at most $e^{-m\kappa\epsilon/2}$. In [§15](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L1033-L1119), the saddle derivative and vertical descent have margins of order at least $\epsilon^{3/8}$ and $\epsilon^{3/8}|y|$, respectively, near the turning end. Perturbations are $O(\epsilon)$ and $O(\epsilon |y|)$ with constants fixed by our profile. The drop outside $|y|\le1$ is uniformly positive before perturbation. Thus positivity holds below $x_\epsilon$, and the zero saddle still has exponent $-\epsilon^2/2+O(\epsilon^3)+o(1)$ since $\psi'(0)=1$.

After fixing the arc, profile and $\tau$, choose $\epsilon>0$ small enough for all these estimates, with $\kappa\epsilon/2>(1/2+2\tau)\epsilon^2$ and cubic error at most $\tau\epsilon^2/2$. Finally take $m$ large. The atom and positivity give a lower bound $e^{-m(1/2+\tau)\epsilon^2}$ on the low integral. The total and high bounds give an upper bound $2e^{-m(1/2+2\tau)\epsilon^2}$. This is the contradiction of [§16](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L1120-L1152).

Thus the periodic theorem, together with the cited external results and the above analytic argument, implies $\limsup_n\Delta_n^{2/n}<e/(2\pi)$. This separates the unrestricted packing exponent from the two-point linear programming rate. The size of the improvement, existence of a limiting exponent and its value are separate questions.
