# An unrestricted Gaussian cancellation estimate for sphere packings

The formal targets in [Arc.lean](Arc.lean) concern **arbitrary finite configurations** in real dimension $2m$. This draft describes how the second target would supply the missing cancellation step in a strict density bound. The application below is a mathematical argument using external results. The Lean scope ends at the finite inequality.

## Comparison and notation

[Ten Advances, Chapter 1, Theorem 1.1](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=6) gives the exponent of the Cohn–Elkies linear program. Write $p=2/\pi$. We use [Peng and Wu, version 1.2.0](https://doi.org/10.5281/zenodo.25408059), abbreviated PW. All section references link to the [fixed manuscript](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex) in the authors' [version 1.2.0 release](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/tree/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86). PW obtain the unrestricted upper rate $e/(2\pi)$ in the $2/n$ power and a strict saving for lattices. Their [§11](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L767-L846) uses a dual lattice and separation of differences. For a general configuration many distinct differences can lie in a small ball, even at fixed minimum point separation.

For a family $X=(X_i)_{i=1}^N$, set $K_z(v)=\exp(-\pi z|v|^2)$ and $S_X(z)=\sum_{i,j}K_z(X_i-X_j)$. The intrinsic factor in [Basic.lean](Basic.lean) is

$$
M_X=\max\left(1,\sup_{t>0,\ u\ge0,\ \|u\|_2=1}
\frac{\sum_{i,j} u_i u_j K_t(X_i-X_j)}{1+t^{-m}}\right).
$$

Take $M_\varnothing=1$. The numerator is bounded by $(\sum_i u_i)^2\le N$ for unit vectors. The theorem on the arc seeks

$$
a^m |S_X(a+ib)| \le 2M_XN\exp\left(-m(1-b)^2/8\right)
\tag{1}
$$

whenever $0<a\le1/256$ and $e^{-7/(2a)}\le1-b\le a^2/2$. The theorem imposes no separation assumption. Separation enters the application through the following uniform control of $M_X$.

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

Indeed the ordinary Gaussian Fourier integral applied term by term gives the second equality. **The diagonal stays in the Fourier density.** It supplies exactly $\sum u_i^2=1$ inside the parentheses. Only $\mu$ omits the diagonal. Both transforms are finite for every $t>0$, and $\operatorname{supp}\mu\subset[q_m,\infty)$. This is the crossing relation of [PW §1](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L156-L182). The dual measure need have neither a gap nor an atom at zero.

If $f=0$ the quotient is at most one. Otherwise $0<L=\sup_{t>0} t^m f(t)<\infty$ by the gap and finiteness. Setting $s=L^{1/m}$ gives normalized transforms $f(sz)$ and $s^{-m}G(z/s)$, with gap at least $s q_m$ and normalized supremum one. These meet *all* hypotheses of [PW Proposition 1](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L208-L248). Thus $\limsup s q_m\le p$. In particular, for each fixed $c>0$, no subsequence of sets and unit vectors can have $L\ge e^{cm}$. Since the quotient defining $M_X$ is at most $(1+Lt^{-m})/(1+t^{-m})\le\max(1,L)$, any failure of (2) would give such a subsequence by taking approximate witnesses to the supremum. No dimension-dependent net over test vectors or scales is needed.

## From an endpoint sequence to one fixed arc

Suppose the unrestricted density has $\limsup\Delta_n^{2/n}=e/(2\pi)$. This is the only endpoint to exclude by [PW §8](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L580-L612). At each dimension on the sequence take a periodic packing within a factor two of the supremum, using the fixed-dimension periodic approximation there. Rescale to minimum separation at least $r=\sqrt n/\pi$. If $\rho$ counts centers per volume, the packing fraction is $\rho V_n(r/2)^n$. Since $nV_n^{2/n}\to 2\pi e$, we have $\log\rho=o(n)$. An odd-dimensional subsequence can be made even by stacking copies at spacing $r$ and dilating by $\sqrt{(n+1)/n}$. The new density of centers is $\rho r^{-1}(n/(n+1))^{(n+1)/2}$, still of logarithm $o(n)$. The resulting separation gives $q=p$.

For the resulting even-dimensional periodic configurations, take the usual per-center primal pair measure with the diagonal omitted and the positive dual measure of [PW §1](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L185-L206). Its zero atom has mass $\rho$. Normalize by $L=\sup_{t>0}t^mf(t)$ as in PW §2. We have $L\ge\rho$ by the limit at zero, and Proposition 1 gives $\limsup pL^{1/m}\le p$. Therefore $L^{1/m}\to1$. Dilation by $L^{1/(2m)}$ gives exactly the conditions needed in [PW §10](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L752-L765):

$$
\sup_{t>0}t^mf(t)=1,\qquad q\to p,\qquad \nu(\{0\})=\rho/L=e^{o(m)}.
$$

Here and below $f$ and $\nu$ denote the normalized objects. Formula (2) now applies uniformly to every finite subset of these dilated configurations.

At fixed $m$, retain all translates in the period-index box $\{-k,\dots,k\}^{2m}$. For each displacement of period indices $d\in\mathbb Z^{2m}$, the relative pair count is $\prod_j(1-|d_j|/(2k+1))_+$. It tends to one and is bounded by one. Absolute Gaussian summability over periods at every fixed $a>0$ permits passage to the limit in $S_X(z)/N$, giving $1+f(z)$. Thus (1) and (2) apply per center, with a common $e^{o(m)}$ loss. This passage takes $k\to\infty$ before $m\to\infty$.

Use the positive heights $257\le Y\le259$ and their negatives. On [the right edge of the PW strip](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/blob/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/main.tex#L250-L290) at positive height, $b=\tanh(\pi Y/2)$ and $a=b/Y$. We have $b>1/2$, $a<1/256$ and

$$
e^{-7/(2a)}< e^{-\pi Y} \le 1-b = \frac{2}{e^{\pi Y}+1}
 < 2e^{-\pi Y}<\frac1{8Y^2}<\frac{a^2}{2}.
$$

The penultimate inequality follows from $e^{\pi Y}>(\pi Y)^3/6>16Y^2$. These strict inequalities persist on a closed neighborhood of the compact arc. Shrink it so $1-b\ge d=e^{-259\pi}/2>0$ throughout the positive part. Use complex conjugation for the negative part. Passing to $f$ costs at most $a^m$ after normalization. Consequently, with $\eta=d^2/16$, for every sufficiently large $m$ we have

$$
(\Re z)^m|f(z)|\le e^{-\eta m},\qquad
z=Z(1+\epsilon-iY),\quad 257\le |Y|\le259,\quad |\epsilon|\le\epsilon_1
\tag{3}
$$

for a fixed $\epsilon_1>0$. The height stays fixed as $m$ grows. This replaces the conclusion of PW §11.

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

Thus the proposed finite theorem, together with the cited external results, would imply $\limsup_n\Delta_n^{2/n}<e/(2\pi)$. This would separate the unrestricted packing exponent from the two-point linear programming rate. The size of the improvement, existence of a limiting exponent and its value are separate questions.
