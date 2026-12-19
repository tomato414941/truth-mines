# Rényi entropy of the sum of four binary vectors

Let $X_1,X_2,X_3,X_4$ be independent copies of a binary vector with arbitrary
law $p$ on $\{0,1\}^n$. For every $1<a\le2$,

$$
H_a(X_1+X_2+X_3+X_4)\le nH_a(\operatorname{Bin}(4,1/2)).
$$

All additions are over the integers, with no independence assumption across
coordinates of $p$. Independent uniform words on $\{0,1\}^n$ attain equality.
[AdderFourth.lean](../AdderFourth.lean) exposes `TruthMines.AdderFourth.copies`,
`TruthMines.AdderFourth.power_sum_lower`, and
`TruthMines.AdderFourth.uniform_maximizes`, using the general binary-adder
model in [BinaryAdder.lean](../Core/InformationTheory/BinaryAdder.lean).

This resolves the four-summand case ($h=4$) of
[Gu's Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21), extending
[Ajjanagadde and Polyanskiy's Conjecture 1](https://gajjanag.github.io/doc/allerton15_renyi.pdf)
from scalar Bernoulli summands to arbitrary dimension $n\ge1$ for $h=4$.
Together with [ManyAdder](../ManyAdder/README.md) ($0<a\le1$ for all $h$),
[AdderSquare](../AdderSquare/README.md) ($h=2,1<a\le2$), and
[AdderCube](../AdderCube/README.md) ($h=3,1<a\le2$), Gu's Conjecture 5.4 is
now settled across all orders $a\in(0,1)\cup(1,2]$ for up to four summands,
leaving $h\ge5$ at intermediate orders $1<a<2$ open.

## Tensorized imaginary-multiplier duality

Write $b=a-1\in(0,1]$, $q=a/b\in[2,\infty)$, $t=3^b$, and
$Z=2+8\cdot2^b+6\cdot3^b$, so that $Z/16^a=\operatorname{binPowers}(4,a,1/2)$
is the fair-binomial power sum. For a symmetric imaginary random phase $u$
drawn independently in each coordinate, evaluating the generating polynomial of
$p$ at $(1-u,1+u)$ maps the four-fold integer convolution $F=p*p*p*p$ to
count multipliers $\phi_k=(1-u)^{4-k}(1+u)^k$ ($k=0,\dots,4$) with
$\mathbb E P=1$ and $|P|^8\ge8\operatorname{Re}P-7$, hence $1\le\|TF\|_{L^2}$.
By reverse Minkowski at exponent $a/2$ and Hölder duality
([Duality.lean](Duality.lean), [MatrixReduction.lean](MatrixReduction.lean),
[LogConvex.lean](LogConvex.lean), and [Param.lean](Param.lean)), proving the
one-dimensional dual operator bound

$$
\mathbb E\left|\sum_{k=0}^4 f_k\phi_k\right|^2\le C^2\|f\|_{\ell^a}^2,
\qquad C=16\,Z^{-1/a},
$$

with equality on the fair binomial vector yields $\|F\|_{\ell^a}^a\ge(Z/16^a)^n$
for all dimensions $n\ge1$.

## Five-regime partition of $a\in(1,2]$

No single three-point phase family works across the entire interval $b\in(0,1]$:
near $b\to0^+$ ($q\to\infty$) a higher-order moment match is needed, whereas
near $b\to1^-$ ($q\to2^+$) four of the five binomial count levels require
independent imaginary degrees of freedom. We partition $b=a-1\in(0,1]$ into
five overlapping closed regimes:

1. **Near-Shannon regime $a\in(1,61/50]$** ([Regime1.lean](Regime1.lean),
   [Regime1Base.lean](Regime1Base.lean), [Regime1Check.lean](Regime1Check.lean),
   [Regime1LDL.lean](Regime1LDL.lean), [Regime1Tail.lean](Regime1Tail.lean),
   [Regime1Compact.lean](Regime1Compact.lean)): an 8-point symmetric imaginary
   phase kernel whose rescaled $1/b$ deficit factors nonsingularly as $b\to0^+$,
   combined with exact rational $LDL^\top$ positivity near the equilibrium and
   48 kernel-checked Bernstein/secant certificate shards
   (`Regime1Cert00.lean`–`Regime1Cert47.lean`).
2. **Lower-intermediate regime $a\in[61/50,4/3]$**
   ([Regime2a.lean](Regime2a.lean)): the 3-point imaginary-phase kernel
   `kernel3` ($u\in\{0,\pm ir\}$), verified by quartic sum-of-squares bounds
   and 1D affine-arithmetic certificates ([Affine.lean](Affine.lean)).
3. **Mid-intermediate regime $a\in[4/3,3/2]$**
   ([Regime2.lean](Regime2.lean)): the 3-point kernel `kernel3` with
   quadratic/cubic Young inequalities and affine-arithmetic certificates.
4. **Upper-intermediate regime $a\in[3/2,17/10]$**
   ([Regime2c.lean](Regime2c.lean), [Regime2cBase.lean](Regime2cBase.lean)):
   the 3-point kernel `kernel3` verified across four curvature/Bernstein
   certificate shards (`Regime2cCert0.lean`–`Regime2cCert3.lean`).
5. **Near-collision regime $a\in[17/10,2]$**
   ([Regime3.lean](Regime3.lean), [Regime3Base.lean](Regime3Base.lean),
   [Regime3Check.lean](Regime3Check.lean),
   [Regime3CertAux.lean](Regime3CertAux.lean)): a 6-point symmetric imaginary
   phase kernel `κ6` ($u\in\{0,\pm ir_1,\pm ir_2\}$) calibrated to match the
   second-order collision Hessian as $b\to1^-$. The endpoint $a=2$ is proved
   analytically (`κ6_at_two`), and $b\in[7/10,1)$ is covered by 32 sharded
   4D stereographic affine-arithmetic certificates on $S^3\times S^1$
   (`Regime3Cert00.lean`–`Regime3Cert31.lean`) across high-$|u_1|$,
   Pythagorean mid-$|u_1|$, and quadratic Taylor low-$|u_1|$ bands.
