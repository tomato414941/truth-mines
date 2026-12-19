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

## Factored PSD-kernel tensorization and Hölder duality

Write $b=a-1\in(0,1]$, $q=a/b\in[2,\infty)$, $t_1=2^b$, $t_2=3^b$, and
$Z=2+8\cdot2^b+6\cdot3^b$, so that $Z/16^a=\operatorname{binPowers}(4,a,1/2)$
is the fair-binomial power sum. Given a reflection-invariant count-level PSD
matrix $K=W^\top W$ on $\{0,\dots,4\}$ whose shifted $8\times8$ matrix
$R((i,x),(j,y))=K(i+y,j+x)$ also factors as $U^\top U$, the tensorized energies
$E_n(F_k)=\langle F_k,K^{\otimes n}F_k\rangle$ along the hybrid convolutions
$F_k=p^{*k}*u^{*(4-k)}$ satisfy $E_n(F_0)\le E_n(F_1)$ by reflection symmetry
and $E_n(F_k)^2\le E_n(F_{k-1})E_n(F_{k+1})$ by Cauchy–Schwarz on $R^{\otimes n}$,
while reverse Minkowski at exponent $a/2\in(1/2,1]$ and Hölder duality
([MatrixReduction.lean](MatrixReduction.lean), [LogConvex.lean](LogConvex.lean),
[Duality.lean](Duality.lean), and [Param.lean](Param.lean)) bound
$E_n(F_4)\le(C^n\|F_4\|_{\ell^a})^2$ whenever

$$
\|W^\top w\|_{\ell^q}\le C\|w\|_{\ell^2},
\qquad C=16\,Z^{-1/a},
$$

with equality on the fair binomial vector, yielding $\|p^{*4}\|_{\ell^a}^a\ge(Z/16^a)^n$
for all dimensions $n\ge1$. For symmetric imaginary random phases $u$ evaluated
at $(1-u,1+u)$, `imagKernel` automatically supplies both PSD factorizations $K$
and $R$.

## Five-regime partition of $a\in(1,2]$

Pure imaginary phase mixtures are obstructed near $b\to0^+$ (where the fourth
Krawtchouk moment becomes negative), whereas three-point imaginary phases lose
curvature near $b\to1^-$. We partition $b=a-1\in(0,1]$ into five overlapping
closed regimes:

1. **Near-Shannon regime $a\in(1,61/50]$** ([Regime1.lean](Regime1.lean),
   [Regime1Base.lean](Regime1Base.lean), [Regime1Check.lean](Regime1Check.lean),
   [Regime1LDL.lean](Regime1LDL.lean), [Regime1Tail.lean](Regime1Tail.lean),
   [Regime1Compact.lean](Regime1Compact.lean)): a factored Krawtchouk PSD
   matrix kernel `κ1 : Kernel 3 5 8` whose shifted $8\times8$ matrix splits
   into even and odd $4\times4$ blocks certified positive via exact $LDL^\top$
   pivots, combined with non-singular $1/b$ cancellation as $b\to0^+$, an
   analytic Cauchy–Schwarz tail bound for $c\ge9/2$, and 48 `S³`-chart
   fixed-point certificate shards (`Regime1Cert00.lean`–`Regime1Cert47.lean`).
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
   [Regime3CertAux.lean](Regime3CertAux.lean)): the 6th-roots-of-unity PSD
   kernel `κ6 : Kernel 3 6 6` ($z\in\{1,e^{\pm i\pi/3},e^{\pm 2i\pi/3}\}$,
   realized via `imagKernel 3 3` at imaginary radii $0,1/\sqrt3,\sqrt3$). The
   endpoint $a=2$ is proved analytically by an explicit sum-of-squares
   identity, and $b\in[7/10,1)$ is covered by 32 sharded stereographic
   affine-arithmetic certificates (`Regime3Cert00.lean`–`Regime3Cert31.lean`)
   across high-$|u_1|$, Pythagorean mid-$|u_1|$, and quadratic Taylor
   low-$|u_1|$ bands.
