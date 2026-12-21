# Individual coefficients of a product of normal matrices

**Early draft.** The exact formal target is `AllHigherProductOrdersFail` in
[Questions.lean](Questions.lean). The transfer below is a paper argument;
the target is not yet proved in Lean. No claim is made about the ordinary
Marcus–de Oliveira determinant conjecture or about product orders 2 and 3.

J. K. Merikoski and A. Virtanen, [*On elementary symmetric functions of the eigenvalues of the sum
and product of normal matrices*, Czechoslovak Math. J. **42** (1992),
193–198](https://dml.cz/handle/10338.dmlcz/128332), p. 193, conjecture
`(F_m)`, ask whether the single elementary coefficient of a product of
normal matrices lies in the convex hull of the corresponding coefficients
of all commuting spectral matchings. This is not the sum conjecture
`(E_m)`, not coefficientwise membership with simultaneous weights, and not
a multivariate separating polynomial. The [additive result](../MerikoskiVirtanenFourthCoefficient/ALL_ORDERS.md)
supplies the input and does not by itself imply a product counterexample.

## Claim and transfer

Write E_m(X) for the coefficient of z^m in det(I+zX). In order N let
A=diag(a) and B=U diag(b) U*. Suppose a complex multiplier η strictly
separates the real projection of E_m(A+B) above all matched diagonal
values. For any 2 ≤ m ≤ N this gives a counterexample to (F_m) in order
N+(N−m+1)(m−1). Taking the additive examples N=m+1 from the linked
theorem gives the draft target: a counterexample in order 3m−1 for
**each** fixed integer m≥4.

Set R=N−m+1. Attach R copies of every nonidentity mth root of unity τ.
Write x_i=1 on the N core indices and x_i=τ on each spectator of class τ.
The spectator generating polynomial is
S(z)=[(1−(−z)^m)/(1+z)]^R.
For X=I+tY the coefficient of z^m in det(I+zX) S(z) is exactly

    C + t^m E_m(Y),      C = (−1)^(m+1) R.

Indeed det((1+z)I+ztY) is the sum over j of
(1+z)^(N−j) (zt)^j E_j(Y). After taking the coefficient of z^m the
terms 0<j<m vanish: the needed coefficient of degree m−j in
(1+z)^(m−1−j) is zero. The j=m factor has constant term 1.
For j=0 use (1+z)^N S(z)=(1+z)^(m−1) (1−(−z)^m)^R.

## Make class-breaking matchings strictly inferior

Put g_i=x_i e_(m−1)(x with i removed) and f_i=g_i−g_core. For a
nonidentity class, removing one core and one spectator index and taking
the coefficient of degree m−1 gives

    f(τ) = (τ−1)[z^(m−1)] (1+z)^(m−2)/(1+τz)
         = τ(1−τ)^(m−1).

The numerator factor (1−(−z)^m)^R does not affect this coefficient.
Here f(1)=0 and distinct root classes have distinct f. In fact equality
of absolute values forces two classes on the unit circle to be equal
or conjugate, since |1−τ| determines the real part. For nonidentity τ,
f(τ)/f(conj τ)=(−1)^(m−1)τ, so equality with its conjugate forces τ real.

At t=0 split the fixed products x_i between the two normal factors by
α_i=1+δ conj(f_i) and β_i=x_i/(1+δ conj(f_i)), for small real δ>0.
All matchings agree at δ=0. For a permutation π the derivative in δ
at zero of the real coefficient for the physical (class-preserving)
product minus that for the matched diagonal is

    Re Σ_i conj(f_i)(g_i−g_(πi)) = ½ Σ_i |f_i−f_(πi)|².

To see the first equality, differentiate each matched product
(1+δ conj(f_i)) x_(πi)/(1+δ conj(f_(πi))) at zero in e_m; by symmetry
its derivative multiplier is e_(m−1)(x with πi removed). The second
equality uses permutation invariance of the sum of squared norms.
Hence all class-breaking matchings are strictly below the physical
coefficient for a common sufficiently small positive δ; there are
finitely many permutations and the denominators are nonzero near zero.

Fix this δ and keep its spectator factors unchanged. On the core use
the two normal factors I+tA and I+tB. Their product is I+t(A+B+tAB).
For a class-preserving matching, the corresponding core is diagonal
with entries 1+t(a_i+b_(πi)+t a_i b_(πi)); all its spectators are
unchanged. Choose h with h^m=η and take t=ρh for small positive real ρ.
Subtracting the common constant C and dividing by ρ^m recovers the
strict additive separating inequalities in the limit. Class-breaking
inequalities persist by continuity at t=0 with δ held fixed. One common
ρ therefore works. All matched real coordinates are strictly lower,
which excludes membership in their real convex hull.

## Independent small-instance arithmetic check (not the Lean proof)

For m=4 use core spectra
a=(67−34i,33−46i,39−24i,71+6i,−40+112i) and
b=(8+18i,−10−20i,−6−8i,6−8i,9−99i).
Use U=(Q/7)⊕1, where the rows of Q are (1,−4,−4,−4),
(4,1,−4,4), (4,4,1,−4), (4,−4,4,1). Set
δ=1/100, h=31+22i, t=h/10^19 and append two copies of each of −1,i,−i.

An exact rational check at t=0 considers the 450 nonnegative 4×4
transportation tables with both margins (5,2,2,2). The preserving score
is −2; the gap above every other table is at least 2551/32525. For the
120 core matchings, the additive real gap with multiplier h^4 is
17929113922564/2401 before turning on t and remains strictly positive
when evaluated at the specified t. One direct computation uses the
signed real orthogonal Leibniz weights: the sum of weights of
permutations carrying any row subset to a given column subset is the
square of that minor (Laplace expansion), so this gives the exact
physical product coefficient by Cauchy–Binet, not a hull approximation.

For class-breaking matchings the perturbation of each matched e_4 is
bounded by binom(11,4)·4·4³·640|t|, by telescoping products of four
entries. Indeed both families of factors stay bounded by 2, and their
core variations are at most 160|t| each. The physical coefficient
uses at most 24 nonzero signed Leibniz weights of modulus at most one.
Thus the total change of the physical-minus-vertex gap is below
25·54067200·53/10^19 < 10^(−6), far less than 2551/32525.
This finite check is supplemental; the all-orders target depends on the
transfer argument, not on enumeration in order 11.
