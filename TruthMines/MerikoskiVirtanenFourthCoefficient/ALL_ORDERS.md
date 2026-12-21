# Classification of the fixed-coefficient conjectures (E_m): a counterexample for every m >= 4

**Target and evidence.** Merikoski--Virtanen (1992), [original paper](https://dml.cz/handle/10338.dmlcz/128332), states (E_m) for complex normal summands in every n>=m. Their positive cases are m=1,2,3. The following single family gives a counterexample for every m>=4 in dimension n=m+1. Thus these fixed-coefficient conjectures hold for every dimension **if and only if m<=3**. This is not a counterexample to the Marcus--de Oliveira determinant. Evidence for this uniform extension: argument and exact rational arithmetic, not yet a Lean theorem. Upstream #966 formally handles m=4, n=5 only.

## Construction

Write q=m-3 (q>=1) and u=1/q, so n=q+4. Use the four core spectra
`a=(67-34i,33-46i,39-24i,71+6i)` and `b=(8+18i,-10-20i,-6-8i,6-8i)`.
Take the same real orthogonal change of basis Q/7 in the four-core as in #966, and identity on the q additional dimensions. Let c0=-31+13i, c=q*c0. Append q copies of T to A and q copies of c-T to B. For q<=3 choose T=135-100i. For q>=4 choose T=(8-116i)+(600+230i)u. All spectra are Gaussian rational.

Use the supporting real functional f(z)=Re((-19+15i)z). Divide *all* fourth-core/matching outputs of order n-1 by the same nonzero factor q*c^(q-1) before applying f. If C is the physical four-by-four core sum, the resulting physical value is f(e4(C)+c0*e3(C))=-741619234207/2401, independent of q, by the block product and the verified order-five calculation. For matchings not crossing between core and extra coordinates the same identity has the ordinary permuted core in place of C. The largest such value is -309144007, by #966.

## Exhaustion of arbitrary matchings

Represent the columns assigned to the four core A rows by p in {0,1,2,3,*}^4, with no repetition except of *. Write t for the count of stars and ignore t>q. A star means some extra column. All extra A rows have the same value T, so the actual permutation is completely accounted for. There are 24,96,72,16,1 words at t=0,1,2,3,4 respectively. Put
- Y = the list consisting of every a_i+b_{p_i} for p_i not a star and every T+b_j for a core j missing from p. It has length four, even when t>0.
- H_i=1+(a_i-T)u/c0 for each starred row i; let D=product_i H_i and D_i=product of all H_j except i.

The entire list of scalar sums consists of Y, the t values (c+a_i-T) for the starred rows, and q-t copies of c. The elementary symmetric function of order n-1 deletes exactly one entry. Expanding according to where the omission occurs, then dividing by q*c^(q-1), gives the exact polynomial
```
V_p(u) = ((1-t*u)*product(Y)+c0*e3(Y))*D
         + u*product(Y)*sum_i D_i.
```
No division by the individual eigenvalue sums is involved.

## Strict bounds and reproducible verification

The following checks use rational complex arithmetic. Enumerate all 185 words with t>0 by the rule above. For q=1,2,3 evaluate the displayed expression with the constant T, retaining t<=q. The exact maxima of f(V_p) are respectively
`-4196531205`, `-443398227065/226` and `-782175531731/565`.
For q>=4 use the affine formula for T. The polynomial f(V_p) has degree at most 3t+1 (4,7,10,13). Certify on 0<=u<=1/8 and 1/8<=u<=1/4, both intervals of width **1/8**. Given a power-basis polynomial P, expand P(l+x)=sum_j d_j x^j for the left endpoint l. Its j-th Bernstein coefficient on the interval of width h=1/8 is
```
sum_{k=0}^j binom(j,k)/binom(deg P,k) * h^k * d_k .
```
The maximum over every coefficient of every crossing word is exactly **-346172800** on the first interval, and **-53834692869/113** on the second. The Bernstein basis is nonnegative and sums to one, so all crossing words lie below -309144007. All 24 noncrossing words satisfy that same bound. This separates the normalized actual coefficient by **635526600/2401** for *every* q>=1. Two rational intervals cover the whole infinite range; there is no extrapolation from sampled matrix sizes.

**Reopening/next formal step:** establish the general diagonal-repetition and word-compression identities for the ordinary characteristic coefficient; kernel-check the small Bernstein table with exact integer numerators; then combine with #966's four-core projection. Do not use the general family as if already kernel checked.
