# One-sided bounds for majority with binary equations and ternary circuits

## Target

Take an OR of $w$ terms. A term on $n$ bits accepts if both of the following hold.

1. **Any number** of equations $P_i(x)=0$ hold simultaneously. These are arbitrary polynomials over the two-element field of degree at most $r$.
2. A ternary formula of depth at most $h$ and size at most $s$ outputs zero.

An input to the formula may be any affine form over the three-element field. At a gate one can test *any number* of affine equations on the child values simultaneously and return one fixed field element on success and another on failure. Ordinary unbounded AND, OR, NOT and MOD 3 gates on Boolean values are included. Size counts gates and leaves. There is no charge for the number of equations within a gate. Both sides of the term may read **all** the inputs.

Take $t\ge1$, $b,r\ge0$, and write
$$
 d=(2t)^h,\qquad L=1638400(2^r d)^2.
$$
The [finite hypotheses](Defs.lean) are
$$
 s2^{2b+2}\le 3^t,\qquad (2b+5)\,2L\le n.
$$
If a term $G$ accepts no input of weight below $u$, then
$$
 2^{-n}\#\{x: G(x)=1,\ |x|=u\}\le 2^{-b}.
$$
There is no symmetry condition, no restriction on which points of that layer are accepted, and no prescription above it. If the OR computes majority, ties accepted, then
$$
 (n+1)w\ge 2^b.
$$

For example let $h$ be fixed and $r\le \rho\log_2 n$ for any fixed $0\le\rho<1/2$. Choose $0<\beta<(1-2\rho)/(2h+1)$. For all sufficiently large $n$, if $s\le 2^{\lfloor n^\beta\rfloor}$, then
$$
 w\ \ge\ \frac{2^{\lfloor n^\beta\rfloor}}{n+1}.
$$
Take $b=\lfloor n^\beta\rfloor$ and $t=5b$. Indeed $s2^{2b+2}\le 2^{5b}\le 3^t$ for $b\ge1$, and $(2b+5)\,2L=O_h(n^{2\rho+(2h+1)\beta})=o(n)$. Fixed-depth polynomial-size $\mathsf{AC}^0[3]$ circuits can be unfolded to polynomial-size formulas, retaining the depth. Repeated wires may first be reduced by idempotence or modulo three. The asymptotic illustration here is by argument. The Lean statement uses the explicit finite inequalities.

## Relation to earlier results

The motivating question is majority against composite-modulus circuits, the modulus-six case of [TCS-1056](https://prove2.me/theorems/0243b7c9-cfcc-5197-8d58-c10414226570). The model permits a whole system of simultaneous residue-zero tests modulo six via its binary and ternary projections. It also permits an arbitrary fixed depth of ternary computation on the same input bits. It does **not** allow arbitrary feedback between the two types of gates. In particular the ternary formula does not take the values of the binary polynomials as additional free inputs.

**Closest known bounds.** A system of polynomial equations modulo six is a binary system together with a ternary system. [Chattopadhyay and Wigderson, §3, Theorem 6](https://www.ias.edu/sites/default/files/math/csdm/08-09/achattopadhyay_linear_systems_over_composite_moduli.pdf#page=7) treat such systems of degree $o(\log n)$ against counting modulo a coprime period. They expand the system into characters and apply the [classical exponential sum bound](https://eccc.weizmann.ac.il/report/2006/107/) $\exp(-\beta^d n)$, their Theorem 4. Their main theorem allows generalized linear equations. In all of these each prime component has degree $O(\log n)$. Over a single prime, majority needs exponential size at every fixed depth by Razborov and Smolensky.

**What is new here.** In (1) below the ternary component may have degree as large as a power of $n$, together with binary degree up to $\rho\log_2 n$ for $\rho<1/2$. A ternary formula of fixed depth needs this range after approximation. The input is the bound of [ModularCorrelation](../ModularCorrelation/README.md) for polynomials over the three-element field against period five. Period two cannot be used, since a parity character is itself a binary polynomial and becomes trivial at the first binary difference. The interpolation of [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola](https://arxiv.org/pdf/2609.28839#page=4) for XORs of versatile functions covers period two, and the [bounds of Hosseini and Viola](https://arxiv.org/pdf/2612.35411#page=2) cover binary polynomials. Neither applies to the ternary side at period five.

## 1. Mixed exponential sums

All expectations are uniform. Let $\omega^5=1$ with $\omega\ne 1$. For a binary polynomial $P$ of degree at most $r$ and a system $\mathcal Q$ of ternary equations of degree at most $d$, put
$$
 F(x)=(-1)^{P(x)}1_{\{\mathcal Q(x)=0\}}.
$$
The [mixed estimate](Estimate.lean) is
$$
 \left|\mathbb E F(x)\omega^{|x|}\right|\le16(1-1/L)^n.                 \tag{1}
$$

For $r=0$ the binary factor is constant. A random linear combination of the ternary equations vanishes with probability one on their common zeros and $1/3$ elsewhere. Thus the system indicator is $3/2$ times the averaged zero test minus $1/2$. Use the [field bound](../ModularCorrelation/Main.lean) on each zero test and on the constant. With $D=51200d^2$, this gives $8(31/32)^{\lfloor n/D\rfloor}$. Since $(1-1/(32D))^D\ge31/32$, discarding the integer part costs a factor at most two.

For the step, square the left side and write two independent points as $x,x\oplus y$. At fixed $y$, take the conjugate of the second copy. On the support of $y$ this replaces the character by the one for $\omega^2$ up to a constant of modulus one. This root is still nontrivial since five is odd. Fix all bits outside that support. The binary polynomial becomes $P(x)+P(x\oplus y)$ of degree at most $r-1$. The ternary system is doubled, with the same degree since complementation of an input bit is affine. Apply induction on the $|y|$ free bits. If its decay factor is $1-c$, the average over $y$ gives $(1-c/2)^n$. Taking square roots costs at most the change to $(1-c/4)^n$.

Averaging the signs of all linear combinations of the binary equations gives the indicator of their simultaneous vanishing. Thus the same estimate holds with the binary sign replaced by the indicator of any simultaneous system of binary equations of degree at most $r$.

The estimate (1) is `mixed_sum`. A ternary phase is a combination of three zero tests. For $\zeta^3=1$ and a single ternary polynomial $Q$ of degree at most $d$ this gives `phase_sum`,
$$
 \left|\mathbb E(-1)^{P(x)}\zeta^{Q(x)}\omega^{|x|}\right|\le48(1-1/L)^n .
$$
By the Chinese remainder theorem the left side is the exponential sum of a polynomial modulo six against period five, with the degrees of its two components separated.

## 2. A pair on the boundary

The [early review of #1015](https://github.com/tomato414941/truth-mines/pull/1015) suggested intersecting with a complemented and permuted copy at the middle layer. Using the exact difference set of two independent inputs instead works at every layer, with no tail estimate and only one period.

For a term $G$ with no acceptance below weight $u$, put $\delta=\Pr[G(x)=1,\ |x|=u]$. Then
$$
 \delta^2\omega^u
  = \mathbb E_{x,z}\,1_{\{|x|+|z|=2u\}}G(x)G(z)\omega^{|x|}.           \tag{2}
$$
Indeed any contributing pair has both weights equal to $u$.

First bound the right hand side with $G$ replaced by the indicator of any exact system of binary and ternary equations as in (1), **whether or not it has false positives**. Change variables to $x,y=x\oplus z$. Conditional on $y$ and the common outside assignment $B$, the total weight is $|y|+2|B|$. Thus its indicator is constant as the bits on the support of $y$ vary. The two copies of each field system still have the same degree bound on those free bits, since $z$ complements them. By (1) the conditional absolute value is at most $16(1-1/L)^{|y|}$. Averaging over $y$ gives $16(1-1/(2L))^n\le 2^{-2b-1}$. The last inequality uses $(1-1/(2L))^{2L}\le 1/2$ and the room assumption.

## 3. Approximating a formula

At a ternary gate, form the affine equations on the **already approximated** child values. Choose one linear combination of the equations that detects at least two thirds of the inputs on which the vector of values is nonzero. Such a row exists by averaging. Repeat on the inputs still undetected, using $t$ rows in all. Each zero test is $1-v^2$ in the ternary field. Take the product of the tests and interpolate affinely between the two output values. The degree increases by a factor of at most $2t$. The new fraction of mistakes is at most $3^{-t}$ plus the sum of child error fractions. This constructs a [deterministic polynomial](Formula.lean) of degree at most $d$ with disagreement probability at most $s3^{-t}\le2^{-2b-2}$.

Replacing $G$ by the resulting exact system in (2) changes the expectation by at most $2s3^{-t}$ by the union bound on the two inputs. Thus $\delta^2\le 2^{-2b-1}+2^{-2b-1}=2^{-2b}$. For a cover of majority, sum over the terms at the first winning weight and use $\binom{n}{\lceil n/2\rceil}\ge2^n/(n+1)$.

## Lean guide

[Defs.lean](Defs.lean) defines the model: ternary formulas `Three`, terms `Mixed`, covers of majority `Covers` and the hypotheses `Regime`. [Main.lean](Main.lean) states `mixed_sum`, `phase_sum`, the single-term bound `boundary` and the cover bound `mixed_majority`. None of them has a hypothesis beyond the explicit inequalities.

`TernaryBound` in Defs.lean is the statement of `ModularCorrelation.modular_correlation` at the three-element field. The files before Main.lean take it as an argument, and `ternary_bound` in Main.lean proves it.

- [Estimate.lean](Estimate.lean) proves (1) by induction on the binary degree, with [Base.lean](Base.lean) for degree zero and [Phase.lean](Phase.lean), [Restrict.lean](Restrict.lean), [Difference.lean](Difference.lean), [Degree.lean](Degree.lean) for the step.
- [Pair.lean](Pair.lean), [Boundary.lean](Boundary.lean) and [Decay.lean](Decay.lean) carry out the pair argument at the boundary layer.
- [Shrink.lean](Shrink.lean) and [Formula.lean](Formula.lean) approximate a ternary formula by one polynomial. [Combine.lean](Combine.lean) puts the parts together.
