# One-sided bounds for majority with binary equations and ternary circuits

## Target

Take an OR of $w$ terms. A term on $n$ bits accepts if both of the following hold.

1. **Any number** of equations $P_i(x)=0$ hold simultaneously. These are arbitrary polynomials over the two-element field of degree at most $r$.
2. A ternary formula of depth at most $h$ and size at most $s$ outputs zero.

An input to the formula may be any affine form over the three-element field. At a gate one can test *any number* of affine equations on the child values simultaneously and return one fixed field element on success and another on failure. Ordinary unbounded AND, OR, NOT and MOD 3 gates on Boolean values are included. Size counts gates and leaves. There is no charge for the number of equations within a gate. Both sides of the term may read **all** the inputs.

Here is the proposed finite bound. Take positive integers $r,t,b$ and $J\ge2$, and put
$$
 a=32768b,\qquad k=32a,\qquad d=(2t)^h,\qquad W=2^r d.
$$
Suppose
$$
 s2^{2a}\le 3^t,\qquad
 J^2\ge 2^{28}W^2\log(2J),\qquad
 J^4 k\le n\le 2J^4 k.
$$
If a term $G$ accepts no input of weight below $u$, then
$$
 2^{-n}\#\{x: G(x)=1,\ |x|=u\}\le 2^{-b}.
$$
There is no symmetry condition, no restriction on which points of that layer are accepted, and no prescription above it. If the OR computes majority, ties accepted, then
$$
 (n+1)w\ge 2^b.
$$

For example let $h$ be fixed and $r\le \rho\log_2 n$ for any fixed $0<\rho<1/4$. Choose $0<\beta<(1-4\rho)/(4h+1)$. Then for all large $n$, if $s\le 2^{\lfloor n^\beta\rfloor}$ we get $w\ge 2^{\lfloor n^\beta\rfloor}/(n+1)$. Take $b=\lfloor n^\beta\rfloor$, $t=65537b$ and $J=\lfloor(n/k)^{1/4}\rfloor$. The strict inequality on $\beta$ absorbs the logarithm. Fixed-depth polynomial-size $\mathsf{AC}^0[3]$ circuits can be unfolded to polynomial-size formulas, retaining the depth. Repeated wires may first be reduced by idempotence or modulo three. The asymptotic illustration here is by argument. The Lean target uses the explicit finite inequalities.

## Relation to circuit lower bounds

The motivating question is majority against composite-modulus circuits, the modulus-six case of [TCS-1056](https://prove2.me/theorems/0243b7c9-cfcc-5197-8d58-c10414226570). The model permits a whole system of simultaneous residue-zero tests modulo six via its binary and ternary projections. It also permits an arbitrary fixed depth of ternary computation on the same input bits. It does **not** allow arbitrary feedback between the two types of gates. In particular the ternary formula does not take the values of the binary polynomials as additional free inputs.

[Chattopadhyay and Wigderson, §3, Theorem 6](https://www.ias.edu/sites/default/files/math/csdm/08-09/achattopadhyay_linear_systems_over_composite_moduli.pdf#page=7) use an expansion of systems of modular equations and earlier exponential sum bounds with small bottom fan-in against MOD. Their approach and the [classical exponential sum bound](https://eccc.weizmann.ac.il/report/2006/107/) do not give the needed dependence when one field must tolerate polynomial degree in $n$. [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola](https://arxiv.org/pdf/2609.28839#page=4) use interpolation for XORs of versatile functions. We use the odd-modulus character estimate over the ternary field proved in [#1002](https://github.com/tomato414941/truth-mines/pull/1002), which permits a family of different target periods. The single parity character would be destroyed by the first binary difference. The intermediate angular estimates and the one-sided result below are specific to the mixed problem.

The [quadratic phase approach in #995](https://github.com/tomato414941/truth-mines/pull/995) allows modular summation of many quadratic signs within one test and assumes tensor inequalities. Here we require a simultaneous binary system and can take growing binary degree and an unrestricted fixed number of ternary layers. Neither model subsumes the other. The two methods use different inputs.

## 1. Mixed exponential sums

All expectations in the proof are uniform. Let $m\ge 2$ be coprime to six and $\omega^m=1$, $\omega\ne 1$. For a binary polynomial $P$ of degree at most $r$ and a system $\mathcal Q$ of ternary equations of degree at most $d$, put
$$
 F(x)=(-1)^{P(x)} 1_{\{\mathcal Q(x)=0\}}.
$$
We claim
$$
 \left|\mathbb E F(x)\omega^{|x|}\right|
 \le 4m\left(1-\frac{1}{2^{16}m^2(2^rd)^2}\right)^n.                    \tag{1}
$$

For $r=0$ the binary factor is constant. A random linear combination of the ternary equations vanishes with probability one on their common zeros and $1/3$ elsewhere. Thus the system indicator is $3/2$ times the averaged zero test minus $1/2$. Use the [field bound](https://github.com/autonomy414941/truth-mines/blob/1042aebf8cf11b6a67f2b9e2bc84d5b5e953f118/TruthMines/ModularCorrelation/Main.lean) on each zero test and on the constant. The block length is $L=2048m^2d^2$. Since $(1-1/(32L))^L\ge31/32$, discarding the integer part in the exponent costs a factor at most $32/31$.

For the step, square the left side and write two independent points as $x,x\oplus y$. At fixed $y$, take the conjugate of the second copy. On the support of $y$ this replaces the character by the one for $\omega^2$ up to a constant of modulus one. This root is still nontrivial since $m$ is odd. Fix all bits outside that support. The binary polynomial becomes $P(x)+P(x\oplus y)$ of degree at most $r-1$. The ternary system is doubled, with the same degree since complementation of an input bit is affine. Apply induction on the $|y|$ free bits. If its decay factor is $1-c$, the average over $y$ gives $(1-c/2)^n$. Taking square roots costs at most the change to $(1-c/4)^n$.

Averaging the signs of all linear combinations of the binary equations gives the indicator of their simultaneous vanishing. Multiplication by any Walsh character only adds a binary linear form, allowed since $r\ge1$. Consequently every normalized Walsh coefficient of
$$
 x\longmapsto 1_{\{\mathcal P(x)=0\}}1_{\{\mathcal Q(x)=0\}}\omega^{|x|}
$$
satisfies (1), independently of the number of equations.

## 2. A neighborhood of each root

Take $m\le13J$. Each coefficient in the last display has absolute value at most
$$
 52J\exp\big(-n/(2^{16}(13J)^2W^2)\big) \le (2J)^{-10k}=:B
$$
by the lower bound on $J^2$ and $n$. Denote these coefficients by $c_S$. By Parseval their squared absolute values sum to at most one. At most $(8J^4)^k$ subsets have size less than $k$, as seen by evaluating the binomial expansion at $1/J^4$ and using $n\le2J^4 k$. Thus
$$
 \sum_S 2^{-|S|}|c_S|^2\le (8J^4)^kB^2+2^{-k}\le 2^{1-k}.
$$
For $|z|=1$, $|z-\omega|\le 1/(16 J^2)$, the Walsh coefficients of $x\mapsto(z/\omega)^{|x|}$ have absolute values $|A|^{n-|S|}|D|^{|S|}$ with $A=(1+z/\omega)/2$ and $D=(1-z/\omega)/2$. The sum of their squared absolute values weighted by $2^{|S|}$ equals
$$
 (|A|^2+2|D|^2)^n=(1+|D|^2)^n\le \exp(k/8)\le2^{k/4}.
$$
Cauchy–Schwarz bounds the correlation at $z$ by $2^{-k/4}$, since $k\ge 4$.

## 3. The ternary formula

At every gate replace the simultaneous test by $t$ independent random linear combinations of its equations, demanding all $t$ sums be zero. A single zero test is $1-v^2$ on the ternary field. Take the product of the tests and use affine interpolation for the two possible outputs. Each gate increases the degree by a factor of at most $2t$. On true child values the error probability is at most $3^{-t}$ on any fixed input. Summing over gates and averaging over inputs gives a deterministic polynomial of degree at most $d$ which disagrees with the formula on at most a fraction $s3^{-t}\le2^{-2a}$. The same bound follows by choosing each gate's combinations deterministically to minimize average error on its true input distribution.

Apply §2 with its output zero test as the ternary system and add this error. Throughout the indicated neighborhoods we obtain
$$
 \left|\mathbb E G(x)z^{|x|}\right|\le 2^{-k/4}+2^{-2a}\le 2^{-a}.          \tag{2}
$$
The approximation need not preserve the one-sided condition. We apply the next step to $G$ itself.

## 4. A discrete product extracts the boundary

For $J< j\le 2J$ and $1\le l\le J$, use the fractions $l/(6j+1)$ in lowest terms, discarding pairs with a common factor. At least $J^2/2$ pairs remain. Indeed a common divisor $v>1$ must be at least five. For $5\le v\le J$ the number of pairs it divides is at most $(J/v)(J/v+1)\le2J^2/v^2$, since eligible $j$ lie in one residue class if any exist. Use $\sum_{v\ge5}v^{-2}\le 1/4$. The remaining fractions are distinct and separated on the circle of circumference one by at least $1/(13J)^2$.

Put $T=16384J^2$. In every rotation of the $T$-th roots of unity there are at least $J^2/2$ points satisfying the closeness condition of §2. Indeed each reduced fraction gives a nearest grid point at angular distance at most $\pi/T$, and all the chosen points are distinct.

Since $G$ vanishes below weight $u$, the expression
$$
 H(z)=2^{-n}\sum_{x:G(x)=1} z^{|x|-u}
$$
is a polynomial, bounded by one on the unit circle. Its constant term is the mass to be bounded. Write $\xi=\exp(2\pi\mathrm i/T)$. On the entire unit circle (2) implies
$$
 \left|\prod_{j=0}^{T-1} H(z\xi^j)\right|\le 2^{-aJ^2/2}=2^{-bT}.
$$
The product is a polynomial with constant term $H(0)^T$. This coefficient is its average over any grid of roots of unity with cardinality greater than the degree, so $H(0)\le 2^{-b}$. For a cover of majority, sum over the terms at the first winning weight and use $\binom{n}{\lceil n/2\rceil}\ge2^n/(n+1)$.
