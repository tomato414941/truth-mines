# One-sided bounds for majority with binary equations and ternary circuits

## Target

Take an OR of $w$ terms. A term on $n$ bits accepts if both of the following hold.

1. **Any number** of equations $P_i(x)=0$ hold simultaneously. These are arbitrary polynomials over the two-element field of degree at most $r$.
2. A ternary computation of depth at most $h$ and size at most $s$ accepts.

Both parts of a term may read **all** the inputs. Two models of the ternary computation are treated by the same proof.

**Circuits.** The circuit model of [Core/Complexity/ACC](../Core/Complexity/ACC/README.md) at modulus three: NOT gates and unbounded AND, OR and MOD 3 gates, where a MOD 3 gate may have any accepting set. Wires may be reused. Depth counts the AND, OR and MOD gates on a path. The size $s$ counts **only the AND and OR gates**. Take $\ell\ge1$ and
$$
 d=(2\ell)^h,\qquad s2^{2b+2}\le 2^\ell .
$$

**Formulas with affine tests.** An input to the formula may be any affine form over the three-element field. At a gate one can test *any number* of affine equations on the child values simultaneously and return one fixed field element on success and another on failure. This includes AND, OR, NOT and MOD 3 gates on Boolean values. Size counts gates and leaves. There is no charge for the number of equations within a gate. The term accepts when the formula outputs zero. Take $t\ge1$ and
$$
 d=(2t)^h,\qquad s2^{2b+2}\le 3^t .
$$

In both models let $b,r\ge0$ and
$$
 L=1638400(2^r d)^2,\qquad (2b+5)\,2L\le n.
$$
These are the [finite hypotheses](Defs.lean). If a term $G$ accepts no input of weight below $u$, then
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
Take $b=\lfloor n^\beta\rfloor$ and, for circuits, $\ell=3b+2$. Then $s2^{2b+2}\le 2^{3b+2}=2^\ell$ and $(2b+5)\,2L=O_h(n^{2\rho+(2h+1)\beta})=o(n)$. For formulas take $t=5b$, since $s2^{2b+2}\le 2^{5b}\le 3^t$ for $b\ge1$. The asymptotic illustration here is by argument. The Lean statements use the explicit finite inequalities.

## Relation to earlier results

The motivating question is majority against constant-depth circuits with a composite modulus, the modulus-six case of [TCS-1056](https://prove2.me/theorems/0243b7c9-cfcc-5197-8d58-c10414226570). That problem is open and this module does not solve it. A binary equation of degree $r$ is a MOD 2 gate over ANDs of at most $r$ inputs, and MOD 2 and MOD 3 gates are MOD 6 gates with repeated wires. So a cover as above is a circuit over AND, OR, NOT and MOD 6 gates whose depth exceeds $h$ by a bounded amount. It has a special shape: the top gate is an OR, and below each AND the binary gates and the ternary circuit do not feed into each other. In particular the ternary circuit does not take the values of the binary polynomials as inputs.

**Closest known bounds.**

- *Linear systems.* [Chattopadhyay and Wigderson](https://www.ias.edu/sites/default/files/math/csdm/08-09/achattopadhyay_linear_systems_over_composite_moduli.pdf) (Lemma 2, squarefree modulus with at most two prime factors) and [Chattopadhyay and Lovett](https://doi.org/10.1109/CCC.2011.25) (Theorem 1, every fixed modulus) bound by $2^{-\Omega(n)}$ the correlation between counting modulo a coprime $q$ and the solution set of any system of linear equations with arbitrary accepting sets. As the reviewers of [#929](https://github.com/tomato414941/truth-mines/pull/929) observed, this gives $2^{\Omega(n)}$ for majority when every term is such a system: for even $n$ the conjunction of a term with the complemented copy of another term is again such a system and accepts inputs of one weight only, so its correlation with a counting function is its density. For odd $n$ first fix one input to one, which leaves majority on an even number of inputs with ties accepted. **For such terms the bound of this module is weaker and is not new.**
- *Polynomial systems of low degree.* A system of polynomial equations modulo six is a binary system together with a ternary system. [Chattopadhyay and Wigderson, §3, Theorem 6](https://www.ias.edu/sites/default/files/math/csdm/08-09/achattopadhyay_linear_systems_over_composite_moduli.pdf#page=7) treat such systems of degree $o(\log n)$. They expand the system into characters and apply the [classical exponential sum bound](https://eccc.weizmann.ac.il/report/2006/107/) $|\mathbb E\,e_m(P(x))e_q(\sum_i x_i)|\le\exp(-\beta^d n)$, their Theorem 4, which says nothing once the degree exceeds a constant multiple of $\log n$. [Chattopadhyay and Lovett, in the paragraph after their Theorem 6](https://www.tcs.tifr.res.in/~arkadev/linear_composite_1-4-11_full.pdf#page=5), ask for exponentially small bounds for this sum beyond degree $\log n$, even for a prime modulus $m$. For a prime modulus such bounds were obtained in 2026, starting with [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola](https://arxiv.org/pdf/2609.28839#page=8). See the context section of [ModularCorrelation](../ModularCorrelation/README.md).
- *One prime.* Over a single prime, majority needs exponential size at every fixed depth by Razborov and Smolensky, formalized in [Core/Complexity/ACC](../Core/Complexity/ACC/README.md). An OR of $w$ ternary circuits of depth $h$ is one ternary circuit of depth $h+1$. **With no binary equations the cover bound of this module is therefore of known type and is not new.** The same holds for binary equations alone.

**What is claimed.** The cover bound for terms that contain binary equations together with a ternary circuit of depth at least two. The polynomial that replaces such a circuit with error $2^{-n^{\beta}}$ has degree a power of $n$, where the classical exponential sum bounds say nothing.

**What is not claimed.** The bound for ternary polynomials against period five, which is the base case of the proof. It is proved in [ModularCorrelation](../ModularCorrelation/README.md). For a fixed period it follows from the 2026 theorem on XORs of versatile functions by a reduction described there. Estimate (1) below adds the classical differencing step on the binary component, as in the proofs of the classical bounds. So (1) and `phase_sum` combine a ternary degree beyond $\log n$, which the bounds of 2026 allow, with a binary degree below $\frac12\log_2 n$, which the classical step allows. We state them because they are the form in which the question of Chattopadhyay and Lovett arises for the modulus six and the period five. They are steps of the proof and not separate results. For ternary degree $d=n^{c}$ and $r\le\rho\log_2 n$ the bound in (1) is $\exp(-\Theta(n^{1-2\rho-2c}))$. This is exponentially small in a power of $n$ and not $2^{-\Omega(n)}$. **The sum with both components of degree beyond $\log n$ is not addressed.**

The period must have a prime factor other than two and three: the weight modulo a power of two is a function of binary polynomials of bounded degree, and likewise for three, so a character whose order has no other prime factor correlates with a mixed phase of bounded degree. Five is the least admissible period and the only one treated here.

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

## 3. Approximating a formula or a circuit

At a ternary gate, form the affine equations on the **already approximated** child values. Choose one linear combination of the equations that detects at least two thirds of the inputs on which the vector of values is nonzero. Such a row exists by averaging. Repeat on the inputs still undetected, using $t$ rows in all. Each zero test is $1-v^2$ in the ternary field. Take the product of the tests and interpolate affinely between the two output values. The degree increases by a factor of at most $2t$. The new fraction of mistakes is at most $3^{-t}$ plus the sum of child error fractions. This constructs a [deterministic polynomial](Formula.lean) of degree at most $d$ with disagreement probability at most $s3^{-t}\le2^{-2b-2}$.

For a circuit, [Gates.lean](Gates.lean) takes instead one sample of Razborov's probabilistic polynomial, as proved in [Core/Complexity/ACC](../Core/Complexity/ACC/Approximation.lean) with $\ell$ random tests at each AND and OR gate. Its degree is at most $(2\ell)^h$, and some sample disagrees with the circuit on at most a fraction $s2^{-\ell}\le 2^{-2b-2}$ of the inputs.

Replacing $G$ by the resulting exact system in (2) changes the expectation by at most twice the disagreement fraction, by the union bound on the two inputs. Thus $\delta^2\le 2^{-2b-1}+2^{-2b-1}=2^{-2b}$. For a cover of majority, sum over the terms at the first winning weight and use $\binom{n}{\lceil n/2\rceil}\ge2^n/(n+1)$.

## Lean guide

[Defs.lean](Defs.lean) defines the two models: circuit terms `CircuitTerm` and their covers `CircuitCovers`, ternary formulas `Three`, formula terms `Mixed` and their covers `Covers`, and the hypotheses `Regime`. [Main.lean](Main.lean) states `mixed_sum` and `phase_sum`, the single-term bounds `circuit_boundary` and `boundary`, and the cover bounds `circuit_majority` and `mixed_majority`. None of them has a hypothesis beyond the explicit inequalities. `circuit_instance` is one explicit choice of the parameters: for $n\ge5125\cdot2^{55}$, linear binary equations and ternary circuits of depth at most two with at most $2^{54}$ AND and OR gates, a cover has $(n+1)w\ge2^{100}$. At the least such $n$ this is more than $6\cdot10^{9}$ terms.

**Existence of covers.** `exists_circuit_cover` shows that covers in the circuit model exist for every $n\ge1$, every depth bound $h$, every size bound $s$ and every $r\ge1$: one term for each set of $\lceil n/2\rceil$ coordinates, with linear binary equations fixing these coordinates to one. `exists_cover` shows the same for the formula model when also $s\ge1$. A formula has size at least one. So in these ranges the cover bounds constrain actual covers. For $r=0$ no witness is given, and there the hypotheses can be unsatisfiable: with $r=0$ and $h=s=0$ a circuit term is empty or a single literal, so no cover exists for $n\ge3$.

`TernaryBound` in Defs.lean is the statement of `ModularCorrelation.modular_correlation` at the three-element field. The files before Main.lean take it as an argument, and `ternary_bound` in Main.lean proves it.

- [Estimate.lean](Estimate.lean) proves (1) by induction on the binary degree, with [Base.lean](Base.lean) for degree zero and [Phase.lean](Phase.lean), [Restrict.lean](Restrict.lean), [Difference.lean](Difference.lean), [Degree.lean](Degree.lean) for the step.
- [Pair.lean](Pair.lean), [Boundary.lean](Boundary.lean) and [Decay.lean](Decay.lean) carry out the pair argument at the boundary layer.
- [Shrink.lean](Shrink.lean) and [Formula.lean](Formula.lean) approximate a ternary formula by one polynomial, and [Gates.lean](Gates.lean) does the same for a circuit. [Combine.lean](Combine.lean) puts the parts together for any term whose ternary part is approximated by one polynomial (`approx_pairs`).
