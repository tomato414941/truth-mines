# Switching copies in modular circuits with arbitrary accepting sets

## Question and scope

A depth-two modular circuit adds the outputs of its bottom gates and accepts when the sum modulo $M$ lies in a set $A$. A bottom gate accepts when an integer combination of the input bits modulo $m$ lies in a set of its own. There are two kinds of target. The first is a nonconstant test $R(|x|\bmod q)$ of the Hamming weight, with $q$ coprime to $Mm$. The second is an arbitrary symmetric function $g(|x|)$, for example a threshold.

**What was known.** For a prime power $M$ exponential lower bounds are classical. They are due to Krause and Pudlák (Theoretical Computer Science 174, 1997) for gates that test one residue and, for arbitrary accepting sets, to Grolmusz and Tardos (SIAM Journal on Computing 29, 2000, [author's copy](https://www.renyi.hu/~tardos/vince.pdf)). Our sources are the introduction and Theorem 4 of Grolmusz and Tardos, whose circuits have several layers of gates modulo $p^k$ over one layer of gates modulo $m$, and the [account of prior work in Tomar, Hexagon 2612.00225v6, p. 37](https://hexagonmath.org/pdf/2612.00225v6#page=37). That account also says that Krause and Pudlák list a top modulus with two prime factors as open. [Theorem 3.40, p. 34](https://hexagonmath.org/pdf/2612.00225v6#page=34) of the same preprint, of December 2026, treats every $M$ and $m$ when $A$ is one residue or the complement of one. [Remark 3.4, p. 14](https://hexagonmath.org/pdf/2612.00225v6#page=14) goes further for $M=6$. It covers every $A$ when $m=2$, and every $A$ **except** the six cyclic intervals $\{a,a+1,a+2\}$ when $m=3$. The [closing section, p. 149](https://hexagonmath.org/pdf/2612.00225v6#page=149) states that "these intervals, the other bottom moduli and the other composite $m$ remain open". In that sentence $m$ is the top modulus. The [author's paper page](https://www.mefyi.com/papers/inner-product-kronecker-lower-bounds/) holds the newest version. On 22 December 2026 it had the same sentence.

**What is proved here.** We remove the condition on the accepting sets when the bottom modulus is a power of a prime $p$ and the top modulus is $p^ar^b$ for one further prime $r$. Every gate has its own arbitrary accepting set. This settles the six intervals. For top modulus six it covers every bottom modulus that is a power of two or of three.

**Symmetric targets: what was known.** For a prime power at the top the symmetric functions with small circuits are known. Theorem 4 of Grolmusz and Tardos says that a circuit of type $((\mathrm{MOD}^B_{p^k})^\ell,\mathrm{MOD}^A_m)$ which computes a symmetric function other than a test of the weight modulo $p^jm$ has size exponential in $p^j$. They add: "As a special case we get that the size S of an n-variable circuit of type ((MOD^B_{p^k})^ℓ, MOD^A_m) with p prime computing any of the nontrivial threshold functions (including AND and OR) or the MOD_r^{0} function (where r does not divide mp^j for any j) is exponential in n." Straubing and Thérien (A note on MOD_p-MOD_m circuits, Theory of Computing Systems 39, 2006, [author's copy](http://cs.bc.edu/straubin/papers/modpmodm.pdf), Theorem 5) give another proof: the function has period $mp^t$ for some $t$ with $mp^t\le n$, or the size is at least $c^n$. For a composite top the introduction of Grolmusz and Tardos recalls the bounds of Krause and Waack and of Caussinus for the top gate that tests whether the sum is nonzero, and continues: "Unfortunately, results [10], [4] do not generalize for the more general MOD_m^A gates at the top." Idziak, Kawałek and Krzaczkowski ([Complexity of Modular Circuits](https://arxiv.org/abs/2106.02947), LICS 2022, introduction of the arXiv version) describe the bound of Caussinus: "Indeed in [6] Caussinus shows the very same lower bound 2^{Ω(n)} for AND if on the second level only the set A = {1, . . . , m − 1} is allowed." The second level is the top gate. We have not read the note of Caussinus itself.

**Symmetric targets: what is proved here.** We prove the analogue of Theorem 4 of Grolmusz and Tardos, and of Theorem 5 of Straubing and Thérien, for the top modulus $p^ar^b$ over the bottom modulus $p^c$, with the most general gates. Let such a circuit with $s$ bottom gates compute $g(|x|)$ on $n$ bits. If $g(d)\ne g(d+p^{a+2c}r^k)$ for one weight $d\le n-tp^cr^k$, then $s$ is exponential in $r^k$. This is (4) below. The constants $t$ and $B$ depend on the moduli only and are defined in the next section. So for every $k$ with $r^k\ge Bp^c\ln(1+sp^c)$ we have $g(d)=g(d+p^{a+2c}r^k)$ for all weights $d\le n-tp^cr^k$. The statement is about this range of weights only. In particular every nontrivial threshold needs $2^{\Omega(n)}$ gates, from OR through majority to AND.

**Where the proof comes from.** The proof has two parts, and only their combination is new. The first is the switching record of §1 to §3 below, which this package introduced for the tests of the weight. It puts the target in the span of few characters although the top modulus is composite, and it works for every function of the weight. The second is the Fourier argument of Straubing and Thérien (Sections 4 and 5 of their note). They evaluate the transform of a symmetric function at the balanced frequency vectors, in which every residue occurs equally often. By the identity $\prod_j(1+\omega^{-j}y)=1\pm y^m$ the value is a binomial sum, which in characteristic $p$ is $\bar f(0)\pm\bar f(mp^k)$ (their Lemma 4). For odd $m$ they twist by the sign $(-1)^{|x|}$. Then they count that one character meets few balanced vectors. Section 4 below runs the same computation on those balanced vectors that are made of blocks, so that the count is exact.

**Which cases are new.** Three reductions limit what is new. They are not formalized.

First, every threshold restricts to AND or OR. Fix $n-\theta$ inputs to zero, and the threshold $\theta$ becomes AND on $\theta$ bits. Fix $\theta-1$ inputs to one, and it becomes OR on $n-\theta+1$ bits. Complementing inputs and output exchanges AND and OR. All of this keeps the circuit in the class with the same number of gates. So every threshold on $n$ bits, majority included, needs at least as many gates as AND on $\lceil(n+1)/2\rceil$ bits, and the statement for thresholds here says no more than the statement for AND, up to this factor two.

Second, for AND the accepting set of the top gate is not a real generality. A circuit for AND accepts the all-ones input only, so its accepting set can be replaced by the one residue of the top sum at that input. After adding a constant, the top gate tests whether the sum vanishes. By the first reduction the same holds for every threshold. Arbitrary accepting sets matter for the period statement (4), where the target is a general symmetric function, as they did for the tests of the weight.

Third, the moduli. For $a=0$ the top modulus is a prime power, and this is the case of Grolmusz and Tardos. For $p^a=p^c=2$, which includes top modulus six over bottom modulus two, the bounds for thresholds also follow from their theorem. There a gate adds one of two numbers according to an affine form over the field with two elements, so the top sum modulo two is such a form $\lambda$. Let $S$ be the set of inputs that occur in $\lambda$. Either fix the inputs in $S$, or identify them in pairs and fix all other inputs. Then $\lambda$ is constant and the circuit is one with top modulus $r^b$. For suitable fixed values it computes a nontrivial threshold of at least $(n-1)/3$ free bits. For AND and bottom modulus two a similar restriction to an affine subspace works when $a=2$, since a quadratic form over that field vanishes on a subspace of about half the dimension. These restrictions rest on the top sum modulo two being an affine form, and on gates modulo two admitting the substitution of such forms for inputs. We know no reduction of this kind once $p^c\ge3$. Subject to the document discussed below, these are the new cases. There the substitutions that keep the gates in the class fix, identify or complement inputs. For bottom modulus three the top sum modulo three is a quadratic polynomial over the field with three elements. By the identity in the paragraph on accepting sets below it can be any such polynomial, at a cost of three gates per pair of inputs.

Four statements from the literature place this.

- Idziak, Kawałek and Krzaczkowski ([Complexity of Modular Circuits](https://arxiv.org/abs/2106.02947), LICS 2022, Proposition 3.1 of the arXiv version) compute AND by circuits of depth two with gates modulo $m$ in size $2^{O(\sqrt[\omega]{n}\log n)}$, where $\omega$ is the number of primes dividing $m$. For $m=6$ this is $2^{O(\sqrt n\log n)}$. Their top gate is $\mathrm{MOD}_m^{\{0\}}$ and their bottom gates have the prime moduli dividing $m$. They write: "From the papers [2, 19] we know that for p being a prime, CC[m;p^k]-circuits expressing AND need at least 2^{Ω(n)} gates. But the general case of CC_2[m] has been opened." In their notation the modulus at the inputs comes first. Their closing section adds: "This difference in locations of primes on different levels is even more striking for CC_2[p; m] and CC_2[m; p], whenever m has r ⩾ 2 prime divisors except p. In the first case we can actually argue, as in the proof of Proposition 3.1, to get the upper bound 2^{n^{1/r} log n} for γ_{h,m}, while [2, 19] give 2^{Ω(n)} lower bound in case of CC_2[m; p]." Here $\gamma_{h,m}(n)$ is the least size of a circuit for AND on $n$ bits. So over a prime bottom modulus $p$ the size of AND depends on the number of primes other than $p$ that divide the top modulus. With two or more of them it is subexponential, by that remark. With exactly one it is $2^{\Omega(n)}$. This was known when $p$ does not divide the top modulus. The theorem here adds the top moduli $p^ar^b$ with $a\ge1$. In particular the construction for $m=6$ must mix the two primes at the bottom. If all bottom gates read their sum modulo two, or all read it modulo three, then AND needs $2^{\Omega(n)}$ gates under every top table modulo six.
- [Kawałek and Weiß, Section 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/html/LIPIcs.STACS.2025.58/LIPIcs.STACS.2025.58.html) consider circuits $\mathrm{MOD}_{m'}\circ\mathrm{MOD}_m\circ\mathrm{AND}_d$ and write that the only ones "for which subexponential constructions of AND_n are not known are either the ones described by CDH (i.e., m, m′ prime) or such circuits with m = p^α, m′ = p^α q^β, where p^α, q^β are powers of different primes". The second family, without the layer of AND gates, is contained in the family treated here.
- Pago ([Optimal Lower Bounds for Symmetric Modular Circuits](https://arxiv.org/abs/2604.04760), ICALP 2026) writes: "As of today, only slightly superlinear lower bounds are known, and only for the number of wires, not gates [7], both for general CC_h[m]-circuits as well as for the most restricted open case CC_2[6]." The circuits here with top modulus six are those circuits of that class whose bottom gates all read their sum modulo two, or all modulo three.
- Whether majority has circuits of polynomial size and constant depth with AND, OR, NOT and gates modulo six is open ([TCS-1056](https://vaclavrozhon.github.io/TCS500/index.html#TCS-1056)). The bound here answers it for these circuits of depth two only.

**What stays open.** The method needs the bottom modulus to be a power of a prime $p$, and the top modulus to have at most one prime factor other than $p$. For the tests of the weight it does not reach six over five, six over six, a top modulus with three prime factors, or any greater depth. For AND the condition on the top modulus cannot be dropped, by the remark of Idziak, Kawałek and Krzaczkowski quoted above. Bottom gates with a composite modulus, as in six over six, stay open for every target. For symmetric targets the exponent $a+2c$ of $p$ in the period is not claimed to be best possible, and the weights above $n-tp^cr^k$ are reached only after complementing the inputs. For gates whose modulus has several prime divisors, [Kawałek and Weiß, Section 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/html/LIPIcs.STACS.2025.58/LIPIcs.STACS.2025.58.html) write that "only slightly super-linear lower bounds are known" for AND, and that it is consistent with current understanding that NP is contained in the circuits of depth two with gates modulo six.

**Why the accepting set matters.** For $A=\{0\}$ the $p$-part of the top modulus can be removed. By the account on p. 37 cited above, the $p$-adic digits of the top sum are polynomials of bounded degree over the field with $p$ elements. They vanish on a residue class of the weight, and so they vanish identically for large $n$ by a theorem of Green. For a general $A$ the $p$-part cannot be removed inside depth two. Take $M=6$, $m=3$ and $A=\{0,3\}$. For bits $x,y$ we have $(x+y)^2+2x+2y\equiv2xy\pmod 3$. So three gates per pair of bits give a top sum congruent to $2\sum_jx_{2j-1}x_{2j}$ modulo three, and $3n/2$ gates compute the test $\sum_jx_{2j-1}x_{2j}\equiv0\pmod 3$. With top modulus $2^b$ and bottom modulus three this test needs $2^{\Omega(n)}$ gates. Indeed the functional of §3 below is nonzero on it for at least $8^{n/2}-7^{n/2}-3^{n/2}$ values of $v$, and one frequency accounts for at most $2^n$ of them. Hence the theorem here does not follow from the theorems for a prime power at the top by a change of circuit. This paragraph is not formalized, and the proof below does not use it.

In circuits with one more layer, of AND gates of bounded fan-in at the inputs, the same section of Kawałek and Weiß notes that replacing the top modulus $p^\alpha q^\beta$ by $q^\beta$ over the modulus $p^\alpha$ "does not meaningfully change the expressive power". Exponential lower bounds for AND against those circuits are the Constant Degree Hypothesis, which that section describes as proved for fan-in one and open in general. By the example above the replacement is not available at depth two.

**AND, and a document we could not read.** AND and OR are the thresholds $\theta=n$ and $\theta=1$ of [threshold_switch](Main.lean). As said above, a circuit for AND may be assumed to test whether its top sum vanishes, and a circuit for OR whether it is nonzero. The bound of Caussinus quoted above concerns the opposite pairing, AND with the test for a nonzero sum. There the sum vanishes modulo $m$ away from one input, so one prime power dividing $m$ already separates that input, and a bound for a prime power at the top applies. The pairing treated here is the one in the construction of Idziak, Kawałek and Krzaczkowski, where the two prime parts of the top sum cooperate. A document by Wittcop, [Composite Top Prime Bottom AND in Depth Two MOD 6 Circuits](https://www.academia.edu/181370153/Composite_Top_Prime_Bottom_AND_in_Depth_Two_MOD_6_Circuits), concerns the AND target for top modulus six over a prime, as its title says. We could not read it. Its host refuses automated access, and a search on 22 December 2026 found no other copy, no abstract and no citation of it. A review of this work reports that its Theorem 1.1 is the bound $(2s+1)^{31}\ge(3/2)^{n-4}$ for AND against circuits with general gates modulo six over gates modulo three, and that its Remark 3.3 extends the argument to distinct prime factors at the top over a prime bottom. We could not confirm this report. If it is right, then by the first reduction above every threshold for top modulus six over bottom modulus three follows from that document, majority included, with better constants than (3) gives, and the same holds for the other moduli that the remark covers. What it would leave to this package is the period statement (4) for general symmetric targets, and the moduli that are proper prime powers. Nothing here depends on that document.

## Finite statement

Let $p,r$ be distinct primes, $P=p^a$, $L=r^b$, $m=p^c$, where $a,b\ge0$, $c\ge1$. The target on $n$ bits is $R(|x|\bmod q)$ for any nonconstant Boolean table $R$, where $q\ge2$ is coprime to $pr$. A bank of $s$ arbitrary affine forms modulo $m$ contributes a nonnegative integer weight per form according to an arbitrary table on its residue. Write $U(x)$ for the sum of the contributions. An arbitrary table on $U(x)\bmod PL$ gives the circuit output. Boolean bottom gates with arbitrary multiplicities are included, and signed weights can be reduced modulo the top modulus.

Set
$$
 D=(P-1)(m-1),\qquad J=Pm,\qquad t=J+D,\qquad H=\binom tJ .
$$
The bound in [modular_switch](Main.lean), when $t(N+q)\le n$, is
$$
 m^N\le (1+sm)^{(L-1)H}(m-1)^N.                                \tag{1}
$$
For $b=0$ the inequality is impossible when $N>0$. In that case $r$ does not occur in the circuit, and the hypothesis on $q$ only asks for some prime $r\ne p$ that does not divide $q$. For $b,c>0$, put $B=(L-1)H$. The [integer form of the exponential bound](Main.lean) is
$$
 n \ge t\big((m-1)(k+m)B+q\big) \quad\Longrightarrow\quad s\ge 2^k.
$$
Indeed $m^{m-1}\ge 2(m-1)^{m-1}$ by the binomial expansion. Apply (1) with $N=(m-1)(k+m)B$, cancel the common positive power, and take the $B$-th root. Then $1+sm\ge 2^{k+m}>m2^k$.

For $P=m=3$, $L=2$ we have $t=13$ and $H=715$. The two corresponding [specializations](Main.lean) are
$$
 3^N\le (1+3s)^{715}2^N,\qquad n\ge18590(k+2)+13q\quad\Longrightarrow\quad s\ge 2^k.
$$
For the second take $N=1430(k+2)$ and use $2^2>3$. The constants are explicit and have room for improvement.

**Symmetric targets.** Now let the circuit compute $g(|x|)$ for an arbitrary Boolean function $g$ of the weight. Let $e,d\ge0$ with $tme+d\le n$. The bound in [symmetric_switch](Main.lean) is
$$
 \sum_{i=0}^{e}(-1)^i\binom ei\,g(d+Jmi)\not\equiv0\pmod r
 \quad\Longrightarrow\quad m^e\le(1+sm)^{(L-1)H}(m-1)^e.       \tag{3}
$$
For $e=r^k$ the binomial coefficients with $0<i<r^k$ vanish modulo $r$, and the sum is $g(d)-g(d+Jmr^k)$. Note that $Jm=p^{a+2c}$. So [period_switch](Main.lean) reads, for $tmr^k+d\le n$,
$$
 g(d)\ne g(d+p^{a+2c}r^k)\quad\Longrightarrow\quad m^{r^k}\le(1+sm)^{(L-1)H}(m-1)^{r^k}. \tag{4}
$$
As $\ln\frac m{m-1}>\frac1m$, the right side of (4) is false when $r^k\ge Bm\ln(1+sm)$. For each such $k$ the function satisfies $g(d)=g(d+p^{a+2c}r^k)$ for all $d\le n-tmr^k$.

Let $g(y)=[y\ge\theta]$ be a threshold with $1\le\theta\le n$, and let $e\ge1$ with $2tme\le n+1$. Then [threshold_switch](Main.lean) gives the right side of (3). If $tme+\theta\le n+1$ take $d=\theta-1$. The term $i=0$ of the sum is zero and the other terms add up to $-1$. Otherwise complement the inputs and the output. This turns the threshold into $n+1-\theta$, which is less than $tme$. With $e=(m-1)(k+m)B$ and $b,c>0$ the [integer form](Main.lean) is
$$
 n+1\ge 2tm(m-1)(k+m)B \quad\Longrightarrow\quad s\ge 2^k
$$
for every threshold. [Majority](Main.lean) with ties accepted is $\theta=\lceil n/2\rceil$. For top modulus six over bottom modulus three we have $P=m=3$, $L=2$, $t=13$ and $H=B=715$, and the condition reads $n+1\ge111540(k+3)$. Over bottom modulus two, where $P=m=2$, $L=3$, $t=5$ and $B=10$, it reads $n+1\ge200(k+2)$. These constants are far from those of a direct argument for AND, if the report in the first section is right.

**The hypothesis can be met.** Let $b,c\ge1$. Then every Boolean function on $n$ bits is computed by a circuit of this type with at most $2^n$ bottom gates. Over an algebraic closure $K$ of the field with $r$ elements the functions $x\mapsto\zeta^{u\cdot x}$ of §3 span all $K$-valued functions on the cube, because $1$ and $\zeta^{x_j}$ span the functions of one bit. Each of them is a combination of the gates $[u\cdot x=v]$, which take the values $0$ and $1$. So these gates span all functions over $K$, and therefore over the field with $r$ elements. A top table that reads the sum modulo $r$ finishes. For $b=0$ no circuit computes the target once $n\ge t(1+q)$, by (1). This paragraph is not formalized.

## 1. Functions of a sum modulo a prime power

Over a field of characteristic $p$, any function of $\sum_i y_i\bmod p^a$ is a linear combination of products of functions of individual $y_i$, each product using at most $p^a-1$ indices. In fact, for $M=p^a$, the indicator of $y\equiv u\bmod M$ for $0\le u<M$ equals
$$
 \binom{y+M-1-u}{M-1}
$$
in that field. The coefficient of $X^{M-1}$ in $(1+X)^z$ depends only on $z\bmod M$, since $(1+X)^M=1+X^M$. For $y=\sum_i y_i$ the coefficient of $X^{M-1}$ in $(1+X)^{M-1-u}\prod_i(1+X)^{y_i}$ takes positive powers from at most $M-1$ of the factors indexed by $i$. See [Period](Period.lean) and [Residue](Residue.lean).

Consequently a test of equality of two top sums modulo $P$ is a polynomial of degree at most $D$ over the $p$-element field in any switches entering the underlying bottom forms affinely. To see this, apply the observation to the difference of the two sums, and then again to each selected bottom form. No bound on $s$ is involved.

## 2. A collision on one layer suffices

Arrange $t$ copies of an input $z$ of length $N+q$. For a switch set $S\subseteq[t]$, keep the copies indexed by $S$ and set all other bits, including padding, to zero. Denote the resulting input by $z_S$.

Any polynomial $F$ of degree at most $D$ in the switches satisfies
$$
 \sum_{|S|=J} F(1_S)= F(0)                                      \tag{2}
$$
in characteristic $p$. Indeed a multilinear monomial of size $i\le D$ occurs $\binom{J+D-i}{D}$ times. Since $J$ is a power of $p$ and $D<J$, the coefficient of $X^D$ in $(1+X)^{J+D-i}=(1+X^J)(1+X)^{D-i}$ is one for $i=0$ and zero otherwise.

The [record](Recover.lean) consists of **only** the $H$ values $U(z_S)\bmod L$ with $|S|=J$. Suppose $z,z'$ have the same record. Apply (2) to the indicator of $U(z_S)=U(z'_S)\bmod P$. It equals one at the empty set, so at least one switch set on the selected layer gives equality modulo $P$ as well. At that switch set the two total sums agree modulo $PL$. Whatever the top table, the two answers must agree. Since every selected input has weight $J|z|$ or $J|z'|$, the record determines $R(J|z|\bmod q)$. The successful switch set can depend on both inputs. It is unnecessary to find a single good switch set for the entire cube.

## 3. Counting characters

Work now in an algebraic closure of the field of size $r$. Let $\zeta$ be a primitive $m$-th root of unity. Fix the $q$ padding bits within $z$ so their weight is $j$, for $0\le j<q$. Each bottom contribution on a fixed switch set is a linear combination of at most $m$ functions
$$
 x\mapsto \zeta^{u\cdot x},\qquad u\in(\mathbb Z/m)^N,
$$
by cyclic Fourier inversion. An arbitrary function of a single record entry lies in the span of at most $(1+sm)^{L-1}$ such frequencies, in a list independent of the function. This follows from §1 in characteristic $r$ by allowing each of $L-1$ slots the constant or any of the $sm$ frequencies. Products add frequencies. Since an arbitrary function of the entire record is a sum of products of single-entry functions, each shifted table $x\mapsto R(J(|x|+j)\bmod q)$ lies in a span using at most $(1+sm)^{(L-1)H}$ frequencies.

Changing $j$ changes only the affine offsets of the forms in $x$. The [same list](Shift.lean) therefore works for every shift. Set $g(u)=R(Ju\bmod q)$, with Boolean values embedded in the field. Multiplication by $J$ permutes the residues modulo $q$, so $g$ is nonconstant. As $r\nmid q$, Fourier inversion with a primitive $q$-th root $\xi$ gives some $v\ne0$ with $a_v=\sum_j\xi^{vj}g(j)\ne0$. Now
$$
 \sum_j\xi^{vj}g(|x|+j)=a_v\eta^{|x|},\qquad \eta=\xi^{-v}\ne 1 .
$$
Hence the span contains [one pure exponential](Cyclic.lean) $x\mapsto\eta^{|x|}$.

To see why so many frequencies are necessary, for $v\in(\mathbb Z/m)^N$ apply the functional
$$
 f\longmapsto \sum_{x\in\{0,1\}^N}(-1)^{|x|}\zeta^{-v\cdot x} f(x).
$$
A frequency $u$ contributes $\prod_i(1-\zeta^{u_i-v_i})$, zero if any coordinate agrees. Each frequency can therefore contribute for at most $(m-1)^N$ choices of $v$.

On $x\mapsto\eta^{|x|}$ the [functional](Functional.lean) gives $\prod_i(1-\zeta^{-v_i}\eta)$, which is nonzero for every $v$. A common $m$-th and $q$-th root is one, and $\eta\ne1$. Thus the [boxes of disagreement](Boxes.lean) cover all $m^N$ values of $v$, proving (1).

## 4. Symmetric targets

Section 2 used only that the target is a function of the weight. So the record determines $g(J|z|)$ for every $g$. Fixing $d$ inputs to one keeps the circuit in the class. It moves the offsets of the gates and replaces $g$ by $y\mapsto g(d+y)$. See [Restrict](Restrict.lean). Take $N=me$ data bits and no padding. As in §3 the function $x\mapsto g(d+J|x|)$ lies in a span using at most $(1+sm)^{(L-1)H}$ frequencies.

The rest is the computation of Straubing and Thérien for a prime at the top (Sections 4 and 5 of their note), on a subfamily of their balanced frequency vectors. Split the $N$ coordinates into $e$ blocks of size $m$. For $\tau\in(\mathbb Z/m)^e$ let $v$ take the value $\tau_b+i$ at the $i$-th coordinate of block $b$, for $0\le i<m$. Every residue then occurs $e$ times in $v$. On a function $\varphi(|x|)$ the functional of §3 at $v$ equals
$$
 \sum_x\prod_{i\in x}\big(-\zeta^{-v_i}\big)\varphi(|x|)
 =\sum_k\varphi(k)\,[T^k]\prod_i\big(1-\zeta^{-v_i}T\big)
 =\sum_k\varphi(k)\,[T^k](1-T^m)^e
 =\sum_{i=0}^e(-1)^i\binom ei\varphi(mi).
$$
Here $[T^k]$ denotes a coefficient. The second equality holds because each block runs once through all residues and $\prod_{w\in\mathbb Z/m}(1-\zeta^wT)=1-T^m$. With $\varphi(k)=g(d+Jk)$ this is the sum in (3), whatever $\tau$ is.

A frequency $u$ contributes at $v$ only if it differs from $v$ at every coordinate, in particular at the first coordinate of every block. This excludes one value of $\tau_b$ in each block. So one frequency contributes for at most $(m-1)^e$ of the $m^e$ choices of $\tau$, while under the hypothesis of (3) the functional is nonzero for all of them. This proves (3). See [Symmetric](Symmetric.lean). Straubing and Thérien count all balanced vectors against $(m-1)^{me}$ per character, which needs an estimate of a multinomial coefficient and gives the better exponent $me$ up to a polynomial factor. The blocks avoid the estimate. For $e=r^k$ the sum is their Lemma 4.

For the complemented input, negate every weight and add the sum of the weights of a gate to its offset. The circuit stays in the class.

The dependence of (4) on $r^k$ cannot be improved by much. By (4) a circuit whose target fails the period $p^{a+2c}r^k$ at some $d\le n-tmr^k$ has $1+sm>e^{r^k/(Bm)}$. In the other direction let $b\ge1$. A symmetric function with period $mr^k$ has a circuit of this type with at most $m^2(2n)^{r^k}$ bottom gates. Indeed by §1 for the prime $r$ it is a combination, over the field with $r$ elements, of the functions $[|x|\equiv v\bmod m]\prod_{i\in T}x_i$ with $|T|<r^k$. Each of these is a combination of the $2^{|T|}m$ functions $\zeta^{u\cdot x}$ whose frequency $u$ is a constant plus the indicator of a subset of $T$, and each $\zeta^{u\cdot x}$ is a combination of $m$ gates. The descent to the field with $r$ elements is as in the paragraph on the hypothesis above. This is the upper bound of Straubing and Thérien (Section 6 of their note) for the circuits here, whose top gate can read the sum modulo $r$. This remark is not formalized.
