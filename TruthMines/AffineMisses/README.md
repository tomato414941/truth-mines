# How many dilations and starting points give a gap?

[Green's Problem 32](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=17)
asks whether every $A\subseteq\mathbb F_p$ of size $\lfloor\sqrt p\rfloor$
admits a nonzero dilate with a gap of length $100\sqrt p$.
[Shakan, Theorem 1](https://arxiv.org/abs/2004.14828) proves the existence
of a gap of length at least $2p/|A|-2$. There is also a
[Lean proof of the rounded bound](https://github.com/znhjsnb/palomar-proofs/blob/62b2eeac1984d8b767ee9cb8f4094c5ae02513b5/green_32/Solution.lean).

Here we give a **positive probability** of seeing a gap by choosing both
the dilation and the starting point uniformly, for every fixed factor below
two. Overlapping gaps count. The factor 100 remains open.

## Finite theorem

For a prime $p$, let $A,B\subseteq\mathbb F_p$, $a=|A|\ge 2$, $b=|B|\ge 1$.
Write $M$ for the pairs $(u,v)$ such that $u\ne 0$ and $(v-uA)\cap B=\varnothing$.
[Main.lean](Main.lean) proves `AffineMisses.affine_misses` for every integer $r\ge 0$.

$$
a(b+1)+2r\le 2p \quad\Longrightarrow\quad
\sum_{u\in\mathbb F_p^\times}\big(p-|uA+B|\big)=|M|\ge r(r+1).
$$

The formal conclusion counts $M$ directly. The sum follows by taking the
fiber over each $u$. Equivalently, we count the lines $y=v-ux$ with
nonzero slope missing the grid $A\times B$.

For $B=\{0,\ldots,b-1\}$, the pair $(u,v)$ gives the gap $-v+B$ in
$-uA$. Take $a=\lfloor\sqrt p\rfloor$,
$b=\lfloor(2-\delta)\sqrt p\rfloor$ and $0<\delta<2$ fixed. The choice
$r=\lfloor(2p-a(b+1))/2\rfloor=\delta p/2+O(\sqrt p)$ gives at least
$(\delta^2/4-o(1))p^2$ pairs. The same count holds for any pattern $B$
of that size. The union bound $p-|uA+B|\ge p-ab$ gives no positive
estimate in the range $1<2-\delta<2$.

## Proof

Use the weight
$$
W(u,v)=u\prod_{x\in A,\, y\in B}(v-ux-y)
$$
whose support is exactly $M$. Write $n=ab$ and
$F(t)=\prod_{x\in A}(t-x)^b$. For total degree at most $2p-2$, summing a
polynomial over the whole plane extracts the coefficient of
$u^{p-1}v^{p-1}$ by the power sums in $\mathbb F_p$.
[Moments.lean](Moments.lean) implements this for $W$ times a monomial.

The main step is to show that **no nonzero polynomial of total degree
below $r$ vanishes on $M$**. Assume there is one of degree $d$ and let
$Q(t)$ be its degree-$d$ part evaluated at $(1,t)$. This is a nonzero
polynomial of degree at most $d$. Multiply the relation by $W$ and
each monomial of degree $2p-2-(n+1+d)$. The sum always vanishes.
[Interpolation.lean](Interpolation.lean) shows this forces every
coefficient of $FQ$ with index $n+d+1-p<i<p$ to vanish.

[Middle.lean](Middle.lean) extends Shakan's Wronskian argument to this
arbitrary multiplier $Q$. If $\deg(FQ)<p$ the leading coefficient already
contradicts the vanishing. Otherwise write $FQ=t^p g+h$. Then
$\deg g\le n+d-p$ and $\deg h\le n+d+1-p$. In characteristic $p$,
$$
g h'-g'h=g(FQ)'-g'(FQ).
$$
The right side is divisible by $\prod_{x\in A}(t-x)^{b-1}$ of degree
$n-a$. A nonzero left side would have degree at most
$2n+2d-2p<n-a$. Thus the Wronskian vanishes. As $g,h$ have degrees
below $p$ and $g\ne0$, removing their common factor shows $h=cg$.
Now $(t+c)^p$ divides $FQ$, impossible since $b+d<p$.

Finally the evaluations of polynomials of degree below $r$ form a subspace
of dimension $r(r+1)/2$ in $\mathbb F_p^M$. It is orthogonal to itself
under the nondegenerate pairing $(f,g)\mapsto\sum_M Wfg$, because
$n+1+2(r-1)<2p-2$. Hence its dimension is at most $|M|/2$.
