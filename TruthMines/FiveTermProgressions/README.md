# A five-term bound below five

Write $r_5(N)$ for the maximum size of a subset of $[1,N]$ containing no
nonconstant five-term arithmetic progression. The target in
[Main.lean](Main.lean) is, for all sufficiently large $N$,

$$
r_5(N) \ge N\,2^{-4.9995(\log_2 N)^{1/3}}.
$$

This concerns the lower bound in [Erdős problem 142](https://www.erdosproblems.com/142).
The asymptotic formula remains open. The closest earlier estimate found is
[Lewis, *Paired quadratic lifts*, Theorem 1](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/paired-quadratic-lifts/main.tex#L74-L94).
For $L=\log_2 N$ his binary loss is $C_5 L^{1/3}+O(\log L)$ with
$C_5=3(2\log_2(3/2)\log_2(31104/1955))^{1/3}\approx 5.0145544162$.
The improvement in set size is exponential in $L^{1/3}$.
The six-term construction in #905 needs the sixth position.
Its README exhibits an obstruction at five positions.

## Geometry

Use two consecutive normalized prefixes, with coordinates $t,u$ of
periods 12 and 4. Require $0\le t<4$. Below 3 take $L(t)\le u<R(t)$.
Above or at 3 put $u=j-v$ with $j\in\{0,1\}$ and
$0<v\le H(t-3)$. Set

$$
P(t)=5/8+5t/16,\qquad H(x)=\min(1/4,1-P(x)).
$$

The lower edge is $5(1-t)/32$ for $t<1/3$, zero thereafter.
The upper edge is as follows.

| Range | Upper edge |
|---|---|
| $[0,1/16)$ | $1/2+5t/16$ |
| $[1/16,1/5)$ | $33/64+15t/32$ |
| $[1/5,17/60)$ | $23/64+5t/4$ |
| $[17/60,3)$ | $\min(1,P(t))$ |

The essential change from Lewis is to taper **both** arcs in the top
strip. This releases room in the ordinary strip. The affine majorant
$P$ is chosen so that the gain in the ordinary widths cancels the
change in the high widths under the quadratic relation.

## Why the carry cannot be positive

Both coordinates have third differences divisible by their periods.
Consecutive third differences of $t$ sum to zero by the range and the
coefficients $(-1,2,0,-2,1)$. Suppose the first is 12. Put
$a=t_0$, $c=t_2$, $e=t_4$, $b=t_1-3$, $d=t_3-3$. Then
$a+3c=3b+d$ and $e+3c=b+3d$. Reverse if needed so $b\ge0$.

* If $d\ge0$, the odd positions use the same arc since
  $2(u_1-u_3)\equiv u_0-u_4\pmod4$. Now
  $0\le u_0+3u_2<4-3v_1-v_3$. The upper bound follows from
  $P(a)+3P(c)=3P(b)+P(d)$. This contradicts the first congruence.
* If $d<0$, then $a,e<3$, $e+3c<1$ and $a>3e+6c$.
  Put $W=u_0+3u_2+3v_1$ and $E=3u_0+6u_2+8v_1$.
  The short initial pieces of the upper edge enforce
  $u_4<E<8+u_4$. Also $0<W<4$. The congruences give
  $E=4+u_4$ and $W=3j+u_3$. For $j=0$ we have $E<3$ and
  for $j=1$ we have $E\ge6$, both impossible.

## Transfer plan

A common bin for the sum of first coordinates removes negative carries.
A bin for their squared norm keeps rows on one side of 3. Quadrupling
the second coordinate then gives a real quadratic in every pair.
The digit count uses 48000 columns per unit of $t$, with the two
columns next to 3 removed. For base $18432000B$ the target count is
$21911510736000B^2$ pairs, giving density above $0.064495$ compared
to $1955/31104$ in Lewis. Use the existing two-thirds linear lift at
five positions, $27n$ linear digits, $4n$ quadratic pairs and $B=2^{8n}$.
The binary cost per $n$ before polynomial factors is at most $2095/44$,
and the covered range is $1\le N\le 2^{864n^3}$.
