# Power-free and squarefree values of separable polynomials at prime arguments

Let $F \in \mathbb{Z}[X]$ be separable over $\mathbb{Q}$ (of arbitrary degree, irreducible or
reducible, with arbitrary nonzero content), and let $k \ge 2$. For any positive integer $m$, let

$$
\rho_F^*(m) = \#\{0 \le u < m : \gcd(u, m) = 1 \text{ and } m \mid F(u)\}.
$$

[`PrimePolynomialPowerFree.prime_power_free`](Results.lean) proves unconditionally that the Euler
product

$$
c_{F,k}^* = \prod_p \left(1 - \frac{\rho_F^*(p^k)}{\varphi(p^k)}\right)
$$

converges and gives the asymptotic density of $k$-th-power-free values of $F(p)$ over primes
$p \le N$:

$$
\#\{p \le N \text{ prime} : \ell^k \nmid F(p)\text{ for every prime }\ell\}
= c_{F,k}^* \, \pi(N) + o_{F,k}(\pi(N))
= c_{F,k}^* \, \frac{N}{\log N} + o_{F,k}\!\left(\frac{N}{\log N}\right).
$$

For $k = 2$, [`prime_squarefree_values`](Results.lean) states the squarefree asymptotic directly in
terms of Mathlib's `Squarefree (F.eval (p : ℤ))` predicate, and
[`prime_squarefree_dichotomy`](Results.lean) establishes the sharp local-to-global dichotomy:

- Either $c_{F,2}^* = 0$, in which case **at most one** prime $p$ satisfies `Squarefree (F(p))`
  (sharp, as witnessed by $F(X) = X^2 - 1$ where $F(2) = 3$ is squarefree and $4 \mid F(p)$ for
  every odd prime $p$);
- Or $c_{F,2}^* > 0$—equivalently, **at least two** primes make $F(p)$ squarefree, or for every
  prime $\ell$ there exists $n$ coprime to $\ell$ with $\ell^2 \nmid F(n)$—in which case
  **infinitely many** primes $p$ make $F(p)$ squarefree, with positive relative density $c_{F,2}^*$.

## Simultaneous families in arithmetic progressions

More generally, let $\mathcal{F} \subset \mathbb{Z}[X]$ be any finite set of $\mathbb{Q}$-separable
integer polynomials, $k \ge 2$, and $a \bmod q$ ($q \ge 1$, $\gcd(a, q) = 1$) any coprime residue
class. For each prime $\ell$, let $U_\ell(k, q, a)$ denote the fiber of units modulo
$\ell^{\max(v_\ell(q), k)}$ reducing to $a \bmod \ell^{v_\ell(q)}$, and let
$\omega_{\mathcal{F}, k, q, a}(\ell)$ be the fraction of $u \in U_\ell(k, q, a)$ for which
$\ell^k \mid F(u)$ for some $F \in \mathcal{F}$.

- [`family_progression_power_free`](Results.lean) proves unconditionally that
  $$
  \#\{p \le N \text{ prime} : p \equiv a \pmod q,\ \forall F \in \mathcal{F},\ |F(p)|\text{ is }k\text{-free}\}
  \sim c_{\mathcal{F}, k, q, a} \, \pi(N) \sim c_{\mathcal{F}, k, q, a} \, \frac{N}{\log N},
  $$
  where
  $$
  c_{\mathcal{F}, k, q, a} = \frac{1}{\varphi(q)} \prod_\ell \bigl(1 - \omega_{\mathcal{F}, k, q, a}(\ell)\bigr).
  $$
- [`family_progression_positivity_dichotomy`](Results.lean) proves the 4-way local-to-global
  positivity equivalence and the `Subsingleton` bound when $c_{\mathcal{F}, k, q, a} = 0$.

## Context and prior literature

- **Helfgott** (*Square-free values of $f(p)$, $f$ cubic*, *Acta Math.* **213** (2014), 107–135)
  established the prime-argument squarefree asymptotic unconditionally for irreducible cubics
  ($\deg F = 3$).
- **Pastén** (*The ABC conjecture, arithmetic progressions of primes and squarefree values of
  polynomials at prime arguments*, *Int. J. Number Theory* **11** (2015), 721–737) proved the
  arbitrary-degree prime-argument squarefree asymptotic and positivity criterion **conditionally**
  on the number-field $abc$ conjecture.
- **Tomar** (*Power-free values of polynomials below the three-quarters barrier, at integers and at
  primes*, Dec 2026) obtained prime-argument $k$-free asymptotics **conditionally** on Hypothesis H
  for $k \ge d - 2$ ($4 \le d \le 8$) and $k \gtrsim 0.62 d$ ($d \ge 8$), leaving $k = 2$ open for
  all degrees $d \ge 5$ even under Hypothesis H.
- [`PolynomialPowerFree`](../PolynomialPowerFree/README.md) in this repository treated integer
  arguments $0 \le n < N$; the present package resolves the prime-argument and arithmetic-progression
  problem unconditionally for all degrees $d$ and all exponents $k \ge 2$.

## Proof architecture

1. **Prime Number Theorem in Arithmetic Progressions**
   ([`PrimeCounting.lean`](../Core/NumberTheory/Arith/Prime/PrimeCounting.lean)): extends the
   shared Fourier–Tauberian Wiener–Ikehara proof (`PIT.Tauberian.tendsto_of_slowDecrease`) from the
   modulus-$1$ series to Mathlib's `LFunctionResidueClassAux a` for every invertible residue class
   $a \in (\mathbb{Z}/q\mathbb{Z})^\times$, yielding $\pi(N; Q, S) / \pi(N) \to \#S / \varphi(Q)$
   for any finite subset $S \subseteq (\mathbb{Z}/Q\mathbb{Z})^\times$.
2. **Unified $\ell$-adic unit fibers and Chinese-remainder factorization**
   ([`LocalDensity.lean`](LocalDensity.lean)): works at the prime-power local modulus
   $M_\ell = \ell^{\max(v_\ell(q), k)}$, proving $\#U_\ell(k, q, a) = \varphi(M_\ell)/\varphi(q_\ell)$
   uniformly across all three valuation regimes ($v_\ell(q) = 0$, $1 \le v_\ell(q) \le k$, and
   $v_\ell(q) > k$) and identifying the Chinese-remainder admissible unit set modulo
   $Q_s = \prod_{\ell \in s \cup P_q} M_\ell$ with exact totient ratio
   $\#S_s / \varphi(Q_s) = \varphi(q)^{-1} \prod_{\ell \in s} (1 - \omega_{\mathcal{F}, k, q, a}(\ell))$.
3. **Three-regime prime-divisor tail control** ([`TailBounds.lean`](TailBounds.lean)):
   - *Small primes and roots*: $p \le \lfloor N^{1/(3k)} \rfloor^k$ contributes $\le N^{1/3} = o(\pi(N))$,
     and zeros $F(p) = 0$ contribute $\le \deg F = o(\pi(N))$.
   - *Medium prime powers* ($\ell \notin s$, $\ell \le N^{1/(3k)}$, $p > \ell^k$): each root
     $r \bmod \ell^k$ of $F$ places $p = \ell^k m + r$ into a single linear form, where the
     cutoff-$z$ Selberg $\Lambda^2$ Brun–Titchmarsh bound
     ([`SelbergLinearForms.lean`](../Core/NumberTheory/Sieve/SelbergLinearForms.lean)) at
     $z = \lfloor N^{1/4} \rfloor$ gives main term $\le 8 (N/\log N) \sum_{\ell \notin s} \rho_F(\ell^k)/\ell^k$
     and sieve remainder $\le 2 N^{1/2} \sum_{\ell \le N^{1/(3k)}} \rho_F(\ell^k) \ll N^{3/4} = o(\pi(N))$
     via `PowerFree.prefix_of_weighted`.
   - *Large prime powers* ($\ell > N^{1/(3k)}$, $F(p) \ne 0$): forgetting primality of $p$ and
     applying the Belyi–`abc` divisor-excess moment bound `PowerFree.power_divisors`
     ([`BelyiDivisors.lean`](../Core/NumberTheory/PowerFree/BelyiDivisors.lean)) with weight
     $\ell^{k-1} \ge N^{(k-1)/(3k)} \ge N^{1/6}$ at exponent $\varepsilon = 1/12$ bounds the entire
     large-prime tail by $O_{F,k}(N^{11/12}) = o(\pi(N))$.
