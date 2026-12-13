---
status: active
related:
  - wieferich-and-non-wieferich-primes
  - abc-conjecture
summary: Pure-kernel Lean 4 formalization proving the conditional (under NumberFieldAbcOn K or MasserNumberFieldAbcOn K) log x / (2 k [K : Q] h_K(alpha)) - C progression lower bound for base-alpha non-Wieferich places over every number field K, removing the Galois, archimedean |sigma(a)| >= 2, Siegel, and Baker hypotheses of Graves-Weiss (2025) and upgrading Fellini-Murty (2026) from log x / log log x to log x in progressions.
---

# Non-Wieferich Places in Progressions over Arbitrary Number Fields under `abc`

For an algebraic number field $K$, modulus $k \ge 1$, and algebraic integer $\alpha \in \mathcal{O}_K$, a finite place $\mathfrak{p}$ coprime to $\alpha$ is **base-$\alpha$ non-Wieferich** if $\alpha^{\operatorname{Nm}(\mathfrak{p}) - 1} \not\equiv 1 \pmod{\mathfrak{p}^2}$.

Prior conditional results under the $abc$ conjecture over number fields faced two complementary gaps:
- **Graves & Weiss (2025)** (`arXiv:2503.19144v1`) proved a $\gg \log x$ lower bound in progressions $\operatorname{Nm}(\mathfrak{p}) \equiv 1 \pmod k$, but required $K/\mathbb{Q}$ to be Galois, $|\sigma(\alpha)| \ge 2$ at every archimedean embedding $\sigma$, Siegel's theorem on integral points, and Baker's linear forms in logarithms.
- **Fellini & Murty (2026)** (*J. Number Theory* 285) dropped the Galois hypothesis under Masser's $abc$ conjecture on $K$, but obtained only $\gg \log x / \log\log x$ without arithmetic progressions.

In `TruthMines/NumberFieldNonWieferich/`, we prove in pure-kernel Lean 4 (`v4.35.0`, zero `sorry`, standard axioms only):

- **Equivalence of Fixed-Field $abc$ Formulations (`numberFieldAbcOn_iff_masserNumberFieldAbcOn`)**: Using Dedekind's different ideal (`differentIdeal_ne_bot`, `pow_sub_one_dvd_differentIdeal`) to prove finiteness of ramified places `{v : FinPlace K | 1 < v.e}.Finite`, Oesterlé–Masser–Vojta's unramified-radical `NumberFieldAbcOn K` is equivalent to Masser's ramified-support `MasserNumberFieldAbcOn K`.
- **Siegel-Free Cyclotomic Unitary Mass Bound (`sum_unitary_cyclotomicEval_ge`)**: Via Kronecker's theorem (`absoluteLogHeight_pos_iff`) and the adelic product formula over `TruthMines.NumberFieldNonWieferich.Arith`, we prove for every nonzero non-root-of-unity $\alpha \in \mathcal{O}_K$ and every $\varepsilon \in (0, 1)$ that
  $$\sum_{\mathfrak{p} \in \mathrm{unitary}(\alpha^m - 1)} \mathrm{localLogVal}_{\mathfrak{p}}(\Phi_m(\alpha)) \ge (\varphi(m) - 2\varepsilon \sigma_1(m)) h_1(\alpha) - A_\varepsilon (\tau(m) + 1)$$
  for all $m \ge 1$, without Siegel's theorem or Baker's linear forms in logarithms.
- **Main Quantitative Progression Lower Bound (`numberField_nonWieferich_progression_lower_bound`)**: Coupling the cyclotomic unitary mass bound with a multiplicative Markov density lemma (`card_good_totient_sigmaOne_ge`: at least $R/2$ indices $r \in [1, R]$ have $\varphi(r) > e^{-4} r$ and $\sigma_1(r) < 8 r$) yields for **every** number field $K$, every $k \ge 1$, and every nonzero non-root-of-unity $\alpha \in \mathcal{O}_K$:
  $$\#\{\mathfrak{p} : \operatorname{Nm}(\mathfrak{p}) \le x,\ \operatorname{Nm}(\mathfrak{p}) \equiv 1 \pmod k,\ \operatorname{IsNonWieferichPlace}(\alpha, \mathfrak{p})\} \ge \frac{\log x}{2 k [K : \mathbb{Q}] h_K(\alpha)} - C_{K,\alpha,k},$$
  along with the `MasserNumberFieldAbcOn K` version (`numberField_nonWieferich_progression_lower_bound_of_masserAbc`) and the exact dichotomy (`nonWieferichPlaces_progression_infinite_iff`: infinitude $\iff \alpha \neq 0 \land \neg\operatorname{IsOfFinOrder}(\alpha)$).

## Surviving hypotheses

- **Fixed-Field $abc$ Conjecture (`NumberFieldAbcOn K` / `MasserNumberFieldAbcOn K`)**: Removing the $abc$ assumption unconditionally (`UnconditionalNonWieferichInfinitude`, `UnconditionalNumberFieldNonWieferichInfinitude`) remains open.
