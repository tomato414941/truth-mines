# Quantitative Progression Lower Bound for Base-$\alpha$ Non-Wieferich Places over Arbitrary Number Fields

Assuming the fixed-field $abc$ conjecture over an algebraic number field $K$ (`NumberFieldAbcOn K`, or equivalently Masser's ramified-support formulation `MasserNumberFieldAbcOn K`), this package proves that for **every** algebraic number field $K$ (with **no** Galois hypothesis and **no** archimedean lower-bound hypothesis $|\sigma(\alpha)| \ge 2$), every modulus $k \ge 1$, and every nonzero non-root-of-unity $\alpha \in \mathcal{O}_K$:

$$\#\left\{\mathfrak{p} : \operatorname{Nm}(\mathfrak{p}) \le x,\ \operatorname{Nm}(\mathfrak{p}) \equiv 1 \pmod k,\ \alpha^{\operatorname{Nm}(\mathfrak{p}) - 1} \not\equiv 1 \pmod{\mathfrak{p}^2}\right\} \ge \frac{\log x}{2 k [K : \mathbb{Q}] h_K(\alpha)} - C_{K,\alpha,k},$$

together with the exact dichotomy: there are infinitely many base-$\alpha$ non-Wieferich places $\mathfrak{p}$ with $\operatorname{Nm}(\mathfrak{p}) \equiv 1 \pmod k$ if and only if $\alpha \neq 0$ and $\alpha$ is not a root of unity.

## Improvement over Prior Literature

- **Graves & Weiss (2025)** ([arXiv:2503.19144v1](https://arxiv.org/abs/2503.19144v1)) proved a $\gg \log x$ lower bound in progressions $\operatorname{Nm}(\mathfrak{p}) \equiv 1 \pmod k$ assuming $K/\mathbb{Q}$ is Galois, $|\sigma(\alpha)| \ge 2$ for every archimedean embedding $\sigma$, Siegel's theorem on integral points, and Baker's linear forms in logarithms.
- **Fellini & Murty (2026)** (*J. Number Theory* 285) dropped the Galois hypothesis under Masser's $abc$ conjecture on $K$, obtaining $\gg \log x / \log\log x$ without arithmetic progressions.
- This formalization simultaneously removes the Galois hypothesis, the archimedean $|\sigma(\alpha)| \ge 2$ hypothesis, Siegel's theorem, and Baker's linear forms in logarithms, while achieving the full $\frac{\log x}{2 k [K : \mathbb{Q}] h_K(\alpha)} - C_{K,\alpha,k}$ progression lower bound over every number field $K$.

## Architecture

| Module | Contents |
| --- | --- |
| [`Arith/`](Arith/) | Ported `openai/math` Apache-2.0 place, valuation, $p$-adic, adelic product formula, and height-budget core |
| [`CyclotomicPlaceOrder.lean`](CyclotomicPlaceOrder.lean) | Unconditional cyclotomic place-order theorem `unitary_cyclotomic_place_order_and_nonWieferich` (works at ramified places via `FinPlace.absNorm_eq` and maximal-ideal Bézout coprimality) and finiteness for zero/roots of unity |
| [`AdelicHeightAndMasserAbc.lean`](AdelicHeightAndMasserAbc.lean) | Kronecker's theorem (`absoluteLogHeight_pos_iff`), Dedekind-different equivalence `numberFieldAbcOn_iff_masserNumberFieldAbcOn`, and Siegel-free cyclotomic unitary mass bound `sum_unitary_cyclotomicEval_ge` |
| [`Main.lean`](Main.lean) | Multiplicative Markov density lemma `card_good_totient_sigmaOne_ge`, main theorems `numberField_nonWieferich_progression_lower_bound`, `numberField_nonWieferich_progression_lower_bound_k_sq`, `numberField_nonWieferich_progression_lower_bound_of_masserAbc`, and `nonWieferichPlaces_progression_infinite_iff` |
| [`Questions.lean`](Questions.lean) | `#frontier` registrations for the three settled conditional theorems and the remaining unconditional open questions |
