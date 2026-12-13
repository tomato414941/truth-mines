# Explicit Density Bounds and Iterate Divergence for Erdős's Prime-Power Cofactor Sum

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) establishing both an unconditional nontrivial upper density bound and an explicit positive lower density bound for the value set of Erdős's prime-power cofactor sum
$$w_1(n) \;=\; \sum_{p^{\alpha_p} \parallel n} \frac{n}{p^{\alpha_p}} \quad (n \ge 1,\; w_1(1) = 0), \qquad V(x) \;=\; \bigl|\{w_1(n) : 1 \le n \le x\}\bigr|,$$
together with unconditional divergence of the second-iterate value count $V_2(x) = |\{w_1(w_1(n)) : 1 \le n \le x\}|$ (Erdős, *Congress. Numer.*, 1980; Guy, *Unsolved Problems in Number Theory*, 3rd ed., Problem B41, p. 64; OEIS `A028236`, `A066504`; John M. Campbell, `arXiv:2611.07617v1`, Nov 5, 2026).

This package also serves as the direct downstream consumer of three reusable pure-Mathlib Apache-2.0 sieve and effective prime-counting modules adapted into `TruthMines/Core/NumberTheory/` (`TruthMines/Core/NOTICE`):
- `TruthMines/Core/NumberTheory/Sieve/DivisorHarmonicBounds.lean` (adapted from `AlexKontorovich/PrimeNumberTheoremAnd`, commit `471f10c816`)
- `TruthMines/Core/NumberTheory/ExplicitPrimeBounds/ChebyshevEffective.lean` (adapted from `google-deepmind/formal-papers` / `PaperLib`, commit `6fbdced1be`)
- `TruthMines/Core/NumberTheory/Sieve/SelbergLinearForms.lean` (adapted from `google-deepmind/formal-papers` / `PaperLib`, commit `6fbdced1be`, extended with parametric single-form and two-linear-form Selberg $\Lambda^2$ bounds `linearFormsPrimeCount_one_le_of_cutoff` and `twoLinearFormsPrimeCount_le`)

## Main Results

1. **Unconditional Nontrivial Asymptotic Upper Density (`exists_valueCount_le_seventeen_thirtieths`, `limsup_valueCount_div_le`)**:
   Every even positive integer $n \ge 2$ satisfies $w_1(n) \equiv 1 \pmod 2$ (`odd_primePowerCofactorSum_of_even`), so every even value in $\{w_1(n) : 1 \le n \le x\}$ arises from an odd input $n \le x$ (`exists_odd_mem_of_even_mem_valueSet`). Combining this parity-rigidity bottleneck with an explicit $7$-rough / $\{3, 5, 7\}$-local first-moment dual quadratic program over $\{1, \dots, N\}$ proves that for all $x \ge 2 \times 10^8$,
   $$V(x) \;\le\; \frac{17}{30}\, x, \qquad \limsup_{x \to \infty} \frac{V(x)}{x} \;\le\; \frac{17}{30} \;<\; 1.$$

2. **Explicit Unconditional Positive Lower Density (`exists_valueCount_ge_one_trillionth`, `liminf_valueCount_div_ge`)**:
   Restricting Campbell's three-tier factored candidates $a = e \cdot t \cdot r$ ($X_Y = Y^K$, $K = 20{,}521{,}000{,}000$) to squarefree $e \in (Y, Y^{11}]$ with $e \equiv 2 \pmod 4$, primes $t \in (Y^{12}, Y^{26244}]$, primes $r \in (Y^{119000}, Y^{260253000}]$, and outer primes $p \in (X_Y / (64 a), X_Y / a]$ eliminates squareful resultant degeneracies ($H(c, d) = c^2 w_1(d) - d^2 w_1(c) \ne 0$ for all $c \ne d \in \mathcal{C}_Y$) and yields, via `twoLinearFormsPrimeCount_le` at cutoff $z = Y^{10^{10}}$ and a global $(3/2, 3)$ Hölder decomposition of the off-diagonal collision moment,
   $$\forall x \ge x_0,\quad V(x) \;\ge\; \frac{1}{10^{12}}\, x, \qquad \liminf_{x \to \infty} \frac{V(x)}{x} \;\ge\; 10^{-12}.$$

3. **Unconditional Divergence of the Second-Iterate Value Count (`tendsto_iteratedValueCount_two_atTop`)**:
   Using $2$-adic factorization of $w_2(3 p) = w_1(p + 3)$ across primes $p \in ((7/8)^{36} Q, Q]$ certified by `prime_interval_chebyshev_bounds` to avoid Mersenne-shift powers $2^k - 3$,
   $$\lim_{x \to \infty} V_2(x) \;=\; \infty.$$

### Comparison with Published Literature

- **Against Campbell (`arXiv:2611.07617v1`, Nov 5, 2026)**:
  Campbell proves qualitatively that $\liminf_{x \to \infty} V(x)/x > 0$ using asymptotic $o(1)$ / $O(\cdot)$ notation, leaves any nontrivial upper bound $< 1$ on $V(x)/x$ and the behavior of iterates $w_k$ ($k \ge 2$) as open problems (§1 & §6), and remarks without proof that making his argument explicit would give $> 3 \times 10^{-20}$. Our formalization supplies the first unconditional upper bound $\limsup_{x \to \infty} V(x)/x \le \frac{17}{30} < 1$, proves $\lim_{x \to \infty} V_2(x) = \infty$, and establishes the explicit lower bound $\liminf_{x \to \infty} V(x)/x \ge 10^{-12}$ (more than $3.3 \times 10^7$ times Campbell's unproved $3 \times 10^{-20}$ estimate).

## Module Architecture

| File | Main Definitions & Theorems | Role |
| :--- | :--- | :--- |
| [`Basic.lean`](Basic.lean) | `primePowerCofactorSum`, `valueSet`, `valueCount`, `iteratedCofactorSum`, `iteratedValueCount`, `coprime_self_primePowerCofactorSum`, `odd_primePowerCofactorSum_of_even`, `exists_odd_mem_of_even_mem_valueSet`, `tendsto_iteratedValueCount_two_atTop` | Twisted-Leibniz multiplicativity, exact parity rigidity, and unconditional divergence $V_2(x) \to \infty$ |
| [`UpperBound.lean`](UpperBound.lean) | `first_moment_all_le`, `first_moment_odd_le`, `exists_valueCount_le_seventeen_thirtieths`, `limsup_valueCount_div_le` | Parity-split $\{3, 5, 7\}$-local first-moment dual bound proving $\limsup_{x \to \infty} V(x)/x \le 17/30$ |
| [`SieveWeights.lean`](SieveWeights.lean) | `tailPrimeFactors`, `tailWeight1`, `tailWeightHalf`, `tailTotientSq`, `sq_two_mul_div_totient_le`, `cube_tailTotientSq_le_tailWeight1`, `sum_divisors_mul_sqrt_div_sq_totient_le`, `sum_evenModFour_gcd_tailWeight1_le`, `sum_evenModFour_gcd_tailWeightHalf_le` | $7$-rough multiplicative sieve weights, divisor-totient moments, and $\equiv 2 \pmod 4$ GCD Euler-product bounds |
| [`SieveMoments.lean`](SieveMoments.lean) | `outer_primes_card_ge`, `sum_primes_inv_Ioc_ge`, `sum_primes_inv_Ioc_le`, `sum_primes_inv_mod_Ioc_le`, `sum_primes_tailWeight1_quad_le`, `sum_primes_tailWeightHalf_quad_le`, `cubic_holder_le` | Triadic/dyadic prime-reciprocal bounds, Selberg AP reciprocal bound, quadratic $\mathcal{B}^{(7)}$-averaging, and $(3/2, 3)$ Hölder inequality |
| [`CollisionMoments.lean`](CollisionMoments.lean) | `candE`, `candT`, `candR`, `candC`, `candA`, `sum_candA_inv_ge`, `collisionPairWeight`, `resultantH_ne_zero_of_ne`, `sum_sameC_collision_weight_le`, `sum_diffC_collision_weight_le` | Squarefree three-tier candidate family, resultant elimination, and Case A ($c = d$) / Case B ($c \ne d$) off-diagonal moment bounds |
| [`ExplicitLowerBound.lean`](ExplicitLowerBound.lean) | `pairCollisionCount_le`, `valueCount_scaleX_ge`, `exists_valueCount_ge_one_trillionth`, `liminf_valueCount_div_ge` | Two-linear-form Selberg $\Lambda^2$ pair-collision bound, Cauchy–Schwarz assembly at $X_Y = Y^K$, and extension to all real $x \ge x_0$ |
| [`Questions.lean`](Questions.lean) | `ErdosPrimePowerCofactorExplicitDensitySandwich`, `ErdosPrimePowerCofactorSecondIterateDivergence`, `ErdosPrimePowerCofactorNaturalDensityExists`, `ErdosPrimePowerCofactorIteratesPositiveLowerDensity` | `@[open_question]` frontier registration |

## Verification

```bash
LEAN_NUM_THREADS=4 lake build TruthMines.ErdosPrimePowerCofactorValues.{Basic,UpperBound,SieveWeights,SieveMoments,CollisionMoments,ExplicitLowerBound,Questions}
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  $(find TruthMines/Core/NumberTheory/ExplicitPrimeBounds TruthMines/Core/NumberTheory/Sieve TruthMines/ErdosPrimePowerCofactorValues -name '*.lean' | sort)
python3 tools/check_submission.py --diff upstream/main --run-verifiers
python3 tools/check_records.py
```

## References

- P. Erdős, *"A survey of problems in combinatorial number theory"*, *Annals of Discrete Mathematics* **6** (*Congress. Numer.*) (1980), 89–115.
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004, Problem B41, p. 64.
- J. M. Campbell, *"On a problem due to Erdős concerning $w_1(n)$"*, preprint (Nov 5, 2026), `arXiv:2611.07617v1`.
