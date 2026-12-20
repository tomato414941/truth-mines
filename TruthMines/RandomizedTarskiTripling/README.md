# Randomized Dimension-Tripling Query Lower Bounds for Tarski Fixed Points

## External Problem and Closest Known Results

By Knaster–Tarski's fixed-point theorem, every coordinatewise monotone map
$f : [0, n - 1]^d \to [0, n - 1]^d$ on the finite $d$-dimensional grid lattice admits at least one
fixed point. Determining the deterministic and randomized query complexity of finding such a fixed
point is a central question in total search complexity (`TFNP`, specifically `PLS ∩ PPAD`; see
Etessami, Papadimitriou, Rubinstein, and Yannakakis, JACM 2020; Batziou, Fearnley, Hollender, and
Savani, [arXiv:2611.27977v1](https://arxiv.org/abs/2611.27977), Nov 2026):

- **Upper bounds:** Chen, Gao, Li, Rubinstein, and Yannakakis
  ([arXiv:2610.07055v1](https://arxiv.org/abs/2610.07055), Oct 2026) proved a deterministic upper
  bound of $O\bigl(5^d (\log n)^{1 + \lceil \log_2((d + 2) / 3) \rceil}\bigr)$ queries—in
  particular $O(\log^3 n)$ queries in dimensions $d = 5, 6, \dots, 10$.
- **Prior randomized lower bounds ($\log_4 d$ dimension quadrupling):**
  Chen et al. ([arXiv:2610.07055v1](https://arxiv.org/abs/2610.07055), $d_\ell = 4 d_{\ell-1} + 2$,
  reaching $\Omega(\log^3 n)$ at $d = 10$) and Li, Ma, Yang, and Zhao
  ([arXiv:2610.16209v1](https://arxiv.org/abs/2610.16209), Oct 2026, $d_\ell = 4 d_{\ell-1}$,
  reaching $\Omega(\log^3 n)$ at $d = 8$) established randomized lower bounds with exponent
  $2 + \lfloor \log_4(d / 2) \rfloor$, leaving randomized query complexity in dimension $d = 6$
  at $\Omega(\log^2 n)$ versus $O(\log^3 n)$.
- **Prior deterministic dimension-tripling lower bound and open randomized problem:**
  Zólomy ([arXiv:2610.21785v1](https://arxiv.org/abs/2610.21785), Oct 15, 2026) introduced a
  deterministic dimension-tripling adversary ($d_k = 2 \cdot 3^k$) proving deterministic query
  complexity $\Omega_d\bigl((\log n)^{2 + \lfloor \log_3(d / 2) \rfloor}\bigr)$—and in particular
  deterministic $\Omega(\log^3 n)$ hardness for $d = 6$—using an iterated square-root parameter
  schedule $m_r = \lfloor \sqrt{m_{r-1} / 8} \rfloor$. Zólomy explicitly left randomized query
  complexity open (Section 1: *"We expect our construction to yield a similar lower bound for
  randomized algorithms, but we do not establish this extension here; our result concerns only
  deterministic query complexity"*), and Batziou et al.
  ([arXiv:2611.27977v1](https://arxiv.org/abs/2611.27977), Nov 20, 2026, Section 1.1) confirmed
  this separation between deterministic $\log_3 d$ and randomized $\log_4 d$ lower bounds.

## Main Results

All lower bounds hold under the stronger **unique-fixed-point promise** (`IsUniqueTarski f`) and
apply simultaneously to bounded-error Monte Carlo algorithms (`QueryTree.depth ≤ Q`) and
expected-query / zero-error Las Vegas algorithms (`RandomizedQueryAlg.expectedQueries f ≤ Q`):

1. **`six_dim_randomized_tarski_cubic_lower_bound`:** For every $d \ge 6$, $n \ge 2^{23}$, and
   randomized adaptive query algorithm $A$ achieving success probability at least $1/2$ on every
   unique-fixed-point monotone map $f : \mathrm{Grid}\ n\ d \to \mathrm{Grid}\ n\ d$, the expected
   query bound $Q$ satisfies
   $$Q \;\ge\; \frac{(\lfloor \log_2 n \rfloor)^3}{3\,145\,728}.$$
   Combined with the $O(\log^3 n)$ upper bound of Chen et al. (`arXiv:2610.07055v1`), this settles
   the randomized query complexity of six-dimensional Tarski fixed points at $\Theta(\log^3 n)$.
2. **`randomized_tarski_tripling_lower_bound`:** For every $d \ge 2$ and
   $n \ge 2^{6 (\lfloor \log_3(d / 2) \rfloor + 2)^2}$ (with $k = \lfloor \log_3(d / 2) \rfloor$),
   every randomized adaptive query algorithm achieving success probability at least $1/2$ on
   unique-fixed-point monotone maps requires expected query count
   $$Q \;\ge\; \frac{1}{32 \cdot 24^k}
     \left(\frac{\lfloor \log_2 n \rfloor}{6 (k + 2)^2}\right)^{k + 2}.$$
   This upgrades the randomized exponent across all $d \ge 6$ from $2 + \lfloor \log_4(d/2) \rfloor$
   to $2 + \lfloor \log_3(d/2) \rfloor$, while reducing Zólomy's doubly exponential grid-width
   threshold $n \ge 2^{d^{\log_3 2}}$ to quasipolynomial $n \ge d^{O(\log d)}$ and removing the
   $2^{-\Theta(\log^2 d)}$ prefactor loss (improving even on Zólomy's deterministic bound in all
   growing-dimension regimes $d(n) \to \infty$ up to $d = 2^{o(\sqrt{\log n})}$).
3. **`exists_unique_tarski_hard_instance` and `randomized_tarski_parametric_lower_bound`:**
   Explicit all-$(k, b, \delta)$ hard-instance and query-tradeoff theorems for arbitrary recursion
   depth $k \ge 0$, stripe width $w = 4^b$ ($b \ge 1$), and success threshold $\delta$.

## Proof Architecture

- `Basic.lean`: `Grid n d`, `IsUniqueTarski`, `QueryTree`, `RandomizedQueryAlg`, linear Yao
  minimax theorem `yao_exists_hard_instance`, and decoupled recursive parameters `gridWidth` /
  `gridSize`.
- `HitBound.lean`: Ternary coordinate-comparison trees `ParamProg`, exact `ℕ` hit-versus-query
  inequality `b * ∑ hit ≤ 2 * ∑ queries` on `Fin (4 ^ b)`, type-enforced hit-gated oracle step
  machines `StepProg`, deduplicated label-threshold compiler, and binary label-guessing bound.
- `Base2D.lean`: Decoupled $0$-indexed 2D base family ($r = 0$) with stripe width $w$ and arbitrary
  label count $L$, proving coordinatewise monotonicity, fixed-point uniqueness, and `StepProg`
  simulation with factor $8 / b$.
- `SublabelChain.lean`: $1$-dimensional random-jump sublabel chain replacing 2D diagonal
  herringbone staircases by piecewise-constant heights $V_i = i w + u_i + 1$ with randomized jump
  locations $(2 i + 1) w + v_i$, proving threshold switching at $j_{\mathrm{sw}} = 4 j w + 1$ and
  `StepProg` simulation with factor $8 / b$.
- `Tripling.lean`: Recursive $3$-block lift ($d \mapsto 3 d$), proving monotonicity, unique fixed
  point $(p_{j_{\mathrm{sw}}}, p_{j_{\mathrm{sw}}+1}, p_{j_{\mathrm{sw}}+2})$, inductive expectation
  bound $8 \cdot 24^k / b^{k + 1}$, coordinate embedding $(n_k, 2 \cdot 3^k) \hookrightarrow (n, d)$,
  and quasipolynomial `gridSize` upper bounds.
- `Main.lean`: Assembly of the master parametric bound, the $d \ge 6$ cubic lower bound, and the
  all-$d$ dimension-tripling lower bound.
