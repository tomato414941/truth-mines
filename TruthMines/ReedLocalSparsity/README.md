# Sharp Second-Order Local-Sparsity Coloring and Reed's $\omega, \Delta, \chi$ Conjecture

This package develops a self-contained Lean 4 proof of two quantitative graph-coloring advances
over Hurley, de Joannis de Verclos, and Kang (`arXiv:2007.07874`, Theorems 1.2 and 1.7; cited as
the current locally sparse coloring and Reed-conjecture records in Davey et al.,
`arXiv:2607.17421`, Theorem 2.1, July 2026, and Kawarabayashi–Picasarri-Arrieta,
`arXiv:2407.05827v5` / `arXiv:2607.06928v1`, 2026):

1. **Second-Order Local-Sparsity Chromatic Bound**:
   Replacing Kruskal–Katona / Rivin independent-triple worst-case bounding in the iterated
   random-priority nibble by an exact induced-cherry cancellation identity paired with the
   Loomis–Whitney trace inequality $\operatorname{tr}(B^3) \le \|B\|_F^3$ upgrades the chromatic
   saving function from
   $$\varepsilon_{\mathrm{HJK}}(\sigma) = \frac{\sigma}{2} - \frac{\sigma^{3/2}}{6}$$
   to
   $$\varepsilon_{\mathrm{new}}(\sigma) = \frac{1 - (1 - \sigma)^{3/2}}{3},$$
   strictly improving $\varepsilon_{\mathrm{HJK}}(\sigma)$ for every $\sigma \in (0, 1)$ and
   closing the $O(\sigma^{3/2})$ asymptotic gap against the clique-plus-pendants lower-bound family
   $1 - \sqrt{1 - \sigma} = \frac{\sigma}{2} + O(\sigma^2)$ as $\sigma \to 0^+$.
2. **Breaking the $1/8$ Barrier on Reed's Conjecture**:
   Combining $\varepsilon_{\mathrm{new}}(\sigma)$ with self-contained proofs of the
   Delcourt–Postle critical-graph local sparsity bound
   $(1 - \alpha/2 - \varepsilon)(\alpha - 2\varepsilon)$ and King's maximum-clique hitting-set
   theorem for $\omega(G) > \frac{2}{3}(\Delta(G) + 1)$ yields an unconditional threshold
   $\Delta_0 \in \mathbb{N}$ such that every finite simple graph $G$ with $\Delta(G) \ge \Delta_0$
   satisfies
   $$\chi(G) \le \left\lceil \frac{8719}{10000}\bigl(\Delta(G) + 1\bigr) + \frac{1281}{10000}\,\omega(G) \right\rceil$$
   (in particular $\chi(G) \le \lceil \frac{7}{8}(\Delta(G) + 1) + \frac{1}{8}\omega(G) \rceil$).

## Campaign Module Status

- `Defs.lean` (compiled, verified): standard `SimpleGraph` local-sparsity predicate
  `IsLocallySparse`, saving functions `hjkSaving` and `cherrySaving`, strict dominance theorem
  `hjkSaving_lt_cherrySaving` on $(0, 1)$, and uniform margin verification
  `reed_ratio_strict_margin_on_third_to_one` at $\zeta = 1281 / 10000 > 1 / 8$ across
  $\alpha \in [1/3, 1]$.
- Planned next modules: `TruthMines/Core/ProbabilisticCombinatorics/{LovaszLocalLemma,Talagrand}.lean`,
  `CriticalSparsity.lean`, `PrioritySampler.lean`, `IteratedNibble.lean`, `ReedBound.lean`, and
  `Questions.lean`.
