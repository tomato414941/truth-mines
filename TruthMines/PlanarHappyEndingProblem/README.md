# The Planar Happy Ending Problem (`TruthMines.PlanarHappyEndingProblem`)

Pure-kernel Lean 4 formalization (`0 sorry`, `0` extra `axiom`, `0 native_decide`; standard axioms
`[propext, Classical.choice, Quot.sound]` only) of new explicit upper bounds for the planar
Erdős–Szekeres convex polygon number $\mathrm{ES}(n)$ (OEIS A001197), led by **`ES(9) ≤ 1443`**
(`-65` points below the best known bound `1508`) and the closed-form **`2`D antitone horizontal
`4`-cap block-compression formula** for all `n ≥ 7` (`ES(10) ≤ 5573`, `ES(11) ≤ 21219`,
`ES(12) ≤ 80830`, `ES(13) ≤ 308102`, ...).

## Main Machine-Checked Results

1. **Weighted Overlapping Horizontal `4`-Cap Block Certificate for Convex `9`-Gons: `ES(9) ≤ 1443`**
   (`NonagonWeightedBlockBound.lean`):
   - `residual_9_le_517`, `erdos_szekeres_9_le_1443`: proves `D_9 ≤ 517` (on configurations
     avoiding `7`-caps, convex `9`-gons, and `(7-cup, 6-cap)` junctions) and **`ES(9) ≤ 1443`**,
     improving the best known explicit bound `ES(9) ≤ 1508` (H. Nassajian Mojarrad & G. Vlachos,
     *Discrete Comput. Geom.* 56 (2016), 165–180, Theorem 1.1; cited as the current `n = 9` bound
     in O. Aichholzer, H. Bergold, J. Fink, M. Löffler, P. Schnider, and J. Tkadlec,
     `arXiv:2603.05339`, March 2026, Lemma 10, p. 13) by **`65` points**. (At `n = 9` the general
     `2`D disjoint-block formula below gives `1501`; the sharper `1443` bound comes from this
     dedicated `142`-block overlapping LP dual certificate.)
   - Certifies in the pure Lean 4 kernel (`verifyWeightedBlocks9_cert9`,
     `verifyWeightedBlocks9_sound`) an integer-weighted family `cert9` of `142` valid `7`-row
     horizontal `4`-cap block threshold maps inside the `582`-state allowed residual profile
     universe `allowedResidualProfiles 9`, with total weight `sumW = 21994` and maximum pointwise
     coverage `maxCov = 2403` (`7 × 21994 = 153958 > 153792 = 64 × 2403`, forcing `≥ 65` missing
     profiles).

2. **Closed-Form `2`D Antitone Horizontal `4`-Cap Block Compression (`n ≥ 7`)**
   (`BlockCompressedResidualBounds.lean`):
   - `occupied_in_genBlock_le_4cap`, `missing_in_genBlock_ge`: general horizontal `4`-cap block
     compression engine for arbitrary valid row-triple threshold maps `ValidBlockThresholdMap n`,
     powered by our pure-kernel proof of Jineon Baek's unrestricted `4`-cap upper bound
     `unrestricted_4cap_upper_bound` (`AvoidsCapCupGon n 4 n cfg → N ≤ C(n - 1, 2) + 1`,
     `Unrestricted4CapTheorem.lean`).
   - `residual_2d_block_compressed_upper_bound`, `erdos_szekeres_2d_block_compressed_upper_bound`:
     packs `C(⌊(n - 7) / 3⌋ + n - 2, n - 2)` pairwise-disjoint `[2] × [n - 2]` horizontal `4`-cap
     blocks indexed by `2`D antitone block-index profiles `g ∈ antitoneProfiles ((n - 7) / 3) (n - 2)`,
     proving for every `n ≥ 7`:
     $$\mathrm{ES}(n) \le \binom{2n - 5}{n - 2} - \binom{2n - 8}{n - 3} + 2 - \binom{\lfloor (n - 7)/3 \rfloor + n - 2}{n - 2}(n - 2).$$
   - Explicit small-`n` specializations (`erdos_szekeres_10_le_5573`,
     `erdos_szekeres_11_le_21219`, `erdos_szekeres_12_le_80830`, `erdos_szekeres_13_le_308102`):

| $n$ | Best prior explicit bound | Source of prior record | This package | Improvement |
| --- | --- | --- | --- | --- |
| $9$ | $1{,}508$ | Mojarrad & Vlachos (2016) | **$1{,}443$** (`erdos_szekeres_9_le_1443`) | **$-65$** |
| $10$ | $5{,}645$ | Mojarrad & Vlachos (2016) | **$5{,}573$** (`erdos_szekeres_10_le_5573`) | **$-72$** |
| $11$ | $21{,}309$ | Mojarrad & Vlachos (2016) | **$21{,}219$** (`erdos_szekeres_11_le_21219`) | **$-90$** |
| $12$ | $80{,}940$ | Mojarrad & Vlachos (2016) | **$80{,}830$** (`erdos_szekeres_12_le_80830`) | **$-110$** |
| $13$ | $308{,}960$ | Mojarrad & Vlachos (2016) | **$308{,}102$** (`erdos_szekeres_13_le_308102`) | **$-858$** |

## Literature Comparison (`9 ≤ n ≤ 105`)

- **Small orders $n \le 8$**: $\mathrm{ES}(5) = 9$, $\mathrm{ES}(6) = 17$ (Szekeres & Peters, *ANZIAM J.* 48 (2006), 151–164), and M. Schroeder (`10.5281/zenodo.22842891`, 2026) established computer-assisted bounds $\mathrm{ES}(7) \le 81$ and $\mathrm{ES}(8) \le 319$ specifically for $n = 7, 8$ (without concrete bounds for $n \ge 9$).
- **Explicit binomial bounds for $n \ge 9$**:
  - G. Tóth & P. Valtr (*Discrete Comput. Geom.* 34 (2005), 551–560): $\binom{2n - 5}{n - 2} + 1$.
  - S. Norin & Y. Yuditsky (*Discrete Comput. Geom.* 55 (2016), 963–971, `arXiv:1509.03332`, Claims 3.3–3.6): $|P \setminus Q'| \le \binom{2n-5}{n-2} - \binom{2n-8}{n-3}$ with $|Q'| \le \lceil |P|/(n-2) \rceil$, yielding $\lfloor \frac{n-2}{n-3}(\binom{2n-5}{n-2} - \binom{2n-8}{n-3}) \rfloor + 2$ ($1{,}759$ at $n = 9$, $6{,}451$ at $n = 10$, larger than Mojarrad–Vlachos for every $n \ge 6$).
  - H. Nassajian Mojarrad & G. Vlachos (*Discrete Comput. Geom.* 56 (2016), 165–180, `arXiv:1510.06255`, Theorem 1.1): $\binom{2n - 5}{n - 2} - \binom{2n - 8}{n - 3} + 2$ ($1{,}508$ at $n = 9$, $5{,}645$ at $n = 10$, ...).
- **Asymptotic $2^{n + o(n)}$ bounds on $9 \le n \le 105$**:
  - A. Suk (*J. Amer. Math. Soc.* 30 (2017), 1047–1053) and A. Holmsen, H. Nassajian Mojarrad, J. Pach, & G. Tardos (*J. Eur. Math. Soc.* 22 (2020), 3981–3995, `arXiv:1710.11415`, §3): their explicit pre-optimized expression $\min_k 2^{n + 2n(\log_2 n)/k + 8k} \ge 2^{n + 8\sqrt{n\log_2 n}}$ exceeds $\binom{2n - 5}{n - 2} < 2^{2n - 5}$ for all $n \le 600$, and even the leading asymptotic exponent $n + \frac{8\sqrt{2}}{3}\sqrt{n\log_2 n}$ exceeds $2n - 5$ for every $9 \le n \le 105$ ($\approx 5.9 \times 10^8$ at $n = 9$).
  - Yifan Hu, Guokuan Shao, & Guozhen Shen (`arXiv:2611.29344`, Dec 2026): proves the asymptotic bound $2^{n + O(n^{1/3}\log n)}$ (refined to $2^{n + O(n^{1/3})}$) without tabulating concrete finite-$n$ bounds; even the bare lower-order exponent term $2^{n - 1 + 32(n - 1)^{1/3}}$ from their §4 Eq. (16) induction satisfies $32(n - 1)^{1/3} > n - 4$ throughout $9 \le n \le 172$, hence exceeds $2^{2n - 5} > \binom{2n - 5}{n - 2}$ for every $9 \le n \le 105$.
  - By this literature comparison, Mojarrad–Vlachos (2016) gave the smallest published concrete upper bound for every integer $9 \le n \le 105$, and our theorems strictly improve it across $9 \le n \le 105$.

## Module Structure

- `PlanarOrientationAndCupCapChains.lean`: determinant orientation predicate, general-position abscissa-ordered point configurations, cup/cap chain gluing, and convex polygon extraction.
- `ProjectiveRootAndResidualTransfer.lean`: extremal-line projective normalization and the balanced-plus-residual transfer `ES(n) ≤ C_n + D_n + 2` (`erdos_szekeres_le_balanced_add_residual_add_two`).
- `OrderedHypergraphDownSets.lean`: ordered `3`-uniform hypergraph `2`-colorings, Moshkovitz–Shapira bounding-box down-set bound, and the classical cap-cup bound (`planar_cap_cup_bound`).
- `Unrestricted4CapTheorem.lean`: Jineon Baek's unrestricted planar `4`-cap upper bound (`unrestricted_4cap_upper_bound`).
- `BlockCompressedResidualBounds.lean`: two-sided residual profile injection, general horizontal `4`-cap block threshold maps (`ValidBlockThresholdMap`, `missing_in_genBlock_ge`), and the `2`D antitone block-compressed general `ES(n)` upper bound (`erdos_szekeres_2d_block_compressed_upper_bound`).
- `NonagonWeightedBlockBound.lean`: pure-kernel `142`-block weighted certificate proving `D_9 ≤ 517` and `ES(9) ≤ 1443` (`erdos_szekeres_9_le_1443`).
- `Questions.lean`: `@[open_question, search_keys ...]` registration of settled advances and open frontier conjectures.
