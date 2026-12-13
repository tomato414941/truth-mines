# Mixed Loneliness Parameter Spaces in the Lonely Runner Conjecture (`TruthMines.LonelyRunnerMixedThresholds`)

Pure-kernel Lean 4 formalization resolving **Open Questions 2, 3 ($k = 3$), 4, and 5 ($k = 2$ characterization and $k \ge 3$ separation)** of Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*, [`arXiv:2605.27941v1`](https://arxiv.org/abs/2605.27941) (May 27, 2026), Section 5, pp. 14–15.

## Mathematical Setting

For $k \ge 1$ moving runners with pairwise distinct positive integer speeds $s = (s_0, \dots, s_{k-1}) \in \mathbb{Z}_{>0}^k$ relative to a stationary runner at the origin on $\mathbb{R}/\mathbb{Z}$, a threshold vector $d \in (0, 1/2]^k$ belongs to the **mixed loneliness parameter space** $\mathrm{MLPS}_k$ (`mixedLonelinessParamSpace k`, Jensen Definition 2) if for every distinct positive speed tuple $s$ there exists $t \in \mathbb{R}$ such that $\|s_i t\|_{\mathbb{Z}} \ge d_i$ for all $0 \le i < k$. In the **shifted mixed loneliness parameter space** $\mathrm{SMLPS}_k$ (`shiftedMixedLonelinessParamSpace k`, Jensen Section 5, Question 5), such a time $t \in \mathbb{R}$ is required to exist uniformly for all real phase shifts $\alpha \in \mathbb{R}^k$ ($\|s_i t + \alpha_i\|_{\mathbb{Z}} \ge d_i$).

## Headline Theorems

All internal measure-theoretic, 2D periodic-convolution, Bézout-grid, and interval-overlap helpers are marked `private`; only the six qualifying headline theorems below (plus the `Questions.lean` open-question registry) are exported.

| Module | Public Theorem | Statement & Resolution |
| :--- | :--- | :--- |
| `NonFiniteDetermination.lean` | `mlps_not_finitely_determined` | **Resolves Jensen Question 4 negatively for all $k \ge 3$**: for every $k \ge 3$ and every finite family $F$ of $k$-tuples of speeds, there exists $d \in (0, 1/2]^k \setminus \mathrm{MLPS}_k$ satisfying mixed loneliness on every distinct-speed tuple $s \in F$. |
| `BoundaryConvexHull.lean` | `classical_lrc_three_in_convexHull_other_boundary` | **Resolves Jensen Question 3 affirmatively at $k = 3$**: the three permutations of $(13/36, 7/36, 7/36)$ lie in $\mathrm{MLPS}_3$, belong both to the coordinatewise upper boundary (`IsCoordUpperBoundary`) and to the topological boundary `frontier (mixedLonelinessParamSpace 3)`, are distinct from $c_3 = (1/4, 1/4, 1/4)$, and have centroid $c_3 \in \mathrm{convexHull}\,\mathbb{R}\,\{b_1, b_2, b_3\}$ (contrasting with $k = 2$, where $c_2 = (1/3, 1/3) \notin \mathrm{convexHull}\,\mathbb{R}\,(\mathrm{MLPS}_2 \setminus \{c_2\})$). |
| `StaircaseAndShiftedSpaces.lean` | `mlps_not_finite_union_of_convex` | **Resolves Jensen Question 2 (part 2) negatively for all $k \ge 3$**: for every $k \ge 3$ and every finite family $F$ of convex subsets of $\mathbb{R}^k$, $\mathrm{MLPS}_k \ne \bigcup_{C \in F} C$, proved via an infinite staircase $\{p_m^{(k)}\}_{m \ge 4} \subset \mathrm{MLPS}_k$ whose pairwise segments leave $\mathrm{MLPS}_k$ on $(1, 2m+1, 2, \dots)$. |
| `StaircaseAndShiftedSpaces.lean` | `mlps_not_convex` | **Resolves Jensen Question 2 (part 1) negatively for all $k \ge 3$**: $\mathrm{MLPS}_k$ is non-convex for every $k \ge 3$. |
| `StaircaseAndShiftedSpaces.lean` | `smlps_two_eq_mlps_two` | **Resolves Jensen Question 5 at $k = 2$**: $\mathrm{SMLPS}_2 = \mathrm{MLPS}_2 = \{d \in (0, 1/2]^2 \mid 2 d_0 + d_1 \le 1 \land d_0 + 2 d_1 \le 1\}$. |
| `StaircaseAndShiftedSpaces.lean` | `smlps_strict_ssubset_mlps` | **Resolves Jensen Question 5 separation for all $k \ge 3$**: $\mathrm{SMLPS}_k \subsetneq \mathrm{MLPS}_k$ for every $k \ge 3$, witnessed by $p_4^{(k)} \in \mathrm{MLPS}_k \setminus \mathrm{SMLPS}_k$ at speeds $(2, 1, 3, 4, \dots, k)$ and shifts $(0, 1/4, 1/4, 0, \dots, 0)$. |

## Verification

Verified against the Lean 4 kernel with `0 sorry`, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
