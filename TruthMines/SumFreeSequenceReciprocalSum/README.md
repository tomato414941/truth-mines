# World-Record Upper Bounds on Erdős's Sum-Free Sequence Reciprocal Sum Constants

This directory contains a pure-kernel Lean 4 formalization establishing unconditional new upper-bound records on **Erdős's Sum-Free Sequence ($A$-Sequence) Reciprocal Sum Constant** (`sumFreeReciprocalConstant`, posed by P. Erdős in 1962; R. K. Guy *Unsolved Problems in Number Theory* §E28; S. R. Finch *Mathematical Constants* §2.20) and its restricted variant $a_1 \ge 2$ (`sumFreeReciprocalConstantGe2`).

A set of positive integers $A \subseteq \mathbb{N}^+$ (or strictly increasing sequence $1 \le a_1 < a_2 < \cdots$) is **sum-free** (an **$A$-sequence**) if no element of $A$ is the sum of two or more distinct elements of $A$:

$$R = \sup \left\{ \sum_{a \in A} \frac{1}{a} \;\middle|\; A \subseteq \mathbb{N}^+ \text{ is sum-free} \right\}, \qquad R_{a_1 \ge 2} = \sup \left\{ \sum_{a \in A} \frac{1}{a} \;\middle|\; A \subseteq \mathbb{N}_{\ge 2} \text{ is sum-free} \right\}.$$

## Headline Theorems

* **Global upper bound (`sumFreeReciprocalConstant_le_67_div_25`, `finsetReciprocalSum_lt_67_div_25`)**:
  $$R \le \frac{67}{25} = 2.68 \qquad \left(\text{and } \sum_{x \in F} \frac{1}{x} < \frac{67}{25} \text{ for every finite sum-free } F \subseteq \mathbb{N}^+\right),$$
  improving the standing 11-year record $R < 2.8570$ of Shi-Chun Yang (*Bull. Aust. Math. Soc.* 91(3), 2015, pp. 380–386) by $0.177$, as well as J. D. Wu (2014, $< 2.909$), Y.-G. Chen (*Sci. China Math.* 56, 2013, $< 3.007$), E. Levine and J. O'Sullivan (*Acta Arith.* 34, 1977, $< 4$), and P. Erdős (*Mat. Lapok* 13, 1962, $< 103$).
* **Restricted ($a_1 \ge 2$) upper bound (`sumFreeReciprocalConstantGe2_le_43_div_20`, `finsetReciprocalSum_ge2_lt_43_div_20`)**:
  $$R_{a_1 \ge 2} \le \frac{43}{20} = 2.15 \qquad \left(\text{and } \sum_{x \in F} \frac{1}{x} < \frac{43}{20} \text{ for every finite sum-free } F \subseteq \mathbb{N}_{\ge 2}\right),$$
  improving J. D. Wu (2014, $R_{a_1 \ge 2} < 2.526$) by $0.376$ and closing over $81\%$ of the open gap $(2.0648, 2.526]$ above H. L. Abbott's (*Acta Arith.* 48, 1987) lower bound $2.0648$.
* **Universal summability, infinite doubling completion, and finite non-attainment (`summable_and_setReciprocalSum_le`, `isPositiveSumFreeSet_sumFreeDoublingCompletion`, `finsetReciprocalSum_lt_sumFreeReciprocalConstant`, `sumFreeReciprocalConstant_eq_sSup_finset`)**:
  Every positive sum-free set $A \subseteq \mathbb{N}^+$ has summable reciprocals bounded by $67/25$. Every finite positive sum-free set $K$ extends via $\{2^m \max(2, 1 + \sum_{x \in K} x) \mid m \in \mathbb{N}\}$ to an infinite positive sum-free set with strictly larger reciprocal sum, proving that no finite sum-free set attains $R$ or $R_{a_1 \ge 2}$ and that $R$ and $R_{a_1 \ge 2}$ equal their respective finite-set suprema.

## Proof Architecture

1. **Prefix Subset-Sum Difference-Clique Growth & Levine–O'Sullivan Pairwise Counting (`CliqueAndChainBounds.lean`)**:
   * **Difference-clique growth (`clique_growth_bound`)**: Given a prefix $\{x_1 < \dots < x_k\}$ and a finite offset set $D \subseteq [0, \mathrm{span}]$ whose pairwise differences $d_2 - d_1$ ($d_1 < d_2$) are non-empty subset sums of $\{x_1, \dots, x_k\}$, the $|D|$ shifted sets $(A_{\ge k+1} + d)$ ($d \in D$) are pairwise disjoint inside $[x_{k+1}, x_n + \mathrm{span}]$, forcing $|D| \cdot n + x_{k+1} \le x_n + |D| \cdot k + \mathrm{span} + 1$ (and for $D = \{0, x_1\}$, $2 n \le x_n + 2$ for all $n$).
   * **Levine–O'Sullivan pairwise difference bound (`levine_osullivan_growth_bound`)**: For any $1 \le k \le n$, the $\binom{k}{2} + k(n - k)$ pairwise differences $x_j - x_i$ ($i \le k$, $i < j \le n$) are distinct elements of $[1, x_n - 1] \setminus \{x_1, \dots, x_{n-1}\}$, yielding $(k + 1) n \le x_n + (k - 1) x_k + k(k + 3)/2$.
   * **$2A$-chain doubling repulsion (`chain_exclusion_card_bound`)**: Partitioning $[1, 2R]$ into odd-seed dyadic progressions $u, 2u, 4u, \dots$ and pairing elements via $a + b \notin A$ yields the three-regime piecewise linear counting cap $|A \cap [1, 2R]| \le \min(R + 1,\; \lfloor \frac{1}{3}(4R + 2|A \cap [1, R]|) \rfloor)$ (`two_mul_countUpTo_le`, `three_mul_countUpTo_two_mul_le`), driving the $(33/32, 17/16)$ floor-grid crossing stage (`oneStageCostWords`) and the geometric dyadic tower remainder $\le 11/1920$ (`dyadicTowerRem = 5729167` at scale $10^9$).
2. **Centered Telescoping & Multi-Stage Packed-Stream Envelope Verifier (`CertificateChecker.lean`, `BranchAndBoundSoundness.lean`)**:
   * **Zero-bignum centered reciprocal telescoping**: Over affine lower-bound segments $x_n \ge a n + c - d$, centered Padé telescoping $(33/32)^L$ is verified in pure `Nat` without bignum exponentiation via $2 \cdot 32^{23} < 33^{23}$ and the 23-entry floor table `pow33Ratio1024` (`checkPow33_32_sound`).
   * **512-bit `ChunkTree` word stream**: Certificate witnesses are packed into balanced binary trees of 512-bit (`16` $\times$ 32-bit word) integer leaves, popped in $O(1)$ amortized shifts via `WordStream` and checked with structural `List Unit` recursion (`0` `Nat.brecOn`, `0` `native_decide`, `0` `sorry`).
3. **Sharded Pareto Envelope Templates & Prefix Branch-and-Bound Certificates (`RestrictedTemplates1..16`, `RestrictedTreeCert`, `GlobalTemplates1..48`, `GlobalTreeSlice1..21`, `GlobalTreeCert`)**:
   * **Restricted ($a_1 \ge 2$, `target = 2150000000`)**: `479` verified Pareto tail templates across 16 shards plus a `1,674`-leaf prefix branch-and-bound tree.
   * **Global ($a_1 \ge 1$, `target = 2680000000`)**: `2,170` verified Pareto tail templates across 48 shards plus a `19,652`-leaf prefix branch-and-bound tree decomposed compositionally across 21 prefix-slice shards via `GlobalSliceChecker` and `GlobalSliceSoundness`.

## Verification

Run:

```bash
lake build TruthMines.SumFreeSequenceReciprocalSum.Questions
```

to verify all template shards, prefix-tree slices, soundness proofs, infinite-set lifting theorems, and `#frontier` declarations in Lean 4's pure kernel.
