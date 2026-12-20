> Draft. `rank_extraction` and `save_last` are target types. The proofs of these two statements are in progress.

# Saving the last proposal in KPT interpolation

## External question

Krajíček's [*A limitation on the KPT interpolation*](https://doi.org/10.23638/lmcs-16%283:9%292020), Definition 1 and Theorem 2, rules out a **constant** number of proposals under an average-case hypothesis on a disjoint NP pair with short disjointness proofs. In [*On NP ∩ coNP proof complexity generators*](https://lmcs.episciences.org/18158), §1, the corresponding problem with no shared atoms is DDP. The successful proposal counts as a round.

How much can one save over trying all $m$ candidates? The finite reduction below gives a family where **saving even the last proposal** on every promised input would suffice to separate the original pair by a polynomial-size circuit. For arbitrary rank events the baseline is the uniform rank, with an explicit bound on the advantage. The distribution of the public instances can depend on the student size bound.

The general student–teacher round hierarchies of Krajíček, Pudlák and Sgall and [Ježil and Tsintsilidas](https://arxiv.org/abs/2602.19934), Theorems 1.3–1.5, concern unrestricted total search relations. The feature here is the alphabet of exactly $m$ possible proposals, realized as the $m$ disjuncts of a short proved formula, and the reduction of the **entire rank law** to one-input binary tests.

## The two finite statements

Write $s=m-1$. Give the student a public $s$ by $m$ table over $X$. Each entry has a binary label and a private witness. Row $j$ owns candidate $c$ if its labels are positive at $c$ and negative everywhere else. On a permutation input, a permutation $σ$ puts $σ(0)$ aside and gives row $j$ the owner $σ(j+1)$. A wrong proposal receives the row number and its full vector of witnesses. The correct candidate is the omitted one.

* [Model.lean](Model.lean) describes an adaptive student. Its rank permutation (candidate to zero-based time) records its run. The `plays` equation checks every move from just the earlier transcript and public table. The student can depend on the entire public input from the start. No uniformity, running-time restriction or correctness assumption is imposed on the rank-distribution theorem.
* In [Extraction.lean](Extraction.lean), `rank_extraction` uses a uniform permutation and independent samples at all cells, each from the designated class distribution. The two distributions can be any images of a common finite uniform seed. For every set $D$ of ranks,
  $$\Pr[R\in D]\ \le\ |D|/m + (m-1)\delta,$$
  where $R$ is the omitted candidate's rank and $\delta$ bounds the positive-minus-negative acceptance gap of every `test`. Apply this to the complement to bound the absolute difference. A test uses one input, a fixed table with one cell replaced by that input, a fixed vector of replies, two named candidates, and a subset of $2m$ possible outcomes. There are also two constant tests. The test takes **no label or witness function**. In particular, a student using $k$ distinct proposals can hit with probability at most $k/m+(m-1)\delta$.
* `save_last` assumes only that on every permutation input the missing candidate is proposed within $s$ attempts. If $0<|X|\le 2^n$ and $s\ge 1$, a strict majority of exactly $2(K^2-1)(n+1)$ fixed-context tests agrees with the label on **every** input, where $K=2(s(s+1)+1)$. [Boost.lean](Boost.lean) implements the integral reweighting step. The result is unconditional, with no assumed hard distribution.

The normalization to distinct proposals is lossless. Simulate any repeats using the reply already stored for that candidate. Append the unused candidates in a fixed order after success or timeout. This is a total deterministic procedure on arbitrary reply vectors, with a timeout on the original run. It finds the right answer no later on the promised game. A fixed exhaustive order always succeeds by proposal $m$. Randomness can be fixed before applying the rank bound, then averaged.

## Why the full rank distribution is controlled

Let $h$ be the indicator of $D$. Write $u_i$ for the mean of $h$ on ranks $i,\ldots,m-1$, set $u_m=1/2$, and put $w_i=u_i-u_{i+1}$. These differences are in $[-1/2,1/2]$. Fix a permutation and a run. Compare the omitted candidate $a$ with the owner $b$ of row $j$. Score $+w_i$ when $a$ is proposed first at time $i$ and $-w_i$ when $b$ is proposed first at time $i$. If $a$ has rank $r$, the sum over rows is

$$ (m-1-r)w_r-\sum_{i<r}w_i=h(r)-|D|/m. $$

The first comparison requires no reply from either $a$ or $b$. Replace the positive cell in row $j$ by a negative sample, obtaining an all-negative row. Resampling just that cell and fixing everything else bounds the mean score change by $\delta$. To see this for signed scores, shift by $1/2$ and use the subset of outcomes with positive probability difference. One fixed context works for both samples. Replies for other rows are unchanged, while those for the two compared candidates can be arbitrary.

On the all-negative row, swapping the omitted candidate and the owner leaves the public table identical and preserves every reply needed before the comparison. It reverses the sign. Thus the reference scores cancel over all permutations, separately for each row. Summation gives the rank bound, with no loss exponential in the number of proposals.

For the majority result, suppose some nonzero integral weighting admits no test of accuracy greater than $(K+1)/(2K)$. Both classes have weight at least $(K-1)/(2K)$ of the total by the constant tests. Conditioning the weighting on each class gives acceptance gaps at most $2/(K-1)$. Since $2s/(K-1)<1/(s+1)$, the rank bound forbids success probability one on the first $s$ proposals. Hence a weak predictor exists for every weighting, and integral boosting applies.

## Application to propositional proof systems

The following standard encoding and asymptotic interpretation are mathematical arguments outside the Lean statement. Fix disjoint NP sets $U,V$ and polynomial-time verifiers for negative and positive membership respectively. At length $n$ use $X=U_n\cup V_n$ and fix any one certificate per instance. Choose polynomially bounded $m=m(n)\ge 2$.

For a public table of arbitrary $n$-bit strings, disjunct $A_c$ asserts that **no** row owns $c$. For each row use a separate block of private variables for the conjunction of the $m$ membership checks required for ownership, including their computation records. Negate each row conjunction and conjoin the negations. All blocks belonging to different disjuncts are disjoint. Specialize the public inputs to constants for DDP. Invalid rows may own nothing. No row can own two different candidates, by disjointness at a cell where the signs differ. The disjunction of the $m$ formulas is a tautology by the pigeonhole principle. On permutation inputs its unique tautological disjunct is the omitted one.

A falsifying assignment for a wrong proposal can be generated from the row number and that row's certificates. Compute the verification records for that block and fill all other blocks with zeros. A normalized student from the disjunction game therefore induces the student above, even if it reads all bits of the counterassignment. The proof supplied to the student must also be available without a hidden witness. There are two ways to ensure this.

1. For a strong proof system in the sense of §1 of the 2026 paper, add the polynomial-time recognizable family of these tautologies to Extended Frege. Include the public table and dimensions as a syntactic tag (a conjunction of constants evaluating to true inside each disjunct suffices, using two distinct encodings of true). Regenerate and compare the whole formula. A one-line axiom proof is available from the public input.
2. For the shared-input game, suppose the proof system has polynomial-size proofs of the disjointness formulas and supports polynomial-size Frege reasoning and the required substitutions. Use [Buss's polynomial-size Frege proofs of the pigeonhole principle](https://doi.org/10.2307/2273826), substituting the private ownership conjunctions for the pigeon-to-hole variables. Each collision is ruled out by the corresponding disjointness proof. One proof per length can be included as advice. For DDP, use systems supporting efficient specialization of this proof to public constants. No such Frege simulation is assumed for the weakest systems in the 2020 theorem.

A polynomial-size student yields polynomial-size tests. A fixed context has polynomial length, the rank can be computed by running the student with the fixed replies for at most $m$ distinct proposals, and membership in the outcome set is a table lookup. The majority length is polynomial in $n,m$. Thus if the pair has **no** P/poly separator, every polynomial-size student needs all $m$ proposals on some inputs at infinitely many lengths. This includes the strong-system application to DDP. Conversely a separator labels all cells, arbitrarily completing the labels of invalid instances. Any missing candidate in the resulting ownership table is correct, giving a one-proposal nonuniform student for this family.

This conditional application proves no complexity-class separation. It concerns the stated family of short proofs and makes no general lower-bound claim for Extended Frege alone.
