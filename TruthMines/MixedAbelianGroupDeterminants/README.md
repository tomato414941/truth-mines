# Sub-Mossinghoff–Pinner Full-Tail Group Determinant Bounds for Mixed Abelian `p`-Groups

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) directly improving the full-tail upper bounds on
integer group determinant sets $S(G)$ of mixed abelian $p$-groups $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$,
$\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s}$, and $\mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n - 1}$ from:

- **Michael J. Mossinghoff and Christopher Pinner**, *The integer group determinants for
  $\mathbb{Z}_p^n$*, `arXiv:2609.21224v1` (September 18, 2026), `https://arxiv.org/abs/2609.21224`
  (Theorems 3.2(i) and 3.3, Equations (14) and (22)).

## Main Results & Comparison with `arXiv:2609.21224v1`

Let `groupDetSet G` denote the set $S(G) = \{\det(v(g - h))_{g, h \in G} : v \in \mathbb{Z}^G\}$
of genuine integer group determinants of a finite additive group $G$ (satisfying
$S(G) \subseteq S_0(G)$, so every full-tail inclusion $p^e \mathbb{Z} \subseteq S(G)$ immediately
holds for $S_0(G)$).

| Group $G$ | Prior bound (`arXiv:2609.21224v1`) | New bound (`TruthMines.MixedAbelianGroupDeterminants`) | Exponent gain |
| :--- | :--- | :--- | :--- |
| $\mathbb{Z}_{5^t} \times \mathbb{Z}_5$ ($t \ge 2$) | $5^{10 t + 2}\mathbb{Z} \subseteq S_0(\mathbb{Z}_{5^t} \times \mathbb{Z}_5)$ (**Thm 3.2(i)**, $p = 5$) | $5^{10 t - 1}\mathbb{Z} \subseteq S(\mathbb{Z}_{5^t} \times \mathbb{Z}_5)$ (`zmod_pow_prod_zmod_full_tail_five`) | $3$ ($19 < 22$ at $t = 2$, $29 < 32$ at $t = 3$) |
| $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$ (all primes $p \ge 7$, $t \ge 2$) | $p^{2 t p + 2}\mathbb{Z} \subseteq S_0(\mathbb{Z}_{p^t} \times \mathbb{Z}_p)$ (**Thm 3.2(i)**) | $p^{2 t p - p + 5}\mathbb{Z} \subseteq S(\mathbb{Z}_{p^t} \times \mathbb{Z}_p)$ (`zmod_pow_prod_zmod_full_tail_ge_7`) | $p - 3 \ge 4$, regular & irregular ($26 < 30$ at $p = 7$, $38 < 46$ at $p = 11$, $116 < 150$ at irregular $p = 37$) |
| $\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s}$ (all primes $p \ge 7$, $t, s \ge 2$) | $p^{2 t p^s + 2 s}\mathbb{Z} \subseteq S_0(\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s})$ (**Thm 3.3 / Eq. (14)**) | $p^{p^{s - 1}(2 t p - p + 5) + 2(p^{s - 1} - 1)/(p - 1)}\mathbb{Z} \subseteq S(\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s})$ (`zmod_pow_prod_zmod_pow_full_tail_ge_7`) | $> p^{s - 1} + 2 s$ (strictly below even the single-point exponent $2 t p^s$: $184 < 200$ on $\mathbb{Z}_{49}^2$, $420 < 488$ on $\mathbb{Z}_{121}^2$) |
| $\mathbb{Z}_{5^t} \times \mathbb{Z}_{25}$ ($t \ge 2$) | $5^{50 t + 4}\mathbb{Z} \subseteq S_0(\mathbb{Z}_{5^t} \times \mathbb{Z}_{25})$ (**Thm 3.3 / Eq. (14)**, $p = 5, s = 2$) | $5^{50 t + 2}\mathbb{Z} \subseteq S(\mathbb{Z}_{5^t} \times \mathbb{Z}_{25})$ (`zmod_pow_prod_zmod25_full_tail_five`) | $2$ ($102 < 104$ on $\mathbb{Z}_{25}^2$) |
| $\mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n - 1}$ ($p \ge 7, t \ge 2, n \ge 3$) | $p^{2 t p^{n - 1} + e_{\mathrm{sub}}}\mathbb{Z}$ (**Eq. (22)** / Thm 3.2(i) + Thm 2.3) | $p^{p^{n - 2}(2 t p - p + 5) + 2(p^{n - 2} - 1)/(p - 1)}\mathbb{Z} \subseteq S(\mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n - 1})$ (`zmod_pow_prod_elemAbelian_full_tail_ge_7`) | $> p^{n - 2} + e_{\mathrm{sub}}$ for every $e_{\mathrm{sub}} \ge 0$ |
| $\mathbb{Z}_{5^t} \times \mathbb{Z}_5^{n - 1}$ ($t \ge 2, n \ge 3$) | $5^{10 t \cdot 5^{n - 2} + e(\mathbb{Z}_5^{n - 1})}\mathbb{Z}$ (**Eq. (22)**, $e(\mathbb{Z}_5^{n - 1}) \ge 5^{n - 2} + 2 \cdot 5^{n - 3} + 3$ by Thm 2.1) | $5^{10 t \cdot 5^{n - 2} + 2(5^{n - 2} - 1)/4}\mathbb{Z} \subseteq S(\mathbb{Z}_{5^t} \times \mathbb{Z}_5^{n - 1})$ (`zmod_pow_prod_elemAbelian_full_tail_five`) | $\ge \frac{1}{2} 5^{n - 2} + 2 \cdot 5^{n - 3} + \frac{7}{2}$ ($102 < 108$ on $\mathbb{Z}_{25} \times \mathbb{Z}_5^2$) |

## Module Architecture

1. **`CyclicPowerExtensionTransfer.lean`** — *Universal Index-$p$ Cyclic-Power Extension Transfer*:
   - Defines the coset bijection `cyclicPowerStepEquiv` between $(G_0 \times \mathbb{Z}_{p^r}) \times \mathbb{Z}_p$
     and $G_0 \times \mathbb{Z}_{p^{r + 1}}$ and the lifted transfer family `cyclicPowerStepVec`.
   - Proves carry cancellation on all off-diagonal coset differences (`cyclicPowerStepVec_sub_equiv`),
     showing via `Matrix.det_reindex_self` that the group matrix on $G_0 \times \mathbb{Z}_{p^{r + 1}}$
     is permutation-similar to the direct-product transfer matrix (`groupDet_cyclicPowerStepVec_eq`:
     $\Theta(w_k) = k p^2 \Theta(v_1)^p$, with `sum_cyclicPowerStepVec_one` preserving augmentation
     matching at $k = 1$).
   - Iterates to prove `exists_augmentation_matched_witness_prod_zmod_pow` and
     `full_tail_prod_zmod_pow_of_witness`: any augmentation-matched witness on $G_0 \times \mathbb{Z}_p$
     with determinant $p^{e_1}$ induces
     $p^{p^{s - 1} e_1 + 2(p^{s - 1} - 1)/(p - 1)} \mathbb{Z} \subseteq S(G_0 \times \mathbb{Z}_{p^s})$
     for every $s \ge 2$.

2. **`MixedQuotientFourierReduction.lean`** — *Quotient-Pullback Fourier Reduction
   $\mathbb{Z}_{p^t} \times \mathbb{Z}_p \to \mathbb{Z}_p \times \mathbb{Z}_p$*:
   - Proves characteristic-zero character-product diagonalization `groupDet_prod_zmod_eq_prod_fourier`
     on $\mathbb{Z}_N \times \mathbb{Z}_M$ for arbitrary positive $N, M$.
   - Defines `mixedPullbackVec p t F` representing $(1 - X) + \pi^*(F)$ on
     $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$ and `mixedCompanionRank2Vec p t F` representing
     $(1 - X) + p^{t - 1} F$ on $\mathbb{Z}_p \times \mathbb{Z}_p$, proving exact augmentation
     preservation (`sum_mixedPullbackVec`, `sum_mixedCompanionRank2Vec`) and the block-Fourier
     determinant reduction `groupDet_mixedPullbackVec_eq`:
     $\Theta(\mathrm{mixedPullbackVec}\ p\ t\ F) = p^{(t - 1)p} \Theta(\mathrm{mixedCompanionRank2Vec}\ p\ t\ F)$.

3. **`FrobeniusGroupRingLinearization.lean`** — *Frobenius Slope Linearization and Pointwise
   Lucas-Absorption Realization*:
   - Formalizes the group ring `CycGroupRing p` ($\mathbb{Z}[\mathbb{Z}_p]$) and proves the
     group-ring Frobenius binomial expansion `CycGroupRing.frobenius_pow_iter` and $p^{t - 1}$-linearization
     `CycGroupRing.linearize_pow_exp`: for $w_0 = 1 + p d_0$, $w_0^{p^{t - 1}} = 1 + p^{t - 1}(w_0 - 1) + p^t r_t(d_0)$.
   - Constructs the single-generator norm-$1$, augmentation-$1$ unit `baseSlopeUnit`
     ($u = (1 + z + q_p(2) p)(1 + z)^{-1} - q_p(2) p$, proving `cycAug_baseSlopeUnit` and
     `prod_cycEval_baseSlopeUnit`) and its exact Witt remainder `baseSlopeDeriv` (`baseSlopeDeriv_spec`:
     $d_0(r) \equiv \frac{(-1)^r}{2 r} - c_0 \pmod p$ for $r \ne 0$ via Lucas's theorem),
     eliminating the irregular Bernoulli index $r_p$ entirely for all primes $p \ge 5$.
   - Proves `exists_frobenius_slope_family`, `exists_mixed_zmod5_vec` ($5^{10 t - 1} k$ on
     $\mathbb{Z}_{5^t} \times \mathbb{Z}_5$ via the norm-$k$ vertical multiplier $-Y^{1 - k}$),
     and `exists_mixed_zmod_ge7_vec` ($p^{2 t p - p + 5} m$ on $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$
     for all primes $p \ge 7$ via cubic $(1 - Y)^3$ absorption on the vertical line).

4. **`MixedAbelianFullTailBounds.lean`** — *Sub-Mossinghoff–Pinner Full-Tail Theorems and Strict
   Exponent Comparisons*:
   - Rank-$2$ mixed bounds: `zmod_pow_prod_zmod_full_tail_five`,
     `exists_zmod_pow_prod_zmod_witness_five`, `zmod_pow_prod_zmod_full_tail_ge_7`,
     `exists_zmod_pow_prod_zmod_witness_ge_7`,
     `mixedRank2Exponent_five_lt_mossinghoffPinner`, and
     `mixedRank2Exponent_ge7_lt_mossinghoffPinner`.
   - Two-factor $\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s}$ bounds:
     `zmod_pow_prod_zmod_pow_full_tail_ge_7`, `twoFactorExponent_ge7_lt_mossinghoffPinner`,
     `zmod_pow_prod_zmod_pow_full_tail_five`, and `zmod_pow_prod_zmod25_full_tail_five`.
   - Higher-rank $\mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n - 1}$ bounds:
     `zmodPowProdElemAbelianSplitAddEquiv`, `zmod_pow_prod_elemAbelian_full_tail_ge_7`,
     `mixedElemAbelianGe7Exponent_lt_eq22`, `zmod_pow_prod_elemAbelian_full_tail_five`, and
     `mixedElemAbelian5Exponent_lt_eq22`.

5. **`Questions.lean`** — *Open Frontier Questions (`#frontier`)*:
   - `LinearSlopeMixedAbelianFullTailQuestion`: whether $p^{t p + C_p}\mathbb{Z} \subseteq S(\mathbb{Z}_{p^t} \times \mathbb{Z}_p)$
     holds with $C_p$ independent of $t$ for all primes $p \ge 5$ (matching the leading $t p$ slope
     of Theorem 3.1's divisibility floor $t p + 3$).
   - `ZMod25ProdZ5FullTailImprovementQuestion`: whether $5^e \mathbb{Z} \subseteq S(\mathbb{Z}_{25} \times \mathbb{Z}_5)$
     holds for some $e < 19$ (between Theorem 3.1's lower bound $13$ and our $19$).
   - `ZMod27ProdZ3FullTailImprovementQuestion`: whether $3^e \mathbb{Z} \subseteq S(\mathbb{Z}_{27} \times \mathbb{Z}_3)$
     holds for some $e < 20$ (between Theorem 3.1's lower bound $11$ and Theorem 3.2(i)'s $20$).

## Verification

```bash
lake build TruthMines.MixedAbelianGroupDeterminants
python3 -E -B tools/verify_lean.py --compiled --allow-no-theorems TruthMines/MixedAbelianGroupDeterminants.lean TruthMines/MixedAbelianGroupDeterminants/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers
```
