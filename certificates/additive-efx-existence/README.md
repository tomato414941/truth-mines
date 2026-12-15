# Additive EFX Existence & Exact Multiplicity Certificates (`additive-efx-existence`)

Deterministic Python verification suite accompanying [`TruthMines/AdditiveEFX`](../../TruthMines/AdditiveEFX/README.md).

## What `verify.py` Verifies

1. **Exact Monotonicity Branch-and-Bound vs. Exhaustive $n^m$ Brute-Force Equivalence (`IsEFX0` vs. `IsEFXPos`)**:
   - Cross-validates `enumerate_efx0_bnb` against full $n^m$ brute-force enumeration across seeded nonnegative profiles (including zero-valued goods) on $(3, 4), (3, 5), (4, 5), (4, 6)$.
   - Certifies strict separation between strong zero-tolerant $\mathrm{EFX}_0$ (where zero-valued goods $v_i(g) = 0$ remain removable) and positive-good $\mathrm{EFX}_+$.
2. **Closed-Form Universal Count-$n$ Sharpness (`sharpPosProfile(n, m)`)**:
   - Evaluates the exact Lean 4 construction `sharpPosProfile n m` across all $49$ parameter pairs $1 \le n \le 7$, $n + 1 \le m \le n + 7$ (up to $7 \times 14$), confirming strict positivity (`v[i][g] >= 1`) and exact set equality between all complete $\mathrm{EFX}_0$ allocations and the $n$ canonical floating-marker assignments `sharpAssign n m hn t` (`t = 0, ..., n - 1`).
3. **Binary-Weighted Tie-Free Perturbation (`binaryPerturbVal`)**:
   - Verifies strict subset-sum injectivity across all $2^m$ subsets under $v'_i(g) = 2^m v_i(g) + 2^g$ and reflection of every $\mathrm{EFX}_+$ allocation of $v'$ back to strong $\mathrm{EFX}_0$ for $v$.
4. **Counterexample Violation-Certificate Checker**:
   - Independently implements `verify_violation_certificate(v, cert)` mirroring `TruthMines.AdditiveEFX.not_exists_complete_efx0_iff_exists_violation_cert`.
5. **Open-Frontier Additive $\mathrm{EFX}_0$ Audits**:
   - Audits seeded instances in open additive regimes beyond `arXiv:2608.08590` ($4 \times 9$), excess-four ($m = n + 4$), and `hexagon:2612.00537v1` (three good types up to $4 \times 15$): $4 \times \{10, 11, 12\}$ (recording single-order sorted-ECE heuristic failures vs. exact $\mathrm{EFX}_0$ resolution), $5 \times \{10, 11\}$, and three-good-type $4 \times \{16, 18, 20\}$.

## Running

```sh
python3 -E -B -O tools/verify_certificates.py certificates/additive-efx-existence --tier standard
```
