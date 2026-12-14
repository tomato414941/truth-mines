# Andrews–Curtis Benchmark Collapses and Length-14 `Aut(F₂)` Ledgers

This certificate family pairs with `TruthMines/AndrewsCurtisConjecture/` to provide independent,
zero-dependency atomic move replay (`AC1` inversion, `AC2` right multiplication, single-generator
`AC3` conjugation) and finite benchmark accounting across the 550 unsolved Miller–Schupp
presentations and 261 open equivalence classes of Fagan, Tarquini, Shehper, Gukov et al.
(*The Two-Hump Problem*, ICML 2026, `arXiv:2606.21611`, Tables 2–3):

1. **Table-2 / Table-3 Benchmark Accounting**:
   - Checks all 550 unsolved cells `(n, w)` (`1 ≤ n ≤ 7`, `1 ≤ |w| ≤ 7`, `exp_x(w) = 0`) against
     all 261 Table-3 minimal representatives and exact per-class occurrence counts.
2. **22 Independent Cross-Class Collapses (`261 → 239` Open Classes)**:
   - Replays 31,910 atomic `AC1`/`AC2`/`AC3` moves certifying 20 `BS(n, n + 1)` transvection
     collapses (Theorem 1) and 2 parametric `P₁(n) ~_{AC} P₆(n)` collapses at `n = 6` (`22_3 → 22_2`)
     and `n = 7` (`24_3 → 24_2`) (Theorem 3), plus direct atomic ledgers between the Table-3
     minimal representatives of `22_3 ↔ 22_2` and `24_3 ↔ 24_2`, and verifies acyclic union-find
     rank reduction by 22 (`261 → 239`).
3. **Length-14 `{autTransvectionX, autSwap}` `Aut(F₂)` Generator Ledgers**:
   - Replays atomic `AC1`/`AC2`/`AC3` move sequences realizing the generating pair
     `{autTransvectionX, autSwap}` of `NielsenAutF2` on both open length-14 classes `14_1`
     (`millerSchuppP2 2`) and `14_2` (`solitarBurnsMacedonska 2 2`).
