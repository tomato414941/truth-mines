# Andrews–Curtis 26-Class Benchmark Collapses and Length-14 `Aut(F₂)` Ledgers

This certificate family pairs with `TruthMines/AndrewsCurtisConjecture/` to provide independent,
zero-dependency atomic move replay (`AC1` inversion, `AC2` right multiplication, single-generator
`AC3` conjugation) and finite benchmark accounting across the 550 unsolved Miller–Schupp
presentations and 261 open equivalence classes of Fagan, Tarquini, Shehper, Gukov et al.
(*The Two-Hump Problem*, ICML 2026, `arXiv:2606.21611`, Tables 2–3):

1. **Table-2 / Table-3 Benchmark Accounting**:
   - Checks all 550 unsolved cells `(n, w)` (`1 ≤ n ≤ 7`, `1 ≤ |w| ≤ 7`, `exp_x(w) = 0`) against
     all 261 Table-3 minimal representatives and exact per-class occurrence counts.
2. **26 Independent Cross-Class Collapses (`261 → 235` Open Classes, Certified on Both Table 2 and Table 3)**:
   - Replays 39,248 atomic `AC1`/`AC2`/`AC3` moves across `collapses_26` certifying 20 `BS(n, n + 1)`
     transvection collapses (Theorem 1), 2 parametric `P₁(n) ~_{AC} P₆(n)` collapses at `n = 6, 7`
     (`22_3 → 22_2`, `24_3 → 24_2`; Theorem 3), and 4 parametric `P₂(n) ~_{AC} P₅(n)` collapses at
     `n = 4, 5, 6, 7` (`18_3 → 18_1`, `20_3 → 20_1`, `22_4 → 22_1`, `24_4 → 24_1`; Theorem 5).
   - Independently replays 57,766 atomic `AC1`/`AC2`/`AC3` moves across `table3_collapses_26`
     **directly between Fagan et al.'s canonical Table-3 minimal representatives `(r1, r2)`**,
     verifying the same acyclic union-find rank reduction by 26 (`261 → 235`) without relying on
     unpublished Table-2-to-Table-3 reductions.
3. **137-Move Atomic Single-Generator Peak-27 Certificate (`p2_raw_atomic_peak_27`)**:
   - Replays the 137 elementary single-generator `AC1`/`AC2`/`AC3` moves transforming
     `("xxxYXXY", "xyyXYYY") → ("xyyxYYY", "xxxyXXY")`, checking `max(|r₀|, |r₁|) ≤ 14` and
     `|r₀| + |r₁| ≤ 27` at every single atomic step.
4. **Hardcoded Length-14 `{autTransvectionX, autSwap}` `Aut(F₂)` Generator Ledgers**:
   - Enforces hardcoded canonical relator pairs for `14_1` (`millerSchuppP2 2`) and `14_2`
     (`solitarBurnsMacedonska 2 2`) together with hardcoded generator images
     `autTransvectionX = ("xy", "y")` and `autSwap = ("y", "x")`, and replays all four atomic
     `AC1`/`AC2`/`AC3` generator sequences.
