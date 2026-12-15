# Andrews–Curtis 26-Class Benchmark Collapses and Peak-Checked Length-14 `Aut(F₂)` / Census Ledgers

This certificate family pairs with `TruthMines/AndrewsCurtisConjecture/` to provide independent,
zero-dependency atomic move replay (`AC1` inversion, `AC2` right multiplication, single-generator
`AC3` conjugation) with step-by-step single-relator, cyclic-total, and raw-total peak checks across
both the 550 unsolved Miller–Schupp presentations / 261 open equivalence classes of Fagan,
Tarquini, Shehper, Gukov et al. (*The Two-Hump Problem*, ICML 2026, `arXiv:2606.21611`, Tables 2–3)
and the 50 undecided length-14 presentations / 9 literal-AC blocks of Gaur's complete length-14
census (*Zenodo* `10.5281/zenodo.24035724`, `https://github.com/pragyaangaur/andrews-curtis-conjecture`,
November 2026):

1. **Table-2 / Table-3 Metadata Audit vs. Direct AC Equivalence Replays**:
   - Checks syntactic format, `1 ≤ n ≤ 7`, `1 ≤ |w| ≤ 7`, `exp_x(w) = 0`, and per-class occurrence
     counts across the 550 Table-2 cells and 261 Table-3 minimal representatives as transcribed in
     `collapses.json` from Tables 2–3 of `arXiv:2606.21611`. The open-class upper bound
     `261 → ≤ 235` is certified independently by direct atomic AC paths between the 261 transcribed
     Table-3 minimal representative pairs `(r1, r2)`.
2. **26 Independent Cross-Class Collapses (`261 → ≤ 235` Transcribed Table-3 Classes)**:
   - Replays 39,248 atomic `AC1`/`AC2`/`AC3` moves across `collapses_26` certifying 20 `BS(n, n + 1)`
     transvection collapses, 2 parametric `P₁(n) ~_{AC} P₆(n)` collapses at `n = 6, 7`
     (`22_3 → 22_2`, `24_3 → 24_2`), and 4 parametric `P₂(n) ~_{AC} P₅(n)` collapses at
     `n = 4, 5, 6, 7` (`18_3 → 18_1`, `20_3 → 20_1`, `22_4 → 22_1`, `24_4 → 24_1`) on explicit
     `MS(n, w)` pairs.
   - Independently replays 57,766 atomic `AC1`/`AC2`/`AC3` moves across `table3_collapses_26`
     **directly between the 261 Table-3 minimal representative pairs `(r1, r2)`** transcribed from
     Table 3 of `arXiv:2606.21611`, verifying an acyclic union-find rank reduction by 26 (`261 → 235`).
3. **Endpoint-Matched Peak Certificates on `14_1 = millerSchuppP2 2` (`p2_exact_cyclic_peak_21` and
   `p2_raw_atomic_peak_27`)**:
   - `p2_exact_cyclic_peak_21`: Replays 93 atomic `AC1`/`AC2`/`AC3` moves transforming
     `millerSchuppP2 2 = ("XyyxYYY", "XXXYxxY")` directly to
     `applyAut (autInvertX * autSwap * autInvertX) (millerSchuppP2 2) = ("yXXYxxx", "yyyxYYx")` with
     step-by-step caps `(max_single, max_cyc, max_raw) = (21, 21, 31)`, matching the closed-valley
     lower bound `≥ 21` (`exact_minimal_cyclicPeak_millerSchuppP2_two_autSwapInvertBoth`).
   - `p2_raw_atomic_peak_27`: Replays 137 atomic `AC1`/`AC2`/`AC3` moves transforming the distinct
     slot-swapped conjugate-inverted endpoints `("xxxYXXY", "xyyXYYY") → ("xyyxYYY", "xxxyXXY")`
     with step-by-step caps `(max_single, max_cyc, max_raw) = (14, 27, 27)`
     (`acEquivBoundedRaw_p2Raw_swap`).
4. **Peak-Checked Length-14 `{autTransvectionX, autSwap}` Outer-Generator and `X2` `D₆` Dihedral Ledgers**:
   - Replays all 6 hardcoded `{autTransvectionX, autSwap}` outer-generator ledgers on `14_1`
     (`millerSchuppP2 2`, including the 511-move `(21, 23, 33)` `autSwap` replay matching
     `matched_cyclicPeak_bounds_millerSchuppP2_two_autSwap`), `14_2` (`solitarBurnsMacedonska 2 2`),
     and `X1` (`length14CensusX1`), plus both hardcoded `D₆` dihedral reflection ledgers
     (`autTwistedReflectY_3` `(18, 23, 29)`, `autTwistedReflectX_1` `(19, 29, 29)`) on
     `X2 = T(1, 2; 3, 1)`, enforcing exact `(max_single_relator_length, max_cyclic_total_length,
     max_total_length)` caps at every atomic step (`--tamper l14-aut-peak`).
5. **Peak-Checked Direct Atomic Replay of All 5 Length-14 Census-Block Representative Collapses
   (`length14_census_collapses_5`)**:
   - Replays 163,309 atomic `AC1`/`AC2`/`AC3` moves with step-by-step `(max_single, max_cyc, max_raw)`
     caps flattening Gaur's secondary block representatives `X1_block2 → X1` (`393` moves,
     `(17, 21, 25)`), `X1_block3 → X1` (`307` moves, `(17, 19, 25)`), `X1_block4 → X1` (`443` moves,
     `(19, 19, 28)`), `X3_block2 → 14_1` (`160,861` moves, `(562, 661, 899)`), and
     `X4_block2 → 14_2` (`1,305` moves, `(30, 31, 45)`), reducing all 9 undecided literal-AC block
     representatives of Gaur (`10.5281/zenodo.24035724`) to **at most 4 literal `ACEquiv` classes**
     (`X1`, `X2`, `14_1`, `14_2`) and lowering Gaur's 18 undecided length-14 `~_{AC}` classes to
     **at most 7** (`c(14) ≤ 20 → c(14) ≤ 9` given Gaur's intra-block `~_{AC}` partition in
     `research/directions/resisters/round4/`).
