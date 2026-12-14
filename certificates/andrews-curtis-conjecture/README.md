# Andrews–Curtis 26-Class Benchmark Collapses and Length-14 `Aut(F₂)` / Census Ledgers

This certificate family pairs with `TruthMines/AndrewsCurtisConjecture/` to provide independent,
zero-dependency atomic move replay (`AC1` inversion, `AC2` right multiplication, single-generator
`AC3` conjugation) and finite benchmark accounting across both the 550 unsolved Miller–Schupp
presentations / 261 open equivalence classes of Fagan, Tarquini, Shehper, Gukov et al.
(*The Two-Hump Problem*, ICML 2026, `arXiv:2606.21611`, Tables 2–3) and the 50 undecided
length-14 presentations / 9 literal-AC blocks of Gaur's complete length-14 census
(*Zenodo* `10.5281/zenodo.24035724`, November 2026):

1. **Table-2 / Table-3 Metadata Audit vs. Direct AC Equivalence Replays**:
   - Checks syntactic format, `1 ≤ n ≤ 7`, `1 ≤ |w| ≤ 7`, `exp_x(w) = 0`, and per-class occurrence
     counts across the 550 Table-2 cells and 261 Table-3 minimal representatives as transcribed in
     `collapses.json` from Tables 2–3 of `arXiv:2606.21611`. (Note: the Table-2 cell-to-class
     assignment audit validates consistency with the transcribed Table-2 listing, whereas the open-class
     upper bound `261 → 235` below is certified independently by direct atomic AC paths between the
     261 transcribed Table-3 minimal representative pairs `(r1, r2)`.)
2. **26 Independent Cross-Class Collapses (`261 → 235` Transcribed Table-3 Classes)**:
   - Replays 39,248 atomic `AC1`/`AC2`/`AC3` moves across `collapses_26` certifying 20 `BS(n, n + 1)`
     transvection collapses (Result 1), 2 parametric `P₁(n) ~_{AC} P₆(n)` collapses at `n = 6, 7`
     (`22_3 → 22_2`, `24_3 → 24_2`; Result 3), and 4 parametric `P₂(n) ~_{AC} P₅(n)` collapses at
     `n = 4, 5, 6, 7` (`18_3 → 18_1`, `20_3 → 20_1`, `22_4 → 22_1`, `24_4 → 24_1`; Result 5) on
     explicit `MS(n, w)` pairs.
   - Independently replays 57,766 atomic `AC1`/`AC2`/`AC3` moves across `table3_collapses_26`
     **directly between the 261 Table-3 minimal representative pairs `(r1, r2)`** transcribed from
     Table 3 of `arXiv:2606.21611`, verifying an acyclic union-find rank reduction by 26 (`261 → 235`)
     directly on those 261 representative pairs without relying on Table-2 cell-to-class assignments.
3. **137-Move Atomic Single-Generator Peak-27 Certificate (`p2_raw_atomic_peak_27`)**:
   - Replays the 137 elementary single-generator `AC1`/`AC2`/`AC3` moves transforming
     `("xxxYXXY", "xyyXYYY") → ("xyyxYYY", "xxxyXXY")`, checking `max(|r₀|, |r₁|) ≤ 14` and
     `|r₀| + |r₁| ≤ 27` at every single atomic step.
4. **Hardcoded Length-14 `{autTransvectionX, autSwap}` Outer-Generator and `X2` `D₆` Dihedral Ledgers**:
   - Replays all 6 hardcoded `{autTransvectionX, autSwap}` outer-generator ledgers on `14_1`
     (`millerSchuppP2 2`), `14_2` (`solitarBurnsMacedonska 2 2`), and `X1` (`length14CensusX1`)
     (which together with universal inner-automorphism AC-invariance `acEquiv_innerAut` generate all
     of `Aut(F₂)`), plus both hardcoded `D₆` dihedral reflection ledgers
     (`autTwistedReflectY_3 = ("x", "YXXX")`, `autTwistedReflectX_1 = ("XY", "y")`) on
     `X2 = T(1, 2; 3, 1)`.
5. **Direct Atomic Replay of All 5 Length-14 Census-Block Representative Collapses (`length14_census_collapses_5`)**:
   - Replays 163,309 atomic `AC1`/`AC2`/`AC3` moves directly flattening Gaur's secondary block
     representatives `X1_block2 → X1` (393 moves), `X1_block3 → X1` (307 moves), `X1_block4 → X1`
     (443 moves), `X3_block2 → 14_1` (160,861 moves), and `X4_block2 → 14_2` (1,305 moves),
     reducing all 9 undecided literal-AC block representatives of Gaur's census
     (`10.5281/zenodo.24035724`) to **at most 4 literal `ACEquiv` classes** (`X1`, `X2`, `14_1`,
     `14_2`). In Gaur's 9-block / 50-presentation census partition — `X1` (`22` presentations across
     `AAAABBB,ABABBAb`, `AABAbab,ABaBAbb`, `AABaB,ABBBBBAbb`, `AABabaB,ABaBAbb`), `X2` (`4` in
     `AAAABaB,ABBBAbb`), `X3` (`16` across `AAABaaB,ABBBabb` [`14_1`] and `AABBaab,ABABabb`), and
     `X4` (`8` across `AAABaab,ABBBabb` [`14_2`] and `AABAAbb,ABBAbab`) — extending these
     representative merges to all 46 non-`X2` presentations is conditional on Gaur's intra-block
     literal-AC classification.
