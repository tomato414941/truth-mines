# Full-`ℤ` Automorphism Invariance, Benchmark & Length-14 Census Collapses, Endpoint-Matched Exact Cyclic Peaks, and Stabilized Nielsen Fox Separations for the Andrews–Curtis Conjecture

This package formalizes in Lean 4 (`FreeGroup (Fin r)` under elementary moves `AC1` inversion,
`AC2` right multiplication, and single-generator `AC3` conjugation, with zero `sorry` and zero
`native_decide`) five externally anchored theorem families advancing the parametric automorphism-invariance,
equivalence-class reduction, exact cyclic-peak threshold, and stabilized two-sided Nielsen (`Q**`)
separation problems of Miller–Schupp (1999), Panteleev–Ushakov (*arXiv:1609.00325*, 2016),
Lackenby (*arXiv:2606.06122*, June 2026), Fagan, Tarquini, Shehper, Gukov et al. (*ICML 2026*,
*arXiv:2606.21611*), Carreras (*arXiv:2607.23611*, July 2026), and Gaur (*Zenodo*
`10.5281/zenodo.24035724`, `pragyaangaur/andrews-curtis-conjecture`, November 2026).

## Main Results

1. **Full-`ℤ` Parametric Extensions of Carreras (2026) Theorems 1–2 and Panteleev–Ushakov (2016)
   Proposition 3.7 & §6.3 Table 3 (`BaumslagSolitarTransvections.lean`,
   `SolitarBurnsMacedonskaTower.lean`, `ParametricMillerSchuppP2P5.lean`,
   `HybridTowersAndUniversalMillerSchuppOne.lean`)**:
   - **Universal `BS(n, n + 1)` transvection invariance** (`acEquiv_autTransvectionX_baumslagSolitar`,
     `acEquiv_bsTransvection`, `acEquiv_millerSchupp_psi`): For all `n a b : ℤ` and every second
     relator `W : FreeGroup (Fin 2)`, the two-sided transvection-conjugation automorphism
     `psiAutX a b : (x, y) ↦ (y^a x y^b, y)` is realized by elementary Andrews–Curtis moves on
     `![x⁻¹ y^n x (y^(n+1))⁻¹, W]`, stabilizing every Miller–Schupp presentation `MS(n, w)`.
   - **Full-`ℤ` extension of Carreras (`arXiv:2607.23611`) Theorem 1 and full `Aut(F₂)`-invariance of
     `SBM(n, n)` and `P₁(n)`** (`millerSchuppP1_acEquiv_millerSchuppP6`,
     `acEquiv_autF2_solitarBurnsMacedonska_diag`, `acEquiv_autF2_solitarBurnsMacedonska_two`,
     `acEquiv_autF2_millerSchuppP1`): Extends `P₁(n) = MS(n, x⁻² y⁻¹ x² y) ~_{AC}
     MS(n, y x² y⁻¹ x⁻²) = P₆(n)` from `n = 2` (Carreras Theorem 1) to **every integer `n ∈ ℤ`**,
     and upgrades single-reflection `σ_y`-invariance on Solitar's length-14 candidate
     `14_2 = SBM(2, 2)` (Burns–Macedońska 1993 Candidate #1) to **unconditional full
     `MulAut (FreeGroup (Fin 2))`-invariance** across `SBM(n, n)`, `SBM(n, -(n + 1))`, `SBM(2, n)`,
     and `P₁(n)` (`∀ n : ℤ`).
   - **Full-`ℤ` extension of Carreras (`arXiv:2607.23611`) Theorem 2 and full-`ℤ × ℤ` Hybrid Tower
     `H(a, n)` unification** (`millerSchuppP2_acEquiv_millerSchuppP5`, `hybridAutF2_eq_top`,
     `acEquiv_autF2_hybridTower`, `millerSchuppGenP2_acEquiv_millerSchuppGenP5`,
     `acEquiv_autF2_millerSchuppP2`, `acEquiv_autF2_akbulutKirby`): Extends
     `P₂(n) = MS(n, x⁻² y⁻¹ x² y⁻¹) ~_{AC} MS(n, y x² y x⁻²) = P₅(n)` from `n = 2` (Carreras
     Theorem 2) to **all `n ∈ ℤ`** (and two-parameter `MS(n, x⁻ᵃ y⁻¹ xᵃ y⁻¹) ~_{AC}
     MS(n, y xᵃ y x⁻ᵃ)` for all `a, n ∈ ℤ`), and proves unconditional **full `Aut(F₂)`-invariance**
     of `hybridTower a n = ⟨x, y | x⁻¹ y^n x = y^(n+1), x^(a+1) y x⁻ᵃ y = 1⟩` for all `a, n ∈ ℤ`.
     This extends Panteleev–Ushakov (`arXiv:1609.00325`, Proposition 3.7 on `AK(n)` for `n > 2` and
     the isolated length-16 presentation `H(3, 2)` in §6.3 Table 3, p. 18) to the entire `ℤ × ℤ`
     lattice via `akbulutKirby n ~_{AC} hybridTower 1 n` and
     `millerSchuppP2 n ~_{AC} hybridTower 2 n` (`millerSchuppP2_acEquiv_hybridTower`; note this is
     `ACEquiv` via slot-1 inversion `AC1` and three `x`-conjugations `AC3`, not syntactic presentation
     equality — see Result 4 below for exact cyclic-peak preservation vs. raw-length / slot-swap
     accounting), alongside Miller–Schupp's universal `MS(1, w)` and `MS(-2, w)` triviality
     (`acTrivial_millerSchupp_one_of_expSumX_eq_zero`, `expSumX w = 0`).

2. **26 Independent Direct Table-3 Equivalence-Class Collapses on the ICML 2026 Miller–Schupp
   Benchmark (`261 → ≤ 235` Open Classes) (`LengthFourteenAndBenchmarkCollapses.lean`,
   `ParametricMillerSchuppP2P5.lean`, `certificates/andrews-curtis-conjecture/`)**:
   - Directly merges **26 independent pairs** among the 261 canonical Table-3 minimal representative
     presentations `(r₁, r₂)` of Fagan, Tarquini, Shehper, Gukov et al. (*The Two-Hump Problem*,
     ICML 2026, `arXiv:2606.21611`, Tables 2–3) — comprising 20 `BS(n, n + 1)` transvection
     collapses, 2 parametric `P₁(n) ~_{AC} P₆(n)` merges at `n = 6, 7` (`22_3 = 22_2`,
     `24_3 = 24_2`), and 4 parametric `P₂(n) ~_{AC} P₅(n)` merges at `n = 4, 5, 6, 7`
     (`18_3 = 18_1`, `20_3 = 20_1`, `22_4 = 22_1`, `24_4 = 24_1`) — lowering the benchmark's open
     Table-3 equivalence-class count from **261 to at most 235** (verified both via Lean theorems
     and independently by 57,766 direct Table-3 atomic `AC1`/`AC2`/`AC3` moves in `verify.py`,
     without relying on Table-2 cell-to-class assignments).

3. **Genuine `~_{AC}` Collapse of Gaur's Undecided Length-14 Census (`9 → ≤ 4` Block
   Representatives, Lowering `c(14) ≤ 20 → c(14) ≤ 9`) and `X2` Rank-2 `D₆` vs. 1-Stabilized Full
   `Aut(F₂)` Collapse (`TwistedBaumslagSolitarAndLength14Census.lean`,
   `StabilizationAndTowerClassification.lean`)**:
   - Proves orientation-reversing dihedral reflection invariance `TwistedDihedralAutF2 c d` across
     the four-parameter Twisted Baumslag–Solitar family
     `T(a, b; c, d) = ⟨x, y | x^(a+c) y x⁻ᵃ y, y^(b+d) x y⁻ᵇ x⟩` (`D₆` of order 12 in `GL₂(ℤ)` on
     `X2 = T(1, 2; 3, 1)`), unconditional **full `MulAut (FreeGroup (Fin 2))`-invariance** of
     `X1 = ⟨x, y | x⁴ y³, x y x y² x y⁻¹⟩ ~_{AC} T(2, 1; 3, 1)` (`acEquiv_autF2_length14CensusX1`),
     and **genuine `ACEquiv` merges** across all 5 secondary block representatives
     (`collapse_X1_block2_autF2`, `collapse_X1_block3_autF2`, `collapse_X1_block4_autF2`,
     `collapse_X3_nonMS_block_autF2`, `collapse_X4_nonMS_block_autF2`, plus 163,309 peak-checked
     atomic moves in `certificates/andrews-curtis-conjecture/`).
   - **Advancing Gaur's length-14 census (`10.5281/zenodo.24035724`)**: In Gaur's primary repository
     (`research/FINAL_REPORT.md` §3.2, Q2, Q24, §11 item 2;
     `research/directions/resisters/round4/final_status_round4.tsv` rows 1–50;
     `merge-certification-round5.md` §0), the 50 undecided length-14 trivial-group presentations form
     **18 genuine `~_{AC}` classes** (`c(14) ≤ 2 + 18 = 20` together with `[trivial]` and `[AK(3)]`)
     across 9 signed-permutation (`D₄`) blocks, while Gaur's post-campaign note
     `research/directions/autattack/out-quotient.md` (§9 "Honest limits", items 3–4) merged the 9
     blocks only modulo outer `Aut(F₂)` *triviality equivalence* (`A ~_{AC} φ(B)`), explicitly noting
     that outer-quotient merges **do not lower `c(14) ≤ 20`** and were **not checked in Lean**.
     Because we prove unconditional **full `Aut(F₂)`-invariance** (`∀ φ ∈ Aut(F₂), applyAut φ P ~_{AC} P`)
     in Lean 4 on `X1`, `14_1 = P₂(2)`, and `14_2 = SBM(2, 2)`, every `A ~_{AC} φ(B)` merge into
     `X1`, `14_1`, or `14_2` upgrades to **genuine `ACEquiv` (`A ~_{AC} B`)**, collapsing all 9
     explicit block representatives into **at most 4 `ACEquiv` classes** (`X1`, `X2`, `14_1`, `14_2`)
     and — combined with Gaur's intra-block `~_{AC}` partition — collapsing the 18 undecided
     length-14 `~_{AC}` classes to **at most 7** (`1 + 1 + 1 + 4`, lowering **`c(14) ≤ 20 → c(14) ≤ 9`**).
   - **1-stabilized full `Aut(F₂)`-invariance of `X2` and all trivial-group presentations**
     (`acEquiv_stabilizePresentation_applyAut_of_normalClosure_eq_top`,
     `normalClosure_length14CensusX2_eq_top`,
     `acEquiv_stabilizePresentation_applyAut_length14CensusX2`): Certifies via an 82-step pure-kernel
     normal-closure DAG that `X2 = T(1, 2; 3, 1)` presents the trivial group, and proves that
     **every** rank-2 trivial-group presentation becomes unconditionally `Aut(F₂)`-invariant in
     `BalancedPresentation 3` after **1 stabilization** (collapsing all 4 `B₂ / (B₂ ∩ D₆)` cosets of
     `X2` in rank 3, whereas their unbounded rank-2 `ACEquiv` equivalence remains open).

4. **Unrestricted-Conjugator Shell-Dichotomy Engine, Endpoint-Matched Exact Minimal Cyclic Peaks on
   `X1`, `14_2`, `14_1`, and Closed-Valley Peak Lower Bounds on `AK(3)` and `X2`
   (`RankTwoWhiteheadAndPeakObstructions.lean`, `ExactPeakLength14X1.lean`,
   `ExactPeakSolitarBurnsMacedonskaTwo.lean`, `ValleyMillerSchuppP2Two.lean`,
   `ExactPeakMillerSchuppP2Two.lean`, `ValleyAkbulutKirbyThree.lean`,
   `ChiralValleyTwistedBSX2.lean`)**:
   - **Free-Group Conjugated-Product Shell Dichotomy (`shell_dichotomy_word`)**: Proves in
     `FreeGroup α` that for non-empty cyclically reduced words `U, V` and **any** conjugator
     `z : FreeGroup α` of arbitrary unbounded length, either `cycCore (U * z V z⁻¹)` is a cyclic
     rotation of `cycCore (U' * V')` for cyclic rotations `U', V'` of `U, V`, or
     `|cycCore (U * z V z⁻¹)| ≥ |U| + |V| + 2` (total cyclic length `≥ |U| + 2|V| + 2`). Unlike
     Carreras (`arXiv:2607.23611` §5, which restricts to Gerstenhaber–Schack paths without arbitrary
     elementary `AC3` conjugations) or 1-letter-conjugation raw-length BFS boxes, closed cyclic
     valleys certified by `checkClosedCyclicValley` lower-bound **all** unrestricted elementary
     `AC1`/`AC2`/`AC3` paths in `FreeGroup (Fin 2)` (both cyclic total length `ACEquivBoundedCyclic`
     and raw freely reduced total length `ACEquivBoundedRaw`).
   - **Peak-preservation scope under `AC1`, `AC3`, and slot swaps** (`cycTotalLen_updateRelator_inv`,
     `cycTotalLen_updateRelator_conj`, `acEquivBoundedCyclic_millerSchuppP2_hybridTower`,
     `acEquivBoundedCyclic_hybridTower_two_iff`): Relator inversion (`AC1`) and arbitrary free-group
     conjugation (`AC3`) leave `cycTotalLen` **strictly unchanged**, so `P₂(n) ~_{AC} H(2, n)`
     preserves cyclic-peak thresholds with zero cap overhead (`ACEquivBoundedCyclic cap (hybridTower 2 2) Q
     ↔ ACEquivBoundedCyclic cap (millerSchuppP2 2) Q` for all `cap ≥ 14`). By contrast, `AC3`
     conjugations can shift `rawTotalLen` by `±2` per letter when passing through non-cyclically-reduced
     words, and an 8-move `AC1`/`AC2` slot transposition (`IMImiMIi`) passes through intermediate
     states of cyclic/raw total length `|r₀ * r₁| + max(|r₀|, |r₁|)` (requiring explicit cap
     accounting whenever endpoints differ by a slot swap).
   - **Endpoint-matched exact cyclic peaks and closed-valley lower bounds** (each lower and upper
     bound stated on **identical endpoints** in a single Lean theorem):
     - **`X1` (`= 18`, `+4` above `14`)**: `exact_minimal_cyclicPeak_length14CensusX1_autSwap` and
       `exact_minimal_cyclicPeak_length14CensusX1_block2` (`223`-state `cap = 17` closed valley +
       `383`-move and `320`-move `cap = 18` replays; `≥ 18` to `trivialPresentation 2`).
     - **`14_2 = SBM(2, 2)` (`= 21`, `+7` above `14`)**:
       `exact_minimal_cyclicPeak_solitarBurnsMacedonska_two_autInvertY` (`945`-state `cap = 20`
       closed valley + `168`-move `cap = 21` replay; `≥ 21` to `trivialPresentation 2`).
     - **`14_1 = P₂(2)` (`= 21` on `autInvertX * autSwap * autInvertX`, and `21 ≤ min_cyc_peak ≤ 23`
       on `autInvertY` and `autSwap`)**:
       - `exact_minimal_cyclicPeak_millerSchuppP2_two_autSwapInvertBoth`: **exact minimal cyclic
         peak `= 21`** (`¬ ACEquivBoundedCyclic 20` ∧ `ACEquivBoundedCyclic 21`, with `93`-move
         `ACEquivBoundedRaw 31`) on identical endpoints
         `millerSchuppP2 2 ↔ applyAut (autInvertX * autSwap * autInvertX) (millerSchuppP2 2)`
         (strictly improving Gaur `g1_all_pairs.txt`'s cyclic peak `23` / raw peak `25`);
       - `matched_cyclicPeak_bounds_millerSchuppP2_two_autInvertY` (`209` moves) and
         `matched_cyclicPeak_bounds_millerSchuppP2_two_autSwap` (`511` moves): **matched-endpoint
         cyclic peak sandwich `21 ≤ min_cyc_peak ≤ 23`** (`¬ ACEquivBoundedCyclic 20` ∧
         `ACEquivBoundedCyclic 23`, `ACEquivBoundedRaw 33`) on `millerSchuppP2 2 ↔ applyAut autInvertY
         (millerSchuppP2 2)` and `millerSchuppP2 2 ↔ applyAut autSwap (millerSchuppP2 2)`, plus
         `not_acEquivBoundedCyclic_20_millerSchuppP2_two` (`≥ 21` to `trivialPresentation 2`);
       - Distinct conjugate-inverted slot-swapped raw-peak certificate `acEquivBoundedRaw_p2Raw_swap`
         (`LengthFourteenAndBenchmarkCollapses.lean` / `ExactPeakMillerSchuppP2Two.lean`): `137`
         moves with `ACEquivBoundedRaw 27` (`max_single ≤ 14`) on the separate endpoint pair
         `evalPair p2RawPair ↔ evalPair p2RawAutSwapInvPair`.
     - **`AK(3)` (`13_1`, peak `≥ 18`) and `X2 = T(1, 2; 3, 1)` (peak `≥ 23`)**:
       `not_acEquivBoundedCyclic_17_akbulutKirby_three` (`1,000`-state `cap = 17` closed valley on
       `AK(3)`, exceeding Gaur `REPORT.md` entry 91's Lean-checked raw cap `17`) and
       `rankTwo_chiral_valley_vs_stabilized_collapse_length14CensusX2` (`1,244`-state `cap = 22`
       closed valley separating `X2` in rank 2 from `trivialPresentation 2` and all 3 other
       `B₂ / (B₂ ∩ D₆)` cosets, contrasted with 1-stabilized full `Aut(F₂)` collapse in rank 3).

5. **`s`-Stabilized Two-Sided Nielsen (`Q**`) Separation via Abelianized and Finite-Quotient
   Non-Abelian Fox Jacobians (`FoxFreeDifferentialCalculus.lean`, `FoxAbelianJacobian.lean`,
   `FoxStabilizedNielsenInvariance.lean`, `FoxMonomialOrbitDistance.lean`,
   `FoxFullCosetAndSymmetryObstructions.lean`, `FoxNonAbelianFiniteQuotientCalculus.lean`,
   `FoxNonAbelianChiralAndDerivedObstructions.lean`, `FoxMetabelianBlindTower.lean`)**:
   - Advances the stabilized two-sided Nielsen / `Q**`-equivalence vs. `AC`-conjugation separation
     program of Birman (*Ann. of Math. Stud.* 82, 1974), Metzler (*J. Pure Appl. Algebra* 36, 1985),
     Lustig (*Math. Z.* 207, 1991), Burns–Macedońska (1993), and Gaur (`research/FINAL_REPORT.md`
     §7 Q12 & Q15): constructs arbitrary-rank non-abelian Fox derivatives `foxDeriv` (`FoxPair r`),
     Birman's non-abelian chain rule (`foxJacobian_applyAut_mul_inv`), the signed-monomial orbit
     metric on `foxDetAb ∈ ℤ[ℤ²]`, and finite-permutation-quotient Fox determinants
     `foxRepDet ρ P ∈ ℤ`.
   - **Complete 4-coset `s`-stabilized `TwoSidedNielsenEquiv` separation on `X2` vs. 1-stabilized
     `ACEquiv` collapse** (`full_four_coset_stabilized_nielsen_and_ac3_matrix_length14CensusX2`,
     `nonAbelian_cartesian_scalar_grid_X2_and_AK3`): Even though all 4 `B₂ / (B₂ ∩ D₆)` cosets of
     `X2 = T(1, 2; 3, 1)` merge after **1 stabilization** under `ACEquiv` (Result 3), **all 6 coset
     pairs** remain permanently inequivalent under `s`-stabilized `TwoSidedNielsenEquiv` for **every
     `s ∈ ℕ`** (with pairwise monomial-orbit distances `(16, 12, 18, 18, 12, 14)` and `(S₃, A₄)`
     non-abelian Fox determinant grid `{2, 11} × {9, 25}`), as do `AK(n + 1)`, `T(a + 1, b + 1; 3, 1)`
     (`a + 2 ≠ b`), `SBM(m + 1, n + 1)` (`m ≠ n`), `P₂(n + 2)`, and `H(a + 1, n + 1)` (`a ≠ n + 1`).
   - **Breaking the metabelian (`foxJacobianAb = I₂`) barrier on an infinite `ACTrivial` tower**
     (`acTrivial_secondDerivedTower`, `foxRepDet_repS3_secondDerivedTower`,
     `foxRepDet_repA4_secondDerivedTower`, `infinite_metabelian_blind_fiber_pairwise_nielsen_separated`):
     Constructs `secondDerivedTower (m : ℤ) := ![x · [[x, y], [x⁻¹, y⁻¹]]^m, y]`, proving that every
     level `m ∈ ℤ` is rank-2 `ACTrivial` with `foxJacobianAb = I₂` and `foxDetAb = 1`, yet has
     `(foxRepDet repS3, foxRepDet repA4) = (3m + 1, 4m + 1)`, separating all distinct levels
     `m₁ ≠ m₂ ∈ ℤ` under `s`-stabilized `TwoSidedNielsenEquiv` (`∀ s : ℕ`).

### Supporting Foundations & Frontier-Scoping Infrastructure (Not Claimed as Standalone Headlines)

The following modules and lemmas serve strictly as load-bearing proof foundations or parameter-space
frontier filters supporting Results 1–5 above (rather than standalone headline claims):
- **Nielsen's 1924 `Aut(F₂)` generation theorem** (`NielsenAutF2Generation.lean`:
  `nielsenAutF2_eq_top`): Used directly by Results 1 and 3 to upgrade `{autTransvectionX, autSwap}` +
  `Inn(F₂)` checks to universal `∀ φ : MulAut (FreeGroup (Fin 2))` invariance.
- **Parameter-lattice `ACTrivial` crosses and non-trivial-group lattice filters**
  (`StabilizationAndTowerClassification.lean`, `HybridTowersAndUniversalMillerSchuppOne.lean`,
  `FoxAugmentationAndCrowellFoxIdentity.lean`): `ACTrivial` along `T(a, b; 3, 1)`
  (`a ∈ {-3,-2,-1,0}`, `b ∈ {-1,0}`), `SBM(m, n)` (`m, n ∈ {-2,-1,0,1}`), and `H(a, n)`
  (`a ∈ {-1,0}`, `n ∈ {-2,-1,0,1}`), together with the `A₅` quotient filter on
  `T(5k + 1, 3m + 1; 3, 1)` (`icosaHom`) and augmentation determinant `c d - 4` on `T(a, b; c, d)`.
  Presentations with non-trivial `A₅` or abelian quotients do **not** present the trivial group and
  are outside the Andrews–Curtis counterexample domain; their role here is solely to explain why
  shorter lattice points such as length-12 `T(1, 1; 3, 1)` (`7 + 5 = 12`, perfect with `H₁ = 0` but
  surjecting onto `A₅`) fail to present the trivial group, isolating `AK(3)` (`13_1`), `P₂(2)`
  (`14_1`), `SBM(2, 2)` (`14_2`), `X1`, and `X2` as the minimal trivial-group frontier points.
- **Auxiliary rank-2 structural & Fox path helpers** (`RankTwoWhiteheadAndPeakObstructions.lean`
  §§2–3, `FoxRankTwoConjugationBounds.lean`, `FoxPeakLengthTimesAC3ProductBounds.lean`,
  `FoxStabilizerWriteObstruction.lean`, `FoxValleyStepCountBounds.lean`, and parametric Fox modules
  `FoxAkbulutKirbyParametricBounds.lean`, `FoxTwistedBSTower*.lean`,
  `FoxSolitarBurnsMacedonskaParametricBounds.lean`, `FoxMillerSchuppP2ParametricBounds.lean`,
  `FoxHybridTowerParametricBounds.lean`, `FoxNegativeReflectionQuadrants.lean`): Two-slot `AC2`
  non-primitivity, `AC1`+`AC3` Whitehead multigraph invariance, stabilizer-write retraction, and
  coupled `peak × AC3-count` / Lucas valley-exit move bounds (`≥ 5..7` non-`AC1` steps) tying the
  closed valleys of Result 4 to the Fox Jacobians of Result 5.

## Comparison with Prior Art & Primary-Source Gaur Census Mapping

- **Vs. Carreras (`arXiv:2607.23611`, July 2026) & Panteleev–Ushakov (`arXiv:1609.00325`, 2016)**:
  Carreras proved `P₁(2) ~_{AC} P₆(2)` (Theorem 1) and `P₂(2) ~_{AC} P₅(2)` (Theorem 2) only at
  `n = 2` (yielding single-reflection `σ_y`-invariance on `14_2` and `14_1`), and Panteleev–Ushakov
  proved `Aut(F₂)`-invariance on `AK(n)` (`n > 2`, Prop. 3.7) and the single length-16 point
  `H(3, 2)` (§6.3 Table 3). Result 1 extends all of these to **full `ℤ` and `ℤ × ℤ` parametric
  families** with unconditional **full `Aut(F₂)`-invariance**, while Result 4 replaces Carreras §5's
  Gerstenhaber–Schack-only search barrier with unrestricted-conjugator elementary `AC` peak theorems.
- **Vs. Fagan, Tarquini, Shehper, Gukov et al. (`arXiv:2606.21611`, ICML 2026) & Lackenby
  (`arXiv:2606.06122`, June 2026)**: Result 2 directly merges 26 independent pairs of the 261
  Table-3 minimal representatives (`261 → ≤ 235`), escaping the raw-length horizon via unbounded-peak
  transvection and `P₁`/`P₂` ladders.
- **Primary-Source Comparison with Gaur (`10.5281/zenodo.24035724`,
  `https://github.com/pragyaangaur/andrews-curtis-conjecture`, November 2026)**:
  Gaur's campaign used a 12-move system (`invert`, `mulRight`, 1-letter `conj`) measured by **raw
  freely reduced total length** (`research/FINAL_REPORT.md` §1–§3, `REPORT.md` entries 91–92, where
  Lean kernel peak checks `ACConjPeak.lean` were instantiated only up to raw cap `17` on `AK(3)` /
  `Class C`). By contrast, our `checkClosedCyclicValley` engine bounds **cyclic total length** under
  **arbitrary unbounded free-group conjugators `z ∈ F₂`**, and our full `Aut(F₂)`-invariance theorems
  upgrade Gaur's `autattack/out-quotient.md` outer-triviality merges (`§9` items 3–4) to **genuine
  `~_{AC}` merges** lowering `c(14) ≤ 20 → c(14) ≤ 9`:

| Gaur `round4/final_status_round4.tsv` Rows & Block | Canonical Pair (`len = 14`) | Gaur `~_{AC}` Classes (`merge-certification-round5.md` §0) | Gaur Peak / BFS Record (12-Move Raw Box) | This PR (`ACEquiv` Class & Unrestricted Cyclic-Peak Theorems) |
| :--- | :--- | :--- | :--- | :--- |
| Rows `1–22` (`X1`, 4 `D₄` orbits, 22 pres.) | `("xxxxyyy", "xyxyyxY")` | `1` `~_{AC}` class (`raw ≤ 22` intra-block) | `176.7M` states at raw cap `22` (raw depth `≥ 24`; `out-quotient.md` raw peaks `17, 29, 43` unchecked in Lean) | **`1` `~_{AC}` class** + **full `Aut(F₂)`-invariance** + **exact minimal cyclic peak `= 18`** (`X1 ↔ autSwap X1` & `X1 ↔ X1_block2`; trivialization cyc/raw peak `≥ 18`) |
| Rows `23–30` (`14_1 = P₂(2)`, 1 `D₄` orbit, 8 pres.) | `("XyyxYYY", "XXXYxxY")` | `1` `~_{AC}` class (`g1_all_pairs.txt`, raw peak `25–26`) | `375.5M` states at raw cap `24` (raw depth `≥ 26`; `P₂(2) ↔ ψ(P₂(2))` had cyc peak `23`, raw peak `25`) | **Merged with Rows `35–42` into `1` `~_{AC}` class** + **full `Aut(F₂)`-invariance** + **exact minimal cyclic peak `= 21`** on `ψ = autInvertX * autSwap * autInvertX` (`93` moves) & **`21 ≤ min_cyc_peak ≤ 23`** on `autInvertY` / `autSwap` |
| Rows `35–42` (`X3_block2`, 1 `D₄` orbit, 8 pres.) | `("xxyyXXY", "xyxyXYY")` | **`7` separate `~_{AC}` classes** (1 merge at raw `26`) | `67.2M` states/pres. at raw cap `24`; `out-quotient.md` gave only `A ~_{AC} φ(B)` (raw peak `361`, not `~_{AC}`) | **All `7` classes collapse into `[14_1]` (`1 + 7 = 8 → 1` `~_{AC}` class)** via `collapse_X3_nonMS_block_autF2` + full `Aut(F₂)`-invariance of `14_1` |
| Rows `31–34` (`14_2 = SBM(2, 2)`, 1 `D₄` orbit, 4 pres.) | `("XyyxYYY", "YxxyXXX")` | `1` `~_{AC}` class (`g5_all_pairs.txt`, raw peak `24–25`) | `300.9M` states at raw cap `24` (raw depth `≥ 26`) | **Merged with Rows `43–46` into `1` `~_{AC}` class** + **full `Aut(F₂)`-invariance** + **exact minimal cyclic peak `= 21`** on `autInvertY` (`168` moves; trivialization cyc/raw peak `≥ 21`) |
| Rows `43–46` (`X4_block2`, 1 `D₄` orbit, 4 pres.) | `("xxyxxYY", "xyyxYXY")` | **`4` separate `~_{AC}` classes** (`0` merges at raw `26`) | `108.4M` states at raw cap `26`; `out-quotient.md` gave only `A ~_{AC} φ(B)` (raw peak `261`, not `~_{AC}`) | **All `4` classes collapse into `[14_2]` (`1 + 4 = 5 → 1` `~_{AC}` class)** via `collapse_X4_nonMS_block_autF2` + full `Aut(F₂)`-invariance of `14_2` |
| Rows `47–50` (`X2 = T(1, 2; 3, 1)`, 1 `D₄` orbit, 4 pres.) | `("xxxxyXy", "yyyxYYx")` | **`4` separate `~_{AC}` classes** (`0` merges at raw `26`) | `103.1M` states at raw cap `26` (`REPORT.md` entry 73 raw depth `≥ 30`) | **Rank-2 `D₆`-invariance** (`≤ 4` `~_{AC}` classes, unbounded rank-2 merges open) + **unrestricted cyc/raw valley barrier `≥ 23`** across all 4 cosets & `[trivial]` + **1-stabilized full `Aut(F₂)` collapse** vs. **arbitrary-`s` stabilized `TwoSidedNielsenEquiv` separation** |
