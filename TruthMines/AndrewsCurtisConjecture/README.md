# Full-`ℤ` Automorphism Invariance and Benchmark & Length-14 Census Collapses for the Andrews–Curtis Conjecture

This package formalizes in Lean 4 (`FreeGroup (Fin r)` under elementary moves `AC1` inversion,
`AC2` right multiplication, and single-generator `AC3` conjugation, with zero `sorry` and zero
`native_decide`) three externally anchored theorem families advancing the parametric
automorphism-invariance and equivalence-class reduction problems of Miller–Schupp (*Contemp. Math.*
250, 1999), Panteleev–Ushakov (*arXiv:1609.00325*, 2016), Shehper et al. (*NeurIPS 2025*,
*arXiv:2408.15332*), Fagan, Tarquini, Shehper, Manko, Gruen, Huang, Butbaia, Passaro, and Gukov
(*The Two-Hump Problem*, *ICML 2026*, PMLR v306 `fagan26a` / *arXiv:2606.21611*), Carreras
(*arXiv:2607.23611*, July 2026), and Gaur (*Zenodo* `10.5281/zenodo.24035724`,
`pragyaangaur/andrews-curtis-conjecture`, November 2026).

## Module DAG & Reusable Core Infrastructure

The 8 modules form a strict dependency DAG in which every declaration lies in the transitive kernel
dependency closure of the public theorems of Results 1–3 below:
- **Core AC & `Aut(F₂)` foundation** (`BaumslagSolitarTransvections.lean` →
  `NielsenAutF2Generation.lean`): `BalancedPresentation r`, `ACStep`, `ACEquiv`, `applyAut`,
  inner-automorphism triviality `acEquiv_innerAut`, first-principles proof of Nielsen's 1924 rank-2
  generation theorem `nielsenAutF2_eq_top : NielsenAutF2 = ⊤`, and universal `BS(n, n + 1)`
  transvection invariance.
- **Parametric `SBM(m, n)`, `P₁(n) ~_{AC} P₆(n)`, and Table-3 / `P₂(n) ~_{AC} P₅(n)` branch**
  (`SolitarBurnsMacedonskaTower.lean` → `LengthFourteenAndBenchmarkCollapses.lean` →
  `ParametricMillerSchuppP2P5.lean`).
- **Twisted Baumslag–Solitar, length-14 census, 1-stabilized `Aut(F₂)`, and hybrid `H(a, n)` branch**
  (`LengthFourteenAndBenchmarkCollapses.lean` → `TwistedBaumslagSolitarAndLength14Census.lean` →
  `StabilizationAndTowerClassification.lean` → `HybridTowersAndUniversalMillerSchuppOne.lean`).

## Main Results

1. **Full-`ℤ` Parametric Extensions of Carreras (2026) Theorems 1–2 and Panteleev–Ushakov (2016)
   Proposition 3.7 & §6.3 Table 3 (`BaumslagSolitarTransvections.lean`,
   `SolitarBurnsMacedonskaTower.lean`, `ParametricMillerSchuppP2P5.lean`,
   `StabilizationAndTowerClassification.lean`, `HybridTowersAndUniversalMillerSchuppOne.lean`)**:
   - **Universal `BS(n, n + 1)` transvection invariance** (`acEquiv_autTransvectionX_baumslagSolitar`,
     `acEquiv_bsTransvection`, `acEquiv_millerSchupp_psi`, `millerSchupp_acEquiv_psiWord`): For all
     `n a b : ℤ` and every second relator `W : FreeGroup (Fin 2)`, the two-sided
     transvection-conjugation automorphism `psiAutX a b : (x, y) ↦ (y^a x y^b, y)` is realized by
     elementary Andrews–Curtis moves on `![x⁻¹ y^n x (y^(n+1))⁻¹, W]`, yielding
     `MS(n, w) ~_{AC} MS(n, y⁻ᵃ ψ_{a,b}(w) y⁻ᵇ)` for all `n a b : ℤ` and `w : FreeGroup (Fin 2)`.
   - **Full-`ℤ` extension of Carreras (`arXiv:2607.23611`) Theorem 1 and full `Aut(F₂)`-invariance of
     `SBM(n, n)` and `P₁(n)`** (`millerSchuppP1_acEquiv_millerSchuppP6`,
     `acEquiv_autF2_solitarBurnsMacedonska_diag`, `acEquiv_autF2_solitarBurnsMacedonska_antidiag`,
     `acEquiv_autF2_solitarBurnsMacedonska_two`, `acEquiv_autF2_solitarBurnsMacedonska_right_two`,
     `acEquiv_autF2_millerSchuppP1`): Extends `P₁(n) = MS(n, x⁻² y⁻¹ x² y) ~_{AC}
     MS(n, y x² y⁻¹ x⁻²) = P₆(n)` from `n = 2` (Carreras Theorem 1) to **every integer `n ∈ ℤ`**,
     upgrades single-reflection `σ_y`-invariance on Solitar's length-14 candidate
     `14_2 = SBM(2, 2)` (Burns–Macedońska 1993 Candidate #1) to **unconditional full
     `MulAut (FreeGroup (Fin 2))`-invariance** across `SBM(n, n)`, `SBM(n, -(n + 1))`, `SBM(2, n)`,
     `SBM(m, 2)`, and `P₁(n)` (`∀ m n : ℤ`), and proves unstabilized `ACTrivial` across the 8-line
     cross `m ∈ {-2, -1, 0, 1} ∪ n ∈ {-2, -1, 0, 1}` of `SBM(m, n)`.
   - **Full-`ℤ` extension of Carreras (`arXiv:2607.23611`) Theorem 2 and full-`ℤ × ℤ` Hybrid Tower
     `H(a, n)` unification** (`millerSchuppP2_acEquiv_millerSchuppP5`, `hybridAutF2_eq_top`,
     `acEquiv_autF2_hybridTower`, `millerSchuppGenP2_acEquiv_millerSchuppGenP5`,
     `acEquiv_autF2_millerSchuppP2`, `acEquiv_autF2_millerSchuppP5`, `acEquiv_autF2_akbulutKirby`):
     Extends `P₂(n) = MS(n, x⁻² y⁻¹ x² y⁻¹) ~_{AC} MS(n, y x² y x⁻²) = P₅(n)` from `n = 2`
     (Carreras Theorem 2) to **all `n ∈ ℤ`** (and two-parameter
     `MS(n, x⁻ᵃ y⁻¹ xᵃ y⁻¹) ~_{AC} MS(n, y xᵃ y x⁻ᵃ)` for all `a, n ∈ ℤ`), and proves
     unconditional **full `Aut(F₂)`-invariance** and dualities `a ↔ -a - 1`, `n ↔ -n - 1` of
     `hybridTower a n = ⟨x, y | x⁻¹ y^n x = y^(n+1), x^(a+1) y x⁻ᵃ y = 1⟩` for all `a, n ∈ ℤ`.
     This extends Panteleev–Ushakov (`arXiv:1609.00325`, Proposition 3.7 on `AK(n)` for `n > 2` and
     the isolated length-16 presentation `H(3, 2)` in §6.3 Table 3, p. 18) to the entire `ℤ × ℤ`
     lattice via `akbulutKirby n ~_{AC} hybridTower 1 n` and
     `millerSchuppGenP2 a n ~_{AC} hybridTower a n` (literal `ACEquiv` via slot-1 inversion `AC1`
     and `x`-conjugations `AC3`, not syntactic presentation equality), alongside Miller–Schupp's
     universal `MS(1, w)` and `MS(-2, w)` triviality (`acTrivial_millerSchupp_one_of_expSumX_eq_zero`,
     `acTrivial_millerSchupp_neg_two_of_expSumX_eq_zero` for `expSumX w = 0`) and `ACTrivial` across
     `a ∈ {-1, 0} ∪ n ∈ {-2, -1, 0, 1}` of `H(a, n)` and `AK(-3..2)`.

2. **26 Independent Direct Table-3 Equivalence-Class Collapses on the ICML 2026 Miller–Schupp
   Benchmark (`261 → ≤ 235` Open Classes) (`LengthFourteenAndBenchmarkCollapses.lean`,
   `ParametricMillerSchuppP2P5.lean`, `certificates/andrews-curtis-conjecture/`)**:
   - Directly merges **26 independent pairs** among the 261 canonical Table-3 minimal representative
     presentations `(r₁, r₂)` of Fagan, Tarquini, Shehper, Manko, Gruen, Huang, Butbaia, Passaro,
     and Gukov (*The Two-Hump Problem: Bridging the Difficulty Gap in Mathematical Reinforcement
     Learning*, **ICML 2026**, PMLR v306 `fagan26a`, `https://proceedings.mlr.press/v306/fagan26a.html`
     / `arXiv:2606.21611`, Appendix F Tables 2–3, pp. 16–25; classifying the 550 presentations left
     unsolved by substitution-greedy search on the 1,190-instance Miller–Schupp dataset of Shehper
     et al., **NeurIPS 2025**, `arXiv:2408.15332`) — comprising 20 `BS(n, n + 1)` transvection
     collapses, 2 parametric `P₁(n) ~_{AC} P₆(n)` merges at `n = 6, 7` (`22_3 ~_{AC} 22_2`,
     `24_3 ~_{AC} 24_2`), and 4 parametric `P₂(n) ~_{AC} P₅(n)` merges at `n = 4, 5, 6, 7`
     (`18_3 ~_{AC} 18_1`, `20_3 ~_{AC} 20_1`, `22_4 ~_{AC} 22_1`, `24_4 ~_{AC} 24_1`) — lowering the
     benchmark's transcribed Table-3 open-class count from **261 to at most 235** (verified both via
     Lean theorems on Table-2 `MS(n, w)` cells and independently by 57,766 direct Table-3 atomic
     `AC1`/`AC2`/`AC3` moves in `verify.py`, without relying on Table-2 cell-to-class assignments).

3. **Literal `ACEquiv` Collapse of Gaur's Undecided Length-14 Census Block Representatives
   (`9 → ≤ 4` Representatives) and `X2` Rank-2 `D₆` vs. Universal 1-Stabilized `Aut(F₂)` Collapse
   (`TwistedBaumslagSolitarAndLength14Census.lean`, `StabilizationAndTowerClassification.lean`)**:
   - Proves orientation-reversing dihedral reflection invariance `TwistedDihedralAutF2 c d` across
     the four-parameter Twisted Baumslag–Solitar family
     `T(a, b; c, d) = ⟨x, y | x^(a+c) y x⁻ᵃ y, y^(b+d) x y⁻ᵇ x⟩` (`D₆` of order 12 in `Out(F₂) ≅ GL₂(ℤ)`
     on `X2 = T(1, 2; 3, 1)`, plus unstabilized `ACTrivial` along `a ∈ {-3, -2, -1, 0}` and
     `b ∈ {-1, 0}` for `(c, d) = (3, 1)`), unconditional **full `MulAut (FreeGroup (Fin 2))`-invariance**
     of `X1 = ⟨x, y | x⁴ y³, x y x y² x y⁻¹⟩ ~_{AC} T(2, 1; 3, 1)` (`acEquiv_autF2_length14CensusX1`),
     and **literal `ACEquiv` merges** across all 5 secondary block representatives
     (`collapse_X1_block2_autF2`, `collapse_X1_block3_autF2`, `collapse_X1_block4_autF2`,
     `collapse_X3_nonMS_block_autF2`, `collapse_X4_nonMS_block_autF2`, plus 163,309 length-checked
     atomic moves in `certificates/andrews-curtis-conjecture/`).
   - **Formal scope vs. informal class-count bridge (`c(14) ≤ 20 → c(14) ≤ 9`)**:
     In Lean, `collapse_X1_block2_autF2`, `collapse_X1_block3_autF2`, `collapse_X1_block4_autF2`,
     `collapse_X3_nonMS_block_autF2`, and `collapse_X4_nonMS_block_autF2` prove
     `∀ φ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut φ rep) target` for the `applyAut φ` images
     of the 5 explicit block representatives `rep`, unconditionally reducing the 9 explicit block
     representatives (`X1`, `X1_block2..4`, `X2`, `14_1`, `X3_block2`, `14_2`, `X4_block2`) to
     **at most 4 literal `ACEquiv` classes** (`X1`, `X2`, `14_1`, `14_2`). Deducing the consequence
     for Gaur's full 50-presentation census (`10.5281/zenodo.24035724`,
     `research/FINAL_REPORT.md` §3.2, Q2, Q24, §11 item 2;
     `research/directions/resisters/round4/final_status_round4.tsv` rows 1–50;
     `merge-certification-round5.md` §0, which partitioned the 50 presentations into **18 `~_{AC}`
     classes**, `c(14) ≤ 2 + 18 = 20`) — namely lowering the 18 undecided classes to **at most 7**
     (`1 + 1 + 1 + 4`) and **`c(14) ≤ 20 → c(14) ≤ 9`** — relies on an **informal bridge**:
     (i) Gaur's external enumeration of the 50 strings across the 9 `D₄` blocks, and (ii) the fact
     that intra-block `D₄` presentation symmetries beyond `applyAut φ` (reordering the two relators
     via `acEquiv_swap`, inverting individual relators via `AC1`, and cyclic rotation via `AC3`
     conjugation) are themselves AC-trivial moves, so every presentation in each `X1`, `X3`, or `X4`
     block is `ACEquiv` to an `applyAut φ` image of its block representative. (By contrast, Gaur's
     post-campaign note `research/directions/autattack/out-quotient.md` §9 items 3–4 merged blocks
     only modulo outer `Aut(F₂)` *triviality* `A ~_{AC} φ(B)`, which leaves `c(14) ≤ 20` unchanged
     without full `Aut(F₂)`-invariance of the target class.)
   - **Universal 1-stabilized full `Aut(F₂)`-invariance and collapse of `X2`'s `Aut(F₂)` orbit**
     (`acEquiv_stabilizePresentation_applyAut_of_normalClosure_eq_top`,
     `normalClosure_akbulutKirby_eq_top`, `acEquiv_stabilizePresentation_applyAut_akbulutKirby`,
     `normalClosure_length14CensusX2_eq_top`,
     `acEquiv_stabilizePresentation_applyAut_length14CensusX2`): Certifies via an 82-step pure-kernel
     normal-closure DAG that `X2 = T(1, 2; 3, 1)` presents the trivial group, and proves that
     **every** rank-2 trivial-group presentation (`presentationNormalClosure P = ⊤`) becomes
     unconditionally `Aut(F₂)`-invariant in `BalancedPresentation 3` after **1 stabilization**
     (collapsing all 4 length-14 `B₂ / (B₂ ∩ D₆)` signed-permutation coset representatives of `X2`
     in rank 3, whereas their unbounded rank-2 `ACEquiv` equivalence remains open).

## Comparison with Prior Art & Overlap Audit

- **Vs. Carreras (`arXiv:2607.23611`, July 2026) & Panteleev–Ushakov (`arXiv:1609.00325`, 2016)**:
  Carreras searched the canonical substitution-move (`GS`) graph of Fagan et al. and proved
  `P₁(2) ~_{AC} P₆(2)` (Theorem 1) and `P₂(2) ~_{AC} P₅(2)` (Theorem 2) only at `n = 2` (giving
  single-reflection `σ_y`-invariance on `14_2` and `14_1`), while Panteleev–Ushakov proved
  `Aut(F₂)`-invariance on `AK(n)` (`n > 2`, Prop. 3.7, recovered in Lean as a corollary of
  `akbulutKirby_acEquiv_hybridTower_one`) and the single length-16 point `H(3, 2)` (§6.3 Table 3,
  p. 18). Result 1 extends all of these to **full `ℤ` and `ℤ × ℤ` parametric families** with
  unconditional **full `Aut(F₂)`-invariance**.
- **Vs. `peteracs/ac-miller-schupp` (November 2026) & Myasnikov–Myasnikov–Shpilrain (2002) (Zero
  Double-Counting Audit)**:
  `peteracs/ac-miller-schupp` works against the earlier 657-cell greedy-AC list of Shehper et al.
  (*NeurIPS 2025*, `arXiv:2408.15332`, prior to Fagan et al.'s *ICML 2026* 261-class Table-3
  partition) and checks Python outer-`Aut(F₂)` orbit ties `P ~_{AC} ψ(K)` (`0` results at `n = 2`,
  `27` new `n = 3` ties to `AK(3)`, `38` ties to `AK(4..7)`, `17` ties to two `n = 7` cores, leaving
  `460` presentations open), whereas our 26 merges prove **literal `ACEquiv` (`P ~_{AC} Q`)** in
  Lean 4 and directly on Fagan et al.'s 261 Table-3 minimal representatives. A cell-by-cell check of
  all 26 merges in `collapses_26` against `peteracs/ac-miller-schupp/results.tsv` gives an exact
  `0 + 14 + 8 + 4` breakdown:
  - **`0 / 26` overlap with `peteracs`'s 27 new `n = 3` ties to `AK(3)`**: All 27 were already
    grouped into the single `AK(3)` class `13_1` (`34` occurrences) by Fagan et al.'s Table 2/3, so
    none of our 26 Table-3 merges involve `n = 3`.
  - **`14 / 26` merges lie completely inside `peteracs`'s 460 unresolved ("still open") instances**
    (neither endpoint appears anywhere in `results.tsv`): all 6 parametric merges
    `22_3 → 22_2`, `24_3 → 24_2` (`P₁(n) ~_{AC} P₆(n)` at `n = 6, 7`) and `18_3 → 18_1`,
    `20_3 → 20_1`, `22_4 → 22_1`, `24_4 → 24_1` (`P₂(n) ~_{AC} P₅(n)` at `n = 4, 5, 6, 7`), plus 8
    `BS(6, 7)` / `BS(7, 8)` transvection merges (`15_13 → 15_15`, `21_37 → 15_13`, `16_6 → 16_10`,
    `17_41 → 19_37`, `19_38 → 17_42`, `20_12 → 19_38`, `19_43 → 23_22`, `23_23 → 19_48`).
  - **`8 / 26` merges** (`15_14 → 15_12`, `15_12 → 21_34` on `ms1040`; `17_1 → 20_9`, `20_9 → 17_35`
    on `AK(6)`; `21_36 → 18_6`, `18_7 → 23_24`, `22_14 → 21_36`, `23_24 → 22_14` on `AK(7)`)
    upgrade `peteracs`'s Python outer-`Aut(F₂)` ties to Lean-verified **literal `ACEquiv` merges**
    directly between Fagan et al.'s Table-3 minimal representatives (where Fagan et al. left those
    classes split).
  - **`4 / 26` merges** (`17_1 → 20_8` on `AK(6)`; `18_7 → 21_1`, `21_1 → 22_13`, `22_13 → 23_21`
    on `AK(7)`) certify directly on Fagan et al.'s Table-3 representatives four `AK(6)`/`AK(7)`
    equivalences known in `MS(n, w)` form since Myasnikov–Myasnikov–Shpilrain (2002) (`pub=yes` in
    `results.tsv`) that Fagan et al.'s Table 3 failed to merge.
- **Vs. Closed Repository Draft PR `#198` (`tomato414941/truth-mines#198`)**:
  Closed PR `#198` (`3,691` lines, never merged) formalized only fixed finite `n = 2, 3` length-13/14
  `MS` instances (`Carreras` Theorems 1–4 at `n = 2, 3`), `AK(0..2)` triviality, abelianization
  `GL_r(ℤ)` unimodularity, and Wada–MMS meridian stabilization. It contained **zero** full-`ℤ`
  parametric `BS(n, n + 1)` transvection, `P₁(n) ~_{AC} P₆(n)`, `P₂(n) ~_{AC} P₅(n)`, `SBM(m, n)`,
  `T(a, b; c, d)`, or `H(a, n)` theorems, **zero** proof of `NielsenAutF2 = ⊤` (`Aut(F₂)`-invariance),
  **zero** of the 26 Table-3 (`L = 15..24`) merges, and **zero** of Gaur's 9-block length-14 census
  collapses or the universal 1-stabilized `Aut(F₂)`-invariance theorem.

| Gaur `round4/final_status_round4.tsv` Rows & Block | Canonical Pair (`len = 14`) | Gaur `~_{AC}` Classes (`merge-certification-round5.md` §0) | This PR (`ACEquiv` Representative & `Aut(F₂)` Theorems) |
| :--- | :--- | :--- | :--- |
| Rows `1–22` (`X1`, 4 `D₄` orbits, 22 pres.) | `("xxxxyyy", "xyxyyxY")` | `1` `~_{AC}` class (`raw ≤ 22` intra-block) | **All 4 block reps merged into `1` `ACEquiv` class `[X1]`** (`collapse_X1_block2..4_autF2`) + **unconditional full `Aut(F₂)`-invariance** (`acEquiv_autF2_length14CensusX1`) |
| Rows `23–30` (`14_1 = P₂(2)`, 1 `D₄` orbit, 8 pres.) | `("XyyxYYY", "XXXYxxY")` | `1` `~_{AC}` class (`g1_all_pairs.txt`) | **Merged with `X3_block2` representative** + **unconditional full `Aut(F₂)`-invariance** (`acEquiv_autF2_millerSchuppP2_two`, `acEquiv_autF2_millerSchuppP2`) |
| Rows `35–42` (`X3_block2`, 1 `D₄` orbit, 8 pres.) | `("xxyyXXY", "xyxyXYY")` | **`7` separate `~_{AC}` classes** | **Block rep merged literally into `[14_1]`** (`collapse_X3_nonMS_block_autF2`; collapses all `7` classes into `[14_1]` via the informal `D₄` bridge above) |
| Rows `31–34` (`14_2 = SBM(2, 2)`, 1 `D₄` orbit, 4 pres.) | `("XyyxYYY", "YxxyXXX")` | `1` `~_{AC}` class (`g5_all_pairs.txt`) | **Merged with `X4_block2` representative** + **unconditional full `Aut(F₂)`-invariance** (`acEquiv_autF2_solitarBurnsMacedonska_two`) |
| Rows `43–46` (`X4_block2`, 1 `D₄` orbit, 4 pres.) | `("xxyxxYY", "xyyxYXY")` | **`4` separate `~_{AC}` classes** | **Block rep merged literally into `[14_2]`** (`collapse_X4_nonMS_block_autF2`; collapses all `4` classes into `[14_2]` via the informal `D₄` bridge above) |
| Rows `47–50` (`X2 = T(1, 2; 3, 1)`, 1 `D₄` orbit, 4 pres.) | `("xxxxyXy", "yyyxYYx")` | **`4` separate `~_{AC}` classes** | **Rank-2 `D₆`-invariance** (`acEquiv_twistedDihedralAut_length14CensusX2`, `≤ 4` `~_{AC}` classes; unbounded rank-2 merges open) + **1-stabilized full `Aut(F₂)` collapse** (`acEquiv_stabilizePresentation_applyAut_length14CensusX2`) |
