import TruthMines.Frontier
import TruthMines.PlanarHappyEndingProblem.NonagonWeightedBlockBound

/-!
# Named Questions and Frontier for the Planar Happy Ending Problem

This module registers our two unconditional pure-kernel upper-bound advances on the planar
Erdős–Szekeres convex polygon problem ("Happy Ending Problem", OEIS A001197) alongside the
sharpest remaining open frontier conjectures:

* **Settled upper-bound advances**:
  - `NonagonErdosSzekeresUpperBound1443` (`erdos_szekeres_9_le_1443`): proves `ES(9) ≤ 1443` via
    a pure-kernel `142`-block integer-weighted LP dual certificate over the `582`-state two-sided
    residual down-set universe (`D_9 ≤ 517`), strictly improving the best known published explicit
    bound `ES(9) ≤ 1508` (Nassajian Mojarrad & Vlachos, *Discrete Comput. Geom.* 56 (2016),
    165–180, Theorem 1.1; Aichholzer et al., `arXiv:2603.05339`, March 2026, Lemma 10, p. 13) by
    `65` points.
  - `BlockCompressed2DGeneralErdosSzekeresUpperBound`
    (`erdos_szekeres_2d_block_compressed_upper_bound`): proves for every `n ≥ 7` that
    `ES(n) ≤ C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - C((n - 7) / 3 + (n - 2), n - 2) * (n - 2)`
    by packing `C(⌊(n - 7) / 3⌋ + n - 2, n - 2)` pairwise-disjoint `[2] × [n - 2]` horizontal
    `4`-cap blocks indexed by `2`D antitone block profiles, which by literature comparison strictly
    improves all previously published explicit bounds across `9 ≤ n ≤ 105` (at `n = 9` this general
    `2`D formula gives `1501`, while the separate `142`-block certificate
    `erdos_szekeres_9_le_1443` sharpens `n = 9` further to `1443`, and at `n = 10..13` gives
    `ES(10) ≤ 5573`, `ES(11) ≤ 21219`, `ES(12) ≤ 80830`, `ES(13) ≤ 308102`; for `n = 7, 8`,
    Schroeder 2026 established tighter computer-assisted bounds `ES(7) ≤ 81` and `ES(8) ≤ 319`).
* **Open frontier questions**:
  - `PlanarHappyEndingHeptagonConjecture` (`ES(7) = 33`),
  - `ErdosSzekeresConvexPolygonConjecture` (`ES(k) = 2^(k - 2) + 1` for all `k ≥ 3`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PlanarHappyEndingProblem

/-! ## Settled explicit Erdős–Szekeres upper-bound advances -/

/-- **Explicit Nonagon Upper Bound (`ES(9) ≤ 1443`)**:
every general-position set of `1443` points in `ℝ²` contains `9` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `1508` by `65` points). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(9)" "OEIS A001197" "Mojarrad Vlachos 1508"]
def NonagonErdosSzekeresUpperBound1443 : Prop :=
  ErdosSzekeresForcing 9 1443

theorem nonagonErdosSzekeresUpperBound1443_proved :
    NonagonErdosSzekeresUpperBound1443 :=
  erdos_szekeres_9_le_1443

/-- **2D Antitone Block-Compressed General Erdős–Szekeres Upper Bound (`n ≥ 7`)**:
for every `n ≥ 7`, every general-position planar point set of size
`C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - C((n - 7) / 3 + (n - 2), n - 2) * (n - 2)`
contains `n` points in convex position, strictly subtracting `C((n - 7) / 3 + (n - 2), n - 2) * (n - 2)` from the explicit binomial expression of Nassajian Mojarrad & Vlachos (2016, Theorem 1.1) for every `n ≥ 7`. -/
@[open_question, search_keys "Erdos-Szekeres upper bound" "Mojarrad Vlachos 2016" "Happy Ending Problem" "OEIS A001197"]
def BlockCompressed2DGeneralErdosSzekeresUpperBound : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 7) / 3 + (n - 2)).choose (n - 2) * (n - 2))

theorem blockCompressed2DGeneralErdosSzekeresUpperBound_proved :
    BlockCompressed2DGeneralErdosSzekeresUpperBound :=
  fun _ hn => erdos_szekeres_2d_block_compressed_upper_bound hn

/-! ## Open frontier questions -/

/-- **Planar Happy Ending Heptagon Conjecture (`ES(7) = 33`)**:
every general-position set of `33` points in `ℝ²` contains `7` points in convex position. -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(7)" "33" "convex heptagon" "planar"]
def PlanarHappyEndingHeptagonConjecture : Prop :=
  ErdosSzekeresForcing 7 33

/-- **Full Erdős–Szekeres Convex Polygon Conjecture (`ES(k) = 2^(k - 2) + 1`)**:
for every `k ≥ 3`, every general-position set of `2^(k - 2) + 1` points in `ℝ²` contains
`k` points in convex position. -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "2^(k-2)+1" "convex polygon" "planar"]
def ErdosSzekeresConvexPolygonConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ErdosSzekeresForcing k (2 ^ (k - 2) + 1)

end TruthMines.PlanarHappyEndingProblem
