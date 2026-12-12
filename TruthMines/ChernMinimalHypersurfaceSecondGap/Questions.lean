import TruthMines.Frontier
import TruthMines.ChernMinimalHypersurfaceSecondGap.QuarticOmoriYauCascadeAndSecondGap

/-!
# Named Questions and Frontier for Chern's Second Gap Conjecture

This module registers the settled second-pinching theorems proved in
`TruthMines.ChernMinimalHypersurfaceSecondGap` over the principal-frame 4-jet and maximum-principle
model structures `CompleteCSCMinimalHypersurfaceModel` and `CompactCSCMinimalHypersurfaceModel`
(whose geometric derivation from Riemannian minimal immersions into `𝕊^{n+1}(1)` and the PDE
Omori–Yau maximum principle lies outside current Mathlib scope), together with the remaining open
full Chern second gap conjecture (`S > n ⟹ 2 n ≤ S` for `n ≥ 4`), for `#frontier` and
`#frontier_json`.

## Settled questions in this package

* `ChernSecondGapGt21Div13AllDim` (settled by `chernSecondGapGt21Div13AllDim_proved`):
  For every dimension `n ≥ 4` and every complete minimal hypersurface model
  `M : CompleteCSCMinimalHypersurfaceModel n S` with constant scalar curvature and `S > n`, one has
  `S > (21 / 13) n ≈ 1.6153846 n`, strictly improving the `S > (8 / 5) n = 1.6000 n` all-dimension
  bound of Li–Xu–Xu–Zhao (`arXiv:2611.40480v1`, November 30, 2026) and the `S > (3 / 2) n` bound of
  Cheng–Li–Wei–Yin (`arXiv:2610.05276v2`, October 2026).
* `ChernCompactSecondGapGt21Div13AllDim` (settled by `chernCompactSecondGapGt21Div13AllDim_proved`):
  Closed-hypersurface specialization `S > (21 / 13) n` for all `n ≥ 4` on
  `CompactCSCMinimalHypersurfaceModel n S`.
* `ChernSecondGapGt5Div3LowDim` (settled by `chernSecondGapGt5Div3LowDim_proved`):
  Low-dimension improvement `S > (5 / 3) n ≈ 1.6666667 n` for `4 ≤ n ≤ 8` on every
  `CompleteCSCMinimalHypersurfaceModel n S` with `S > n`.
* `ChernCompactSecondGapGt5Div3LowDim` (settled by `chernCompactSecondGapGt5Div3LowDim_proved`):
  Closed-hypersurface specialization `S > (5 / 3) n` for `4 ≤ n ≤ 8` on
  `CompactCSCMinimalHypersurfaceModel n S`.

## Open frontier questions

* `ChernFullSecondGapConjecture`:
  Full Chern second gap conjecture `S > n ⟹ 2 n ≤ S` for complete CSC minimal hypersurface models
  in all dimensions `n ≥ 4` (`n = 3` was settled by Peng–Terng 1983).
* `ChernCompactFullSecondGapConjecture`:
  Full Chern second gap conjecture `S > n ⟹ 2 n ≤ S` for closed CSC minimal hypersurface models in
  all dimensions `n ≥ 4`.
-/

set_option autoImplicit false

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

/-! ## Settled pinching theorems -/

/-- **All-Dimensions Improved Second Pinching Bound (`S > (21 / 13) n` for all `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `(21 / 13) n < S`, strictly surpassing the
`S > (8 / 5) n` bound of Li–Xu–Xu–Zhao (`arXiv:2611.40480v1`). -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "constant scalar curvature" "second pinching" "Omori Yau"]
def ChernSecondGapGt21Div13AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (21 / 13 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt21Div13AllDim_proved : ChernSecondGapGt21Div13AllDim :=
  fun _ _ hn M hnS => second_gap_gt_21_div_13 hn M hnS

/-- **Closed CSC Minimal Hypersurface All-Dimensions Pinching Bound (`S > (21 / 13) n`, `n ≥ 4`)**:
every closed CSC minimal hypersurface model `M : CompactCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `(21 / 13) n < S`. -/
@[open_question, search_keys "Chern conjecture" "closed minimal hypersurface" "constant scalar curvature" "second gap"]
def ChernCompactSecondGapGt21Div13AllDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (21 / 13 : ℝ) * (n : ℝ) < S

theorem chernCompactSecondGapGt21Div13AllDim_proved : ChernCompactSecondGapGt21Div13AllDim :=
  fun _ _ hn M hnS => compact_second_gap_gt_21_div_13 hn M hnS

/-- **Low-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 8`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `4 ≤ n ≤ 8` with `S > n` satisfies `(5 / 3) n < S`. -/
@[open_question, search_keys "Chern conjecture" "minimal hypersurface" "second pinching" "low dimension" "constant scalar curvature"]
def ChernSecondGapGt5Div3LowDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

theorem chernSecondGapGt5Div3LowDim_proved : ChernSecondGapGt5Div3LowDim :=
  fun _ _ hn4 hn8 M hnS => second_gap_gt_5_div_3_of_le_8 hn4 hn8 M hnS

/-- **Closed Low-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 8`)**:
every closed CSC minimal hypersurface model `M : CompactCSCMinimalHypersurfaceModel n S` of
dimension `4 ≤ n ≤ 8` with `S > n` satisfies `(5 / 3) n < S`. -/
@[open_question, search_keys "Chern conjecture" "closed minimal hypersurface" "low dimension" "second pinching" "Simons identity"]
def ChernCompactSecondGapGt5Div3LowDim : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → n ≤ 8 → CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → (5 / 3 : ℝ) * (n : ℝ) < S

theorem chernCompactSecondGapGt5Div3LowDim_proved : ChernCompactSecondGapGt5Div3LowDim :=
  fun _ _ hn4 hn8 M hnS => compact_second_gap_gt_5_div_3_of_le_8 hn4 hn8 M hnS

/-! ## Open frontier questions -/

/-- **Full Chern Second Gap Conjecture (Complete CSC Minimal Hypersurface Models, `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `2 n ≤ S`. -/
@[open_question, search_keys "Chern conjecture" "second gap conjecture" "Peng Terng" "minimal hypersurface in sphere" "constant scalar curvature"]
def ChernFullSecondGapConjecture : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → 2 * (n : ℝ) ≤ S

/-- **Full Chern Second Gap Conjecture (Closed CSC Minimal Hypersurface Models, `n ≥ 4`)**:
every closed CSC minimal hypersurface model `M : CompactCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `2 n ≤ S`. -/
@[open_question, search_keys "Chern conjecture" "closed minimal hypersurface" "second pinching" "Simons identity" "isoparametric hypersurface"]
def ChernCompactFullSecondGapConjecture : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → 2 * (n : ℝ) ≤ S

end TruthMines.ChernMinimalHypersurfaceSecondGap
