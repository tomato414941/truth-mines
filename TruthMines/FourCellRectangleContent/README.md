# The Four-Cell Rectangle-Content Theorem and Crossing-Piece Lower Bounds

This package resolves **Open Problem 3 ("The four-cell lemma / rectangle-content bound")** of
[Ruhollah Majdoddin, *Lowered crossover points of Anthropic's subexponential 3-SAT algorithm*](https://arxiv.org/abs/2610.41622)
(`arXiv:2610.41622v1`, §§4.4, 4.8, and §5 Item 3) in the affirmative over every field $F$ with
arbitrary internal cell spaces and **no restriction against over-full pieces**, refutes the
conjectured **ideal crossing pieces** (`arXiv:2610.41622v1`, Remark 2.9, §2.5 Table 3, §4.6
Table 8, and §5 Item 1) directly on the crossing-piece formalization ported under Apache-2.0 into
`TruthMines.Core.Combinatorics.CrossingPieces`, and extends the sub-cell mixed-flattening method
to $2^p$-cell hypercube multi-merge configurations (`arXiv:2610.41622v1`, §4.8 and §5 Item 4).

## Main theorems

1. **Oriented Sub-Cell Mixed Flattening on $2^p$ Cells**
   ([OrientedMixedFlattening.lean](OrientedMixedFlattening.lean)):
   * `exists_piece_simultaneous_oriented_rank_bound` & `exists_piece_uniform_oriented_rank_bound`:
     For any $2^p$-cell multigraph $G$, any exact decomposition $\alpha f_G = \sum_{i \in I} \pi_i$
     ($\alpha \neq 0$) over any field $F$ (allowing arbitrary over-full pieces), any active edge
     subset $S \subseteq E$, and any orientation $\mathrm{dir} : E \to \mathrm{Bool}$, there exists
     a **single piece** $i \in I$ simultaneously satisfying
     $$N^{r_m^+(S,\mathrm{dir}) - r_m^-(S,\mathrm{dir})} \le |I| \cdot \operatorname{rank}(\mathrm{mergeMatrix}_m(\pi_i))$$
     across all $m \in \{0, \dots, p-1\}$.
   * `hypercube_monotone_no_trade`: Every coordinate-monotone $2^p$-cell configuration admits zero
     rank trade across all $p$ merges simultaneously, even with over-full pieces.
   * `threeCube_fourSpaceDiagonals_half_floor`: On the four crossing space diagonals of $\{0,1\}^3$
     ($r_0 = r_1 = r_2 = 4$), a single piece simultaneously has rank at least $N^2 / |I|$ across
     all three merges (per-merge rate $\ge 1/2$, strictly above the $1/3$ single-merge floor).

2. **Resolution of the Four-Cell Rectangle-Content Conjecture**
   ([RectangleContent.lean](RectangleContent.lean)):
   For any four-cell multigraph $C = (d, a, v_1, v_2, h_1, h_2)$ with Merge 1 count
   $r_1 = d + a + v_1 + v_2$, Merge 2 count $r_2 = d + a + h_1 + h_2$, and rectangle content
   $\mu = \min(d, a)$:
   * `fourCell_discrete_trade_spectrum`: For every integer $0 \le k \le 2\min(d, a)$ and every
     decomposition $\sum_{i \in I} \pi_i = \alpha f_C$ ($\alpha \neq 0$) over any field $F$ with
     arbitrary over-full pieces allowed, a **single piece** $i \in I$ simultaneously satisfies
     $$N^{r_1 - k} \le |I| \cdot \operatorname{rank}(M_1(\pi_i)), \qquad N^{r_2 - (2\min(d,a) - k)} \le |I| \cdot \operatorname{rank}(M_2(\pi_i)).$$
   * `fourCell_no_trade_of_rectContent_zero`, `k4MinusDiagonal_no_trade`, and
     `fourCycle_no_trade_overfull`: Settles both open benchmark configurations named in
     `arXiv:2610.41622v1` §4.4, §4.8, and §5 Item 3 ($K_4$ minus one diagonal and the 4-cycle with
     over-full pieces).
   * `fourCell_continuous_mixture_trade_bound`: Proves the continuous adversary mixture bound
     ($\theta \in [0, 1]$) showing that $v$-, $h$-, and excess diagonal edges $|d - a|$ always pay
     in full while at most $\min(d, a)$ rectangles trade cost one-for-one between the two merges.

3. **Refutation of Ideal Crossing Pieces and Two-Sided Rate Window**
   ([CrossingPiecesBounds.lean](CrossingPiecesBounds.lean)):
   * `crossingPieces_simultaneous_half_floor` & `no_subhalf_min_crossing_decomposition`: Every
     integer crossing decomposition $\sum_{i \in I} A_i = d \cdot \mathrm{cross}$ ($d \neq 0$)
     contains a single piece simultaneously paying $2^\lambda \le |I| \cdot 2^{c_i^{\mathrm{row}}}$
     and $2^\lambda \le |I| \cdot 2^{c_i^{\mathrm{col}}}$; whenever $|I| \cdot 2^m < 2^\lambda$, no
     decomposition can satisfy $\min(c_i^{\mathrm{row}}, c_i^{\mathrm{col}}) \le m$ for all $i \in I$.
   * `family_is_not_ideal_crossing`: Refutes the generalized ideal crossing-piece family
     $\{(2\lambda, x\lambda), (x\lambda, 2\lambda)\}$ directly on `CrossingPieces.Family.Is` for
     every $x < 1$ (including $x = 0$).
   * `family_is_rho_ge_half` & `crossingPieces_rate_window`: Establishes $1/2 \le \rho$ for every
     asymptotically realizable `CrossingPieces.Family.Is` rate $\rho$, paired with unconditional
     non-vacuity `(Eight.eightFamily lam).Is (11 / 12) 8` ($1 \le \lambda$) from
     `TruthMines.Core.Combinatorics.CrossingPieces.EightSquare`.

## Key idea

Cell-grouped 4-party rank invariants, Song-Chen-Sun-Hu inequalities, and quantum functionals
$F^\theta$ treat each cell $z \in \{0,1\}^2$ as an atomic party; an over-full piece (carrying rank
$N^2$ across a single-edge cut via an internal state) can have rank $N^2$ across every cell cut
while still having rank $N^2$ across both merges. Instead, `OrientedMixedFlattening.lean` splits
the edge sub-legs *inside* each cell according to a chosen active edge subset $S \subseteq E$ and
orientation $\mathrm{dir} : E \to \mathrm{Bool}$, sending each active edge's head copy to the row
and tail copy to the column. On $f_G$ this restricts to the $N^{|S|} \times N^{|S|}$ identity
matrix, whereas each backward active edge across merge $m$ leaks at most one bond factor $N$ onto
rows and one onto columns (`HasRankLe.cross_index_penalty`), bounding the mixed rank of $\pi_i$ by
$N^{|S| - r_m^+ + r_m^-} \operatorname{rank}(\mathrm{mergeMatrix}_m(\pi_i))$ regardless of
over-fullness.

## Verification

```sh
LEAN_NUM_THREADS=2 lake build \
  TruthMines.Core.Combinatorics.CrossingPieces.EightSquare \
  TruthMines.FourCellRectangleContent.CrossingPiecesBounds
LEAN_NUM_THREADS=2 python3 -E -B tools/verify_lean.py --jobs 1 --compiled --require-compiled \
  --allow-no-theorems TruthMines/Core/Combinatorics/CrossingPieces/Defs.lean
LEAN_NUM_THREADS=2 python3 -E -B tools/verify_lean.py --jobs 1 --compiled --require-compiled \
  TruthMines/Core/Combinatorics/CrossingPieces/EightSquare.lean \
  TruthMines/FourCellRectangleContent/OrientedMixedFlattening.lean \
  TruthMines/FourCellRectangleContent/RectangleContent.lean \
  TruthMines/FourCellRectangleContent/CrossingPiecesBounds.lean
```
