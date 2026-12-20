import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TruthMines.InnerProductDepthThree.Defs

/-!
# Depth-Three Bounded-Fan-In Circuit Bounds for Inner Product (`k ≥ 3`)

Main theorems advancing the open problem of determining the `Σ_3^k` circuit complexity
of `2n`-bit Inner Product `IP_n` for `k ≥ 3`, posed by:
- Golovnev, Kulikov, and Williams (*ITCS 2021*, `doi:10.4230/LIPIcs.ITCS.2021.24`,
  Lemma 21 & Open Problem 22),
- Frankl, Gryaznov, and Talebanfard (*ITCS 2022*, `doi:10.4230/LIPIcs.ITCS.2022.72`,
  Lemma 27 & Section 5),
- Göös, Guan, and Mosnoi (*MFCS 2023* / *Inform. Comput.* 300:105192, 2024,
  `doi:10.1016/j.ic.2024.105192`, Section 1.3),
- Amano (*ISAAC 2023*, `doi:10.4230/LIPIcs.ISAAC.2023.7`, Theorem 1(2)), and
- Gurumukhani, Kleber, Paturi, Rosin, and Talebanfard (*CCC 2026*,
  `doi:10.4230/LIPIcs.CCC.2026.27` / `arXiv:2601.04446v2`, Section 5 Conclusions).
-/

namespace TruthMines.InnerProductDepthThree

/-- **Non-trivial `Σ_3^3` circuit lower bound for Inner Product (`k = 3`)**:
Every `Σ_3^3` circuit computing `IP_n` (`n ≥ 1`) has top fan-in at least
`((13717 / 10000)^n - (1 / 10)^n) / 2 = Ω(1.3717^n) = Ω(2^{0.4559 n})`, strictly
improving the previously best known Parity-reduction lower bound `2^{n/3} ≈ 1.2599^n`
(Golovnev–Kulikov–Williams, ITCS 2021, Lemma 21(2) & Open Problem 22;
Göös–Guan–Mosnoi, Inform. Comput. 2024, §1.3;
Gurumukhani–Kleber–Paturi–Rosin–Talebanfard, CCC 2026, §5). -/
theorem innerProduct_sigma3_three_lower {n : ℕ} (hn : 1 ≤ n)
    (C : Sigma3Circuit n) (hk : C.IsSigma3K 3) (hcomp : C.ComputesIP n) :
    ((13717 : ℝ) / 10000) ^ n - ((1 : ℝ) / 10) ^ n ≤ 2 * (C.length : ℝ) := by
  sorry

/-- **Universal `Σ_3^k` circuit lower bound for Inner Product (`k ≥ 2`)**:
Every `Σ_3^k` circuit computing `IP_n` (`k ≥ 2`, `n ≥ 1`) has top fan-in satisfying
`2^{(13 / (10 k)) n} - (3 / 8)^n ≤ 2 * C.length`, improving the Parity-reduction
exponent `n / k` to `(1.3 / k) n` uniformly across all `k ≥ 2` and resolving the
open question of Gurumukhani–Kleber–Paturi–Rosin–Talebanfard (CCC 2026, §5) asking
for a non-trivial `Σ_3^k` lower bound for `IP_n` for `k ≥ 3`. -/
theorem innerProduct_sigma3_all_k_lower {k n : ℕ} (hk2 : 2 ≤ k) (hn : 1 ≤ n)
    (C : Sigma3Circuit n) (hk : C.IsSigma3K k) (hcomp : C.ComputesIP n) :
    (2 : ℝ) ^ (((13 : ℝ) * (n : ℝ)) / ((10 : ℝ) * (k : ℝ))) - ((3 : ℝ) / 8) ^ n ≤
      2 * (C.length : ℝ) := by
  sorry

/-- **Improved `Σ_3^3` circuit upper bound for Inner Product (`k = 3`)**:
For every `n ≥ 1`, `IP_n` is computed by an explicit `Σ_3^3` circuit of top fan-in
at most `2 (n + 1)^4 · 2^{⌊n / 2⌋}` (with at most `2n` clauses per 3-CNF), improving
both `3^{n/2} ≈ 2^{0.7925 n}` (Golovnev–Kulikov–Williams, ITCS 2021, Lemma 21(2))
and `11^{n/5} ≈ 2^{0.6919 n}` (Amano, ISAAC 2023, Theorem 1(2)) to `O(n^4 · 2^{0.5 n})`. -/
theorem innerProduct_sigma3_three_upper (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : Sigma3Circuit n,
      C.IsSigma3K 3 ∧ C.ComputesIP n ∧ (∀ F ∈ C, F.card ≤ 2 * n) ∧
      C.length ≤ 2 * (n + 1) ^ 4 * 2 ^ (n / 2) := by
  sorry

/-- **Scaling `Σ_3^k` circuit upper bound for Inner Product (`k ≥ 4`)**:
For every `k ≥ 4` and `n ≥ 1`, `IP_n` is computed by a `Σ_3^k` circuit of top fan-in
at most `2 (n + 1)^3 · 2^{⌊n / ⌊k / 2⌋⌋}`, providing an explicit upper bound scaling as
`2^{(2 / k + O(1 / k^2)) n}` across all `k ≥ 4` (Gurumukhani–Kleber–Paturi–Rosin–Talebanfard,
CCC 2026, §5). -/
theorem innerProduct_sigma3_upper (k n : ℕ) (hk4 : 4 ≤ k) (hn : 1 ≤ n) :
    ∃ C : Sigma3Circuit n,
      C.IsSigma3K k ∧ C.ComputesIP n ∧
      C.length ≤ 2 * (n + 1) ^ 3 * 2 ^ (n / (k / 2)) := by
  sorry

end TruthMines.InnerProductDepthThree
