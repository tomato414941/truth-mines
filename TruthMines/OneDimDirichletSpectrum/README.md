# The One-Dimensional Dirichlet Spectrum and Origin of the Ray (`TruthMines.OneDimDirichletSpectrum`)

Pure-kernel Lean 4 formalization establishing an explicit open spectral gap
`𝒟 ∩ (6008 / 1000, 6011 / 1000) = ∅` above `6` and advancing the world-record lower bound on the
**origin of the ray** `μ := inf { R ∈ ℝ | [R, +∞) ⊆ 𝒟 }` in the classical one-dimensional
Dirichlet spectrum to

$$\mu \ge \frac{6011}{1000} = 6.011,$$

strictly surpassing Maksim Lavrov's lower bound
`μ ≥ (381780528649 + 35642709 √21) / 64088662090 ≈ 5.959656...` (`arXiv:2610.03787v1`).

## Mathematical Context

For an irrational real number `\alpha = [a_0; a_1, a_2, \dots]` (`a_n \ge 1` for `n \ge 1`), the
classical one-dimensional Dirichlet approximation constant (Szekeres 1937; Diviš–Novák 1973;
Ivanov 1982; Lavrov `arXiv:2610.03787v1`, §§1–2) is governed by the continued-fraction product

$$d_n(\alpha) := [a_n; a_{n-1}, \dots, a_1] \cdot [a_{n+1}; a_{n+2}, \dots], \qquad d(\alpha) := \limsup_{n \to \infty} d_n(\alpha) \in \overline{\mathbb{R}},$$

the finite one-dimensional **Dirichlet spectrum**

$$\mathcal{D} := \{ d(\alpha) \in \mathbb{R} \mid \alpha \in \mathbb{R} \setminus \mathbb{Q} \},$$

and the **origin of the ray**

$$\mu := \inf \{ R \in \mathbb{R} \mid [R, +\infty) \subseteq \mathcal{D} \}.$$

(Since `+\infty` is attained by `d(\alpha)` on `\mathbb{R} \setminus \mathbb{Q}`, the defining sets
`\{ R \in \mathbb{R} \mid [R, +\infty) \subseteq \mathcal{D} \}` and
`\{ R \in \mathbb{R} \mid [R, +\infty] \subseteq \mathcal{D}_{\mathrm{ext}} \}` are identical.)

| Reference | Upper bound on `\mu` | Lower bound on `\mu` (via open gap in `\mathcal{D}`) |
| :--- | :--- | :--- |
| Diviš & Novák (1973) | `12 + 8\sqrt{2} \approx 23.3137` | — |
| Ivanov (1982) | `10 + 6\sqrt{2} \approx 18.4853` | — |
| Lavrov (`arXiv:2610.03787v1`, Sep 2026) | `\frac{448875 + 1611\sqrt{67773}}{46982} \approx 18.4809` | `\frac{381780528649 + 35642709\sqrt{21}}{64088662090} \approx 5.959656` |
| **This package** | (`[52, +\infty) \subseteq \mathcal{D}` proved internally for `sInf` nonemptiness) | **`6011 / 1000 = 6.011`** via `\mathcal{D} \cap (6.008, 6.011) = \emptyset` |

## Main Machine-Checked Results

1. **Continued-Fraction Formalization and Mathlib `GenContFract.of` Bridge** (`Definitions.lean`):
   * Defines Gauss-map iterates `gaussIter α n`, partial quotients `cfDigit α n`, backward finite
     continued fractions `cfBack α n = [a_n; a_{n-1}, ..., a_1]`, Dirichlet terms
     `dirichletTerm α n`, `EReal`-valued `dirichletValue α`, `dirichletSpectrum`, and
     `dirichletRayOrigin`, and proves `gcf_partDens_get?_eq_cfDigit` linking `cfDigit α (n + 1)`
     directly to `(GenContFract.of α).partDens.get? n`.

2. **Admissible-Alphabet Reduction and Explicit Open Spectral Gap `(6.008, 6.011)`**
   (`ContinuedFractionBounds.lean`, `GapCertificate.lean`):
   * Proves that any irrational `α` with `d(α) < 6049 / 1000` eventually has partial quotients in
     `{1, 2, 3, 4}` (`eventually_cfDigit_le_four`) with every sufficiently far adjacent pair
     satisfying `AdmissiblePair` (`1` paired with `{1, 2, 3, 4}`, `2` paired with `{1, 2}`, and
     `3, 4` paired only with `1`, `eventually_admissiblePair`), and bounds infinite admissible
     tails within the self-consistent rational outer envelopes `[mRat d, MRat d]` (`mRat 1 = 1527 / 1000`,
     `MRat 1 = 4829 / 1000`, `mRat 2 = 2527 / 1000`, `MRat 2 = 2766 / 1000`,
     `mRat 3 = 3207 / 1000`, `MRat 3 = 3655 / 1000`, `mRat 4 = 4207 / 1000`,
     `MRat 4 = 4655 / 1000`).
   * Certifies by pure kernel reduction (`noSurvivors_6008_6011`, `by decide`, zero `native_decide`)
     that outward admissible expansion of centered length-`2(k + 1)` partial-quotient windows over
     `9` expansion steps leaves zero surviving words for `(6008 / 1000, 6011 / 1000)` (peaking at
     `79` words at step `3` before collapsing to `0` at step `9`), yielding
     ```lean
     theorem dirichletSpectrum_inter_Ioo_empty :
         dirichletSpectrum ∩ Set.Ioo (6008 / 1000 : ℝ) (6011 / 1000 : ℝ) = ∅
     ```

3. **Unconditional Ray Nonemptiness and World-Record Lower Bound `μ ≥ 6011 / 1000`**
   (`RayExistence.lean`, `RayRealization.lean`):
   * Avoids both the `sInf ∅ = 0` vacuity trap on `ℝ` and any unproved literature ray-existence
     hypothesis by proving `Ici_52_subset_dirichletSpectrum : Set.Ici (52 : ℝ) ⊆ dirichletSpectrum`
     (`dirichletRaySet_nonempty`) and `exists_irrational_dirichletValue_eq_top` directly from first
     principles:
     - Constructs an irrational `α ∈ (0, 1)` realizing any prescribed partial-quotient sequence
       `a : ℕ → ℕ` (`1 ≤ a n`, `exists_irrational_with_cfDigit`);
     - Proves a **monotone-gap multiplicative Hall bridge theorem** (`MultBridgeTree.hallStep_preserves`)
       and instantiates it on the three-stage binary split tree `knTree N hN` (`N ≥ 7`) of
       `K_N = { [N; b_0, b_1, ...] | b_j ∈ {1, 2, 3, 4} }` (`mF4 = (1 + √2) / 2`,
       `MF4 = 2 + 2√2`), proving `exists_KN_mul_KN'` via `4 / 5` additive thickness and `4 / 5`
       monotone-gap contraction across all three binary splits;
     - Concatenates centered block words
       `W_k = [b_{2k+1}, ..., b_0, N, N', c_0, ..., c_{2k+1}]` (`N' ∈ {N, N + 1}`) so that center
       terms converge to `z` at rate `O(4^{-k})` while all non-center terms satisfy
       `d_m(α) ≤ 5(N + 2) < z`.
   * Combines `le_csInf dirichletRaySet_nonempty` with `dirichletSpectrum_inter_Ioo_empty` to
     establish
     ```lean
     theorem dirichletRayOrigin_ge_6011 :
         (6011 / 1000 : ℝ) ≤ dirichletRayOrigin
     ```

## Module Layout

* `Definitions.lean` — Gauss-map iterates, Mathlib `GenContFract.of` partial-quotient bridge,
  `dirichletTerm`, `dirichletValue`, `dirichletSpectrum`, and `dirichletRayOrigin`.
* `ContinuedFractionBounds.lean` — asymptotic digit cap `≤ 4`, `AdmissiblePair` reduction below
  `6049 / 1000`, Fibonacci denominator growth, and rational outer envelopes `[mRat, MRat]`.
* `GapCertificate.lean` — pure-kernel rational interval certificate `checkNoSurvivors` (`by decide`)
  and soundness proof `dirichletSpectrum_inter_Ioo_empty`.
* `RayExistence.lean` — continued-fraction sequence realization `exists_irrational_with_cfDigit`,
  monotone-gap `MultBridgeTree`, `CFMat` Möbius difference formulas, and `knTree N hN` (`N ≥ 7`).
* `RayRealization.lean` — Hall orbit product extraction `exists_KN_mul_KN'`, centered block
  concatenation `Ici_52_subset_dirichletSpectrum`, `dirichletRaySet_nonempty`,
  `exists_irrational_dirichletValue_eq_top`, and `dirichletRayOrigin_ge_6011`.
* `Questions.lean` — `@[open_question, search_keys ...]` registrations of the settled theorem
  `OneDimDirichletSpectrumGapAndRayOrigin6011` and open frontier question
  `OneDimDirichletSpectrumGapAboveSevenQuestion`.
