import TruthMines.Frontier
import TruthMines.SeparatedSubsetSumsHarperBound.NotikConjecture

/-!
# Named Questions and Frontier for Separated Subset Sums at the Harper Bound

Let `f_ℤ(n)` (`intDistinctSubsetSumMin n`, **Erdős Problem #1 / OEIS A276661**) denote the minimum
possible maximum entry among `n` positive integers whose `2^n` subset sums are pairwise distinct,
and let `f_ℝ(n)` (`realSeparatedThreshold n`) denote the infimum of `max_i x_i` over positive real
`n`-tuples `x = (x_1, ..., x_n)` whose `2^n` subset sums are pairwise separated by at least `1`.

### Prior Literature

* **Simone Costa and Stefano Della Fiore** (`arXiv:2609.27941v1`, August 2026) proved via
  discrete hypercube isoperimetry that `f_ℤ(n) ≥ H_n := ∑_{j=0}^{n-1} C(j, ⌊j/2⌋)` for every
  `n ≥ 1`, which is tight for `1 ≤ n ≤ 5` (`1, 2, 4, 7, 13`).
* **Esther Notik** (`arXiv:2611.17360v1`, October 2026) extended the Harper bound to positive
  real `1`-separated tuples (`f_ℝ(n) ≥ H_n`, Theorem 1.2) and conjectured in Section 7, Item 3
  that `f_ℝ(n) ≥ H_n + 1` holds for every `n ≥ 6`.
* **Aafi Khan Malek** (`Hexagon 2612.00485v1`, November/December 2026) and **Scott Schubr**
  (`Zenodo 10.5281/zenodo.24803361`, December 2026) proved equivalence of `f_ℝ(n) ≥ H_n + 1` and
  `f_ℤ(n) ≥ H_n + 1` for `n ≥ 6` and verified the conjecture computationally up to `n = 9`
  (`f_ℝ(9) ≥ 152`), leaving all `n ≥ 10` open.

This module registers our unconditional resolution of Esther Notik's Conjecture for **all `n ≥ 6`**
(`f_ℝ(n) ≥ H_n + 1` and `f_ℤ(n) ≥ H_n + 1`, characterizing `n ∈ {1, 2, 3, 4, 5}` as the exact set
of dimensions attaining `H_n`), alongside open next questions in `#frontier` (`f_ℝ(n) ≥ H_n + 2`
for all `n ≥ 8`, and Erdős's `$500` exponential-growth conjecture `f_ℤ(n) ≥ c · 2^n`).
-/

set_option autoImplicit false

namespace TruthMines.SeparatedSubsetSumsHarperBound

/-! ## Settled questions -/

/-- **Esther Notik's Conjecture on Real `1`-Separated Subset Sums (`arXiv:2611.17360v1`, §7 Item 3)**:
For every `n ≥ 6`, every positive real `n`-tuple `x : Fin n → ℝ` whose `2^n` subset sums are
pairwise separated by at least `1` has a coordinate `≥ harperH n + 1`, and equivalently
`((harperH n + 1 : ℕ) : ℝ) ≤ realSeparatedThreshold n`. -/
@[open_question, search_keys "Esther Notik conjecture" "separated subset sums" "Harper bound H_n + 1" "arXiv 2611.17360"]
def EstherNotikConjecture : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    ((harperH n + 1 : ℕ) : ℝ) ≤ realSeparatedThreshold n ∧
    ∀ x : Fin n → ℝ, IsOneSeparatedPosTuple n x →
      ∃ i : Fin n, ((harperH n + 1 : ℕ) : ℝ) ≤ x i

theorem estherNotikConjecture_proved : EstherNotikConjecture :=
  fun _ hn => ⟨notik_conjecture_realSeparatedThreshold hn, fun _ hx => notik_conjecture_real hn hx⟩

/-- **Strict Harper `+ 1` Lower Bound and Exact `n ≤ 5` Sharpness Dichotomy for Erdős Problem #1 (`OEIS A276661`)**:
For every `n ≥ 6`, `harperH n + 1 ≤ intDistinctSubsetSumMin n` (every `n`-element set of positive
integers with distinct subset sums has maximum entry at least `H_n + 1`, strictly improving
Costa and Della Fiore `arXiv:2609.27941v1`), and for all `n ≥ 1`,
`intDistinctSubsetSumMin n = harperH n ↔ n ≤ 5` and
`realSeparatedThreshold n = harperH n ↔ n ≤ 5`. -/
@[open_question, search_keys "Erdos Problem 1" "distinct subset sums Harper bound" "OEIS A276661" "Costa Della Fiore 2609.27941"]
def ErdosDistinctSubsetSumsStrictHarperThreshold : Prop :=
  (∀ n : ℕ, 6 ≤ n → harperH n + 1 ≤ intDistinctSubsetSumMin n) ∧
  (∀ n : ℕ, 1 ≤ n → (intDistinctSubsetSumMin n = harperH n ↔ n ≤ 5)) ∧
  (∀ n : ℕ, 1 ≤ n → (realSeparatedThreshold n = (harperH n : ℝ) ↔ n ≤ 5))

theorem erdosDistinctSubsetSumsStrictHarperThreshold_proved :
    ErdosDistinctSubsetSumsStrictHarperThreshold :=
  ⟨fun _ hn => harperH_succ_le_intDistinctSubsetSumMin hn,
   fun _ hn => intDistinctSubsetSumMin_eq_harperH_iff hn,
   fun _ hn => realSeparatedThreshold_eq_harperH_iff hn⟩

/-! ## Open next questions in the vein -/

/-- **Second-Order Departure Beyond `n = 7` (`f_ℝ(n) ≥ H_n + 2` for all `n ≥ 8`)**:
At `n = 6`, Conway–Guy's construction `{11, 17, 20, 22, 23, 24}` achieves
`f_ℝ(6) = f_ℤ(6) = 24 = H_6 + 1`, whereas at `n = 7`, `H_7 = 43` and `f_ℤ(7) = 44` (`= H_7 + 1`),
and at `n = 8`, `H_8 = 78` while `f_ℤ(8) = 84 = H_8 + 6`. Does `f_ℝ(n) ≥ H_n + 2` hold for all
`n ≥ 8`? -/
@[open_question, search_keys "real separated subset sums H_n + 2" "Notik separated subset sums" "OEIS A276661 n >= 8"]
def RealSeparatedSubsetSumsHarperPlusTwoFromEight : Prop :=
  ∀ n : ℕ, 8 ≤ n → ((harperH n + 2 : ℕ) : ℝ) ≤ realSeparatedThreshold n

/-- **Erdős's `$500` Distinct Subset Sums Exponential Lower Bound (`Erdős Problem #1`)**:
Does there exist an absolute constant `c > 0` such that `intDistinctSubsetSumMin n ≥ c · 2^n` for
every `n ≥ 1`? -/
@[open_question, search_keys "Erdos Problem 1" "distinct subset sums c 2^n" "Conway Guy sequence" "OEIS A276661"]
def ErdosDistinctSubsetSumsExponentialLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * (2 : ℝ) ^ n ≤ (intDistinctSubsetSumMin n : ℝ)

end TruthMines.SeparatedSubsetSumsHarperBound
