import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Antidiagonal Shift Structures for the Binary Goldbach Problem and Qazaqzeh–Rawashdeh (`arXiv:2611.09007v1`)

Defines the ordered odd antidiagonal pair partitions, adjacent shift-transition counts, boundary
correction terms, and countermodel ensembles used to formalize and refute the antidiagonal shift
proof strategy of K. Qazaqzeh and A. Rawashdeh, *"An Elementary Proof of the Binary Goldbach
Conjecture"* (`arXiv:2611.09007v1`):

* **Binary Goldbach and Prime-Counting Marginals**:
  `IsBinaryGoldbachSum`, `oddAntidiagonalFirsts`, `oddAdjacentFirsts`, `primeCountingUpTo`, and
  `oddPrimeMarginal`.
* **Antidiagonal Pair Classes (Definition 2.2 of `arXiv:2611.09007v1`)**:
  `qrPairCountG` (`(P, P)`), `qrPairCountD` (`(¬P, ¬P)`), `qrPairCountH` (`(P, ¬P)`), and
  `qrPairCountK` (`(¬P, P)`), parameterized over any decidable predicate `P : ℕ → Prop`.
* **Adjacent Shift Counts `R_1, R_2, R_3, R_4` and Omitted Endpoint Boundary Term**:
  `qrShiftR1`, `qrShiftR2`, `qrShiftR3`, `qrShiftR4`, and `qrBoundaryH` capturing the two endpoint
  pairs `(3, 2n - 1)` and `(2n - 1, 3)` of `I_{2n + 2}` outside the image of `ψ(x, y) = (x + 2, y)`.
* **Inductive-Step Countermodel and Hypothesis Bundle**:
  `initialOddSubset`, `qrCountermodelA1`, `qrCountermodelA2`, `qrCountermodelB1`,
  `qrCountermodelB2`, `qrCountermodelSet`, and `QRInductiveStepHypotheses`.
-/

set_option autoImplicit false

namespace TruthMines.GoldbachSpectralReflection

/-! ## Binary Goldbach Predicate and Antidiagonal Index Sets -/

/-- `IsBinaryGoldbachSum m` holds when `m` is expressible as a sum of two odd primes `p + q = m`. -/
def IsBinaryGoldbachSum (m : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 3 ≤ p ∧ 3 ≤ q ∧ p + q = m

/-- Ordered odd antidiagonal first coordinates `I_m = {3 ≤ u ≤ m - 3 : Odd u}` indexing ordered odd
pairs `(u, m - u)` with `u, m - u ≥ 3`. For `m = 2 * x` (`x ≥ 2`), this has cardinality `x - 2`,
matching `I_{2x} = {(2i + 1, 2x - 2i - 1) : 1 ≤ i ≤ x - 2}` in `arXiv:2611.09007v1`. -/
def oddAntidiagonalFirsts (m : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (m - 3)).filter Odd

/-- Interior odd first coordinates `{3 ≤ u ≤ 2n - 5 : Odd u}` indexing the coupled shift pairs
`((u, 2n - u), (u + 2, 2n - u - 2)) ∈ ℐ_{2n}` on page 5 of `arXiv:2611.09007v1`. -/
def oddAdjacentFirsts (n : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (2 * n - 5)).filter Odd

/-- Standard prime-counting function `π(y) = |{p ∈ [1, y] : Nat.Prime p}|`, including `p = 2`
whenever `2 ≤ y`. -/
def primeCountingUpTo (y : ℕ) : ℕ :=
  ((Finset.Icc 1 y).filter Nat.Prime).card

/-- Exact odd-prime marginal `π_odd(m - 3) = |{u ∈ I_m : Nat.Prime u}|` counting odd primes in
`[3, m - 3]`. -/
def oddPrimeMarginal (m : ℕ) : ℕ :=
  ((oddAntidiagonalFirsts m).filter Nat.Prime).card

/-! ## Antidiagonal Pair Counts and Shift-Transition Counts (`arXiv:2611.09007v1`, Def. 2.2 & p. 5) -/

/-- `G_P(m)`: count of ordered odd pairs `(u, m - u)` (`u ∈ I_m`) with `P u` and `P (m - u)`. -/
def qrPairCountG (m : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((oddAntidiagonalFirsts m).filter (fun u => P u ∧ P (m - u))).card

/-- `D_P(m)`: count of ordered odd pairs `(u, m - u)` (`u ∈ I_m`) with `¬ P u` and `¬ P (m - u)`. -/
def qrPairCountD (m : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((oddAntidiagonalFirsts m).filter (fun u => ¬ P u ∧ ¬ P (m - u))).card

/-- `H_P(m)`: count of ordered odd pairs `(u, m - u)` (`u ∈ I_m`) with `P u` and `¬ P (m - u)`
(first entry in `P`, second outside `P`, matching `ℋ(2n)` in Definition 2.2 of
`arXiv:2611.09007v1`). -/
def qrPairCountH (m : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((oddAntidiagonalFirsts m).filter (fun u => P u ∧ ¬ P (m - u))).card

/-- `K_P(m)`: count of ordered odd pairs `(u, m - u)` (`u ∈ I_m`) with `¬ P u` and `P (m - u)`
(first entry outside `P`, second in `P`, matching `𝒦(2n)` in Definition 2.2 of
`arXiv:2611.09007v1`). -/
def qrPairCountK (m : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((oddAntidiagonalFirsts m).filter (fun u => ¬ P u ∧ P (m - u))).card

/-- Shift count `R_1(n, P)` (`arXiv:2611.09007v1`, p. 5, first list case 2): `u ∈ oddAdjacentFirsts n`
with `P u`, `P (u + 2)`, `P (2n - 2 - u)`, and `¬ P (2n - u)`. -/
def qrShiftR1 (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((oddAdjacentFirsts n).filter
    (fun u => P u ∧ P (u + 2) ∧ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u))).card

/-- Shift count `R_2(n, P)` (`arXiv:2611.09007v1`, p. 5, first list case 4): `u ∈ oddAdjacentFirsts n`
with `¬ P u`, `P (u + 2)`, `¬ P (2n - 2 - u)`, and `¬ P (2n - u)`. -/
def qrShiftR2 (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((oddAdjacentFirsts n).filter
    (fun u => ¬ P u ∧ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u))).card

/-- Shift count `R_3(n, P)` (`arXiv:2611.09007v1`, p. 5, second list case 1): `u ∈ oddAdjacentFirsts n`
with `P u`, `P (u + 2)`, `¬ P (2n - 2 - u)`, and `P (2n - u)`. -/
def qrShiftR3 (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((oddAdjacentFirsts n).filter
    (fun u => P u ∧ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ P (2 * n - u))).card

/-- Shift count `R_4(n, P)` (`arXiv:2611.09007v1`, p. 5, second list case 4): `u ∈ oddAdjacentFirsts n`
with `P u`, `¬ P (u + 2)`, `¬ P (2n - 2 - u)`, and `¬ P (2n - u)`. -/
def qrShiftR4 (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((oddAdjacentFirsts n).filter
    (fun u => P u ∧ ¬ P (u + 2) ∧ ¬ P (2 * n - 2 - u) ∧ ¬ P (2 * n - u))).card

/-- Boundary contribution `B(n, P) ∈ {0, 1}` to `H_P(2n + 2)` from the two endpoint pairs
`(3, 2n - 1)` and `(2n - 1, 3)` of `I_{2n + 2}` omitted by `ψ(u, 2n - u) = (u + 2, 2n - u)`. -/
def qrBoundaryH (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  (if P 3 ∧ ¬ P (2 * n - 1) then 1 else 0) +
  (if P (2 * n - 1) ∧ ¬ P 3 then 1 else 0)

/-! ## Inductive-Step Countermodel Construction -/

/-- Initial contiguous odd block `{3, 5, …, 2 * count + 1}` of cardinality `count`. -/
def initialOddSubset (count : ℕ) : Finset ℕ :=
  (Finset.range count).image (fun j => 2 * j + 3)

/-- Lower planted block `A_1(f, g) = {2f + 7 + 12j : j < g}` pairing to sum `2n - 2`. -/
def qrCountermodelA1 (f g : ℕ) : Finset ℕ :=
  (Finset.range g).image (fun j => 2 * f + 7 + 12 * j)

/-- Lower planted block `A_2(f, g) = {2f + 13 + 12j : j < g}` pairing to sum `2n`. -/
def qrCountermodelA2 (f g : ℕ) : Finset ℕ :=
  (Finset.range g).image (fun j => 2 * f + 13 + 12 * j)

/-- Reflected upper block `B_1(n, f, g) = {(2n - 2) - (2f + 7 + 12j) : j < g}` pairing with `A_1`
at level `2n - 2`. -/
def qrCountermodelB1 (n f g : ℕ) : Finset ℕ :=
  (Finset.range g).image (fun j => (2 * n - 2) - (2 * f + 7 + 12 * j))

/-- Reflected upper block `B_2(n, f, g) = {2n - (2f + 13 + 12j) : j < g}` pairing with `A_2`
at level `2n`. -/
def qrCountermodelB2 (n f g : ℕ) : Finset ℕ :=
  (Finset.range g).image (fun j => (2 * n) - (2 * f + 13 + 12 * j))

/-- Full inductive-step countermodel set `S(m, g)` at `n = 105 * m + 3` with prescribed positive
Goldbach multiplicity `2 * g` on both inductive levels `2(n - 1)` and `2n`, exact odd-prime
marginals across `{2(n - 1), 2n, 2(n + 1)}`, `R_1 = R_3 = 0`, and zero Goldbach pairs at `2(n + 1)`. -/
def qrCountermodelSet (m g : ℕ) : Finset ℕ :=
  let n := 105 * m + 3
  let f := oddPrimeMarginal (2 * n) - 4 * g
  initialOddSubset f ∪
    qrCountermodelA1 f g ∪
    qrCountermodelA2 f g ∪
    qrCountermodelB1 n f g ∪
    qrCountermodelB2 n f g

/-- Bundle of all hypotheses invoked in the inductive step (Case 1, pages 4–6) of
Qazaqzeh and Rawashdeh (`arXiv:2611.09007v1`) around level `2n` at Goldbach multiplicity `2 * g`:
* `three_le_n` and `goldbach_mult_pos`: `n ≥ 3` and positive multiplicity parameter `g ≥ 1`;
* `exact_odd_prime_marginals`: `P` has the exact true odd-prime marginal `oddPrimeMarginal (2 * x)`
  on all three consecutive levels `x ∈ {n - 1, n, n + 1}`;
* `lemma24_eq2` and `lemma24_eq3`: Lemma 2.4 marginal equations (2)–(3) hold on all three levels;
* `eq5_subhalf_density`: Equation (5) prime-density bound holds in strengthened form
  `2 * oddPrimeMarginal (2 * x) < x - 2` (`α(2x) < 1 < 2`) on all three levels;
* `ind_hyp_prev` and `ind_hyp_curr`: both prior levels satisfy the strong induction hypothesis with
  prescribed positive Goldbach multiplicity `G_P(2n - 2) = 2 * g > 0` and `G_P(2n) = 2 * g > 0`;
* `case1_R1_zero` and `case1_R3_zero`: both shift counts assumed `o(n / ln^2 n)` in Case 1 vanish
  identically (`R_1(n, P) = 0` and `R_3(n, P) = 0`). -/
structure QRInductiveStepHypotheses (n g : ℕ) (P : ℕ → Prop) [DecidablePred P] : Prop where
  three_le_n : 3 ≤ n
  goldbach_mult_pos : 1 ≤ g
  exact_odd_prime_marginals :
    ∀ x ∈ ({n - 1, n, n + 1} : Finset ℕ),
      ((oddAntidiagonalFirsts (2 * x)).filter P).card = oddPrimeMarginal (2 * x)
  lemma24_eq2 :
    ∀ x ∈ ({n - 1, n, n + 1} : Finset ℕ),
      qrPairCountG (2 * x) P + qrPairCountH (2 * x) P = oddPrimeMarginal (2 * x)
  lemma24_eq3 :
    ∀ x ∈ ({n - 1, n, n + 1} : Finset ℕ),
      qrPairCountD (2 * x) P + qrPairCountK (2 * x) P = (x - 2) - oddPrimeMarginal (2 * x)
  eq5_subhalf_density :
    ∀ x ∈ ({n - 1, n, n + 1} : Finset ℕ),
      2 * oddPrimeMarginal (2 * x) < x - 2
  ind_hyp_prev : qrPairCountG (2 * (n - 1)) P = 2 * g
  ind_hyp_curr : qrPairCountG (2 * n) P = 2 * g
  case1_R1_zero : qrShiftR1 n P = 0
  case1_R3_zero : qrShiftR3 n P = 0

end TruthMines.GoldbachSpectralReflection
