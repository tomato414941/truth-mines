import TruthMines.MajorityMod6.MajorityLowerBound

/-!
# Named Questions and Settled Depth-3 Frontier for `Majority ∉ AC⁰[6]` (`TCS-1056`)

Registers Barrington's 1989 composite-modulus circuit lower-bound conjecture `Majority ∉ AC⁰[6]`
([TCS-1056](https://vaclavrozhon.github.io/TCS500/index.html#TCS-1056)) and the unrestricted-width
`DNF ∘ (±MOD_6)` superpolynomial lower-bound question highlighted by Riazanov, Sofronova, and
Sokolov (*ITCS 2026*, LIPIcs Vol. 362, Art. 112, §4 Problem 22), together with our unconditional
strongly-exponential `2^{Ω(n)}` depth-3 theorems on `majority n` and `middleSlice t`:

* **Open frontier questions**:
  - `MajorityNotInAC0Mod6Conjecture` (`TCS-1056`, Barrington 1989): for every fixed depth `d`,
    `majority n` requires superpolynomial-size depth-`≤ d` `AC0ModCircuit 6 n` circuits.
  - `UnrestrictedDnfMod6MajoritySuperpolynomialQuestion` (Riazanov–Sofronova–Sokolov, *ITCS 2026*,
    §4 Problem 22 consequence without middle-fan-in / negation-count restriction): `majority n`
    requires superpolynomial-size `DnfModCircuit 6 n` circuits with unrestricted negated `MOD_6`
    fan-in per term.
* **Settled unconditional advances**:
  - `StronglyExponentialBoundedNegDnfMod6MajorityLowerBound`: for all `n ≥ 1`, `k : ℕ`, and
    `C : DnfModCircuit 6 n` computing `majority n` with at most `k` negated `MOD_6` gates per term
    (and arbitrarily many positive `MOD_6` gates per term — covering all unbounded-width positive
    `DNF ∘ (+MOD_6)` circuits at `k = 0` and all width-`k` `k-DNF ∘ (±MOD_6)` circuits of
    Riazanov–Sofronova–Sokolov *ITCS 2026* Claim 23 up to linear `k = Θ(n)`),
    `2 ^ ((n / 2 + 10) / 10 - 2) ≤ 3 ^ k * C.topFanIn`, paired with explicit positive realizability.
  - `StronglyExponentialBoundedNegDnfMod6MiddleSliceLowerBound`: for all `t k : ℕ` and `k`-negation
    `C : DnfModCircuit 6 (2 * t)` computing `middleSlice t`,
    `(2 * t).choose t ≤ 3 ^ k * C.topFanIn * 2 ^ (2 * t - (t + 9) / 10)`.
  - `UniversalCompositeModulusBoundedNegDnfMajorityLowerBound`: for every modulus `m ≥ 2`, `n ≥ 1`,
    `k : ℕ`, and `k`-negation `C : DnfModCircuit m n` computing `majority n`,
    `2 ^ ((n / 2 + davenportSlope m) / davenportSlope m - 2) ≤ (m - 1) ^ k * C.topFanIn`.
-/

set_option autoImplicit false

namespace TruthMines.MajorityMod6

/-! ## Open frontier questions -/

/-- **Barrington's `Majority ∉ AC⁰[6]` Conjecture (`TCS-1056`, Barrington 1989)**:
For every fixed unbounded-fan-in depth `d` and polynomial bound `cPoly * n ^ dPoly + cPoly`, there
exists `n ≥ 1` such that every depth-`≤ d` `AC0ModCircuit 6 n` computing `majority n` requires
strictly more than `cPoly * n ^ dPoly + cPoly` gates. -/
def MajorityNotInAC0Mod6Conjecture : Prop :=
  ∀ (d cPoly dPoly : ℕ), ∃ n : ℕ, 1 ≤ n ∧
    ∀ C : AC0ModCircuit 6 n,
      C.depth ≤ d →
      (∀ x : BoolInput n, C.eval x = majority n x) →
      cPoly * n ^ dPoly + cPoly < C.numGates

/-- **Unrestricted-Negation `DNF ∘ (±MOD_6)` Superpolynomial Lower Bound Question for `MAJORITY`**
(unrestricted middle-fan-in target of Riazanov–Sofronova–Sokolov, *ITCS 2026*, §4 Problem 22):
Does `majority n` require superpolynomial total gate count across `DnfModCircuit 6 n` circuits with
unbounded numbers of both positive and negated `MOD_6` literals per term? -/
def UnrestrictedDnfMod6MajoritySuperpolynomialQuestion : Prop :=
  ∀ (cPoly dPoly : ℕ), ∃ n : ℕ, 1 ≤ n ∧
    ∀ C : DnfModCircuit 6 n,
      (∀ x : BoolInput n, C.eval x = majority n x) →
      cPoly * n ^ dPoly + cPoly < C.numGates

/-! ## Settled unconditional advances -/

/-- **Strongly Exponential `DNF ∘ (±MOD_6)` Lower Bound for `MAJORITY_n` (with Non-Vacuity)**:
Every `n`-bit Boolean `majority n` function (`n ≥ 1`) is computable by a positive
`DnfModCircuit 6 n`, and every `C : DnfModCircuit 6 n` with at most `k` negated `MOD_6` literals per
term (and arbitrarily many positive `MOD_6` literals per term, encompassing both unbounded-width
`DNF ∘ (+MOD_6)` at `k = 0` and `k-DNF ∘ (±MOD_6)` of Riazanov–Sofronova–Sokolov *ITCS 2026*
Claim 23) computing `majority n` satisfies `2 ^ ((n / 2 + 10) / 10 - 2) ≤ 3 ^ k * C.topFanIn`
(and `2 ^ ((t + 10) / 10 - 1) ≤ 3 ^ k * C.topFanIn` for odd `n = 2 * t + 1`). -/
def StronglyExponentialBoundedNegDnfMod6MajorityLowerBound : Prop :=
  (∀ n : ℕ, ∃ C : DnfModCircuit 6 n, C.IsPositive ∧ ∀ x : BoolInput n, C.eval x = majority n x) ∧
  (∀ n k : ℕ, 1 ≤ n →
    ∀ C : DnfModCircuit 6 n,
      C.HasMaxNegPerTerm k →
      (∀ x : BoolInput n, C.eval x = majority n x) →
      2 ^ ((n / 2 + 10) / 10 - 2) ≤ 3 ^ k * C.topFanIn) ∧
  (∀ t k : ℕ,
    ∀ C : DnfModCircuit 6 (2 * t + 1),
      C.HasMaxNegPerTerm k →
      (∀ x : BoolInput (2 * t + 1), C.eval x = majority (2 * t + 1) x) →
      2 ^ ((t + 10) / 10 - 1) ≤ 3 ^ k * C.topFanIn)

/-- Unconditional pure-kernel proof of `StronglyExponentialBoundedNegDnfMod6MajorityLowerBound`. -/
theorem stronglyExponentialBoundedNegDnfMod6MajorityLowerBound_proved :
    StronglyExponentialBoundedNegDnfMod6MajorityLowerBound :=
  ⟨fun n => exists_positive_dnfMod_computing (by decide) (majority n),
   fun _ _ hn C hneg hcomp => majority_dnf_mod6_lower_bound hn C hneg hcomp,
   fun t k C hneg hcomp => majority_odd_dnf_mod6_lower_bound t k C hneg hcomp⟩

/-- **Strongly Exponential `DNF ∘ (±MOD_6)` Lower Bound for Middle Slice `Mid_{2t}`**:
Every `middleSlice t` function is computable by a positive `DnfModCircuit 6 (2 * t)`, and every
`k`-negation `C : DnfModCircuit 6 (2 * t)` computing `middleSlice t` satisfies
`(2 * t).choose t ≤ 3 ^ k * C.topFanIn * 2 ^ (2 * t - (t + 9) / 10)`. -/
def StronglyExponentialBoundedNegDnfMod6MiddleSliceLowerBound : Prop :=
  (∀ t : ℕ, ∃ C : DnfModCircuit 6 (2 * t),
    C.IsPositive ∧ ∀ x : BoolInput (2 * t), C.eval x = middleSlice t x) ∧
  (∀ t k : ℕ,
    ∀ C : DnfModCircuit 6 (2 * t),
      C.HasMaxNegPerTerm k →
      (∀ x : BoolInput (2 * t), C.eval x = middleSlice t x) →
      (2 * t).choose t ≤ 3 ^ k * C.topFanIn * 2 ^ (2 * t - (t + 9) / 10))

/-- Unconditional pure-kernel proof of `StronglyExponentialBoundedNegDnfMod6MiddleSliceLowerBound`. -/
theorem stronglyExponentialBoundedNegDnfMod6MiddleSliceLowerBound_proved :
    StronglyExponentialBoundedNegDnfMod6MiddleSliceLowerBound :=
  ⟨fun t => exists_positive_dnfMod_computing (by decide) (middleSlice t),
   fun t k C hneg hcomp => middleSlice_dnf_mod6_lower_bound t k C hneg hcomp⟩

/-- **Universal Composite-Modulus `DNF ∘ (±MOD_m)` Lower Bound for `MAJORITY_n` (`m ≥ 2`)**:
For every modulus `m ≥ 2` (covering all composite `ACC⁰` moduli `m = 6, 10, 12, 15, 30, ...`),
`n ≥ 1`, `k : ℕ`, and `k`-negation `C : DnfModCircuit m n` computing `majority n`,
`2 ^ ((n / 2 + davenportSlope m) / davenportSlope m - 2) ≤ (m - 1) ^ k * C.topFanIn`. -/
def UniversalCompositeModulusBoundedNegDnfMajorityLowerBound : Prop :=
  ∀ m n k : ℕ, 2 ≤ m → 1 ≤ n →
    ∀ C : DnfModCircuit m n,
      C.HasMaxNegPerTerm k →
      (∀ x : BoolInput n, C.eval x = majority n x) →
      2 ^ ((n / 2 + davenportSlope m) / davenportSlope m - 2) ≤ (m - 1) ^ k * C.topFanIn

/-- Unconditional pure-kernel proof of `UniversalCompositeModulusBoundedNegDnfMajorityLowerBound`. -/
theorem universalCompositeModulusBoundedNegDnfMajorityLowerBound_proved :
    UniversalCompositeModulusBoundedNegDnfMajorityLowerBound :=
  fun _ _ _ hm hn C hneg hcomp => majority_dnf_mod_all_moduli_lower_bound hm hn C hneg hcomp

end TruthMines.MajorityMod6
