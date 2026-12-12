/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.UniversalDiophantineRationals.ThreeUnknownQuaternionBarriers

/-!
# Named Questions and Frontier for Universal and Existential Diophantine Definitions of `ℤ` in `ℚ`

Registers the machine-checked obstruction and definability theorems proved in this directory
together with the surviving open frontier surrounding Nicolas Daans's **Question 5.7**
(*J. London Math. Soc.* **109**(2) (2024), e12864; `arXiv:2301.02107v2`) and Zhi-Wei Sun's
2026 preprints (`arXiv:2607.28606`, `arXiv:2611.14605v2`, `hexagon:2612.00568v1`,
`hexagon:2612.00791v1`):

- **Settled in this formalization**:
  1. `ThreeUnknownUnivariateQuaternionObstruction`: for every finite family of nonzero polynomial
     quaternion slots `{(AN i / AD i, BN i / BD i)}_{i : Fin r}` over `ℤ[T]` of arbitrary degrees
     and every finite exceptional prime set `S_exc`, there exist infinitely many odd primes
     `p ∉ S_exc` (`p ≡ 1 (mod 4)`) at which `(AN i(T) / AD i(T), BN i(T) / BD i(T))_ℚ` is
     unramified across all `T ∈ ℚ` outside zeros/poles.
  2. `ThreeUnknownSunCurveCollapseObstruction`: no finite collection of rational-curve
     specializations `s = sN i(T) / sD i(T)`, `t = tN i(T) / tD i(T)` collapses Sun's `4`-unknown
     degree-`12` polynomial `sunPoly4` (`hexagon:2612.00791v1`, Theorem 1.2) into a `3`-unknown
     Diophantine definition of `ℚ \ ℤ`.
  3. `ThreeUnknownInputDependentXSlotObstruction`: in contrast to Section 3 of
     `hexagon:2612.00791v1` in characteristic `2`, over `ℚ` any finite family of `T`-independent
     rational second slots `B_i(x) ∈ ℚ(x)^×` paired with arbitrary functions `A_i(x, T)` fails
     odd-prime ramification at `p` at the fourth-power pole `x = 1 / p^4 ∈ ℚ \ ℤ` for infinitely
     many primes `p ≡ 1 (mod 4)`.
  4. `SunPoly4SoundnessAndDegree12Minimality`: pure-kernel verification of `sunPoly4.totalDegree = 12`
     and unconditional integer soundness `∀ x ∈ ℤ, ∀ s t y z ∈ ℚ, aeval ![x, s, t, y, z] sunPoly4 ≠ 0`,
     together with cleared-Châtelet degree-`1` denominator spurious-root and degree-`≤ 3` universal
     `5 (mod 8)` discriminant obstructions and Faddeev linear-fractional norm-shift impossibility.
  5. `RationalsComplementDiophantine5Unknowns` and `IntegersUniversallyDefinable5Quantifiers`:
     self-contained elementary `5`-unknown Diophantine definition of `ℚ \ ℤ` (`∀₅`-definition of `ℤ`
     in `ℚ`) via quaternary Hasse–Minkowski / Dirichlet gluing without Châtelet surface descent
     (complementing Sun's `4`-unknown Châtelet-surface preprint `hexagon:2612.00791v1`).
- **Open**:
  1. `IntegersUniversallyDefinable3Quantifiers`: whether `ℤ` is `∀₃`-definable in `ℚ` (`ℚ \ ℤ`
     Diophantine over `ℚ` with `3` unknowns; Daans Question 5.7 at `m = 3`).
  2. `IntegersUniversallyDefinable2Quantifiers`: whether `ℤ` is `∀₂`-definable in `ℚ`, matching
     Daans's `m ≥ 2` lower bound (Theorem 2.6 of `arXiv:2301.02107v2`).
  3. `IntegersExistentiallyDefinableFewerThan26Unknowns`: whether `ℤ` admits a positive-existential
     Diophantine definition over `ℚ` with fewer than `26` unknowns (`arXiv:2611.14605v2`).
-/

set_option autoImplicit false

namespace TruthMines.UniversalDiophantineRationals

/-! ## Settled Questions -/

/-- **Univariate `3`-Unknown (`m = 3`) Quaternion/Châtelet Reciprocity Obstruction**:
For every finite collection of pairs of rational functions `{(AN i / AD i, BN i / BD i)}_{i : Fin r}`
with `AN i, AD i, BN i, BD i ∈ ℤ[T]` nonzero of arbitrary degrees, every finite exceptional prime
set `S_exc`, and every bound `N0 : ℕ`, there exists an odd prime `p > N0` (`p ∉ S_exc`, `p % 4 = 1`)
such that `(AN i(T) / AD i(T), BN i(T) / BD i(T))_ℚ` is unramified at `p` for every branch `i` and
every `T ∈ ℚ` outside zeros and poles. -/
@[open_question, search_keys "Daans Question 5.7 3 quantifiers" "three unknowns Q minus Z obstruction" "quaternion reciprocity obstruction Q(T)" "hexagon:2612.00791"]
def ThreeUnknownUnivariateQuaternionObstruction : Prop :=
  ∀ (r : ℕ) (AN AD BN BD : Fin r → Polynomial ℤ),
    (∀ i, AN i ≠ 0) → (∀ i, AD i ≠ 0) → (∀ i, BN i ≠ 0) → (∀ i, BD i ≠ 0) →
    ∀ (S_exc : Finset ℕ) (N0 : ℕ),
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ N0 < p ∧ p ∉ S_exc ∧ p % 4 = 1 ∧
        ∀ (i : Fin r) (T : ℚ),
          Polynomial.aeval T (AN i) ≠ 0 → Polynomial.aeval T (AD i) ≠ 0 →
          Polynomial.aeval T (BN i) ≠ 0 → Polynomial.aeval T (BD i) ≠ 0 →
          ¬ IsLocallyRamifiedOdd p
            (Polynomial.aeval T (AN i) / Polynomial.aeval T (AD i))
            (Polynomial.aeval T (BN i) / Polynomial.aeval T (BD i))

/-- Proof of `ThreeUnknownUnivariateQuaternionObstruction`. -/
theorem threeUnknownUnivariateQuaternionObstruction_proved :
    ThreeUnknownUnivariateQuaternionObstruction :=
  fun _ AN AD BN BD hAN hAD hBN hBD S_exc N0 =>
    no_3_unknown_univariate_quaternion_reciprocity AN AD BN BD hAN hAD hBN hBD S_exc N0

/-- **Rational-Curve Collapse Obstruction for Sun's `4`-Unknown Polynomial (`hexagon:2612.00791v1`)**:
No finite collection of rational-curve parameterizations `s = sN i(T) / sD i(T)`,
`t = tN i(T) / tD i(T)` (`sD i ≠ 0`, `tD i ≠ 0` in `ℤ[T]`) collapses Sun's `4`-unknown degree-`12`
polynomial `sunPoly4` into a `3`-unknown Diophantine definition of `ℚ \ ℤ`: infinitely many
non-integer rationals `x = 1 / p` (`p` prime, `p % 4 = 1`) admit no rational zero `(T, y, z) ∈ ℚ^3`
on any branch. -/
@[open_question, search_keys "Zhi-Wei Sun 4 unknowns degree 12" "hexagon:2612.00791v1" "rational curve specialization Chatelet surface" "3 unknowns Q \\ Z barrier"]
def ThreeUnknownSunCurveCollapseObstruction : Prop :=
  ∀ (r : ℕ) (sN sD tN tD : Fin r → Polynomial ℤ),
    (∀ i, sD i ≠ 0) → (∀ i, tD i ≠ 0) →
    ∀ N0 : ℕ,
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ N0 < p ∧ p % 4 = 1 ∧
        (1 / (p : ℚ)) ∉ Set.range (Int.cast : ℤ → ℚ) ∧
        ∀ (i : Fin r) (T y z : ℚ),
          Polynomial.aeval T (sD i) ≠ 0 → Polynomial.aeval T (tD i) ≠ 0 →
          MvPolynomial.aeval
            ![1 / (p : ℚ),
              Polynomial.aeval T (sN i) / Polynomial.aeval T (sD i),
              Polynomial.aeval T (tN i) / Polynomial.aeval T (tD i),
              y, z] sunPoly4 ≠ 0

/-- Proof of `ThreeUnknownSunCurveCollapseObstruction`. -/
theorem threeUnknownSunCurveCollapseObstruction_proved :
    ThreeUnknownSunCurveCollapseObstruction :=
  fun _ sN sD tN tD hsD htD N0 =>
    no_3_unknown_rational_curve_collapse_of_sunPoly4 sN sD tN tD hsD htD N0

/-- **Characteristic-`0` Obstruction Against Sun's Section 3 Input-Dependent Second-Slot Mechanism**:
Over `ℚ`, for any finite family of `T`-independent rational functions `B_i(x) = BN i(x) / BD i(x)`
(`BN i ≠ 0`, `BD i ≠ 0` in `ℤ[x]`) paired with arbitrary functions `A_i : ℚ → ℚ → ℚ`, and any
finite exceptional prime set `S_exc`, there exist infinitely many odd primes `p ∉ S_exc`
(`p % 4 = 1`) such that at `x = 1 / p^4 ∈ ℚ \ ℤ`, `(A_i(1/p^4, T), B_i(1/p^4))_ℚ` is unramified at
`p` for every branch `i` and every `T ∈ ℚ`. -/
@[open_question, search_keys "characteristic 0 vs characteristic 2 quaternion Diophantine" "hexagon:2612.00791 Section 3" "input-dependent quaternion slot obstruction"]
def ThreeUnknownInputDependentXSlotObstruction : Prop :=
  ∀ (r : ℕ) (A : Fin r → ℚ → ℚ → ℚ) (BN BD : Fin r → Polynomial ℤ),
    (∀ i, BN i ≠ 0) → (∀ i, BD i ≠ 0) →
    ∀ (S_exc : Finset ℕ) (N0 : ℕ),
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ N0 < p ∧ p ∉ S_exc ∧ p % 4 = 1 ∧
        (1 / (p : ℚ) ^ 4) ∉ Set.range (Int.cast : ℤ → ℚ) ∧
        ∀ i : Fin r,
          Polynomial.aeval (1 / (p : ℚ) ^ 4) (BN i) ≠ 0 ∧
          Polynomial.aeval (1 / (p : ℚ) ^ 4) (BD i) ≠ 0 ∧
          ∀ T : ℚ,
            ¬ IsLocallyRamifiedOdd p
              (A i (1 / (p : ℚ) ^ 4) T)
              (Polynomial.aeval (1 / (p : ℚ) ^ 4) (BN i) /
                Polynomial.aeval (1 / (p : ℚ) ^ 4) (BD i))

/-- Proof of `ThreeUnknownInputDependentXSlotObstruction`. -/
theorem threeUnknownInputDependentXSlotObstruction_proved :
    ThreeUnknownInputDependentXSlotObstruction :=
  fun _ A BN BD hBN hBD S_exc N0 =>
    no_3_unknown_input_dependent_x_slot_transplant A BN BD hBN hBD S_exc N0

/-- **Pure-Kernel Soundness and Cleared-Châtelet Degree-`12` Minimality of `sunPoly4`**:
Sun's `4`-unknown polynomial `sunPoly4` (`hexagon:2612.00791v1`, Theorem 1.2) has total degree `12`
and vanishes nowhere on `ℤ × ℚ^4`, while degree-`1` denominators `d(t)` introduce spurious rational
roots for all `x ∈ ℚ`, no non-constant polynomial `A_0 ∈ ℤ[T]` of degree `≤ 3` remains universally
in `InDyadicFiveClass`, and no non-degenerate linear-fractional shift represents a quadratic norm
from `ℚ(√A)(s)`. -/
@[open_question, search_keys "sunPoly4 total degree 12 soundness" "Chatelet surface Diophantine degree minimality" "Faddeev residue linear norm shift obstruction"]
def SunPoly4SoundnessAndDegree12Minimality : Prop :=
  sunPoly4.totalDegree = 12 ∧
  (∀ x : ℚ, x ∈ Set.range (Int.cast : ℤ → ℚ) →
    ∀ s t y z : ℚ, MvPolynomial.aeval ![x, s, t, y, z] sunPoly4 ≠ 0) ∧
  (∀ (c1 c0 : ℤ), c1 ≠ 0 → ∀ (nPoly : Polynomial ℤ) (x : ℚ),
    ∃ s t y z : ℚ,
      let dVal : ℚ := (c1 : ℚ) * t + (c0 : ℚ)
      let nVal : ℚ := Polynomial.aeval t nPoly
      let A0Val : ℚ := dVal ^ 2 + 4 * nVal ^ 2
      let UVal : ℚ := s ^ 2 - dVal * s - 9 * nVal ^ 2
      UVal * (y ^ 2 - A0Val * z ^ 2 + A0Val * (2 * x + 1) ^ 2 + 2 * dVal ^ 2) -
        4 * dVal ^ 4 = 0) ∧
  (∀ A0 : Polynomial ℤ, 1 ≤ A0.natDegree → A0.natDegree ≤ 3 →
    ¬ (∀ t : ℚ, InDyadicFiveClass (Polynomial.aeval t A0))) ∧
  (∀ (A α β γ δ : ℚ), (∀ r : ℚ, r ^ 2 ≠ A) → α * δ - β * γ ≠ 0 →
    ∀ (gN gD hN hD : Polynomial ℚ), gD ≠ 0 → hD ≠ 0 →
      ∀ S : Finset ℚ,
        ¬ (∀ s : ℚ, s ∉ S → γ * s + δ ≠ 0 → gD.eval s ≠ 0 → hD.eval s ≠ 0 →
          (α * s + β) / (γ * s + δ) =
            (gN.eval s / gD.eval s) ^ 2 - A * (hN.eval s / hD.eval s) ^ 2))

/-- Proof of `SunPoly4SoundnessAndDegree12Minimality`. -/
theorem sunPoly4SoundnessAndDegree12Minimality_proved :
    SunPoly4SoundnessAndDegree12Minimality :=
  ⟨sunPoly4_totalDegree,
   sunPoly4_sound,
   spurious_integer_root_of_degree_1_denominator,
   no_nonconstant_degree_le_3_universal_dyadic_five,
   fun _ _ _ _ _ hAns hdet gN gD hN hD hgD hhD S heq =>
     no_linear_fractional_quadratic_norm_shift hAns hdet gN gD hN hD hgD hhD S heq⟩

/-- **Elementary Five-Unknown Diophantine Definition of `ℚ \ ℤ` over `ℚ`**:
There exists an explicit six-variable integer polynomial `F ∈ ℤ[X, Y_1, Y_2, Y_3, Y_4, Y_5]`
constructed via elementary quaternary Hasse–Minkowski / Dirichlet gluing (without Châtelet surface
descent) such that for every `x ∈ ℚ`,
`x ∉ ℤ ↔ ∃ y_1, y_2, y_3, y_4, y_5 ∈ ℚ, F(x, y_1, y_2, y_3, y_4, y_5) = 0`. -/
@[open_question, search_keys "Q \\ Z diophantine over Q" "five unknowns Q minus Z elementary" "arXiv:2607.28606" "Nicolas Daans Question 5.7"]
def RationalsComplementDiophantine5Unknowns : Prop :=
  ∃ F : MvPolynomial (Fin 6) ℤ,
    ∀ x : ℚ,
      x ∉ Set.range (Int.cast : ℤ → ℚ) ↔
        ∃ y1 y2 y3 y4 y5 : ℚ,
          MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] F = 0

/-- Proof of `RationalsComplementDiophantine5Unknowns`. -/
theorem rationalsComplementDiophantine5Unknowns_proved :
    RationalsComplementDiophantine5Unknowns :=
  ⟨fiveUnknownComplementPoly, rationals_complement_diophantine_5_unknowns⟩

/-- **Universal `∀₅`-Definability of `ℤ` in `ℚ`**:
There exists a six-variable integer polynomial `F ∈ ℤ[X, Y_1, ..., Y_5]` such that for every
`x ∈ ℚ`, `x ∈ ℤ ↔ ∀ y_1, y_2, y_3, y_4, y_5 ∈ ℚ, F(x, y_1, y_2, y_3, y_4, y_5) ≠ 0`. -/
@[open_question, search_keys "universally defining Z in Q" "Daans Question 5.7" "arXiv:2301.02107" "five universal quantifiers Z in Q"]
def IntegersUniversallyDefinable5Quantifiers : Prop :=
  ∃ F : MvPolynomial (Fin 6) ℤ,
    ∀ x : ℚ,
      x ∈ Set.range (Int.cast : ℤ → ℚ) ↔
        ∀ y1 y2 y3 y4 y5 : ℚ,
          MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] F ≠ 0

/-- Proof of `IntegersUniversallyDefinable5Quantifiers`. -/
theorem integersUniversallyDefinable5Quantifiers_proved :
    IntegersUniversallyDefinable5Quantifiers :=
  ⟨fiveUnknownComplementPoly, integers_universally_definable_5_quantifiers⟩

/-! ## Open Frontier Questions -/

/-- **Open Question (Daans Question 5.7 at `m = 3`)**:
Is `ℤ` universally definable in `ℚ` with `3` universal quantifiers (equivalently, is `ℚ \ ℤ`
Diophantine over `ℚ` with `3` unknowns, below Zhi-Wei Sun's December 2026 `4`-unknown preprint
`hexagon:2612.00791v1`)? -/
@[open_question, search_keys "Daans Question 5.7 3 quantifiers" "universally defining Z in Q with 3 quantifiers" "Q \\ Z diophantine over Q 3 unknowns"]
def IntegersUniversallyDefinable3Quantifiers : Prop :=
  ∃ F : MvPolynomial (Fin 4) ℤ,
    ∀ x : ℚ,
      x ∈ Set.range (Int.cast : ℤ → ℚ) ↔
        ∀ y1 y2 y3 : ℚ,
          MvPolynomial.aeval ![x, y1, y2, y3] F ≠ 0

/-- **Open Question (Daans Question 5.7 at the `m = 2` Lower Bound)**:
Is `ℤ` universally definable in `ℚ` with `2` universal quantifiers, matching Daans's unconditional
`m ≥ 2` lower bound (Theorem 2.6 of `arXiv:2301.02107v2`)? -/
@[open_question, search_keys "Daans Question 5.7 2 quantifiers" "Daans Theorem 2.6 universal definition Z in Q" "Q \\ Z diophantine over Q 2 unknowns"]
def IntegersUniversallyDefinable2Quantifiers : Prop :=
  ∃ F : MvPolynomial (Fin 3) ℤ,
    ∀ x : ℚ,
      x ∈ Set.range (Int.cast : ℤ → ℚ) ↔
        ∀ y1 y2 : ℚ,
          MvPolynomial.aeval ![x, y1, y2] F ≠ 0

/-- **Open Question (Existential Diophantine Definition of `ℤ` in `ℚ` with Fewer Than `26` Unknowns)**:
Does `ℤ` admit a positive-existential Diophantine definition over `ℚ` with strictly fewer than `26`
unknowns (improving the `26`-unknown bound of `arXiv:2611.14605v2`)? -/
@[open_question, search_keys "Z is diophantine over Q unknowns" "arXiv:2611.14605" "arXiv:2611.16130" "hexagon:2612.00568"]
def IntegersExistentiallyDefinableFewerThan26Unknowns : Prop :=
  ∃ (m : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ),
    m < 26 ∧
    ∀ x : ℚ,
      x ∈ Set.range (Int.cast : ℤ → ℚ) ↔
        ∃ y : Fin m → ℚ, MvPolynomial.aeval (Fin.cons x y) F = 0

end TruthMines.UniversalDiophantineRationals
