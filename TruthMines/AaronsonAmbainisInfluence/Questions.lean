import TruthMines.Frontier
import TruthMines.AaronsonAmbainisInfluence.SharpVarianceAndDegreeBarriers
import TruthMines.AaronsonAmbainisInfluence.FractionalCertificateInfluenceTheorem
import TruthMines.AaronsonAmbainisInfluence.TribesAndCertificateBarriers

/-!
# Named Questions and Frontier for Aaronson–Ambainis Influence Bounds

This module registers for `#frontier` our Lean 4 formalization of the settled theorems,
counterexamples, and open frontier around the Aaronson–Ambainis Conjecture, fractional
certificates, and bounded-degree Boolean/real functions on the hypercube:

* `DegreeOneSharpAndVarianceExponentBarrier` (**proved**): every degree-`≤ 1` function
  `f : Cube n → [-1, 1]` satisfies `Var(f)^2 ≤ max_j Inf_j(f)` and `4 * Var(f)^2 ≤ K^2 * max_j Inf_j(f)`
  under row-certificate cost `K`; `linearAvg n` witnesses exact sharpness (`2 ≤ α`) for any
  universal bound `max_j Inf_j(f) ≥ c * Var(f)^α / d^β`; and `majOdd k` witnesses the
  degree-dependence obstruction `Var = 1` with `Inf_j^2 ≤ 1 / (2k + 1)`.
* `OSSSAndRowCertificateInfluenceTheorem` (**proved**): the agreement matrix `M_{xz}` over
  a separating set `J` has nonzero determinant, remains nonzero under subcube-closed row
  replacements, and every decision tree satisfies the OSSS covariance bounds
  `|Cov(p, h)| ≤ (1 / 2) * totalInf1 p` and `Cov(p, h)^2 ≤ (n / 4) * totalInf2 p`.
* `TribesAndOneSidedCertificateBarriers` (**proved**): Ben-Or–Linial `tribes w` refutes
  Lovett–Zhang Conjecture 37 for every constant `c > 0` and exponent `p : ℕ`; and
  `oneSidedTribes k` (`k ≥ 2`) witnesses the Bansal–Lovett–Sinha one-sided certificate
  obstruction (`1 / (2k) ≤ Pr[f = true] ≤ 1 / 2`, one-sided certificate size `≤ k`,
  and `maxBoolInf ≤ 2 / 2^k`).
* `AaronsonAmbainisOptimalVarianceExponent` (**open**, Aaronson–Ambainis 2014 / Turturean 2026):
  whether `max_j Inf_j(f) ≥ c * Var(f)^2 / poly(d)` holds with variance exponent `α = 2`
  for all bounded degree-`≤ d` functions `f : Cube n → [-1, 1]`.
* `RowCostVarianceExponentTwo` (**open**, Turturean 2026 §9.5): whether every bounded
  function `f : Cube n → [-1, 1]` with two-sided fractional certificate row cost `K` satisfies
  `max_j Inf_j(f) ≥ c * Var(f)^2 / K^β`.
-/

set_option autoImplicit false

namespace TruthMines.AaronsonAmbainisInfluence

/-! ## Settled questions -/

/-- **Sharp Degree-1 Bound and Variance-Exponent / Degree-Dependence Barriers**:
every degree-`≤ 1` function `f : Cube n → [-1, 1]` satisfies `Var(f)^2 ≤ maxInf2 f`,
`linearAvg n` forces `2 ≤ α` in any universal `c * Var(f)^α / d^β ≤ maxInf2 f` bound,
and `majOdd k` satisfies `Var(majOdd k) = 1` with `inf2 (majOdd k) j ^ 2 ≤ 1 / (2k + 1)`. -/
@[open_question, search_keys "Aaronson-Ambainis" "influence" "variance" "degree one" "majority" "sharp bound" "Fourier"]
def DegreeOneSharpAndVarianceExponentBarrier : Prop :=
  (∀ (n : ℕ) (f : Cube n → ℝ), HasDegreeAtMost f 1 → (∀ x, |f x| ≤ 1) →
    variance f ^ 2 ≤ maxInf2 f) ∧
  (∀ (c α β : ℝ), 0 < c →
    (∀ (n d : ℕ) (_hn : 0 < n) (_hd : 0 < d) (f : Cube n → ℝ),
      HasDegreeAtMost f d → (∀ x, |f x| ≤ 1) →
      c * (variance f) ^ α / (d : ℝ) ^ β ≤ maxInf2 f) →
    2 ≤ α) ∧
  (∀ k : ℕ, variance (majOdd k) = 1 ∧
    ∀ j : Fin (2 * k + 1), inf2 (majOdd k) j ^ 2 ≤ 1 / (2 * k + 1 : ℝ))

/-- Proof of `DegreeOneSharpAndVarianceExponentBarrier`. -/
theorem degreeOneSharpAndVarianceExponentBarrier_proved :
    DegreeOneSharpAndVarianceExponentBarrier :=
  ⟨fun _ _ hf hbnd => degree_one_sharp_influence_bound hf hbnd,
   fun _ _ _ hc huniv => variance_exponent_lower_bound hc huniv,
   fun k => majority_degree_dependence_obstruction k⟩

/-- **OSSS Covariance Bounds and Agreement-Matrix Non-Singularity**:
for any separating coordinate set `J` on `X₁`, the agreement matrix has nonzero determinant
even after subcube-closed row replacements; and for every `h` computed by a decision tree
(represented in general for any `h : Cube n → [0, 1]`),
`|Cov(p, h)| ≤ (1 / 2) * totalInf1 p` and `Cov(p, h)^2 ≤ (n / 4) * totalInf2 p`. -/
@[open_question, search_keys "OSSS inequality" "row cost" "fractional certificate" "total influence" "covariance" "variance"]
def OSSSAndRowCertificateInfluenceTheorem : Prop :=
  (∀ (n : ℕ) (f : Cube n → ℝ) (K : ℝ) (lam : Cube n → Fin n → ℝ),
    HasDegreeAtMost f 1 → IsRowCertificate f K lam →
    4 * variance f ^ 2 ≤ K ^ 2 * maxInf2 f) ∧
  (∀ (n : ℕ) (p h : Cube n → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
    |covariance p h| ≤ (1 / 2 : ℝ) * totalInf1 p ∧
    (covariance p h) ^ 2 ≤ ((n : ℝ) / 4) * totalInf2 p)

/-- Proof of `OSSSAndRowCertificateInfluenceTheorem`. -/
theorem osssAndRowCertificateInfluenceTheorem_proved :
    OSSSAndRowCertificateInfluenceTheorem :=
  ⟨fun _ _ _ _ hf hcert => row_cost_degree_one_sharp_bound hf hcert,
   fun _ p h hh => ⟨osss_total_inf1_bound p h hh, osss_total_inf2_sq_bound p h hh⟩⟩

/-- **Tribes Refutation of Lovett–Zhang Conjecture 37 and One-Sided Certificate Obstruction**:
Ben-Or–Linial `tribes w` has `1 / 4 ≤ Pr[tribes w = false] < 1 / 2`, `L_∞`-distance at least
`1 / w` from `conv(tribes⁻¹(0))`, and exponentially small `maxBoolInf ≤ 2 / 2^w`, refuting
Lovett–Zhang Conjecture 37 for every `c > 0` and `p : ℕ`; while `oneSidedTribes k` (`k ≥ 2`)
witnesses the Bansal–Lovett–Sinha one-sided certificate obstruction with `1 / (2k) ≤ Pr[f = true] ≤ 1 / 2`,
one-sided certificate size `≤ k`, and `maxBoolInf ≤ 2 / 2^k`. -/
@[open_question, search_keys "Tribes" "Lovett-Zhang" "one-sided certificate" "Boolean influence" "convex hull" "refutation"]
def TribesAndOneSidedCertificateBarriers : Prop :=
  (∀ (c : ℝ) (p : ℕ), 0 < c →
    ∃ w : ℕ, 1 ≤ w ∧
      (1 / 4 : ℝ) ≤ expectation (fun x => if tribes w x = false then (1 : ℝ) else 0) ∧
      expectation (fun x => if tribes w x = false then (1 : ℝ) else 0) < (1 / 2 : ℝ) ∧
      maxBoolInf (tribes w) < c * ((1 / 4 : ℝ) * (1 / 2 : ℝ)) ^ p * ((1 : ℝ) / w) ^ p) ∧
  (∀ k : ℕ, 2 ≤ k →
    (1 : ℝ) / (2 * k) ≤ expectation (fun x => if oneSidedTribes k x = true then (1 : ℝ) else 0) ∧
    expectation (fun x => if oneSidedTribes k x = true then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ∧
    maxBoolInf (oneSidedTribes k) ≤ 2 / (2 : ℝ) ^ k ∧
    ∀ x : Cube (k * 2 ^ (k - 1)), oneSidedTribes k x = true →
      ∃ C : Finset (Fin (k * 2 ^ (k - 1))), C.card ≤ k ∧
        ∀ y : Cube (k * 2 ^ (k - 1)), (∀ j ∈ C, y j = x j) → oneSidedTribes k y = true)

/-- Proof of `TribesAndOneSidedCertificateBarriers`. -/
theorem tribesAndOneSidedCertificateBarriers_proved :
    TribesAndOneSidedCertificateBarriers := by
  refine ⟨fun c p hc => ?_, fun k hk => ?_⟩
  · obtain ⟨w, hw1, hlt⟩ := lovett_zhang_conjecture_37_refuted c hc p
    obtain ⟨h14, h12⟩ := tribes_false_prob_bounds w hw1
    exact ⟨w, hw1, h14, h12, hlt⟩
  · obtain ⟨h1, h2, h3⟩ := bls_one_sided_obstruction k hk
    exact ⟨h1, h2, h3, fun x hx => bls_one_sided_certificate_size k x hx⟩

/-! ## Open questions -/

/-- **Aaronson–Ambainis Conjecture with Optimal Variance Exponent `α = 2`** (Aaronson–Ambainis 2014,
Turturean 2026 §9.5): there exist constants `c > 0` and `β > 0` such that every bounded function
`f : Cube n → [-1, 1]` of degree at most `d ≥ 1` satisfies
`c * Var(f)^2 / d^β ≤ max_j Inf_j(f)`. -/
@[open_question, search_keys "Aaronson-Ambainis conjecture" "variance squared" "low-degree polynomial" "max influence"]
def AaronsonAmbainisOptimalVarianceExponent : Prop :=
  ∃ (c β : ℝ), 0 < c ∧ 0 < β ∧
    ∀ (n d : ℕ), 0 < n → 0 < d → ∀ (f : Cube n → ℝ),
      HasDegreeAtMost f d → (∀ x, |f x| ≤ 1) →
      c * (variance f) ^ 2 / (d : ℝ) ^ β ≤ maxInf2 f

/-- **Row-Cost Variance-Exponent-2 Conjecture** (Turturean 2026 §9.5): there exist constants
`c > 0` and `β > 0` such that every bounded function `f : Cube n → [-1, 1]` admitting a
two-sided fractional certificate of row cost `K ≥ 1` satisfies
`c * Var(f)^2 / K^β ≤ max_j Inf_j(f)`. -/
@[open_question, search_keys "fractional certificate" "row cost" "variance squared" "max influence" "Aaronson-Ambainis"]
def RowCostVarianceExponentTwo : Prop :=
  ∃ (c β : ℝ), 0 < c ∧ 0 < β ∧
    ∀ (n : ℕ) (f : Cube n → ℝ) (K : ℝ) (lam : Cube n → Fin n → ℝ),
      0 < n → 1 ≤ K → (∀ x, |f x| ≤ 1) → IsRowCertificate f K lam →
      c * (variance f) ^ 2 / K ^ β ≤ maxInf2 f

end TruthMines.AaronsonAmbainisInfluence
