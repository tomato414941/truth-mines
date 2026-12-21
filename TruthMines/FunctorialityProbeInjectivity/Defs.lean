module

public import TruthMines.Core.NumberTheory.Arith.Place.Below
public import TruthMines.Core.NumberTheory.Arith.Place.Relative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Cross-Field Functoriality Probes and Formally Induced Satake Polynomials

Core definitions for cross-field functoriality probes, grouped Satake traces, formally induced
Euler polynomials over arbitrary number-field extensions `E / F` (without assuming automorphic
induction), and secondary pair-correlation kernels (`[Ye26b, arXiv:2611.02071, §§2, 5, 7, 8]`,
`[Ye26a, arXiv:2611.02058, §§2, 3, 12]`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.FunctorialityProbeInjectivity

open Polynomial Complex BigOperators NumberField
open TruthMines.Core.NumberTheory.Arith

/-- Unramified rank-`m` Satake parameter family over a number field `E` outside a finite set of
rational primes `badPrimes`, satisfying the Jacquet–Shalika local root bound
`‖α_{v, i}‖ < N(v)^{1/2}` (`[JS81, Corollary 2.5]`, `[Ye26b, §2.1 & Remark 3.9]`). -/
structure GlobalSatakeFamily (E : Type*) [Field E] [NumberField E] (m : ℕ) where
  /-- Finite set of omitted (bad/ramified) rational primes. -/
  badPrimes : Finset ℕ
  /-- Local Satake eigenvalues `(α_{v, 1}, ..., α_{v, m})` at each finite place `v` of `E`. -/
  satake : FinPlace E → Fin m → ℂ
  /-- Jacquet–Shalika strict half-norm bound at all good places `v` (`v.resPrime ∉ badPrimes`). -/
  norm_lt_sqrt : ∀ (v : FinPlace E) (i : Fin m),
    v.resPrime.val ∉ badPrimes →
      ‖satake v i‖ < Real.sqrt (Ideal.absNorm v.asIdeal : ℝ)

/-- Contragredient Satake family `π̃` of a unitary family (`α_{π̃, v, i} = conj(α_{π, v, i})`,
`[Ye26b, §2.2 & §4.1]`). -/
def GlobalSatakeFamily.contragredient {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (π : GlobalSatakeFamily E m) : GlobalSatakeFamily E m where
  badPrimes := π.badPrimes
  satake v i := starRingEnd ℂ (π.satake v i)
  norm_lt_sqrt v i hv := by
    rw [RingHomIsometric.norm_map]
    exact π.norm_lt_sqrt v i hv

/-- Local power-sum trace `a_π(v^r) = ∑_{i=1}^m α_{v, i}^r` (`[Ye26b, (2.1)]`). -/
def localSatakeTrace {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (π : GlobalSatakeFamily E m) (v : FinPlace E) (r : ℕ) : ℂ :=
  ∑ i : Fin m, (π.satake v i) ^ r

/-- Formally induced Satake polynomial over `ℚ` at a rational prime `p`
(`[Ye26b, (1.2) & (2.4)]`), defined directly from local Satake data without assuming global
automorphic induction exists:
`P_{π, p}(X) = ∏_{v ∈ pPlaces E p} ∏_{i=1}^m (1 - α_{v, i} X^{f_v})`. -/
def inducedSatakePoly {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (π : GlobalSatakeFamily E m) (p : ℕ) : ℂ[X] :=
  ∏ v ∈ pPlaces E p, ∏ i : Fin m,
    (1 - Polynomial.C (π.satake v i) * Polynomial.X ^ v.f)

/-- Rationally grouped Satake trace `b_π(p^k) = ∑_{v ∣ p, f_v ∣ k} f_v a_π(v^{k / f_v})`
(`[Ye26b, (1.3) & (2.2)]`). -/
def groupedSatakeTrace {E : Type*} [Field E] [NumberField E] {m : ℕ}
    (π : GlobalSatakeFamily E m) (p k : ℕ) : ℂ :=
  ∑ v ∈ pPlaces E p,
    if v.f ∣ k then (v.f : ℂ) * localSatakeTrace π v (k / v.f) else 0

/-- Relative formally induced Satake polynomial of `π` along an arbitrary number-field embedding
`ι : F →+* E` at a finite place `v : FinPlace F`:
`P_{π / F, v}(X) = ∏_{w ∣ v} ∏_{i=1}^m (1 - α_{w, i} X^{f(w ∣ v)})`. -/
def relInducedSatakePoly {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    (ι : F →+* E) {m : ℕ} (π : GlobalSatakeFamily E m) (v : FinPlace F) : ℂ[X] :=
  ∏ w ∈ overPlaces ι ({v} : Finset (FinPlace F)), ∏ i : Fin m,
    (1 - Polynomial.C (π.satake w i) * Polynomial.X ^ (w.relF ι))

/-- Relative `v`-grouped Satake trace `b_{π / F}(v^k) = ∑_{w ∣ v, f(w∣v) ∣ k} f(w∣v) a_π(w^{k / f(w∣v)})`
along `ι : F →+* E`. -/
def relGroupedSatakeTrace {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    (ι : F →+* E) {m : ℕ} (π : GlobalSatakeFamily E m) (v : FinPlace F) (k : ℕ) : ℂ :=
  ∑ w ∈ overPlaces ι ({v} : Finset (FinPlace F)),
    if w.relF ι ∣ k then (w.relF ι : ℂ) * localSatakeTrace π w (k / w.relF ι) else 0

/-- Cross-field reciprocal local mixed Euler factor `L_{π₁, π₂, p}(s)⁻¹` at a good prime `p`
(`[Ye26b, Proposition 2.2 (2.8)]`):
`∏_{v ∣ p} ∏_{w ∣ p} ∏_{i, j} (1 - α_{v,i}^{L_{v,w}/f_v} conj(β_{w,j})^{L_{v,w}/g_w} p^{-L_{v,w} s})^{h_{v,w}}`,
where `h_{v,w} = gcd(f_v, g_w)` and `L_{v,w} = lcm(f_v, g_w)`. -/
def mixedLocalInvEulerFactor {E F : Type*} [Field E] [NumberField E] [Field F] [NumberField F]
    {m n : ℕ} (π₁ : GlobalSatakeFamily E m) (π₂ : GlobalSatakeFamily F n) (p : ℕ) (s : ℂ) : ℂ :=
  ∏ v ∈ pPlaces E p, ∏ w ∈ pPlaces F p,
    let hvw := Nat.gcd v.f w.f
    let Lvw := Nat.lcm v.f w.f
    ∏ i : Fin m, ∏ j : Fin n,
      (1 - (π₁.satake v i) ^ (Lvw / v.f) *
        (starRingEnd ℂ (π₂.satake w j)) ^ (Lvw / w.f) *
        (p : ℂ) ^ (-(Lvw : ℂ) * s)) ^ hvw

/-- Analytic specification of Ye's pair-correlation arithmetic kernel `A_{π, χ}^{(T)}(s)` on
`Re(s) ≥ 1` (`[Ye26b, §5 (5.2)–(5.8) & §8.1 (8.2)–(8.3)]`):
for `Re(s) > 1`, `A(s) = ∑_{p ∉ T, k ≥ 1} (log p)^2 b_π(p^k) conj(χ(p^k)) p^{-k s}`,
and `A(s) - ρ / (s - 1)^2` extends holomorphically to an open neighborhood `domain` of
`{Re(s) ≥ 1}` with polynomial vertical growth on `1 ≤ Re(s) ≤ 2`. -/
structure PairCorrelationKernel where
  /-- Omitted rational primes `T`. -/
  omitted : Finset ℕ
  /-- Grouped prime-power coefficients `b(p, k) = b_π(p^k)` for prime `p` and `k ≥ 1`. -/
  groupedCoeff : ℕ → ℕ → ℂ
  /-- Coefficient growth bound `‖b(p, k)‖ ≤ M * p^{k / 2}` guaranteeing absolute convergence on
  `Re(s) ≥ 2` (`[Ye26b, (6.11)]`). -/
  coeff_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ p k : ℕ, Nat.Prime p → p ∉ omitted → 1 ≤ k →
    ‖groupedCoeff p k‖ ≤ M * (p : ℝ) ^ ((k : ℝ) / 2)
  /-- Probe character values `χ(p)` (`‖χ(p)‖ ≤ 1`) on rational primes. -/
  probeChar : ℕ → ℂ
  probe_norm_le_one : ∀ p : ℕ, ‖probeChar p‖ ≤ 1
  /-- Leading overlap double-pole residue `ρ_{π, χ}` at `s = 1` (`0` when `m > 1`). -/
  overlapResidue : ℂ
  /-- Regularized holomorphic part `A_reg(s) = A(s) - ρ / (s - 1)^2`. -/
  regKernel : ℂ → ℂ
  /-- Open neighborhood of `{s : ℂ | 1 ≤ s.re}` on which `regKernel` is holomorphic. -/
  domain : Set ℂ
  isOpen_domain : IsOpen domain
  closedHalfPlane_subset : {s : ℂ | 1 ≤ s.re} ⊆ domain
  differentiableOn_reg : DifferentiableOn ℂ regKernel domain
  /-- Dirichlet-series identity on `Re(s) > 1`. -/
  dirichlet_eq : ∀ s : ℂ, 1 < s.re →
    HasSum (fun pk : ℕ × ℕ =>
      if Nat.Prime pk.1 ∧ pk.1 ∉ omitted ∧ 1 ≤ pk.2 then
        ((Real.log pk.1 : ℂ) ^ 2) * groupedCoeff pk.1 pk.2 *
          (starRingEnd ℂ (probeChar pk.1)) ^ pk.2 *
          ((pk.1 : ℂ) ^ (-(pk.2 : ℂ) * s))
      else 0)
      (regKernel s + overlapResidue / (s - 1) ^ 2)
  /-- Polynomial vertical growth of `regKernel` on `1 ≤ Re(s) ≤ 2`. -/
  poly_growth_strip : ∃ (C : ℝ) (K : ℕ), 0 < C ∧
    ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖regKernel s‖ ≤ C * (1 + ‖s‖) ^ K

/-- The `j`-th secondary pair-correlation Taylor constant `C_{π, χ, j}` at `s = 1`
(`[Ye26b, Proposition 5.1 (5.7) & Corollary 7.3 (7.21)]`). -/
def PairCorrelationKernel.secondaryConst (A : PairCorrelationKernel) (j : ℕ) : ℂ :=
  iteratedDeriv j A.regKernel 1 / (Nat.factorial j : ℂ)

/-- Hermitian Fourier-transform symmetry `conj (f̂(u)) = f̂(-u)` characterizing Fourier transforms
of real-valued test functions `f : ℝ → ℝ` (`[Ye26b, §7.1 & §7.4]`). -/
def IsRealTestFourier (fHat : ℝ → ℂ) : Prop :=
  ∀ u : ℝ, starRingEnd ℂ (fHat u) = fHat (-u)

/-- Pair-correlation test weight `ϕ(u) = f̂(u) ĝ(-u)` (`[Ye26b, §7.4]`). -/
def pairTestWeight (fHat gHat : ℝ → ℂ) (u : ℝ) : ℂ :=
  fHat u * gHat (-u)

end TruthMines.FunctorialityProbeInjectivity
