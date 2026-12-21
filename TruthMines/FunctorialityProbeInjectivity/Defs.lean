module

public import TruthMines.Core.NumberTheory.Arith.Place.Below
public import TruthMines.Core.NumberTheory.Arith.Place.Relative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Cross-Field Functoriality Probes, Admissible Real Pair Tests, and Pair-Correlation Kernels

Core definitions for formally induced Satake polynomials over arbitrary number-field extensions
`E / F` (without assuming automorphic induction), admissible small-support real-test Fourier pairs
and Ye's `(7.21)` secondary pair-correlation functional, rational-prime pair-correlation kernels
allowing shifted norm-twist boundary poles on `Re(s) = 1 \ {1}` (`[Ye26b, Proposition 5.1 &
Remark 5.3]`), and `F`-place-resolved relative pair-correlation kernels (`[Ye26b, §§2, 5, 7, 8]`,
`[Ye26a, §§2, 3, 12]`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.FunctorialityProbeInjectivity

open Polynomial Complex BigOperators NumberField
open scoped Topology Classical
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

/-- Hermitian Fourier-transform symmetry `conj (f̂(u)) = f̂(-u)` characterizing Fourier transforms
of real-valued test functions `f : ℝ → ℝ` (`[Ye26b, §7.1 & §7.4]`). -/
def IsRealTestFourier (fHat : ℝ → ℂ) : Prop :=
  ∀ u : ℝ, starRingEnd ℂ (fHat u) = fHat (-u)

/-- Admissible smooth, small-support real-test Fourier transform supported in `(-δ, δ)`
(`[Ye26b, §7.1, Theorem 7.2, & Corollary 7.3]`). -/
def IsAdmissibleRealTest (δ : ℝ) (fHat : ℝ → ℂ) : Prop :=
  IsRealTestFourier fHat ∧ ContDiff ℝ (⊤ : ℕ∞) fHat ∧ Function.support fHat ⊆ Set.Ioo (-δ) δ

/-- Pair-correlation test weight `ϕ(u) = f̂(u) ĝ(-u)` (`[Ye26b, §7.4]`). -/
def pairTestWeight (fHat gHat : ℝ → ℂ) (u : ℝ) : ℂ :=
  fHat u * gHat (-u)

/-- The `j`-th secondary pair-correlation coefficient `2 Re((-1)^j C_j ϕ^{(j)}(0))` multiplying
`λ^{-(j+2)}` in Ye's asymptotic expansion `[Ye26b, Corollary 7.3, (7.21)]`. -/
def yeSecondaryTerm (c : ℕ → ℂ) (fHat gHat : ℝ → ℂ) (j : ℕ) : ℝ :=
  2 * ((-1 : ℂ) ^ j * c j * iteratedDeriv j (pairTestWeight fHat gHat) 0).re

/-- Truncated secondary pair-correlation functional `∑_{j=0}^J 2 Re((-1)^j C_j ϕ^{(j)}(0))`
from `[Ye26b, Corollary 7.3, (7.21)]`. -/
def yeSecondaryFunctional (c : ℕ → ℂ) (fHat gHat : ℝ → ℂ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), yeSecondaryTerm c fHat gHat j

/-- Even-exponent boundary clearing factor `∏_{t ∈ P} (s - (1 + i t))^{2 m}` for clearing
finitely many shifted norm-twist poles `1 + i t` (`t ∈ P ⊂ ℝ \ {0}`) on `Re(s) = 1`
(`[Ye26b, Proposition 5.1 & Remark 5.3]`), invariant under `s ↦ conj(2 - conj s)`. -/
def boundaryClearPoly (P : Finset ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  ∏ t ∈ P, (s - (1 + Complex.I * (t : ℂ))) ^ (2 * m)

/-- Analytic specification of Ye's rational-prime pair-correlation arithmetic kernel
`A_{π, χ}^{(T)}(s)` (`[Ye26b, §5 (5.2)–(5.8), Remark 5.3, & §8.1 (8.2)–(8.3)]`):
for `Re(s) > 1`, `A(s) = ∑_{p ∉ T, k ≥ 1} (log p)^2 b_π(p^k) conj(χ(p))^k p^{-k s}`;
`regKernel(s) = A(s) - ρ / (s - 1)^2` is analytic at `s = 1`; and after multiplying by
`boundaryClearPoly shiftedPoles shiftedPoleOrder` to clear any finite set of shifted norm-twist
poles `{1 + i t | t ∈ shiftedPoles}` (`0 ∉ shiftedPoles`, `[Ye26b, Remark 5.3]`), the cleared
kernel extends holomorphically to an open neighborhood `domain` of `{Re(s) ≥ 1}` with polynomial
vertical growth on `1 ≤ Re(s) ≤ 2`. -/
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
  /-- Leading overlap double-pole residue `ρ_{π, χ}` at `s = 1` (`0` when no untwisted overlap). -/
  overlapResidue : ℂ
  /-- Finite set of non-zero boundary shift coordinates `t ∈ ℝ \ {0}` of shifted norm-twist poles
  `1 + i t` on `Re(s) = 1` (`[Ye26b, Remark 5.3]`; `∅` when shift-normalized). -/
  shiftedPoles : Finset ℝ
  zero_notMem_shiftedPoles : (0 : ℝ) ∉ shiftedPoles
  /-- Half-exponent bound `m` such that `(s - (1 + i t))^{2 m}` clears each shifted pole. -/
  shiftedPoleOrder : ℕ
  /-- Regularized kernel `A_reg(s) = A(s) - ρ / (s - 1)^2` near `s = 1` and on `Re(s) > 1`. -/
  regKernel : ℂ → ℂ
  /-- Analyticity of `regKernel` at `s = 1` (`[Ye26b, Proposition 5.1]`). -/
  analyticAt_reg_one : AnalyticAt ℂ regKernel 1
  /-- Pole-cleared holomorphic extension of `boundaryClearPoly * regKernel` across `domain`. -/
  clearedKernel : ℂ → ℂ
  /-- Open neighborhood of `{s : ℂ | 1 ≤ s.re}` on which `clearedKernel` is holomorphic. -/
  domain : Set ℂ
  isOpen_domain : IsOpen domain
  closedHalfPlane_subset : {s : ℂ | 1 ≤ s.re} ⊆ domain
  differentiableOn_cleared : DifferentiableOn ℂ clearedKernel domain
  cleared_eq : ∀ s ∈ domain,
    (∀ t ∈ shiftedPoles, s ≠ 1 + Complex.I * (t : ℂ)) →
      clearedKernel s = boundaryClearPoly shiftedPoles shiftedPoleOrder s * regKernel s
  /-- Dirichlet-series identity on `Re(s) > 1`. -/
  dirichlet_eq : ∀ s : ℂ, 1 < s.re →
    HasSum (fun pk : ℕ × ℕ =>
      if Nat.Prime pk.1 ∧ pk.1 ∉ omitted ∧ 1 ≤ pk.2 then
        ((Real.log pk.1 : ℂ) ^ 2) * groupedCoeff pk.1 pk.2 *
          (starRingEnd ℂ (probeChar pk.1)) ^ pk.2 *
          ((pk.1 : ℂ) ^ (-(pk.2 : ℂ) * s))
      else 0)
      (regKernel s + overlapResidue / (s - 1) ^ 2)
  /-- Polynomial vertical growth of `clearedKernel` on `1 ≤ Re(s) ≤ 2`. -/
  poly_growth_strip : ∃ (C : ℝ) (K : ℕ), 0 < C ∧
    ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖clearedKernel s‖ ≤ C * (1 + ‖s‖) ^ K

/-- Smart constructor for a shift-normalized `PairCorrelationKernel` with no shifted poles on
`Re(s) = 1 \ {1}` (`shiftedPoles = ∅`, `clearedKernel = regKernel`). -/
def PairCorrelationKernel.ofShiftNormalized
    (omitted : Finset ℕ)
    (groupedCoeff : ℕ → ℕ → ℂ)
    (coeff_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ p k : ℕ, Nat.Prime p → p ∉ omitted → 1 ≤ k →
      ‖groupedCoeff p k‖ ≤ M * (p : ℝ) ^ ((k : ℝ) / 2))
    (probeChar : ℕ → ℂ)
    (probe_norm_le_one : ∀ p : ℕ, ‖probeChar p‖ ≤ 1)
    (overlapResidue : ℂ)
    (regKernel : ℂ → ℂ)
    (domain : Set ℂ)
    (isOpen_domain : IsOpen domain)
    (closedHalfPlane_subset : {s : ℂ | 1 ≤ s.re} ⊆ domain)
    (differentiableOn_reg : DifferentiableOn ℂ regKernel domain)
    (dirichlet_eq : ∀ s : ℂ, 1 < s.re →
      HasSum (fun pk : ℕ × ℕ =>
        if Nat.Prime pk.1 ∧ pk.1 ∉ omitted ∧ 1 ≤ pk.2 then
          ((Real.log pk.1 : ℂ) ^ 2) * groupedCoeff pk.1 pk.2 *
            (starRingEnd ℂ (probeChar pk.1)) ^ pk.2 *
            ((pk.1 : ℂ) ^ (-(pk.2 : ℂ) * s))
        else 0)
        (regKernel s + overlapResidue / (s - 1) ^ 2))
    (poly_growth_strip : ∃ (C : ℝ) (K : ℕ), 0 < C ∧
      ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → ‖regKernel s‖ ≤ C * (1 + ‖s‖) ^ K) :
    PairCorrelationKernel where
  omitted := omitted
  groupedCoeff := groupedCoeff
  coeff_bound := coeff_bound
  probeChar := probeChar
  probe_norm_le_one := probe_norm_le_one
  overlapResidue := overlapResidue
  shiftedPoles := ∅
  zero_notMem_shiftedPoles := Finset.notMem_empty 0
  shiftedPoleOrder := 0
  regKernel := regKernel
  analyticAt_reg_one :=
    (differentiableOn_reg.analyticOnNhd isOpen_domain) 1
      (closedHalfPlane_subset (by simp))
  clearedKernel := regKernel
  domain := domain
  isOpen_domain := isOpen_domain
  closedHalfPlane_subset := closedHalfPlane_subset
  differentiableOn_cleared := differentiableOn_reg
  cleared_eq s _ _ := by simp [boundaryClearPoly]
  dirichlet_eq := dirichlet_eq
  poly_growth_strip := poly_growth_strip

/-- The `j`-th secondary pair-correlation Taylor constant `C_{π, χ, j}` at `s = 1`
(`[Ye26b, Proposition 5.1 (5.7) & Corollary 7.3 (7.21)]`). -/
def PairCorrelationKernel.secondaryConst (A : PairCorrelationKernel) (j : ℕ) : ℂ :=
  iteratedDeriv j A.regKernel 1 / (Nat.factorial j : ℂ)

/-- Place-resolved relative pair-correlation arithmetic kernel over an arbitrary base number field
`F` (`[Ye26b, §8.3 & §8.4(2)]`), indexing Euler-factor omissions by `Finset (FinPlace F)` and probe
twists by `FinPlace F → ℂ` (realized by global Hecke characters `ψ : CFT.Hecke F`) so individual
places above split rational primes can be isolated. -/
structure RelPairCorrelationKernel (F : Type*) [Field F] [NumberField F] where
  /-- Omitted finite places `T_F` of `F`. -/
  omitted : Finset (FinPlace F)
  /-- Relative place-grouped coefficients `b_{π / F}(w^k)` at finite places `w` of `F`. -/
  relGroupedCoeff : FinPlace F → ℕ → ℂ
  /-- Probe character values `ψ(w)` (`‖ψ(w)‖ ≤ 1`) at finite places of `F`. -/
  probeChar : FinPlace F → ℂ
  probe_norm_le_one : ∀ w : FinPlace F, ‖probeChar w‖ ≤ 1
  /-- Leading overlap double-pole residue `ρ` at `s = 1`. -/
  overlapResidue : ℂ
  /-- Regularized kernel `A_reg(s) = A(s) - ρ / (s - 1)^2`, analytic at `s = 1`. -/
  regKernel : ℂ → ℂ
  analyticAt_reg_one : AnalyticAt ℂ regKernel 1
  /-- Dirichlet-series identity over `FinPlace F` on `Re(s) > 1`. -/
  dirichlet_eq : ∀ s : ℂ, 1 < s.re →
    HasSum (fun wk : FinPlace F × ℕ =>
      if wk.1 ∉ omitted ∧ 1 ≤ wk.2 then
        ((Real.log (Ideal.absNorm wk.1.asIdeal) : ℂ) ^ 2) * relGroupedCoeff wk.1 wk.2 *
          (starRingEnd ℂ (probeChar wk.1)) ^ wk.2 *
          ((Ideal.absNorm wk.1.asIdeal : ℂ) ^ (-(wk.2 : ℂ) * s))
      else 0)
      (regKernel s + overlapResidue / (s - 1) ^ 2)

/-- The `j`-th secondary Taylor constant at `s = 1` of a `RelPairCorrelationKernel`. -/
def RelPairCorrelationKernel.secondaryConst {F : Type*} [Field F] [NumberField F]
    (A : RelPairCorrelationKernel F) (j : ℕ) : ℂ :=
  iteratedDeriv j A.regKernel 1 / (Nat.factorial j : ℂ)

end TruthMines.FunctorialityProbeInjectivity
