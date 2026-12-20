module

public import TruthMines.PositiveCharPowering.Defs
public import TruthMines.PositiveCharPowering.UnivariateABC
public import TruthMines.PositiveCharPowering.Lifting
public import TruthMines.PositiveCharPowering.SparsePowering

/-!
# Positive-Characteristic Black-Box PIT Lifting and Depth-4 Sparse Powering Hitting Sets

Top-level entry point for `TruthMines.PositiveCharPowering`, establishing:

1. **Sharp positive-characteristic univariate power-sum ABC** (`UnivariateABC.lean`):
   - `linearIndependent_univariate_powers`: linear independence of `d`-th powers of `m ≤ r`
     nonzero pairwise non-associate univariate polynomials of degree at most `Δ` under
     `PowerSumAdmissible (ringChar F) r d Δ`, factoring out `p^{v_p(d)}` into
     `d₀ = charFreeExp p d = d / p^{v_p(d)}`.
   - `r3_univariate_power_linearIndependent_iff`: exact `↔` equivalence (`3 ≤ charFreeExp p d`)
     for `r = 3` over every field `F` and every `d ≥ 1` with no degree restriction on `Δ`.
   - `not_linearIndependent_r4_frobenius_boundary`: matching Frobenius counterexamples at `r = 4`
     for every odd prime `p = ringChar F` and every `d` whose `p'`-part `d₀ = charFreeExp p d`
     divides `p + 1` with `Δ = (p + 1) / d₀` (`p = d₀ Δ - 1`).
2. **Two-stage affine-line black-box PIT lifting** (`Lifting.lean`):
   - `isExtHittingSetFor_powerSumClass_affineLineLift` and `card_affineLineLiftHittingSet_le`:
     lifts any size-`A` hitting set for `Σ^2 C_Δ` to an explicit polynomial-size hitting set for
     `Σ^r ∧^d C_Δ` under `PowerSumAdmissible (ringChar F) r d Δ`, eliminating the base
     hitting-set size `A` (as well as `r - 1` and `p^{v_p(d)}`) from the characteristic bound
     `p > (r - 1) d Δ A` of Kaplan, Shpilka, and Tal (`arXiv:2611.07106`, Theorem 3.1).
3. **Explicit polynomial-size hitting sets for `Σ^[r] ∧^[d] Σ^[s] Π^[Δ]`** (`SparsePowering.lean`):
   - `isExtHittingSetFor_depth4SparsePowering`, `card_depth4SparsePoweringHittingSet_le`,
     `exists_extHittingSetFor_depth4SparsePowering`, and
     `exists_hittingSetFor_depth4SparsePowering_of_infinite`: explicit `poly(n, r, s, d, Δ)`-size
     hitting sets for depth-4 sparse powering circuits under `PowerSumAdmissible (ringChar F) r d Δ`,
     removing the `n`, `s`, `r`, and `p^{v_p(d)}` factors from the characteristic bounds of
     Shpilka and Tal (`arXiv:2602.20832`, Theorems 1.1 and 3.2) and Kaplan, Shpilka, and Tal
     (`arXiv:2611.07106`, Theorem 4.1).
-/
