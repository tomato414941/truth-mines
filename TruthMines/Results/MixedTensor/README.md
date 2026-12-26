# Zero-Free Intervals Without Landau–Siegel Exceptions for Mixed Symmetric-Power Tensor Products

`TruthMines.Results.MixedTensor` (`Statement.lean`, `Solution.lean`, `Witness.lean`) establishes a uniform logarithmic zero-free interval near `s = 1`, without an exceptional real Landau–Siegel zero, across eight non-polyhedral `GL₂` mixed symmetric-power Rankin–Selberg families (`Claim.mixedTensor`). Neither Ramanujan–Petersson temperedness nor regular algebraicity (Newton–Thorne) is assumed, and arbitrary fourth-symmetric-power coincidences are permitted.

## 1. Main Theorem & External Literature Comparison

Fix a number field `F` of degree `d` and pairwise twist-inequivalent cuspidal representations `π₀, …, π_{n-1}` of `GL₂(𝔸_F)` outside the dihedral, tetrahedral, and octahedral solvable polyhedral types, with unitary central characters `ωᵢ`. Write

```text
Dᵢ(1) = πᵢ,   Dᵢ(2) = Sym²(πᵢ) ⊗ ωᵢ⁻¹,   Dᵢ(3) = Sym³(πᵢ) ⊗ ωᵢ⁻¹,   Dᵢ(4) = Sym⁴(πᵢ) ⊗ ωᵢ⁻²,
```

which are cuspidal on `GL₂, GL₃, GL₄, GL₅` respectively (Gelbart–Jacquet 1978; Kim–Shahidi 2002; Kim 2003; Thorner–Zhao, `arXiv:2601.04189v1`, Lemma 3.2(4)). Using Ramakrishnan's `GL₂ × GL₂ → GL₄` transfer `πᵢ ⊠ πₖ` (`Ann. of Math.` 152 (2000), 45–111) and Kim–Shahidi's `GL₂ × GL₃ → GL₆` transfer `πᵢ ⊠ Dₖ(2)` (`Ann. of Math.` 155 (2002), 837–893), `Claim.mixedTensor` covers all eight rows of `MixedKind`:

| `MixedKind` | `P` | `Q` | Degree | Closest prior art (`arXiv:2601.04189v1` / `main`) | Advance |
| :--- | :--- | :--- | :---: | :--- | :--- |
| `tripleCubic .standard` | `π₀ ⊠ π₁` | `D₂(3)` | `16` | Thorner–Zhao Thm 1.3(1d,e) (`deg ≤ 12`); `Fourfold` (`(1,1,1,1)`, `deg 16`) | First unconditional non-tempered cubic mixed product with two varying `GL₂` forms |
| `tripleQuartic .standard` | `π₀ ⊠ π₁` | `D₂(4)` | `20` | Thorner–Zhao Thm 1.3(1) (`deg ≤ 18`) | First unconditional non-tempered quartic mixed product (`deg 20`, no `Dᵢ(4)` separation) |
| `tripleCubic .adjoint` | `π₀ ⊠ D₁(2)` | `D₂(3)` | `24` | Thorner–Zhao Thm 1.3(1e,f) (`deg ≤ 18`) | First unconditional `GL₆ × GL₄` mixed cubic product (`deg 24`, no `Dᵢ(4)` separation) |
| `tripleQuartic .adjoint` | `π₀ ⊠ D₁(2)` | `D₂(4)` | `30` | Thorner–Zhao Thm 1.3(1f) (`deg 18`) | First unconditional `GL₆ × GL₅` mixed quartic product (`deg 30`, both separate and `1 ∼₄ 2`) |
| `fourMixed .standard` | `π₀ ⊠ π₂` | `π₁ ⊠ D₃(2)` | `24` | `Fourfold` (`#1750`, `(1,1,1,1)`, `deg 16`) | First unconditional `GL₄ × GL₆` four-form mixed product (`deg 24`, arbitrary `∼₄`) |
| `fourMixed .adjoint` | `π₀ ⊠ D₂(2)` | `π₁ ⊠ D₃(2)` | `36` | `Fourfold` (`#1750`, `deg 16`); Thorner–Zhao Thm 1.3(1f) (`deg 18`) | First unconditional `GL₆ × GL₆` four-form mixed product (`deg 36`, arbitrary `∼₄`) |
| `twoCubic` | `π₀` | `D₁(3)` | `8` | Thorner–Zhao Thm 1.3(2) & Thm 12.1 (requires `A₃(π₁) ≠ A₃(π̃₀)`) | Removes the cubic symmetric-power non-coincidence proviso in the non-polyhedral range |
| `twoQuarticCoincident` | `D₀(2)` | `D₁(4)` | `15` | Thorner–Zhao Thm 1.3(3) & Thm 13.1 (requires `A₄(π₁) ≠ A₄(π₀)` or `χ² ≠ 1`) | Resolves the remaining coincident-fourth-power case `0 ∼₄ 1` (`D₀(4) = D₁(4)`) |

By comparison, `TruthMines.Results.SymmetricTensor` (`#1752`) and Thorner (`IMRN` 2025, `arXiv:2404.06482v2`; Thorner–Zhao Proposition 1.2) require higher even symmetric powers `Sym^{2k}(π)` up to `4m + 20`, which are available via Newton–Thorne only for regular algebraic cusp forms over totally real fields, whereas `Claim.mixedTensor` uses only `Dᵢ(2)` and `Dᵢ(4)` and applies over any number field `F` to non-algebraic, non-tempered Hecke–Maaß cusp forms with simultaneously varying conductors and spectral parameters.

## 2. Automorphic Bridge to `MixedSystem`

Absorb the vertical shift `it` into the unitary Hecke character `ξ = χ |·|^{it}` and let `𝒮` be the finite set of finite places ramified in any input `πᵢ`, `χ`, or transfer, together with the places above `2`. Index `ι` by all unramified prime powers `j = (v, ℓ)` (`v ∉ 𝒮`, `ℓ ≥ 1`, `q = Nv`), with common positive weights `m u (v, ℓ) = (log q / 200) q^{-ℓ(1 + u/200)}`.

1. **Unramified unitary traces (`xᵢ ≥ 0`, `CoincidentPair`).** If `α, β` are the Satake parameters of `πᵢ` at `v` and `tᵢ = α^ℓ + β^ℓ`, unitarity gives `xᵢ = |tᵢ|² = 2 + (α/β)^ℓ + (β/α)^ℓ ≥ 0`, doubled squared trace `(xᵢ - 2)² = doubled xᵢ` at `(v, 2ℓ)`, normalized traces `(tᵢ, aᵢ, tᵢ(aᵢ - 1), Bᵢ)` for `(Dᵢ(1), Dᵢ(2), Dᵢ(3), Dᵢ(4))` with `aᵢ = xᵢ - 1` and `Bᵢ = xᵢ² - 3 xᵢ + 1`, and all pointwise bounds `t² ≤ boundTrace`. Because `Dᵢ(4)` and `Dₚ(4)` have trivial central character, `L^𝒮(s, Dᵢ(4) × Dₚ(4))` has a pole on `Re s = 1` if and only if `Dᵢ(4) = Dₚ(4)` (`CoincidentPair (x i) (x p)`).
2. **Holomorphic quotient `(aᵢ - 1) Bᵢ` (`Thorner–Zhao Corollary 3.6`).** Since `πᵢ` is not of solvable polyhedral type, `L(s, Dᵢ(2) × Dᵢ(4)) / L(s, Dᵢ(4))` is holomorphic on `Re s > 56/65` (`arXiv:2601.04189v1`, Corollary 3.6), and deleting `v ∈ 𝒮` preserves holomorphy there by Luo–Rudnick–Sarnak (`1 - 1/10 - 1/26 = 56/65`). On `|w - 1| ≤ 24` (`w = 200(s - 1)`), `Re s ≥ 176/200 = 0.88 > 56/65`; Jensen's formula on a circle of radius `r ∈ [20, 24]` avoiding zeros together with the Poisson kernel bound `(20 + 12)/(20 - 12) = 4` yields `Regular L` on `|w - 1| ≤ 12` with `L = O_F(log(e C_χ (3 + |t|)^d ∏ C_{πᵢ}))`.
3. **Absence of target poles in degrees `16` and `36`.** Unequal degrees exclude poles of `L(s, P × (Q ⊗ ξ))` except in `tripleCubic .standard` (`GL₄ × GL₄`, degree `16`) and `fourMixed .adjoint` (`GL₆ × GL₆`, degree `36`). For degree `16`, `Λ²(π₀ ⊠ π₁)` is an isobaric sum of degrees `(3, 3)` (`D₀(2) ⊞ D₁(2)` up to twist), whereas `Λ²(D₂(3))` has degrees `(1, 5)` (`1 ⊞ D₂(4)` up to twist), incompatible by strong multiplicity one. For degree `36`, a twist equivalence `(π₀ ⊠ D₂(2)) ≃ (π₁ ⊠ D₃(2)) ⊗ ψ` would force `x₀ a₂² = x₁ a₃²` at every good prime power; setting `t = -x₀ a₂²` (`t² = x₀ x₁ a₂² a₃²`) and letting `u ↓ 0` gives `E_u[t] → -1`, which is ruled out directly by our moment theorem for `fourMixed .adjoint`.

## 3. Prior-Art Check & Scope Notes

- **Checked (`2026-12-26 UTC`):** arXiv (`arXiv:2601.04189v1`, `arXiv:2508.06423v3`, `arXiv:2508.10844v3`, `arXiv:2508.14888v3`, `arXiv:2608.12257v1`), Hexagon Math, Palomar Registry, OpenAlex, `openai/math`, `google-deepmind/formal-conjectures`, and all open/merged `TruthMines` PRs (`Fourfold` `#1750`, `SymmetricTensor` `#1752`, `SymplecticSpinor` `#1761`, `PositiveTwists` `#1768`).
- **Priority exclusion:** Specializations overlapping unverified geometric/Weil GRH manuscripts (`hexagon:2612.04936v1`, `hexagon:2612.05101v2`, `hexagon:2612.05362v2`) are not used and are excluded from priority claims; general non-algebraic Maaß inputs over arbitrary number fields lie outside all three manuscripts.
- **Non-vacuity (`Witness.lean`):** Every `MixedKind` (including `twoQuarticCoincident` on `CoincidentPair`) is realized in `Witness.lean` by an explicit finite algebraic quadrature with nonconstant target `w + 7`.
