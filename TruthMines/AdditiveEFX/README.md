# Complete Strong $\mathrm{EFX}_0$ Allocations for Nonnegative Additive Valuations (`TruthMines.AdditiveEFX`)

This directory develops a Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) for the **existence and exact multiplicity of complete strong zero-tolerant envy-free up to any item ($\mathrm{EFX}_0$) allocations** of indivisible goods under nonnegative additive valuations, paired with deterministic branch-and-bound and counterexample-certificate checkers in [`certificates/additive-efx-existence/`](../../certificates/additive-efx-existence/README.md).

## Problem Statement & Current Frontier

Given a finite nonempty set of agents $\iota$ ($|\iota| = n$) and a finite set of indivisible goods $G$ ($|G| = m$) with nonnegative additive valuations $v_i : G \to R$ ($v_i(S) = \sum_{g \in S} v_i(g)$, $v_i(g) \ge 0$), a complete partition $X = (X_i)_{i \in \iota}$ of $G$ satisfies **strong $\mathrm{EFX}_0$** (`IsEFX0 v X`) if

$$\forall i, j \in \iota,\; \forall g \in X_j,\quad v_i(X_j \setminus \{g\}) \le v_i(X_i),$$

explicitly allowing removal of zero-valued goods $v_i(g) = 0$.

- **Existence frontier**: Existence of a complete $\mathrm{EFX}_0$ allocation is settled for $n \le 3$ (Chaudhury, Garg & Mehlhorn 2020/2024), for $n = 4, m \le 9$ (Alkassar, Fouz & Mehlhorn, `arXiv:2608.08590`, Aug 2026), for $m \le n + 4$ (`Zenodo 22665180`), and for at most two item types (`arXiv:2202.05186`), **remaining open for general nonnegative additive valuations starting at $n = 4, m \ge 10$ and $n = 5, m \ge 10$** (and for three item types starting at $n = 4, m \ge 16$ beyond `hexagon:2612.00537v1`).
- **Minimum multiplicity frontier (Neoh & Teh, *AAAI 2025*, `arXiv:2504.03951`)**: Neoh and Teh conjectured (Conjecture 6.8) that every $n$-agent, $m$-good additive instance with $m > n$ admits at least $n$ complete labelled $\mathrm{EFX}_0$ allocations. On the upper-bound (sharpness) side, Neoh and Teh proved upper bounds of $n$ for $m = n + 1$ (Proposition 6.2), **$n^2$ for $m = n + 2$** (Theorem 6.3, reporting an empirical random-search upper bound of $14$ at $n = 5, m = 7$), and **$n!$ for general $m \ge n + 3$** (Corollary 6.7). Subsequent work established exact upper bound $3$ for $n = 3, m \ge 4$ (`jb11206/EFX_three-agent-multiplicity`) and computer-enumerated finite witnesses for $n = 4, 5 \le m \le 10$ and $(5, 8)$ (Pullagurla, `Zenodo 24615834`; Flanagan 2026, noting an infinite family closing the $[n, n^2]$ gap at $m = n + 2$ as open).

## Module Overview

| Module | Lines | Main Formalized Results |
| :--- | ---: | :--- |
| `Basic.lean` | 256 | `bundleVal`, `IsNonnegProfile`, `IsPosProfile`, `IsBundleTieFree`, `IsBundleAllocation`, `IsCompleteAllocation`, `allocOfAssign` correspondence, `IsEFX0` vs. `IsEFXPos`, `exists_complete_efx0_of_card_le` ($|G| \le |\iota|$), and `not_exists_complete_efx0_iff_exists_violation_cert`. |
| `Perturbation.lean` | 272 | Explicit non-compactness integer perturbations `uniformPerturbVal` ($(|G|+1)v_i(g)+1$) and `binaryPerturbVal` ($2^m v_i(g) + 2^{g}$), `isBundleTieFree_binaryPerturbVal` ($2^m$-subset injectivity), `isEFX0_of_isEFXPos_binaryPerturbVal`, and universal equivalence `universal_efx0_int_iff_tieFree_pos_efx`. |
| `EnvyCycle.lean` | 413 | `IsBundleAllocation.comp_perm`, `IsEFX0.comp_perm_of_le`, welfare-maximizing Pareto envy-cycle elimination `exists_pareto_perm_unenvied`, `isEFX0_insert_unenvied`, and unconditional complete $\mathrm{EFX}_0$ for comonotone and identical nonnegative valuations (`exists_complete_efx0_of_comonotone`, `exists_complete_efx0_of_identical`). |
| `SmallExcess.lean` | 455 | Globally bundle-dominated sub-singleton insertion `isEFX0_insert_unenvied_of_card_le_one`, Round-1 sequential greedy picking `exists_roundOne_singleton_dominated`, unconditional complete $\mathrm{EFX}_0$ for $|G| \le |\iota| + 1$ (`exists_complete_efx0_of_card_le_add_one`), and excess-two unique-pair-source dichotomy `excess_two_efx0_or_unique_pair_source`. |
| `MultiplicityProfile.lean` | 432 | Closed-form strictly positive two-parameter family `sharpPosProfile n m : Fin n → Fin m → ℤ`, `isPosProfile_sharpPosProfile`, `sharpAssign_injective`, and sufficiency `isEFX0_allocOfAssign_sharpAssign`. |
| `MultiplicitySharpness.lean` | 698 | Converse uniqueness `eq_sharpAssign_of_isEFX0`, exact characterization `isEFX0_allocOfAssign_sharpPosProfile_iff`, and **universal exact count-$n$ theorems** `card_efx0_assign_sharpPosProfile`, `exists_pos_profile_exact_efx0_count_eq` (collapsing Neoh–Teh's $n!$ general upper bound to $n$ for all $n \ge 1, m \ge n + 1$ under strictly positive integer valuations), and `exists_pos_profile_excess_two_efx0_count_eq` (closing Neoh–Teh's $[n, n^2]$ gap at $m = n + 2$ for all $n \ge 1$). |
