# Topological Dynamics: Minimal Subsystems, Ellis Enveloping Semigroup, and Furstenberg–Weiss Multiple Recurrence

This package unconditionally formalizes the foundational theorems of topological
dynamics and their combinatorial applications to Ramsey theory in pure-MIT
Lean 4.35.0:

1. **Birkhoff's Minimal Subsystem Theorem & Recurrence Theorem** (Birkhoff 1912/1927)
   and the **Birkhoff–Gottschalk characterization** of uniformly recurrent points.
2. The **Ellis Enveloping Semigroup** and the **Auslander–Ellis Proximal Theorem**
   (Auslander 1960; Ellis 1960).
3. The **Furstenberg–Weiss Topological Multiple Recurrence Theorem** for arbitrary
   finite commuting families of continuous self-maps (Furstenberg & Weiss 1978;
   Furstenberg 1981, Ch. 2, Theorem 2.6), without assuming invertibility, via the
   compact projective natural extension.
4. **Van der Waerden's Theorem** (1927; infinite `ℕ`-coloring, finite-interval
   `ℕ`, and finite-domain `Fin N` forms) and the **Multidimensional Gallai–Witt
   Theorem** (Witt 1952) derived directly on compact shift spaces.

## Mathlib v4.35.0 Reuse and Gap Notes

This package builds directly on Mathlib v4.35.0 without duplicating existing
theorems:

- **Reused directly from Mathlib v4.35.0:**
  - `Mathlib.Topology.Algebra.Semigroup.exists_idempotent_of_compact_t2_of_continuous_mul_left`
    and `exists_idempotent_in_compact_subsemigroup` (the Ellis–Numakura Idempotent
    Theorem for compact Hausdorff right-topological semigroups).
  - `Mathlib.Topology.Compactness.Compact` (`Pi.compactSpace` — Tychonoff's theorem,
    `exists_clusterPt_of_compactSpace`, and nested compact intersection lemmas).
  - `Mathlib.Order.Zorn` (`zorn_superset_nonempty`).
  - `Mathlib.Dynamics.Minimal` (`MulAction.IsMinimal`, `AddAction.IsMinimal`,
    `isMinimal_iff_isClosed_smul_invariant`, `isMinimal_iff_isClosed_vadd_invariant`),
    bridged explicitly to `IsMinimalFamilySubsystem` on `Set.univ`.
- **Missing from Mathlib v4.35.0 and `TruthMines/Core/`:**
  - Birkhoff's Minimal Subsystem Theorem, automatic surjectivity of commuting
    continuous maps on minimal subsystems, syndeticity (`IsSyndetic`), uniform
    recurrence (`IsUniformlyRecurrent`), the Birkhoff–Gottschalk equivalence, and
    Birkhoff's Recurrence Theorem.
  - The Ellis enveloping semigroup `EllisSemigroup T` of a dynamical system,
    minimal closed left ideals, proximality (`IsProximal`), and the
    Auslander–Ellis Proximal Theorem.
  - The compact projective natural extension `NatExt T`, the Furstenberg–Weiss
    Topological Multiple Recurrence Theorem, Van der Waerden's Theorem, and the
    Multidimensional Gallai–Witt Theorem.
- **Zero overlap with `TruthMines/Core/Combinatorics/VanDerWaerden/`:**
  `TruthMines/Core/Combinatorics/VanDerWaerden/` (`BitWindows.lean`,
  `Palette.lean`) provides only finite bitmask/palette lower-bound certificate
  machinery for explicit coloring instances, not the existence theorems of Van
  der Waerden or Gallai–Witt.

## Modules

| Module | Contents |
|---|---|
| `MinimalAndRecurrence.lean` | Invariant sets and minimal subsystems for single maps and indexed families, bridges to Mathlib's `MulAction.IsMinimal` / `AddAction.IsMinimal`, Birkhoff's Minimal Subsystem Theorem, automatic surjectivity on minimal subsystems for commuting continuous families, syndeticity, uniform recurrence, the Birkhoff–Gottschalk characterization, and Birkhoff's Recurrence Theorem. |
| `EllisSemigroup.lean` | The Ellis enveloping semigroup `EllisSemigroup T` as a compact Hausdorff right-topological semigroup under composition, idempotents via Mathlib's Ellis–Numakura theorem, minimal closed left ideals and their minimal evaluation subsystems, proximality `IsProximal`, the Ellis characterization of proximality, and the Auslander–Ellis Proximal Theorem. |
| `MultipleRecurrence.lean` | Multi-index iterates `multiIter`, compact projective natural extension `NatExt T` and lifted commuting homeomorphisms `natExtHomeo`, the Furstenberg–Weiss Topological Multiple Recurrence Theorem (minimal open-set form on compact Hausdorff spaces and general metric form), the Multidimensional Gallai–Witt Theorem, and Van der Waerden's Theorem (infinite and finite forms). |

## Key Declarations

| Declaration | Module | Summary |
|---|---|---|
| `IsInvariantSet`, `IsFamilyInvariant` | `MinimalAndRecurrence` | Forward invariance under a single self-map or an indexed family of self-maps. |
| `IsMinimalSubsystem`, `IsMinimalFamilySubsystem` | `MinimalAndRecurrence` | Nonempty closed invariant subset with no proper nonempty closed invariant subset. |
| `mulAction_isMinimal_iff_isMinimalFamilySubsystem`, `addAction_isMinimal_iff_isMinimalFamilySubsystem` | `MinimalAndRecurrence` | Equivalence on `Set.univ` with Mathlib's `MulAction.IsMinimal` and `AddAction.IsMinimal`. |
| `exists_isMinimalFamilySubsystem`, `exists_isMinimalSubsystem`, `exists_isMinimalFamilySubsystem_subset`, `exists_isMinimalSubsystem_subset` | `MinimalAndRecurrence` | Birkhoff's Minimal Subsystem Theorem via Zorn's lemma and compactness. |
| `image_eq_of_isMinimalFamilySubsystem`, `surjective_of_isMinimalFamilySubsystem_univ`, `image_eq_of_isMinimalSubsystem` | `MinimalAndRecurrence` | Automatic surjectivity of commuting continuous maps on minimal subsystems of compact Hausdorff spaces. |
| `IsSyndetic`, `IsUniformlyRecurrent`, `IsRecurrent` | `MinimalAndRecurrence` | Bounded-gap return sets, uniform recurrence, and recurrence. |
| `isUniformlyRecurrent_iff_isMinimalSubsystem_orbitClosure` | `MinimalAndRecurrence` | Birkhoff–Gottschalk characterization on compact Hausdorff spaces. |
| `exists_isUniformlyRecurrent`, `exists_isUniformlyRecurrent_mem_orbitClosure`, `birkhoff_recurrence_metric`, `birkhoff_recurrence_metric_pos` | `MinimalAndRecurrence` | Birkhoff's Recurrence Theorem (topological and metric forms). |
| `ellisSet`, `EllisSemigroup` | `EllisSemigroup` | Ellis enveloping semigroup `closure {T^[n + 1] | n : ℕ}` in `X → X` with compact Hausdorff right-topological `Semigroup` structure. |
| `EllisSemigroup.exists_idempotent`, `EllisSemigroup.exists_idempotent_in_closed_subsemigroup` | `EllisSemigroup` | Idempotent existence via Mathlib's `exists_idempotent_of_compact_t2_of_continuous_mul_left` and `exists_idempotent_in_compact_subsemigroup`. |
| `EllisSemigroup.IsLeftIdeal`, `EllisSemigroup.IsMinimalLeftIdeal`, `EllisSemigroup.exists_isMinimalLeftIdeal`, `EllisSemigroup.isMinimalSubsystem_eval_image` | `EllisSemigroup` | Minimal closed left ideals of `EllisSemigroup T` and their minimal evaluation subsystems. |
| `IsProximal`, `isProximal_iff_exists_ellis_eq` | `EllisSemigroup` | Proximal relation on metric dynamical systems and its characterization via `EllisSemigroup`. |
| `auslander_ellis_proximal` | `EllisSemigroup` | Auslander–Ellis Proximal Theorem (1960): every point `x` in a compact metric system is proximal to a uniformly recurrent point `y ∈ orbitClosure T x`. |
| `multiIter`, `NatExt`, `natExtHomeo`, `surjective_natExtProj` | `MultipleRecurrence` | Compact projective natural extension lifting commuting surjective continuous maps to commuting homeomorphisms. |
| `furstenberg_weiss_homeo`, `furstenberg_weiss_minimal_open` | `MultipleRecurrence` | Furstenberg–Weiss Topological Multiple Recurrence Theorem (minimal open-set form on compact Hausdorff spaces). |
| `furstenberg_weiss_multiple_recurrence` | `MultipleRecurrence` | Furstenberg–Weiss Topological Multiple Recurrence Theorem (general metric form for arbitrary finite commuting families of continuous self-maps). |
| `gallai_witt` | `MultipleRecurrence` | Multidimensional Gallai–Witt Theorem for finite colorings of `Fin d → ℤ`. |
| `van_der_waerden`, `van_der_waerden_nat`, `van_der_waerden_fin` | `MultipleRecurrence` | Van der Waerden's Theorem (`ℕ`-coloring, finite-interval `ℕ`, and `Fin N` forms). |

## References

- G. D. Birkhoff, *Dynamical Systems*, AMS Colloquium Publications Vol. 9 (1927), Ch. VII.
- B. L. van der Waerden, *Beweis einer Baudetschen Vermutung*, Nieuw Arch. Wisk. 15 (1927), 212–216.
- E. Witt, *Ein kombinatorischer Satz der Elementargeometrie*, Math. Nachr. 6 (1952), 261–262.
- W. H. Gottschalk and G. A. Hedlund, *Topological Dynamics*, AMS Colloquium Publications Vol. 36 (1955).
- J. Auslander, *On the proximal relation in topological dynamics*, Proc. Amer. Math. Soc. 11 (1960), 890–895.
- R. Ellis, *A semigroup associated with a transformation group*, Trans. Amer. Math. Soc. 94 (1960), 272–281.
- H. Furstenberg and B. Weiss, *Topological dynamics and combinatorial number theory*, J. Analyse Math. 34 (1978), 61–85.
- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton University Press (1981), Ch. 1–2 and Ch. 8.
- M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, Springer GTM 259 (2011), Ch. 1.

## License

All files in this directory are released under the MIT License (`SPDX-License-Identifier: MIT`).
