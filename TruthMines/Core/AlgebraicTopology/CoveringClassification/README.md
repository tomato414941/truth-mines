# Classification of Covering Spaces, Universal Covers, and Deck Transformation Groups

Unconditional Lean 4 formalization of the classification theory of covering spaces, existence of universal and subgroup covering spaces, and structure theory of deck transformation groups (`namespace TruthMines.Core.AlgebraicTopology.CoveringClassification`).

## Scope and Relationship to Mathlib

Mathlib v4.35.0 provides the basic covering-map definitions (`IsCoveringMap`, `IsEvenlyCovered`), path and homotopy lifting, the general lifting criterion (`IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le` in `Mathlib.Topology.Homotopy.Lifting`), the deck transformation group (`deck` in `Mathlib.Topology.Covering.Deck`), and quotient covering maps (`IsQuotientCoveringMap` in `Mathlib.Topology.Covering.Quotient`).

What is missing from Mathlib v4.35.0 and `TruthMines/Core/` is the classification and Galois theory built on top of those primitives: semilocally simply connected spaces, construction of subgroup coverings and universal covers, the Galois correspondence between covering spaces and (conjugacy classes of) subgroups of `π₁(X, x₀)`, the normalizer-quotient structure theorem for `deck p`, and the characterization of normal/Galois coverings. This package extends Mathlib's `IsCoveringMap`, `deck`, `IsQuotientCoveringMap`, `LocallyContractibleSpace`, and `Mathlib.Topology.Homotopy.Lifting` directly without duplicating any existing definitions or theorems.

## Modules and Main Theorems

| Module | Main Declarations | Reference |
| --- | --- | --- |
| `DeckGroup.lean` | `isCancelSMul_deck`, `deck_eq_one_of_smul_eq` — freeness of `deck p` on connected total spaces | Hatcher §1.3; Munkres §81 |
| `DeckGroup.lean` | `deckEquivNormalizerQuotient : deck p ≃* (N ⧸ H.subgroupOf N)ᵐᵒᵖ` — structure of the deck group | Hatcher Prop. 1.39(b); Munkres Thm. 81.2 |
| `DeckGroup.lean` | `normal_range_iff_isPretransitive_deck`, `normal_range_iff_isQuotientCoveringMap` — Galois/normal covering equivalence | Hatcher Prop. 1.39(a); Munkres Thm. 81.2 |
| `DeckGroup.lean` | `deckEquivQuotientOfNormal`, `deckEquivFundamentalGroupOp` — specializations to normal and simply connected coverings | Hatcher Prop. 1.39 |
| `DeckGroup.lean` | `homeomorphProdFiber`, `homeomorphProdFiber_fst` — trivialization of coverings over a simply connected, locally path-connected base | Hatcher §1.3; Munkres §79 |
| `SubgroupCovering.lean` | `SemilocallySimplyConnectedSpace`, `LocallyContractibleSpace.toSemilocallySimplyConnectedSpace` | Hatcher §1.3; Munkres §82 |
| `SubgroupCovering.lean` | `SubgroupCover X x₀ H`, `SubgroupCover.isCoveringMap_proj`, `SubgroupCover.pathConnectedSpace`, `SubgroupCover.locallyPathConnectedSpace`, `SubgroupCover.range_mapOfEq_proj` — canonical same-universe covering space with image subgroup `H` | Hatcher Prop. 1.36 & Thm. 1.38; Munkres Thm. 82.1 |
| `SubgroupCovering.lean` | `UniversalCover X x₀`, `UniversalCover.simplyConnectedSpace` — existence of a simply connected universal covering space | Hatcher Prop. 1.36; Munkres Thm. 82.1 |
| `Classification.lean` | `PointedCovering`, `PointedCovering.existsUnique_hom_iff`, `PointedCovering.existsUnique_iso_iff`, `PointedCovering.isIso_iff_subgroup_eq` — pointed isomorphism iff equal image subgroups | Hatcher Prop. 1.37; Munkres Thm. 79.2 |
| `Classification.lean` | `ConnectedCovering`, `ConnectedCovering.isIso_iff_conjugate`, `ConnectedCovering.isIso_iff_orbitRel` — unpointed isomorphism iff conjugate image subgroups | Hatcher Prop. 1.37; Munkres Thm. 79.4 |
| `Classification.lean` | `pointedClassificationEquiv`, `unpointedClassificationEquiv` — pointed and unpointed Galois correspondence bijections | Hatcher Thm. 1.38; Munkres Thm. 79.4 & §82 |
| `Classification.lean` | `universalCover_unique` — uniqueness of the universal covering space up to covering isomorphism | Hatcher Prop. 1.37 |

## Convention on `MulOpposite`

In Mathlib (`Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup`), multiplication in `FundamentalGroup X x₀` is `p * q = .of (q.asHom.trans p.asHom)` and the monodromy action of `π₁(X, x₀)` on a fiber is a left action (`cov.fundamentalGroupMulAction`). Deck transformations commute with monodromy, so the canonical isomorphism `deckEquivNormalizerQuotient` maps into `(N ⧸ H.subgroupOf N)ᵐᵒᵖ`, matching Mathlib's `IsQuotientCoveringMap.fundamentalGroupEquiv : FundamentalGroup X x ≃* Gᵐᵒᵖ`.

## References

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press (2002), §1.3 (Propositions 1.36, 1.37, 1.39; Theorem 1.38).
- James R. Munkres, *Topology*, 2nd ed., Prentice Hall (2000), §§79–82 (Theorems 79.2, 79.4, 81.2, 82.1).
