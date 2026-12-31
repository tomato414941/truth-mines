# Birkhoff–Stone Prime Ideal Theorem, Priestley Duality, Birkhoff Duality, and Stone Duality

A reusable, universe-polymorphic Lean 4 formalization of the classical topological dualities for bounded distributive lattices, finite bounded distributive lattices, and Boolean algebras:

1. **Birkhoff–Stone Prime Ideal Theorem & Boolean Ultrafilter Theorem** (`PrimeIdeal.lean`),
2. **Priestley's Representation Theorem, Categorical Priestley Duality (`BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}`), and Functorial Birkhoff Duality (`FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u}`)** (`PriestleyDuality.lean`),
3. **Stone's Representation Theorem & Categorical Stone Duality (`BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}`)** (`StoneDuality.lean`).

## Main Theorems

- **Birkhoff–Stone Prime Ideal Theorem** (`exists_primePair_of_disjoint`, `exists_boolHom_of_disjoint`, `exists_primePair_of_not_le`, `exists_boolHom_of_not_le`, `exists_boolHom_ne_of_ne` in `PrimeIdeal.lean`): in any distributive lattice `L`, every disjoint pair `(I, F)` of an ideal `I : Order.Ideal L` and a filter `F : Order.PFilter L` extends to a prime pair `P : Order.Ideal.PrimePair L` with `I ≤ P.I` and `F ≤ P.F`. For bounded distributive lattices this yields separation by `BoundedLatticeHom L Bool`, coupled with canonical bijections `primePairEquivBoolHom`, `primeIdealEquivBoolHom`, and `primeFilterEquivBoolHom`.
- **Boolean Ultrafilter Theorem** (`exists_prime_ideal_of_isProper`, `exists_maximal_ideal_of_isProper`, `exists_prime_pfilter_of_bot_notMem`, `exists_boolHom_eq_true_of_ne_bot` in `PrimeIdeal.lean`): in any Boolean algebra `B`, every proper ideal extends to a prime (hence maximal) ideal, every proper filter (`⊥ ∉ F`) extends to an ultrafilter (prime filter), and every nonzero element is sent to `true` by some `BoundedLatticeHom B Bool`.
- **Priestley Spectrum & Representation Theorem** (`PriestleySpec`, `priestleyRepIso` in `PriestleyDuality.lean`): for any bounded distributive lattice `L : Type u`, `PriestleySpec L` (points are `BoundedLatticeHom L Bool` with pointwise order and the subspace topology induced from `L → Bool`) is a compact Hausdorff `PriestleySpace`, and `priestleyRepIso : L ≃o TopologicalSpace.ClopenUpperSet (PriestleySpec L)` is a canonical order-isomorphism.
- **Priestley Space Reconstruction & Categorical Priestley Duality** (`PriestleyCat`, `priestleySpaceHomeo`, `priestleySpaceOrderIso`, `priestleySpaceIso`, `priestleyDuality : BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}` in `PriestleyDuality.lean`): every compact Priestley space `X` is canonically homeomorphic and order-isomorphic to `PriestleySpec (ClopenUpperSet X)`, yielding the full contravariant equivalence `BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}` between Mathlib's `BddDistLat` and the category `PriestleyCat` of compact Priestley spaces with `ContinuousOrderHom` morphisms.
- **Functorial Birkhoff Duality** (`birkhoffRepIso`, `birkhoffSpaceIso`, `birkhoffDuality : FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u}` in `PriestleyDuality.lean`): extends Mathlib's object-level `Mathlib.Order.Birkhoff` to full categorical equivalence between `FinBddDistLat.{u}ᵒᵖ` and `FinPartOrd.{u}` via `PriestleySpec` and `LowerSet`, derived directly from the Priestley reconstruction using the discrete topology on finite posets.
- **Stone's Representation Theorem & Categorical Stone Duality** (`StoneSpec`, `stoneRepIso`, `stoneRepBoolAlgIso`, `stoneSpaceHomeo`, `stoneSpaceIso`, `stoneDuality : BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}` in `StoneDuality.lean`): specializes `PriestleySpec` to any Boolean algebra `B`, proves the pointwise order on `StoneSpec B` is discrete (`stoneSpec_le_iff_eq`) so clopen upper sets coincide with `Clopens (StoneSpec B)`, embeds `Profinite` into `PriestleySpace` via a thin discrete-order wrapper `DiscreteOrder` (avoiding global orphan instances and duplicating zero compactness/FIP arguments), and establishes the full categorical equivalence `BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}` directly between Mathlib's `BoolAlg` and `Profinite`.

## Mathlib v4.35.0 Reuse and Gap Notes

This package builds directly on Mathlib v4.35.0 without duplicating order-theoretic, topological, or categorical infrastructure and without introducing any global orphan instances on Mathlib types:

- `Mathlib.Order.PrimeIdeal`, `Mathlib.Order.Ideal`, `Mathlib.Order.PFilter` (`Order.Ideal`, `Order.PFilter`, `Order.Ideal.IsPrime`, `Order.PFilter.IsPrime`, `Order.Ideal.PrimePair`, `Order.Ideal.IsPrime.isMaximal`).
- `Mathlib.Order.Hom.BoundedLattice` (`BoundedLatticeHom`), `Mathlib.Order.Zorn` (`zorn_le₀`), `Mathlib.Order.UpperLower.CompleteLattice` (`LowerSet`).
- `Mathlib.Topology.Order.Priestley` (`PriestleySpace`, `exists_isClopen_upper_of_not_le`, `exists_isClopen_upper_or_lower_of_ne`, `PriestleySpace.toTotallySeparatedSpace`), `Mathlib.Topology.Order.Hom.Basic` (`ContinuousOrderHom`).
- `Mathlib.Topology.Sets.Closeds` (`TopologicalSpace.Clopens` with its `BooleanAlgebra` instance), `Mathlib.Topology.Sets.Order` (`TopologicalSpace.ClopenUpperSet`, with a `scoped instance` for `DistribLattice` inside `TruthMines.Core.Order.PriestleyStoneDuality`).
- `Mathlib.Topology.Separation.Regular` (`totallyDisconnectedSpace_iff_totallySeparatedSpace`), `Mathlib.Topology.Connected.TotallyDisconnected` (`exists_isClopen_of_totally_separated`), `Mathlib.Topology.Compactness.Compact` (`Pi.compactSpace`, `IsCompact.elim_finite_subcover`), `Mathlib.Topology.Homeomorph.Lemmas` (`Continuous.homeoOfEquivCompactToT2`).
- `Mathlib.Order.Category.BddDistLat` (`BddDistLat`), `Mathlib.Order.Category.BoolAlg` (`BoolAlg`), `Mathlib.Order.Category.FinBddDistLat` (`FinBddDistLat`), `Mathlib.Order.Category.FinPartOrd` (`FinPartOrd`), `Mathlib.Topology.Category.Profinite.Basic` (`Profinite`, `CompHausLike.isoOfHomeo`), `Mathlib.CategoryTheory.Equivalence` (`CategoryTheory.Equivalence.mk`).

Mathlib v4.35.0 defines the objects (`Order.Ideal.PrimePair`, `PriestleySpace`, `ClopenUpperSet`, `Clopens`, `BddDistLat`, `BoolAlg`, `FinBddDistLat`, `FinPartOrd`, `Profinite`) and object-level finite Birkhoff representation (`Mathlib.Order.Birkhoff`), but does not contain the Birkhoff–Stone Prime Ideal Theorem, the Boolean Ultrafilter Theorem, Priestley's Representation Theorem, Categorical Priestley Duality, Functorial Birkhoff Duality, Stone's Representation Theorem, or Categorical Stone Duality. `TruthMines/Core/Order/` previously contained no Lean modules.

## Modules

| Module | Contents |
|---|---|
| `PrimeIdeal.lean` | Canonical equivalences `primePairEquivBoolHom`, `primeIdealEquivBoolHom`, `primeFilterEquivBoolHom`; the Birkhoff–Stone Prime Ideal Theorem (`exists_primePair_of_disjoint`, `exists_boolHom_of_disjoint`, `exists_primePair_of_not_le`, `exists_boolHom_of_not_le`, `exists_boolHom_ne_of_ne`); and the Boolean Ultrafilter Theorem (`exists_prime_ideal_of_isProper`, `exists_maximal_ideal_of_isProper`, `exists_prime_pfilter_of_bot_notMem`, `exists_boolHom_eq_true_of_ne_bot`). |
| `PriestleyDuality.lean` | Scoped `DistribLattice` instance on `ClopenUpperSet`; `PriestleySpec L` with its compact Hausdorff `PriestleySpace` structure; `priestleyRepIso`; the category `PriestleyCat` with `priestleySpecFunctor` and `clopenUpperFunctor`; `priestleySpaceHomeo`, `priestleySpaceOrderIso`, `priestleySpaceIso`; full categorical Priestley duality `priestleyDuality : BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}`; and functorial Birkhoff duality `birkhoffDuality : FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u}`. |
| `StoneDuality.lean` | `StoneSpec B` (`abbrev` of `PriestleySpec B`) with discrete partial order (`stoneSpec_le_iff_eq`) and `clopenUpperEquivClopens`; Stone's Representation Theorem (`stoneRepIso`, `stoneRepBoolAlgIso`); discrete-order wrapper `DiscreteOrder` making any profinite space a `PriestleySpace`; Stone space reconstruction (`stoneSpaceHomeo`, `stoneSpaceIso`); `stoneSpecFunctor` and `clopensFunctor`; and full categorical Stone duality `stoneDuality : BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}`. |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `primePairEquivBoolHom`, `primeIdealEquivBoolHom`, `primeFilterEquivBoolHom` | `PrimeIdeal` | Davey & Priestley Ch. 10 §10.17 | Canonical bijections between prime pairs/ideals/filters of `L` and `BoundedLatticeHom L Bool`. |
| `exists_primePair_of_disjoint`, `exists_boolHom_of_disjoint` | `PrimeIdeal` | Stone (1936); Birkhoff (1937); Davey & Priestley Thm. 10.18 | Birkhoff–Stone Prime Ideal Theorem for arbitrary distributive lattices. |
| `exists_prime_ideal_of_isProper`, `exists_maximal_ideal_of_isProper`, `exists_prime_pfilter_of_bot_notMem` | `PrimeIdeal` | Johnstone Ch. I §2.3; Davey & Priestley Thm. 10.19 | Boolean Prime Ideal / Ultrafilter Theorem. |
| `PriestleySpec`, `priestleyRepIso` | `PriestleyDuality` | Priestley (1970); Davey & Priestley Thm. 11.17 | Compact Hausdorff Priestley spectrum and Priestley's Representation Theorem `L ≃o ClopenUpperSet (PriestleySpec L)`. |
| `PriestleyCat`, `priestleySpaceHomeo`, `priestleySpaceOrderIso`, `priestleyDuality` | `PriestleyDuality` | Priestley (1970, 1972); Davey & Priestley Thm. 11.23 | Categorical Priestley Duality `BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}`. |
| `birkhoffRepIso`, `birkhoffSpaceIso`, `birkhoffDuality` | `PriestleyDuality` | Birkhoff (1937); Davey & Priestley Ch. 5 & Ch. 11 | Functorial Birkhoff Duality `FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u}`. |
| `StoneSpec`, `stoneRepIso`, `stoneRepBoolAlgIso` | `StoneDuality` | Stone (1936); Johnstone Ch. II §4.4 | Stone's Representation Theorem `B ≃o Clopens (StoneSpec B)` and bundled `BoolAlg` isomorphism. |
| `stoneSpaceHomeo`, `stoneDuality` | `StoneDuality` | Stone (1936); Johnstone Ch. II §4.4 | Categorical Stone Duality `BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}`. |

## References

- M. H. Stone, *The Theory of Representations for Boolean Algebras*, Transactions of the American Mathematical Society 40 (1936), 37–111.
- G. Birkhoff, *Rings of Sets*, Duke Mathematical Journal 3 (1937), 443–454.
- H. A. Priestley, *Representation of distributive lattices by means of ordered Stone spaces*, Bulletin of the London Mathematical Society 2 (1970), 186–190.
- H. A. Priestley, *Ordered topological spaces and the representation of distributive lattices*, Proceedings of the London Mathematical Society (3) 24 (1972), 507–530.
- P. T. Johnstone, *Stone Spaces* (Cambridge Studies in Advanced Mathematics 3, Cambridge University Press, 1982), Ch. I §2.3 and Ch. II §4.4.
- B. A. Davey & H. A. Priestley, *Introduction to Lattices and Order* (2nd ed., Cambridge University Press, 2002), Ch. 10–11 (Theorems 10.18, 10.19, 11.17, and 11.23).

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`), with zero Apache-2.0 `TruthMines/Core/` imports (all external imports are standard Mathlib modules).
