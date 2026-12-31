# $C_0$-Semigroups of Contractions: Hille–Yosida and Lumer–Phillips Theorems

This module provides a self-contained, general-purpose Lean 4 formalization of strongly continuous ($C_0$) contraction semigroups on real or complex Banach spaces (`[RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]`), their infinitesimal generators, the **Hille–Yosida Generation Theorem**, and the **Lumer–Phillips Generation Theorem** (including its Hilbert-space specialization).

## Mathematical Scope & Mathlib Reuse

Mathlib v4.35.0 does not currently contain $C_0$-semigroups of bounded linear operators, infinitesimal generators of unbounded operators, Yosida approximations, or the Hille–Yosida and Lumer–Phillips generation theorems. This package builds directly on existing Mathlib abstractions without introducing parallel linear-algebra wrappers:

- Unbounded linear operators are represented directly as `A : D →ₗ[𝕜] E` on a subspace `D : Submodule 𝕜 E`, with resolvent map `resolventMap A r : D →ₗ[𝕜] E` given by `x ↦ (r : 𝕜) • (x : E) - A x` and graph `operatorGraph A : Set (E × E)`.
- Strongly continuous contraction semigroups `C0ContractionSemigroup 𝕜 E` map `ℝ≥0` into `E →L[𝕜] E` with `T 0 = 1`, `T (s + t) = T s ∘L T t`, `‖T t‖ ≤ 1`, and strong continuity `∀ x, Continuous (fun t : ℝ≥0 => T t x)`.
- Infinitesimal generators are defined via Mathlib's `HasDerivWithinAt` on `Set.Ici (0 : ℝ)`, Bochner integration (`intervalIntegral` and `MeasureTheory.integral` on `Set.Ioi 0`), bounded operator exponentials (`NormedSpace.exp`), Hahn–Banach theorems (`exists_dual_vector`, `exists_extension_norm_eq`), Neumann-series invertibility (`Units.oneSub`), and inner product spaces (`InnerProductSpace`).

## Module Structure

| Module | Key Definitions & Theorems |
| --- | --- |
| `Basic.lean` | `C0ContractionSemigroup`, `operatorGraph`, `IsClosedOperator`, `resolventMap`, strong/joint continuity (`continuous_uncurry`, `continuous_apply_real`), basic semigroup properties |
| `Generator.lean` | `generatorDomain`, `generator`, `IsGenerator`; Pazy Thm 1.2.4 (fundamental integral identities `sub_self_eq_integral`, `integral_mem_generatorDomain`, `generator_integral`, domain invariance `apply_mem_generatorDomain`, commutation `generator_apply`, differentiability `hasDerivWithinAt_apply` / `hasDerivAt_apply`); Cor 1.2.5 (`dense_generatorDomain`, `isClosedOperator_generator`); Thm 1.2.6 (`eq_of_isGenerator`); Laplace transform resolvent `laplaceResolvent` (`opNorm_laplaceResolvent_le`, `resolventMap_bijective`, `mul_norm_le_resolventMap`, `laplaceResolvent_sub`) |
| `HilleYosida.lean` | `singleResolvent`, `isClosedOperator_of_resolvent`, `opResolvent`, Yosida approximations `yosidaJ` and `yosidaApprox`, approximating semigroups `yosidaSemigroup` via `NormedSpace.exp`, uniform convergence on compact intervals (`yosidaSemigroup_uniform_tendsto`), `hilleYosidaSemigroup`, `isGenerator_hilleYosidaSemigroup`, `hilleYosida_exists_unique`, `hilleYosida_iff` |
| `LumerPhillips.lean` | `IsDissipative`, `DualitySet`, `isDissipative_iff_exists_dual` (Hahn–Banach duality characterization); `IsMDissipative`, `isClosedOperator_of_isDissipative_surjective`, `surjective_resolventMap_of_exists` (Neumann-series range invariance), `isMDissipative_iff_exists_surjective`; `lumerPhillips_exists_unique`, `lumerPhillips_iff`, `lumerPhillips_iff'`, `lumerPhillips_iff_mDissipative`; Hilbert-space specialization `isDissipative_iff_inner_re_nonpos`, `lumerPhillips_hilbert_iff` |

## References

- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Applied Mathematical Sciences 44, Springer (1983), Chapter 1, §§1.2–1.4 (Theorems 1.2.4, 1.2.6, 1.3.1, 1.4.2, 1.4.3).
- K.-J. Engel & R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate Texts in Mathematics 194, Springer (2000), Chapter II, §§1, 3.5, 3.15, 3.23.
- L. C. Evans, *Partial Differential Equations* (2nd ed.), Graduate Studies in Mathematics 19, American Mathematical Society (2010), Chapter 7, §7.4.

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`).
