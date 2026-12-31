# Dynamic Lie Derivative, Commuting Flows, and Simultaneous Rectification

Pure-MIT, unconditional Lean 4 formalization of the dynamic theory of Lie brackets and commuting
flows on real Banach spaces and boundaryless smooth manifolds, following J. M. Lee,
*Introduction to Smooth Manifolds* (2nd ed., GTM 218, Springer, 2013, Chapter 9: Theorem 9.42,
Proposition 9.43, Theorem 9.44, and Theorem 9.46)
(`namespace TruthMines.Core.Geometry.CommutingFlows`).

## Scope and Relationship to Mathlib and `TruthMines/Core/`

Mathlib v4.35.0 provides vector-field pullbacks and Lie brackets on Banach spaces and smooth
manifolds (`VectorField.pullback`, `VectorField.lieBracket`, `VectorField.mpullback`,
`VectorField.mlieBracket`), symmetry of second Fréchet derivatives (`ContDiffAt.isSymmSndFDerivAt`),
integral curves and uniqueness (`IsIntegralCurve`, `IsIntegralCurveOn`, `IsIntegralCurveAt`), and
open partial homeomorphisms (`OpenPartialHomeomorph`). Existing pure-MIT `TruthMines/Core/`
modules provide local autonomous smooth flows (`TruthMines.Core.Analysis.ODE.SmoothFlow`,
`exists_autonomous_smooth_flow`), the `k = 1` local flowbox theorem
(`TruthMines.Core.Analysis.ODE.Flowbox`, `exists_flowbox`), and the smooth inverse function
theorem wrapper (`TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar.smoothInverseOn`).

This package reuses all of those definitions and theorems directly with zero custom public
structures or duplicated ODE/manifold primitives, and supplies the missing Chapter 9 dynamic Lie
bracket and multi-flow layer:

- **Dynamic Lie derivative along smooth flows** (`FlowLieDerivative.lean`): spatial variational
  equation for `D_x φ_t`, time derivative of continuous linear endomorphism inverses
  (`hasDerivAt_clm_inverse`), Banach-space flow-pullback ODE
  `d/dt ((φ_t)^* W)(x) = ((φ_t)^* [V, W])(x)` (`hasDerivAt_pullback_flow`,
  `hasDerivAt_pullback_flow_zero`, `deriv_pullback_flow_zero`), and the boundaryless smooth
  manifold versions (`hasDerivAt_mpullback_flow_zero`, `deriv_mpullback_flow_zero`,
  `hasDerivAt_mpullback_flow`).
- **Flow-invariant vector fields and commuting flows** (`CommutingFlows.lean`): equivalence between
  `[V, W] = 0` and flow invariance (`flow_invariant_iff_lieBracket_eq_zero`,
  `globalFlow_invariant_iff_mlieBracket_eq_zero`, `localFlow_invariant_iff_mlieBracket_eq_zero`),
  automatic `C^∞` smoothness and group law of global flows of smooth vector fields on manifolds
  (`globalFlow_add`, `contMDiff_globalFlow`), and equivalence between vanishing Lie bracket and
  commuting local/global flows on both Banach spaces and smooth manifolds
  (`commuting_localFlows_iff_lieBracket_eq_zero`, `exists_commuting_box_of_lieBracket_eq_zero`,
  `commuting_globalFlows_iff_mlieBracket_eq_zero`,
  `commuting_localFlows_manifold_iff_mlieBracket_eq_zero`).
- **Simultaneous local rectification** (`SimultaneousRectification.lean`): direct generalization of
  the `k = 1` flowbox theorem to arbitrary `k : ℕ` pairwise commuting smooth vector fields that are
  linearly independent at `x₀`, constructing a local `C^∞` coordinate diffeomorphism straightening
  every `V_i` simultaneously to the constant `i`-th coordinate field on Banach spaces
  (`exists_simultaneous_rectification`), finite-dimensional spaces
  (`exists_simultaneous_rectification_of_finrank`, `exists_simultaneous_rectification_fin`), and
  boundaryless smooth Banach manifolds (`exists_simultaneous_rectification_manifold`).

## Modules and Main Theorems

| Module | Headline Theorems | Reference |
|---|---|---|
| `FlowLieDerivative.lean` | `hasDerivAt_clm_inverse`, `hasDerivAt_fderiv_flow_space`, `hasDerivAt_fderiv_flow_space_inverse`, `hasDerivAt_pullback_flow`, `hasDerivAt_pullback_flow_inv`, `hasDerivAt_pullback_flow_zero`, `deriv_pullback_flow_zero`, `hasDerivAt_mpullback_flow_zero`, `deriv_mpullback_flow_zero`, `hasDerivAt_mpullback_flow` | Lee GTM 218, Ch. 9, Thm. 9.42 |
| `CommutingFlows.lean` | `flow_invariant_iff_lieBracket_eq_zero`, `commuting_localFlows_of_lieBracket_eq_zero`, `exists_commuting_box_of_lieBracket_eq_zero`, `commuting_localFlows_iff_lieBracket_eq_zero`, `globalFlow_add`, `contMDiff_globalFlow`, `globalFlow_invariant_iff_mlieBracket_eq_zero`, `localFlow_invariant_iff_mlieBracket_eq_zero`, `commuting_globalFlows_iff_mlieBracket_eq_zero`, `commuting_localFlows_manifold_iff_mlieBracket_eq_zero` | Lee GTM 218, Ch. 9, Prop. 9.43 & Thm. 9.44 |
| `SimultaneousRectification.lean` | `exists_simultaneous_rectification`, `exists_simultaneous_rectification_of_finrank`, `exists_simultaneous_rectification_fin`, `exists_simultaneous_rectification_manifold` | Lee GTM 218, Ch. 9, Thm. 9.46 |

## References

- J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Graduate Texts in Mathematics 218,
  Springer (2013), Chapter 9: Theorem 9.42, Proposition 9.43, Theorem 9.44, and Theorem 9.46.
