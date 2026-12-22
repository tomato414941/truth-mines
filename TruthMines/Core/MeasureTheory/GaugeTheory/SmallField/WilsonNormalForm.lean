/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNExponential
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.FourFactorBCH

/-!
# Small-field normal form of the Wilson action on the periodic four-torus

All holonomies and action values are those of the existing
`Lattice4DWilson` module. The tangent coordinates are traceless
Hermitian link matrices and the plaquette orientation is fixed by
`plaquetteHolonomy`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator BigOperators Matrix

variable {N : ℕ} {L : Fin 4 → ℕ}

/-- Exponentiate a traceless Hermitian link field into the native
finite-volume Wilson configuration. -/
noncomputable def exponentialGaugeConfig (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ e, (B e).IsHermitian) (htr : ∀ e, (B e).trace = 0) (t : ℝ) : GaugeConfig N L :=
  fun e => sunExp (B e) (hB e) (htr e) t

/-- The four skew Lie-algebra directions in the order of the actual
Wilson plaquette product. The last two links are traversed backwards. -/
noncomputable def plaquetteSkewGenerators (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette4D L) : Fin 4 → Matrix (Fin N) (Fin N) ℂ :=
  ![Complex.I • B (p.1.1, p.1.2.1),
    Complex.I • B (shiftSite p.1.1 p.1.2.1, p.1.2.2),
    -(Complex.I • B (shiftSite p.1.1 p.1.2.2, p.1.2.1)),
    -(Complex.I • B (p.1.1, p.1.2.2))]

/-- The linear plaquette curvature, the skew form of the oriented lattice
coboundary of the link increments. -/
noncomputable def plaquetteLinearCurvature (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette4D L) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j : Fin 4, plaquetteSkewGenerators B p j

/-- The second-order non-Abelian correction to plaquette curvature. -/
noncomputable def plaquetteBCHCorrection (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette4D L) : Matrix (Fin N) (Fin N) ℂ :=
  let A := plaquetteSkewGenerators B p
  commutatorQuadraticFour (A 0) (A 1) (A 2) (A 3)

/-- Sum of the local operator norms on a plaquette boundary. -/
noncomputable def plaquetteExpBudget (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette4D L) : ℝ :=
  ∑ j : Fin 4, ‖plaquetteSkewGenerators B p j‖

/-- Full target of the small-field Wilson normal form. This is a
specification, not a proof declaration: it keeps the logarithmic
curvature and action comparison in one interface for the Gaussian
integral. The logarithm is the standard complex functional calculus. -/
def WilsonSmallFieldNormalForm [∀ μ, NeZero (L μ)] (B : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ e, (B e).IsHermitian) (htr : ∀ e, (B e).trace = 0) (t β : ℝ) : Prop :=
  let U := exponentialGaugeConfig B hB htr t
  (∀ p : Plaquette4D L, |t| * plaquetteExpBudget B p ≤ 1 / 2 →
    let u := (plaquetteHolonomy U p).1
    let W := cfc Complex.log u
    NormedSpace.exp W = u ∧ Wᴴ = -W ∧ W.trace = 0 ∧
      ‖W - t • plaquetteLinearCurvature B p - t ^ 2 • plaquetteBCHCorrection B p‖ ≤
        3 * (|t| * plaquetteExpBudget B p) ^ 3) ∧
  |wilsonAction β U - β * t ^ 2 / (2 * (N : ℝ)) *
        ∑ p : Plaquette4D L, TruthMines.Core.hsNormSq (plaquetteLinearCurvature B p)| ≤
    |β| * |t| ^ 3 * ∑ p : Plaquette4D L, (plaquetteExpBudget B p) ^ 3

end TruthMines.Core.MeasureTheory.GaugeTheory
