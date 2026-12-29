/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.TransportDual
public import TruthMines.Core.MeasureTheory.OrthogonalHaar
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Shared Euclidean sliced transport

Haar rotations, orthogonal projection onto the unit disk, natural
power-cost charges and their full and sliced Kantorovich dual costs.
The established mathematical namespace is preserved for existing callers.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual
open scoped InnerProductSpace

variable {d : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Disk (d : ℕ) := ↥(closedBall (0 : Space d) 1)

abbrev turn (g : Orth d) := orthToLinearIsometryEquiv g⁻¹
abbrev back (g : Orth d) := orthToLinearIsometryEquiv g

/-- Rotate to fixed coordinates and discard the components in the fiber space. -/
def project (V : Submodule ℝ (Space d)) (g : Orth d) (x : Space d) :=
  Vᗮ.starProjection (back g x)

def orbit [NeZero d] (f : Space d → ℝ) (s : ℝ) :=
  ∫ g, f (√s • turn g (e0 d)) ∂orthHaar d

lemma keep_norm (V : Submodule ℝ (Space d)) (u : Space d) :
    ‖Vᗮ.starProjection u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using (Vᗮ.starProjection.le_of_opNorm_le Vᗮ.starProjection_norm_le u)

lemma project_bound (V : Submodule ℝ (Space d)) (g : Orth d) (x : Space d) :
    ‖project V g x‖ ≤ ‖x‖ :=
  (keep_norm V _).trans_eq ((back g).norm_map _)

def proj (V : Submodule ℝ (Space d)) (g : Orth d) (x : Disk d) : Disk d :=
  ⟨project V g x.val, mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (project_bound V g x.val).trans (by
      simpa only [mem_closedBall, dist_zero_right] using x.property))⟩

def power (p : ℕ) : Charge where
  fee r := r^p
  continuous := by fun_prop
  nonneg _ h := pow_nonneg h _
  bound := 2^p
  le _ h h' := pow_le_pow_left₀ h h' _

section Measures

variable (μ ν : Measure (Disk d))

/-- Full transport cost, in the continuous Kantorovich dual formulation. -/
def full (p : ℕ) := cost μ ν id (power p)

/-- W₁ between the two images on a fixed rotated projection. -/
def projected (V : Submodule ℝ (Space d)) (g : Orth d) := cost μ ν (proj V g) (power 1)

/-- The average uses Haar probability, with no rescaling of the projections. -/
def sliced (V : Submodule ℝ (Space d)) := ∫ g, projected μ ν V g ∂orthHaar d

end Measures

end TruthMines.EvenSlicing
