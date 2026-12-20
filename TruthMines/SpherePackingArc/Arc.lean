module

public import TruthMines.SpherePackingArc.Basic

/-!
# Exponential cancellation on a complex Gaussian arc

The finite-configuration replacement for the lattice-specific step in
Peng and Wu, *Sphere packing and a strict asymptotic bound for the Hermite
constant*, §11. The region includes a compact subarc at sufficiently large
fixed height, with a neighborhood of that subarc.
-/

public section
noncomputable section

namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The unit-circle estimate obtained by pairing Gaussian wave packets. -/
theorem unit_circle (X : ι → E) {m : ℕ} (hd : Module.finrank ℝ E = 2 * m)
    {a b : ℝ} (ha : 0 < a) (hb : 10 * a ≤ b) (hc : a ^ 2 + b ^ 2 = 1) :
    Real.sqrt (2 * (1 - b)) ^ m * ‖theta X (a + b * Complex.I)‖ ≤
      2 * control X m * Fintype.card ι := by
  sorry

/-- Exponential gain over the absolute-value estimate, uniform in the number
of points after normalizing the sum per point and dividing by real control. -/
theorem boundary_arc (X : ι → E) {m : ℕ} (hd : Module.finrank ℝ E = 2 * m)
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 256)
    (hlo : Real.exp (-(7 / 2) / a) ≤ 1 - b) (hhi : 1 - b ≤ a ^ 2 / 2) :
    a ^ m * ‖theta X (a + b * Complex.I)‖ ≤
      2 * control X m * Fintype.card ι * Real.exp (-(m : ℝ) * (1 - b) ^ 2 / 8) := by
  sorry

end SpherePackingArc
