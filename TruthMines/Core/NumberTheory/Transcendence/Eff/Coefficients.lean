-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Adapt the module and namespace hierarchy to the shared arithmetic library.
module

public import TruthMines.Core.NumberTheory.Transcendence.Basic

/-! # Coefficient structures for effective period presentations -/

public section

namespace TruthMines.Core.NumberTheory.Transcendence.Effective

theorem realCharZero : CharZero ℝ := inferInstance

attribute [local instance 2000] realCharZero in
theorem realAlgebraicFieldSubsemiring : SubsemiringClass (IntermediateField ℚ ℝ) ℝ :=
  inferInstance

theorem algebraicFieldSubsemiring : SubsemiringClass (IntermediateField ℚ ℂ) ℂ := inferInstance

end TruthMines.Core.NumberTheory.Transcendence.Effective
