-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Retain only the rational Jacobian bound and use the shared field cost.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Transfer.NegligibleFieldCost
public import TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import TruthMines.Core.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import TruthMines.Core.NumberTheory.Vojta.Geometry.Ultrafield.Basic

/-! # Jacobian inequality for rational function fields -/

@[expose] public section
noncomputable section
open TruthMines.Core.NumberTheory.Vojta.Geometry Filter Module TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded

def RationalJacobianBound : Prop :=
  ∀ {ι K : Type} {F : ι → Type} [Field K] [CharZero K] [Countable K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost u H F)
    (φ : K →+* Ultrafield u F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I] (x : I → K)
    (_ : AlgebraicIndependent ℚ x) (_ : IntermediateField.adjoin ℚ (Set.range x) = ⊤)
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (F i) → A,
    (∑ᶠ v : Place (F i), v.weight *
      (Real.log (v.abv ((φ (J (sel v))).rep i)) -
        ArithmeticJacobian.penalty v (fun j => (φ (f (sel v) j)).rep i))) ≤
      ε * H i

end TruthMines.Core.NumberTheory.Vojta.Unbounded
