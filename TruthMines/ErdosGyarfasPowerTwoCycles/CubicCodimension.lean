import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TruthMines.ErdosGyarfasPowerTwoCycles.BinaryIncidenceCompression

/-! A binary subspace containing an odd column but no unit has codimension
at least two. This handles the all-cubic columns in the small-shore argument. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open scoped BigOperators

/-- Avoiding all the row units forces the unique possible hyperplane to
be the even subspace. A three-entry column rules it out. -/
theorem binary_card_add_two_le_of_three_entry_column {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (M : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2))
    (hM : Function.Injective M) (P : Finset B) (hP : P.card = 3)
    (hcol : (∑ b ∈ P, Pi.single b (1 : ZMod 2)) ∈ M.range)
    (hunit : ∀ b, Pi.single b (1 : ZMod 2) ∉ M.range) :
    Fintype.card A + 2 ≤ Fintype.card B := by
  classical
  let U := M.range
  have hU : Module.finrank (ZMod 2) U = Fintype.card A := by
    rw [LinearMap.finrank_range_of_inj hM, Module.finrank_pi]
  have hsum := U.finrank_quotient_add_finrank
  rw [hU, Module.finrank_pi] at hsum
  by_contra! hlt
  have hpos : 0 < Module.finrank (ZMod 2) ((B → ZMod 2) ⧸ U) := by
    by_contra! hz
    have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hU, Module.finrank_pi]; omega)
    obtain ⟨b, _⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    apply hunit b
    change Pi.single b 1 ∈ U
    rw [htop]
    exact Submodule.mem_top
  have hQ : Module.finrank (ZMod 2) ((B → ZMod 2) ⧸ U) = 1 := by omega
  let E : ((B → ZMod 2) ⧸ U) ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using hQ)
  let L := E.toLinearMap.comp U.mkQ
  have hL : L.ker = U := by
    ext x
    change E (U.mkQ x) = 0 ↔ x ∈ U
    rw [← E.map_zero, E.injective.eq_iff, ← LinearMap.mem_ker, U.ker_mkQ]
  have hL' (b : B) : L (Pi.single b 1) = 1 := by
    have hb : L (Pi.single b 1) ≠ 0 := by
      intro ht
      apply hunit b
      change Pi.single b 1 ∈ U
      rw [← hL]
      exact LinearMap.mem_ker.mpr ht
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hb
  have hz : L (∑ b ∈ P, Pi.single b 1) = 0 :=
    LinearMap.mem_ker.mp (hL.symm ▸ hcol)
  rw [map_sum] at hz
  simp only [hL', Finset.sum_const, nsmul_eq_mul, mul_one, hP] at hz
  exact (by decide : (3 : ZMod 2) ≠ 0) hz

/-- A small nonempty set of cubic columns cannot have only one more row
than columns when each row has valence at most three. -/
theorem counterexample_cubic_incidence_add_two_le_rows_of_order {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {H : SimpleGraph V} (hno : ¬ HasPowerOfTwoCycle H)
    {S T : Finset V} (hout : ∀ v ∈ T, v ∉ S) (hsize : 2 * S.card < n ∨ 4 * T.card + 2 < 3 * n)
    (N : ↥T → Finset ↥S) (hN : ∀ y, (N y).card ≤ 3)
    (hAdj : ∀ y x, x ∈ N y → H.Adj x.1 y.1) (hs : S.Nonempty)
    (hval : ∀ x, incidenceValence N x = 3) : S.card + 2 ≤ T.card := by
  classical
  obtain ⟨hinj, hunit⟩ := counterexample_incidence_injective_and_omits_units_of_order
    hG hno hout hsize N hN hAdj (fun x => (hval x).ge)
  let x : ↥S := ⟨hs.choose, hs.choose_spec⟩
  let P := Finset.univ.filter (fun y => x ∈ N y)
  have hp : P.card = 3 := hval x
  have hm : (∑ b ∈ P, Pi.single b (1 : ZMod 2)) ∈ (incidenceRows N).range := by
    exact ⟨Pi.single x 1, incidenceRows_of_single N x⟩
  simpa only [Fintype.card_coe] using
    binary_card_add_two_le_of_three_entry_column (incidenceRows N) hinj P hp hm hunit

/-- The direct branch-cardinality special case. -/
theorem counterexample_cubic_incidence_add_two_le_rows {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {H : SimpleGraph V} (hno : ¬ HasPowerOfTwoCycle H)
    {S T : Finset V} (hout : ∀ v ∈ T, v ∉ S) (hsize : 2 * S.card < n)
    (N : ↥T → Finset ↥S) (hN : ∀ y, (N y).card ≤ 3)
    (hAdj : ∀ y x, x ∈ N y → H.Adj x.1 y.1) (hs : S.Nonempty)
    (hval : ∀ x, incidenceValence N x = 3) : S.card + 2 ≤ T.card :=
  counterexample_cubic_incidence_add_two_le_rows_of_order hG hno hout (Or.inl hsize)
    N hN hAdj hs hval

end TruthMines.ErdosGyarfasPowerTwoCycles
