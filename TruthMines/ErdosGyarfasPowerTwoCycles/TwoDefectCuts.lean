import TruthMines.ErdosGyarfasPowerTwoCycles.TwoDefectCover

/-! A minimum compact two-defect witness has constrained edge cuts. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

/-- Order comparison with all finite dyadic-free graphs that are cubic
except at two distinct degree-two vertices. -/
def IsOrderMinimumTwoDefect {V : Type u} [Fintype V] : Prop :=
  ∀ (W : Type u) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj],
    ¬ HasPowerOfTwoCycle J →
    (∃ a b, a ≠ b ∧ J.degree a = 2 ∧ J.degree b = 2 ∧
      ∀ v, v ≠ a → v ≠ b → J.degree v = 3) →
    Fintype.card V ≤ Fintype.card W

/-- The induced shore's degree deficit is its original deficit plus its
number of edges to the complementary shore. -/
theorem subcubic_deficit_after_cut {V : Type u} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (hSub : ∀ v, K.degree v ≤ 3)
    (D : Finset V) :
    subcubicDeficit (K.induce ((Finset.univ \ D : Finset V) : Set V)) =
      (∑ v ∈ (Finset.univ \ D : Finset V), (3 - K.degree v)) +
        ∑ v ∈ D, degIn K (Finset.univ \ D) v := by
  let S : Finset V := Finset.univ \ D
  have hpart : S ∪ D = Finset.univ := by
    ext v
    by_cases h : v ∈ D <;> simp [S, h]
  have hDis : Disjoint S D := Finset.sdiff_disjoint
  have hsum : (∑ v ∈ S, (3 - K.degree v)) + (∑ v ∈ D, (3 - K.degree v)) =
      subcubicDeficit K := by
    rw [← Finset.sum_union hDis, hpart, subcubicDeficit]
  have he := deficit_induce_complement_add_removed K hSub D
  change subcubicDeficit (K.induce (S : Set V)) + (∑ v ∈ D, (3 - K.degree v)) =
    subcubicDeficit K + (∑ v ∈ D, degIn K S v) at he
  change subcubicDeficit (K.induce (S : Set V)) =
    (∑ v ∈ S, (3 - K.degree v)) + (∑ v ∈ D, degIn K S v)
  omega

/-- Each nonempty proper shore of a minimum compact two-defect graph
has at least three combined cut edges and intrinsic degree deficits. -/
theorem order_minimum_two_defect_shore_gap {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] (hMin : IsOrderMinimumTwoDefect (V := V))
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hOrder : 2 * Fintype.card V < n) (hNo : ¬ HasPowerOfTwoCycle K)
    (hSub : ∀ v, K.degree v ≤ 3)
    (D : Finset V) (hD : D.Nonempty) (hS : (Finset.univ \ D : Finset V).Nonempty) :
    3 ≤ (∑ v ∈ (Finset.univ \ D : Finset V), (3 - K.degree v)) +
        ∑ v ∈ D, degIn K (Finset.univ \ D) v := by
  classical
  let S : Finset V := Finset.univ \ D
  let J := K.induce (S : Set V)
  have hSize : Fintype.card ↥(S : Set V) < Fintype.card V := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun he => (Finset.mem_sdiff.mp
        (he.symm ▸ Finset.mem_univ hD.choose : hD.choose ∈ S)).2 hD.choose_spec⟩)
  let _ : Nonempty ↥(S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hSubJ (v : ↥(S : Set V)) : J.degree v ≤ 3 := by
    have he := degree_induce_complement_add_inside K D v
    change J.degree v + _ = _ at he
    have hh := hSub v.1
    omega
  by_contra! hbad
  have hDJ : subcubicDeficit J ≤ 2 := by
    change subcubicDeficit (K.induce ((Finset.univ \ D : Finset V) : Set V)) ≤ 2
    rw [subcubic_deficit_after_cut K hSub D]
    omega
  have hNoJ : ¬ HasPowerOfTwoCycle J := no_powerOfTwoCycle_induce hNo
  exact (Nat.not_le.mpr hSize)
    (hMin _ J hNoJ (small_subcubic_deficit_two_is_exact hG (by omega) hNoJ hSubJ hDJ))

/-- For every nontrivial bipartition, at least two edges join the shores.
If exactly two do, each shore contains exactly one original degree defect. -/
theorem order_minimum_two_defect_cut_gap {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] (hMin : IsOrderMinimumTwoDefect (V := V))
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hOrder : 2 * Fintype.card V < n) (hNo : ¬ HasPowerOfTwoCycle K)
    (hSub : ∀ v, K.degree v ≤ 3) (hDef : subcubicDeficit K = 2)
    (D : Finset V) (hD : D.Nonempty) (hS : (Finset.univ \ D : Finset V).Nonempty) :
    2 ≤ (∑ v ∈ D, degIn K (Finset.univ \ D) v) ∧
      ((∑ v ∈ D, degIn K (Finset.univ \ D) v) = 2 →
        (∑ v ∈ D, (3 - K.degree v)) = 1 ∧
          (∑ v ∈ (Finset.univ \ D : Finset V), (3 - K.degree v)) = 1) := by
  let S : Finset V := Finset.univ \ D
  have hpart : S ∪ D = Finset.univ := by
    ext v
    by_cases h : v ∈ D <;> simp [S, h]
  have hDis : Disjoint S D := Finset.sdiff_disjoint
  have hsum : (∑ v ∈ S, (3 - K.degree v)) + (∑ v ∈ D, (3 - K.degree v)) = 2 := by
    rw [← Finset.sum_union hDis, hpart, ← subcubicDeficit, hDef]
  have hcompl : Finset.univ \ S = D := by
    ext v
    by_cases h : v ∈ D <;> simp [S, h]
  have hf := order_minimum_two_defect_shore_gap hG hMin K hOrder hNo hSub D hD hS
  have hg := order_minimum_two_defect_shore_gap hG hMin K hOrder hNo hSub S hS (hcompl.symm ▸ hD)
  rw [hcompl] at hg
  have hc : (∑ v ∈ S, degIn K D v) = ∑ v ∈ D, degIn K S v := by
    classical
    simp only [degIn, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : K.Adj v u
    · simp [h, h.symm]
    · have hn : ¬ K.Adj u v := fun hh => h hh.symm
      simp [h, hn]
  rw [hc] at hg
  change 3 ≤ (∑ v ∈ S, (3 - K.degree v)) + (∑ v ∈ D, degIn K S v) at hf
  change 3 ≤ (∑ v ∈ D, (3 - K.degree v)) + (∑ v ∈ D, degIn K S v) at hg
  change 2 ≤ (∑ v ∈ D, degIn K S v) ∧
    ((∑ v ∈ D, degIn K S v) = 2 →
      (∑ v ∈ D, (3 - K.degree v)) = 1 ∧ (∑ v ∈ S, (3 - K.degree v)) = 1)
  exact ⟨by omega, fun he => ⟨by omega, by omega⟩⟩

end TruthMines.ErdosGyarfasPowerTwoCycles
