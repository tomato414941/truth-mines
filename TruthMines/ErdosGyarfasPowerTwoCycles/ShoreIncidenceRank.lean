import TruthMines.ErdosGyarfasPowerTwoCycles.SmallShoreRank

/-!
# The dimension inequality for a finite bipartite incidence system

Ordinary branches have one scalar for the whole column. Each incidence at a
high branch has its own scalar. At centres one enforces parity and forces the
exceptional incidences outside the retained triples to vanish.
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open scoped BigOperators

/-- With a nonempty set of high branches there are at most two degrees of
freedom per high branch after discarding one block. The displayed inequality
counts the scalars and the (not necessarily independent) linear conditions. -/
theorem shore_incidence_rank_bound {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {H : SimpleGraph V} (hno : ¬ HasPowerOfTwoCycle H)
    {S T : Finset V} (hout : ∀ v ∈ T, v ∉ S) (hsize : 2 * S.card < n)
    (N Q : ↥T → Finset ↥S) (hQ : ∀ y, (Q y).card ≤ 3)
    (hAdj : ∀ y x, x ∈ N y → H.Adj x.1 y.1)
    (B : Finset ↥S) (hB : B.Nonempty)
    (hOrd : ∀ x ∉ B, 3 ≤ (Finset.univ.filter fun y => x ∈ N y).card) :
    (S.card - B.card) + (∑ x : ↥B, (Finset.univ.filter fun y => x.1 ∈ N y).card) ≤
      T.card + (∑ y : ↥T, ((N y) \ Q y).card) + 2 * (B.card - 1) := by
  classical
  let : Nonempty ↥B := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  let O : Finset ↥S := Finset.univ \ B
  let E := ↥O ⊕ (Σ x : ↥B, {y : ↥T // x.1 ∈ N y})
  let C := ↥T ⊕ (Σ y : ↥T, ↥(N y \ Q y))
  let L (x : ↥S) (y : ↥T) : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    if hy : x ∈ N y then
      if hx : x ∈ B then LinearMap.proj (Sum.inr ⟨⟨x, hx⟩, ⟨y, hy⟩⟩)
      else LinearMap.proj (Sum.inl ⟨x, by simp [O, hx]⟩)
    else 0
  let M : (E → ZMod 2) →ₗ[ZMod 2] (C → ZMod 2) :=
    LinearMap.pi (Sum.elim (fun y => ∑ x ∈ N y, L x y) (fun e => L e.2.1 e.1))
  have hbit : ∀ x : ZMod 2, x = if x = 1 then 1 else 0 := by decide
  have hq := binary_domain_card_le_equations_add_twice_blocks
    (I := fun _ : ↥B => ↥T) M (fun x y => L x.1 y) (by
      intro v hv hnz
      let P (y : ↥T) := (N y).filter fun x => L x y v = 1
      have hMv := LinearMap.mem_ker.mp hv
      have hPQ (y : ↥T) : P y ⊆ Q y := by
        intro x hx
        by_contra hnot
        have hx' := Finset.mem_filter.mp hx
        let e : ↥(N y \ Q y) := ⟨x, Finset.mem_sdiff.mpr ⟨hx'.1, hnot⟩⟩
        have he : L x y v = 0 := by
          simpa [M, e] using congrFun hMv (Sum.inr ⟨y, e⟩)
        exact (by decide : (1 : ZMod 2) ≠ 0) (hx'.2.symm.trans he)
      have hrow (y : ↥T) : (P y).card = 0 ∨ (P y).card = 2 := by
        have hbound := (Finset.card_le_card (hPQ y)).trans (hQ y)
        have hz : (∑ x ∈ N y, L x y v) = 0 := by
          simpa [M] using congrFun hMv (Sum.inl y)
        have hc : ((P y).card : ZMod 2) = ∑ x ∈ N y, L x y v := by
          change (((N y).filter fun x => L x y v = 1).card : ZMod 2) = _
          rw [← Finset.sum_boole (R := ZMod 2)]
          exact Finset.sum_congr rfl fun x _ => (hbit (L x y v)).symm
        obtain ⟨k, hk⟩ := ZMod.natCast_eq_zero_iff_even.mp (hc.trans hz)
        omega
      have hPne : ∃ y x, x ∈ P y := by
        by_contra! he
        apply hnz
        funext z
        change v z = 0
        rw [hbit (v z)]
        apply ite_eq_right
        intro hz
        cases z with
        | inl a =>
            have hnot : a.1 ∉ B := (Finset.mem_sdiff.mp a.2).2
            have hd := hOrd a.1 hnot
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega :
              0 < (Finset.univ.filter fun y => a.1 ∈ N y).card)
            have hya : a.1 ∈ N y := (Finset.mem_filter.mp hy).2
            exact he y a.1 (Finset.mem_filter.mpr ⟨hya, by simpa [L, hya, hnot] using hz⟩)
        | inr c =>
            have hya : c.1.1 ∈ N c.2.1 := c.2.2
            exact he c.2.1 c.1.1 (Finset.mem_filter.mpr
              ⟨hya, by simpa [L, hya, c.1.2] using hz⟩)
      obtain ⟨a, b, hab, ha, hb⟩ := paired_incidence_has_two_defects hG hno hout hsize P hrow
        (fun y x hx => hAdj y x (Finset.mem_filter.mp hx).1) hPne
      have hHigh (x : ↥S) (hx : (Finset.univ.filter fun y => x ∈ P y).card = 1 ∨
          (Finset.univ.filter fun y => x ∈ P y).card = 2) : x ∈ B := by
        by_contra hnot
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega :
          0 < (Finset.univ.filter fun y => x ∈ P y).card)
        obtain ⟨hyN, hyL⟩ := Finset.mem_filter.mp ((Finset.mem_filter.mp hy).2)
        let x' : ↥O := ⟨x, by simp [O, hnot]⟩
        have hvx : v (Sum.inl x') = 1 := by simpa [L, hyN, hnot, x'] using hyL
        have he : (Finset.univ.filter fun y => x ∈ P y) =
            (Finset.univ.filter fun y => x ∈ N y) := by
          ext y'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          exact ⟨And.left, fun hz => ⟨hz, by simpa [L, hz, hnot, x'] using hvx⟩⟩
        rw [he] at hx
        have hd := hOrd x hnot
        omega
      have he (x : ↥S) : (Finset.univ.filter fun y => x ∈ P y).card =
          (Finset.univ.filter fun y => L x y v = 1).card := by
        apply congrArg Finset.card
        ext y
        by_cases hy : x ∈ N y
        · simp [P, hy]
        · simp [P, hy, L]
      refine ⟨⟨a, hHigh a ha⟩, ⟨b, hHigh b hb⟩,
        fun hz => hab (congrArg Subtype.val hz), ?_, ?_⟩
      · simpa only [← he] using ha
      · simpa only [← he] using hb)
  have hO : O.card = S.card - B.card := by
    change (Finset.univ \ B).card = S.card - B.card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_coe]
  simpa only [E, C, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe,
    Fintype.card_subtype, Finset.filter_univ_mem, hO] using hq

end TruthMines.ErdosGyarfasPowerTwoCycles
