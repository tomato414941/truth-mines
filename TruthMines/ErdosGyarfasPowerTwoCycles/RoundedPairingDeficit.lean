import TruthMines.ErdosGyarfasPowerTwoCycles.SubcubicShoreBasics
import TruthMines.ErdosGyarfasPowerTwoCycles.BinaryIncidenceCompression

/-! Rounding incidence rows accounts exactly for the degree deficit of
the compressed graph. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

private theorem sum_incidence_valence_eq_rows {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (P : B → Finset A) :
    (∑ x, incidenceValence P x) = ∑ y, (P y).card := by
  classical
  unfold incidenceValence
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.card_filter, Finset.filter_univ_mem]

private theorem round_rows_to_pairs {A B : Type*} [DecidableEq A] (P : B → Finset A)
    (hP : ∀ y, (P y).card ≤ 3) :
    ∃ R : B → Finset A, (∀ y, R y ⊆ P y) ∧
      (∀ y, (R y).card = 0 ∨ (R y).card = 2) ∧
      ∀ y, (R y).card + (if ¬ Even (P y).card then 1 else 0) = (P y).card := by
  classical
  have h (y : B) : ∃ Q ⊆ P y, (Q.card = 0 ∨ Q.card = 2) ∧
      Q.card + (if ¬ Even (P y).card then 1 else 0) = (P y).card := by
    have hp := hP y
    by_cases he : Even (P y).card
    · obtain ⟨k, hk⟩ := he
      refine ⟨P y, Finset.Subset.refl _, by omega, ?_⟩
      simp [show Even (P y).card from ⟨k, hk⟩]
    · have hn : 0 < (P y).card := by
        by_contra! hlt
        exact he ⟨0, by omega⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hn
      refine ⟨(P y).erase x, Finset.erase_subset _ _, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hx]
        rw [Nat.even_iff] at he
        omega
      · rw [Finset.card_erase_of_mem hx, ite_eq_left he]
        omega
  choose R hSub hRow hExact using h
  exact ⟨R, hSub, hRow, hExact⟩

/-- When each selected branch starts with at most three incidences, pair
rounding costs exactly one unit of deficit for every odd row and no
deficit at an even row. -/
theorem exists_subcubic_rounded_pairing {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (hNo : ¬ HasPowerOfTwoCycle H) {S T : Finset V} (hDis : ∀ y ∈ T, y ∉ S)
    (P : ↥T → Finset ↥S) (hP : ∀ y, (P y).card ≤ 3)
    (hAdj : ∀ y x, x ∈ P y → H.Adj x.1 y.1) (hVal : ∀ x, incidenceValence P x ≤ 3) :
    ∃ (K : SimpleGraph ↥S) (_ : DecidableRel K.Adj),
      ¬ HasPowerOfTwoCycle K ∧ (∀ x, K.degree x ≤ 3) ∧
      subcubicDeficit K = (∑ x, (3 - incidenceValence P x)) +
        (Finset.univ.filter fun y => ¬ Even (P y).card).card ∧
      3 * S.card ≤ 2 * T.card + subcubicDeficit K := by
  classical
  obtain ⟨R, hRP, hR, hRC⟩ := round_rows_to_pairs P hP
  obtain ⟨K, iK, hNoK, hK, -⟩ := exists_graph_of_optional_pairing_centres H hDis R hR
    (fun y x hx => hAdj y x (hRP y hx)) hNo
  let _ : DecidableRel K.Adj := iK
  have hDeg (x : ↥S) : K.degree x = incidenceValence R x := hK x
  have hCap (x : ↥S) : K.degree x ≤ 3 := by
    rw [hDeg]
    have hsub : (Finset.univ.filter fun y => x ∈ R y) ⊆ Finset.univ.filter (fun y => x ∈ P y) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRP y (Finset.mem_filter.mp hy).2⟩
    exact (Finset.card_le_card hsub).trans (hVal x)
  have hDegSum : (∑ x, K.degree x) = ∑ y, (R y).card := by
    simp_rw [hDeg]
    exact sum_incidence_valence_eq_rows R
  have hCounts : (∑ y, (R y).card) +
        (Finset.univ.filter fun y => ¬ Even (P y).card).card = ∑ x, incidenceValence P x := by
    rw [sum_incidence_valence_eq_rows, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => hRC y)
  have hEqP : (∑ x, incidenceValence P x) + (∑ x, (3 - incidenceValence P x)) =
      3 * S.card := by
    rw [← Finset.sum_add_distrib]
    have h (x : ↥S) : incidenceValence P x + (3 - incidenceValence P x) = 3 := by
      have hh := hVal x
      omega
    simp [h, Nat.mul_comm]
  have hEqK : (∑ x, K.degree x) + subcubicDeficit K = 3 * S.card := by
    rw [subcubicDeficit, ← Finset.sum_add_distrib]
    have h (x : ↥S) : K.degree x + (3 - K.degree x) = 3 := by
      have hh := hCap x
      omega
    simp [h, Nat.mul_comm]
  have hBound : (∑ y, (R y).card) ≤ 2 * T.card := by
    have hR' (y : ↥T) : (R y).card ≤ 2 := by rcases hR y with he | he <;> omega
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset ↥T)) (fun y _ => hR' y)
    simpa [Nat.mul_comm] using h
  exact ⟨K, iK, hNoK, hCap, by omega, by omega⟩

/-- Below half the unrestricted minimum order, a nonempty subcubic graph
with at most two units of deficit and no dyadic cycle must have exactly
two vertices of degree two, with every other vertex of degree three. -/
theorem small_subcubic_deficit_two_is_exact {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {W : Type*} [Fintype W] [Nonempty W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hcard : 2 * Fintype.card W < n) (hNo : ¬ HasPowerOfTwoCycle K)
    (hSub : ∀ v, K.degree v ≤ 3) (hDef : subcubicDeficit K ≤ 2) :
    ∃ a b, a ≠ b ∧ K.degree a = 2 ∧ K.degree b = 2 ∧
      ∀ v, v ≠ a → v ≠ b → K.degree v = 3 := by
  classical
  have hLow (v : W) : 2 ≤ K.degree v := by
    have hbound := Finset.single_le_sum (f := fun z => 3 - K.degree z)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    change _ ≤ subcubicDeficit K at hbound
    by_cases h : K.degree v = 0
    · omega
    by_contra! hi
    have hOther (z : W) (hz : z ≠ v) : 3 ≤ K.degree z := by
      have hd : ({v, z} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => 3 - K.degree w) hd
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert (by simp [hz.symm]), Finset.sum_singleton] at hh
      change _ ≤ subcubicDeficit K at hh
      omega
    exact minimal_counterexample_no_small_one_defect_positive hG hcard v
      (by omega) hOther hNo
  let D : Finset W := Finset.univ.filter fun v => K.degree v = 2
  have hDc : subcubicDeficit K = D.card :=
    subcubic_deficit_on_set_eq_degree_two_count K Finset.univ (fun v _ => hLow v) (fun v _ => hSub v)
  have hDlow : 1 < D.card := by
    by_contra! hsmall
    by_cases hn : D.Nonempty
    · let x := hn.choose
      have hx : K.degree x = 2 := (Finset.mem_filter.mp hn.choose_spec).2
      have hOther (z : W) (hz : z ≠ x) : 3 ≤ K.degree z := by
        have hz₂ : K.degree z ≠ 2 := fun h =>
          hz (Finset.card_le_one.mp hsmall z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            x hn.choose_spec)
        have hh := hLow z
        omega
      exact minimal_counterexample_no_small_one_defect hG hcard x (by rw [hx]) hOther hNo
    · obtain ⟨x⟩ := (inferInstance : Nonempty W)
      have hAll (z : W) : 3 ≤ K.degree z := by
        have hz : K.degree z ≠ 2 := fun h => hn ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        have hh := hLow z
        omega
      exact minimal_counterexample_no_small_one_defect hG hcard x (hLow x) (fun z _ => hAll z) hNo
  obtain ⟨a, b, hab, hD⟩ := Finset.card_eq_two.mp (by omega : D.card = 2)
  have ha : a ∈ D := by simp [hD]
  have hb : b ∈ D := by simp [hD]
  refine ⟨a, b, hab, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, ?_⟩
  intro v hna hnb
  have hn : K.degree v ≠ 2 := fun h => by
    have hm : v ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [hD, hna, hnb] at hm
  have hL := hLow v
  have hU := hSub v
  omega


/-- Any nonempty binary incidence selection with at most two total units
of loss, from deficient selected branches and odd rows, produces a
two-defect graph bounded by the row count. -/
theorem exists_two_defect_graph_of_parity_selection {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {H : SimpleGraph V} (hNo : ¬ HasPowerOfTwoCycle H)
    {X T : Finset V} (hOut : ∀ y ∈ T, y ∉ X) (hOrder : 4 * T.card + 4 < 3 * n)
    (N : ↥T → Finset ↥X) (hRow : ∀ y, (N y).card ≤ 3)
    (hAdj : ∀ y x, x ∈ N y → H.Adj x.1 y.1) (hVal : ∀ x, incidenceValence N x ≤ 3)
    (s : ↥X → ZMod 2) (hNonzero : s ≠ 0)
    (hBudget : (∑ x ∈ Finset.univ.filter (fun x => s x = 1), (3 - incidenceValence N x)) +
      (Finset.univ.filter fun y => incidenceRows N s y ≠ 0).card ≤ 2) :
    ∃ (S : Finset V) (J : SimpleGraph ↥S) (_ : DecidableRel J.Adj),
      3 * S.card ≤ 2 * T.card + 2 ∧ ¬ HasPowerOfTwoCycle J ∧
      ∃ a b, a ≠ b ∧ J.degree a = 2 ∧ J.degree b = 2 ∧
        ∀ v, v ≠ a → v ≠ b → J.degree v = 3 := by
  classical
  let U : Finset ↥X := Finset.univ.filter fun x => s x = 1
  let S := U.map (Function.Embedding.subtype fun x => x ∈ X)
  have hSX : S ⊆ X := by
    intro x hx
    obtain ⟨z, _, he⟩ := Finset.mem_map.mp hx
    exact he ▸ z.2
  let e (x : ↥S) : ↥X := ⟨x.1, hSX x.2⟩
  have hU (x : ↥S) : e x ∈ U := by
    obtain ⟨z, hz, he⟩ := Finset.mem_map.mp x.2
    have he' : z = e x := Subtype.ext he
    exact he' ▸ hz
  have hS (x : ↥S) : s (e x) = 1 := (Finset.mem_filter.mp (hU x)).2
  have hBit : ∀ b : ZMod 2, b = if b = 1 then 1 else 0 := by decide
  let _: Nonempty ↥S := by
    by_contra hne
    apply hNonzero
    funext x
    change s x = 0
    rw [hBit (s x)]
    apply ite_eq_right
    intro hx
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    exact hne ⟨⟨x.1, Finset.mem_map.mpr ⟨x, hxU, rfl⟩⟩⟩
  let eU : ↥S ≃ ↥U :=
    { toFun := fun x => ⟨e x, hU x⟩
      invFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  let P (y : ↥T) : Finset ↥S := Finset.univ.filter fun x => e x ∈ N y
  have hRows (y : ↥T) : (P y).card = ((N y).filter fun x => s x = 1).card := by
    refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_)
      (fun x z _ _ h => Subtype.ext (congrArg (fun t : ↥X => t.1) h)) (fun x hx => ?_)
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, hS x⟩
    · obtain ⟨hy, hz⟩ := Finset.mem_filter.mp hx
      let a : ↥U := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
      let z := eU.symm a
      have he : e z = x := congrArg Subtype.val (eU.apply_symm_apply a)
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hy⟩, he⟩
  have hValP (x : ↥S) : incidenceValence P x = incidenceValence N (e x) := by
    unfold incidenceValence
    simp [P]
  have hEven (y : ↥T) : Even (P y).card ↔ incidenceRows N s y = 0 := by
    rw [← ZMod.natCast_eq_zero_iff_even, hRows, ← Finset.sum_boole (R := ZMod 2)]
    change (∑ x ∈ N y, if s x = 1 then (1 : ZMod 2) else 0) = 0 ↔ (∑ x ∈ N y, s x) = 0
    simp_rw [← hBit]
  have hB : (∑ x : ↥S, (3 - incidenceValence P x)) +
      (Finset.univ.filter fun y => ¬ Even (P y).card).card ≤ 2 := by
    simp_rw [hEven, hValP]
    have hRe : (∑ x : ↥S, (3 - incidenceValence N (e x))) =
        ∑ x ∈ U, (3 - incidenceValence N x) := by
      rw [← Finset.sum_attach U (fun x => 3 - incidenceValence N x)]
      exact Fintype.sum_equiv eU _ _ (fun _ => rfl)
    simpa only [hRe] using hBudget
  obtain ⟨J, iJ, hNoJ, hSub, hDef, hSize⟩ := exists_subcubic_rounded_pairing H hNo
    (fun y hy hx => hOut y hy (hSX hx)) P
    (fun y => by rw [hRows]; exact (Finset.card_filter_le _ _).trans (hRow y))
    (fun y x hx => hAdj y (e x) (Finset.mem_filter.mp hx).2)
    (fun x => by rw [hValP]; exact hVal (e x))
  let _ : DecidableRel J.Adj := iJ
  have hExact := small_subcubic_deficit_two_is_exact hG (by
    rw [Fintype.card_coe]
    omega) hNoJ hSub (by omega)
  exact ⟨S, J, iJ, by omega, hNoJ, hExact⟩

end TruthMines.ErdosGyarfasPowerTwoCycles
