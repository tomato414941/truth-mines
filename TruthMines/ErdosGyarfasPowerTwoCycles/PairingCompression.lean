import TruthMines.ErdosGyarfasPowerTwoCycles.LeafCompletion

/-! Compress distinct centres with a selected pair of endpoints to graph edges. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

/-- Compress selected pairs at distinct centres to simple edges. Degrees count
retained incidences exactly, and every resulting edge joins the selected pair
at one centre. In particular, a colouring that separates every selected pair
is a proper colouring after compression. -/
theorem exists_graph_of_pairing_centres {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S T : Finset V} (hout : ∀ v ∈ T, v ∉ S)
    (P : ↥T → Finset ↥S) (hP : ∀ y, (P y).card = 2)
    (hAdj : ∀ y x, x ∈ P y → G.Adj x.1 y.1)
    (hG : ¬ HasPowerOfTwoCycle G) :
    ∃ (K : SimpleGraph ↥S) (_ : DecidableRel K.Adj),
      ¬ HasPowerOfTwoCycle K ∧
      (∀ x, K.degree x = (Finset.univ.filter fun y : ↥T => x ∈ P y).card) ∧
      (∀ x z, K.Adj x z → ∃ y, x ∈ P y ∧ z ∈ P y) := by
  classical
  choose l r hne hp using fun y => Finset.card_eq_two.mp (hP y)
  have hl (y) : l y ∈ P y := by simp [hp y]
  have hr (y) : r y ∈ P y := by simp [hp y]
  let e := (Fintype.equivFin ↥T).symm
  let f (i : Fin (Fintype.card ↥T)) : SubdivBlock G S (2 ^ 1) :=
    mkSubdivBlock2 (l (e i)).2 (r (e i)).2 (hout (e i).1 (e i).2)
      (fun h => hne (e i) (Subtype.ext h)) (hAdj _ _ (hl _)) (hAdj _ _ (hr _)).symm
  have hd (i j : Fin (Fintype.card ↥T)) (hij : i ≠ j) :
      List.Disjoint (f i).intern (f j).intern := by
    change List.Disjoint [(e i).1] [(e j).1]
    simp only [List.disjoint_singleton]
    exact fun h => hij (e.injective (Subtype.ext (List.mem_singleton.mp h).symm))
  have hdegree (x : ↥S) :
      (Finset.univ.filter fun i => (f i).left = x.1 ∨ (f i).right = x.1).card =
        (Finset.univ.filter fun y : ↥T => x ∈ P y).card := by
    have he (i : Fin (Fintype.card ↥T)) :
        ((f i).left = x.1 ∨ (f i).right = x.1) ↔ x ∈ P (e i) := by
      rw [hp]
      change ((l (e i)).1 = x.1 ∨ (r (e i)).1 = x.1) ↔ x ∈ {l (e i), r (e i)}
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_congr (Iff.intro (fun h => (Subtype.ext h).symm) (fun h => congrArg Subtype.val h.symm))
        (Iff.intro (fun h => (Subtype.ext h).symm) (fun h => congrArg Subtype.val h.symm))
    refine Finset.card_bij (fun i _ => e i) (fun i hi => ?_)
      (fun _ _ _ _ h => e.injective h) (fun y hy => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (he i).mp hi
    · obtain ⟨i, rfl⟩ := e.surjective y
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (he i).mpr hy
  refine ⟨subdivGraph f, inferInstance, subdivGraph_no_powerOfTwoCycle f hd hG, ?_, ?_⟩
  · intro x
    rw [subdivGraph_degree_eq_incident_paths (by decide : 1 ≤ 1) f hd hG, hdegree]
  · intro x z h
    obtain ⟨i, ha | ha⟩ := h
    · exact ⟨e i, (Subtype.ext ha.1) ▸ hl (e i), (Subtype.ext ha.2) ▸ hr (e i)⟩
    · exact ⟨e i, (Subtype.ext ha.2) ▸ hr (e i), (Subtype.ext ha.1) ▸ hl (e i)⟩


/-- If the selected rows have size zero or two, discard the empty rows before
length-two compression. The compressed degree counts include all original rows. -/
theorem exists_graph_of_optional_pairing_centres {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S T : Finset V} (hout : ∀ v ∈ T, v ∉ S)
    (P : ↥T → Finset ↥S) (hP : ∀ y, (P y).card = 0 ∨ (P y).card = 2)
    (hAdj : ∀ y x, x ∈ P y → G.Adj x.1 y.1)
    (hnoG : ¬ HasPowerOfTwoCycle G) :
    ∃ (K : SimpleGraph ↥S) (_ : DecidableRel K.Adj),
      ¬ HasPowerOfTwoCycle K ∧
      (∀ x, K.degree x = (Finset.univ.filter fun y : ↥T => x ∈ P y).card) ∧
      ∀ x z, K.Adj x z → ∃ y, x ∈ P y ∧ z ∈ P y := by
  classical
  let T₀ : Finset ↥T := Finset.univ.filter fun y => (P y).card = 2
  let T₁ := T₀.map (Function.Embedding.subtype (fun y => y ∈ T))
  have hm (y : ↥T₁) : y.1 ∈ T := by
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp y.2
    exact hz ▸ z.2
  let e (y : ↥T₁) : ↥T := ⟨y.1, hm y⟩
  have he (y : ↥T₁) : e y ∈ T₀ := by
    obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp y.2
    have hez : z = e y := Subtype.ext hzy
    exact hez ▸ hz
  have hcardP (y : ↥T₁) : (P (e y)).card = 2 := (Finset.mem_filter.mp (he y)).2
  obtain ⟨K, ik, hk, hd, hPath⟩ := exists_graph_of_pairing_centres G
    (fun y hy => hout y (hm ⟨y, hy⟩)) (fun y => P (e y)) hcardP
    (fun y => hAdj (e y)) hnoG
  let _ : DecidableRel K.Adj := ik
  have hdegree (v : ↥S) :
      K.degree v = (Finset.univ.filter fun y : ↥T => v ∈ P y).card := by
    rw [hd]
    refine Finset.card_bij (fun y _ => e y) (fun _ h => ?_)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun u : ↥T => u.1) h)) (fun y hy => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hpy : y ∈ T₀ := by
        rcases hP y with hzero | htwo
        · exact False.elim ((Finset.notMem_empty v) ((Finset.card_eq_zero.mp hzero) ▸ hy))
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, htwo⟩
      refine ⟨⟨y.1, Finset.mem_map.mpr ⟨y, hpy, rfl⟩⟩, ?_, Subtype.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  refine ⟨K, ik, hk, hdegree, ?_⟩
  intro x z h
  obtain ⟨y, hy⟩ := hPath x z h
  exact ⟨e y, hy⟩

/-- A nonempty compression below half the order cannot have just one positive
degree defect, including a leaf. -/
theorem no_optional_pairing_with_one_positive_defect {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hnoG : ¬ HasPowerOfTwoCycle G)
    {S T : Finset V} (hout : ∀ v ∈ T, v ∉ S) (hcard : 2 * S.card < n)
    (P : ↥T → Finset ↥S) (hP : ∀ y, (P y).card = 0 ∨ (P y).card = 2)
    (hAdj : ∀ y x, x ∈ P y → G.Adj x.1 y.1)
    (x : ↥S) (hx : 0 < (Finset.univ.filter fun y : ↥T => x ∈ P y).card)
    (hdeg : ∀ z : ↥S, z ≠ x → 3 ≤ (Finset.univ.filter fun y : ↥T => z ∈ P y).card) :
    False := by
  obtain ⟨K, ik, hk, hd, _⟩ := exists_graph_of_optional_pairing_centres G hout P hP hAdj hnoG
  let _ : DecidableRel K.Adj := ik
  exact minimal_counterexample_no_small_one_defect_positive hG (K := K)
    (by simpa only [Fintype.card_coe] using hcard) x (by rwa [hd])
    (fun z hz => by rw [hd]; exact hdeg z hz) hk

/-- In a minimum counterexample, internally disjoint length-two compression
on fewer than half the vertices cannot produce only one degree defect. Rows of
size zero are discarded; rows of size two are compressed. -/
theorem no_pairing_centres_with_one_defect {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hnoG : ¬ HasPowerOfTwoCycle G)
    {S T : Finset V} (hout : ∀ v ∈ T, v ∉ S) (hcard : 2 * S.card < n)
    (P : ↥T → Finset ↥S) (hP : ∀ y, (P y).card = 0 ∨ (P y).card = 2)
    (hAdj : ∀ y x, x ∈ P y → G.Adj x.1 y.1)
    (x : ↥S)
    (hx : 2 ≤ (Finset.univ.filter fun y : ↥T => x ∈ P y).card)
    (hdeg : ∀ z : ↥S, z ≠ x → 3 ≤ (Finset.univ.filter fun y : ↥T => z ∈ P y).card) :
    False := by
  exact no_optional_pairing_with_one_positive_defect hG hnoG hout hcard P hP hAdj
    x (by omega) hdeg

/-- If all incidence rows have cardinality at most three and at most one row is
odd, discarding one incidence at the odd row gives a pairing with at most one
degree defect. This excludes such an incidence selection on a nonempty small
branch set whose vertices had at least three selected incidences. -/
theorem no_small_even_incidence_selection {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hnoG : ¬ HasPowerOfTwoCycle G)
    {S T : Finset V} (hout : ∀ v ∈ T, v ∉ S) (hcard : 2 * S.card < n)
    (hS : S.Nonempty)
    (P : ↥T → Finset ↥S) (hP : ∀ y, (P y).card ≤ 3)
    (hAdj : ∀ y x, x ∈ P y → G.Adj x.1 y.1)
    (hdeg : ∀ z : ↥S, 3 ≤ (Finset.univ.filter fun y : ↥T => z ∈ P y).card)
    (hodd : ∀ a b, ¬ Even (P a).card → ¬ Even (P b).card → a = b) : False := by
  classical
  by_cases hall : ∀ y, Even (P y).card
  · refine no_pairing_centres_with_one_defect hG hnoG hout hcard P (fun y => ?_) hAdj
      ⟨hS.choose, hS.choose_spec⟩ (le_trans (by decide : 2 ≤ 3) (hdeg _)) (fun y _ => hdeg y)
    obtain ⟨k, hk⟩ := hall y
    have hle := hP y
    omega
  · push Not at hall
    obtain ⟨q, hq⟩ := hall
    have hnon : (P q).Nonempty := by
      apply Finset.card_pos.mp
      by_contra! hzero
      exact hq ⟨0, by omega⟩
    obtain ⟨x, hx⟩ := hnon
    let R (y : ↥T) : Finset ↥S := if y = q then (P y).erase x else P y
    have hshape (y : ↥T) : (R y).card = 0 ∨ (R y).card = 2 := by
      by_cases hy : y = q
      · subst y
        simp only [R, ite_eq_left rfl, Finset.card_erase_of_mem hx]
        have ho := hq
        rw [Nat.even_iff] at ho
        have hp := hP q
        omega
      · simp only [R, ite_eq_right hy]
        have hev : Even (P y).card := by
          by_contra hnot
          exact hy (hodd y q hnot hq)
        obtain ⟨k, hk⟩ := hev
        have hh := hP y
        omega
    have hsub (y : ↥T) : R y ⊆ P y := by
      by_cases hy : y = q
      · simpa only [R, ite_eq_left hy] using Finset.erase_subset x (P y)
      · simp [R, hy]
    have hother (z : ↥S) (hz : z ≠ x) :
        (Finset.univ.filter fun y : ↥T => z ∈ R y) =
          (Finset.univ.filter fun y : ↥T => z ∈ P y) := by
      ext y
      by_cases hy : y = q <;> simp [R, hy, hz]
    have hxdeg : 2 ≤ (Finset.univ.filter fun y : ↥T => x ∈ R y).card := by
      have hle : ((Finset.univ.filter fun y : ↥T => x ∈ P y).erase q) ⊆
          (Finset.univ.filter fun y : ↥T => x ∈ R y) := by
        intro y hy
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simpa only [R, ite_eq_right hy.1] using hy.2
      have hh := Finset.card_le_card hle
      rw [Finset.card_erase_of_mem (by simp [hx])] at hh
      have hg := hdeg x
      omega
    exact no_pairing_centres_with_one_defect hG hnoG hout hcard R hshape
      (fun y z h => hAdj y z (hsub y h)) x hxdeg
      (fun z hz => by rw [hother z hz]; exact hdeg z)

end TruthMines.ErdosGyarfasPowerTwoCycles
