import TruthMines.ErdosGyarfasPowerTwoCycles.BipartizingCutData
import TruthMines.ErdosGyarfasPowerTwoCycles.ThinBipartiteInterface

/-! Arbitrary-degree bipartite shores with one exceptional boundary
vertex, for analyzing two-vertex cuts near a bipartizing apex. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

/-- The (3,1) split cannot occur at minimum degree two, even with
arbitrarily high degrees elsewhere. The excess comparison in one
orientation has one unit of slack, but any strict excess needs two. -/
theorem vertex_minimum_excludes_bipartite_defects_three_one {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hOrder : Fintype.card V ≤ n) (hNo : ¬ HasPowerOfTwoCycle H)
    (hMin : ∀ x, 2 ≤ H.degree x) (c : V → Bool) (hc : ∀ x y, H.Adj x y → c x ≠ c y)
    (i : Bool)
    (hThree : (Finset.univ.filter fun x => c x = i ∧ H.degree x = 2).card = 3)
    (hOne : (Finset.univ.filter fun x => c x ≠ i ∧ H.degree x = 2).card = 1) : False := by
  classical
  let X : Finset V := Finset.univ.filter fun x => c x = i
  let Y : Finset V := Finset.univ.filter fun x => c x ≠ i
  have hDis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hUnion : X ∪ Y = Finset.univ := by
    ext x
    by_cases h : c x = i <;> simp [X, Y, h]
  have hCard : X.card + Y.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hDis, hUnion, Finset.card_univ]
    exact hOrder
  have hB : H.IsBipartiteWith (X : Set V) (Y : Set V) := by
    refine ⟨Set.disjoint_left.mpr (Finset.disjoint_left.mp hDis), ?_⟩
    intro x y h
    have hxy := hc x y h
    cases hi : i <;> cases hx : c x <;> cases hy : c y <;> simp_all [X, Y]
  have hXDef : (X.filter fun x => H.degree x = 2).card = 3 := by
    simpa [X, Finset.filter_filter] using hThree
  have hYDef : (Y.filter fun x => H.degree x = 2).card = 1 := by
    simpa [Y, Finset.filter_filter] using hOne
  have hXne : X.Nonempty := (Finset.card_pos.mp (by omega :
    0 < (X.filter fun x => H.degree x = 2).card)).mono (Finset.filter_subset _ _)
  have hYne : Y.Nonempty := (Finset.card_pos.mp (by omega :
    0 < (Y.filter fun x => H.degree x = 2).card)).mono (Finset.filter_subset _ _)
  by_cases h : shoreExcess H X ≤ shoreExcess H Y
  · have he := vertex_minimum_bipartite_shore_excess_inequality hG hNo hMin hB.symm
      (by omega) hXne h (Or.inl (by omega))
    omega
  · have he := vertex_minimum_bipartite_shore_excess_inequality hG hNo hMin hB
      hCard hYne (by omega) (Or.inl (by omega))
    omega

/-- On a dyadic-free shore with at most one degree-two vertex off an
apex, every colour contains at least three contacts, and the colour
opposite the exception contains at least four. The apex's own degree
is not assumed large. -/
theorem vertex_minimum_bipartite_apex_shore_contact_profile {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hOrder : Fintype.card V ≤ n) (hSize : 3 ≤ Fintype.card V) (hNo : ¬ HasPowerOfTwoCycle H)
    (u w : V) (hLow : ∀ x ≠ u, 2 ≤ H.degree x)
    (hHigh : ∀ x ≠ u, x ≠ w → 3 ≤ H.degree x) (c : V → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → H.Adj x y → c x ≠ c y) :
    (∀ j, 3 ≤ (apexCutDropped H u c j).card) ∧
      4 ≤ (apexCutDropped H u c (!(c w))).card := by
  classical
  let _ : Nonempty V := ⟨u⟩
  let F (i : Bool) := apexCutDropped H u c i
  let J (i : Bool) := apexCutGraph H u c i
  let d (i : Bool) := apexCutColour u c i
  have huF (i : Bool) : u ∉ F i := by simp [F, apexCutDropped]
  have hOpp (i : Bool) : (F i).card + (F (!i)).card = H.degree u := by
    have hs := Finset.card_filter_add_card_filter_not (s := H.neighborFinset u) (p := fun v => c v = i)
    have he : ((H.neighborFinset u).filter fun v => ¬ c v = i) = F (!i) := by
      ext v
      cases h : i <;> cases hv : c v <;> simp [F, apexCutDropped, hv]
    rw [he, H.card_neighborFinset_eq_degree] at hs
    exact hs
  have hDegU (i : Bool) : (J i).degree u = (F (!i)).card := by
    have he := apexCutGraph_degree_add_dropped H u c i hc u
    change (J i).degree u + (if u = u then (F i).card else _) = H.degree u at he
    rw [ite_eq_left rfl] at he
    exact Nat.add_left_cancel (by simpa only [Nat.add_comm] using he.trans (hOpp i).symm)
  have hdeg (i : Bool) (x : V) (hx : x ≠ u) :
      (J i).degree x + (if x ∈ F i then 1 else 0) = H.degree x := by
    simpa only [hx, ite_false] using apexCutGraph_degree_add_dropped H u c i hc x
  have hSumPos (i : Bool) : subcubicDeficit (J i) ≤
      (3 - (F (!i)).card) + ((F i).card + 1) := by
    rw [subcubicDeficit]
    let charge (x : V) :=
      (if x = u then 3 - (F (!i)).card else 0) +
        ((if x ∈ F i then 1 else 0) + if x = w then 1 else 0)
    have he (x : V) : 3 - (J i).degree x ≤ charge x := by
      by_cases hx : x = u
      · subst x
        simp [charge, hDegU]
      · have hdX := hdeg i x hx
        have hLo := hLow x hx
        by_cases hxw : x = w
        · have hA : charge x = (if x ∈ F i then 1 else 0) + 1 := by
            unfold charge
            rw [ite_eq_right hx, ite_eq_left hxw, zero_add]
          rw [hA]
          by_cases hxF : x ∈ F i
          · rw [ite_eq_left hxF] at hdX ⊢
            omega
          · rw [ite_eq_right hxF] at hdX ⊢
            omega
        · have hHi := hHigh x hx hxw
          by_cases hxF : x ∈ F i <;> simp only [charge, hx, hxw, hxF, ite_false, ite_true, zero_add, add_zero] at hdX ⊢ <;> omega
    calc
      _ ≤ ∑ x, charge x := Finset.sum_le_sum fun x _ => he x
      _ = _ := by
        simp only [charge, Finset.sum_add_distrib]
        rw [← Finset.card_filter]
        simp
  have hCountPos (i : Bool) :
      degreeDefectCount (J i) ≤ (F i).card + 1 + if (F (!i)).card < 3 then 1 else 0 := by
    change (Finset.univ.filter fun x => (J i).degree x < 3).card ≤ _
    let A := insert w (F i)
    have hImp (x : V) (hx : (J i).degree x < 3) :
        x ∈ A ∨ (x = u ∧ (F (!i)).card < 3) := by
      by_cases hxu : x = u
      · subst x
        exact Or.inr ⟨rfl, (hDegU i) ▸ hx⟩
      · left
        by_contra hxA
        have hnot : x ≠ w ∧ x ∉ F i :=
          ⟨fun eq => hxA (Finset.mem_insert.mpr (Or.inl eq)),
            fun h => hxA (Finset.mem_insert_of_mem h)⟩
        have he := hdeg i x hxu
        rw [ite_eq_right hnot.2, add_zero] at he
        have hd := hHigh x hxu hnot.1
        omega
    have hBound := Finset.card_insert_le w (F i)
    by_cases hq : (F (!i)).card < 3
    · rw [ite_eq_left hq]
      have hsub : (Finset.univ.filter fun x => (J i).degree x < 3) ⊆ insert u A := by
        intro x hx
        exact (hImp x (Finset.mem_filter.mp hx).2).elim Finset.mem_insert_of_mem
          (fun he => Finset.mem_insert.mpr (Or.inl he.1))
      have hCard := Finset.card_le_card hsub
      have hA := Finset.card_insert_le u A
      change A.card ≤ _ at hBound
      omega
    · rw [ite_eq_right hq, add_zero]
      have hsub : (Finset.univ.filter fun x => (J i).degree x < 3) ⊆ A := by
        intro x hx
        exact (hImp x (Finset.mem_filter.mp hx).2).resolve_right (fun hh => hq hh.2)
      exact (Finset.card_le_card hsub).trans hBound
  have hForest (i : Bool) (hCount : degreeDefectCount (J i) ≤ 3)
      (hSum : subcubicDeficit (J i) ≤ 4) : False := by
    have hA : (J i).IsAcyclic := by
      intro x p
      exact vertex_minimum_excludes_cyclic_bipartite_shore_three_defects hG hOrder
        (apexCutGraph_no_powerOfTwoCycle hNo u c i) hCount (d i) (fun _ _ h => h.2) x p
    have he := (acyclic_card_add_two_le_total_deficit (J i) hA).trans hSum
    omega
  let s := !(c w)
  have hNoSplit (hDrop : (F s).card ≤ 3) (hUs : 2 ≤ (J s).degree u)
      (hApex : (J s).degree u < 3 → (F s).card ≤ 2) : False := by
    have hW : w ∉ F s := by
      change w ∉ (H.neighborFinset u).filter (fun x => c x = !(c w))
      cases he : c w <;> simp [he]
    have hLowJ (x : V) : 2 ≤ (J s).degree x := by
      by_cases hx : x = u
      · subst x
        omega
      · have he := hdeg s x hx
        by_cases hxF : x ∈ F s
        · have hw : x ≠ w := fun eq => hW (eq ▸ hxF)
          rw [ite_eq_left hxF] at he
          have hh := hHigh x hx hw
          omega
        · rw [ite_eq_right hxF, add_zero] at he
          exact he.ge.trans' (hLow x hx)
    let T : Finset V := (Finset.univ.filter fun x => d s x = s ∧ (J s).degree x = 2)
    let U : Finset V := (Finset.univ.filter fun x => d s x ≠ s ∧ (J s).degree x = 2)
    have hTS : T ⊆ insert u (F s) := by
      intro x hx
      by_contra he
      have hne : x ≠ u ∧ x ∉ F s :=
        ⟨fun eq => he (Finset.mem_insert.mpr (Or.inl eq)),
          fun h => he (Finset.mem_insert_of_mem h)⟩
      have hh := (Finset.mem_filter.mp hx).2
      have hd := hdeg s x hne.1
      rw [ite_eq_right hne.2, add_zero] at hd
      have hxw : x ≠ w := by
        intro e
        subst x
        have hxu : w ≠ u := hne.1
        have hC : c w = !(c w) := by simpa [d, apexCutColour, hxu, s] using hh.1
        cases c w <;> simp_all
      have hh0 := hHigh x hne.1 hxw
      omega
    have hUS : U ⊆ {w} := by
      intro x hx
      have h' := (Finset.mem_filter.mp hx).2
      have hxu : x ≠ u := by
        intro e
        subst x
        exact h'.1 (by simp [d, apexCutColour])
      have hxF : x ∉ F s := by
        intro hf
        have hC := (Finset.mem_filter.mp hf).2
        exact h'.1 (by simpa [d, apexCutColour, hxu] using hC)
      have hd := hdeg s x hxu
      rw [ite_eq_right hxF, add_zero] at hd
      apply Finset.mem_singleton.mpr
      by_contra hne
      have hh := hHigh x hxu hne
      omega
    have hT : T.card ≤ 3 := by
      by_cases h : (J s).degree u < 3
      · have h1 := Finset.card_le_card hTS
        have h2 := Finset.card_insert_le u (F s)
        have h3 := hApex h
        omega
      · have he : T ⊆ F s := by
          intro x hx
          rcases Finset.mem_insert.mp (hTS hx) with rfl | hF
          · have hD := (Finset.mem_filter.mp hx).2.2
            omega
          · exact hF
        exact (Finset.card_le_card he).trans hDrop
    have hU : U.card ≤ 1 := by simpa using Finset.card_le_card hUS
    have hDU : T.card + U.card = degreeDefectCount (J s) := by
      have hDis : Disjoint T U := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        exact (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hx).2.1
      rw [← Finset.card_union_of_disjoint hDis]
      unfold degreeDefectCount
      congr 1
      ext x
      have hl := hLowJ x
      have he : (J s).degree x < 3 ↔ (J s).degree x = 2 := by omega
      by_cases hsx : d s x = s <;> simp [T, U, hsx, he]
    have hDefEq : subcubicDeficit (J s) = degreeDefectCount (J s) := by
      rw [subcubicDeficit, degreeDefectCount, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro x _
      have h := hLowJ x
      split <;> omega
    by_cases hSmall : degreeDefectCount (J s) ≤ 3
    · exact hForest s hSmall (by omega)
    · exact vertex_minimum_excludes_bipartite_defects_three_one hG hOrder
        (apexCutGraph_no_powerOfTwoCycle hNo u c s) hLowJ (d s) (fun _ _ h => h.2)
        s (by change T.card = 3; omega) (by change U.card = 1; omega)

  have hThree (j : Bool) : 3 ≤ (F j).card := by
    by_contra! hbad
    obtain ⟨i, hi, him⟩ : ∃ i, (F i).card ≤ (F (!i)).card ∧ (F i).card ≤ 2 := by
      by_cases h : (F j).card ≤ (F (!j)).card
      · exact ⟨j, h, by omega⟩
      · refine ⟨!j, ?_, by omega⟩
        rw [Bool.not_not]
        omega
    by_cases hKeep : 3 ≤ (F (!i)).card
    · apply hForest i
      · have hQ := hCountPos i
        rw [ite_eq_right (Nat.not_lt.mpr hKeep), add_zero] at hQ
        omega
      · have hQ := hSumPos i
        omega
    push Not at hKeep
    by_cases hDrop : (F i).card ≤ 1
    · apply hForest i
      · have hQ := hCountPos i
        rw [ite_eq_left hKeep] at hQ
        omega
      · have hQ := hSumPos i
        omega
    have hEq₁ : (F i).card = 2 := by omega
    have hEq₂ : (F (!i)).card = 2 := by omega
    have hm (b : Bool) : (F b).card = 2 := by
      cases bi : i <;> cases bb : b <;> simp_all
    have hu := (hDegU s).trans (hm (!s))
    exact hNoSplit (by rw [hm]; omega) (by omega) (fun _ => by rw [hm])
  refine ⟨hThree, ?_⟩
  change 4 ≤ (F s).card
  by_contra! he
  have hu : 3 ≤ (J s).degree u := by rw [hDegU]; exact hThree (!s)
  exact hNoSplit (by omega) (by omega) (fun h => by omega)

/-- Suppose removing the apex and a second vertex isolates a nonempty
shore C. The shore has at least three apex contacts of each colour
and at least four of one. If the other separator vertex has at least
two neighbours in C, the colour opposite it has at least four
apex contacts. No degree upper bound is assumed. -/
theorem vertex_minimum_apex_two_vertex_shore_contacts {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    {u w : Fin n} (huw : u ≠ w) (C : Finset (Fin n))
    (hC : C.Nonempty) (huC : u ∉ C) (hwC : w ∉ C)
    (hBound : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = u ∨ y = w)
    (c : Fin n → Bool) (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y)
    :
    (∀ i, 3 ≤ (C.filter fun x => G.Adj u x ∧ c x = i).card) ∧
      (∃ i, 4 ≤ (C.filter fun x => G.Adj u x ∧ c x = i).card) ∧
      (2 ≤ (C.filter (G.Adj w)).card →
        4 ≤ (C.filter fun x => G.Adj u x ∧ c x = !(c w)).card) := by
  classical
  let D := C.filter (G.Adj w)
  let keep : Prop := 2 ≤ D.card
  let S := insert u (if keep then insert w C else C)
  let U := (S : Set (Fin n))
  have hS (x : Fin n) : x ∈ S ↔ x = u ∨ (x = w ∧ keep) ∨ x ∈ C := by
    by_cases he : keep <;> simp [S, he]
  have hSu : u ∈ S := (hS u).mpr (Or.inl rfl)
  let a : U := ⟨u, hSu⟩
  let f : U ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let J : SimpleGraph U := {
    Adj := fun x y => G.Adj x.1 y.1 ∧ ¬ ((x.1 = u ∧ y.1 = w) ∨ (x.1 = w ∧ y.1 = u))
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm =>
      h.2 (hm.elim (Or.inr ∘ And.symm) (Or.inl ∘ And.symm))⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let _ : DecidableRel J.Adj := fun x y => inferInstanceAs
    (Decidable (G.Adj x.1 y.1 ∧ ¬ ((x.1 = u ∧ y.1 = w) ∨ (x.1 = w ∧ y.1 = u))))
  have hCSize : 2 ≤ C.card := by
    obtain ⟨x, hx⟩ := hC
    have hsub : G.neighborFinset x ⊆ insert u (insert w (C.erase x)) := by
      intro y hy
      have hAdj := (G.mem_neighborFinset x y).mp hy
      rcases hBound x hx y hAdj with hC' | hu | hw
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hAdj.ne.symm, hC'⟩))
      · exact Finset.mem_insert.mpr (Or.inl hu)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hw))
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_insert_le u (insert w (C.erase x))
    have h₃ := Finset.card_insert_le w (C.erase x)
    have hl := hG.1.2.1 x
    rw [G.card_neighborFinset_eq_degree] at h₁
    rw [Finset.card_erase_of_mem hx] at h₃
    omega
  have hSize : 3 ≤ Fintype.card U := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
    have hh : insert u C ⊆ S := by
      intro x hx
      exact (hS x).mpr ((Finset.mem_insert.mp hx).elim Or.inl (fun he => Or.inr (Or.inr he)))
    have h₁ := Finset.card_le_card hh
    rw [Finset.card_insert_of_notMem huC] at h₁
    omega
  have hOrder : Fintype.card U ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : U → Fin n))
  have hN (x : U) (hx : x.1 ∈ C) :
      (J.neighborFinset x).map f = (G.neighborFinset x.1).filter fun y => y ≠ w ∨ keep := by
    ext y
    have hxu : x.1 ≠ u := fun eq => huC (eq ▸ hx)
    have hxw : x.1 ≠ w := fun eq => hwC (eq ▸ hx)
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      have ha := (J.mem_neighborFinset x z).mp hz
      change G.Adj x.1 z.1 ∧ _ at ha
      refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.1, ?_⟩
      by_cases e : z.1 = w
      · right
        rcases (hS z.1).mp z.2 with hu | hm | hC'
        · exact (huw (hu.symm.trans e)).elim
        · exact hm.2
        · exact (hwC (e ▸ hC')).elim
      · exact Or.inl e
    · intro hy
      obtain ⟨hh, hh'⟩ := Finset.mem_filter.mp hy
      have hn := (G.mem_neighborFinset _ _).mp hh
      have hyS : y ∈ S := by
        rcases hBound x.1 hx y hn with hC' | hu | hw
        · exact (hS y).mpr (Or.inr (Or.inr hC'))
        · exact (hS y).mpr (Or.inl hu)
        · exact (hS y).mpr (Or.inr (Or.inl ⟨hw, hh'.resolve_left (fun f => f hw)⟩))
      let z : U := ⟨y, hyS⟩
      refine Finset.mem_map.mpr ⟨z, (J.mem_neighborFinset x z).mpr ?_, rfl⟩
      exact ⟨hn, fun h => h.elim (fun h => hxu h.1) (fun h => hxw h.1)⟩
  have hDegC (x : U) (hx : x.1 ∈ C) :
      J.degree x + (if ¬ keep ∧ G.Adj w x.1 then 1 else 0) = G.degree x.1 := by
    have he := congrArg Finset.card (hN x hx)
    rw [Finset.card_map, J.card_neighborFinset_eq_degree] at he
    by_cases h : keep
    · simp [h, G.card_neighborFinset_eq_degree] at he ⊢
      exact he
    · by_cases hAdj : G.Adj w x.1
      · have hm := (G.mem_neighborFinset x.1 w).mpr hAdj.symm
        have he' : ((G.neighborFinset x.1).filter fun y => y ≠ w ∨ keep) =
            (G.neighborFinset x.1).erase w := by ext y; simp [h, and_comm]
        rw [he', Finset.card_erase_of_mem hm, G.card_neighborFinset_eq_degree] at he
        simp only [h, not_false_eq_true, hAdj, and_self, ite_true]
        have hl := hG.1.2.1 x.1
        omega
      · have hm : w ∉ G.neighborFinset x.1 :=
          fun he => hAdj ((G.mem_neighborFinset x.1 w).mp he).symm
        have he' : ((G.neighborFinset x.1).filter fun y => y ≠ w ∨ keep) =
            G.neighborFinset x.1 := by
          ext y
          simp only [Finset.mem_filter, h, or_false, and_iff_left_iff_imp]
          intro he
          exact fun eq => hm (eq ▸ he)
        rw [he', G.card_neighborFinset_eq_degree] at he
        simpa [hAdj] using he
  have hDegW (x : U) (hx : x.1 = w) : J.degree x = D.card := by
    have he : (J.neighborFinset x).map f = D := by
      ext y
      constructor
      · intro hy
        obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hy
        change z.1 = y at hzy
        have ha : G.Adj x.1 z.1 ∧ ¬ ((x.1 = u ∧ z.1 = w) ∨ (x.1 = w ∧ z.1 = u)) :=
          (J.mem_neighborFinset x z).mp hz
        have hzyC : z.1 ∈ C := by
          rcases (hS z.1).mp z.2 with he | he | hC'
          · exact (ha.2 (Or.inr ⟨hx, he⟩)).elim
          · exact (ha.1.ne (hx.trans he.1.symm)).elim
          · exact hC'
        exact Finset.mem_filter.mpr ⟨hzy ▸ hzyC, by simpa only [hx, hzy] using ha.1⟩
      · intro hy
        obtain ⟨hyC, hadj⟩ := Finset.mem_filter.mp hy
        let z : U := ⟨y, (hS y).mpr (Or.inr (Or.inr hyC))⟩
        refine Finset.mem_map.mpr ⟨z, (J.mem_neighborFinset x z).mpr ?_, rfl⟩
        refine ⟨by simpa only [hx] using hadj, ?_⟩
        rintro (h | h)
        · exact huw (h.1.symm.trans hx)
        · exact huC (h.2 ▸ hyC)
    have hcard := congrArg Finset.card he
    rwa [Finset.card_map, J.card_neighborFinset_eq_degree] at hcard
  have hLow (x : U) (hx : x ≠ a) : 2 ≤ J.degree x := by
    rcases (hS x.1).mp x.2 with e | ⟨e, hk⟩ | hcx
    · exact (hx (Subtype.ext e)).elim
    · rw [hDegW x e]
      exact hk
    · have he := hDegC x hcx
      have hGmin := hG.1.2.1 x.1
      split at he <;> omega
  have hUni (x y : U) (hxa : x ≠ a) (hya : y ≠ a)
      (hx : J.degree x < 3) (hy : J.degree y < 3) : x = y := by
    have hProp (z : U) (hza : z ≠ a) (hz : J.degree z < 3) :
        (z.1 = w ∧ keep) ∨ (z.1 ∈ D ∧ ¬ keep) := by
      rcases (hS z.1).mp z.2 with e | hw' | hC'
      · exact (hza (Subtype.ext e)).elim
      · exact Or.inl hw'
      · have hD := hDegC z hC'
        have hg := hG.1.2.1 z.1
        by_cases hk : ¬ keep ∧ G.Adj w z.1
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hC', hk.2⟩, hk.1⟩
        · rw [ite_eq_right hk, add_zero] at hD
          omega
    rcases hProp x hxa hx with ⟨hxw, hK⟩ | ⟨hxD, hK⟩ <;>
      rcases hProp y hya hy with ⟨hyw, hK'⟩ | ⟨hyD, hK'⟩
    · exact Subtype.ext (hxw.trans hyw.symm)
    · exact (hK' hK).elim
    · exact (hK hK').elim
    · by_contra he
      have he' : x.1 ≠ y.1 := fun e => he (Subtype.ext e)
      exact hK (Finset.one_lt_card.mpr ⟨x.1, hxD, y.1, hyD, he'⟩)
  obtain ⟨b, hbW, hHigh⟩ : ∃ b : U, (keep → b.1 = w) ∧ (∀ x ≠ a, x ≠ b → 3 ≤ J.degree x) := by
    by_cases hk : keep
    · let b : U := ⟨w, (hS w).mpr (Or.inr (Or.inl ⟨rfl, hk⟩))⟩
      refine ⟨b, fun _ => rfl, fun x hxa hxb => ?_⟩
      rcases (hS x.1).mp x.2 with he | he | hC'
      · exact (hxa (Subtype.ext he)).elim
      · exact (hxb (Subtype.ext he.1)).elim
      · have hd := hDegC x hC'
        rw [ite_eq_right (fun h => h.1 hk), add_zero] at hd
        exact hd.ge.trans' (hG.1.2.1 x.1)
    · by_cases he : ∃ x, x ≠ a ∧ J.degree x < 3
      · obtain ⟨b, hba, hb⟩ := he
        refine ⟨b, fun h => (hk h).elim, fun x hxa hxb => ?_⟩
        by_contra! hx
        exact hxb (hUni x b hxa hba hx hb)
      · refine ⟨a, fun h => (hk h).elim, fun x hx _ => ?_⟩
        by_contra! hh
        exact he ⟨x, hx, hh⟩
  have hNo : ¬ HasPowerOfTwoCycle J := by
    intro ⟨x, p, k, hp, hk, hl⟩
    let m : J →g G := ⟨Subtype.val, fun h => h.1⟩
    exact hG.1.2.2 ⟨m x, p.map m, k, hp.map Subtype.val_injective, hk, by simpa using hl⟩
  let d (x : U) := c x.1
  have hd (x y : U) (hx : x ≠ a) (hy : y ≠ a) (hxy : J.Adj x y) : d x ≠ d y :=
    hc x.1 y.1 (fun e => hx (Subtype.ext e)) (fun e => hy (Subtype.ext e)) hxy.1
  have hContacts (i : Bool) : (apexCutDropped J a d i).map f = C.filter (fun x => G.Adj u x ∧ c x = i) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, hzY⟩ := Finset.mem_map.mp hy
      change z.1 = y at hzY
      obtain ⟨hzG, hzColour⟩ := Finset.mem_filter.mp hz
      have hzAdj : G.Adj u z.1 ∧ ¬ ((u = u ∧ z.1 = w) ∨ (u = w ∧ z.1 = u)) :=
        (J.mem_neighborFinset a z).mp hzG
      have hzC : z.1 ∈ C := by
        rcases (hS z.1).mp z.2 with he | he | he
        · exact (hzAdj.1.ne he.symm).elim
        · exact (hzAdj.2 (Or.inl ⟨rfl, he.1⟩)).elim
        · exact he
      exact Finset.mem_filter.mpr ⟨hzY ▸ hzC, hzY ▸ hzAdj.1, hzY ▸ hzColour⟩
    · intro hy
      obtain ⟨hyC, hyA, hyD⟩ := Finset.mem_filter.mp hy
      let z : U := ⟨y, (hS y).mpr (Or.inr (Or.inr hyC))⟩
      refine Finset.mem_map.mpr ⟨z, Finset.mem_filter.mpr ⟨(J.mem_neighborFinset a z).mpr ?_, hyD⟩, rfl⟩
      refine ⟨hyA, ?_⟩
      rintro (h | h)
      · exact hwC (h.2 ▸ hyC)
      · exact huw h.1
  have hEq (i : Bool) := congrArg Finset.card (hContacts i)
  simp only [Finset.card_map] at hEq
  have hP := vertex_minimum_bipartite_apex_shore_contact_profile hG hOrder hSize hNo a b hLow hHigh d hd
  refine ⟨fun i => hEq i ▸ hP.1 i, ⟨!(d b), hEq _ ▸ hP.2⟩, fun hk => ?_⟩
  have he : d b = c w := congrArg c (hbW hk)
  rw [← he, ← hEq]
  exact hP.2

/-- A two-vertex separator in a minimum apex-bipartite counterexample
contains the apex, which has degree at least fourteen. This applies
without any degree bound away from the apex. -/
theorem vertex_minimum_apex_two_vertex_separator_structure {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y)
    {a b : Fin n} (hab : a ≠ b) (S T : Finset (Fin n))
    (hSn : S.Nonempty) (hTn : T.Nonempty) (hDis : Disjoint S T)
    (hPart : S ∪ T = Finset.univ \ {a,b})
    (hCut : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    (u = a ∨ u = b) ∧ 14 ≤ G.degree u := by
  classical
  have hBound {C D : Finset (Fin n)} (hCD : C ∪ D = S ∪ T)
      (hNo : ∀ x ∈ C, ∀ y ∈ D, ¬ G.Adj x y) (x : Fin n) (hx : x ∈ C)
      (y : Fin n) (hxy : G.Adj x y) : y ∈ C ∨ y = a ∨ y = b := by
    by_cases hya : y = a
    · exact Or.inr (Or.inl hya)
    by_cases hyb : y = b
    · exact Or.inr (Or.inr hyb)
    have hI : y ∈ C ∪ D := by
      rw [hCD, hPart]
      simp [hya, hyb]
    exact Or.inl ((Finset.mem_union.mp hI).resolve_right (fun hy => hNo x hx y hy hxy))
  have hBS := hBound (C := S) (D := T) rfl hCut
  have hBT := hBound (C := T) (D := S) (Finset.union_comm T S)
    (fun x hx y hy hxy => hCut y hy x hx hxy.symm)
  have hOutside {x : Fin n} (hx : x ∈ S ∨ x ∈ T) : x ≠ a ∧ x ≠ b := by
    have he := Finset.mem_union.mpr hx
    rw [hPart] at he
    simpa using he
  have haS : a ∉ S := fun hx => (hOutside (Or.inl hx)).1 rfl
  have hbS : b ∉ S := fun hx => (hOutside (Or.inl hx)).2 rfl
  have haT : a ∉ T := fun hx => (hOutside (Or.inr hx)).1 rfl
  have hbT : b ∉ T := fun hx => (hOutside (Or.inr hx)).2 rfl
  have hIn : u = a ∨ u = b := by
    by_contra! hu
    have hBipSide (C : Finset (Fin n)) (hCn : C.Nonempty) (huC : u ∉ C)
        (haC : a ∉ C) (hbC : b ∉ C)
        (hBC : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b) : False := by
      let W := (↑(insert a (insert b C)) : Set (Fin n))
      let J := G.induce W
      let I : Finset W := Finset.univ.filter fun v => v.1 = a ∨ v.1 = b
      let f : W ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
      have hi : I.card ≤ 2 := by
        have he : I.map f ⊆ ({a,b} : Finset (Fin n)) := by
          intro x hx
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_insert.mpr ((Finset.mem_filter.mp hz).2.imp_right Finset.mem_singleton.mpr)
        have hb : ({a,b} : Finset (Fin n)).card ≤ 2 := by
          have h := Finset.card_insert_le a ({b} : Finset (Fin n))
          simpa using h
        rw [← Finset.card_map f]
        exact (Finset.card_le_card he).trans hb
      have hWU (v : W) : v.1 ≠ u := by
        have hv : v.1 = a ∨ v.1 = b ∨ v.1 ∈ C := by simpa [W] using v.2
        exact fun h => hv.elim (fun h' => hu.1 (h.symm.trans h'))
          (fun h' => h'.elim (fun h' => hu.2 (h.symm.trans h')) (fun hm => huC (h ▸ hm)))
      have hInt (v : W) (hv : v ∉ I) : 3 ≤ J.degree v := by
        have hne : ¬ (v.1 = a ∨ v.1 = b) := by simpa [I] using hv
        have hvC : v.1 ∈ C := by
          have h : v.1 = a ∨ v.1 = b ∨ v.1 ∈ C := by simpa [W] using v.2
          exact (h.resolve_left (fun he => hne (Or.inl he))).resolve_left (fun he => hne (Or.inr he))
        have hF : ∀ w, G.Adj v.1 w → w ∈ W := by
          intro w hw
          rcases hBC v.1 hvC w hw with h | h | h <;> simp [W, h]
        exact (degree_induce_eq_full_neighbors G v hF).symm ▸ hG.1.2.1 v.1
      obtain ⟨x, hx⟩ := hCn
      have hxW : x ∈ W := by simp [W, hx]
      have hNx : x ≠ a ∧ x ≠ b := ⟨fun h => haC (h ▸ hx), fun h => hbC (h ▸ hx)⟩
      have hOrd : Fintype.card W ≤ n := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Subtype.val
          (Subtype.val_injective : Function.Injective (Subtype.val : W → Fin n))
      have hn : (Finset.univ \ I : Finset W).Nonempty :=
        ⟨⟨x, hxW⟩, by simp [I, hNx.1, hNx.2]⟩
      have hPos := hn.card_pos
      exact vertex_minimum_excludes_bipartite_thin_interface hG hOrd
        (no_powerOfTwoCycle_induce hG.1.2.2) (fun x : W => c x.1)
        (fun x y h => hc x.1 y.1 (hWU x) (hWU y) h) I (by omega) hInt hn (by omega)
    by_cases huS : u ∈ S
    · exact hBipSide T hTn (fun h => Finset.disjoint_left.mp hDis huS h) haT hbT hBT
    · exact hBipSide S hSn huS haS hbS hBS
  refine ⟨hIn, ?_⟩
  have hSum (C : Finset (Fin n))
      (h₀ : ∀ i, 3 ≤ (C.filter fun x => G.Adj u x ∧ c x = i).card)
      (h₁ : ∃ i, 4 ≤ (C.filter fun x => G.Adj u x ∧ c x = i).card) :
      7 ≤ (C.filter (G.Adj u)).card := by
    obtain ⟨i, hi⟩ := h₁
    have h' := h₀ (!i)
    have h := Finset.card_filter_add_card_filter_not (s := C.filter (G.Adj u))
      (p := fun x => c x = i)
    have he (x : Fin n) : (¬ c x = i) ↔ c x = !i := by cases i <;> cases c x <;> simp
    simp only [Finset.filter_filter, he] at h
    omega
  have hBoth (C : Finset (Fin n)) (hCn : C.Nonempty) (ha : a ∉ C) (hb : b ∉ C)
      (hBC : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b) :
      7 ≤ (C.filter (G.Adj u)).card := by
    rcases hIn with h | h
    · subst u
      have hP := vertex_minimum_apex_two_vertex_shore_contacts hG hab C hCn ha hb hBC c hc
      exact hSum C hP.1 hP.2.1
    · subst u
      have hBC' : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = b ∨ y = a :=
        fun x hx y h => (hBC x hx y h).imp_right Or.symm
      have hP := vertex_minimum_apex_two_vertex_shore_contacts hG hab.symm C hCn hb ha hBC' c hc
      exact hSum C hP.1 hP.2.1
  have hSC := hBoth S hSn haS hbS hBS
  have hTC := hBoth T hTn haT hbT hBT
  have hFC : Disjoint (S.filter (G.Adj u)) (T.filter (G.Adj u)) :=
    hDis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hCard := Finset.card_union_of_disjoint hFC
  have hSub : (S.filter (G.Adj u)) ∪ (T.filter (G.Adj u)) ⊆ G.neighborFinset u := by
    intro x hx
    exact (G.mem_neighborFinset u x).mpr ((Finset.mem_union.mp hx).elim
      (fun h => (Finset.mem_filter.mp h).2) (fun h => (Finset.mem_filter.mp h).2))
  have hC := Finset.card_le_card hSub
  rw [G.card_neighborFinset_eq_degree] at hC
  omega

end TruthMines.ErdosGyarfasPowerTwoCycles
