import TruthMines.ErdosGyarfasPowerTwoCycles.ApexBipartitionParity
import TruthMines.ErdosGyarfasPowerTwoCycles.ApexShoreContactBound
import TruthMines.ErdosGyarfasPowerTwoCycles.OnePointDouble

/-! One-point duplication on the two sides of a minimum apex separator. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped Sym2

private lemma smaller_shore_has_low_vertex {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hSmall : S.card < n) :
    ¬ (∀ v, 3 ≤ (G.induce (S : Set (Fin n))).degree v) := by
  classical
  let W := (S : Set (Fin n))
  let K := G.induce W
  have hCard : Fintype.card W = S.card := by rw [← Set.toFinset_card, Finset.toFinset_coe]
  have hPos : 0 < Fintype.card W := hCard.symm ▸ hS.card_pos
  let e := Fintype.equivFin W
  let P := K.map e.toEmbedding
  let iP : DecidableRel P.Adj := Classical.decRel _
  let f : K ≃g P := SimpleGraph.Iso.map e K
  intro hDeg
  have hD (v : Fin (Fintype.card W)) : 3 ≤ P.degree v := by
    simpa using hDeg (f.symm v)
  have hNC := no_powerOfTwoCycle_induce (S := W) hG.1.2.2
  have hNP : ¬ HasPowerOfTwoCycle P := by
    rintro ⟨v, p, k, hp, hk, hl⟩
    exact hNC ⟨f.symm v, p.map f.symm.toHom, k, hp.map f.symm.injective, hk, by simpa using hl⟩
  exact @hG.2 _ (hCard.trans_lt hSmall) P iP ⟨hPos, hD, hNP⟩

private lemma induced_degree_at {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (x : (S : Set V)) :
    (G.induce (S : Set V)).degree x = (G.neighborFinset x.1 ∩ S).card := by
  classical
  have h := congrArg Finset.card (G.map_neighborFinset_induce x)
  simp only [Finset.card_map, card_neighborFinset_eq_degree, Finset.toFinset_coe] at h
  convert h using 1
  exact congrArg (fun i => @SimpleGraph.degree _ (G.induce (S : Set V)) x i)
    (Subsingleton.elim _ _)

private lemma induced_edges_at {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card = (G.edgeFinset ∩ S.sym2).card := by
  classical
  have h := congrArg Finset.card (map_edgeFinset_induce (G := G) (s := (S : Set V)))
  simp only [Finset.card_map, Finset.toFinset_coe] at h
  convert h using 1
  exact congrArg (fun i => (@SimpleGraph.edgeFinset _ (G.induce (S : Set V)) i).card)
    (Subsingleton.elim _ _)

private lemma order_lt_of_vertex_outside {n : ℕ} {S : Finset (Fin n)} {x : Fin n}
    (hx : x ∉ S) : S.card < n := by
  classical
  have h : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun he => hx (he ▸ Finset.mem_univ x)⟩
  simpa using Finset.card_lt_card h

private noncomputable def apexShoreSupport {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u w : Fin n) (C : Finset (Fin n)) : Finset (Fin n) :=
  insert u (if 2 ≤ (C.filter (G.Adj w)).card then insert w C else C)

private lemma separator_shore_double_data {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    {u w : Fin n} (huw : u ≠ w) (C : Finset (Fin n))
    (huC : u ∉ C) (hwC : w ∉ C)
    (hProper : ∃ v : Fin n, v ∉ C ∧ v ≠ u ∧ v ≠ w)
    (hBound : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = u ∨ y = w)
    (hContact : 3 ≤ (C.filter (G.Adj u)).card) :
    let D := C.filter (G.Adj w)
    let S := apexShoreSupport G u w C
    1 ≤ D.card ∧ D.card ≤ 2 ∧ (D.card = 2 → ¬ G.Adj u w) ∧
      ∃ (P : SimpleGraph (Fin (2 * S.card - 1))) (iP : DecidableRel P.Adj),
        IsErdosGyarfasCounterexample P ∧
        (let _ : DecidableRel P.Adj := iP
         P.edgeFinset.card = 2 * (G.edgeFinset ∩ S.sym2).card) := by
  classical
  let D := C.filter (G.Adj w)
  let F := insert u (insert w C)
  let B := insert u C
  let bF : (F : Set (Fin n)) := ⟨w, by simp [F]⟩
  have hFS : ∀ x : Fin n, x ∈ F ↔ x = u ∨ x = w ∨ x ∈ C := by simp [F]
  have hBS : ∀ x : Fin n, x ∈ B ↔ x = u ∨ x ∈ C := by simp [B]
  obtain ⟨v, hvC, hvu, hvw⟩ := hProper
  have hFlt : F.card < n := order_lt_of_vertex_outside (x := v) (by simp [F, hvC, hvu, hvw])
  have hBlt : B.card < n := order_lt_of_vertex_outside (x := v) (by simp [B, hvC, hvu])
  have hBF := smaller_shore_has_low_vertex hG F ⟨u, by simp [F]⟩ hFlt
  have hBB := smaller_shore_has_low_vertex hG B ⟨u, by simp [B]⟩ hBlt
  have hUdeg (S : Finset (Fin n)) (hCS : C ⊆ S) (a : (S : Set (Fin n))) (ha : a.1 = u) :
      3 ≤ (G.induce (S : Set (Fin n))).degree a := by
    rw [induced_degree_at, ha]
    apply hContact.trans (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨hC', hA⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hA, hCS hC'⟩
  have hFother (x : (F : Set (Fin n))) (hx : x ≠ bF) :
      3 ≤ (G.induce (F : Set (Fin n))).degree x := by
    rcases (hFS x.1).mp x.2 with he | he | he
    · exact hUdeg F (fun x hx => (hFS x).mpr (Or.inr (Or.inr hx))) x he
    · exact (hx (Subtype.ext he)).elim
    · have h : ∀ y, G.Adj x.1 y → y ∈ (F : Set (Fin n)) := by
        intro y hy
        rcases hBound x.1 he y hy with e | e | e
        · exact (hFS y).mpr (Or.inr (Or.inr e))
        · exact (hFS y).mpr (Or.inl e)
        · exact (hFS y).mpr (Or.inr (Or.inl e))
      rw [degree_induce_eq_full_neighbors G x h]
      exact hG.1.2.1 x.1
  have hFW : (G.induce (F : Set (Fin n))).degree bF =
      D.card + if G.Adj w u then 1 else 0 := by
    rw [induced_degree_at]
    change (G.neighborFinset w ∩ F).card = _
    by_cases h : G.Adj w u
    · have he : G.neighborFinset w ∩ F = insert u D := by
        ext y
        by_cases ey : y = u
        · subst y; simp [F, G.mem_neighborFinset, h]
        · by_cases ew : y = w
          · subst y; simp [F, D, hwC, G.mem_neighborFinset, huw.symm]
          · simp [F, D, ey, ew, G.mem_neighborFinset, and_comm]
      rw [he, Finset.card_insert_of_notMem (fun hu => huC (Finset.mem_filter.mp hu).1), ite_eq_left h]
    · have he : G.neighborFinset w ∩ F = D := by
        ext y
        by_cases ey : y = u
        · subst y; simp [F, D, huC, G.mem_neighborFinset, h]
        · by_cases ew : y = w
          · subst y; simp [F, D, hwC, G.mem_neighborFinset]
          · simp [F, D, ey, ew, G.mem_neighborFinset, and_comm]
      rw [he, ite_eq_right h, add_zero]
  have hWsmall : (G.induce (F : Set (Fin n))).degree bF < 3 := by
    by_contra! hd
    apply hBF
    intro x
    by_cases h : x = bF
    · exact h.symm ▸ hd
    · exact hFother x h
  have hDupper : D.card ≤ 2 := by omega
  have hNoUW (hd : D.card = 2) : ¬ G.Adj u w := by
    intro h
    rw [hd, ite_eq_left h.symm] at hFW
    omega
  have hDge : 1 ≤ D.card := by
    by_contra! hz
    have he : D = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hBB
    intro x
    rcases (hBS x.1).mp x.2 with hx | hx
    · exact hUdeg B (fun _ hh => Finset.mem_insert_of_mem hh) x hx
    · have hAll : ∀ y, G.Adj x.1 y → y ∈ (B : Set (Fin n)) := by
        intro y hy
        rcases hBound x.1 hx y hy with hC' | hU | hW
        · exact (hBS y).mpr (Or.inr hC')
        · exact (hBS y).mpr (Or.inl hU)
        · subst y
          have hMem : x.1 ∈ D := Finset.mem_filter.mpr ⟨hx, hy.symm⟩
          simp [he] at hMem
      rw [degree_induce_eq_full_neighbors G x hAll]
      exact hG.1.2.1 x.1
  have hDouble (S : Finset (Fin n)) (z : (S : Set (Fin n)))
      (hZ : 2 ≤ (G.induce (S : Set (Fin n))).degree z)
      (hOrd : ∀ x ≠ z, 3 ≤ (G.induce (S : Set (Fin n))).degree x) :
      ∃ (P : SimpleGraph (Fin (2 * S.card - 1))) (iP : DecidableRel P.Adj),
        IsErdosGyarfasCounterexample P ∧
        (let _ : DecidableRel P.Adj := iP
         P.edgeFinset.card = 2 * (G.edgeFinset ∩ S.sym2).card) := by
    have hCard : @Fintype.card (S : Set (Fin n)) (FinsetCoe.fintype S) = S.card := Fintype.card_coe S
    have he := @vertex_double_repairs_one_defect _ (FinsetCoe.fintype S) _
      (G.induce (S : Set (Fin n))) _ z hZ hOrd (no_powerOfTwoCycle_induce hG.1.2.2)
    simp only [induced_edges_at] at he
    exact hCard ▸ he
  change 1 ≤ D.card ∧ D.card ≤ 2 ∧ (D.card = 2 → ¬ G.Adj u w) ∧ _
  refine ⟨hDge, hDupper, hNoUW, ?_⟩
  by_cases hd : D.card = 2
  · have he : apexShoreSupport G u w C = F := by
      simp [apexShoreSupport, ← show D = C.filter (G.Adj w) from rfl, hd, F]
    rw [he]
    have hDF : 2 ≤ (G.induce (F : Set (Fin n))).degree bF := by omega
    exact hDouble F bF hDF hFother
  · have hd1 : D.card = 1 := by omega
    have he : apexShoreSupport G u w C = B := by
      simp [apexShoreSupport, ← show D = C.filter (G.Adj w) from rfl, hd1, B]
    rw [he]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hd1
    have hzD : z ∈ D := by simp [hz]
    have hzC := (Finset.mem_filter.mp hzD).1
    let b : (B : Set (Fin n)) := ⟨z, (hBS z).mpr (Or.inr hzC)⟩
    have hBz : 2 ≤ (G.induce (B : Set (Fin n))).degree b := by
      rw [induced_degree_at]
      have hs : G.neighborFinset z ⊆ insert w (G.neighborFinset z ∩ B) := by
        intro y hy
        have hadj := (G.mem_neighborFinset _ _).mp hy
        have hb := hBound z hzC y hadj
        by_cases hw : y = w
        · exact Finset.mem_insert.mpr (Or.inl hw)
        · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hy, (hBS y).mpr ?_⟩)
          rcases hb with he | he | he
          · exact Or.inr he
          · exact Or.inl he
          · exact (hw he).elim
      have he₀ := Finset.card_le_card hs
      have he₁ := Finset.card_insert_le w (G.neighborFinset z ∩ B)
      have hGz := hG.1.2.1 z
      rw [G.card_neighborFinset_eq_degree] at he₀
      change 2 ≤ (G.neighborFinset z ∩ B).card
      omega
    have hBother (x : (B : Set (Fin n))) (hx : x ≠ b) :
        3 ≤ (G.induce (B : Set (Fin n))).degree x := by
      rcases (hBS x.1).mp x.2 with h | h
      · exact hUdeg B (fun _ hh => Finset.mem_insert_of_mem hh) x h
      · have hAll : ∀ y, G.Adj x.1 y → y ∈ (B : Set (Fin n)) := by
          intro y hy
          rcases hBound x.1 h y hy with he | he | he
          · exact (hBS y).mpr (Or.inr he)
          · exact (hBS y).mpr (Or.inl he)
          · subst y
            have hxD : x.1 ∈ D := Finset.mem_filter.mpr ⟨h, hy.symm⟩
            rw [hz] at hxD
            exact (hx (Subtype.ext (Finset.mem_singleton.mp hxD))).elim
        rw [degree_induce_eq_full_neighbors G x hAll]
        exact hG.1.2.1 x.1
    exact hDouble B b hBz hBother

private lemma minimum_edges_at_same_order {n m : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsMinimalErdosGyarfasCounterexample G)
    (P : SimpleGraph (Fin m)) [DecidableRel P.Adj] (hm : m = n)
    (hP : IsErdosGyarfasCounterexample P) : G.edgeFinset.card ≤ P.edgeFinset.card := by
  subst m
  exact Nat.le_of_not_gt (fun h => hG.2.2 P h hP)

/-- For a separator of size two in an order- and edge-minimum
counterexample, assume each shore has some separator vertex with
at least three neighbours in it. Then the other separator vertex
has exactly two neighbours in that shore, the separator vertices
are nonadjacent, and the shore sizes differ by at most one.
The designated high-side vertex need not be the same on both shores. -/
theorem lex_minimum_two_vertex_separator_local_high_profile {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsMinimalErdosGyarfasCounterexample G)
    {u w p q : Fin n} (huw : u ≠ w)
    (hSwap : (p = u ∧ q = w) ∨ (p = w ∧ q = u))
    (S T : Finset (Fin n)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hDis : Disjoint S T) (hPart : S ∪ T = Finset.univ \ {u,w})
    (hCut : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y)
    (hUS : 3 ≤ (S.filter (G.Adj u)).card) (hPT : 3 ≤ (T.filter (G.Adj p)).card) :
    ¬ G.Adj u w ∧ (S.filter (G.Adj w)).card = 2 ∧
      (T.filter (G.Adj q)).card = 2 ∧ S.card ≤ T.card + 1 ∧ T.card ≤ S.card + 1 := by
  classical
  have hV : IsVertexMinimalErdosGyarfasCounterexample G := ⟨hG.1, hG.2.1⟩
  have hOutside {x : Fin n} (hx : x ∈ S ∨ x ∈ T) : x ≠ u ∧ x ≠ w := by
    have he := Finset.mem_union.mpr hx
    rw [hPart] at he
    simpa using he
  have huS : u ∉ S := fun hx => (hOutside (Or.inl hx)).1 rfl
  have hwS : w ∉ S := fun hx => (hOutside (Or.inl hx)).2 rfl
  have huT : u ∉ T := fun hx => (hOutside (Or.inr hx)).1 rfl
  have hwT : w ∉ T := fun hx => (hOutside (Or.inr hx)).2 rfl
  have hSame (v : Fin n) : (v = p ∨ v = q) ↔ (v = u ∨ v = w) := by
    rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [or_comm]
  have hpq : p ≠ q := by
    rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huw
    · exact huw.symm
  have hNot {C : Finset (Fin n)} (hu : u ∉ C) (hw : w ∉ C) :
      p ∉ C ∧ q ∉ C := by
    refine ⟨fun hp => ?_, fun hq => ?_⟩
    · exact ((hSame p).mp (Or.inl rfl)).elim (fun h => hu (h ▸ hp)) (fun h => hw (h ▸ hp))
    · exact ((hSame q).mp (Or.inr rfl)).elim (fun h => hu (h ▸ hq)) (fun h => hw (h ▸ hq))
  obtain ⟨hpS, hqS⟩ := hNot huS hwS
  obtain ⟨hpT, hqT⟩ := hNot huT hwT
  have hBound (A B : Finset (Fin n)) (hAB : A ∪ B = S ∪ T)
      (hNo : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
      ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y = u ∨ y = w := by
    intro x hx y hy
    by_cases hu : y = u
    · exact Or.inr (Or.inl hu)
    by_cases hw : y = w
    · exact Or.inr (Or.inr hw)
    have he : y ∈ A ∪ B := by rw [hAB, hPart]; simp [hu, hw]
    exact Or.inl ((Finset.mem_union.mp he).resolve_right (fun hm => hNo x hx y hm hy))
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ := hT
  have hBS := hBound S T rfl hCut
  have hBT := hBound T S (Finset.union_comm T S) (fun a ha b hb h => hCut b hb a ha h.symm)
  let A := apexShoreSupport G u w S
  let B := apexShoreSupport G p q T
  let D := S.filter (G.Adj w)
  let E := T.filter (G.Adj q)
  let K := G.edgeFinset ∩ A.sym2
  let L := G.edgeFinset ∩ B.sym2
  obtain ⟨hD₁, hD₂, hDno, P₀, iP, hP, hPE⟩ := separator_shore_double_data hV huw S
    huS hwS ⟨y, fun h => Finset.disjoint_left.mp hDis h hy, hOutside (Or.inr hy)⟩ hBS hUS
  have hBT' : ∀ x ∈ T, ∀ y, G.Adj x y → y ∈ T ∨ y = p ∨ y = q :=
    fun x hx y h => (hBT x hx y h).imp_right (hSame y).mpr
  obtain ⟨hE₁, hE₂, hEno, Q, iQ, hQ, hQE⟩ := separator_shore_double_data hV hpq T
    hpT hqT ⟨x, fun h => Finset.disjoint_left.mp hDis hx h,
      fun h => hpS (h ▸ hx), fun h => hqS (h ▸ hx)⟩ hBT' hPT
  change 1 ≤ D.card at hD₁
  change D.card ≤ 2 at hD₂
  change D.card = 2 → ¬ G.Adj u w at hDno
  change 1 ≤ E.card at hE₁
  change E.card ≤ 2 at hE₂
  change E.card = 2 → ¬ G.Adj p q at hEno
  let _ : DecidableRel P₀.Adj := iP
  let _ : DecidableRel Q.Adj := iQ
  change P₀.edgeFinset.card = 2 * K.card at hPE
  change Q.edgeFinset.card = 2 * L.card at hQE
  have hOrdS : n ≤ 2 * A.card - 1 := by
    by_contra! h
    exact @hV.2 _ h P₀ iP hP
  have hOrdT : n ≤ 2 * B.card - 1 := by
    by_contra! h
    exact @hV.2 _ h Q iQ hQ
  have hN : n = S.card + T.card + 2 := by
    have he := congrArg Finset.card hPart
    rw [Finset.card_union_of_disjoint hDis, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair huw] at he
    have hu : ({u,w} : Finset (Fin n)).card ≤ n := by
      simpa using Finset.card_le_univ ({u,w} : Finset (Fin n))
    rw [Finset.card_pair huw] at hu
    omega
  have hSupport (C : Finset (Fin n)) {a b : Fin n} (hab : a ≠ b) (hac : a ∉ C) (hbc : b ∉ C) :
      (apexShoreSupport G a b C).card =
        C.card + if 2 ≤ (C.filter (G.Adj b)).card then 2 else 1 := by
    unfold apexShoreSupport
    by_cases h : 2 ≤ (C.filter (G.Adj b)).card
    · have hac' : a ∉ insert b C := by simp [hab, hac]
      simp only [h, ite_true, Finset.card_insert_of_notMem hac', Finset.card_insert_of_notMem hbc]
    · simp only [h, ite_false, Finset.card_insert_of_notMem hac]
  have hA : A.card = S.card + if 2 ≤ D.card then 2 else 1 := hSupport S huw huS hwS
  have hB : B.card = T.card + if 2 ≤ E.card then 2 else 1 := hSupport T hpq hpT hqT
  have hOneNotBoth : ¬ (D.card = 1 ∧ E.card = 1) := by
    rintro ⟨hD, hE⟩
    simp [hD] at hA
    simp [hE] at hB
    omega
  have hNoUW : ¬ G.Adj u w := by
    by_cases hD : D.card = 2
    · exact hDno hD
    · have h := hEno (by by_contra! hE; exact hOneNotBoth ⟨by omega, by omega⟩)
      rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact fun he => h he.symm
  have hMemSupport {C : Finset (Fin n)} {v a b : Fin n}
      (hv : v ∈ apexShoreSupport G a b C) : v = a ∨ v = b ∨ v ∈ C := by
    unfold apexShoreSupport at hv
    split at hv
    · simpa using hv
    · exact (Finset.mem_insert.mp hv).imp_right Or.inr
  have hCommon {v : Fin n} (hA : v ∈ A) (hB : v ∈ B) : v = u ∨ v = w := by
    rcases hMemSupport hA with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rcases hMemSupport hB with h' | h' | h'
      · exact (hSame v).mp (Or.inl h')
      · exact (hSame v).mp (Or.inr h')
      · exact (Finset.disjoint_left.mp hDis h h').elim
  have hEdgeDis : Disjoint K L := by
    apply Finset.disjoint_left.mpr
    intro e
    refine Sym2.ind (fun a b ha hb => ?_) e
    obtain ⟨hG', hK⟩ := Finset.mem_inter.mp ha
    obtain ⟨_, hL⟩ := Finset.mem_inter.mp hb
    obtain ⟨haK, hbK⟩ := Finset.mk_mem_sym2_iff.mp hK
    obtain ⟨haL, hbL⟩ := Finset.mk_mem_sym2_iff.mp hL
    have hab : G.Adj a b := G.mem_edgeFinset.mp hG'
    rcases hCommon haK haL with rfl | rfl <;> rcases hCommon hbK hbL with rfl | rfl
    · exact hab.ne rfl
    · exact hNoUW hab
    · exact hNoUW hab.symm
    · exact hab.ne rfl
  have hEdgePlus (C R : Finset (Fin n)) {a b a' b' : Fin n} (hCR : Disjoint C R)
      (hab : a ≠ b) (hbC : b ∉ C) (ha'C : a' ∉ C) (hb'C : b' ∉ C)
      (h₁ : (C.filter (G.Adj b)).card = 1) :
      ∃ e ∈ G.edgeFinset,
        e ∉ (G.edgeFinset ∩ (apexShoreSupport G a b C).sym2) ∧
        e ∉ (G.edgeFinset ∩ (apexShoreSupport G a' b' R).sym2) := by
    have hn : (C.filter (G.Adj b)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hn
    have hC' := (Finset.mem_filter.mp hz).1
    refine ⟨s(b,z), G.mem_edgeFinset.mpr (Finset.mem_filter.mp hz).2, ?_, ?_⟩
    · intro h
      have hm := (Finset.mk_mem_sym2_iff.mp (Finset.mem_inter.mp h).2).1
      simp [apexShoreSupport, h₁, hab.symm, hbC] at hm
    · intro h
      have hm := (Finset.mk_mem_sym2_iff.mp (Finset.mem_inter.mp h).2).2
      rcases hMemSupport hm with h | h | h
      · exact ha'C (h ▸ hC')
      · exact hb'C (h ▸ hC')
      · exact Finset.disjoint_left.mp hCR hC' h
  have hKle : K ⊆ G.edgeFinset := Finset.inter_subset_left
  have hLle : L ⊆ G.edgeFinset := Finset.inter_subset_left
  have hExtra {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) (hek : e ∉ K) (hel : e ∉ L) :
      K.card + L.card + 1 ≤ G.edgeFinset.card := by
    have heU : e ∉ K ∪ L := by simp [hek, hel]
    have hsub : insert e (K ∪ L) ⊆ G.edgeFinset := by
      exact Finset.insert_subset_iff.mpr ⟨he, Finset.union_subset hKle hLle⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem heU, Finset.card_union_of_disjoint hEdgeDis] at hle
  have hD2 : D.card = 2 := by
    by_contra! hD
    have hd : D.card = 1 := by omega
    have he : E.card = 2 := by by_contra! hE; exact hOneNotBoth ⟨hd, by omega⟩
    simp [hd] at hA
    simp [he] at hB
    obtain ⟨e, hem, hek, hel⟩ := hEdgePlus S T hDis huw hwS hpS hqS hd
    have h₀ := hExtra hem hek hel
    have h₁ := minimum_edges_at_same_order hG P₀ (by omega : 2 * A.card - 1 = n) hP
    have h₂ := minimum_edges_at_same_order hG Q (by omega : 2 * B.card - 1 = n) hQ
    omega
  have hE2 : E.card = 2 := by
    by_contra! hE
    have he : E.card = 1 := by omega
    simp [hD2] at hA
    simp [he] at hB
    obtain ⟨e, hem, hel, hek⟩ := hEdgePlus T S hDis.symm hpq hqT huT hwT he
    have h₀ := hExtra hem hek hel
    have h₁ := minimum_edges_at_same_order hG P₀ (by omega : 2 * A.card - 1 = n) hP
    have h₂ := minimum_edges_at_same_order hG Q (by omega : 2 * B.card - 1 = n) hQ
    omega
  simp [hD2] at hA
  simp [hE2] at hB
  exact ⟨hNoUW, hD2, hE2, by omega, by omega⟩

/-- At a bipartizing apex, both shores meet the local high-contact
hypothesis. Their orders differ by exactly one because the whole
order is odd. The other separator vertex has degree four. -/
theorem lex_minimum_apex_two_vertex_separator_profile {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsMinimalErdosGyarfasCounterexample G)
    {u w : Fin n} (huw : u ≠ w) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y)
    (S T : Finset (Fin n)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hDis : Disjoint S T) (hPart : S ∪ T = Finset.univ \ {u,w})
    (hCut : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    ¬ G.Adj u w ∧ G.degree w = 4 ∧
      (S.filter (G.Adj w)).card = 2 ∧ (T.filter (G.Adj w)).card = 2 ∧
      (S.card + 1 = T.card ∨ T.card + 1 = S.card) := by
  classical
  have hV : IsVertexMinimalErdosGyarfasCounterexample G := ⟨hG.1, hG.2.1⟩
  have hOutside {x : Fin n} (hx : x ∈ S ∨ x ∈ T) : x ≠ u ∧ x ≠ w := by
    have he := Finset.mem_union.mpr hx
    rw [hPart] at he
    simpa using he
  have hBound (A B : Finset (Fin n)) (hAB : A ∪ B = S ∪ T)
      (hNo : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
      ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y = u ∨ y = w := by
    intro x hx y hy
    by_cases hu : y = u
    · exact Or.inr (Or.inl hu)
    by_cases hw : y = w
    · exact Or.inr (Or.inr hw)
    have he : y ∈ A ∪ B := by rw [hAB, hPart]; simp [hu, hw]
    exact Or.inl ((Finset.mem_union.mp he).resolve_right (fun hm => hNo x hx y hm hy))
  have hSupport (A : Finset (Fin n)) (hA : A.Nonempty)
      (hu : u ∉ A) (hw : w ∉ A)
      (hBA : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y = u ∨ y = w) :
      3 ≤ (A.filter (G.Adj u)).card := by
    have hP := (vertex_minimum_apex_two_vertex_shore_contacts hV huw A hA hu hw hBA c hc).1 false
    exact hP.trans (Finset.card_le_card (fun x hx => by
      obtain ⟨h, h', _⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h, h'⟩))
  have hUS := hSupport S hS (fun h => (hOutside (Or.inl h)).1 rfl)
    (fun h => (hOutside (Or.inl h)).2 rfl) (hBound S T rfl hCut)
  have hUT := hSupport T hT (fun h => (hOutside (Or.inr h)).1 rfl)
    (fun h => (hOutside (Or.inr h)).2 rfl) (hBound T S (Finset.union_comm T S)
      (fun x hx y hy h => hCut y hy x hx h.symm))
  obtain ⟨hNoUW, hD2, hE2, hLeS, hLeT⟩ :=
    lex_minimum_two_vertex_separator_local_high_profile hG huw (Or.inl ⟨rfl, rfl⟩)
      S T hS hT hDis hPart hCut hUS hUT
  let D := S.filter (G.Adj w)
  let E := T.filter (G.Adj w)
  change D.card = 2 at hD2
  change E.card = 2 at hE2
  have hW : G.neighborFinset w = D ∪ E := by
    ext v
    rw [G.mem_neighborFinset]
    constructor
    · intro ha
      have hvw : v ≠ w := ha.ne.symm
      have hvu : v ≠ u := fun h => hNoUW (h ▸ ha).symm
      have hm : v ∈ S ∪ T := by rw [hPart]; simp [hvu, hvw]
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hm).imp
        (fun h => Finset.mem_filter.mpr ⟨h, ha⟩) (fun h => Finset.mem_filter.mpr ⟨h, ha⟩))
    · intro h
      exact (Finset.mem_union.mp h).elim (fun h => (Finset.mem_filter.mp h).2)
        (fun h => (Finset.mem_filter.mp h).2)
  have hDE : Disjoint D E := hDis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hDegree : G.degree w = 4 := by
    rw [← G.card_neighborFinset_eq_degree, hW, Finset.card_union_of_disjoint hDE, hD2, hE2]
  have hN : n = S.card + T.card + 2 := by
    have he := congrArg Finset.card hPart
    rw [Finset.card_union_of_disjoint hDis, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair huw] at he
    have hu : ({u,w} : Finset (Fin n)).card ≤ n := by
      simpa using Finset.card_le_univ ({u,w} : Finset (Fin n))
    rw [Finset.card_pair huw] at hu
    omega
  obtain ⟨r, hr⟩ := vertex_minimum_bipartizing_apex_order_odd hV u c hc
  exact ⟨hNoUW, hDegree, hD2, hE2, by omega⟩

/-- An edge-minimum graph with just one possible high-degree vertex
cannot have a two-vertex separator if that vertex bipartizes it. -/
theorem lex_minimum_unique_high_apex_no_two_vertex_separator {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsMinimalErdosGyarfasCounterexample G)
    (u : Fin n) (c : Fin n → Bool)
    (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y)
    (hCubic : ∀ x ≠ u, G.degree x = 3)
    {a b : Fin n} (hab : a ≠ b) (S T : Finset (Fin n))
    (hS : S.Nonempty) (hT : T.Nonempty) (hDis : Disjoint S T)
    (hPart : S ∪ T = Finset.univ \ {a,b})
    (hCut : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) : False := by
  classical
  have hV : IsVertexMinimalErdosGyarfasCounterexample G := ⟨hG.1, hG.2.1⟩
  have hA := (vertex_minimum_apex_two_vertex_separator_structure hV u c hc hab S T
    hS hT hDis hPart hCut).1
  rcases hA with h | h
  · subst a
    have hW := (lex_minimum_apex_two_vertex_separator_profile hG hab c hc S T
      hS hT hDis hPart hCut).2.1
    have hd := hCubic b hab.symm
    omega
  · subst b
    have hP : S ∪ T = Finset.univ \ {u,a} := by
      rw [hPart, Finset.pair_comm]
    have hW := (lex_minimum_apex_two_vertex_separator_profile hG hab.symm c hc S T
      hS hT hDis hP hCut).2.1
    have hd := hCubic a hab
    omega

/-- A minimum apex-bipartite counterexample has no one-vertex
separator. This assertion requires no edge-count tie breaking. -/
theorem vertex_minimum_apex_no_one_vertex_separator {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G) (u a : Fin n)
    (c : Fin n → Bool) (hc : ∀ x y, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y)
    (S T : Finset (Fin n)) (hS : S.Nonempty) (hT : T.Nonempty) (hDis : Disjoint S T)
    (hPart : S ∪ T = Finset.univ.erase a)
    (hCut : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) : False := by
  classical
  have hOut {x : Fin n} (hx : x ∈ S ∨ x ∈ T) : x ≠ a := by
    have h := Finset.mem_union.mpr hx
    rw [hPart] at h
    exact (Finset.mem_erase.mp h).1
  by_cases he : a = u
  · subst a
    obtain ⟨b, hb⟩ := hT
    have hbU := hOut (Or.inr hb)
    have huS : u ∉ S := fun h => hOut (Or.inl h) rfl
    have hbS : b ∉ S := fun h => Finset.disjoint_left.mp hDis h hb
    have hBS (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : G.Adj x y) : y ∈ S ∨ y = u := by
      by_cases ey : y = u
      · exact Or.inr ey
      · have h : y ∈ S ∪ T := by rw [hPart]; simp [ey]
        exact Or.inl ((Finset.mem_union.mp h).resolve_right (fun h => hCut x hx y h hy))
    let B := insert u S
    have hBlt : B.card < n := order_lt_of_vertex_outside (x := b) (by simp [B, hbU, hbS])
    apply smaller_shore_has_low_vertex hG B ⟨u, by simp [B]⟩ hBlt
    intro v
    rcases Finset.mem_insert.mp v.2 with hv | hv
    · have hContact := (vertex_minimum_apex_two_vertex_shore_contacts hG hbU.symm S hS huS hbS
        (fun x hx y h => (hBS x hx y h).imp_right Or.inl) c hc).1 false
      rw [induced_degree_at, hv]
      exact hContact.trans (Finset.card_le_card fun y hy => by
        obtain ⟨hyS, hyG, _⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hyG, Finset.mem_insert_of_mem hyS⟩)
    · rw [degree_induce_eq_full_neighbors G v]
      · exact hG.1.2.1 v.1
      · intro y h
        exact Finset.mem_insert.mpr (hBS v.1 hv y h).symm
  · have hSame (C R : Finset (Fin n)) (hCR : C ∪ R = S ∪ T) (hCS : u ∈ C)
        (hRN : R.Nonempty) (hCD : Disjoint C R)
        (hRC : ∀ x ∈ C, ∀ y ∈ R, ¬ G.Adj x y) : False := by
      have hPos : (G.neighborFinset u).card ≥ 3 := by
        rw [G.card_neighborFinset_eq_degree]
        exact hG.1.2.1 u
      have hn : (G.neighborFinset u |>.erase a).Nonempty := by
        have he' := Finset.card_insert_le a ((G.neighborFinset u).erase a)
        have hs : G.neighborFinset u ⊆ insert a ((G.neighborFinset u).erase a) := by
          intro y hy
          by_cases e : y = a
          · exact Finset.mem_insert.mpr (Or.inl e)
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e, hy⟩)
        have hC := Finset.card_le_card hs
        exact Finset.card_pos.mp (by omega)
      obtain ⟨b, hb⟩ := hn
      obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb
      have hab : G.Adj u b := (G.mem_neighborFinset _ _).mp hb
      have hbC : b ∈ C := by
        have he' : b ∈ C ∪ R := by rw [hCR, hPart]; simp [hba]
        exact (Finset.mem_union.mp he').resolve_right (fun hr => hRC u hCS b hr hab)
      have hD : (C.erase b).Nonempty := ⟨u, Finset.mem_erase.mpr ⟨hab.ne, hCS⟩⟩
      have hEq : C.erase b ∪ R = Finset.univ \ {a,b} := by
        ext x
        by_cases hx : x = b
        · subst x
          have hr : b ∉ R := fun hr => Finset.disjoint_left.mp hCD hbC hr
          simp [hr]
        · have hh := congrArg (fun F => x ∈ F) (hCR.trans hPart)
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true] at hh ⊢
          simp [hx, hh]
      have hA := (vertex_minimum_apex_two_vertex_separator_structure hG u c hc hba.symm
        (C.erase b) R hD hRN (hCD.mono_left (Finset.erase_subset b C)) hEq
        (fun x hx y hy => hRC x (Finset.mem_of_mem_erase hx) y hy)).1
      exact hA.elim (fun h => he h.symm) hab.ne
    have hu' : u ≠ a := fun h => he h.symm
    have hU : u ∈ S ∪ T := by rw [hPart]; simp [hu']
    rcases Finset.mem_union.mp hU with h | h
    · exact hSame S T rfl h hT hDis hCut
    · exact hSame T S (Finset.union_comm T S) h hS hDis.symm
        (fun x hx y hy h => hCut y hy x hx h.symm)

/-- Order minimality alone excludes a separation with no boundary. -/
theorem vertex_minimum_no_empty_separator {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample G)
    (S T : Finset (Fin n)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hDis : Disjoint S T) (hPart : S ∪ T = Finset.univ)
    (hCut : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) : False := by
  classical
  obtain ⟨t, ht⟩ := hT
  have hSlt : S.card < n := order_lt_of_vertex_outside (x := t) (fun h => Finset.disjoint_left.mp hDis h ht)
  apply smaller_shore_has_low_vertex hG S hS hSlt
  intro x
  rw [degree_induce_eq_full_neighbors G x]
  · exact hG.1.2.1 x.1
  · intro y h
    have hm : y ∈ S ∪ T := by rw [hPart]; simp
    exact (Finset.mem_union.mp hm).resolve_right (fun hT => hCut x.1 x.2 y hT h)

end TruthMines.ErdosGyarfasPowerTwoCycles
