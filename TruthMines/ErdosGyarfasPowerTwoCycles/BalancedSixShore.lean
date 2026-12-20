import TruthMines.ErdosGyarfasPowerTwoCycles.FanoShoreLabels
import TruthMines.ErdosGyarfasPowerTwoCycles.RoundedPairingDeficit
import TruthMines.ErdosGyarfasPowerTwoCycles.ShoreStarRemoval

/-! Balanced six-deficit shores reduce to much smaller two-defect graphs. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

private theorem shore_filter_card {V : Type*} (X : Finset V)
    (p : V → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x : ↥X => p x.1).card = (X.filter p).card := by
  refine Finset.card_bij (fun x _ => x.1)
    (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
  obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
  exact ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

private theorem sum_subshore {V : Type*} {D X : Finset V} (hDX : D ⊆ X)
    (g : ↥X → ℕ) (hZero : ∀ x : ↥X, x.1 ∉ D → g x = 0) :
    (∑ x : ↥X, g x) = ∑ d : ↥D, g (shoreOrdinaryEmbedding hDX d) := by
  classical
  let e := shoreOrdinaryEmbedding hDX
  symm
  have h := Finset.sum_preimage e (Finset.univ : Finset ↥X) e.injective.injOn g
    (fun x _ hx => hZero x (fun h => hx ⟨⟨x.1, h⟩, Subtype.ext rfl⟩))
  simpa only [Finset.preimage_univ] using h

private theorem fanoDot_smul (f r : FanoCube) (a : ZMod 2) :
    fanoDot f (a • r) = a * fanoDot f r := by
  simp only [fanoDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem fano_selected_rows_nonzero {B : Type*} [Fintype B] [DecidableEq B]
    (L : (B → ZMod 2) →ₗ[ZMod 2] FanoCube) (hS : Function.Surjective L)
    (f : FanoCube) (hf : f ≠ 0) : (fun y => fanoDot f (L (Pi.single y 1))) ≠ 0 := by
  intro hzero
  obtain ⟨w, hw⟩ := fanoDot_has_one f hf
  obtain ⟨z, hz⟩ := hS w
  have hRep : z = ∑ y : B, z y • Pi.single y (1 : ZMod 2) := by
    funext y
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hOne : (1 : ZMod 2) = 0 := by
    calc
      (1 : ZMod 2) = fanoDot f w := hw.symm
      _ = ∑ y : B, z y * fanoDot f (L (Pi.single y 1)) := by
        rw [← hz]
        conv_lhs => rw [hRep]
        rw [map_sum, fanoDot_sum]
        simp_rw [map_smul, fanoDot_smul]
      _ = 0 := by
        have hz' (y : B) : fanoDot f (L (Pi.single y 1)) = 0 := congrFun hzero y
        simp [hz']
  exact one_ne_zero hOne

/-- Apart from the two possible smaller orders, a balanced six-deficit
dyadic-free bipartite shore in the indicated order range
produces a dyadic-free graph on at most a third as many vertices
(rounding up), cubic except at exactly two degree-two vertices. -/
theorem vertex_minimum_balanced_six_shore_to_two_defects {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hOrder : 2 * Fintype.card V + 4 < 3 * n) (hLarge : 10 ≤ Fintype.card V)
    (hNo : ¬ HasPowerOfTwoCycle H) (hMin : ∀ v, 2 ≤ H.degree v) (hMax : ∀ v, H.degree v ≤ 3)
    (c : V → Bool) (hc : ∀ a b, H.Adj a b → c a ≠ c b)
    (hThree : ∀ i : Bool, (Finset.univ.filter fun v => c v = i ∧ H.degree v = 2).card = 3) :
    ∃ (S : Finset V) (J : SimpleGraph ↥S) (_ : DecidableRel J.Adj),
      3 * S.card ≤ Fintype.card V + 2 ∧ ¬ HasPowerOfTwoCycle J ∧
      ∃ a b, a ≠ b ∧ J.degree a = 2 ∧ J.degree b = 2 ∧
        ∀ v, v ≠ a → v ≠ b → J.degree v = 3 := by
  classical
  let X := Finset.univ.filter fun v => c v = false
  let Y := Finset.univ.filter fun v => c v = true
  let A := X.filter fun v => H.degree v = 3
  let D := X.filter fun v => H.degree v = 2
  let E := Y.filter fun v => H.degree v = 2
  have hAX : A ⊆ X := Finset.filter_subset _ _
  have hDX : D ⊆ X := Finset.filter_subset _ _
  have hEY : E ⊆ Y := Finset.filter_subset _ _
  let dX := shoreOrdinaryEmbedding hDX
  let dY := shoreOrdinaryEmbedding hEY
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    have he := ((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2
    contradiction
  have hUnion : X ∪ Y = Finset.univ := by ext v; cases h : c v <;> simp [X, Y, h]
  have hN : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hXY, hUnion, Finset.card_univ]
  have hB : H.IsBipartiteWith (X : Set V) (Y : Set V) := by
    refine ⟨Set.disjoint_left.mpr (Finset.disjoint_left.mp hXY), ?_⟩
    intro v w h
    have he := hc v w h
    cases hv : c v <;> cases hw : c w <;> simp_all [X, Y]
  have hDC : D.card = 3 := by
    simpa only [D, X, Finset.filter_filter, and_comm] using hThree false
  have hEC : E.card = 3 := by
    simpa only [E, Y, Finset.filter_filter, and_comm] using hThree true
  have hPart : A ∪ D = X := by
    ext v
    have hh := hMin v
    have hl := hMax v
    by_cases e : H.degree v = 2
    · simp [A, D, e]
    · simp [A, D, show H.degree v = 3 by omega]
  have hAandD : Disjoint A D := Finset.disjoint_left.mpr (fun v ha hd =>
    by have ha' := (Finset.mem_filter.mp ha).2; have hd' := (Finset.mem_filter.mp hd).2; omega)
  have hAC : A.card + 3 = X.card := by rw [← hDC, ← Finset.card_union_of_disjoint hAandD, hPart]
  have hDef : subcubicDeficit H = 6 := by
    rw [subcubicDeficit, ← hUnion, Finset.sum_union hXY,
      subcubic_deficit_on_set_eq_degree_two_count H X (fun v _ => hMin v) (fun v _ => hMax v),
      subcubic_deficit_on_set_eq_degree_two_count H Y (fun v _ => hMin v) (fun v _ => hMax v)]
    exact congrArg₂ (· + ·) hDC hEC
  have hEq : X.card = Y.card := by
    have hSX := shore_degree_sum_add_count_two H X (fun v _ => hMin v)
    have hSY := shore_degree_sum_add_count_two H Y (fun v _ => hMin v)
    have hSum := H.isBipartiteWith_sum_degrees_eq (s := X) (t := Y) hB
    have hE0 (F : Finset V) : shoreExcess H F = 0 := by
      apply Finset.sum_eq_zero
      exact fun v _ => Nat.sub_eq_zero_of_le (hMax v)
    rw [hE0, add_zero] at hSX hSY
    change _ + D.card = _ at hSX
    change _ + E.card = _ at hSY
    omega
  have hOutY (y : V) (hy : y ∈ Y) : y ∉ X := Finset.disjoint_right.mp hXY hy
  have hOutX (x : V) (hx : x ∈ X) : x ∉ Y := Finset.disjoint_left.mp hXY hx
  let P (x : ↥X) : Finset ↥Y := Finset.univ.filter fun y => H.Adj x.1 y.1
  have hAdj (x : ↥X) (y : ↥Y) : y ∈ P x ↔ H.Adj x.1 y.1 := by simp [P]
  have hPX (x : ↥X) : (P x).card = H.degree x.1 := by
    change (Finset.univ.filter fun y : ↥Y => H.Adj x.1 y.1).card = H.degree x.1
    simpa only [H.adj_comm] using card_bipartite_incidence_row hB.symm x
  have hPY (y : ↥Y) : (reverseIncidence P y).card = H.degree y.1 := by
    have he : reverseIncidence P y = Finset.univ.filter fun x : ↥X => H.Adj x.1 y.1 := by
      ext x
      simp [reverseIncidence, hAdj]
    rw [he, card_bipartite_incidence_row hB y]
  have hVY (y : ↥Y) : incidenceValence P y = H.degree y.1 := hPY y
  have hVX (x : ↥X) : incidenceValence (reverseIncidence P) x = H.degree x.1 := by
    unfold incidenceValence
    simp only [reverseIncidence, Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_univ_mem]
    exact hPX x
  have hOrd (x : ↥A) : (P (shoreOrdinaryEmbedding hAX x)).card = 3 :=
    (hPX _).trans (Finset.mem_filter.mp x.2).2
  have hPort (x : ↥X) (hx : x.1 ∉ A) : (P x).card = 2 := by
    have h3 : H.degree x.1 ≠ 3 := fun h => hx (Finset.mem_filter.mpr ⟨x.2, h⟩)
    have h₁ := hMin x.1
    have h₂ := hMax x.1
    rw [hPX]
    omega
  have hNumX : (Finset.univ.filter fun x => (P x).card = 2).card = 3 := by
    simp_rw [hPX]
    exact (shore_filter_card X _).trans hDC
  have hNumY : (Finset.univ.filter fun y => (reverseIncidence P y).card = 2).card = 3 := by
    simp_rw [hPY]
    exact (shore_filter_card Y _).trans hEC
  have hAdjN (y : ↥Y) (x : ↥X) : x ∈ reverseIncidence P y ↔ H.Adj x.1 y.1 := by
    simp [reverseIncidence, hAdj]
  obtain ⟨G', iG', hLex⟩ := exists_lex_minimum_at_vertex_minimum_order hG
  let _ : DecidableRel G'.Adj := iG'
  have hBounds : 4 * X.card + 4 < 3 * n ∧ 4 * Y.card + 4 < 3 * n := by omega
  obtain ⟨L, hSurj, hKer, hCol, hUnit, hOmit⟩ := counterexample_has_fano_shore_quotient hLex hNo
    hAX hOutY (by omega) (by omega) P
    (fun y => (hPY y).trans_le (hMax y.1)) (fun _ _ h => (hAdj _ _).mp h) hOrd hPort
  let r (y : ↥Y) := L (Pi.single y 1)
  let o (x : ↥X) := L (boundaryIncidenceColumn (P x))
  have hDnot (d : ↥D) : (dX d).1 ∉ A := by
    exact (Finset.disjoint_right.mp hAandD d.2)
  let I := ↥D ⊕ ↥E
  let bLabel : I → FanoCube := Sum.elim (fun d => o (dX d)) (fun e => r (dY e))
  have hI : Fintype.card I = Fintype.card (Fin 6) := by simp [I, hDC, hEC]
  let e6 : I ≃ Fin 6 := Fintype.equivOfCardEq hI
  let bl (i : Fin 6) := bLabel (e6.symm i)
  have hbl (i : Fin 6) : bl i ≠ 0 := by
    change bLabel (e6.symm i) ≠ 0
    cases he : e6.symm i with
    | inl d => exact hOmit _ (hDnot d)
    | inr e => exact hUnit _
  have h6 (f : FanoCube) : fanoBoundaryWeight bl f =
      (∑ d : ↥D, if fanoDot f (o (dX d)) = 1 then (1 : ℕ) else 0) +
        ∑ e : ↥E, if fanoDot f (r (dY e)) = 1 then (1 : ℕ) else 0 := by
    rw [fanoBoundaryWeight, Finset.card_filter]
    have hRe : (∑ i : Fin 6, if fanoDot f (bl i) = 1 then (1 : ℕ) else 0) =
        ∑ i : I, if fanoDot f (bLabel i) = 1 then (1 : ℕ) else 0 :=
      Fintype.sum_equiv e6.symm _ _ (fun _ => rfl)
    rw [hRe, Fintype.sum_sum_type]
    rfl
  rcases fano_boundary_weight_le_two_or_injective bl hbl with ⟨f, hf, hPay⟩ | hInj
  · let s (y : ↥Y) := fanoDot f (r y)
    have hsn : s ≠ 0 := fano_selected_rows_nonzero L hSurj f (Finset.mem_erase.mp hf).1
    have hResp (x : ↥X) : incidenceRows P s x = fanoDot f (o x) := by
      change (∑ y ∈ P x, s y) = fanoDot f (L (boundaryIncidenceColumn (P x)))
      rw [boundaryIncidenceColumn, map_sum, fanoDot_sum]
    have hOdd : (Finset.univ.filter fun x => incidenceRows P s x ≠ 0).card =
        ∑ d : ↥D, if fanoDot f (o (dX d)) = 1 then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
      simp_rw [hResp, (by decide : ∀ b : ZMod 2, b ≠ 0 ↔ b = 1)]
      apply sum_subshore hDX
      intro x hx
      have h3 : H.degree x.1 = 3 := by
        have h2 : H.degree x.1 ≠ 2 := fun h => hx (Finset.mem_filter.mpr ⟨x.2, h⟩)
        have hL := hMin x.1
        have hU := hMax x.1
        omega
      have ax : x.1 ∈ A := Finset.mem_filter.mpr ⟨x.2, h3⟩
      have he : o x = 0 := hCol ⟨x.1, ax⟩
      simp [he, fanoDot]
    have hLoss : (∑ y ∈ Finset.univ.filter (fun y => s y = 1), (3 - incidenceValence P y)) =
        ∑ e : ↥E, if fanoDot f (r (dY e)) = 1 then (1 : ℕ) else 0 := by
      rw [Finset.sum_filter]
      have he (y : ↥Y) : (if s y = 1 then 3 - incidenceValence P y else 0) =
          if y.1 ∈ E then (if fanoDot f (r y) = 1 then 1 else 0) else 0 := by
        by_cases hy : y.1 ∈ E
        · simp [s, hy, hVY y, (Finset.mem_filter.mp hy).2]
        · have hh : H.degree y.1 ≠ 2 := fun h => hy (Finset.mem_filter.mpr ⟨y.2, h⟩)
          have hL := hMin y.1
          have hU := hMax y.1
          simp [hy, hVY y, show H.degree y.1 = 3 by omega]
      simp_rw [he]
      have hSub := sum_subshore hEY
        (fun y : ↥Y => if y.1 ∈ E then (if fanoDot f (r y) = 1 then (1 : ℕ) else 0) else 0)
        (fun y hy => by simp [hy])
      rw [hSub]
      apply Finset.sum_congr rfl
      intro e _
      exact ite_eq_left e.2
    have hBudget := hPay
    rw [h6 f, ← hOdd, ← hLoss, add_comm] at hBudget
    obtain ⟨S, J, iJ, hs, hj, hExact⟩ := exists_two_defect_graph_of_parity_selection hLex hNo
      hOutX hBounds.1 P (fun x => (hPX x).trans_le (hMax x.1))
      (fun x y hy => ((hAdj x y).mp hy).symm)
      (fun y => (hVY y).trans_le (hMax y.1)) s hsn hBudget
    exact ⟨S, J, iJ, by omega, hj, hExact⟩
  · have hInjD : Function.Injective (fun d : ↥D => o (dX d)) := by
      intro a b he
      have hh : bLabel (Sum.inl a) = bLabel (Sum.inl b) := he
      have eq : bl (e6 (Sum.inl a)) = bl (e6 (Sum.inl b)) := by simpa [bl] using hh
      exact Sum.inl_injective (e6.injective (hInj eq))
    by_cases hOverlap : ∃ x : ↥D, ∃ y : ↥Y, o (dX x) = r y
    · obtain ⟨x, y, he⟩ := hOverlap
      obtain ⟨s, hs, hOnly, hResponse⟩ :=
        fano_shared_label_parity_selection hAX P L hKer (dX x) (hDnot x) y he
      have hsn : s ≠ 0 := by intro h; simp [h] at hs
      have hOdd : (Finset.univ.filter fun y => incidenceRows (reverseIncidence P) s y ≠ 0).card = 1 := by
        rw [hResponse]
        have heq : (Finset.univ.filter fun z : ↥Y => (Pi.single y 1 : ↥Y → ZMod 2) z ≠ 0) = {y} := by
          ext z
          by_cases h : z = y <;> simp [Pi.single_apply, h]
        rw [heq, Finset.card_singleton]
      have hLoss :
          (∑ z ∈ Finset.univ.filter (fun z => s z = 1), (3 - incidenceValence (reverseIncidence P) z)) ≤ 1 := by
        rw [Finset.sum_filter]
        have hle : (∑ z : ↥X, if s z = 1 then (3 - incidenceValence (reverseIncidence P) z) else 0) ≤
            ∑ z : ↥X, if z = dX x then (1 : ℕ) else 0 := by
          apply Finset.sum_le_sum
          intro z _
          by_cases hz : z = dX x
          · subst z
            have hz₂ : H.degree (dX x).1 = 2 := (Finset.mem_filter.mp x.2).2
            simp [hs, hVX, hz₂]
          · by_cases hv : s z = 1
            · have hz₃ := (Finset.mem_filter.mp (hOnly z hz hv)).2
              simp [hz, hv, hVX z, hz₃]
            · simp [hz, hv]
        simpa using hle
      have hBudget : (∑ z ∈ Finset.univ.filter (fun z => s z = 1),
          (3 - incidenceValence (reverseIncidence P) z)) +
          (Finset.univ.filter fun y => incidenceRows (reverseIncidence P) s y ≠ 0).card ≤ 2 := by omega
      obtain ⟨S, J, iJ, hSmall, hJNo, hExact⟩ := exists_two_defect_graph_of_parity_selection hLex hNo
        hOutY hBounds.2 (reverseIncidence P) (fun y => (hPY y).trans_le (hMax y.1))
        (fun y x h => (hAdjN y x).mp h) (fun x => (hVX x).trans_le (hMax x.1)) s hsn hBudget
      exact ⟨S, J, iJ, by omega, hJNo, hExact⟩
    · exfalso
      let U := Finset.univ.image r
      let O := Finset.univ.image (fun d : ↥D => o (dX d))
      have hDis : Disjoint U O := by
        apply Finset.disjoint_left.mpr
        intro w hw hwo
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hw
        obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hwo
        exact hOverlap ⟨d, y, hd.trans hy.symm⟩
      have hCover : U ∪ O = fanoFunctionals := by
        ext w
        constructor
        · intro hw
          apply Finset.mem_erase.mpr
          refine ⟨?_, Finset.mem_univ _⟩
          rcases Finset.mem_union.mp hw with hh | hh
          · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hh
            exact hUnit y
          · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hh
            exact hOmit _ (hDnot d)
        · intro hw
          have hw0 := (Finset.mem_erase.mp hw).1
          have hY' (y : ↥Y) : (reverseIncidence P y).card = 2 ∨ (reverseIncidence P y).card = 3 := by
            have h₁ := hMin y.1
            have h₂ := hMax y.1
            rw [hPY]
            omega
          rcases balanced_six_fano_labels_cover hG hNo hAX hXY (by omega) (by omega) P
            (fun _ _ h => (hAdj _ _).mp h) hOrd hPort hY' hNumX hNumY L hCol hUnit hOmit w hw0 with
            ⟨y, hy⟩ | ⟨x, hx, he⟩
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩))
          · have h2 : H.degree x.1 = 2 := (hPX x).symm.trans (hPort x hx)
            let d : ↥D := ⟨x.1, Finset.mem_filter.mpr ⟨x.2, h2⟩⟩
            exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, he⟩))
      have hO : O.card = 3 := by
        rw [Finset.card_image_of_injOn hInjD.injOn, Finset.card_univ, Fintype.card_coe, hDC]
      have hU : U.card = 4 := by
        have h7 : fanoFunctionals.card = 7 := by decide
        rw [← hCover, Finset.card_union_of_disjoint hDis, hO] at h7
        omega
      have hMany : A.Nonempty := Finset.card_pos.mp (by omega)
      let a₀ : ↥A := ⟨hMany.choose, hMany.choose_spec⟩
      let Z (a : ↥A) := (P (shoreOrdinaryEmbedding hAX a)).image r
      have hZ (a : ↥A) : (Z a).card = 3 ∧ (∑ w ∈ Z a, w) = 0 := by
        apply fano_line_of_three_entries (hOrd a) r (fun y _ => hUnit y)
        have h := hCol a
        rw [boundaryIncidenceColumn, map_sum] at h
        exact h
      have hZU (a : ↥A) : Z a ⊆ U := by
        intro w hw
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
      obtain ⟨w, hw, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by rw [(hZ a₀).1, hU]; decide : (Z a₀).card < U.card)
      obtain ⟨y, _, hyr⟩ := Finset.mem_image.mp hw
      have hLeaves (x : V) (ha : H.Adj y.1 x) : H.degree x = 2 := by
        have hx : x ∈ X := hB.mem_of_mem_adj' y.2 ha.symm
        have h₁ := hMin x
        have h₂ := hMax x
        by_contra hne
        let a : ↥A := ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩⟩
        have he := fano_line_unique_in_four (hZU a) (hZU a₀) hU.le
          (hZ a).1 (hZ a₀).1 (hZ a).2 (hZ a₀).2
        have hz : w ∈ Z a := Finset.mem_image.mpr ⟨y, (hAdj _ y).mpr ha.symm, hyr⟩
        exact hwn (he ▸ hz)
      have hAll (hy : H.degree y.1 = 3) (x : V) (hColor : c x ≠ c y.1)
          (hDegree : H.degree x < 3) : H.Adj y.1 x := by
        have hSub : H.neighborFinset y.1 ⊆ D := by
          intro z hz
          have ha := (H.mem_neighborFinset y.1 z).mp hz
          exact Finset.mem_filter.mpr ⟨hB.mem_of_mem_adj' y.2 ha.symm, hLeaves z ha⟩
        have he := Finset.eq_of_subset_of_card_le hSub (by rw [hDC, H.card_neighborFinset_eq_degree, hy])
        have hColorY : c y.1 = true := (Finset.mem_filter.mp y.2).2
        have hColorX : c x = false := by rw [hColorY] at hColor; cases hh : c x <;> simp_all
        have hL := hMin x
        have hxD : x ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hColorX⟩, by omega⟩
        exact (H.mem_neighborFinset y.1 x).mp (he.symm ▸ hxD)
      exact vertex_minimum_six_deficit_no_deficient_star hG hOrder hLarge hNo hMax c hc hDef y.1
        (by have h₁ := hMin y.1; have h₂ := hMax y.1; omega) hLeaves hAll


/-- The balanced side-deficit hypothesis in terms of boundary incidences.
A leaf or isolated vertex can be pruned without destroying the given
cycle and would leave an already excluded shore of total deficit at most
five. Thus degree two need not be assumed in the original shore. -/
theorem vertex_minimum_balanced_six_cyclic_shore_to_two_defects {n : ℕ}
    {Gmin : SimpleGraph (Fin n)} [DecidableRel Gmin.Adj]
    (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hOrder : 2 * Fintype.card V + 4 < 3 * n) (hLarge : 10 ≤ Fintype.card V)
    (hNo : ¬ HasPowerOfTwoCycle H) (hSub : ∀ v, H.degree v ≤ 3)
    (c : V → Bool) (hc : ∀ a b, H.Adj a b → c a ≠ c b)
    (hBalance : ∀ i : Bool, (∑ v ∈ Finset.univ.filter (fun v => c v = i), (3 - H.degree v)) = 3)
    {v : V} (p : H.Walk v v) (hp : p.IsCycle) :
    ∃ (S : Finset V) (J : SimpleGraph ↥S) (_ : DecidableRel J.Adj),
      3 * S.card ≤ Fintype.card V + 2 ∧ ¬ HasPowerOfTwoCycle J ∧
      ∃ a b, a ≠ b ∧ J.degree a = 2 ∧ J.degree b = 2 ∧
        ∀ v, v ≠ a → v ≠ b → J.degree v = 3 := by
  classical
  let X := Finset.univ.filter fun v => c v = false
  let Y := Finset.univ.filter fun v => c v = true
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro w hx hy
    have he := ((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2
    contradiction
  have hUnion : X ∪ Y = Finset.univ := by ext w; cases h : c w <;> simp [X, Y, h]
  have hDef : subcubicDeficit H = 6 := by
    rw [subcubicDeficit, ← hUnion, Finset.sum_union hXY]
    exact congrArg₂ (· + ·) (hBalance false) (hBalance true)
  have hMin (x : V) : 2 ≤ H.degree x := by
    by_contra! hx
    let W : Finset V := Finset.univ.erase x
    let K := H.induce (W : Set V)
    have hIn (y : V) (hy : y ∈ p.support) : y ∈ (W : Set V) := by
      have hne : y ≠ x := fun e => (not_lt_of_ge (degree_ge_two_on_cycle hp (e ▸ hy))) hx
      simp [W, hne]
    let q := p.induce (W : Set V) hIn
    let f := (SimpleGraph.Embedding.induce (G := H) (W : Set V)).toHom
    have he : q.map f = p := SimpleGraph.Walk.map_induce p hIn
    have hCycle : q.IsCycle := SimpleGraph.Walk.IsCycle.of_map (f := f) (he.symm ▸ hp)
    have hCardW : Fintype.card ↥(W : Set V) = Fintype.card V - 1 := by
      rw [← Set.toFinset_card, Finset.toFinset_coe,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    have hKSub (z : ↥(W : Set V)) : K.degree z ≤ 3 := by
      have he' : K.degree z + (if H.Adj z.1 x then 1 else 0) = H.degree z.1 :=
        degree_induce_erase_one H x z
      have hh := hSub z.1
      omega
    have hKDef : subcubicDeficit K < subcubicDeficit H :=
      subcubicDeficit_induce_erase_low_lt H x (by omega)
    have hSmallK : subcubicDeficit K ≤ 5 := by omega
    exact vertex_minimum_excludes_subcubic_bipartite_small_deficit_of_order hG (by omega)
      (no_powerOfTwoCycle_induce hNo) hKSub (fun z => c z.1) (fun a b h => hc a.1 b.1 h)
      (Or.inl hSmallK) q hCycle
  have hThree (i : Bool) : (Finset.univ.filter fun x => c x = i ∧ H.degree x = 2).card = 3 := by
    have he := subcubic_deficit_on_set_eq_degree_two_count H (Finset.univ.filter (fun x => c x = i))
      (fun x _ => hMin x) (fun x _ => hSub x)
    simpa only [Finset.filter_filter, and_comm] using he.symm.trans (hBalance i)
  exact vertex_minimum_balanced_six_shore_to_two_defects hG hOrder hLarge hNo hMin hSub c hc hThree

end TruthMines.ErdosGyarfasPowerTwoCycles
