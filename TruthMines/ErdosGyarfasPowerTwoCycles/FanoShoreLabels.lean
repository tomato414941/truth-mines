import TruthMines.ErdosGyarfasPowerTwoCycles.FanoBoundary
import TruthMines.ErdosGyarfasPowerTwoCycles.BipartiteShoreTheorem

/-! Binary quotient labels on a bipartite subcubic shore with
codimension three on its ordinary columns. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

/-- The inclusion of selected ordinary centres on a shore. -/
def shoreOrdinaryEmbedding {V : Type*} {A X : Finset V} (hAX : A ⊆ X) : ↥A ↪ ↥X :=
  ⟨fun a => ⟨a.1, hAX a.2⟩, fun _ _ h => Subtype.ext (congrArg (fun x : ↥X => x.1) h)⟩

/-- Keep only the ordinary columns of the incidence array. -/
noncomputable def shoreOrdinaryRows {V : Type*} [DecidableEq V] {A X Y : Finset V}
    (hAX : A ⊆ X) (P : ↥X → Finset ↥Y) : ↥Y → Finset ↥A :=
  restrictIncidence (shoreOrdinaryEmbedding hAX) (reverseIncidence P)

/-- The column with a one at every listed incident row. -/
def boundaryIncidenceColumn {B : Type*} [DecidableEq B] (S : Finset B) : B → ZMod 2 :=
  ∑ y ∈ S, Pi.single y 1

private theorem ordinary_incidence_column {V : Type*} [DecidableEq V] {A X Y : Finset V}
    (hAX : A ⊆ X) (P : ↥X → Finset ↥Y) (x : ↥A) :
    incidenceRows (shoreOrdinaryRows hAX P) (Pi.single x 1) =
      boundaryIncidenceColumn (P (shoreOrdinaryEmbedding hAX x)) := by
  classical
  rw [incidenceRows_of_single, boundaryIncidenceColumn]
  congr 1
  ext y
  simp [shoreOrdinaryRows, restrictIncidence, reverseIncidence]

/-- The codimension-three quotient annihilates every ordinary column and
no coordinate unit or omitted column. -/
theorem counterexample_has_fano_shore_quotient {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {H : SimpleGraph V} (hNo : ¬ HasPowerOfTwoCycle H)
    {A X Y : Finset V} (hAX : A ⊆ X) (hOut : ∀ y ∈ Y, y ∉ X)
    (hOrder : 4 * Y.card + 2 < 3 * n) (hCodim : Y.card = A.card + 3)
    (P : ↥X → Finset ↥Y) (hRow : ∀ y, (reverseIncidence P y).card ≤ 3)
    (hAdj : ∀ x y, y ∈ P x → H.Adj x.1 y.1)
    (hOrd : ∀ x : ↥A, (P (shoreOrdinaryEmbedding hAX x)).card = 3)
    (hPort : ∀ x : ↥X, x.1 ∉ A → (P x).card = 2) :
    ∃ L : (↥Y → ZMod 2) →ₗ[ZMod 2] FanoCube,
      Function.Surjective L ∧ L.ker = (incidenceRows (shoreOrdinaryRows hAX P)).range ∧
      (∀ x : ↥A, L (boundaryIncidenceColumn (P (shoreOrdinaryEmbedding hAX x))) = 0) ∧
      (∀ y : ↥Y, L (Pi.single y 1) ≠ 0) ∧
      ∀ x : ↥X, x.1 ∉ A → L (boundaryIncidenceColumn (P x)) ≠ 0 := by
  classical
  let e := shoreOrdinaryEmbedding hAX
  let R := shoreOrdinaryRows hAX P
  have hMem (y : ↥Y) (x : ↥A) : x ∈ R y ↔ y ∈ P (e x) := by
    simp [R, e, shoreOrdinaryRows, restrictIncidence, reverseIncidence]
  have hCap (y : ↥Y) : (R y).card ≤ 3 := by
    have hsub : (R y).map e ⊆ reverseIncidence P y := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      simp only [reverseIncidence, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hMem y a).mp ha
    have h := Finset.card_le_card hsub
    rw [Finset.card_map] at h
    exact h.trans (hRow y)
  have hVal (x : ↥A) : incidenceValence R x = 3 := by
    unfold incidenceValence
    simp_rw [hMem]
    rw [Finset.filter_univ_mem]
    exact hOrd x
  have adj (y : ↥Y) (x : ↥X) (h : x ∈ reverseIncidence P y) : H.Adj x.1 y.1 :=
    hAdj x y (Finset.mem_filter.mp h).2
  obtain ⟨hInj, hUnit⟩ := counterexample_incidence_injective_and_omits_units_of_order hG hNo
    (fun y hy ha => hOut y hy (hAX ha)) (Or.inr hOrder) R hCap
    (fun y x hx => hAdj (e x) y ((hMem y x).mp hx)) (fun x => (hVal x).ge)
  obtain ⟨L, hSurj, hKer⟩ := exists_binary_boundary_quotient 3 (incidenceRows R) hInj
    (by simpa only [Fintype.card_coe] using hCodim)
  refine ⟨L, hSurj, hKer, ?_, ?_, ?_⟩
  · intro x
    apply LinearMap.mem_ker.mp
    rw [hKer, ← ordinary_incidence_column]
    exact ⟨Pi.single x 1, rfl⟩
  · intro y he
    exact hUnit y (hKer ▸ LinearMap.mem_ker.mpr he)
  · intro x hx he
    have hV (z : ↥X) : incidenceValence (reverseIncidence P) z = (P z).card := by
      unfold incidenceValence
      simp only [reverseIncidence, Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_univ_mem]
    have hValOrd (a : ↥A) : 3 ≤ incidenceValence (reverseIncidence P) (e a) :=
      ((hV (e a)).trans (hOrd a)).ge
    have hValPort : 2 ≤ incidenceValence (reverseIncidence P) x :=
      ((hV x).trans (hPort x hx)).ge
    have hn : x ∉ Set.range e := fun ⟨a, ha⟩ => hx (ha ▸ a.2)
    have ho := counterexample_omitted_column_notMem_range hG hNo hOut
      (reverseIncidence P) hRow adj e hValOrd x hn hValPort (Or.inr hOrder)
    apply ho
    have hR : (Finset.univ.filter fun y => x ∈ reverseIncidence P y) = P x := by
      ext y
      simp [reverseIncidence]
    rw [hR]
    exact hKer ▸ LinearMap.mem_ker.mpr he


/-- In a balanced six-deficit shore with at least two ordinary centres,
each of the seven nonzero labels must occur in the row or port list.
A missing label gives the already excluded three-colour shore. -/
theorem balanced_six_fano_labels_cover {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsVertexMinimalErdosGyarfasCounterexample Gmin)
    {V : Type u} [DecidableEq V] {H : SimpleGraph V} (hNo : ¬ HasPowerOfTwoCycle H)
    {A X Y : Finset V} (hAX : A ⊆ X) (hXY : Disjoint X Y) (hYSmall : Y.card ≤ n)
    (hMany : 2 ≤ A.card) (P : ↥X → Finset ↥Y)
    (hAdj : ∀ x y, y ∈ P x → H.Adj x.1 y.1)
    (hOrd : ∀ x : ↥A, (P (shoreOrdinaryEmbedding hAX x)).card = 3)
    (hPort : ∀ x : ↥X, x.1 ∉ A → (P x).card = 2)
    (hY : ∀ y, (reverseIncidence P y).card = 2 ∨ (reverseIncidence P y).card = 3)
    (hNumX : (Finset.univ.filter fun x => (P x).card = 2).card = 3)
    (hNumY : (Finset.univ.filter fun y => (reverseIncidence P y).card = 2).card = 3)
    (L : (↥Y → ZMod 2) →ₗ[ZMod 2] FanoCube)
    (hCol : ∀ x : ↥A, L (boundaryIncidenceColumn (P (shoreOrdinaryEmbedding hAX x))) = 0)
    (hUnit : ∀ y : ↥Y, L (Pi.single y 1) ≠ 0)
    (hOmit : ∀ x : ↥X, x.1 ∉ A → L (boundaryIncidenceColumn (P x)) ≠ 0)
    (w : FanoCube) (hw : w ≠ 0) :
    (∃ y : ↥Y, L (Pi.single y 1) = w) ∨
      ∃ x : ↥X, x.1 ∉ A ∧ L (boundaryIncidenceColumn (P x)) = w := by
  classical
  by_contra hn
  let e := shoreOrdinaryEmbedding hAX
  let D := {x : ↥X // x.1 ∉ A}
  let Q := (fanoProject w).comp L
  have hN (x : ↥A) : Q (boundaryIncidenceColumn (P (e x))) = 0 := by
    change fanoProject w (L (boundaryIncidenceColumn (P (e x)))) = 0
    rw [hCol x, map_zero]
  have hQUnit (y : ↥Y) : Q (Pi.single y 1) ≠ 0 :=
    fanoProject_nonzero w _ hw (hUnit y) (fun he => hn (Or.inl ⟨y, he⟩))
  have hQPort (x : D) : Q (boundaryIncidenceColumn (P x.1)) ≠ 0 :=
    fanoProject_nonzero w _ hw (hOmit x.1 x.2) (fun he => hn (Or.inr ⟨x.1, x.2, he⟩))
  obtain ⟨c, hcA, hcD⟩ := exists_three_color_boundary_labels_of_map Q (fun x : ↥A => P (e x))
    (fun x : D => P x.1) hOrd hN (fun x => hPort x.1 x.2) hQPort hQUnit
  have hP (x : ↥X) : (P x).card = 2 ∨ (P x).card = 3 := by
    by_cases hx : x.1 ∈ A
    · exact Or.inr (hOrd ⟨x.1, hx⟩)
    · exact Or.inl (hPort x hx)
  have hX3 (x : ↥X) (hx : (P x).card = 3) : x.1 ∈ A := by
    by_contra hn
    have he := hPort x hn
    omega
  have hX2 (x : ↥X) (hx : (P x).card = 2) : x.1 ∉ A := by
    intro hin
    have he := hOrd ⟨x.1, hin⟩
    change (P x).card = 3 at he
    omega
  let a := (Finset.card_pos.mp (by omega : 0 < A.card)).choose
  let aA : ↥A := ⟨a, (Finset.card_pos.mp (by omega : 0 < A.card)).choose_spec⟩
  obtain ⟨W, iW, J, iJ, d, hCard, hNoJ, hd, hSub, hDef, hEdge, hEdgeCount, -⟩ :=
    exists_three_colour_compressed_shore hNo (fun x hx => Finset.disjoint_left.mp hXY hx) P
      (fun x y hy => (hAdj x y hy).symm)
      hP ⟨e aA, hOrd aA⟩ hY c
      (fun x hx i => hcA ⟨x.1, hX3 x hx⟩ i)
      (fun x hx => hcD ⟨x, hX2 x hx⟩) 4 (by rw [hNumX, hNumY]; decide)
  let _ : Fintype W := iW
  let _ : DecidableRel J.Adj := iJ
  have hedges : A.card ≤ J.edgeFinset.card := by
    have hsub : Finset.univ.map e ⊆ Finset.univ.filter (fun x => (P x).card = 3) := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOrd v⟩
    have he := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe] at he
    exact he.trans hEdgeCount
  obtain ⟨x, q, hq⟩ := subcubic_has_cycle_of_deficit_lt_edges_add_three hSub
    (by omega : subcubicDeficit J < J.edgeFinset.card + 3) hEdge
  exact vertex_minimum_excludes_subcubic_bipartite_small_deficit hG (hCard.trans hYSmall)
    hNoJ hSub d hd (Or.inl (by omega)) q hq


/-- If an omitted column shares a row label, retaining that port with a
suitable ordinary support produces exactly the row-unit syndrome. -/
theorem fano_shared_label_parity_selection {V : Type*} [DecidableEq V]
    {A X Y : Finset V} (hAX : A ⊆ X) (P : ↥X → Finset ↥Y)
    (L : (↥Y → ZMod 2) →ₗ[ZMod 2] FanoCube)
    (hKer : L.ker = (incidenceRows (shoreOrdinaryRows hAX P)).range)
    (x : ↥X) (hx : x.1 ∉ A) (y : ↥Y)
    (hEq : L (boundaryIncidenceColumn (P x)) = L (Pi.single y 1)) :
    ∃ s : ↥X → ZMod 2, s x = 1 ∧ (∀ z ≠ x, s z = 1 → z.1 ∈ A) ∧
      incidenceRows (reverseIncidence P) s = Pi.single y 1 := by
  classical
  let e := shoreOrdinaryEmbedding hAX
  let N := reverseIncidence P
  let R := shoreOrdinaryRows hAX P
  have hp : boundaryIncidenceColumn (P x) + Pi.single y 1 ∈ (incidenceRows R).range := by
    apply hKer ▸ LinearMap.mem_ker.mpr ?_
    rw [map_add, hEq]
    exact funext fun i => CharTwo.add_self_eq_zero _
  obtain ⟨u, hu⟩ := hp
  let t : ↥X → ZMod 2 := Function.extend e u 0
  let s : ↥X → ZMod 2 := t + Pi.single x 1
  have hte (a : ↥A) : t (e a) = u a := e.injective.extend_apply u 0 a
  have htn (z : ↥X) (hz : z ∉ Set.range e) : t z = 0 :=
    Function.extend_apply' (f := (e : ↥A → ↥X)) u (fun _ => 0) z hz
  have hne : x ∉ Set.range e := fun ⟨a, ha⟩ => hx (ha ▸ a.2)
  have hRes : incidenceRows N t = incidenceRows R u := by
    funext z
    symm
    change (∑ a ∈ (N z).preimage e e.injective.injOn, u a) = ∑ a ∈ N z, t a
    simpa only [hte] using Finset.sum_preimage e (N z) e.injective.injOn t (fun a _ ha => htn a ha)
  have hColumn : incidenceRows N (Pi.single x 1) = boundaryIncidenceColumn (P x) := by
    rw [incidenceRows_of_single, boundaryIncidenceColumn]
    congr 1
    ext z
    simp [N, reverseIncidence]
  refine ⟨s, by simp [s, htn x hne], ?_, ?_⟩
  · intro z hzx hsz
    by_contra hz
    have hz' : z ∉ Set.range e := fun ⟨a, ha⟩ => hz (ha ▸ a.2)
    simp [s, htn z hz', hzx] at hsz
  · change incidenceRows N (t + Pi.single x 1) = _
    rw [map_add, hRes, hu, hColumn]
    rw [add_comm (boundaryIncidenceColumn (P x)), add_assoc]
    rw [show boundaryIncidenceColumn (P x) + boundaryIncidenceColumn (P x) = 0 from
      funext fun i => CharTwo.add_self_eq_zero _]
    exact add_zero _

end TruthMines.ErdosGyarfasPowerTwoCycles
