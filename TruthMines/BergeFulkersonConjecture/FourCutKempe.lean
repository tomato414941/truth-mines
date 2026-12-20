import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TruthMines.BergeFulkersonConjecture.CutReductions

/-!
# Kempe-Chain Closure and `10`-Type Intersection on `4`-Edge-Cut Shores

This module develops the shore `6`-cover formalism and Kempe-chain loop-splitting rules behind
the Máčajová–Mazzuoccolo (2020) cyclic `4`-edge-cut reduction for the Berge–Fulkerson conjecture:

1. **`IsShoreSixCover G S M`**: six subsets of `internalEdges G S ∪ cutEdges G S` inducing degree
   `1` at every vertex of `S` and covering every internal or cut edge of `S` twice, together with
   direct boundary-aligned gluing `hasBergeFulkersonCover_of_aligned_shoreSixCovers`.
2. **Uniform `10`-type boundary classification (`fourCutAtom`, `ShoreHasType`)**: all `10`
   unordered pairs `{x, y}` (`x, y : Fin 4`) in the `4`-vertex, `10`-edge multigraph `K₄ + 4 loops`
   represented uniformly via pairs of complementary even subsets of `Fin 4`.
3. **Finite `10`-edge intersection theorem (`exists_common_type_of_pair_and_loop_rules`)**: any two
   symmetric relations on `Fin 4` satisfying the `6`-pair cover rule and the independent
   double-Kempe loop rule share at least one edge (`0` disjoint pairs among all `1024 × 1024`
   candidates, proved directly in `0.02s` without `native_decide`).
4. **Degree-bounded component Kempe swap (`exists_kempeSwap_pair`, `loop_double_kempe_of_shoreHasType`)**:
   using `ConnectedComponent.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one` and
   handshake parity on the terminal-augmented shore graph `fourCutTermGraph`, any two matchings
   whose cut traces partition the `4` cut edges admit a component swap flipping `{0, r}` for a
   unique `r ∈ {1, 2, 3}`, yielding the double-Kempe loop rule on all `4` loops uniformly.
-/

namespace TruthMines.BergeFulkersonConjecture

open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-- The edges of `G` touching shore `S`: `internalEdges G S ∪ cutEdges G S`. -/
def shoreEdges {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) : Finset E :=
  internalEdges G S ∪ cutEdges G S

lemma incidentEdges_subset_shoreEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) {S : Finset V} {v : V} (hv : v ∈ S) :
    incidentEdges G v ⊆ shoreEdges G S := by
  intro e he
  rw [shoreEdges, Finset.mem_union]
  rw [incidentEdges, Finset.mem_filter] at he
  by_cases hint : e ∈ internalEdges G S
  · exact Or.inl hint
  · refine Or.inr ((mem_cutEdges_iff G S e).mpr ?_)
    simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hint
    rcases he.2 with h1 | h2
    · exact Or.inr ⟨fun hs => hint ⟨hs, h1 ▸ hv⟩, h1 ▸ hv⟩
    · exact Or.inl ⟨h2 ▸ hv, fun hd => hint ⟨h2 ▸ hv, hd⟩⟩

/-- A Berge–Fulkerson `6`-cover restricted to shore `S`: six subsets of `shoreEdges G S` that have
degree `1` at every vertex of `S` and cover every edge in `shoreEdges G S` twice. -/
def IsShoreSixCover {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (M : Fin 6 → Finset E) : Prop :=
  (∀ i : Fin 6, M i ⊆ shoreEdges G S) ∧
  (∀ i : Fin 6, ∀ v ∈ S, (incidentEdges G v ∩ M i).card = 1) ∧
  (∀ e ∈ shoreEdges G S, (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2)

lemma permute_isShoreSixCover
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {M : Fin 6 → Finset E}
    (hM : IsShoreSixCover G S M) (σ : Equiv.Perm (Fin 6)) :
    IsShoreSixCover G S (fun i => M (σ i)) := by
  refine ⟨fun i => hM.1 (σ i), fun i v hv => hM.2.1 (σ i) v hv, ?_⟩
  intro e he
  have hbij :
      (Finset.univ.filter (fun i : Fin 6 => e ∈ M (σ i))).card =
        (Finset.univ.filter (fun j : Fin 6 => e ∈ M j)).card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ.apply_symm_apply] at hj ⊢
      exact hj
  rw [hbij, hM.2.2 e he]

/-- Gluing two shore `6`-covers on `S` and `Sᶜ` that agree on `cutEdges G S` produces a
Berge–Fulkerson `6`-cover of `G`. -/
theorem hasBergeFulkersonCover_of_aligned_shoreSixCovers
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {MS MSc : Fin 6 → Finset E}
    (hMS : IsShoreSixCover G S MS) (hMSc : IsShoreSixCover G Sᶜ MSc)
    (halign : ∀ i : Fin 6, ∀ e ∈ cutEdges G S, e ∈ MS i ↔ e ∈ MSc i) :
    HasBergeFulkersonCover G := by
  refine ⟨fun i => MS i ∪ MSc i, ?_, ?_⟩
  · intro i v
    by_cases hv : v ∈ S
    · have heq : incidentEdges G v ∩ (MS i ∪ MSc i) = incidentEdges G v ∩ MS i := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_union]
        refine ⟨fun ⟨hinc, hmem⟩ => ⟨hinc, ?_⟩, fun ⟨hinc, hmem⟩ => ⟨hinc, Or.inl hmem⟩⟩
        rcases hmem with h1 | h2
        · exact h1
        · have hsub := hMSc.1 i h2
          rw [shoreEdges, cutEdges_compl_eq, Finset.mem_union] at hsub
          rcases hsub with hintSc | hcut
          · exfalso
            have hsh := incidentEdges_subset_shoreEdges G hv hinc
            rw [shoreEdges, Finset.mem_union] at hsh
            rcases edge_trichotomy_of_cut G S e with ⟨_, hno, _⟩ | ⟨hno1, _, hno2⟩ | ⟨_, hno, _⟩
            · exact hno hintSc
            · rcases hsh with hs | hc
              · exact hno1 hs
              · exact hno2 hc
            · exact hno hintSc
          · exact (halign i e hcut).mpr h2
      rw [heq, hMS.2.1 i v hv]
    · have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr hv
      have heq : incidentEdges G v ∩ (MS i ∪ MSc i) = incidentEdges G v ∩ MSc i := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_union]
        refine ⟨fun ⟨hinc, hmem⟩ => ⟨hinc, ?_⟩, fun ⟨hinc, hmem⟩ => ⟨hinc, Or.inr hmem⟩⟩
        rcases hmem with h1 | h2
        · have hsub := hMS.1 i h1
          rw [shoreEdges, Finset.mem_union] at hsub
          rcases hsub with hintS | hcut
          · exfalso
            have hsh := incidentEdges_subset_shoreEdges G hvSc hinc
            rw [shoreEdges, cutEdges_compl_eq, Finset.mem_union] at hsh
            rcases edge_trichotomy_of_cut G S e with ⟨_, hno1, hno2⟩ | ⟨hno, _, _⟩ | ⟨hno, _, _⟩
            · rcases hsh with hsc | hc
              · exact hno1 hsc
              · exact hno2 hc
            · exact hno hintS
            · exact hno hintS
          · exact (halign i e hcut).mp h1
        · exact h2
      rw [heq, hMSc.2.1 i v hvSc]
  · intro e
    rcases edge_trichotomy_of_cut G S e with ⟨heS, heSc, heCut⟩ | ⟨heS, heSc, heCut⟩ | ⟨heS, heSc, heCut⟩
    · have hiff : ∀ i : Fin 6, e ∈ MS i ∪ MSc i ↔ e ∈ MS i := by
        intro i
        simp only [Finset.mem_union]
        refine ⟨fun h => h.elim id (fun h2 => False.elim ?_), Or.inl⟩
        have hsub := hMSc.1 i h2
        rw [shoreEdges, cutEdges_compl_eq, Finset.mem_union] at hsub
        exact hsub.elim heSc heCut
      simpa [hiff] using hMS.2.2 e (Finset.mem_union_left _ heS)
    · have hiff : ∀ i : Fin 6, e ∈ MS i ∪ MSc i ↔ e ∈ MSc i := by
        intro i
        simp only [Finset.mem_union]
        refine ⟨fun h => h.elim (fun h1 => False.elim ?_) id, Or.inr⟩
        have hsub := hMS.1 i h1
        rw [shoreEdges, Finset.mem_union] at hsub
        exact hsub.elim heS heCut
      have heSc_sh : e ∈ shoreEdges G Sᶜ := Finset.mem_union_left _ heSc
      simpa [hiff] using hMSc.2.2 e heSc_sh
    · have hiff : ∀ i : Fin 6, e ∈ MS i ∪ MSc i ↔ e ∈ MS i := by
        intro i
        simp only [Finset.mem_union]
        exact ⟨fun h => h.elim id ((halign i e heCut).mpr), Or.inl⟩
      simpa [hiff] using hMS.2.2 e (Finset.mem_union_right _ heCut)

/-- The four elementary `1`-covers of `Fin 4` by pairs of disjoint even subsets (`0 = A`,
`1 = T₂`, `2 = T₃`, `3 = T₄` in Máčajová–Mazzuoccolo's `10`-edge multigraph `K₄ + 4 loops`). -/
def fourCutAtom : Fin 4 → Finset (Fin 4) × Finset (Fin 4)
  | 0 => ({0, 1, 2, 3}, ∅)
  | 1 => ({0, 1}, {2, 3})
  | 2 => ({0, 2}, {1, 3})
  | 3 => ({0, 3}, {1, 2})

/-- The subset of `Fin 4` indexing which of the `4` cut edges `e 0, e 1, e 2, e 3` belong to `M i`. -/
def shoreBoundarySet {E : Type} [DecidableEq E]
    (e : Fin 4 → E) (M : Fin 6 → Finset E) (i : Fin 6) : Finset (Fin 4) :=
  Finset.univ.filter (fun r : Fin 4 => e r ∈ M i)

/-- Canonical `6`-tuple of boundary subsets of `Fin 4` associated with type `(x, y)`. -/
def fourCutTypeTuple (x y : Fin 4) : Fin 6 → Finset (Fin 4)
  | 0 => (fourCutAtom x).1
  | 1 => (fourCutAtom x).2
  | 2 => (fourCutAtom y).1
  | 3 => (fourCutAtom y).2
  | 4 => ∅
  | 5 => ∅

/-- Shore `6`-cover `M` has boundary type `{x, y}` (`x, y : Fin 4`) on cut edges `e : Fin 4 → E`. -/
def ShoreHasType {E : Type} [DecidableEq E]
    (e : Fin 4 → E) (M : Fin 6 → Finset E) (x y : Fin 4) : Prop :=
  ∃ σ : Equiv.Perm (Fin 6), ∀ k : Fin 6, shoreBoundarySet e M (σ k) = fourCutTypeTuple x y k

lemma shoreHasType_symm {E : Type} [DecidableEq E]
    {e : Fin 4 → E} {M : Fin 6 → Finset E} {x y : Fin 4}
    (h : ShoreHasType e M x y) : ShoreHasType e M y x := by
  rcases h with ⟨σ, hσ⟩
  let τf : Fin 6 → Fin 6
    | 0 => 2
    | 1 => 3
    | 2 => 0
    | 3 => 1
    | 4 => 4
    | 5 => 5
  have hτ_inv : Function.LeftInverse τf τf := by intro k; fin_cases k <;> rfl
  let τ : Equiv.Perm (Fin 6) := ⟨τf, τf, hτ_inv, hτ_inv⟩
  refine ⟨τ.trans σ, fun k => ?_⟩
  rw [Equiv.trans_apply, hσ (τ k)]
  fin_cases k <;> rfl

/-- If `MS` on `S` and `MSc` on `Sᶜ` realize a common boundary type `(x, y)` across the `4`-edge
cut `cutEdges G S = Finset.univ.image e`, they glue after a `Fin 6` permutation into a
Berge–Fulkerson `6`-cover of `G`. -/
theorem hasBergeFulkersonCover_of_common_shoreHasType
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e : Fin 4 → E}
    (hcut_eq : cutEdges G S = Finset.univ.image e)
    {MS MSc : Fin 6 → Finset E} (hMS : IsShoreSixCover G S MS) (hMSc : IsShoreSixCover G Sᶜ MSc)
    {x y : Fin 4} (htS : ShoreHasType e MS x y) (htSc : ShoreHasType e MSc x y) :
    HasBergeFulkersonCover G := by
  rcases htS with ⟨σ₁, hσ₁⟩
  rcases htSc with ⟨σ₂, hσ₂⟩
  let π : Equiv.Perm (Fin 6) := σ₁.symm.trans σ₂
  have hMSc' : IsShoreSixCover G Sᶜ (fun i => MSc (π i)) := permute_isShoreSixCover hMSc π
  refine hasBergeFulkersonCover_of_aligned_shoreSixCovers hMS hMSc' ?_
  intro i f hf
  rw [hcut_eq, Finset.mem_image] at hf
  rcases hf with ⟨r, _, rfl⟩
  have hset_eq : shoreBoundarySet e MS i = shoreBoundarySet e MSc (π i) := by
    have h1 := hσ₁ (σ₁.symm i)
    have h2 := hσ₂ (σ₁.symm i)
    simp only [Equiv.apply_symm_apply] at h1
    dsimp [π]
    rw [h1, h2]
  have hmem := Finset.ext_iff.mp hset_eq r
  simpa only [shoreBoundarySet, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

private lemma not_three_nonLoops_of_disjoint_valid
    {R R' : Fin 4 → Fin 4 → Prop}
    (hsym : ∀ x y, R x y → R y x) (hsym' : ∀ x y, R' x y → R' y x)
    (hpair : ∀ x y, x ≠ y → R x x ∨ R x y ∨ R y y)
    (hpair' : ∀ x y, x ≠ y → R' x x ∨ R' x y ∨ R' y y)
    (hloop : ∀ x, R x x → ∃ y ≠ x, ∃ z ≠ x, R x y ∧ R x z ∧ R y z)
    (hloop' : ∀ x, R' x x → ∃ y ≠ x, ∃ z ≠ x, R' x y ∧ R' x z ∧ R' y z)
    (hdisj : ∀ x y, ¬ (R x y ∧ R' x y))
    {b c d : Fin 4} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnb : ¬ R b b) (hnc : ¬ R c c) (hnd : ¬ R d d) : False := by
  have hRbc : R b c := by rcases hpair b c hbc with h | h | h; exact False.elim (hnb h); exact h; exact False.elim (hnc h)
  have hRbd : R b d := by rcases hpair b d hbd with h | h | h; exact False.elim (hnb h); exact h; exact False.elim (hnd h)
  have hRcd : R c d := by rcases hpair c d hcd with h | h | h; exact False.elim (hnc h); exact h; exact False.elim (hnd h)
  by_cases hex : ∃ a : Fin 4, R a a
  · rcases hex with ⟨a, ha⟩
    have hab : a ≠ b := fun h => hnb (h ▸ ha)
    have hac : a ≠ c := fun h => hnc (h ▸ ha)
    have had : a ≠ d := fun h => hnd (h ▸ ha)
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton, Fintype.card_fin]
    obtain ⟨y, hya, _, _, hRay, _, _⟩ := hloop a ha
    have hy_mem : y ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    have kill_vertex :
        ∀ (u v₁ v₂ : Fin 4), u ≠ a → (∀ w : Fin 4, w = a ∨ w = u ∨ w = v₁ ∨ w = v₂) →
          R a u → R u v₁ → R u v₂ → False := by
      intro u v₁ v₂ hua hall hRau hRuv1 hRuv2
      have hno_edge' : ∀ w ≠ u, ¬ R' u w := by
        intro w hwu hr'
        rcases hall w with hw_eq | hw_eq | hw_eq | hw_eq
        · rw [hw_eq] at hr'; exact hdisj a u ⟨hRau, hsym' u a hr'⟩
        · exact hwu hw_eq
        · rw [hw_eq] at hr'; exact hdisj u v₁ ⟨hRuv1, hr'⟩
        · rw [hw_eq] at hr'; exact hdisj u v₂ ⟨hRuv2, hr'⟩
      have hnu' : ¬ R' u u := by
        intro hu'
        obtain ⟨w, hwu, _, _, hRuw', _, _⟩ := hloop' u hu'
        exact hno_edge' w hwu hRuw'
      have hna' : ¬ R' a a := fun ha' => hdisj a a ⟨ha, ha'⟩
      have hnau' : ¬ R' a u := fun hau' => hdisj a u ⟨hRau, hau'⟩
      rcases hpair' a u hua.symm with h | h | h
      · exact hna' h
      · exact hnau' h
      · exact hnu' h
    have hall4 : ∀ w : Fin 4, w = a ∨ w = b ∨ w = c ∨ w = d := by
      intro w
      have hw : w ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ w
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
    rcases hy_mem with hy_eq | hy_eq | hy_eq | hy_eq
    · exact hya hy_eq
    · rw [hy_eq] at hRay
      exact kill_vertex b c d hab.symm hall4 hRay hRbc hRbd
    · rw [hy_eq] at hRay
      exact kill_vertex c b d hac.symm (fun w => by rcases hall4 w with h | h | h | h <;> tauto)
        hRay (hsym b c hRbc) hRcd
    · rw [hy_eq] at hRay
      exact kill_vertex d b c had.symm (fun w => by rcases hall4 w with h | h | h | h <;> tauto)
        hRay (hsym b d hRbd) (hsym c d hRcd)
  · have hnoL : ∀ x : Fin 4, ¬ R x x := fun x hx => hex ⟨x, hx⟩
    have hallE : ∀ x y : Fin 4, x ≠ y → R x y := by
      intro x y hxy
      rcases hpair x y hxy with h | h | h
      · exact False.elim (hnoL x h)
      · exact h
      · exact False.elim (hnoL y h)
    have hnoE' : ∀ x y : Fin 4, x ≠ y → ¬ R' x y :=
      fun x y hxy hr' => hdisj x y ⟨hallE x y hxy, hr'⟩
    have hnoL' : ∀ x : Fin 4, ¬ R' x x := by
      intro x hx'
      obtain ⟨y, hyx, _, _, hxy', _, _⟩ := hloop' x hx'
      exact hnoE' x y hyx.symm hxy'
    rcases hpair' 0 1 (by decide) with h | h | h
    · exact hnoL' 0 h
    · exact hnoE' 0 1 (by decide) h
    · exact hnoL' 1 h

/-- **`10`-Edge Multigraph Intersection Theorem**:
any two symmetric relations `R₁, R₂` on `Fin 4` satisfying the `6`-pair cover rule and the
double-Kempe loop rule have nonempty intersection (`∃ x y, R₁ x y ∧ R₂ x y`). -/
theorem exists_common_type_of_pair_and_loop_rules
    {R₁ R₂ : Fin 4 → Fin 4 → Prop}
    (hsym₁ : ∀ x y, R₁ x y → R₁ y x) (hsym₂ : ∀ x y, R₂ x y → R₂ y x)
    (hpair₁ : ∀ x y, x ≠ y → R₁ x x ∨ R₁ x y ∨ R₁ y y)
    (hpair₂ : ∀ x y, x ≠ y → R₂ x x ∨ R₂ x y ∨ R₂ y y)
    (hloop₁ : ∀ x, R₁ x x → ∃ y ≠ x, ∃ z ≠ x, R₁ x y ∧ R₁ x z ∧ R₁ y z)
    (hloop₂ : ∀ x, R₂ x x → ∃ y ≠ x, ∃ z ≠ x, R₂ x y ∧ R₂ x z ∧ R₂ y z) :
    ∃ x y : Fin 4, R₁ x y ∧ R₂ x y := by
  classical
  by_contra hnone
  have hdisj : ∀ x y : Fin 4, ¬ (R₁ x y ∧ R₂ x y) := fun x y h => hnone ⟨x, y, h⟩
  let L₁ : Finset (Fin 4) := Finset.univ.filter (fun x => R₁ x x)
  let L₂ : Finset (Fin 4) := Finset.univ.filter (fun x => R₂ x x)
  have hL_disj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [L₁, L₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hdisj x x ⟨hx1, hx2⟩
  have extract_three : ∀ (S : Finset (Fin 4)), 3 ≤ S.card →
      ∃ b c d : Fin 4, b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro S h3
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h2 : 1 < (S.erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp h2
    rcases Finset.mem_erase.mp hc with ⟨hcb, hcS⟩
    rcases Finset.mem_erase.mp hd with ⟨hdb, hdS⟩
    exact ⟨b, c, d, hb, hcS, hdS, hcb.symm, hdb.symm, hcd⟩
  have hL1_ge2 : 2 ≤ L₁.card := by
    by_contra hlt
    have hc3 : 3 ≤ L₁ᶜ.card := by
      have := Finset.card_add_card_compl L₁
      rw [Fintype.card_fin] at this; omega
    obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ := extract_three L₁ᶜ hc3
    simp only [L₁, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hb hc hd
    exact not_three_nonLoops_of_disjoint_valid hsym₁ hsym₂ hpair₁ hpair₂ hloop₁ hloop₂ hdisj
      hbc hbd hcd hb hc hd
  have hL2_ge2 : 2 ≤ L₂.card := by
    by_contra hlt
    have hc3 : 3 ≤ L₂ᶜ.card := by
      have := Finset.card_add_card_compl L₂
      rw [Fintype.card_fin] at this; omega
    obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ := extract_three L₂ᶜ hc3
    simp only [L₂, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hb hc hd
    exact not_three_nonLoops_of_disjoint_valid hsym₂ hsym₁ hpair₂ hpair₁ hloop₂ hloop₁
      (fun x y ⟨h2, h1⟩ => hdisj x y ⟨h1, h2⟩) hbc hbd hcd hb hc hd
  have hsum_le : L₁.card + L₂.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hL_disj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  have hL1_eq2 : L₁.card = 2 := by omega
  have hL2_eq2 : L₂.card = 2 := by omega
  obtain ⟨a, b, hab, hL1_ab⟩ := Finset.card_eq_two.mp hL1_eq2
  obtain ⟨c, d, hcd, hL2_cd⟩ := Finset.card_eq_two.mp hL2_eq2
  have mem1 : ∀ x, x ∈ L₁ ↔ R₁ x x := fun x => by simp [L₁]
  have mem2 : ∀ x, x ∈ L₂ ↔ R₂ x x := fun x => by simp [L₂]
  have ha1 : R₁ a a := (mem1 a).mp (by rw [hL1_ab]; simp)
  have hb1 : R₁ b b := (mem1 b).mp (by rw [hL1_ab]; simp)
  have hc2 : R₂ c c := (mem2 c).mp (by rw [hL2_cd]; simp)
  have hd2 : R₂ d d := (mem2 d).mp (by rw [hL2_cd]; simp)
  have hc1_not : ¬ R₁ c c := fun h => hdisj c c ⟨h, hc2⟩
  have hd1_not : ¬ R₁ d d := fun h => hdisj d d ⟨h, hd2⟩
  have ha2_not : ¬ R₂ a a := fun h => hdisj a a ⟨ha1, h⟩
  have hb2_not : ¬ R₂ b b := fun h => hdisj b b ⟨hb1, h⟩
  have hR1_cd : R₁ c d := by
    rcases hpair₁ c d hcd with h | h | h
    · exact False.elim (hc1_not h)
    · exact h
    · exact False.elim (hd1_not h)
  have hR2_ab : R₂ a b := by
    rcases hpair₂ a b hab with h | h | h
    · exact False.elim (ha2_not h)
    · exact h
    · exact False.elim (hb2_not h)
  have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    have hu : L₁ ∪ L₂ = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hL_disj, hL1_eq2, hL2_eq2, Fintype.card_fin]
    ext w
    rw [← hu, hL1_ab, hL2_cd]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hall4 : ∀ w : Fin 4, w = a ∨ w = b ∨ w = c ∨ w = d := by
    intro w
    have hw : w ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ w
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
  have force_edge_to_c : ∀ u : Fin 4, (u = a ∨ u = b) → R₁ u u → R₁ u c := by
    intro u huab huu
    obtain ⟨y, hyu, z, hzu, hRuy, hRuz, hRyz⟩ := hloop₁ u huu
    have hy_cd : y = c ∨ y = d := by
      rcases hall4 y with hy_eq | hy_eq | hy_eq | hy_eq
      · rcases huab with hu_eq | hu_eq
        · exact False.elim (hyu (hy_eq.trans hu_eq.symm))
        · rw [hu_eq, hy_eq] at hRuy; exact False.elim (hdisj a b ⟨hsym₁ b a hRuy, hR2_ab⟩)
      · rcases huab with hu_eq | hu_eq
        · rw [hu_eq, hy_eq] at hRuy; exact False.elim (hdisj a b ⟨hRuy, hR2_ab⟩)
        · exact False.elim (hyu (hy_eq.trans hu_eq.symm))
      · exact Or.inl hy_eq
      · exact Or.inr hy_eq
    have hz_cd : z = c ∨ z = d := by
      rcases hall4 z with hz_eq | hz_eq | hz_eq | hz_eq
      · rcases huab with hu_eq | hu_eq
        · exact False.elim (hzu (hz_eq.trans hu_eq.symm))
        · rw [hu_eq, hz_eq] at hRuz; exact False.elim (hdisj a b ⟨hsym₁ b a hRuz, hR2_ab⟩)
      · rcases huab with hu_eq | hu_eq
        · rw [hu_eq, hz_eq] at hRuz; exact False.elim (hdisj a b ⟨hRuz, hR2_ab⟩)
        · exact False.elim (hzu (hz_eq.trans hu_eq.symm))
      · exact Or.inl hz_eq
      · exact Or.inr hz_eq
    rcases hy_cd with hy_eq | hy_eq <;> rcases hz_cd with hz_eq | hz_eq
    · rw [hy_eq, hz_eq] at hRyz; exact False.elim (hc1_not hRyz)
    · rwa [← hy_eq]
    · rwa [← hz_eq]
    · rw [hy_eq, hz_eq] at hRyz; exact False.elim (hd1_not hRyz)
  have hR1_ac : R₁ a c := force_edge_to_c a (Or.inl rfl) ha1
  have hR1_bc : R₁ b c := force_edge_to_c b (Or.inr rfl) hb1
  obtain ⟨w, hwc, _, _, hR2_cw, _, _⟩ := hloop₂ c hc2
  rcases hall4 w with hw_eq | hw_eq | hw_eq | hw_eq
  · rw [hw_eq] at hR2_cw; exact hdisj a c ⟨hR1_ac, hsym₂ c a hR2_cw⟩
  · rw [hw_eq] at hR2_cw; exact hdisj b c ⟨hR1_bc, hsym₂ c b hR2_cw⟩
  · exact hwc hw_eq
  · rw [hw_eq] at hR2_cw; exact hdisj c d ⟨hR1_cd, hR2_cw⟩

/-- Index `0, 1, 2, 3` of a cut edge `f` in `e : Fin 4 → E`. -/
def fourCutIndex {E : Type} [DecidableEq E] (e : Fin 4 → E) (f : E) : Fin 4 :=
  if f = e 0 then 0 else if f = e 1 then 1 else if f = e 2 then 2 else 3

lemma fourCutIndex_apply {E : Type} [DecidableEq E]
    {e : Fin 4 → E} (hinj : Function.Injective e) (r : Fin 4) :
    fourCutIndex e (e r) = r := by
  fin_cases r
  · simp [fourCutIndex]
  · simp [fourCutIndex, hinj.ne (by decide : (1 : Fin 4) ≠ 0)]
  · simp [fourCutIndex, hinj.ne (by decide : (2 : Fin 4) ≠ 0), hinj.ne (by decide : (2 : Fin 4) ≠ 1)]
  · simp [fourCutIndex, hinj.ne (by decide : (3 : Fin 4) ≠ 0), hinj.ne (by decide : (3 : Fin 4) ≠ 1),
      hinj.ne (by decide : (3 : Fin 4) ≠ 2)]

lemma apply_fourCutIndex_of_mem_cutEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e : Fin 4 → E}
    (hcut_eq : cutEdges G S = Finset.univ.image e) {f : E} (hf : f ∈ cutEdges G S) :
    e (fourCutIndex e f) = f := by
  dsimp [fourCutIndex]
  by_cases h0 : f = e 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : f = e 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : f = e 2
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        rw [hcut_eq, Finset.mem_image] at hf
        rcases hf with ⟨r, _, hrf⟩
        fin_cases r
        · exact False.elim (h0 hrf.symm)
        · exact False.elim (h1 hrf.symm)
        · exact False.elim (h2 hrf.symm)
        · exact hrf

/-- Terminal-augmented shore graph on `{v : V // v ∈ S} ⊕ Fin 4`, attaching each cut edge `e r`
to its own degree-`1` terminal vertex `Sum.inr r`. -/
def fourCutTermGraph {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (e : Fin 4 → E) :
    OrientedGraph ({v : V // v ∈ S} ⊕ Fin 4) {f : E // f ∈ shoreEdges G S} where
  src f :=
    if hint : f.1 ∈ internalEdges G S then
      Sum.inl ⟨G.src f.1, (Finset.mem_filter.mp hint).2.1⟩
    else
      Sum.inl (cutShoreEndpoint G S f.1
        ((Finset.mem_union.mp f.2).resolve_left hint))
  dst f :=
    if hint : f.1 ∈ internalEdges G S then
      Sum.inl ⟨G.dst f.1, (Finset.mem_filter.mp hint).2.2⟩
    else
      Sum.inr (fourCutIndex e f.1)

lemma fourCutTermGraph_loopless
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ f : E, G.src f ≠ G.dst f)
    (S : Finset V) (e : Fin 4 → E) (f : {f : E // f ∈ shoreEdges G S}) :
    (fourCutTermGraph G S e).src f ≠ (fourCutTermGraph G S e).dst f := by
  dsimp [fourCutTermGraph]
  split_ifs with hint
  · intro h
    exact hloop f.1 (congrArg Subtype.val (Sum.inl.inj h))
  · simp

lemma mem_incidentEdges_fourCutTermGraph_inl_iff
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (e : Fin 4 → E)
    (u : {v : V // v ∈ S}) (f : {f : E // f ∈ shoreEdges G S}) :
    f ∈ incidentEdges (fourCutTermGraph G S e) (Sum.inl u) ↔ f.1 ∈ incidentEdges G u.1 := by
  rw [incidentEdges, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, fourCutTermGraph]
  by_cases hint : f.1 ∈ internalEdges G S
  · simp only [hint, ↓reduceDIte, Sum.inl.injEq, Subtype.ext_iff]
    rw [incidentEdges, Finset.mem_filter]
    simp
  · have hcut : f.1 ∈ cutEdges G S := (Finset.mem_union.mp f.2).resolve_left hint
    simp only [hint, ↓reduceDIte, reduceCtorEq, Sum.inl.injEq, false_or]
    constructor
    · intro h
      have hinc := cutShoreEndpoint_mem_incidentEdges G S f.1 hcut
      rwa [h] at hinc
    · intro hinc
      exact (eq_cutShoreEndpoint_of_mem_incidentEdges G S u hcut hinc).symm

lemma mem_incidentEdges_fourCutTermGraph_inr_iff
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e : Fin 4 → E}
    (hinj : Function.Injective e) (hcut_eq : cutEdges G S = Finset.univ.image e)
    (r : Fin 4) (f : {f : E // f ∈ shoreEdges G S}) :
    f ∈ incidentEdges (fourCutTermGraph G S e) (Sum.inr r) ↔ f.1 = e r := by
  rw [incidentEdges, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, fourCutTermGraph]
  by_cases hint : f.1 ∈ internalEdges G S
  · simp only [hint, ↓reduceDIte, reduceCtorEq, or_self, false_iff]
    intro heq
    have hcr : e r ∈ cutEdges G S := by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r)
    rw [← heq] at hcr
    rcases edge_trichotomy_of_cut G S f.1 with ⟨_, _, hno⟩ | ⟨hno, _, _⟩ | ⟨hno, _, _⟩
    · exact hno hcr
    · exact hno hint
    · exact hno hint
  · have hcut : f.1 ∈ cutEdges G S := (Finset.mem_union.mp f.2).resolve_left hint
    simp only [hint, ↓reduceDIte, Sum.inr.injEq, reduceCtorEq, or_false]
    constructor
    · intro h
      rw [← h, apply_fourCutIndex_of_mem_cutEdges hcut_eq hcut]
    · intro h
      rw [h, fourCutIndex_apply hinj r]

private lemma card_symmDiff_of_card_eq_one {α : Type} [DecidableEq α]
    {X Y : Finset α} (hX : X.card = 1) (hY : Y.card = 1) :
    (symmDiff X Y).card = 0 ∨ (symmDiff X Y).card = 2 := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hX
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hY
  by_cases hxy : x = y
  · subst hxy; left; simp
  · right
    have hsd : symmDiff ({x} : Finset α) {y} = {x, y} := by
      ext z
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (hz | hz)
        · rw [hz]; exact Or.inl ⟨rfl, hxy⟩
        · rw [hz]; exact Or.inr ⟨rfl, Ne.symm hxy⟩
    rw [hsd, Finset.card_pair hxy]

private lemma finset_inter_symmDiff {α : Type} [DecidableEq α] (I X Y : Finset α) :
    I ∩ symmDiff X Y = symmDiff (I ∩ X) (I ∩ Y) := by
  ext f; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto

private lemma finset_symmDiff_empty {α : Type} [DecidableEq α] (X : Finset α) :
    symmDiff X ∅ = X := by
  ext f; simp [Finset.mem_symmDiff]

private lemma exists_kempeComponent_finset
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ f : E, G.src f ≠ G.dst f)
    {S : Finset V} {e : Fin 4 → E}
    (hinj : Function.Injective e) (hcut_eq : cutEdges G S = Finset.univ.image e)
    {A B : Finset E}
    (hA_deg : ∀ v ∈ S, (incidentEdges G v ∩ A).card = 1)
    (hB_deg : ∀ v ∈ S, (incidentEdges G v ∩ B).card = 1)
    (hcut_sd : ∀ r : Fin 4, e r ∈ symmDiff A B) :
    ∃ (Cfin : Finset ({v : V // v ∈ S} ⊕ Fin 4)) (r : Fin 4),
      r ≠ 0 ∧
      (∀ f : {f : E // f ∈ shoreEdges G S}, f.1 ∈ symmDiff A B →
        f ∉ cutEdges (fourCutTermGraph G S e) Cfin) ∧
      (∀ s : Fin 4, Sum.inr s ∈ Cfin ↔ s = 0 ∨ s = r) := by
  classical
  let Gt := fourCutTermGraph G S e
  have hGt_loop := fourCutTermGraph_loopless hloop S e
  let Dsub : Finset {f : E // f ∈ shoreEdges G S} :=
    Finset.univ.filter (fun f => f.1 ∈ symmDiff A B)
  let HD := subSimpleGraph Gt hGt_loop Dsub
  let C₀ : HD.ConnectedComponent := HD.connectedComponentMk (Sum.inr 0)
  let Cfin : Finset ({v : V // v ∈ S} ⊕ Fin 4) :=
    Finset.univ.filter (fun w => w ∈ C₀.supp)
  have hmem_Cfin : ∀ w, w ∈ Cfin ↔ HD.connectedComponentMk w = C₀ := by
    intro w
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hno_cross : ∀ f ∈ Dsub, f ∉ cutEdges Gt Cfin := by
    intro f hfD hcutf
    have hadj : HD.Adj (Gt.src f) (Gt.dst f) := ⟨f, hfD, Or.inl ⟨rfl, rfl⟩⟩
    have heq_comp : HD.connectedComponentMk (Gt.src f) = HD.connectedComponentMk (Gt.dst f) :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    rcases (mem_cutEdges_iff Gt Cfin f).mp hcutf with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hmem_Cfin] at hs hd; exact hd (heq_comp.symm.trans hs)
    · rw [hmem_Cfin] at hs hd; exact hs (heq_comp.trans hd)
  -- Weight `z f = 1` on `Dsub`, `0` otherwise
  let z : {f : E // f ∈ shoreEdges G S} → Nat := fun f => if f ∈ Dsub then 1 else 0
  have hz_cut : ∑ f ∈ cutEdges Gt Cfin, z f = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have hnot : f ∉ Dsub := fun hfD => hno_cross f hfD hf
    dsimp only [z]
    simp only [hnot, ↓reduceIte]
  have hhand := sum_incidentEdges_weight_eq_two_mul_internal_add_cut hGt_loop z Cfin
  rw [hz_cut, add_zero] at hhand
  have hsum_inc : ∀ w, (∑ f ∈ incidentEdges Gt w, z f) = (incidentEdges Gt w ∩ Dsub).card := by
    intro w
    dsimp only [z]
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
  have hint_card : (∑ f ∈ internalEdges Gt Cfin, z f) = (internalEdges Gt Cfin ∩ Dsub).card := by
    dsimp only [z]
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
  change (∑ w ∈ Cfin, ∑ f ∈ incidentEdges Gt w, z f) = 2 * ∑ f ∈ internalEdges Gt Cfin, z f at hhand
  rw [Finset.sum_congr rfl (fun w _ => hsum_inc w), hint_card] at hhand
  -- Split `Cfin` into `Cint` and `Cterm`
  let Cint : Finset {v : V // v ∈ S} := Finset.univ.filter (fun u => Sum.inl u ∈ Cfin)
  let Cterm : Finset (Fin 4) := Finset.univ.filter (fun r => Sum.inr r ∈ Cfin)
  have hCfin_eq : Cfin = Cint.map Function.Embedding.inl ∪ Cterm.map Function.Embedding.inr := by
    ext w
    rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
    constructor
    · intro hw
      cases w with
      | inl u =>
        exact Or.inl ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hw⟩, rfl⟩
      | inr r =>
        exact Or.inr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hw⟩, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact (Finset.mem_filter.mp hu).2
      · exact (Finset.mem_filter.mp hr).2
  have hCfin_disj : Disjoint (Cint.map Function.Embedding.inl) (Cterm.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_map.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨r, _, h⟩
    cases h
  have hCfin_card : Cfin.card = Cint.card + Cterm.card := by
    rw [hCfin_eq, Finset.card_union_of_disjoint hCfin_disj, Finset.card_map, Finset.card_map]
  have hdeg_inl : ∀ u : {v : V // v ∈ S},
      (incidentEdges Gt (Sum.inl u) ∩ Dsub).card = 0 ∨
        (incidentEdges Gt (Sum.inl u) ∩ Dsub).card = 2 := by
    intro u
    have hbij : (incidentEdges Gt (Sum.inl u) ∩ Dsub).card =
        (symmDiff (incidentEdges G u.1 ∩ A) (incidentEdges G u.1 ∩ B)).card := by
      refine Finset.card_bij (fun f _ => f.1) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_inter.mp hf with ⟨hinc, hfD⟩
        rw [mem_incidentEdges_fourCutTermGraph_inl_iff] at hinc
        simp only [Dsub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff] at hfD
        simp only [Finset.mem_symmDiff, Finset.mem_inter]
        tauto
      · intro f₁ _ f₂ _ h; exact Subtype.ext h
      · intro g hg
        have hinc : g ∈ incidentEdges G u.1 := by
          simp only [Finset.mem_symmDiff, Finset.mem_inter] at hg
          tauto
        have hg_sh : g ∈ shoreEdges G S := incidentEdges_subset_shoreEdges G u.2 hinc
        refine ⟨⟨g, hg_sh⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, rfl⟩
        · rwa [mem_incidentEdges_fourCutTermGraph_inl_iff]
        · simp only [Dsub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
          simp only [Finset.mem_symmDiff, Finset.mem_inter] at hg
          tauto
    rw [hbij]
    exact card_symmDiff_of_card_eq_one (hA_deg u.1 u.2) (hB_deg u.1 u.2)
  have hdeg_inr : ∀ r : Fin 4, (incidentEdges Gt (Sum.inr r) ∩ Dsub).card = 1 := by
    intro r
    have her_sh : e r ∈ shoreEdges G S :=
      Finset.mem_union_right _ (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ r))
    have heq : incidentEdges Gt (Sum.inr r) ∩ Dsub = {⟨e r, her_sh⟩} := by
      ext f
      rw [Finset.mem_inter, Finset.mem_singleton]
      have hinc_iff := mem_incidentEdges_fourCutTermGraph_inr_iff hinj hcut_eq r f
      change f ∈ incidentEdges Gt (Sum.inr r) ↔ f.1 = e r at hinc_iff
      rw [hinc_iff]
      simp only [Dsub, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hcut_sd r⟩⟩
    rw [heq, Finset.card_singleton]
  have hsum_split :
      (∑ w ∈ Cfin, (incidentEdges Gt w ∩ Dsub).card) =
        (∑ u ∈ Cint, (incidentEdges Gt (Sum.inl u) ∩ Dsub).card) + Cterm.card := by
    rw [hCfin_eq, Finset.sum_union hCfin_disj, Finset.sum_map, Finset.sum_map]
    congr 1
    simp only [Function.Embedding.inr_apply, hdeg_inr, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_split] at hhand
  have hCint_even : Even (∑ u ∈ Cint, (incidentEdges Gt (Sum.inl u) ∩ Dsub).card) := by
    rw [even_iff_two_dvd]
    refine Finset.dvd_sum (fun u _ => ?_)
    rw [← even_iff_two_dvd]
    rcases hdeg_inl u with h0 | h2
    · rw [h0]; exact ⟨0, rfl⟩
    · rw [h2]; exact even_two
  have hCterm_even : Even Cterm.card := by
    rcases hCint_even with ⟨m, hm⟩
    refine ⟨(internalEdges Gt Cfin ∩ Dsub).card - m, ?_⟩
    omega
  have hCint_le : (∑ u ∈ Cint, (incidentEdges Gt (Sum.inl u) ∩ Dsub).card) ≤ 2 * Cint.card := by
    calc (∑ u ∈ Cint, (incidentEdges Gt (Sum.inl u) ∩ Dsub).card)
        ≤ ∑ _u ∈ Cint, 2 := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          rcases hdeg_inl u with h0 | h2 <;> omega
      _ = 2 * Cint.card := by simp [mul_comm]
  -- Connectedness lower bound `Cfin.card ≤ (internalEdges Gt Cfin ∩ Dsub).card + 1`
  have hconn_bound : Cfin.card ≤ (internalEdges Gt Cfin ∩ Dsub).card + 1 := by
    have htree := C₀.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    have hvert_eq : Nat.card ↥C₀ = Cfin.card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe Cfin]
      refine Fintype.card_of_bijective
        (f := fun x : ↥C₀ => (⟨x.1, (hmem_Cfin x.1).mpr ((SimpleGraph.ConnectedComponent.mem_supp_iff C₀ x.1).mp x.2)⟩ : Cfin)) ?_
      refine ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
      · dsimp at h
        exact Subtype.ext (congrArg (Subtype.val : Cfin → _) h)
      · exact ⟨⟨y.1, (SimpleGraph.ConnectedComponent.mem_supp_iff C₀ y.1).mpr ((hmem_Cfin y.1).mp y.2)⟩, rfl⟩
    have hedge_le : Nat.card C₀.toSimpleGraph.edgeSet ≤ (internalEdges Gt Cfin ∩ Dsub).card := by
      rw [Nat.card_eq_fintype_card]
      have hex_f : ∀ s : C₀.toSimpleGraph.edgeSet,
          ∃ f ∈ internalEdges Gt Cfin ∩ Dsub,
            s.1.map Subtype.val = s(Gt.src f, Gt.dst f) := by
        rintro ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.ConnectedComponent.toSimpleGraph_adj] at hs
          rcases hs with ⟨f, hfD, hxy⟩
          have hxC : x.1 ∈ Cfin := (hmem_Cfin x.1).mpr ((SimpleGraph.ConnectedComponent.mem_supp_iff C₀ x.1).mp x.2)
          have hyC : y.1 ∈ Cfin := (hmem_Cfin y.1).mpr ((SimpleGraph.ConnectedComponent.mem_supp_iff C₀ y.1).mp y.2)
          have hf_int : f ∈ internalEdges Gt Cfin := by
            rw [internalEdges, Finset.mem_filter]
            rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨Finset.mem_univ _, h1 ▸ hxC, h2 ▸ hyC⟩
            · exact ⟨Finset.mem_univ _, h1 ▸ hyC, h2 ▸ hxC⟩
          refine ⟨f, Finset.mem_inter.mpr ⟨hf_int, hfD⟩, ?_⟩
          dsimp
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; exact Sym2.eq_swap
      choose g hg_mem hg_eq using hex_f
      have hg_inj : Function.Injective (fun s : C₀.toSimpleGraph.edgeSet => (⟨g s, hg_mem s⟩ : ↥(internalEdges Gt Cfin ∩ Dsub))) := by
        intro s₁ s₂ h
        have hval : g s₁ = g s₂ := congrArg Subtype.val h
        apply Subtype.ext
        apply Sym2.map.injective Subtype.val_injective
        rw [hg_eq s₁, hg_eq s₂, hval]
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hg_inj
    omega
  have h0_mem : (0 : Fin 4) ∈ Cterm := by
    simp only [Cterm, Finset.mem_filter, Finset.mem_univ, true_and, hmem_Cfin, C₀]
  have hCterm_pos : 1 ≤ Cterm.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hCterm_le2 : Cterm.card ≤ 2 := by omega
  have hCterm_eq2 : Cterm.card = 2 := by
    rcases hCterm_even with ⟨k, hk⟩; omega
  have herase_card : (Cterm.erase 0).card = 1 := by
    rw [Finset.card_erase_of_mem h0_mem, hCterm_eq2]
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp herase_card
  have hr_mem_erase : r ∈ Cterm.erase 0 := by rw [hr_eq]; exact Finset.mem_singleton_self r
  have hr_ne0 : r ≠ 0 := (Finset.mem_erase.mp hr_mem_erase).1
  have hCterm_pair : Cterm = {0, r} := by
    rw [← Finset.insert_erase h0_mem, hr_eq]
  refine ⟨Cfin, r, hr_ne0, ?_, ?_⟩
  · intro f hf_sd
    exact hno_cross f (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf_sd⟩)
  · intro s
    have hs_term : Sum.inr s ∈ Cfin ↔ s ∈ Cterm := by
      simp only [Cterm, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hs_term, hCterm_pair, Finset.mem_insert, Finset.mem_singleton]

/-- **Component Kempe-Swap Theorem for a Complementary Shore Pair**:
given two subsets `A, B ⊆ shoreEdges G S` that have degree `1` at every vertex of `S` and whose
symmetric difference contains all `4` cut edges `e 0, e 1, e 2, e 3`, the connected component of
terminal `0` in `symmDiff A B` contains a unique second terminal `r ≠ 0` (`r ∈ {1, 2, 3}`), and
swapping `A` and `B` along that component preserves degree `1` at every vertex of `S`, preserves
pointwise `{A, B}` edge multiplicities, and flips `{0, r}` on the `Fin 4` cut trace. -/
theorem exists_kempeSwap_pair
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ f : E, G.src f ≠ G.dst f)
    {S : Finset V} {e : Fin 4 → E}
    (hinj : Function.Injective e) (hcut_eq : cutEdges G S = Finset.univ.image e)
    {A B : Finset E} (_hA_sub : A ⊆ shoreEdges G S) (_hB_sub : B ⊆ shoreEdges G S)
    (hA_deg : ∀ v ∈ S, (incidentEdges G v ∩ A).card = 1)
    (hB_deg : ∀ v ∈ S, (incidentEdges G v ∩ B).card = 1)
    (hcut_sd : ∀ r : Fin 4, e r ∈ symmDiff A B) :
    ∃ (r : Fin 4) (D₀ : Finset E),
      r ≠ 0 ∧
      D₀ ⊆ symmDiff A B ∧
      (∀ v ∈ S, (incidentEdges G v ∩ symmDiff A D₀).card = 1) ∧
      (∀ v ∈ S, (incidentEdges G v ∩ symmDiff B D₀).card = 1) ∧
      (∀ f : E, (if f ∈ symmDiff A D₀ then 1 else 0) + (if f ∈ symmDiff B D₀ then 1 else 0) =
        (if f ∈ A then 1 else 0) + (if f ∈ B then 1 else 0)) ∧
      (∀ s : Fin 4, e s ∈ D₀ ↔ s = 0 ∨ s = r) := by
  obtain ⟨Cfin, r, hr_ne0, hno_cross, hterm_iff⟩ :=
    exists_kempeComponent_finset hloop hinj hcut_eq hA_deg hB_deg hcut_sd
  let Gt := fourCutTermGraph G S e
  let Dsub : Finset {f : E // f ∈ shoreEdges G S} :=
    Finset.univ.filter (fun f => f.1 ∈ symmDiff A B)
  let D₀ : Finset E := (internalEdges Gt Cfin ∩ Dsub).image Subtype.val
  have hD₀_sub : D₀ ⊆ symmDiff A B := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨x, hx, rfl⟩
    have hxD := (Finset.mem_inter.mp hx).2
    simpa only [Dsub, Finset.mem_filter, Finset.mem_univ, true_and] using hxD
  have hinc_D₀ : ∀ (u : {v : V // v ∈ S}),
      incidentEdges G u.1 ∩ D₀ =
        if Sum.inl u ∈ Cfin then symmDiff (incidentEdges G u.1 ∩ A) (incidentEdges G u.1 ∩ B) else ∅ := by
    intro u
    ext f
    by_cases huC : Sum.inl u ∈ Cfin
    · simp only [huC, ↓reduceIte, Finset.mem_inter, D₀, Finset.mem_image, Finset.mem_symmDiff]
      constructor
      · rintro ⟨hinc, x, hx, rfl⟩
        have hxD := hx.2
        simp only [Dsub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff] at hxD
        rcases hxD with h1 | h2
        · exact Or.inl ⟨⟨hinc, h1.1⟩, fun hb => h1.2 hb.2⟩
        · exact Or.inr ⟨⟨hinc, h2.1⟩, fun ha => h2.2 ha.2⟩
      · intro hsd
        have hinc : f ∈ incidentEdges G u.1 := by
          rcases hsd with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
        have hf_sd : f ∈ symmDiff A B := by
          rw [Finset.mem_symmDiff]
          rcases hsd with ⟨⟨_, ha⟩, hnb⟩ | ⟨⟨_, hb⟩, hna⟩
          · exact Or.inl ⟨ha, fun hb => hnb ⟨hinc, hb⟩⟩
          · exact Or.inr ⟨hb, fun ha => hna ⟨hinc, ha⟩⟩
        have hf_sh : f ∈ shoreEdges G S := incidentEdges_subset_shoreEdges G u.2 hinc
        refine ⟨hinc, ⟨f, hf_sh⟩, ⟨?_, ?_⟩, rfl⟩
        · have hinc_t : (⟨f, hf_sh⟩ : {x // x ∈ shoreEdges G S}) ∈ incidentEdges Gt (Sum.inl u) :=
            (mem_incidentEdges_fourCutTermGraph_inl_iff G S e u ⟨f, hf_sh⟩).mpr hinc
          rw [incidentEdges, Finset.mem_filter] at hinc_t
          by_contra hnot_int
          have hcross : CrossesCut Gt Cfin ⟨f, hf_sh⟩ := by
            rw [internalEdges, Finset.mem_filter] at hnot_int
            unfold CrossesCut
            rcases hinc_t.2 with hd_eq | hs_eq
            · exact Or.inr ⟨fun hsC => hnot_int ⟨Finset.mem_univ _, hsC, hd_eq ▸ huC⟩, hd_eq ▸ huC⟩
            · exact Or.inl ⟨hs_eq ▸ huC, fun hdC => hnot_int ⟨Finset.mem_univ _, hs_eq ▸ huC, hdC⟩⟩
          exact hno_cross ⟨f, hf_sh⟩ hf_sd ((mem_cutEdges_iff Gt Cfin _).mpr hcross)
        · simp only [Dsub, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hf_sd
    · simp only [huC, ↓reduceIte, Finset.mem_inter, D₀, Finset.mem_image, Finset.notMem_empty,
        iff_false, not_and]
      rintro hinc ⟨x, hx, rfl⟩
      have hx_int := hx.1
      rw [internalEdges, Finset.mem_filter] at hx_int
      have hinc_t : x ∈ incidentEdges Gt (Sum.inl u) :=
        (mem_incidentEdges_fourCutTermGraph_inl_iff G S e u x).mpr hinc
      rw [incidentEdges, Finset.mem_filter] at hinc_t
      rcases hinc_t.2 with hd_eq | hs_eq
      · exact huC (hd_eq ▸ hx_int.2.2)
      · exact huC (hs_eq ▸ hx_int.2.1)
  have hcut_D₀ : ∀ s : Fin 4, e s ∈ D₀ ↔ s = 0 ∨ s = r := by
    intro s
    have hes_sh : e s ∈ shoreEdges G S :=
      Finset.mem_union_right _ (by rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ s))
    have hes_cut : e s ∈ cutEdges G S := by
      rw [hcut_eq]; exact Finset.mem_image_of_mem e (Finset.mem_univ s)
    have hes_not_int : e s ∉ internalEdges G S := by
      rcases edge_trichotomy_of_cut G S (e s) with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact False.elim (h hes_cut)
      · exact h
      · exact h
    have hes_Dsub : (⟨e s, hes_sh⟩ : {x // x ∈ shoreEdges G S}) ∈ Dsub := by
      simp only [Dsub, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcut_sd s
    have hmem_D₀_iff : e s ∈ D₀ ↔ Sum.inr s ∈ Cfin := by
      simp only [D₀, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, hval⟩
        have hx_eq : x = ⟨e s, hes_sh⟩ := Subtype.ext hval
        rw [hx_eq] at hx
        have hx_int := (Finset.mem_inter.mp hx).1
        rw [internalEdges, Finset.mem_filter] at hx_int
        have hdst : Gt.dst ⟨e s, hes_sh⟩ = Sum.inr s := by
          dsimp [Gt, fourCutTermGraph]
          simp [hes_not_int, fourCutIndex_apply hinj s]
        exact hdst ▸ hx_int.2.2
      · intro hsC
        refine ⟨⟨e s, hes_sh⟩, Finset.mem_inter.mpr ⟨?_, hes_Dsub⟩, rfl⟩
        have hdst : Gt.dst ⟨e s, hes_sh⟩ = Sum.inr s := by
          dsimp [Gt, fourCutTermGraph]
          simp [hes_not_int, fourCutIndex_apply hinj s]
        by_contra hnot_int
        have hcross : CrossesCut Gt Cfin ⟨e s, hes_sh⟩ := by
          rw [internalEdges, Finset.mem_filter] at hnot_int
          exact Or.inr ⟨fun hs_in => hnot_int ⟨Finset.mem_univ _, hs_in, hdst.symm ▸ hsC⟩,
            hdst.symm ▸ hsC⟩
        exact hno_cross ⟨e s, hes_sh⟩ (hcut_sd s) ((mem_cutEdges_iff Gt Cfin _).mpr hcross)
    rw [hmem_D₀_iff, hterm_iff s]
  refine ⟨r, D₀, hr_ne0, hD₀_sub, ?_, ?_, ?_, hcut_D₀⟩
  · intro v hv
    rw [finset_inter_symmDiff, hinc_D₀ ⟨v, hv⟩]
    split_ifs with huC
    · rw [symmDiff_symmDiff_cancel_left]; exact hB_deg v hv
    · rw [finset_symmDiff_empty]; exact hA_deg v hv
  · intro v hv
    rw [finset_inter_symmDiff, hinc_D₀ ⟨v, hv⟩]
    split_ifs with huC
    · rw [symmDiff_comm (incidentEdges G v ∩ A), symmDiff_symmDiff_cancel_left]; exact hA_deg v hv
    · rw [finset_symmDiff_empty]; exact hB_deg v hv
  · intro f
    by_cases hfD : f ∈ D₀
    · have hsd := hD₀_sub hfD
      rw [Finset.mem_symmDiff] at hsd
      simp only [Finset.mem_symmDiff]
      rcases hsd with ⟨hA, hB⟩ | ⟨hB, hA⟩ <;> simp [hA, hB, hfD]
    · simp only [Finset.mem_symmDiff, hfD, not_false_eq_true, and_true, false_and, or_false]

private lemma fourCutAtom_symmDiff_pair (x r : Fin 4) (hr : r ≠ 0) :
    ∃ y : Fin 4, y ≠ x ∧
      ((symmDiff (fourCutAtom x).1 {0, r} = (fourCutAtom y).1 ∧
          symmDiff (fourCutAtom x).2 {0, r} = (fourCutAtom y).2) ∨
        (symmDiff (fourCutAtom x).1 {0, r} = (fourCutAtom y).2 ∧
          symmDiff (fourCutAtom x).2 {0, r} = (fourCutAtom y).1)) := by
  fin_cases x <;> fin_cases r
  · exact False.elim (hr rfl)
  · exact ⟨1, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact ⟨2, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact ⟨3, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact False.elim (hr rfl)
  · exact ⟨0, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact ⟨3, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact ⟨2, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact False.elim (hr rfl)
  · exact ⟨3, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact ⟨0, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact ⟨1, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact False.elim (hr rfl)
  · exact ⟨2, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact ⟨1, by decide, Or.inr ⟨by decide, by decide⟩⟩
  · exact ⟨0, by decide, Or.inr ⟨by decide, by decide⟩⟩

private lemma fourCutAtom_symmDiff_eq_univ (x : Fin 4) :
    symmDiff (fourCutAtom x).1 (fourCutAtom x).2 = Finset.univ := by
  fin_cases x <;> decide

/-- **Independent Double-Kempe Loop Rule**:
if shore `S` admits a shore `6`-cover `M` of loop boundary type `(x, x)`, then there exist
`y ≠ x` and `z ≠ x` such that `S` admits shore `6`-covers of boundary types `(x, y)`, `(x, z)`,
and `(y, z)`. -/
theorem loop_double_kempe_of_shoreHasType
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ f : E, G.src f ≠ G.dst f)
    {S : Finset V} {e : Fin 4 → E}
    (hinj : Function.Injective e) (hcut_eq : cutEdges G S = Finset.univ.image e)
    {M : Fin 6 → Finset E} (hM : IsShoreSixCover G S M) {x : Fin 4}
    (htype : ShoreHasType e M x x) :
    ∃ y ≠ x, ∃ z ≠ x,
      (∃ M₁, IsShoreSixCover G S M₁ ∧ ShoreHasType e M₁ x y) ∧
      (∃ M₂, IsShoreSixCover G S M₂ ∧ ShoreHasType e M₂ x z) ∧
      (∃ M₃, IsShoreSixCover G S M₃ ∧ ShoreHasType e M₃ y z) := by
  rcases htype with ⟨σ, hσ⟩
  let N : Fin 6 → Finset E := fun k => M (σ k)
  have hN : IsShoreSixCover G S N := permute_isShoreSixCover hM σ
  have hNB : ∀ k : Fin 6, shoreBoundarySet e N k = fourCutTypeTuple x x k := hσ
  have hcut_sd01 : ∀ r : Fin 4, e r ∈ symmDiff (N 0) (N 1) := by
    intro r
    have hsd := fourCutAtom_symmDiff_eq_univ x
    have hmem : r ∈ symmDiff (shoreBoundarySet e N 0) (shoreBoundarySet e N 1) := by
      rw [hNB 0, hNB 1]; dsimp [fourCutTypeTuple]; rw [hsd]; exact Finset.mem_univ r
    simpa only [shoreBoundarySet, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
      true_and] using hmem
  have hcut_sd23 : ∀ r : Fin 4, e r ∈ symmDiff (N 2) (N 3) := by
    intro r
    have hsd := fourCutAtom_symmDiff_eq_univ x
    have hmem : r ∈ symmDiff (shoreBoundarySet e N 2) (shoreBoundarySet e N 3) := by
      rw [hNB 2, hNB 3]; dsimp [fourCutTypeTuple]; rw [hsd]; exact Finset.mem_univ r
    simpa only [shoreBoundarySet, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
      true_and] using hmem
  obtain ⟨r₁, D₁, hr₁, hD₁_sub, hdeg1a, hdeg1b, hcov1, hcut1⟩ :=
    exists_kempeSwap_pair hloop hinj hcut_eq (hN.1 0) (hN.1 1) (hN.2.1 0) (hN.2.1 1) hcut_sd01
  obtain ⟨r₂, D₂, hr₂, hD₂_sub, hdeg2a, hdeg2b, hcov2, hcut2⟩ :=
    exists_kempeSwap_pair hloop hinj hcut_eq (hN.1 2) (hN.1 3) (hN.2.1 2) (hN.2.1 3) hcut_sd23
  obtain ⟨y, hyx, hy_eq⟩ := fourCutAtom_symmDiff_pair x r₁ hr₁
  obtain ⟨z, hzx, hz_eq⟩ := fourCutAtom_symmDiff_pair x r₂ hr₂
  have hD₁_sh : D₁ ⊆ shoreEdges G S :=
    hD₁_sub.trans (Finset.symmDiff_subset_union.trans (Finset.union_subset (hN.1 0) (hN.1 1)))
  have hD₂_sh : D₂ ⊆ shoreEdges G S :=
    hD₂_sub.trans (Finset.symmDiff_subset_union.trans (Finset.union_subset (hN.1 2) (hN.1 3)))
  -- Helper packaging a swapped `Fin 6` family on `(0, 1)` and/or `(2, 3)`
  let mkFam (b01 b23 : Bool) : Fin 6 → Finset E
    | 0 => if b01 then symmDiff (N 0) D₁ else N 0
    | 1 => if b01 then symmDiff (N 1) D₁ else N 1
    | 2 => if b23 then symmDiff (N 2) D₂ else N 2
    | 3 => if b23 then symmDiff (N 3) D₂ else N 3
    | 4 => N 4
    | 5 => N 5
  have hmk_cover : ∀ b01 b23 : Bool, IsShoreSixCover G S (mkFam b01 b23) := by
    intro b01 b23
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> dsimp [mkFam] <;> try split_ifs
      all_goals
        first
        | exact hN.1 _
        | exact Finset.symmDiff_subset_union.trans (Finset.union_subset (hN.1 _) hD₁_sh)
        | exact Finset.symmDiff_subset_union.trans (Finset.union_subset (hN.1 _) hD₂_sh)
    · intro i v hv
      fin_cases i <;> dsimp [mkFam] <;> try split_ifs
      all_goals
        first
        | exact hN.2.1 _ v hv
        | exact hdeg1a v hv
        | exact hdeg1b v hv
        | exact hdeg2a v hv
        | exact hdeg2b v hv
    · intro f hf
      have hsum_eq :
          (∑ i : Fin 6, if f ∈ mkFam b01 b23 i then 1 else 0) =
            (∑ i : Fin 6, if f ∈ N i then 1 else 0) := by
        simp only [Fin.sum_univ_six, mkFam]
        have h1 := hcov1 f
        have h2 := hcov2 f
        cases b01 <;> cases b23 <;> dsimp <;> omega
      have hcard_as_sum : ∀ F : Fin 6 → Finset E,
          (Finset.univ.filter (fun i : Fin 6 => f ∈ F i)).card =
            ∑ i : Fin 6, if f ∈ F i then 1 else 0 := by
        intro F; simp [Finset.sum_boole]
      rw [hcard_as_sum, hsum_eq, ← hcard_as_sum, hN.2.2 f hf]
  have hbnd_sd1 :
      ∀ b23,
        shoreBoundarySet e (mkFam true b23) 0 = symmDiff (fourCutAtom x).1 {0, r₁} ∧
        shoreBoundarySet e (mkFam true b23) 1 = symmDiff (fourCutAtom x).2 {0, r₁} := by
    intro b23
    have h0 : shoreBoundarySet e N 0 = (fourCutAtom x).1 := hNB 0
    have h1 : shoreBoundarySet e N 1 = (fourCutAtom x).2 := hNB 1
    constructor
    · rw [← h0]; ext s
      simp [mkFam, shoreBoundarySet, Finset.mem_symmDiff, hcut1 s]
    · rw [← h1]; ext s
      simp [mkFam, shoreBoundarySet, Finset.mem_symmDiff, hcut1 s]
  have hbnd_sd2 :
      ∀ b01,
        shoreBoundarySet e (mkFam b01 true) 2 = symmDiff (fourCutAtom x).1 {0, r₂} ∧
        shoreBoundarySet e (mkFam b01 true) 3 = symmDiff (fourCutAtom x).2 {0, r₂} := by
    intro b01
    have h2 : shoreBoundarySet e N 2 = (fourCutAtom x).1 := hNB 2
    have h3 : shoreBoundarySet e N 3 = (fourCutAtom x).2 := hNB 3
    constructor
    · rw [← h2]; ext s
      simp [mkFam, shoreBoundarySet, Finset.mem_symmDiff, hcut2 s]
    · rw [← h3]; ext s
      simp [mkFam, shoreBoundarySet, Finset.mem_symmDiff, hcut2 s]
  -- Helper proving `ShoreHasType` of `mkFam` via explicit pattern-matched involutions on `Fin 6`
  let swap01f : Fin 6 → Fin 6 | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  let swap23f : Fin 6 → Fin 6 | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5
  let swapBothf : Fin 6 → Fin 6 | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5
  have hswap01_inv : Function.LeftInverse swap01f swap01f := by intro k; fin_cases k <;> rfl
  have hswap23_inv : Function.LeftInverse swap23f swap23f := by intro k; fin_cases k <;> rfl
  have hswapBoth_inv : Function.LeftInverse swapBothf swapBothf := by intro k; fin_cases k <;> rfl
  let perm01 : Equiv.Perm (Fin 6) := ⟨swap01f, swap01f, hswap01_inv, hswap01_inv⟩
  let perm23 : Equiv.Perm (Fin 6) := ⟨swap23f, swap23f, hswap23_inv, hswap23_inv⟩
  let permBoth : Equiv.Perm (Fin 6) := ⟨swapBothf, swapBothf, hswapBoth_inv, hswapBoth_inv⟩
  have htype_of_pairs :
      ∀ (F : Fin 6 → Finset E) (u w : Fin 4),
        ((shoreBoundarySet e F 0 = (fourCutAtom u).1 ∧ shoreBoundarySet e F 1 = (fourCutAtom u).2) ∨
         (shoreBoundarySet e F 0 = (fourCutAtom u).2 ∧ shoreBoundarySet e F 1 = (fourCutAtom u).1)) →
        ((shoreBoundarySet e F 2 = (fourCutAtom w).1 ∧ shoreBoundarySet e F 3 = (fourCutAtom w).2) ∨
         (shoreBoundarySet e F 2 = (fourCutAtom w).2 ∧ shoreBoundarySet e F 3 = (fourCutAtom w).1)) →
        shoreBoundarySet e F 4 = ∅ → shoreBoundarySet e F 5 = ∅ →
        ShoreHasType e F u w := by
    intro F u w hu hw h4 h5
    rcases hu with ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩ <;> rcases hw with ⟨hw2, hw3⟩ | ⟨hw2, hw3⟩
    · refine ⟨Equiv.refl _, fun k => ?_⟩
      fin_cases k <;> dsimp [fourCutTypeTuple] <;> assumption
    · refine ⟨perm23, fun k => ?_⟩
      fin_cases k <;> dsimp [perm23, swap23f, fourCutTypeTuple] <;> assumption
    · refine ⟨perm01, fun k => ?_⟩
      fin_cases k <;> dsimp [perm01, swap01f, fourCutTypeTuple] <;> assumption
    · refine ⟨permBoth, fun k => ?_⟩
      fin_cases k <;> dsimp [permBoth, swapBothf, fourCutTypeTuple] <;> assumption
  have hpair01_true : ∀ b23,
      (shoreBoundarySet e (mkFam true b23) 0 = (fourCutAtom y).1 ∧
        shoreBoundarySet e (mkFam true b23) 1 = (fourCutAtom y).2) ∨
      (shoreBoundarySet e (mkFam true b23) 0 = (fourCutAtom y).2 ∧
        shoreBoundarySet e (mkFam true b23) 1 = (fourCutAtom y).1) := by
    intro b23
    rw [(hbnd_sd1 b23).1, (hbnd_sd1 b23).2]; exact hy_eq
  have hpair23_true : ∀ b01,
      (shoreBoundarySet e (mkFam b01 true) 2 = (fourCutAtom z).1 ∧
        shoreBoundarySet e (mkFam b01 true) 3 = (fourCutAtom z).2) ∨
      (shoreBoundarySet e (mkFam b01 true) 2 = (fourCutAtom z).2 ∧
        shoreBoundarySet e (mkFam b01 true) 3 = (fourCutAtom z).1) := by
    intro b01
    rw [(hbnd_sd2 b01).1, (hbnd_sd2 b01).2]; exact hz_eq
  refine ⟨y, hyx, z, hzx, ?_, ?_, ?_⟩
  · refine ⟨mkFam true false, hmk_cover true false, shoreHasType_symm ?_⟩
    refine htype_of_pairs (mkFam true false) y x (hpair01_true false)
      (Or.inl ⟨hNB 2, hNB 3⟩) (hNB 4) (hNB 5)
  · refine ⟨mkFam false true, hmk_cover false true, ?_⟩
    refine htype_of_pairs (mkFam false true) x z (Or.inl ⟨hNB 0, hNB 1⟩)
      (hpair23_true false) (hNB 4) (hNB 5)
  · refine ⟨mkFam true true, hmk_cover true true, ?_⟩
    refine htype_of_pairs (mkFam true true) y z (hpair01_true true)
      (hpair23_true true) (hNB 4) (hNB 5)

end TruthMines.BergeFulkersonConjecture
