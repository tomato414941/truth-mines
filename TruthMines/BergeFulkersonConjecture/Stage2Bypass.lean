import TruthMines.BergeFulkersonConjecture.Stage2TwoBridge

/-!
# Stage 2 Capacitated Packing, Dead-End-Free `(M_c, B_c)` Switching, and Bypass Identity

Establishes the machine-checked switching and barrier-bypass infrastructure for Stage 2
(`ℱℛ(G) → 𝒬₄(G)` on reduced girth-`≥ 5` snarks):
1. **Capacitated Packing Equivalence**: `(M₀, M₁, M₂) ∈ ℱℛ(G) ∧ M₃ ⊆ supp(𝒢₃(M₀, M₁, M₂))` holds if
   and only if `M₀, M₁, M₂` are `1`-factors of `G` and every edge `e : E` satisfies the capacity
   bound `1_{M₀}(e) + 1_{M₁}(e) + 1_{M₂}(e) ≤ 2 - 1_{M₃}(e)` (and when `M₃` is a `1`-factor,
   `![M₀, M₁, M₂, M₃]` is a `4`-packing `IsFourPacking G`).
2. **Dead-End-Free `M₃`-Preserving Switching Graph**: for any partial matching `M₃`
   (`IsMatching G M₃`) contained in `supp(𝒢₃(M₀, M₁, M₂))`, the blue edge set
   `switchBlueEdges M₀ M₁ M₂ M₃` (`supp(𝒢₃ - M₃)`) has at least one edge outside `M_c` incident to
   every vertex `v : V`, and replacing `M₀` (or by symmetry `M₁, M₂`) by any `1`-factor
   `M₀' ⊆ M₀ ∪ (switchBlueEdges M₀ M₁ M₂ M₃ \ M₀)` preserves `IsFanRaspaudTriple`, keeps
   `M₃ ⊆ supp(𝒢₃(M₀', M₁, M₂))` intact, and inserts every switched-out edge `e ∈ M₀ \ M₀'` into
   `supp(𝒢₃(M₀', M₁, M₂))`.
3. **Gallai–Edmonds Algebraic Bypass Identity**: for any barrier `S : Finset V` and pairwise
   disjoint component family `K : ι → Finset V` in `V \ S` with residual set
   `R = (S ∪ univ.biUnion K)ᶜ`,
   `2 * |E_G(D_inter)| + |E_G(D, R)| + 3 * |S| = (∑ i, |∂_G(K_i)|) + 2 * |E(G[S])| + |E_G(S, R)|`,
   forcing `2 * |E_G(D_inter)| + |E_G(D, R)| ≥ 6 * k` whenever `|ι| = |S| + 2 * k` and
   `3 ≤ |∂_G(K_i)|`, with every bypass edge having `tripleComplementMult M₀ M₁ M₂ e = 0`.
-/

set_option autoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-! ### Partial Matchings and Capacitated `M₃`-Preserving Packing Equivalence -/

/-- A partial matching (`≤ 1` incident edge at every vertex) in an oriented multigraph `G`. -/
def IsMatching {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M : Finset E) : Prop :=
  ∀ v : V, (incidentEdges G v ∩ M).card ≤ 1

lemma isMatching_of_isOneFactor
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M : Finset E} (hM : IsOneFactor G M) :
    IsMatching G M :=
  fun v => le_of_eq (hM v)

/-- **Capacitated Packing Equivalence**: `(M₀, M₁, M₂)` is a Fan–Raspaud triple with
`M₃ ⊆ tripleSupportEdges M₀ M₁ M₂` if and only if `M₀, M₁, M₂` are `1`-factors of `G` and every
edge `e : E` satisfies `1_{M₀}(e) + 1_{M₁}(e) + 1_{M₂}(e) + 1_{M₃}(e) ≤ 2`. -/
theorem isFanRaspaudTriple_and_subset_support_iff_sum_le
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M₀ M₁ M₂ M₃ : Finset E) :
    (IsFanRaspaudTriple G M₀ M₁ M₂ ∧ M₃ ⊆ tripleSupportEdges M₀ M₁ M₂) ↔
      (IsOneFactor G M₀ ∧ IsOneFactor G M₁ ∧ IsOneFactor G M₂ ∧
        ∀ e : E,
          (if e ∈ M₀ then 1 else 0) + (if e ∈ M₁ then 1 else 0) +
          (if e ∈ M₂ then 1 else 0) + (if e ∈ M₃ then 1 else 0) ≤ 2) := by
  constructor
  · rintro ⟨⟨h0, h1, h2, hemp⟩, hsub⟩
    refine ⟨h0, h1, h2, fun e => ?_⟩
    have hnot : ¬ (e ∈ M₀ ∧ e ∈ M₁ ∧ e ∈ M₂) := by
      rintro ⟨hm0, hm1, hm2⟩
      have hm : e ∈ M₀ ∩ M₁ ∩ M₂ := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hm0, hm1⟩, hm2⟩
      rw [hemp] at hm
      exact Finset.notMem_empty e hm
    by_cases hm3 : e ∈ M₃
    · have hpos : 0 < tripleComplementMult M₀ M₁ M₂ e :=
        (Finset.mem_filter.mp (hsub hm3)).2
      unfold tripleComplementMult at hpos
      by_cases hm0 : e ∈ M₀ <;> by_cases hm1 : e ∈ M₁ <;> by_cases hm2 : e ∈ M₂ <;>
        simp_all
    · by_cases hm0 : e ∈ M₀ <;> by_cases hm1 : e ∈ M₁ <;> by_cases hm2 : e ∈ M₂ <;>
        simp_all
  · rintro ⟨h0, h1, h2, hcap⟩
    refine ⟨⟨h0, h1, h2, ?_⟩, ?_⟩
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro e hm
      rcases Finset.mem_inter.mp hm with ⟨hm01, hm2⟩
      rcases Finset.mem_inter.mp hm01 with ⟨hm0, hm1⟩
      have hc := hcap e
      simp [hm0, hm1, hm2] at hc
      omega
    · intro e hm3
      rw [tripleSupportEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ e, ?_⟩
      have hc := hcap e
      unfold tripleComplementMult
      by_cases hm0 : e ∈ M₀ <;> by_cases hm1 : e ∈ M₁ <;> by_cases hm2 : e ∈ M₂ <;>
        simp_all

/-- Any `1`-factor `M₃ ⊆ tripleSupportEdges M₀ M₁ M₂` of a Fan–Raspaud triple `(M₀, M₁, M₂)`
assembles directly into a `4`-packing `IsFourPacking G ![M₀, M₁, M₂, M₃]`. -/
theorem isFourPacking_of_isFanRaspaudTriple_of_isOneFactor_subset
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M₀ M₁ M₂ M₃ : Finset E}
    (hFR : IsFanRaspaudTriple G M₀ M₁ M₂)
    (hM3 : IsOneFactor G M₃) (hsub : M₃ ⊆ tripleSupportEdges M₀ M₁ M₂) :
    IsFourPacking G ![M₀, M₁, M₂, M₃] := by
  rcases (isFanRaspaudTriple_and_subset_support_iff_sum_le G M₀ M₁ M₂ M₃).mp ⟨hFR, hsub⟩ with
    ⟨h0, h1, h2, hcap⟩
  refine ⟨?_, fun e => ?_⟩
  · intro i
    fin_cases i <;> simpa
  · have hcard :
        ((Finset.univ : Finset (Fin 4)).filter (fun i => e ∈ (![M₀, M₁, M₂, M₃] : Fin 4 → Finset E) i)).card =
          ∑ i : Fin 4, (if e ∈ (![M₀, M₁, M₂, M₃] : Fin 4 → Finset E) i then 1 else 0) := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hcard, Fin.sum_univ_four]
    have hc := hcap e
    by_cases hm0 : e ∈ M₀ <;> by_cases hm1 : e ∈ M₁ <;>
      by_cases hm2 : e ∈ M₂ <;> by_cases hm3 : e ∈ M₃ <;>
      simp_all

/-! ### Dead-End-Free `M₃`-Preserving `(M_c, B_c)` Switching Graph -/

/-- Support of `W₂ = 𝒢₃(M₀, M₁, M₂) - M₃`: edges `e : E` with residual multiplicity
`tripleComplementMult M₀ M₁ M₂ e ≥ 1 + 1_{M₃}(e)`. -/
def switchBlueEdges {E : Type} [Fintype E] [DecidableEq E]
    (M₀ M₁ M₂ M₃ : Finset E) : Finset E :=
  Finset.univ.filter (fun e => 1 + (if e ∈ M₃ then 1 else 0) ≤ tripleComplementMult M₀ M₁ M₂ e)

/-- **Dead-End-Free Blue Degree Bound**: for every loopless cubic multigraph `G`, every Fan–Raspaud
triple `(M₀, M₁, M₂)`, every partial matching `M₃` (`IsMatching G M₃`), and every vertex `v : V`,
`v` is incident to at least one edge of `switchBlueEdges M₀ M₁ M₂ M₃ \ M₀` (so every
`(M₀, switchBlueEdges \ M₀)`-alternating walk is dead-end-free). -/
theorem nonempty_incidentEdges_inter_switchBlueEdges_sdiff
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M₀ M₁ M₂ M₃ : Finset E} (hFR : IsFanRaspaudTriple G M₀ M₁ M₂)
    (hM3 : IsMatching G M₃) (v : V) :
    (incidentEdges G v ∩ (switchBlueEdges M₀ M₁ M₂ M₃ \ M₀)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsum3 := sum_tripleComplementMult_incidentEdges_eq_three hcubic hFR v
  have hle :
      ∀ e ∈ incidentEdges G v,
        tripleComplementMult M₀ M₁ M₂ e ≤
          (if e ∈ M₀ then 1 else 0) + (if e ∈ M₃ then 1 else 0) := by
    intro e he
    by_cases hm0 : e ∈ M₀
    · unfold tripleComplementMult
      by_cases hm1 : e ∈ M₁ <;> by_cases hm2 : e ∈ M₂ <;> by_cases hm3 : e ∈ M₃ <;>
        simp [hm0, hm1, hm2, hm3]
    · have hnot_blue : e ∉ switchBlueEdges M₀ M₁ M₂ M₃ := by
        intro hb
        have hm : e ∈ incidentEdges G v ∩ (switchBlueEdges M₀ M₁ M₂ M₃ \ M₀) :=
          Finset.mem_inter.mpr ⟨he, Finset.mem_sdiff.mpr ⟨hb, hm0⟩⟩
        rw [hemp] at hm
        exact Finset.notMem_empty e hm
      rw [switchBlueEdges, Finset.mem_filter] at hnot_blue
      have hlt : ¬ (1 + (if e ∈ M₃ then 1 else 0) ≤ tripleComplementMult M₀ M₁ M₂ e) :=
        fun h => hnot_blue ⟨Finset.mem_univ e, h⟩
      simp only [hm0, ↓reduceIte, zero_add]
      omega
  have hsum_le :
      ∑ e ∈ incidentEdges G v, tripleComplementMult M₀ M₁ M₂ e ≤
        ∑ e ∈ incidentEdges G v, ((if e ∈ M₀ then 1 else 0) + (if e ∈ M₃ then 1 else 0)) :=
    Finset.sum_le_sum hle
  have hind : ∀ (M : Finset E),
      ∑ e ∈ incidentEdges G v, (if e ∈ M then 1 else 0) = (incidentEdges G v ∩ M).card := by
    intro M
    rw [← Finset.sum_filter]
    have hf : (incidentEdges G v).filter (fun e => e ∈ M) = incidentEdges G v ∩ M := by
      ext e; simp
    rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, hind M₀, hind M₃, hFR.1 v] at hsum_le
  have hm3_le := hM3 v
  omega

/-- **`M₃`-Preserving Fan–Raspaud Switching Theorem**: replacing `M₀` by any `1`-factor
`M₀' ⊆ M₀ ∪ switchBlueEdges M₀ M₁ M₂ M₃` yields a new Fan–Raspaud triple `(M₀', M₁, M₂)` whose
support `tripleSupportEdges M₀' M₁ M₂` preserves `M₃`, inserts every switched-out edge `M₀ \ M₀'`,
and retains every untouched edge `tripleSupportEdges M₀ M₁ M₂ \ (M₀' \ M₀)`. -/
theorem switch_preserves_isFanRaspaudTriple_and_matching
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M₀ M₁ M₂ M₃ M₀' : Finset E}
    (hFR : IsFanRaspaudTriple G M₀ M₁ M₂)
    (hsubM3 : M₃ ⊆ tripleSupportEdges M₀ M₁ M₂)
    (hM0' : IsOneFactor G M₀')
    (hsub' : M₀' ⊆ M₀ ∪ switchBlueEdges M₀ M₁ M₂ M₃) :
    IsFanRaspaudTriple G M₀' M₁ M₂ ∧
    M₃ ⊆ tripleSupportEdges M₀' M₁ M₂ ∧
    (M₀ \ M₀') ⊆ tripleSupportEdges M₀' M₁ M₂ ∧
    (tripleSupportEdges M₀ M₁ M₂ \ (M₀' \ M₀)) ⊆ tripleSupportEdges M₀' M₁ M₂ := by
  rcases (isFanRaspaudTriple_and_subset_support_iff_sum_le G M₀ M₁ M₂ M₃).mp ⟨hFR, hsubM3⟩ with
    ⟨_, h1, h2, hcap⟩
  have hcap' :
      ∀ e : E,
        (if e ∈ M₀' then 1 else 0) + (if e ∈ M₁ then 1 else 0) +
        (if e ∈ M₂ then 1 else 0) + (if e ∈ M₃ then 1 else 0) ≤ 2 := by
    intro e
    by_cases hm0' : e ∈ M₀'
    · rcases Finset.mem_union.mp (hsub' hm0') with hm0 | hblue
      · have hc := hcap e
        simp [hm0', hm0] at hc ⊢
        exact hc
      · have hb : 1 + (if e ∈ M₃ then 1 else 0) ≤ tripleComplementMult M₀ M₁ M₂ e :=
          (Finset.mem_filter.mp hblue).2
        unfold tripleComplementMult at hb
        by_cases hm0 : e ∈ M₀ <;> by_cases hm1 : e ∈ M₁ <;>
          by_cases hm2 : e ∈ M₂ <;> by_cases hm3 : e ∈ M₃ <;>
          simp_all
    · have hc := hcap e
      by_cases hm0 : e ∈ M₀
      · simp_all; omega
      · simp_all
  rcases (isFanRaspaudTriple_and_subset_support_iff_sum_le G M₀' M₁ M₂ M₃).mpr
      ⟨hM0', h1, h2, hcap'⟩ with ⟨hFR', hsubM3'⟩
  refine ⟨hFR', hsubM3', ?_, ?_⟩
  · intro e he
    rcases Finset.mem_sdiff.mp he with ⟨hm0, hnm0'⟩
    rw [tripleSupportEdges, Finset.mem_filter]
    refine ⟨Finset.mem_univ e, ?_⟩
    have hc := hcap e
    unfold tripleComplementMult
    by_cases hm1 : e ∈ M₁ <;> by_cases hm2 : e ∈ M₂ <;> by_cases hm3 : e ∈ M₃ <;>
      simp_all
  · intro e he
    rcases Finset.mem_sdiff.mp he with ⟨hsupp, hnot_add⟩
    have hpos : 0 < tripleComplementMult M₀ M₁ M₂ e := (Finset.mem_filter.mp hsupp).2
    rw [tripleSupportEdges, Finset.mem_filter]
    refine ⟨Finset.mem_univ e, ?_⟩
    rw [Finset.mem_sdiff] at hnot_add
    unfold tripleComplementMult at hpos ⊢
    by_cases hm0' : e ∈ M₀' <;> by_cases hm0 : e ∈ M₀ <;>
      by_cases hm1 : e ∈ M₁ <;> by_cases hm2 : e ∈ M₂ <;>
      simp_all

/-! ### Gallai–Edmonds Algebraic Bypass Identity (`Lemma P2-GallaiEdmonds-BypassIdentity`) -/

/-- Undirected edge set of `G` with one endpoint in `A` and the other endpoint in `B`. -/
def betweenEdges {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (A B : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (G.src e ∈ A ∧ G.dst e ∈ B) ∨ (G.src e ∈ B ∧ G.dst e ∈ A))

/-- Inter-component edges of `G` connecting two distinct vertex blocks `K i` and `K j` (`i ≠ j`). -/
def interBlockEdges {V E ι : Type} [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (G : OrientedGraph V E) (K : ι → Finset V) : Finset E :=
  Finset.univ.filter (fun e =>
    ∃ i j : ι, i ≠ j ∧ G.src e ∈ K i ∧ G.dst e ∈ K j)

/-- **Exact Barrier-Component Bypass Identity (`Lemma P2-GallaiEdmonds-BypassIdentity`)**:
for any loopless cubic multigraph `G`, any barrier `S : Finset V`, and any pairwise-disjoint family
of vertex blocks `K : ι → Finset V` disjoint from `S` (with residual vertex set
`R = (S ∪ univ.biUnion K)ᶜ`),
`2 * (interBlockEdges G K).card + (betweenEdges G (univ.biUnion K) R).card + 3 * S.card =
  (∑ i, (cutEdges G (K i)).card) + 2 * (internalEdges G S).card + (betweenEdges G S R).card`. -/
theorem two_mul_interBlockEdges_add_betweenEdges_eq
    {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι]
    [DecidableEq V] [DecidableEq E] [DecidableEq ι]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (S : Finset V) (K : ι → Finset V)
    (hdisj_SK : ∀ i : ι, Disjoint S (K i))
    (hdisj_KK : Pairwise fun i j => Disjoint (K i) (K j)) :
    2 * (interBlockEdges G K).card +
      (betweenEdges G (Finset.univ.biUnion K) (S ∪ Finset.univ.biUnion K)ᶜ).card +
      3 * S.card =
      (∑ i : ι, (cutEdges G (K i)).card) +
      2 * (internalEdges G S).card +
      (betweenEdges G S (S ∪ Finset.univ.biUnion K)ᶜ).card := by
  let D : Finset V := Finset.univ.biUnion K
  let R : Finset V := (S ∪ D)ᶜ
  have hS : 3 * S.card = 2 * (internalEdges G S).card + (cutEdges G S).card :=
    three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
  -- Pointwise indicator identity over every edge `e : E`!
  have hpt :
      ∀ e : E,
        2 * (if e ∈ interBlockEdges G K then 1 else 0) +
        (if e ∈ betweenEdges G D R then 1 else 0) +
        (if e ∈ cutEdges G S then 1 else 0) =
        (∑ i : ι, (if e ∈ cutEdges G (K i) then 1 else 0)) +
        (if e ∈ betweenEdges G S R then 1 else 0) := by
    intro e
    -- Classify where `G.src e` and `G.dst e` lie among `S`, `K i`, and `R`!
    have hmem_D : ∀ u : V, u ∈ D ↔ ∃ i : ι, u ∈ K i := by
      intro u; simp [D]
    have hmem_R : ∀ u : V, u ∈ R ↔ u ∉ S ∧ ∀ i : ι, u ∉ K i := by
      intro u
      simp only [R, D, Finset.mem_compl, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and, not_or, not_exists]
    have huniq_K : ∀ {u : V} {i j : ι}, u ∈ K i → u ∈ K j → i = j := by
      intro u i j hi hj
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_KK hne) hi hj
    have hnot_SK : ∀ {u : V} {i : ι}, u ∈ S → u ∈ K i → False :=
      fun hs hk => Finset.disjoint_left.mp (hdisj_SK _) hs hk
    have hsum_cutK :
        ∀ (hs_in : ∀ i, G.src e ∉ K i) (hd_in : ∀ i, G.dst e ∉ K i),
          (∑ i : ι, (if e ∈ cutEdges G (K i) then 1 else 0)) = 0 := by
      intro hs_in hd_in
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : e ∉ cutEdges G (K i) := by
        simp [cutEdges, outCutEdges, inCutEdges, hs_in i, hd_in i]
      simp [hnot]
    have hsum_cutK_one_src :
        ∀ (i₀ : ι) (hsrc : G.src e ∈ K i₀) (hd_not : ∀ j, G.dst e ∉ K j),
          (∑ i : ι, (if e ∈ cutEdges G (K i) then 1 else 0)) = 1 := by
      intro i₀ hsrc hd_not
      rw [Finset.sum_eq_single i₀]
      · have hm : e ∈ cutEdges G (K i₀) := by
          simp [cutEdges, outCutEdges, inCutEdges, hsrc, hd_not i₀]
        simp [hm]
      · intro j _ hjne
        have hns : G.src e ∉ K j := fun hj => hjne (huniq_K hj hsrc)
        have hnm : e ∉ cutEdges G (K j) := by
          simp [cutEdges, outCutEdges, inCutEdges, hns, hd_not j]
        simp [hnm]
      · intro habs; exact False.elim (habs (Finset.mem_univ i₀))
    have hsum_cutK_one_dst :
        ∀ (j₀ : ι) (hs_not : ∀ i, G.src e ∉ K i) (hdst : G.dst e ∈ K j₀),
          (∑ i : ι, (if e ∈ cutEdges G (K i) then 1 else 0)) = 1 := by
      intro j₀ hs_not hdst
      rw [Finset.sum_eq_single j₀]
      · have hm : e ∈ cutEdges G (K j₀) := by
          simp [cutEdges, outCutEdges, inCutEdges, hs_not j₀, hdst]
        simp [hm]
      · intro i _ hine
        have hnd : G.dst e ∉ K i := fun hi => hine (huniq_K hi hdst)
        have hnm : e ∉ cutEdges G (K i) := by
          simp [cutEdges, outCutEdges, inCutEdges, hs_not i, hnd]
        simp [hnm]
      · intro habs; exact False.elim (habs (Finset.mem_univ j₀))
    by_cases hsS : G.src e ∈ S
    · have hsK : ∀ i, G.src e ∉ K i := fun i hk => hnot_SK hsS hk
      have hsD : G.src e ∉ D := by rw [hmem_D]; rintro ⟨i, hi⟩; exact hsK i hi
      have hsR : G.src e ∉ R := by rw [hmem_R]; intro h; exact h.1 hsS
      by_cases hdS : G.dst e ∈ S
      · have hdK : ∀ i, G.dst e ∉ K i := fun i hk => hnot_SK hdS hk
        have hdD : G.dst e ∉ D := by rw [hmem_D]; rintro ⟨i, hi⟩; exact hdK i hi
        have hdR : G.dst e ∉ R := by rw [hmem_R]; intro h; exact h.1 hdS
        rw [hsum_cutK hsK hdK]
        simp [interBlockEdges, betweenEdges, cutEdges, outCutEdges, inCutEdges,
          hsS, hdS, hsK, hdK, hsD, hdD, hsR, hdR]
      · by_cases hdD : G.dst e ∈ D
        · rcases (hmem_D _).mp hdD with ⟨j₀, hdj₀⟩
          have hdR : G.dst e ∉ R := by rw [hmem_R]; intro h; exact h.2 j₀ hdj₀
          rw [hsum_cutK_one_dst j₀ hsK hdj₀]
          simp [interBlockEdges, betweenEdges, cutEdges, outCutEdges, inCutEdges,
            hsS, hdS, hsK, hsD, hdD, hsR, hdR]
        · have hdK : ∀ i, G.dst e ∉ K i := fun i hi => hdD ((hmem_D _).mpr ⟨i, hi⟩)
          have hdR : G.dst e ∈ R := (hmem_R _).mpr ⟨hdS, hdK⟩
          rw [hsum_cutK hsK hdK]
          simp [interBlockEdges, betweenEdges, cutEdges, outCutEdges, inCutEdges,
            hsS, hdS, hsK, hdK, hsD, hdD, hsR, hdR]
    · by_cases hsD : G.src e ∈ D
      · rcases (hmem_D _).mp hsD with ⟨i₀, hsi₀⟩
        have hsR : G.src e ∉ R := by rw [hmem_R]; intro h; exact h.2 i₀ hsi₀
        by_cases hdS : G.dst e ∈ S
        · have hdK : ∀ j, G.dst e ∉ K j := fun j hk => hnot_SK hdS hk
          have hdD : G.dst e ∉ D := by rw [hmem_D]; rintro ⟨j, hj⟩; exact hdK j hj
          have hdR : G.dst e ∉ R := by rw [hmem_R]; intro h; exact h.1 hdS
          rw [hsum_cutK_one_src i₀ hsi₀ hdK]
          simp [interBlockEdges, betweenEdges, cutEdges, outCutEdges, inCutEdges,
            hsS, hdS, hdK, hsD, hdD, hsR, hdR]
        · by_cases hdD : G.dst e ∈ D
          · rcases (hmem_D _).mp hdD with ⟨j₀, hdj₀⟩
            have hdR : G.dst e ∉ R := by rw [hmem_R]; intro h; exact h.2 j₀ hdj₀
            by_cases hij : i₀ = j₀
            · subst hij
              have hsum0 : (∑ i : ι, (if e ∈ cutEdges G (K i) then 1 else 0)) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                by_cases hi : i = i₀
                · subst hi
                  simp [cutEdges, outCutEdges, inCutEdges, hsi₀, hdj₀]
                · have hns : G.src e ∉ K i := fun h => hi (huniq_K h hsi₀)
                  have hnd : G.dst e ∉ K i := fun h => hi (huniq_K h hdj₀)
                  simp [cutEdges, outCutEdges, inCutEdges, hns, hnd]
              have hinter_not : e ∉ interBlockEdges G K := by
                rw [interBlockEdges, Finset.mem_filter]
                rintro ⟨_, i, j, hne, hi, hj⟩
                exact hne ((huniq_K hi hsi₀).trans (huniq_K hj hdj₀).symm)
              rw [hsum0]
              simp [hinter_not, betweenEdges, cutEdges, outCutEdges, inCutEdges,
                hsS, hdS, hsD, hdD, hsR, hdR]
            · have hinter_in : e ∈ interBlockEdges G K := by
                rw [interBlockEdges, Finset.mem_filter]
                exact ⟨Finset.mem_univ e, i₀, j₀, hij, hsi₀, hdj₀⟩
              have hsum2 : (∑ i : ι, (if e ∈ cutEdges G (K i) then 1 else 0)) = 2 := by
                have hpair :
                    ∑ i ∈ ({i₀, j₀} : Finset ι), (if e ∈ cutEdges G (K i) then 1 else 0) = 2 := by
                  rw [Finset.sum_pair hij]
                  have hnd_i0 : G.dst e ∉ K i₀ := fun h => hij (huniq_K h hdj₀)
                  have hns_j0 : G.src e ∉ K j₀ := fun h => hij (huniq_K hsi₀ h)
                  have hm_i0 : e ∈ cutEdges G (K i₀) := by
                    simp [cutEdges, outCutEdges, inCutEdges, hsi₀, hnd_i0]
                  have hm_j0 : e ∈ cutEdges G (K j₀) := by
                    simp [cutEdges, outCutEdges, inCutEdges, hns_j0, hdj₀]
                  simp [hm_i0, hm_j0]
                rw [← hpair]
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
                have hns : G.src e ∉ K i := fun h => hni.1 (huniq_K h hsi₀)
                have hnd : G.dst e ∉ K i := fun h => hni.2 (huniq_K h hdj₀)
                simp [cutEdges, outCutEdges, inCutEdges, hns, hnd]
              rw [hsum2]
              simp [hinter_in, betweenEdges, cutEdges, outCutEdges, inCutEdges,
                hsS, hdS, hsD, hdD, hsR, hdR]
          · have hdK : ∀ j, G.dst e ∉ K j := fun j hj => hdD ((hmem_D _).mpr ⟨j, hj⟩)
            have hdR : G.dst e ∈ R := (hmem_R _).mpr ⟨hdS, hdK⟩
            rw [hsum_cutK_one_src i₀ hsi₀ hdK]
            have hinter_not : e ∉ interBlockEdges G K := by
              rw [interBlockEdges, Finset.mem_filter]
              rintro ⟨_, _, j, _, _, hj⟩; exact hdK j hj
            simp [hinter_not, betweenEdges, cutEdges, outCutEdges, inCutEdges,
              hsS, hdS, hsD, hdD, hsR, hdR]
      · have hsK : ∀ i, G.src e ∉ K i := fun i hi => hsD ((hmem_D _).mpr ⟨i, hi⟩)
        have hsR : G.src e ∈ R := (hmem_R _).mpr ⟨hsS, hsK⟩
        by_cases hdS : G.dst e ∈ S
        · have hdK : ∀ j, G.dst e ∉ K j := fun j hk => hnot_SK hdS hk
          have hdD : G.dst e ∉ D := by rw [hmem_D]; rintro ⟨j, hj⟩; exact hdK j hj
          have hdR : G.dst e ∉ R := by rw [hmem_R]; intro h; exact h.1 hdS
          rw [hsum_cutK hsK hdK]
          simp [interBlockEdges, betweenEdges, cutEdges, outCutEdges, inCutEdges,
            hsS, hdS, hsK, hsD, hdD, hsR, hdR]
        · by_cases hdD : G.dst e ∈ D
          · rcases (hmem_D _).mp hdD with ⟨j₀, hdj₀⟩
            have hdR : G.dst e ∉ R := by rw [hmem_R]; intro h; exact h.2 j₀ hdj₀
            rw [hsum_cutK_one_dst j₀ hsK hdj₀]
            have hinter_not : e ∉ interBlockEdges G K := by
              rw [interBlockEdges, Finset.mem_filter]
              rintro ⟨_, i, _, _, hi, _⟩; exact hsK i hi
            simp [hinter_not, betweenEdges, cutEdges, outCutEdges, inCutEdges,
              hsS, hdS, hsD, hdD, hsR, hdR]
          · have hdK : ∀ j, G.dst e ∉ K j := fun j hj => hdD ((hmem_D _).mpr ⟨j, hj⟩)
            have hdR : G.dst e ∈ R := (hmem_R _).mpr ⟨hdS, hdK⟩
            rw [hsum_cutK hsK hdK]
            simp [interBlockEdges, betweenEdges, cutEdges, outCutEdges, inCutEdges,
              hsS, hdS, hsK, hdK, hsD, hdD, hsR, hdR]
  -- Sum `hpt` over `e : E`!
  have hsum_E :
      ∑ e : E,
        (2 * (if e ∈ interBlockEdges G K then 1 else 0) +
         (if e ∈ betweenEdges G D R then 1 else 0) +
         (if e ∈ cutEdges G S then 1 else 0)) =
      ∑ e : E,
        ((∑ i : ι, (if e ∈ cutEdges G (K i) then 1 else 0)) +
         (if e ∈ betweenEdges G S R then 1 else 0)) :=
    Finset.sum_congr rfl fun e _ => hpt e
  have hcard_eq : ∀ (F : Finset E), ∑ e : E, (if e ∈ F then 1 else 0) = F.card := by
    intro F
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun e : E => e ∈ F) = F := by ext e; simp
    rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard2_eq :
      ∑ e : E, 2 * (if e ∈ interBlockEdges G K then 1 else 0) =
        2 * (interBlockEdges G K).card := by
    rw [← Finset.mul_sum, hcard_eq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcard2_eq, hcard_eq, hcard_eq,
    Finset.sum_add_distrib, Finset.sum_comm, hcard_eq] at hsum_E
  have hsum_K :
      (∑ y : ι, ∑ x : E, if x ∈ cutEdges G (K y) then 1 else 0) =
        ∑ i : ι, (cutEdges G (K i)).card :=
    Finset.sum_congr rfl fun i _ => hcard_eq (cutEdges G (K i))
  rw [hsum_K] at hsum_E
  dsimp [D, R] at hsum_E
  omega

/-- **`6k` Lower Bound on Barrier-Bypassing Edges (`Corollary P2-GallaiEdmonds-SixK-Bypass`)**:
whenever a barrier `S` and `|ι| = S.card + 2 * k` pairwise-disjoint `3`-edge-connected vertex blocks
`K i` (`3 ≤ (cutEdges G (K i)).card`) partition `V \ (S ∪ R)`,
`6 * k ≤ 2 * (interBlockEdges G K).card + (betweenEdges G (univ.biUnion K) R).card`. -/
theorem six_mul_le_two_mul_interBlockEdges_add_betweenEdges
    {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι]
    [DecidableEq V] [DecidableEq E] [DecidableEq ι]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (S : Finset V) (K : ι → Finset V) {k : ℕ}
    (hdisj_SK : ∀ i : ι, Disjoint S (K i))
    (hdisj_KK : Pairwise fun i j => Disjoint (K i) (K j))
    (hq : Fintype.card ι = S.card + 2 * k)
    (hcut3 : ∀ i : ι, 3 ≤ (cutEdges G (K i)).card) :
    6 * k ≤
      2 * (interBlockEdges G K).card +
        (betweenEdges G (Finset.univ.biUnion K) (S ∪ Finset.univ.biUnion K)ᶜ).card := by
  have hid := two_mul_interBlockEdges_add_betweenEdges_eq hcubic S K hdisj_SK hdisj_KK
  have hsum_ge : 3 * Fintype.card ι ≤ ∑ i : ι, (cutEdges G (K i)).card := by
    have h := Finset.card_nsmul_le_sum (Finset.univ : Finset ι) (fun i => (cutEdges G (K i)).card) 3
      (fun i _ => hcut3 i)
    simpa [smul_eq_mul, mul_comm] using h
  omega

end TruthMines.BergeFulkersonConjecture
