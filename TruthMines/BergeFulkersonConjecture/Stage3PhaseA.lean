import TruthMines.BergeFulkersonConjecture.PhaseBOddCuts

/-!
# Stage 3 Phase-A Cross-Pair Immunity and Lexicographic `(odd(Z), def₄)` Measures

Proves the unconditional Phase-A structural identities (`Lemma Q4-TargetBadCut-CrossPairsAlways4EC`)
and defines the coupled Stage-3 lexicographic potential `(oddQuadComponentCount, fourECDeficit)` on
`4`-packings `M : Fin 4 → Finset E`:
1. **Target `< 4`-Cut Classification & Universal Cross-Pair `4EC` Immunity**: across any vertex
   subset `S : Finset V` with `5 ≤ (cutEdges G S).card` and
   `∑ e ∈ cutEdges G S, pairComplementMult (M a) (M b) e < 4` (`{a, b, c, d} = Finset.univ`),
   every `1`-factor `M'` of `G` satisfies `4 ≤ ∑ e ∈ cutEdges G S, pairComplementMult M' (M c) e`
   and `4 ≤ ∑ e ∈ cutEdges G S, pairComplementMult M' (M d) e` (and when `Odd S.card`,
   `|∂S ∩ M c| = |∂S ∩ M d| = 1` and `∑_{e ∈ ∂S} quadComplementMult M e = 0`, so any re-factoring
   with `2 ≤ ∑_{e ∈ ∂S} quadComplementMult M' e` cures `S` to `≥ 4` across all `6` pairs).
2. **Lexicographic Potential Measures**: `oddQuadComponentCount` and `fourECDeficit`, with exact
   characterizations `oddQuadComponentCount = 0 ↔ all residual components even` and
   `fourECDeficit = 0 ↔ IsAllSixFourEC G M`.
-/

set_option autoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors
open TruthMines.TutteFiveFlowConjecture

/-! ### Target `< 4`-Cut Classification and Cross-Pair `4EC` Immunity -/

/-- On any `< 4`-cut shore `S` of `ℋ(M a, M b)` when `Odd S.card`, both complementary matchings
`M c, M d` cross `∂_G(S)` exactly once and `Z(M)` crosses `∂_G(S)` zero times. -/
theorem odd_badCut_compl_card_eq_one_and_quadCut_eq_zero
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M : Fin 4 → Finset E} (hpack : IsFourPacking G M)
    {a b c d : Fin 4} (huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ)
    {S : Finset V} (hoddS : Odd S.card)
    (hbad : ∑ e ∈ cutEdges G S, pairComplementMult (M a) (M b) e < 4) :
    (cutEdges G S ∩ M c).card = 1 ∧
    (cutEdges G S ∩ M d).card = 1 ∧
    ∑ e ∈ cutEdges G S, quadComplementMult M e = 0 ∧
    ∑ e ∈ cutEdges G S, pairComplementMult (M a) (M b) e = 2 := by
  have hdecomp := sum_pairComplementMult_cutEdges_eq_compl_add_quad hpack huniv S
  have hodd_mc : Odd (cutEdges G S ∩ M c).card :=
    (odd_cutEdges_inter_iff_odd_card_of_isOneFactor hcubic.1 (hpack.1 c) S).mpr hoddS
  have hodd_md : Odd (cutEdges G S ∩ M d).card :=
    (odd_cutEdges_inter_iff_odd_card_of_isOneFactor hcubic.1 (hpack.1 d) S).mpr hoddS
  have hev_z : Even (∑ e ∈ cutEdges G S, quadComplementMult M e) :=
    even_sum_cutEdges_of_twoRegularWeight hcubic.1
      (sum_quadComplementMult_incidentEdges_eq_two hcubic hpack) S
  rcases hodd_mc with ⟨kc, hkc⟩
  rcases hodd_md with ⟨kd, hkd⟩
  rcases hev_z with ⟨kz, hkz⟩
  omega

/-- **`Lemma Q4-TargetBadCut-CrossPairsAlways4EC`**:
across any `< 4`-cut shore `S` of `ℋ(M a, M b)` (`{a, b, c, d} = Finset.univ`) satisfying
`5 ≤ (cutEdges G S).card`, **every** `1`-factor `M'` of `G` forms a `≥ 4`-cut pair with both frozen
matchings `M c` and `M d` (`4 ≤ ∑ e ∈ cutEdges G S, pairComplementMult M' (M c) e` and likewise for
`M d`), regardless of whether `S.card` is odd or even. -/
theorem four_le_crossPair_cut_of_lt_four_of_five_le_cutEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {M : Fin 4 → Finset E} (hpack : IsFourPacking G M)
    {a b c d : Fin 4} (huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ)
    {S : Finset V} (hk5 : 5 ≤ (cutEdges G S).card)
    (hbad : ∑ e ∈ cutEdges G S, pairComplementMult (M a) (M b) e < 4)
    {M' : Finset E} :
    4 ≤ ∑ e ∈ cutEdges G S, pairComplementMult M' (M c) e ∧
    4 ≤ ∑ e ∈ cutEdges G S, pairComplementMult M' (M d) e := by
  have hdecomp := sum_pairComplementMult_cutEdges_eq_compl_add_quad hpack huniv S
  have hm'_le : (cutEdges G S ∩ M').card ≤ (cutEdges G S).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hsum_c := sum_pairComplementMult_cutEdges_eq G M' (M c) S
  have hsum_d := sum_pairComplementMult_cutEdges_eq G M' (M d) S
  have hparS := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
  by_cases hodd : Odd S.card
  · rcases odd_badCut_compl_card_eq_one_and_quadCut_eq_zero hcubic hpack huniv hodd hbad with
      ⟨hmc1, hmd1, _, _⟩
    omega
  · rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩
    have hk6 : 6 ≤ (cutEdges G S).card := by omega
    have hmc_even : ¬ Odd (cutEdges G S ∩ M c).card := by
      rw [odd_cutEdges_inter_iff_odd_card_of_isOneFactor hcubic.1 (hpack.1 c) S]
      exact hodd
    have hmd_even : ¬ Odd (cutEdges G S ∩ M d).card := by
      rw [odd_cutEdges_inter_iff_odd_card_of_isOneFactor hcubic.1 (hpack.1 d) S]
      exact hodd
    rcases Nat.not_odd_iff_even.mp hmc_even with ⟨kc, hkc⟩
    rcases Nat.not_odd_iff_even.mp hmd_even with ⟨kd, hkd⟩
    omega

/-! ### Stage-3 Lexicographic Potential `(oddQuadComponentCount, fourECDeficit)` -/

/-- Number of odd-order connected components `odd(Z(M))` in the residual `2`-regular support graph
`subSimpleGraph G hloop (quadSupportEdges M)`. -/
noncomputable def oddQuadComponentCount
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (M : Fin 4 → Finset E) : ℕ :=
  by
    classical
    exact ((Finset.univ :
      Finset (subSimpleGraph G hloop (quadSupportEdges M)).ConnectedComponent).filter
      (fun K => Odd K.supp.ncard)).card

/-- `oddQuadComponentCount G hloop M = 0` holds if and only if every connected component of
`subSimpleGraph G hloop (quadSupportEdges M)` has even cardinality. -/
theorem oddQuadComponentCount_eq_zero_iff
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (M : Fin 4 → Finset E) :
    oddQuadComponentCount G hloop M = 0 ↔
      ∀ K : (subSimpleGraph G hloop (quadSupportEdges M)).ConnectedComponent,
        Even K.supp.ncard := by
  classical
  unfold oddQuadComponentCount
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    forall_true_left, Nat.not_odd_iff_even]

/-- Total `< 4`-cut deficit `def₄(M)` across all ordered distinct pairs `i ≠ j` in `Fin 4` and all
non-empty proper vertex subsets `S ⊆ V`. -/
def fourECDeficit
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (M : Fin 4 → Finset E) : ℕ :=
  ∑ i : Fin 4, ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase i,
    ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => S.Nonempty ∧ S ≠ Finset.univ),
      (4 - ∑ e ∈ cutEdges G S, pairComplementMult (M i) (M j) e)

/-- Given `IsFourPacking G M`, `fourECDeficit G M = 0` holds if and only if `IsAllSixFourEC G M`. -/
theorem fourECDeficit_eq_zero_iff_isAllSixFourEC
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {M : Fin 4 → Finset E} (hpack : IsFourPacking G M) :
    fourECDeficit G M = 0 ↔ IsAllSixFourEC G M := by
  unfold fourECDeficit IsAllSixFourEC IsFourECPair
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, Finset.mem_erase, Finset.mem_filter,
    true_and, forall_true_left]
  constructor
  · intro hzero
    refine ⟨hpack, fun i j hij => ⟨hpack.1 i, hpack.1 j, fun S hSne hSuniv => ?_⟩⟩
    have hz := hzero i j ⟨hij.symm, trivial⟩ S ⟨hSne, hSuniv⟩
    omega
  · rintro ⟨_, hall⟩ i j hji S ⟨hSne, hSuniv⟩
    have hge4 := (hall i j hji.1.symm).2.2 S hSne hSuniv
    omega

end TruthMines.BergeFulkersonConjecture
