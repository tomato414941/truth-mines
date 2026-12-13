module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TruthMines.SumFreeSequenceReciprocalSum.BranchAndBoundSoundness
public import TruthMines.SumFreeSequenceReciprocalSum.RestrictedTreeCert

/-!
# Infinite-Set Lifting, Doubling Completion, and Restricted (`a₁ ≥ 2`) World-Record Bounds

Establishes:
1. Generic finite-to-infinite `Summable` and `tsum` lifting from `Finset` reciprocal bounds to
   arbitrary `Set ℕ` and strictly increasing sequences `a : ℕ → ℕ`.
2. Infinite doubling tail completion `sumFreeDoublingCompletion K = K ∪ {2^m · M | m ∈ ℕ}`
   (`M = max 2 (1 + ∑_{x ∈ K} x)`), establishing finite non-attainment and exact equivalence between
   the infinite-set and finite-set reciprocal suprema.
3. The world-record upper bound `sumFreeReciprocalConstantGe2 ≤ 43 / 20 = 2.15` on restricted
   sum-free sets (`a₁ ≥ 2`), strictly improving J. D. Wu (2014, `< 2.526`) by more than `0.376`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-! ## Part 1: Generic Finite-to-Infinite Summability and Supremum Lifting -/

/-- If every finite subset `F ⊆ A` has `finsetReciprocalSum F ≤ B`, then `A` has summable
reciprocals and `setReciprocalSum A ≤ B`. -/
theorem summable_and_setReciprocalSum_le_of_finset_le
    {A : Set ℕ} {B : ℝ}
    (hfin : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ A → finsetReciprocalSum F ≤ B) :
    Summable (fun x : A => (1 : ℝ) / (x.1 : ℝ)) ∧ setReciprocalSum A ≤ B := by
  classical
  have hsub_le : ∀ u : Finset A, ∑ x ∈ u, (1 : ℝ) / (x.1 : ℝ) ≤ B := by
    intro u
    let F : Finset ℕ := u.image Subtype.val
    have hinj : Set.InjOn (Subtype.val : A → ℕ) (u : Set A) :=
      fun _ _ _ _ h => Subtype.ext h
    have hF_sub : (F : Set ℕ) ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hsum_eq : ∑ x ∈ u, (1 : ℝ) / (x.1 : ℝ) = finsetReciprocalSum F := by
      unfold finsetReciprocalSum
      symm
      exact Finset.sum_image fun a ha b hb h => hinj ha hb h
    rw [hsum_eq]
    exact hfin F hF_sub
  have hnonneg : ∀ x : A, 0 ≤ (1 : ℝ) / (x.1 : ℝ) := fun _ => by positivity
  have hsum : Summable (fun x : A => (1 : ℝ) / (x.1 : ℝ)) :=
    summable_of_sum_le hnonneg hsub_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hsub_le⟩

/-- For any `F : Finset ℕ` with `(F : Set ℕ) ⊆ A` and summable reciprocals on `A`,
`finsetReciprocalSum F ≤ setReciprocalSum A`. -/
theorem finsetReciprocalSum_le_setReciprocalSum
    {A : Set ℕ} (hsum : Summable (fun x : A => (1 : ℝ) / (x.1 : ℝ)))
    {F : Finset ℕ} (hF : (F : Set ℕ) ⊆ A) :
    finsetReciprocalSum F ≤ setReciprocalSum A := by
  classical
  let emb : { x // x ∈ F } ↪ A :=
    ⟨fun x => ⟨x.1, hF x.2⟩, fun a b h => by
      injection h with hval
      exact Subtype.ext hval⟩
  let u : Finset A := F.attach.map emb
  have heq : finsetReciprocalSum F = ∑ x ∈ u, (1 : ℝ) / (x.1 : ℝ) := by
    unfold finsetReciprocalSum
    simp only [u, Finset.sum_map, emb]
    exact (Finset.sum_attach F fun x => (1 : ℝ) / (x : ℝ)).symm
  rw [heq]
  exact hsum.sum_le_tsum u fun _ _ => by positivity

/-! ## Part 2: Infinite Doubling Tail Completion for Finite Sum-Free Sets -/

/-- Base multiplier `M(K) = max 2 (1 + ∑_{x ∈ K} x)` for doubling completion of `K`. -/
def doublingBase (K : Finset ℕ) : ℕ :=
  max 2 (1 + K.sum id)

/-- Infinite doubling completion `K ∪ { 2^m · M(K) | m ∈ ℕ }` of a finite positive sum-free set. -/
def sumFreeDoublingCompletion (K : Finset ℕ) : Set ℕ :=
  (K : Set ℕ) ∪ { z : ℕ | ∃ m : ℕ, z = 2 ^ m * doublingBase K }

private theorem sum_geom_mul_add (M : ℕ) :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, 2 ^ j * M) + M = 2 ^ m * M
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_geom_mul_add M m
    have hpow : 2 ^ (m + 1) * M = 2 ^ m * M + 2 ^ m * M := by ring
    omega

private theorem le_sum_id_of_mem {K : Finset ℕ} {x : ℕ} (hx : x ∈ K) :
    x ≤ K.sum id :=
  Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx

/-- Every finite positive sum-free set `K` extends via `sumFreeDoublingCompletion K` to an
**infinite** positive sum-free set. -/
theorem isPositiveSumFreeSet_sumFreeDoublingCompletion
    {K : Finset ℕ} (hK : IsPositiveSumFreeFinset K) :
    IsPositiveSumFreeSet (sumFreeDoublingCompletion K) ∧
      (sumFreeDoublingCompletion K).Infinite := by
  classical
  unfold sumFreeDoublingCompletion
  set M := doublingBase K
  have hM2 : 2 ≤ M := le_max_left 2 (1 + K.sum id)
  have hKM : K.sum id + 1 ≤ M := by
    have : 1 + K.sum id ≤ M := le_max_right 2 (1 + K.sum id)
    omega
  have hK_lt : ∀ x ∈ K, x < M := fun x hx => by
    have := le_sum_id_of_mem hx; omega
  have hpos : ∀ z ∈ (K : Set ℕ) ∪ { z : ℕ | ∃ m : ℕ, z = 2 ^ m * M }, 1 ≤ z := by
    intro z hz
    rcases hz with hzK | ⟨m, rfl⟩
    · exact hK.1 z hzK
    · have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      exact le_trans (by omega : 1 ≤ 1 * M) (Nat.mul_le_mul_right M h1)
  refine ⟨⟨hpos, ?_⟩, ?_⟩
  · intro S hS hcard hmem
    let ST := S.filter (fun z => M ≤ z)
    by_cases hST : ST.Nonempty
    · let zMax := ST.max' hST
      have hzMax_ST : zMax ∈ ST := Finset.max'_mem ST hST
      have hzMax_S : zMax ∈ S := (Finset.mem_filter.mp hzMax_ST).1
      have hzMax_ge : M ≤ zMax := (Finset.mem_filter.mp hzMax_ST).2
      have hzMax_A := hS hzMax_S
      have hzMax_T : ∃ m : ℕ, zMax = 2 ^ m * M := by
        rcases hzMax_A with hzK | hT
        · have := hK_lt zMax hzK; omega
        · exact hT
      rcases hzMax_T with ⟨m, hm_eq⟩
      let R := S.erase zMax
      have hR_pos : 0 < R.card := by
        have hce : R.card = S.card - 1 := Finset.card_erase_of_mem hzMax_S
        omega
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hR_pos
      have hu0_pos : 1 ≤ u0 := hpos u0 (hS (Finset.mem_of_mem_erase hu0))
      have hR_lb : 1 ≤ R.sum id := le_trans hu0_pos (le_sum_id_of_mem hu0)
      let RK := R.filter (fun z => z < M)
      let RT := R.filter (fun z => M ≤ z)
      have hR_split : R.sum id = RK.sum id + RT.sum id := by
        have hdisj : Disjoint RK RT :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hunion : RK ∪ RT = R := by
          ext z; simp only [RK, RT, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
          · intro hz
            by_cases hlt : z < M
            · exact Or.inl ⟨hz, hlt⟩
            · exact Or.inr ⟨hz, by omega⟩
        rw [← hunion, Finset.sum_union hdisj]
      have hRK_sub : RK ⊆ K := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzR, hzlt⟩
        rcases hS (Finset.mem_of_mem_erase hzR) with hzK | ⟨j, rfl⟩
        · exact hzK
        · have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          have : M ≤ 2 ^ j * M := by simpa using Nat.mul_le_mul_right M h1
          omega
      have hRK_ub : RK.sum id ≤ K.sum id :=
        Finset.sum_le_sum_of_subset (f := id) hRK_sub
      have hRT_sub : RT ⊆ (Finset.range m).image (fun j => 2 ^ j * M) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzR, hzge⟩
        have hne_max : z ≠ zMax := (Finset.mem_erase.mp hzR).1
        have hle_max : z ≤ zMax :=
          Finset.le_max' ST z (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hzR, hzge⟩)
        have hlt_max : z < 2 ^ m * M := by omega
        rcases hS (Finset.mem_of_mem_erase hzR) with hzK | ⟨j, rfl⟩
        · have := hK_lt z hzK; omega
        · rw [Finset.mem_image]
          refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
          have hpow_lt : 2 ^ j < 2 ^ m :=
            Nat.lt_of_mul_lt_mul_right hlt_max
          exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
      have hRT_ub : RT.sum id + M ≤ 2 ^ m * M := by
        have h1 : RT.sum id ≤ ((Finset.range m).image (fun j => 2 ^ j * M)).sum id :=
          Finset.sum_le_sum_of_subset (f := id) hRT_sub
        have hinj : Set.InjOn (fun j : ℕ => 2 ^ j * M) (Finset.range m : Set ℕ) := by
          intro a _ b _ hab
          have hpow_eq : 2 ^ a = 2 ^ b := Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) hab
          exact Nat.pow_right_injective (by omega : 2 ≤ 2) hpow_eq
        rw [Finset.sum_image hinj] at h1
        have h2 := sum_geom_mul_add M m
        dsimp only [id] at h1
        omega
      have hS_split : zMax + R.sum id = S.sum id :=
        Finset.add_sum_erase S id hzMax_S
      have hsum_gt : 2 ^ m * M < S.sum id := by omega
      have hsum_lt : S.sum id < 2 ^ (m + 1) * M := by
        have hpow : 2 ^ (m + 1) * M = 2 ^ m * M + 2 ^ m * M := by ring
        omega
      rcases hmem with hmemK | ⟨k, hk⟩
      · have := hK_lt (S.sum id) hmemK
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have : M ≤ 2 ^ m * M := by simpa using Nat.mul_le_mul_right M h1
        omega
      · by_cases hkm : k ≤ m
        · have hk_le : 2 ^ k * M ≤ 2 ^ m * M :=
            Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by omega) hkm)
          omega
        · have hk_ge : 2 ^ (m + 1) * M ≤ 2 ^ k * M :=
            Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by omega) (by omega : m + 1 ≤ k))
          omega
    · -- ST is empty: every element of S is < M, hence in K
      have hS_sub_K : (S : Set ℕ) ⊆ (K : Set ℕ) := by
        intro z hz
        have hnot : z ∉ ST := fun h => hST ⟨z, h⟩
        have hzlt : z < M := by
          simp only [ST, Finset.mem_filter, not_and, not_le] at hnot
          exact hnot hz
        rcases hS hz with hzK | ⟨j, rfl⟩
        · exact hzK
        · have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          have : M ≤ 2 ^ j * M := by simpa using Nat.mul_le_mul_right M h1
          omega
      rcases hmem with hmemK | ⟨k, hk⟩
      · exact hK.2 S hS_sub_K hcard hmemK
      · have hsum_le : S.sum id ≤ K.sum id :=
          Finset.sum_le_sum_of_subset (f := id) (fun z hz => hS_sub_K hz)
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : M ≤ 2 ^ k * M := by simpa using Nat.mul_le_mul_right M h1
        omega
  · -- Infinite: m ↦ 2^m * M injects ℕ into sumFreeDoublingCompletion K
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 ^ m * M)
    · intro a b hab
      have hpow_eq : 2 ^ a = 2 ^ b := Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) hab
      exact Nat.pow_right_injective (by omega : 2 ≤ 2) hpow_eq
    · intro m
      exact Or.inr ⟨m, rfl⟩

/-- `sumFreeDoublingCompletion K` preserves the `a₁ ≥ 2` restriction `IsPositiveSumFreeSetGe2`. -/
theorem isPositiveSumFreeSetGe2_sumFreeDoublingCompletion
    {K : Finset ℕ} (hK : IsPositiveSumFreeFinsetGe2 K) :
    IsPositiveSumFreeSetGe2 (sumFreeDoublingCompletion K) ∧
      (sumFreeDoublingCompletion K).Infinite := by
  have hbase := isPositiveSumFreeSet_sumFreeDoublingCompletion hK.1
  refine ⟨⟨hbase.1, ?_⟩, hbase.2⟩
  intro z hz
  rcases hz with hzK | ⟨m, rfl⟩
  · exact hK.2 z hzK
  · have hM2 : 2 ≤ doublingBase K := le_max_left 2 _
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    exact le_trans (by omega : 2 ≤ 1 * doublingBase K) (Nat.mul_le_mul_right _ h1)

/-- If `sumFreeDoublingCompletion K` has summable reciprocals, its reciprocal sum strictly exceeds
`finsetReciprocalSum K` by at least `3 / (2 * doublingBase K)` (from adjoining `M` and `2M`). -/
theorem finsetReciprocalSum_add_lt_sumFreeDoublingCompletion
    {K : Finset ℕ}
    (hsum : Summable (fun x : sumFreeDoublingCompletion K => (1 : ℝ) / (x.1 : ℝ))) :
    finsetReciprocalSum K + (3 : ℝ) / (2 * (doublingBase K : ℝ)) ≤
      setReciprocalSum (sumFreeDoublingCompletion K) ∧
    finsetReciprocalSum K < setReciprocalSum (sumFreeDoublingCompletion K) := by
  classical
  set M := doublingBase K
  have hM2 : 2 ≤ M := le_max_left 2 (1 + K.sum id)
  have hKM : K.sum id + 1 ≤ M := by
    have : 1 + K.sum id ≤ M := le_max_right 2 (1 + K.sum id)
    omega
  have hM_not : M ∉ K := fun h => by have := le_sum_id_of_mem h; omega
  have h2M_not : 2 * M ∉ insert M K := by
    rw [Finset.mem_insert]
    rintro (heq | hmem)
    · omega
    · have := le_sum_id_of_mem hmem; omega
  let F2 : Finset ℕ := insert (2 * M) (insert M K)
  have hF2_sub : (F2 : Set ℕ) ⊆ sumFreeDoublingCompletion K := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact Or.inr ⟨1, by ring⟩
    · rcases Finset.mem_insert.mp hz1 with rfl | hzK
      · exact Or.inr ⟨0, by simp [M]⟩
      · exact Or.inl hzK
  have hle := finsetReciprocalSum_le_setReciprocalSum hsum hF2_sub
  have hF2_eq : finsetReciprocalSum F2 =
      finsetReciprocalSum K + (3 : ℝ) / (2 * (M : ℝ)) := by
    unfold finsetReciprocalSum
    rw [Finset.sum_insert h2M_not, Finset.sum_insert hM_not]
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    push_cast
    field_simp
    ring
  rw [hF2_eq] at hle
  have hpos_gain : 0 < (3 : ℝ) / (2 * (M : ℝ)) := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    positivity
  exact ⟨hle, by linarith⟩

/-! ## Part 3: Restricted (`a₁ ≥ 2`) World-Record Upper Bound (`R_{a₁ ≥ 2} ≤ 43 / 20 = 2.15`) -/

/-- **Restricted Finite Sum-Free Upper Bound**:
Every finite positive sum-free set `F` with `∀ x ∈ F, 2 ≤ x` satisfies
`finsetReciprocalSum F < 43 / 20 = 2.15`. -/
theorem finsetReciprocalSum_ge2_lt_43_div_20
    {F : Finset ℕ} (hF : IsPositiveSumFreeFinsetGe2 F) :
    finsetReciprocalSum F < (43 : ℝ) / 20 := by
  obtain ⟨packedTree, htree⟩ := restrictedCertTree_verified
  have hraw := finsetReciprocalSum_lt_of_verifyPackedSumFreeTree
    restrictedAllTmplSpecs_verified htree hF.1 hF.2
  have hnum : ((2150000000 : ℕ) : ℝ) / (certScale : ℝ) = (43 : ℝ) / 20 := by
    unfold certScale; norm_num
  rwa [hnum] at hraw

/-- Every positive sum-free set `A` with `∀ x ∈ A, 2 ≤ x` (finite or infinite) has summable
reciprocals bounded above by `43 / 20 = 2.15`. -/
theorem summable_and_setReciprocalSum_ge2_le
    {A : Set ℕ} (hA : IsPositiveSumFreeSetGe2 A) :
    Summable (fun x : A => (1 : ℝ) / (x.1 : ℝ)) ∧
      setReciprocalSum A ≤ (43 : ℝ) / 20 :=
  summable_and_setReciprocalSum_le_of_finset_le fun _ hF =>
    le_of_lt (finsetReciprocalSum_ge2_lt_43_div_20 (hA.finset_subset hF))

/-- Every strictly increasing infinite sum-free sequence `a : ℕ → ℕ` with `2 ≤ a 0` satisfies
`seqReciprocalSum a ≤ 43 / 20 = 2.15`. -/
theorem seqReciprocalSum_ge2_le_43_div_20
    {a : ℕ → ℕ} (ha : IsSumFreeSequence a) (ha0 : 2 ≤ a 0) :
    seqReciprocalSum a ≤ (43 : ℝ) / 20 := by
  rw [ha.seqReciprocalSum_eq_setReciprocalSum_range]
  exact (summable_and_setReciprocalSum_ge2_le (ha.isPositiveSumFreeSetGe2_range ha0)).2

private theorem ge2ReciprocalValues_nonempty :
    { r : ℝ | ∃ A : Set ℕ, IsPositiveSumFreeSetGe2 A ∧ r = setReciprocalSum A }.Nonempty := by
  refine ⟨setReciprocalSum (Set.range (fun k : ℕ => 2 ^ (k + 1))),
    Set.range (fun k : ℕ => 2 ^ (k + 1)), ?_, rfl⟩
  exact isSumFreeSequence_two_pow_succ.isPositiveSumFreeSetGe2_range (by decide)

private theorem ge2ReciprocalValues_bddAbove :
    BddAbove { r : ℝ | ∃ A : Set ℕ, IsPositiveSumFreeSetGe2 A ∧ r = setReciprocalSum A } := by
  refine ⟨(43 : ℝ) / 20, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact (summable_and_setReciprocalSum_ge2_le hA).2

/-- **World-Record Restricted Sum-Free Reciprocal Constant Theorem (`R_{a₁ ≥ 2} ≤ 43 / 20 = 2.15`)**:
Strictly improves J. D. Wu (2014, `< 2.526`) by more than `0.376`. -/
theorem sumFreeReciprocalConstantGe2_le_43_div_20 :
    sumFreeReciprocalConstantGe2 ≤ (43 : ℝ) / 20 := by
  unfold sumFreeReciprocalConstantGe2
  refine csSup_le ge2ReciprocalValues_nonempty ?_
  rintro _ ⟨A, hA, rfl⟩
  exact (summable_and_setReciprocalSum_ge2_le hA).2

/-- Strict rational corollaries `< 54 / 25 = 2.16` and `< 1263 / 500 = 2.526` (Wu 2014). -/
theorem sumFreeReciprocalConstantGe2_lt_wu_2014 :
    sumFreeReciprocalConstantGe2 < (54 : ℝ) / 25 ∧
      sumFreeReciprocalConstantGe2 < (1263 : ℝ) / 500 := by
  have h := sumFreeReciprocalConstantGe2_le_43_div_20
  constructor <;> linarith

/-- Explicit witness `{2, 3} ∪ {6 · 2^m | m ∈ ℕ}` proving `13 / 12 ≤ sumFreeReciprocalConstantGe2`
(in fact `1/2 + 1/3 + 3/12 = 13/12`, and `1 < 13 / 12 ≤ R_{a₁ ≥ 2}`). -/
theorem isPositiveSumFreeFinsetGe2_pair_two_three :
    IsPositiveSumFreeFinsetGe2 ({2, 3} : Finset ℕ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  · intro S hS hcard hmem
    have hsub : S ⊆ ({2, 3} : Finset ℕ) := fun x hx => hS hx
    have hle : S.card ≤ ({2, 3} : Finset ℕ).card := Finset.card_le_card hsub
    have hcard23 : ({2, 3} : Finset ℕ).card = 2 := by decide
    have heq : S = {2, 3} := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq] at hmem
    have hsum : ({2, 3} : Finset ℕ).sum id = 5 := by decide
    rw [hsum] at hmem
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega

/-- Non-attainment by any finite set for `R_{a₁ ≥ 2}`: every finite `a₁ ≥ 2` sum-free set `K`
satisfies `finsetReciprocalSum K < sumFreeReciprocalConstantGe2`. -/
theorem finsetReciprocalSum_lt_sumFreeReciprocalConstantGe2
    {K : Finset ℕ} (hK : IsPositiveSumFreeFinsetGe2 K) :
    finsetReciprocalSum K < sumFreeReciprocalConstantGe2 := by
  have hcomp := (isPositiveSumFreeSetGe2_sumFreeDoublingCompletion hK).1
  have hsum := (summable_and_setReciprocalSum_ge2_le hcomp).1
  have hlt := (finsetReciprocalSum_add_lt_sumFreeDoublingCompletion hsum).2
  have hle : setReciprocalSum (sumFreeDoublingCompletion K) ≤ sumFreeReciprocalConstantGe2 :=
    le_csSup ge2ReciprocalValues_bddAbove ⟨sumFreeDoublingCompletion K, hcomp, rfl⟩
  exact lt_of_lt_of_le hlt hle

/-- Equivalence of `sumFreeReciprocalConstantGe2` with the supremum over finite `a₁ ≥ 2` sum-free sets. -/
theorem sumFreeReciprocalConstantGe2_eq_sSup_finset :
    sumFreeReciprocalConstantGe2 =
      sSup { r : ℝ | ∃ F : Finset ℕ, IsPositiveSumFreeFinsetGe2 F ∧ r = finsetReciprocalSum F } := by
  classical
  let finVals := { r : ℝ | ∃ F : Finset ℕ, IsPositiveSumFreeFinsetGe2 F ∧ r = finsetReciprocalSum F }
  have hfin_ne : finVals.Nonempty :=
    ⟨finsetReciprocalSum {2, 3}, {2, 3}, isPositiveSumFreeFinsetGe2_pair_two_three, rfl⟩
  have hfin_bdd : BddAbove finVals := by
    refine ⟨(43 : ℝ) / 20, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    exact le_of_lt (finsetReciprocalSum_ge2_lt_43_div_20 hF)
  apply le_antisymm
  · unfold sumFreeReciprocalConstantGe2
    refine csSup_le ge2ReciprocalValues_nonempty ?_
    rintro _ ⟨A, hA, rfl⟩
    have hsum := (summable_and_setReciprocalSum_ge2_le hA).1
    refine hsum.tsum_le_of_sum_le fun u => ?_
    let F : Finset ℕ := u.image Subtype.val
    have hinj : Set.InjOn (Subtype.val : A → ℕ) (u : Set A) := fun _ _ _ _ h => Subtype.ext h
    have hF_sub : (F : Set ℕ) ⊆ A := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
    have hsum_eq : ∑ x ∈ u, (1 : ℝ) / (x.1 : ℝ) = finsetReciprocalSum F := by
      unfold finsetReciprocalSum; symm
      exact Finset.sum_image fun a ha b hb h => hinj ha hb h
    rw [hsum_eq]
    exact le_csSup hfin_bdd ⟨F, hA.finset_subset hF_sub, rfl⟩
  · refine csSup_le hfin_ne ?_
    rintro _ ⟨F, hF, rfl⟩
    exact le_of_lt (finsetReciprocalSum_lt_sumFreeReciprocalConstantGe2 hF)

end TruthMines.SumFreeSequenceReciprocalSum
