module

public import TruthMines.BinaryRamsey.Short

/-!
# Frequent column labels and extension of ordered prefixes
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


variable {ι β : Type*} [DecidableEq β] {S : Finset ι} {g : ι → β}

noncomputable def popular (g : ι → β) (S : Finset ι) (u : ℝ) : Finset ι := by
  classical
  exact S.filter fun x => u ≤ ((S.filter fun y => g y = g x).card : ℝ)

theorem mem_popular {u : ℝ} {x : ι} : x ∈ popular g S u ↔
    x ∈ S ∧ u ≤ ((S.filter fun y => g y = g x).card : ℝ) := by
  classical
  exact mem_filter

theorem popular_subset (g : ι → β) (S : Finset ι) (u : ℝ) : popular g S u ⊆ S :=
  fun _ hx => (mem_popular.mp hx).1

variable [LinearOrder ι]

def copies (g : ι → β) (S : Finset ι) (x : ι) : Finset ι :=
  S.filter fun y => x < y ∧ g y = g x

theorem mem_copies {x y : ι} : y ∈ copies g S x ↔ y ∈ S ∧ x < y ∧ g y = g x :=
  mem_filter

/-- Reserve many later copies of each retained position, class by class. -/
theorem reserve_copies (g : ι → β) (S : Finset ι) {u : ℝ} (hu : 4 ≤ u) :
    ∃ H ⊆ S, (popular g S u).card ≤ 4 * H.card ∧
      ∀ x ∈ H, u ≤ 2 * ((copies g S x).card : ℝ) := by
  classical
  let H := S.filter fun x => u ≤ 2 * ((copies g S x).card : ℝ)
  have hH : H ⊆ S := filter_subset _ _
  refine ⟨H, hH, ?_, fun x hx => (mem_filter.mp hx).2⟩
  have fiber (c : β) : ((popular g S u).filter fun i => g i = c).card ≤
      4 * (H.filter fun i => g i = c).card := by
    let E := S.filter fun i => g i = c
    by_cases h : ((popular g S u).filter fun i => g i = c).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hp,hc⟩ := mem_filter.mp hx
      have hn : u ≤ E.card := by
        simpa only [E, hc] using (mem_popular.mp hp).2
      have hn' : 4 ≤ E.card := by exact_mod_cast hu.trans hn
      obtain ⟨A,B,e,hb,ha⟩ := split_at E (E.card / 2) (by omega)
      have hsize : A.card + B.card = E.card := (card_union_of_disjoint hb.disjoint).symm.trans
        (congrArg Finset.card e)
      have inc : A ⊆ H.filter fun i => g i = c := by
        intro i hi
        have he : i ∈ E := e ▸ mem_union_left B hi
        obtain ⟨his,hic⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨his, ?_⟩, hic⟩
        have hcopies : B ⊆ copies g S i := by
          intro j hj
          have hj' : j ∈ E := e ▸ mem_union_right A hj
          obtain ⟨hjs,hjc⟩ := mem_filter.mp hj'
          exact mem_copies.mpr ⟨hjs,hb i hi j hj,hjc.trans hic.symm⟩
        have hle := card_le_card hcopies
        exact hn.trans (by exact_mod_cast (show E.card ≤ 2 * (copies g S i).card by omega))
      have sub : ((popular g S u).filter fun i => g i = c) ⊆ E := by
        intro i hi
        obtain ⟨hp',he⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨popular_subset _ _ _ hp', he⟩
      have := card_le_card inc
      exact (card_le_card sub).trans (by omega)
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _
  have pmap : Set.MapsTo g (↑(popular g S u)) ↑(S.image g) :=
    fun _ h => mem_image_of_mem g (popular_subset _ _ _ h)
  have hmap : Set.MapsTo g (↑H) ↑(S.image g) :=
    fun _ h => mem_image_of_mem g (hH h)
  rw [card_eq_sum_card_fiberwise pmap, card_eq_sum_card_fiberwise hmap, mul_sum]
  exact sum_le_sum fun c _ => fiber c

variable [Fintype ι] {M : Matrix ι ι (ZMod 2)}

theorem copies_extend (hz : ∀ i ∈ S, M i i = 0)
    {T U : Finset ι} (hs : T ⊆ S) (ht : ConstantAbove M 0 T) (hne : T.Nonempty)
    (hu : U ⊆ copies M.col S (T.max' hne)) :
    Before T U ∧ ConstantAbove M 0 (T ∪ U) := by
  let x := T.max' hne
  have hx : x ∈ T := max'_mem _ _
  have h (y : ι) (hy : y ∈ U) : y ∈ S ∧ x < y ∧ M.col y = M.col x :=
    mem_copies.mp (hu hy)
  have hb : Before T U :=
    fun i hi j hj => lt_of_le_of_lt (le_max' _ i hi) (h j hj).2.1
  refine ⟨hb, ht.union hb ?_ ?_⟩
  · intro i hi j hj _
    have e : M.col j = M.col i := (h j hj).2.2.trans (h i hi).2.2.symm
    exact (congrFun e i).trans (hz i (h i hi).1)
  · intro i hi j hj
    refine (congrFun (h j hj).2.2 i).trans ?_
    have hix : i ≤ x := T.le_max' _ hi
    rcases hix.eq_or_lt with he | hl
    · change M i x = 0
      rw [he]
      exact hz _ (hs hx)
    · exact ht _ hi _ hx hl

/-- The suffix uses distinct later positions with the column of the last prefix vertex. -/
theorem frequent_count {u t : ℝ} {r l d : ℕ}
    (hr : M.rank ≤ d) (hz : ∀ i ∈ S, M i i = 0)
    (hu : 4 ≤ u) (hl : (4 : ℝ) * l ≤ u) (hpos : 0 < r) (ht : 1 ≤ t)
    (hsize : 4 * (t * branch d ^ r) ≤ (popular M.col S u).card) :
    t ^ r * (u / 4) ^ l ≤ ((r+l).factorial : ℝ) * (cliques M 0 S (r+l)).card := by
  classical
  obtain ⟨H,hH,hc,hx⟩ := reserve_copies M.col S hu
  have hsize' : t * branch d ^ r ≤ H.card := by
    have he : ((popular M.col S u).card : ℝ) ≤ 4 * (H.card : ℝ) := by exact_mod_cast hc
    linarith
  let F := cliques M 0 H r
  let G := fun T : Finset ι => if h : T.Nonempty then
    (copies M.col S (T.max' h)).powersetCard l else ∅
  have hne (T : Finset ι) (hT : T ∈ F) : T.Nonempty := by
    rw [← card_pos, (mem_cliques.mp hT).2.1]
    exact hpos
  have hsum : ∑ T ∈ F, (G T).card ≤ (cliques M 0 S (r+l)).card := by
    refine extend_count (r := r) F G (fun T hT => (mem_cliques.mp hT).2.1) ?_
    intro T hT U hU
    have ht' := hne T hT
    obtain ⟨hTH, hTr,hTg⟩ := mem_cliques.mp hT
    simp only [G, dite_eq_left ht', mem_powersetCard] at hU
    have hts := hTH.trans hH
    obtain ⟨hb,hg⟩ := copies_extend hz hts hTg ht' hU.1
    refine ⟨hb, mem_cliques.mpr ⟨union_subset hts (fun j hj => (mem_copies.mp (hU.1 hj)).1), ?_, hg⟩⟩
    rw [card_union_of_disjoint hb.disjoint, hTr, hU.2]
  have each (T : Finset ι) (hT : T ∈ F) :
      (u/4)^l ≤ ((r+l).factorial : ℝ) * (G T).card := by
    have hn := hne T hT
    have hh := hx (T.max' hn) ((mem_cliques.mp hT).1 (max'_mem _ _))
    simp only [G, dite_eq_left hn, card_powersetCard]
    have hu0 : 0 ≤ u := by linarith
    refine le_trans ?_ ((pow_card_le _ l).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.factorial_le (show l ≤ r + l by omega))) (by positivity)))
    exact pow_le_pow_left₀ (by positivity) (le_max_of_le_right (by linarith)) _
  have low : t ^ r ≤ (F.card : ℝ) :=
    short_cliques hr (fun i hi => hz i (hH hi)) r t ht hsize'
  have hu0 : 0 ≤ u := by linarith
  calc
    _ ≤ (F.card : ℝ) * (u/4)^l := mul_le_mul_of_nonneg_right low (by positivity)
    _ = ∑ _T ∈ F, (u/4)^l := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ T ∈ F, ((r+l).factorial : ℝ) * (G T).card := sum_le_sum each
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by positivity)

end TruthMines.BinaryRamsey
