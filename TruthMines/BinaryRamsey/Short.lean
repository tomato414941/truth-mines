module

public import TruthMines.BinaryRamsey.Counting
public import TruthMines.BinaryRamsey.Rank

/-!
# Short ordered cliques from a bound on the opposite colour
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


variable {ι : Type*} [LinearOrder ι] {M : Matrix ι ι (ZMod 2)} {S T : Finset ι}

def later (M : Matrix ι ι (ZMod 2)) (S : Finset ι) (x : ι) : Finset ι :=
  follow M (S.filter fun y => x < y) x

theorem mem_later {x y : ι} : y ∈ later M S x ↔ y ∈ S ∧ x < y ∧ M x y = 0 := by
  simp [later, mem_follow, and_assoc]

theorem later_mono (h : T ⊆ S) (x : ι) : later M T x ⊆ later M S x := by
  intro y hy
  rw [mem_later] at hy ⊢
  exact ⟨h hy.1, hy.2⟩

theorem later_sum (M : Matrix ι ι (ZMod 2)) (S : Finset ι) (r : ℕ) :
    ∑ x ∈ S, (cliques M 0 (later M S x) r).card ≤ (cliques M 0 S (r+1)).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let x := S.min' hn
      have hx : x ∈ S := min'_mem _ _
      have h : Before {x} (S.erase x) := by
        intro i hi j hj
        rw [mem_singleton.mp hi]
        exact lt_of_le_of_ne (S.min'_le j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
      have hp := peel_count (singleton_subset_iff.mpr hx) (erase_subset _ _) h M r
      have hf : later M S x = follow M (S.erase x) x := by
        ext y
        rw [mem_later, mem_follow, mem_erase]
        exact ⟨fun ⟨hy,hl,hz⟩ => ⟨⟨hl.ne',hy⟩,hz⟩,
          fun ⟨⟨hne,hy⟩,hz⟩ => ⟨hy,lt_of_le_of_ne (S.min'_le y hy) hne.symm,hz⟩⟩
      rw [sum_singleton, ← hf] at hp
      rw [← add_sum_erase S _ hx, add_comm]
      refine le_trans (Nat.add_le_add_right ?_ _) hp
      refine le_trans ?_ (ih _ (erase_ssubset hx))
      refine sum_le_sum fun y hy => card_le_card (cliques_mono ?_)
      intro z hz
      rw [mem_later] at hz ⊢
      have hxy := h x (mem_singleton_self _) y hy
      exact ⟨mem_erase.mpr ⟨(hxy.trans hz.2.1).ne', hz.1⟩, hz.2⟩
    · simp [not_nonempty_iff_eq_empty.mp hn]

/-- Greedily remove the first position and its zero successors. -/
theorem poor_bound (M : Matrix ι ι (ZMod 2)) {u : ℝ} (hu : 1 ≤ u) (m : ℕ)
    (hsmall : ∀ x ∈ S, ((later M S x).card : ℝ) < u)
    (hno : ∀ T ⊆ S, ConstantAbove M 1 T → T.card ≤ m) :
    (S.card : ℝ) ≤ m * (2 * u) := by
  induction m generalizing S with
  | zero =>
    by_cases hne : S.Nonempty
    · obtain ⟨x,hx⟩ := hne
      have hc : ConstantAbove M 1 {x} := by simp [ConstantAbove]
      simpa using hno {x} (singleton_subset_iff.mpr hx) hc
    · simp [not_nonempty_iff_eq_empty.mp hne]
  | succ m ih =>
    by_cases hne : S.Nonempty
    · let x := S.min' hne
      have hx : x ∈ S := min'_mem _ _
      let D := insert x (later M S x)
      let U := S \ D
      have hU : U ⊆ S := sdiff_subset
      have hxU : x ∉ U := fun h' => (mem_sdiff.mp h').2 (mem_insert_self _ _)
      have hx1 (y : ι) (hy : y ∈ U) : x < y ∧ M x y = 1 := by
        have hxlt := lt_of_le_of_ne (S.min'_le _ (hU hy)) (show x ≠ y by
          intro e
          exact hxU (e.symm ▸ hy))
        refine ⟨hxlt, (bit_cases _).resolve_left ?_⟩
        intro he
        exact (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_later.mpr ⟨hU hy,hxlt,he⟩))
      have hu' : (U.card : ℝ) ≤ m * (2 * u) := by
        apply ih
        · intro y hy
          exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (later_mono hU y))) (hsmall y (hU hy))
        · intro T ht hc
          have he : ConstantAbove M 1 ({x} ∪ T) := by
            apply ConstantAbove.union
            · simpa [Before] using (show ∀ j ∈ T, x < j from fun j hj => (hx1 j (ht hj)).1)
            · simp [ConstantAbove]
            · exact hc
            · simpa using (show ∀ j ∈ T, M x j = 1 from fun j hj => (hx1 j (ht hj)).2)
          rw [singleton_union] at he
          have hh := hno _ (insert_subset hx (ht.trans hU)) he
          rw [card_insert_of_notMem (fun h' => hxU (ht h'))] at hh
          exact Nat.le_of_succ_le_succ hh
      have hd : D ⊆ S := insert_subset hx (fun j hj => (mem_later.mp hj).1)
      have he : (U.card : ℝ) + D.card = S.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hd
      have hd' : (D.card : ℝ) ≤ (later M S x).card + (1 : ℝ) := by
        exact_mod_cast card_insert_le x (later M S x)
      push_cast
      linarith [hsmall x hx]
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      have : 0 ≤ u := by linarith
      positivity

def branch (d : ℕ) : ℝ := 4 * ((d : ℝ) + 2)

/-- Starting with at least t times the branching loss gives at least t^r choices.
Only logarithmically long prefixes will be needed. -/
theorem short_cliques [Fintype ι] {d : ℕ} (hr : M.rank ≤ d)
    (hz : ∀ i ∈ S, M i i = 0) (r : ℕ) (t : ℝ) (ht : 1 ≤ t)
    (hn : t * branch d ^ r ≤ S.card) :
    t ^ r ≤ ((cliques M 0 S r).card : ℝ) := by
  induction r generalizing S with
  | zero =>
    have h : ∅ ∈ cliques M 0 S 0 := mem_cliques.mpr ⟨empty_subset _, rfl, by simp [ConstantAbove]⟩
    rw [pow_zero]
    exact_mod_cast card_pos.mpr ⟨_,h⟩
  | succ r ih =>
    let u := t * branch d ^ r
    have hb : 1 ≤ branch d := by unfold branch; linarith [(Nat.cast_nonneg (α := ℝ) d)]
    have htu : t ≤ u := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb)
    let P := S.filter fun x => (later M S x).card < u
    let Q := S \ P
    have hP : P ⊆ S := filter_subset _ _
    have hQ : Q ⊆ S := sdiff_subset
    have hpoor : (P.card : ℝ) ≤ (d+1 : ℕ) * (2 * u) := by
      apply poor_bound M (ht.trans htu)
      · intro x hx
        exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (later_mono hP x))) (mem_filter.mp hx).2
      · intro T hT hc
        exact no_large_one hr (fun i hi => hz i (hP (hT hi))) hc
    have hsplit : (Q.card : ℝ) + P.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hP
    have hq : t ≤ Q.card := by
      rw [pow_succ, ← mul_assoc] at hn
      change u * branch d ≤ _ at hn
      unfold branch at hn
      push_cast at hpoor
      nlinarith [show 0 ≤ (d : ℝ) * u from mul_nonneg (by positivity) (by linarith)]
    have hi (x : ι) (hx : x ∈ Q) : t ^ r ≤ ((cliques M 0 (later M S x) r).card : ℝ) := by
      apply ih (fun i h => hz i (mem_later.mp h).1)
      exact le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hQ hx,h⟩))
    have ht0 : 0 ≤ t := by linarith
    calc
      _ = t * t ^ r := pow_succ' _ _
      _ ≤ (Q.card : ℝ) * t ^ r := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = ∑ _i ∈ Q, t ^ r := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Q, ((cliques M 0 (later M S x) r).card : ℝ) := sum_le_sum hi
      _ ≤ ∑ x ∈ S, ((cliques M 0 (later M S x) r).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hQ (by intros; positivity)
      _ ≤ _ := by exact_mod_cast later_sum M S r

end TruthMines.BinaryRamsey
