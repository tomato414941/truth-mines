module

public import TruthMines.BinaryRamsey.Frequent
public import TruthMines.BinaryRamsey.Fourier
public import Mathlib.Tactic.GCongr

/-!
# Good pivots in a short initial interval
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


variable {ι β : Type*} [Fintype ι] [DecidableEq β]
  {M : Matrix ι ι (ZMod 2)} {S A B X Y : Finset ι} {u δ : ℝ}

omit [Fintype ι] in
theorem thin_outside [DecidableEq ι] (g : ι → β) (h : X ⊆ S \ popular g S u) : Thin g X u := by
  intro i hi
  obtain ⟨hiS,hn⟩ := mem_sdiff.mp (h hi)
  have hlt : ((S.filter fun j => g j = g i).card : ℝ) < u := by
    exact lt_of_not_ge (fun he => hn (mem_popular.mpr ⟨hiS, he⟩))
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hlt.le
  intro j hj
  obtain ⟨hjX, ej⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨(mem_sdiff.mp (h hjX)).1,ej⟩

omit [Fintype ι] in
theorem strip_le [DecidableEq ι] (P : Finset ι) (Q : Finset ι) :
    (P.card : ℝ) ≤ ((P \ Q).card : ℝ) + Q.card := by
  have he : P ⊆ (P \ Q) ∪ Q := by
    intro i hi
    by_cases hi' : i ∈ Q
    · exact mem_union_right _ hi'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hi'⟩)
  exact_mod_cast (card_le_card he).trans (card_union_le _ _)

omit [Fintype ι] in
theorem sign_identity (M : Matrix ι ι (ZMod 2)) (Y : Finset ι) (i : ι) :
    ∑ j ∈ Y, signBit (M i j) = 2 * ((follow M Y i).card : ℝ) - Y.card := by
  have e (j : ι) : signBit (M i j) = 2 * (if M i j = 0 then 1 else 0) - 1 := by
    unfold signBit
    split <;> norm_num
  simp_rw [e]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- A simultaneous bound for all rows having too few zero successors. -/
theorem deficient (M : Matrix ι ι (ZMod 2)) (X Y : Finset ι) {n : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hu : 0 ≤ u)
    (hcap : u^2 * 2 ^ M.rank ≤ (δ^3 * n)^2)
    (hx : (X.card : ℝ) ≤ n) (hy : (Y.card : ℝ) ≤ n)
    (hr : Thin M.row X u) (hc : Thin M.col Y u)
    (hrow : ∀ i ∈ X, 2 * ((follow M Y i).card : ℝ) ≤ (Y.card : ℝ) - δ * n) :
    (X.card : ℝ) ≤ δ^2 * n := by
  let T := ∑ i ∈ X, ∑ j ∈ Y, signBit (M i j)
  have hT : T ≤ -(X.card * (δ * n) : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ X, -(δ * n) := by
        apply sum_le_sum
        intro i hi
        rw [sign_identity]
        linarith [hrow i hi]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_neg]
  have hpow : (X.card * (δ * n) : ℝ)^2 ≤ (δ^2 * n * (δ * n))^2 := by
    calc
      _ ≤ (-T)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = T^2 := neg_sq _
      _ ≤ _ := rectangle M X Y hu hr hc
      _ = (X.card : ℝ) * Y.card * (u^2 * 2 ^ M.rank) := by ring
      _ ≤ n * n * (δ^3 * n)^2 := by gcongr
      _ = _ := by ring
  have hle : (X.card : ℝ) * (δ*n) ≤ δ^2 * n * (δ*n) :=
    le_of_sq_le_sq hpow (by positivity)
  exact le_of_mul_le_mul_right hle (by positivity)

/-- Find a set of pivots before the suffix whose zero neighbourhoods are all large. -/
theorem pivots [DecidableEq ι] (M : Matrix ι ι (ZMod 2)) {n : ℝ}
    (hn : 0 < n) (hs : (S.card : ℝ) = n) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ δ^3 * n) (hcap : u^2 * 2 ^ M.rank ≤ (δ^3 * n)^2)
    (hr : ((popular M.row S u).card : ℝ) ≤ δ^3 * n)
    (hc : ((popular M.col S u).card : ℝ) ≤ δ^3 * n)
    (ha : A ⊆ S) (hb : B ⊆ S)
    (hlo : δ * n ≤ A.card) (hhi : n - 2 * δ * n ≤ B.card) :
    ∃ Q ⊆ A, (1 - 3*δ) * (A.card : ℝ) ≤ Q.card ∧
      ∀ x ∈ Q, (∃ j, M x j ≠ 0) ∧ (1 - 4*δ) * n ≤ 2 * ((follow M B x).card : ℝ) := by
  classical
  let P := A \ popular M.row S u
  let Y := B \ popular M.col S u
  let X := P.filter fun i => 2 * ((follow M B i).card : ℝ) < (1 - 4*δ) * n
  let Z := P.filter fun i => M.row i = 0
  let Q := P \ (X ∪ Z)
  have hp : P ⊆ A := sdiff_subset
  have hy : Y ⊆ B := sdiff_subset
  have hx : X ⊆ P := filter_subset _ _
  have hth : Thin M.row P u := thin_outside _ (sdiff_subset_sdiff ha (Subset.refl _))
  have hthin : Thin M.row X u := thin_outside _
    (hx.trans (sdiff_subset_sdiff ha (Subset.refl _)))
  have htc : Thin M.col Y u := thin_outside _ (sdiff_subset_sdiff hb (Subset.refl _))
  have hδ3 : δ^3 * n ≤ δ^2 * n :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hδ' (by decide)) hn.le
  have hδ2 : δ^2 * n ≤ δ * n :=
    mul_le_mul_of_nonneg_right (by nlinarith) hn.le
  have hy' : n - 3 * δ * n ≤ Y.card := by
    have he : (B.card : ℝ) ≤ (Y.card : ℝ) + (popular M.col S u).card := strip_le _ _
    linarith
  have hX : (X.card : ℝ) ≤ δ^2 * n := by
    apply deficient M X Y hn hδ hu hcap
      ((Nat.cast_le.mpr (card_le_card (hx.trans (hp.trans ha)))).trans hs.le)
      ((Nat.cast_le.mpr (card_le_card (hy.trans hb))).trans hs.le) hthin htc
    intro i hi
    have hle : ((follow M Y i).card : ℝ) ≤ (follow M B i).card := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      exact mem_follow.mpr ⟨hy (mem_follow.mp hj).1,(mem_follow.mp hj).2⟩
    have hbad : 2 * ((follow M B i).card : ℝ) < (1 - 4*δ) * n := (mem_filter.mp hi).2
    linarith
  have hZ : (Z.card : ℝ) ≤ u := by
    by_cases hne : Z.Nonempty
    · obtain ⟨i,hi⟩ := hne
      obtain ⟨hiP,hi0⟩ := mem_filter.mp hi
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hth i hiP)
      intro j hj
      obtain ⟨hjP,hj0⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hjP,hj0.trans hi0.symm⟩
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      exact hu
  refine ⟨Q, sdiff_subset.trans hp, ?_, ?_⟩
  · have hh : (A.card : ℝ) ≤ (P.card : ℝ) + (popular M.row S u).card := strip_le _ _
    have ht : (P.card : ℝ) ≤ (Q.card : ℝ) + (X ∪ Z).card := strip_le _ _
    have hxz : ((X ∪ Z).card : ℝ) ≤ (X.card : ℝ) + Z.card := by exact_mod_cast card_union_le X Z
    nlinarith [mul_le_mul_of_nonneg_left hlo hδ.le]
  · intro x hx
    obtain ⟨hP,hout⟩ := mem_sdiff.mp hx
    constructor
    · by_contra! hh
      exact hout (mem_union_right _ (mem_filter.mpr ⟨hP,funext hh⟩))
    · exact le_of_not_gt fun hh => hout (mem_union_left _ (mem_filter.mpr ⟨hP,hh⟩))

end TruthMines.BinaryRamsey
