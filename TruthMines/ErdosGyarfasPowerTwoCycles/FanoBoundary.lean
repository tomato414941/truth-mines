import TruthMines.ErdosGyarfasPowerTwoCycles.BinaryBoundaryLabels

/-! The dimension-three label space at a balanced six-deficit shore. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open scoped BigOperators

/-- Coordinates for the quotient of codimension three. -/
abbrev FanoCube := Fin 3 → ZMod 2

private def fanoPivot (w : FanoCube) : Fin 3 :=
  if w 0 = 1 then 0 else if w 1 = 1 then 1 else 2

/-- Normalize the pivot with the missing label, then forget that coordinate. -/
def fanoProject (w : FanoCube) : FanoCube →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v j := v ((fanoPivot w).succAbove j) + w ((fanoPivot w).succAbove j) * v (fanoPivot w)
  map_add' a b := by
    funext j
    simp [mul_add, add_assoc, add_left_comm]
  map_smul' r a := by funext j; simp [mul_add, mul_left_comm]

theorem fanoProject_nonzero (w v : FanoCube) (hw : w ≠ 0) (hv : v ≠ 0) (hn : v ≠ w) :
    fanoProject w v ≠ 0 := by
  have h : ∀ w v : FanoCube, w ≠ 0 → v ≠ 0 → v ≠ w →
      (fun j : Fin 2 => v ((fanoPivot w).succAbove j) +
        w ((fanoPivot w).succAbove j) * v (fanoPivot w)) ≠ 0 := by decide
  exact h w v hw hv hn

/-- A binary functional evaluated on a label. -/
def fanoDot (f v : FanoCube) : ZMod 2 := ∑ i, f i * v i

/-- The seven nonzero functionals, represented in the coordinate basis. -/
def fanoFunctionals : Finset FanoCube := Finset.univ.erase 0

/-- The number of retained boundary incidences for one functional. -/
def fanoBoundaryWeight {I : Type*} [Fintype I] (v : I → FanoCube) (f : FanoCube) : ℕ :=
  (Finset.univ.filter fun i => fanoDot f (v i) = 1).card

private theorem fano_single_count :
    ∀ x : FanoCube, x ≠ 0 → (fanoFunctionals.filter fun f => fanoDot f x = 1).card = 4 := by
  decide

private theorem fano_pair_count :
    ∀ x y : FanoCube, x ≠ 0 → y ≠ 0 →
      (fanoFunctionals.filter fun f => fanoDot f x = 1 ∧ fanoDot f y = 1).card =
        if x = y then 4 else 2 := by
  decide

/-- Each incidence is charged by four of the seven choices. -/
theorem fano_boundary_first_moment (v : Fin 6 → FanoCube) (hv : ∀ i, v i ≠ 0) :
    (∑ f ∈ fanoFunctionals, fanoBoundaryWeight v f) = 24 := by
  classical
  calc
    _ = ∑ i : Fin 6, ∑ f ∈ fanoFunctionals, if fanoDot f (v i) = 1 then (1 : ℕ) else 0 := by
      simp only [fanoBoundaryWeight, Finset.card_filter]
      rw [Finset.sum_comm]
    _ = ∑ _i : Fin 6, (4 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.card_filter, fano_single_count _ (hv i)]
    _ = 24 := by simp

/-- Distinct incidences are charged simultaneously by two choices, while
coincident labels are charged simultaneously by four. -/
theorem fano_boundary_second_moment (v : Fin 6 → FanoCube) (hv : ∀ i, v i ≠ 0) :
    (∑ f ∈ fanoFunctionals, fanoBoundaryWeight v f ^ 2) =
      72 + 2 * ∑ i : Fin 6, ∑ j : Fin 6, if v i = v j then (1 : ℕ) else 0 := by
  classical
  calc
    _ = ∑ f ∈ fanoFunctionals, ∑ i : Fin 6, ∑ j : Fin 6,
          if fanoDot f (v i) = 1 ∧ fanoDot f (v j) = 1 then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [fanoBoundaryWeight, Finset.card_filter, pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp_all
    _ = ∑ i : Fin 6, ∑ f ∈ fanoFunctionals, ∑ j : Fin 6,
          if fanoDot f (v i) = 1 ∧ fanoDot f (v j) = 1 then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ f ∈ fanoFunctionals,
          if fanoDot f (v i) = 1 ∧ fanoDot f (v j) = 1 then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i : Fin 6, ∑ j : Fin 6, (2 + if v i = v j then (2 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.card_filter, fano_pair_count _ _ (hv i) (hv j)]
      split_ifs <;> decide
    _ = _ := by
      have he (i j : Fin 6) : (if v i = v j then (2 : ℕ) else 0) =
          2 * if v i = v j then (1 : ℕ) else 0 := by split <;> simp
      simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
      norm_num


private def fanoMultiplicity (v : Fin 6 → FanoCube) (x : FanoCube) : ℕ :=
  (Finset.univ.filter fun i => v i = x).card

private theorem fano_multiplicity_sum (v : Fin 6 → FanoCube) :
    (∑ x : FanoCube, fanoMultiplicity v x) = 6 := by
  classical
  simp only [fanoMultiplicity, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem fano_collision_count (v : Fin 6 → FanoCube) :
    (∑ i : Fin 6, ∑ j : Fin 6, if v i = v j then (1 : ℕ) else 0) =
      ∑ x : FanoCube, fanoMultiplicity v x ^ 2 := by
  classical
  calc
    _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ x : FanoCube,
        if v i = x ∧ v j = x then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have he (x) : (v i = x ∧ v j = x) ↔ (v i = x ∧ v i = v j) := by
        exact ⟨fun h => ⟨h.1, h.1.trans h.2.symm⟩, fun h => ⟨h.1, h.2.symm.trans h.1⟩⟩
      simp_rw [he]
      by_cases h : v i = v j <;> simp [h]
    _ = ∑ i : Fin 6, ∑ x : FanoCube, ∑ j : Fin 6,
        if v i = x ∧ v j = x then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ x : FanoCube, ∑ i : Fin 6, ∑ j : Fin 6,
        if v i = x ∧ v j = x then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [fanoMultiplicity, Finset.card_filter, pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp_all

private theorem fano_weight_square_multiple_four (v : Fin 6 → FanoCube) (hv : ∀ i, v i ≠ 0) :
    ∃ k : ℕ, (∑ f ∈ fanoFunctionals, fanoBoundaryWeight v f ^ 2) = 4 * k := by
  have h : ((∑ x : FanoCube, fanoMultiplicity v x ^ 2 : ℕ) : ZMod 2) =
      ((∑ x : FanoCube, fanoMultiplicity v x : ℕ) : ZMod 2) := by
    simp only [Nat.cast_sum, Nat.cast_pow]
    apply Finset.sum_congr rfl
    intro x _
    exact (by decide : ∀ a : ZMod 2, a ^ 2 = a) _
  rw [fano_multiplicity_sum] at h
  have he : Even (∑ x : FanoCube, fanoMultiplicity v x ^ 2) :=
    ZMod.natCast_eq_zero_iff_even.mp (h.trans (by decide))
  obtain ⟨k, hk⟩ := he
  refine ⟨18 + k, ?_⟩
  rw [fano_boundary_second_moment v hv, fano_collision_count, hk]
  omega

/-- Either a functional pays at most two deficits or the six labels are
distinct. The argument uses both incidence moments, not a profile search. -/
theorem fano_boundary_weight_le_two_or_injective (v : Fin 6 → FanoCube) (hv : ∀ i, v i ≠ 0) :
    (∃ f ∈ fanoFunctionals, fanoBoundaryWeight v f ≤ 2) ∨ Function.Injective v := by
  classical
  by_cases h : ∃ f ∈ fanoFunctionals, fanoBoundaryWeight v f ≤ 2
  · exact Or.inl h
  right
  have hp (f) (hf : f ∈ fanoFunctionals) : 3 ≤ fanoBoundaryWeight v f := by
    by_contra! hh
    exact h ⟨f, hf, by omega⟩
  let e (f) := fanoBoundaryWeight v f - 3
  have hCard : fanoFunctionals.card = 7 := by decide
  have he (f) (hf : f ∈ fanoFunctionals) : fanoBoundaryWeight v f = 3 + e f := by
    have := hp f hf
    dsimp [e]
    omega
  have hSumE : (∑ f ∈ fanoFunctionals, e f) = 3 := by
    have h₁ := fano_boundary_first_moment v hv
    have h₂ := Finset.sum_congr (s₁ := fanoFunctionals) rfl he
    rw [h₁, Finset.sum_add_distrib] at h₂
    simp only [Finset.sum_const, nsmul_eq_mul, hCard] at h₂
    omega
  have hSquare :
      (∑ f ∈ fanoFunctionals, fanoBoundaryWeight v f ^ 2) =
        81 + ∑ f ∈ fanoFunctionals, e f ^ 2 := by
    have heq (f) (hf : f ∈ fanoFunctionals) :
        fanoBoundaryWeight v f ^ 2 = (9 + 6 * e f) + e f ^ 2 := by rw [he f hf]; ring
    rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hSumE]
    simp [hCard]
  obtain ⟨k, hk⟩ := fano_weight_square_multiple_four v hv
  have hEOne (f) (hf : f ∈ fanoFunctionals) : e f ≤ 1 := by
    by_contra! hTwo
    have hSumSplit : (∑ g ∈ fanoFunctionals.erase f, e g) + e f = 3 :=
      (Finset.sum_erase_add _ _ hf).trans hSumE
    have hOthers (g) (hg : g ∈ fanoFunctionals.erase f) : e g ^ 2 = e g := by
      have hh := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) hg
      have he' : e g = 0 ∨ e g = 1 := by omega
      rcases he' with hz | hz <;> simp [hz]
    have hSqSplit :
        (∑ g ∈ fanoFunctionals, e g ^ 2) =
          (∑ g ∈ fanoFunctionals.erase f, e g) + e f ^ 2 := by
      rw [← Finset.sum_erase_add _ _ hf]
      congr 1
      exact Finset.sum_congr rfl hOthers
    rw [hSquare, hSqSplit] at hk
    have hval : e f = 2 ∨ e f = 3 := by omega
    rcases hval with hval | hval
    · rw [hval] at hSumSplit hk
      norm_num at hk
      omega
    · rw [hval] at hSumSplit hk
      norm_num at hk
      omega
  have hSqE : ∑ f ∈ fanoFunctionals, e f ^ 2 = 3 := by
    rw [← hSumE]
    apply Finset.sum_congr rfl
    intro f hf
    have hh := hEOne f hf
    have hval : e f = 0 ∨ e f = 1 := by omega
    rcases hval with hh | hh <;> simp [hh]
  have hm := fano_boundary_second_moment v hv
  rw [hSquare, hSqE, fano_collision_count] at hm
  have hSumMul := fano_multiplicity_sum v
  intro i j hij
  by_contra hn
  have ht : 1 < fanoMultiplicity v (v i) :=
    Finset.one_lt_card.mpr ⟨i, by simp, j, by simp [hij], hn⟩
  have hstrict : fanoMultiplicity v (v i) < fanoMultiplicity v (v i) ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_lt_mul_of_pos_left ht (by omega : 0 < fanoMultiplicity v (v i))
  have hlt : (∑ x : FanoCube, fanoMultiplicity v x) <
      ∑ x : FanoCube, fanoMultiplicity v x ^ 2 :=
    Finset.sum_lt_sum (fun x _ => Nat.le_self_pow (by decide) _) ⟨v i, Finset.mem_univ _, hstrict⟩
  omega


/-- The coordinate form of a Fano functional is additive over a finite sum. -/
theorem fanoDot_sum {A : Type*} (f : FanoCube) (s : Finset A) (r : A → FanoCube) :
    fanoDot f (∑ x ∈ s, r x) = ∑ x ∈ s, fanoDot f (r x) := by
  simp only [fanoDot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Nonzero functionals attain one. -/
theorem fanoDot_has_one (f : FanoCube) (hf : f ≠ 0) : ∃ w, fanoDot f w = 1 := by
  have h : ∃ i, f i ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  obtain ⟨i, hi⟩ := h
  have hOne := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (f i) hi
  refine ⟨Pi.single i 1, ?_⟩
  simp [fanoDot, Pi.single_apply, mul_ite, hOne]

private theorem fano_distinct_triple :
    ∀ a b c : FanoCube, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 →
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  intro a b c ha hb hc hs
  have hz (w : FanoCube) : w + w = 0 := funext fun i => CharTwo.add_self_eq_zero (w i)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst b
    exact hc (by simpa only [hz, zero_add] using hs)
  · intro h
    subst c
    rw [add_right_comm, hz, zero_add] at hs
    exact hb hs
  · intro h
    subst c
    exact ha (by simpa only [add_assoc, hz, add_zero] using hs)

/-- In a zero-sum column of weight three, the nonzero labels are distinct. -/
theorem fano_line_of_three_entries {A : Type*} [DecidableEq A] {s : Finset A}
    (hs : s.card = 3) (r : A → FanoCube) (hNonzero : ∀ x ∈ s, r x ≠ 0)
    (hZero : (∑ x ∈ s, r x) = 0) :
    (s.image r).card = 3 ∧ (∑ w ∈ s.image r, w) = 0 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hABC⟩ := Finset.card_eq_three.mp hs
  have ha := hNonzero a (by simp [hABC])
  have hb := hNonzero b (by simp [hABC])
  have hc := hNonzero c (by simp [hABC])
  rw [hABC, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, ← add_assoc] at hZero
  obtain ⟨hab', hac', hbc'⟩ := fano_distinct_triple (r a) (r b) (r c) ha hb hc hZero
  have hi : Set.InjOn r (↑s : Set A) := by
    intro x hx y hy he
    simp only [Finset.mem_coe, hABC, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | rfl | exact (hab' he).elim | exact (hac' he).elim | exact (hbc' he).elim |
      exact (hab' he.symm).elim | exact (hac' he.symm).elim | exact (hbc' he.symm).elim
  refine ⟨(Finset.card_image_of_injOn hi).trans hs, ?_⟩
  rw [Finset.sum_image hi, hABC, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, ← add_assoc]
  exact hZero

/-- Two three-point zero-sum subsets of a four-point set coincide. -/
theorem fano_line_unique_in_four {A B U : Finset FanoCube}
    (hA : A ⊆ U) (hB : B ⊆ U) (hU : U.card ≤ 4)
    (ha : A.card = 3) (hb : B.card = 3)
    (hsa : (∑ x ∈ A, x) = 0) (hsb : (∑ x ∈ B, x) = 0) : A = B := by
  classical
  by_contra hn
  have hUnion : (A ∪ B).card ≤ 4 :=
    (Finset.card_le_card (Finset.union_subset hA hB)).trans hU
  have hInt := Finset.card_union_add_card_inter A B
  have hAB : (A \ B).card = 1 := by
    have hSmall := Finset.card_sdiff_add_card_inter A B
    have hPos : 0 < (A \ B).card := by
      by_contra! h0
      have hEmpty := Finset.card_eq_zero.mp (by omega : (A \ B).card = 0)
      exact hn (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hEmpty) (by omega))
    omega
  have hBA : (B \ A).card = 1 := by
    rw [← Finset.card_sdiff_eq_card_sdiff_iff.mpr (ha.trans hb.symm)]
    exact hAB
  obtain ⟨a, ha'⟩ := Finset.card_eq_one.mp hAB
  obtain ⟨b, hb'⟩ := Finset.card_eq_one.mp hBA
  have hU₁ : (A \ B) ∪ (A ∩ B) = A := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  have hU₂ : (B \ A) ∪ (A ∩ B) = B := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hD₁ : Disjoint (A \ B) (A ∩ B) := by
    apply Finset.disjoint_left.mpr
    exact fun x hx hz => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hz).2
  have hD₂ : Disjoint (B \ A) (A ∩ B) := by
    apply Finset.disjoint_left.mpr
    exact fun x hx hz => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hz).1
  rw [← hU₁, Finset.sum_union hD₁, ha', Finset.sum_singleton] at hsa
  rw [← hU₂, Finset.sum_union hD₂, hb', Finset.sum_singleton] at hsb
  have he : a = b := add_right_cancel (hsa.trans hsb.symm)
  exact hn (calc
    A = (A \ B) ∪ (A ∩ B) := hU₁.symm
    _ = (B \ A) ∪ (A ∩ B) := by rw [ha', hb', he]
    _ = B := hU₂)

end TruthMines.ErdosGyarfasPowerTwoCycles
