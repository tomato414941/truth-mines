import TruthMines.MarcusDeOliveiraOrderFour.CyclicPrices

/-! # An explicit five-dimensional obstruction on the cyclic six-space -/

namespace TruthMines.MarcusDeOliveiraOrderFour

/-- The first two parameters give diagonal pair sums
`(-(p+q), l*p, l*q)`, and the remaining three give forward entries. -/
noncomputable def cyclicPlane (l : ℝ) (t : Fin 5 → ℝ) : Fin 6 → ℝ :=
  ![((l+1)*(t 0+t 1))/2, (-(l+1)*t 0+(l-1)*t 1)/2,
    ((l-1)*t 0-(l+1)*t 1)/2,t 2,t 3,t 4]

noncomputable def cyclicPlaneMap (l : ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := cyclicPlane l
  map_add' x y := by
    funext i
    fin_cases i <;> simp [cyclicPlane] <;> ring
  map_smul' r x := by
    funext i
    fin_cases i <;> simp [cyclicPlane,smul_eq_mul] <;> ring

private def weakLoss (p q : Fin 3 → ℝ) (x : Fin 6 → ℝ) : ℝ :=
  2*(p 0*(x 0+x 3)^2+q 0*(x 0-x 3)^2+p 1*(x 1+x 4)^2+
     q 1*(x 1-x 4)^2+p 2*(x 2+x 5)^2+q 2*(x 2-x 5)^2)

private theorem weakLoss_nonneg (p q : Fin 3 → ℝ) (x : Fin 6 → ℝ)
    (hp : ∀ i, 0≤p i) (hq : ∀ i, 0≤q i) : 0≤weakLoss p q x := by
  unfold weakLoss
  have p0:=hp 0; have p1:=hp 1; have p2:=hp 2
  have q0:=hq 0; have q1:=hq 1; have q2:=hq 2
  exact mul_nonneg (by norm_num) (by positivity)

private theorem cyclicPlane_value (L A B C l : ℝ) (p q : Fin 3 → ℝ) (t : Fin 5 → ℝ) :
    cyclicEqualForm L ![L*A,L*B,L*C] p q (cyclicPlane l t) =
      L/2*weakFreeDiagonalForm A B C (-(t 0+t 1)) (l*t 0) (l*t 1) -
      ((1+L*A)*(t 2)^2+(1+L*B)*(t 3)^2+(1+L*C)*(t 4)^2) -
      weakLoss p q (cyclicPlane l t) := by
  simp [cyclicEqualForm,cyclicPlane,weakFreeDiagonalForm,weakLoss]
  ring

private theorem cyclicPlane_negative (L A B C l : ℝ) (p q : Fin 3 → ℝ)
    (hL : 0<L) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hp : ∀ i, 0≤p i) (hq : ∀ i, 0≤q i)
    (hplane : ∀ u v : ℝ, u≠0 ∨ v≠0 →
      weakFreeDiagonalForm A B C (-(u+v)) (l*u) (l*v) < 0)
    (t : Fin 5 → ℝ) (ht : t≠0) :
    cyclicEqualForm L ![L*A,L*B,L*C] p q (cyclicPlane l t) < 0 := by
  rw [cyclicPlane_value]
  have ha' : 0<1+L*A := by positivity
  have hb' : 0<1+L*B := by positivity
  have hc' : 0<1+L*C := by positivity
  have hrest := weakLoss_nonneg p q (cyclicPlane l t) hp hq
  have h₂ := mul_nonneg ha'.le (sq_nonneg (t 2))
  have h₃ := mul_nonneg hb'.le (sq_nonneg (t 3))
  have h₄ := mul_nonneg hc'.le (sq_nonneg (t 4))
  by_cases h : t 0≠0 ∨ t 1≠0
  · have hh := mul_neg_of_pos_of_neg (by positivity : 0<L/2) (hplane (t 0) (t 1) h)
    linarith only [hh,h₂,h₃,h₄,hrest]
  · push Not at h
    rw [h.1,h.2]
    simp only [weakFreeDiagonalForm,neg_zero,mul_zero,add_zero]
    have hn : t 2≠0 ∨ t 3≠0 ∨ t 4≠0 := by
      by_contra! hz
      apply ht
      funext i
      fin_cases i <;> simp [h.1,h.2,hz.1,hz.2.1,hz.2.2]
    rcases hn with h | h | h
    · linarith only [mul_pos ha' (sq_pos_of_ne_zero h),h₃,h₄,hrest]
    · linarith only [h₂,mul_pos hb' (sq_pos_of_ne_zero h),h₄,hrest]
    · linarith only [h₂,h₃,mul_pos hc' (sq_pos_of_ne_zero h),hrest]

/-- A five-parameter linear space on which every weak price is harmless.
The singled-out A is the largest of the three when using the second branch. -/
theorem cyclic_five_negative (L A B C : ℝ) (p q : Fin 3 → ℝ)
    (hL : 0<L) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hp : ∀ i, 0≤p i) (hq : ∀ i, 0≤q i)
    (hbudget : (A<1 ∧ B<1 ∧ C<1) ∨ (1≤A ∧ A*(B+C)<1)) :
    ∃ l : ℝ, ∀ t : Fin 5 → ℝ, t≠0 →
      cyclicEqualForm L ![L*A,L*B,L*C] p q (cyclicPlaneMap l t) < 0 := by
  rcases hbudget with h | h
  · refine ⟨1,cyclicPlane_negative L A B C 1 p q hL hA hB hC hp hq ?_⟩
    intro u v hne
    simpa using weakFreeDiagonalForm_small A B C u v h.1 h.2.1 h.2.2 hne
  · refine ⟨2*A-1,cyclicPlane_negative L A B C (2*A-1) p q hL hA hB hC hp hq ?_⟩
    intro u v hne
    exact weakFreeDiagonalForm_large A B C u v h.1 hB hC h.2 hne

/-- A real Gram form from complex two-by-two spin columns cannot be strictly
negative along a linear image of all five real parameters. -/
theorem no_five_negative_gram (M : Matrix (Fin 6) (Fin 6) ℝ)
    (E : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ))
    (hn : ∀ t : Fin 5 → ℝ, t≠0 →
      (∑ i, ∑ j, E t i * E t j * M i j)<0)
    (η : ℂ) (z : Fin 6 → Spin) : M ≠ realGram η z := by
  intro hz
  subst M
  let f := (firstRowMap z).comp E
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra h
    have hdiff := sub_ne_zero.mpr h
    have hk : firstRowMap z (E (x-y))=0 := by
      change f (x-y)=0
      rw [map_sub,hxy,sub_self]
    have hg := gramValue_eq_zero_of_firstRow η z (E (x-y)) hk
    exact (ne_of_lt (hn (x-y) hdiff)) hg
  have hh := LinearMap.finrank_le_finrank_of_injective hf
  norm_num at hh


/-- The actual price profile on the cyclic six coordinates cannot agree
with the projected pencil of any two distinct spectral quartets. -/
theorem equal_singleton_prices_exclude_distinct_pencil (s A B C : ℝ)
    (p q : Fin 3 → ℝ) (hs : 0≤s) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hp : ∀ i, 0≤p i) (hq : ∀ i, 0≤q i)
    (hbudget : (A<1 ∧ B<1 ∧ C<1) ∨ (1≤A ∧ A*(B+C)<1))
    (a b : Quartet) (η : ℂ) (hd : quartetWeight a * quartetWeight b ≠ 0) :
    let L := 1+4*s
    let prices := equalSingletonPrices s ![L*A,L*B,L*C] p q
    ¬ ∀ i j : Fin 6, (vertexPencil (pricedCyclicGap prices)
        (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re =
      projectedPencil η (differenceProducts a b) (cyclicMatrixIndex i) (cyclicMatrixIndex j) := by
  let L := 1+4*s
  let prices := equalSingletonPrices s ![L*A,L*B,L*C] p q
  let M : Matrix (Fin 6) (Fin 6) ℝ := fun i j =>
    (vertexPencil (pricedCyclicGap prices) (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re
  let z : Fin 6 → Spin := fun i => spinColumn a b (cyclicMatrixIndex i)
  let φ : ℂ := η*6/(quartetWeight a*quartetWeight b)
  obtain ⟨l,hl⟩ := cyclic_five_negative L A B C p q (by dsimp [L];positivity)
    hA hB hC hp hq hbudget
  let E := cyclicPlaneMap l
  have hneg (t : Fin 5 → ℝ) (ht : t≠0) :
      (∑ i, ∑ j, E t i * E t j * M i j)<0 := by
    dsimp only [M]
    rw [pricedCyclicGap_value,equalSingletonPrices_form]
    exact mul_neg_of_pos_of_neg (by norm_num) (hl t ht)
  change ¬∀ i j : Fin 6, (vertexPencil (pricedCyclicGap prices)
    (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re =
    projectedPencil η (differenceProducts a b) (cyclicMatrixIndex i) (cyclicMatrixIndex j)
  intro he
  apply no_five_negative_gram M E hneg φ z
  ext i j
  change (vertexPencil (pricedCyclicGap prices) (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re = _
  rw [he i j,projectedPencil_eq_realGram a b η hd]
  rfl

end TruthMines.MarcusDeOliveiraOrderFour
