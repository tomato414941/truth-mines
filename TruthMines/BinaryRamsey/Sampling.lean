module

public import TruthMines.BinaryRamsey.Main

/-!
# Independent sampling with arbitrary weights
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset

open scoped Classical

variable {α : Type*} [Fintype α] (M : Matrix α α (ZMod 2)) (w : α → ℝ)

/-- Probability that the upper triangle of the matrix sampled at independent
labels is all ones. Positions are distinct. Labels may repeat. -/
noncomputable def blueProbability (k : ℕ) : ℝ :=
  ∑ f : Fin k → α, if ∀ i j, i < j → M (f i) (f j) = 1 then ∏ i, w (f i) else 0

private theorem total_weight (hw : ∑ x, w x = 1) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∑ f : ι → α, ∏ i, w (f i) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : ι => α) (fun _ x => w x)]
  simp [hw]

private theorem scaled_total (hw : ∑ x, w x = 1) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (u : ℝ) : (∑ f : ι → α, u * ∏ i, w (f i)) = u := by
  rw [← mul_sum, total_weight w hw, mul_one]

omit [Fintype α] in
private theorem restrict_prod {n : ℕ} (T : Finset (Fin n)) (f : Fin n → α) :
    (∏ i : T, w (f i)) * ∏ i : {i // i ∉ T}, w (f i) = ∏ i, w (f i) := by
  have hh := Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ T) (fun i => w (f i))
  convert hh using 3
  ext
  simp

private theorem subset_probability {n k : ℕ} (hw : ∑ x, w x = 1)
    (T : Finset (Fin n)) (hT : T.card = k) :
    (∑ f : Fin n → α, if ConstantAbove (M.submatrix f f) 1 T
      then ∏ i, w (f i) else 0) = blueProbability M w k := by
  let e := T.orderIsoOfFin hT
  let r := (Equiv.piEquivPiSubtypeProd (fun i => i ∈ T) (fun _ => α)).trans
    (Equiv.prodCongr (e.toEquiv.symm.arrowCongr (Equiv.refl α)) (Equiv.refl _))
  let g (z : (Fin k → α) × ({i // i ∉ T} → α)) : ℝ :=
    (if ∀ i j, i < j → M (z.1 i) (z.1 j) = 1 then ∏ i, w (z.1 i) else 0) *
      ∏ i, w (z.2 i)
  refine Eq.trans ?_ ((r.sum_comp g).trans ?_)
  · refine sum_congr rfl fun f _ => ?_
    have he : ConstantAbove (M.submatrix f f) 1 T ↔
        ∀ i j, i < j → M (f (e i)) (f (e j)) = 1 := by
      constructor
      · exact fun h i j hij => h _ (e i).property _ (e j).property (e.strictMono hij)
      · intro h i hi j hj hij
        obtain ⟨x,hx⟩ := e.surjective ⟨i,hi⟩
        obtain ⟨y,hy⟩ := e.surjective ⟨j,hj⟩
        have hxy : x < y := e.lt_iff_lt.mp (by rw [hx,hy]; exact hij)
        simpa only [hx,hy, Matrix.submatrix_apply] using h x y hxy
    change _ = (if ∀ i j, i < j → M (f (e i)) (f (e j)) = 1
      then ∏ i, w (f (e i)) else 0) * ∏ i : {i // i ∉ T}, w (f i)
    erw [he, e.toEquiv.prod_comp (fun i : T => w (f i)), ite_mul, zero_mul,
      restrict_prod w T f]
    split_ifs <;> rfl
  · rw [Fintype.sum_prod_type]
    unfold g blueProbability
    exact sum_congr rfl fun f _ => by
      dsimp only
      convert scaled_total w hw {i // i ∉ T}
        (if ∀ i j, i < j → M (f i) (f j) = 1 then ∏ i, w (f i) else 0) using 2

/-- Every fixed set of positions has the same law in increasing order. -/
theorem expected_cliques (hw : ∑ x, w x = 1) (n k : ℕ) :
    (∑ f : Fin n → α, (∏ i, w (f i)) *
      ((cliques (M.submatrix f f) 1 univ k).card : ℝ)) =
      (n.choose k : ℝ) * blueProbability M w k := by
  simp only [cliques, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  rw [sum_congr rfl (fun T hT => subset_probability M w hw T (mem_powersetCard.mp hT).2)]
  simp [card_powersetCard]

private theorem half_power (k R : ℕ) (hk : 0 < k) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ)^k ≤ 2 * (max 0 ((n : ℝ) - R))^k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let n := 2 * (k+1) * R + 1
  refine ⟨n, by unfold n; omega, ?_⟩
  have hn : 2 * (k+1 : ℝ) * R ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_succ _
  have h := power_loss (le_max_left (0 : ℝ) ((n : ℝ) - R))
    (max_le (by positivity : 0 ≤ (n : ℝ)) (sub_le_self _ (by positivity)))
    (by positivity : 0 ≤ (R : ℝ)) (sub_le_iff_le_add.mp (le_max_right _ _)) k
  have hp := mul_le_mul_of_nonneg_right hn (pow_nonneg (by positivity : 0 ≤ (n : ℝ)) k)
  change (n : ℝ)^(k+1) ≤ 2 * (max 0 ((n : ℝ) - R))^(k+1)
  rw [pow_succ (n : ℝ)] at h ⊢
  linarith

/-- The ordered binary pairing obstruction holds for every finite label
distribution. There is no population size restriction in this formulation. -/
theorem independent_pairing_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (s a : ℕ), 0 < s →
      ∀ (α : Type*) [Fintype α] (M : Matrix α α (ZMod 2)) (w : α → ℝ),
      (∀ i, M i i = 1) → M.rank < s → (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
      c ^ (a + 1) ≤ 2 ^ (s.choose 2 + s * a) * blueProbability M w (s + a) := by
  obtain ⟨c,hc,H⟩ := ordered_pairing_bound
  refine ⟨c/2, by positivity, ?_⟩
  intro s a hs α _ M w hd hr hw htot
  let k := s+a
  let b := s.choose 2 + s*a
  let R := (s+1)*(a+1)*2^s
  obtain ⟨n,hn,hhalf⟩ := half_power k R (by unfold k; omega)
  let x := max 0 ((n : ℝ) - R)
  have hpoint (f : Fin n → α) :
      c^(a+1) * x^k ≤ (k.factorial : ℝ) * 2^b *
        ((cliques (M.submatrix f f) 1 univ k).card : ℝ) := by
    simpa only [x,R,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      using H s a n hs (M.submatrix f f) (fun i => hd (f i))
        ((M.rank_submatrix_le f f).trans_lt hr)
  have hsum := sum_le_sum (s := univ) fun f _ =>
    mul_le_mul_of_nonneg_left (hpoint f) (show 0 ≤ ∏ i, w (f i) from prod_nonneg fun i _ => hw (f i))
  rw [← sum_mul, total_weight w htot, one_mul] at hsum
  simp_rw [mul_left_comm _ ((k.factorial : ℝ) * 2^b)] at hsum
  rw [← mul_sum, expected_cliques M w htot] at hsum
  have hchoose : (k.factorial : ℝ) * n.choose k ≤ (n : ℝ)^k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm.trans_le
      (Nat.descFactorial_le_pow n k)
  have hP : 0 ≤ blueProbability M w k := by
    unfold blueProbability
    exact sum_nonneg fun f _ => ite_nonneg (prod_nonneg fun i _ => hw (f i)) le_rfl
  have hc' : (c/2)^(a+1) * 2 ≤ c^(a+1) := by
    rw [pow_succ, pow_succ]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show c/2 ≤ c by linarith) a) hc.le
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ)^k by positivity)
  calc
    _ ≤ (c/2)^(a+1) * (2*x^k) := mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ ≤ c^(a+1) * x^k := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc' (by unfold x; positivity)
    _ ≤ _ := hsum
    _ = 2^b * blueProbability M w k * ((k.factorial : ℝ) * n.choose k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hchoose (by positivity)

end TruthMines.BinaryRamsey
