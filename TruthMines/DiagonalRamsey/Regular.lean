module

public import TruthMines.DiagonalRamsey.Return

/-!
# Extracting an induced subgraph with two minimum degrees

Choose the denser colour, then maximize its density with a small
logarithmic size penalty. Removing a vertex tests the lower tail of
the degrees. An average then controls the upper tail. All losses
are fixed additive constants in the log of the order.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology


variable {ι : Type} {G : SimpleGraph ι} {S T X : Finset ι}

private def density (G : SimpleGraph ι) (S : Finset ι) := edges G S / (S.card : ℝ) ^ 2

private theorem density_eq (hS : 0 < (S.card : ℝ)) :
    density G S * (S.card : ℝ) ^ 2 = edges G S := div_mul_cancel₀ _ (by positivity)

private theorem density_le (G : SimpleGraph ι) (hS : 0 < (S.card : ℝ)) : density G S ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (S.card : ℝ) ^ 2)).mpr
  have hh : 0 ≤ edges Gᶜ S := by rw [edges_eq]; positivity
  linarith only [hh, hS, edges_add G S]

/-- A logarithmic penalty for passing to a small subset. -/
private def objective (G : SimpleGraph ι) (S : Finset ι) :=
  1e14 * density G S + log S.card

private theorem remove_one {n d d' v : ℝ} (hn : 1e14 ≤ n) (hd : d ≤ 1)
    (he : d * n ^ 2 = d' * (n - 1) ^ 2 + 2 * v)
    (hp : 1e14 * d' + log (n - 1) ≤ 1e14 * d + log n) :
    (d - 1e-14) * n ≤ v := by
  have hn' : 0 < n - 1 := by linarith
  have hn₀ : 0 < n := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hn₀ hn')
  rw [log_div hn₀.ne' hn'.ne'] at hl
  have hz : 1e14 * (d' - d) * (n - 1) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right
      (show 1e14 * (d' - d) ≤ n / (n - 1) - 1 by linarith) hn'.le
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne'] at hh
    linarith
  linarith only [he, hn, hd, mul_le_mul_of_nonneg_right hz hn'.le]

variable [DecidableEq ι]

private theorem optimal_degrees (hS : 1e14 ≤ (S.card : ℝ))
    (hmax : ∀ T ⊆ S, T.Nonempty → objective G T ≤ objective G S) :
    Degrees G S S (density G S - 1e-14) := by
  intro i hi
  have h₀ : 0 < (S.card : ℝ) := by linarith
  have hc : ((S.erase i).card : ℝ) = S.card - 1 := by
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩), Nat.cast_one]
  have hp : 0 < ((S.erase i).card : ℝ) := by linarith
  have hl := hmax _ (erase_subset i S) (card_pos.mp (by exact_mod_cast hp))
  have he := edges_insert G (notMem_erase i S)
  rw [insert_erase hi, sum_link] at he
  have hn : nb G (S.erase i) i = nb G S i := by
    ext j
    by_cases h : j = i
    · simp [h]
    simp [h]
  rw [hn] at he
  unfold objective at hl
  rw [hc] at hl
  refine remove_one hS (density_le G h₀) ?_ hl
  rw [← hc, density_eq h₀, density_eq hp, he]

private theorem retain_degree {i : ι} (ht : T ⊆ S) :
    ((nb G S i).card : ℝ) ≤ (nb G T i).card + ((S.card : ℝ) - T.card) := by
  have hs : nb G S i ⊆ nb G T i ∪ (S \ T) := by
    intro j hj
    obtain ⟨hj,ha⟩ := mem_nb.mp hj
    by_cases h : j ∈ T
    · exact mem_union_left _ (mem_nb.mpr ⟨h,ha⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_sdiff_of_subset ht] at hc
  have := Nat.cast_le (α := ℝ) |>.mpr hc
  rwa [Nat.cast_add, Nat.cast_sub (card_le_card ht)] at this

private theorem prune (hS : 1e14 ≤ (S.card : ℝ)) (hd : 0.499999 ≤ density G S)
    (hdeg : Degrees G S S (density G S - 1e-14)) :
    ∃ T ⊆ S, (S.card : ℝ) ≤ 2 * T.card ∧
      ∃ x y : ℝ, 0.999994 ≤ x + y ∧ 0.499996 ≤ x ∧ 0 ≤ y ∧ Degrees G T T x ∧ Degrees Gᶜ T T y := by
  let d := density G S
  let T := S.filter fun i ↦ ((nb G S i).card : ℝ) ≤ (d + 1e-6) * S.card
  have ht : T ⊆ S := filter_subset _ _
  have hs : 0 < (S.card : ℝ) := by linarith
  have hlo : (∑ _ ∈ T, (d - 1e-14) * (S.card : ℝ)) ≤
      ∑ i ∈ T, ((nb G S i).card : ℝ) := sum_le_sum fun i hi ↦ hdeg i (ht hi)
  have hhi : (∑ _ ∈ S \ T, (d + 1e-6) * (S.card : ℝ)) ≤
      ∑ i ∈ S \ T, ((nb G S i).card : ℝ) := by
    refine sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact (lt_of_not_ge fun h ↦ hn (mem_filter.mpr ⟨hi,h⟩)).le
  have hh := add_le_add hhi hlo
  rw [sum_sdiff ht, ← edges_eq, ← density_eq hs, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht)] at hh
  change _ ≤ d * _ at hh
  have hc : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card ht
  have hl : (S.card : ℝ) - T.card ≤ 1e-8 * S.card := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [hh, mul_le_mul_of_nonneg_right hc hs.le]
  change 0.499999 ≤ d at hd
  refine ⟨T,ht,by linarith,d - 1e-6,max 0 (1 - d - 3e-6),
    by linarith [le_max_right (0 : ℝ) (1 - d - 3e-6)],by linarith,le_max_left ..,?_,?_⟩
  · intro i hi
    have hh := hdeg i (ht hi)
    change (d - _) * _ ≤ _ at hh
    have hx : 0 ≤ d - 1e-6 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hc hx, hh, retain_degree (G := G) (i := i) ht, hl, hs]
  intro i hi
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _), zero_mul]
  refine max_le (by positivity) ?_
  rcases le_total (1 - d - 3e-6) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  have hh : ((nb G S i).card : ℝ) ≤ (d + 1e-6) * S.card := (mem_filter.mp hi).2
  linarith only [mul_le_mul_of_nonneg_left hc h, hh, degree_pair G (ht hi),
    retain_degree (G := Gᶜ) (i := i) ht, hl, hS]

/-- Passing to the maximizing subset and then pruning costs a constant
factor. We use a large fixed cutoff to avoid small-set exceptions. -/
theorem regular_subset (hX : exp 2e14 < (X.card : ℝ))
    (hG : edges Gᶜ X ≤ edges G X) :
    ∃ T ⊆ X, (X.card : ℝ) ≤ exp 2e14 * T.card ∧
      ∃ x y : ℝ, 0.999994 ≤ x + y ∧ 0.499996 ≤ x ∧ 0 ≤ y ∧ Degrees G T T x ∧ Degrees Gᶜ T T y := by
  have h₀ := (exp_pos _).trans hX
  have hX' : 1e14 < (X.card : ℝ) := by linarith [add_one_le_exp (2e14 : ℝ)]
  have hd : 0.499999 ≤ density G X := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (X.card : ℝ) ^ 2)
    rw [density_eq h₀]
    linarith only [hG, edges_add G X, mul_le_mul_of_nonneg_right hX'.le h₀.le]
  let F := X.powerset.filter Finset.Nonempty
  have hmem : X ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, card_pos.mp (by exact_mod_cast h₀)⟩
  obtain ⟨S,hS,hm⟩ := F.exists_max_image (objective G) ⟨X,hmem⟩
  obtain ⟨hs,hne⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hs
  have hs₀ : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hle : (S.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card hsub
  have hp := hm X hmem
  unfold objective at hp
  have hd' : 0.499999 ≤ density G S := by linarith [log_le_log hs₀ hle]
  have hc : log X.card ≤ 1e14 + log S.card := by linarith [density_le G hs₀]
  have hs' : 1e14 ≤ (S.card : ℝ) := by
    linarith only [hc, (lt_log_iff_exp_lt h₀).mpr hX, log_le_sub_one_of_pos hs₀]
  have hdeg := optimal_degrees (G := G) hs' fun T ht h ↦
    hm T (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hsub),h⟩)
  obtain ⟨T,ht,hl,hr⟩ := prune hs' hd' hdeg
  refine ⟨T,ht.trans hsub,?_,hr⟩
  have h₁ := exp_le_exp.mpr hc
  rw [exp_log h₀, exp_add, exp_log hs₀] at h₁
  rw [show (2e14 : ℝ) = 1e14 + 1e14 by norm_num, exp_add, mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1e14 : ℝ)])
      (Nat.cast_nonneg _))) (exp_pos _).le)


/-- The ceiling on approximately regular hosts implies the usual
exponential upper bound, including the integer rounding. -/
theorem finish {Γ : Set (ℝ × ℝ)} {R B : ℝ} (h : ClosedFamily Γ)
    (hc : Ceiling Γ R 0.999994 0.499996 0) (hu : 0 ≤ R) (hB : 0 < B) (hr : R < log B) :
    EventualUpper B := by
  obtain ⟨C,hC,hfit,hC'⟩ := ((eventually_ge_atTop (0 : ℝ)).and (h.uniform.and hc)).exists
  have hgap := sub_pos.mpr hr
  obtain ⟨K,hK⟩ := exists_nat_gt ((C + 2e14 + log 2) / (log B - R))
  refine ⟨K, ?_⟩
  intro k n hk hn G
  by_contra! he
  have h₁ : Avoid G univ k := fun S _ ↦ (he S).1
  have h₂ : Avoid Gᶜ univ k := fun S _ ↦ (he S).2
  have bound (F : SimpleGraph (Fin n)) (ha : Avoid F univ k) (hb : Avoid Fᶜ univ k)
      (hd : edges Fᶜ univ ≤ edges F univ) : (n : ℝ) ≤ exp (R * k + C + 2e14) := by
    rcases le_or_gt (n : ℝ) (exp 2e14) with hh | hh
    · exact hh.trans (exp_le_exp.mpr (le_add_of_nonneg_left (by positivity)))
    obtain ⟨T,ht,ht',x,y,hs,hx,hy,hx',hy'⟩ := regular_subset (by simpa using hh) hd
    have hl := hC' F T k (hfit F) (ha.mono ht) (hb.mono ht) x y hs hx hy hx' hy'
    rw [add_comm, exp_add]
    simpa using ht'.trans (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
  have ht' : (n : ℝ) ≤ exp (R * k + C + 2e14) := by
    rcases le_total (edges Gᶜ univ) (edges G univ) with hd | hd
    · exact bound G h₁ h₂ hd
    exact bound Gᶜ h₂ (by simpa) (by simpa)
  have hu' : 1 ≤ exp (R * k + C + 2e14) := Real.one_le_exp_iff.mpr (by positivity)
  have hk' : (C + 2e14 + log 2) / (log B - R) < (k : ℝ) := hK.trans_le (by exact_mod_cast hk)
  have hpow : 2 * exp (R * k + C + 2e14) ≤ B ^ k := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_add, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hB, exp_le_exp]
    linarith only [(div_lt_iff₀ hgap).mp hk']
  linarith


end TruthMines.DiagonalRamsey.Twin
