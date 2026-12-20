module

public import TruthMines.SumsetsOfSquares.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From square-grid nonexistence to polynomial sumset growth

Given an integer `M ≥ 2` such that no `M × M` grid of squares exists (`¬ IsSquareGrid M u v`),
this module bounds the `M`-th moment of additive representations `a + b = s` for any finite
set of squares `A ⊆ ℕ` by `(M² + M) |A|^M`, compares with the `M`-th power-mean lower bound
`|A|^(2M) / |A + A|^(M - 1)`, and combines the resulting large-`|A|` growth bound with the
elementary bound `|A + A| ≥ |A| + 1` for small `|A| ≥ 2` to establish `|A + A| ≥ |A|^(1 + c)`.
-/

@[expose] public section

open Finset Real
open scoped Pointwise Classical

namespace TruthMines.SumsetsOfSquares

/-- Elementary tangent-line inequality `M * t ≤ t ^ M + (M - 1)` for `t ≥ 0` and `M ≥ 1`. -/
private lemma mul_le_pow_add_pred :
    ∀ {M : ℕ}, 1 ≤ M → ∀ {t : ℝ}, 0 ≤ t → (M : ℝ) * t ≤ t ^ M + ((M : ℝ) - 1) := by
  intro M hM
  induction M with
  | zero => omega
  | succ m ih =>
    intro t ht
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hprev := ih hm1 ht
      have hprod : 0 ≤ (t ^ m - 1) * (t - 1) := by
        rcases le_or_gt t 1 with hle | hgt
        · have hpow : t ^ m ≤ 1 := pow_le_one₀ ht hle
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpow) (sub_nonpos.mpr hle)
        · have hpow : 1 ≤ t ^ m := one_le_pow₀ hgt.le
          exact mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hgt.le)
      have hexp : t ^ m + t ≤ t ^ (m + 1) + 1 := by
        have : 0 ≤ t ^ (m + 1) - t ^ m - t + 1 := by
          calc
            0 ≤ (t ^ m - 1) * (t - 1) := hprod
            _ = t ^ (m + 1) - t ^ m - t + 1 := by rw [pow_succ]; ring
        linarith
      push_cast
      linarith

/-- Discrete Hölder / power-mean inequality on a nonempty `Finset`:
`(∑ i ∈ s, f i) ^ M ≤ (#s)^(M - 1) * ∑ i ∈ s, (f i) ^ M` for `f i ≥ 0` and `M ≥ 1`. -/
private lemma pow_sum_le_card_pow_mul_sum_pow {α : Type*} (s : Finset α)
    {M : ℕ} (hM : 1 ≤ M) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ M ≤ s.card ^ (M - 1) * ∑ i ∈ s, f i ^ M := by
  by_cases hsum : ∑ i ∈ s, f i = 0
  · rw [hsum, zero_pow (by omega)]
    exact Nat.zero_le _
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hsum
    exact hsum rfl
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs_ne.card_pos
  have hS_pos : (0 : ℝ) < ∑ i ∈ s, (f i : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hsum
  let μ : ℝ := (∑ i ∈ s, (f i : ℝ)) / s.card
  have hμ_pos : 0 < μ := div_pos hS_pos hcard_pos
  have hstep : ∀ i ∈ s, (M : ℝ) * ((f i : ℝ) / μ) ≤ ((f i : ℝ) / μ) ^ M + ((M : ℝ) - 1) :=
    fun i _ => mul_le_pow_add_pred hM (div_nonneg (Nat.cast_nonneg _) hμ_pos.le)
  have hsum_ineq := sum_le_sum hstep
  have hlhs : ∑ i ∈ s, (M : ℝ) * ((f i : ℝ) / μ) = (M : ℝ) * s.card := by
    have hdiv : ∑ i ∈ s, (f i : ℝ) / μ = (∑ i ∈ s, (f i : ℝ)) / μ := by
      simp only [div_eq_mul_inv, ← sum_mul]
    rw [← mul_sum, hdiv]
    unfold μ
    field_simp [hcard_pos.ne', hS_pos.ne']
  have hrhs : ∑ i ∈ s, (((f i : ℝ) / μ) ^ M + ((M : ℝ) - 1)) =
      (∑ i ∈ s, (f i : ℝ) ^ M) / μ ^ M + s.card * ((M : ℝ) - 1) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    congr 1
    simp only [div_pow]
    simp only [div_eq_mul_inv, ← sum_mul]
  rw [hlhs, hrhs] at hsum_ineq
  have h1 : (s.card : ℝ) ≤ (∑ i ∈ s, (f i : ℝ) ^ M) / μ ^ M := by linarith
  have h2 : (s.card : ℝ) * μ ^ M ≤ ∑ i ∈ s, (f i : ℝ) ^ M :=
    (le_div_iff₀ (pow_pos hμ_pos M)).mp h1
  have h3 : (s.card : ℝ) * μ ^ M =
      (∑ i ∈ s, (f i : ℝ)) ^ M / (s.card : ℝ) ^ (M - 1) := by
    unfold μ
    rw [div_pow]
    have hpow_split : (s.card : ℝ) ^ M = (s.card : ℝ) * (s.card : ℝ) ^ (M - 1) := by
      cases M with
      | zero => omega
      | succ m => simp [pow_succ']
    rw [hpow_split]
    field_simp [hcard_pos.ne']
  rw [h3, div_le_iff₀ (pow_pos hcard_pos (M - 1))] at h2
  have h4 : (∑ i ∈ s, (f i : ℝ)) ^ M ≤ (s.card : ℝ) ^ (M - 1) * ∑ i ∈ s, (f i : ℝ) ^ M := by
    linarith [mul_comm (∑ i ∈ s, (f i : ℝ) ^ M) ((s.card : ℝ) ^ (M - 1))]
  exact_mod_cast h4

/-- Every finite set `A ⊆ ℕ` with `|A| ≥ 2` satisfies `|A + A| ≥ |A| + 1`. -/
private lemma card_add_self_ge_succ {A : Finset ℕ} (hA : 2 ≤ A.card) :
    A.card + 1 ≤ (A + A).card := by
  have hne : A.Nonempty := card_pos.mp (by omega)
  let m := A.min' hne
  let M_top := A.max' hne
  have hm_mem : m ∈ A := min'_mem A hne
  have hM_mem : M_top ∈ A := max'_mem A hne
  have hlt : m < M_top := by
    by_contra! hge
    have heq : m = M_top := le_antisymm (min'_le A M_top hM_mem) hge
    have hsub : A ⊆ {m} := fun x hx => mem_singleton.mpr
      (le_antisymm ((le_max' A x hx).trans heq.symm.le) (min'_le A x hx))
    have hcard1 : A.card ≤ 1 := (card_le_card hsub).trans (by simp)
    omega
  let leftShift := A.image (fun a => m + a)
  have hcard_shift : leftShift.card = A.card :=
    card_image_of_injective A (fun _ _ h => Nat.add_left_cancel h)
  have hsub_shift : leftShift ⊆ A + A := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    exact add_mem_add hm_mem ha
  have htop_mem : M_top + M_top ∈ A + A := add_mem_add hM_mem hM_mem
  have htop_notMem : M_top + M_top ∉ leftShift := by
    intro hmem
    obtain ⟨a, ha, heq⟩ := mem_image.mp hmem
    have ha_le : a ≤ M_top := le_max' A a ha
    omega
  have hins : insert (M_top + M_top) leftShift ⊆ A + A :=
    insert_subset_iff.mpr ⟨htop_mem, hsub_shift⟩
  calc
    A.card + 1 = leftShift.card + 1 := by rw [hcard_shift]
    _ = (insert (M_top + M_top) leftShift).card := (card_insert_of_notMem htop_notMem).symm
    _ ≤ (A + A).card := card_le_card hins

/-- Number of non-injective tuples `a : Fin M → A` is at most `M² * |A|^(M - 1)`. -/
private lemma card_noninjective_tuples {A : Finset ℕ} {M : ℕ} :
    ((Fintype.piFinset fun _ : Fin M => A).filter (fun a => ¬ Function.Injective a)).card ≤
      M * M * A.card ^ (M - 1) := by
  let pairs := (univ ×ˢ (univ : Finset (Fin M))).filter (fun p => p.1 ≠ p.2)
  let badFor (p : Fin M × Fin M) :=
    (Fintype.piFinset fun _ : Fin M => A).filter (fun a => a p.1 = a p.2)
  have hcov : (Fintype.piFinset fun _ : Fin M => A).filter (fun a => ¬ Function.Injective a) ⊆
      pairs.biUnion badFor := by
    intro a ha
    obtain ⟨ha_pi, hnot⟩ := mem_filter.mp ha
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot
    exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨by simp, hij_ne⟩,
      mem_filter.mpr ⟨ha_pi, hij_eq⟩⟩
  have hbad_bound : ∀ p ∈ pairs, (badFor p).card ≤ A.card ^ (M - 1) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2
    let rem : Finset (Fin M) := univ.erase p.2
    have hrem_card : rem.card = M - 1 := by simp [rem, card_erase_of_mem (mem_univ p.2)]
    let proj : (Fin M → ℕ) → ({k : Fin M // k ∈ rem} → ℕ) := fun a k => a k.1
    have hinj : Set.InjOn proj (badFor p : Set (Fin M → ℕ)) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁ p.1 = a₁ p.2 := (mem_filter.mp (mem_coe.mp ha₁)).2
      have h2 : a₂ p.1 = a₂ p.2 := (mem_filter.mp (mem_coe.mp ha₂)).2
      funext k
      by_cases hk : k = p.2
      · subst hk
        have hp1_mem : p.1 ∈ rem := mem_erase.mpr ⟨hne, mem_univ _⟩
        have := congrFun heq ⟨p.1, hp1_mem⟩
        dsimp [proj] at this
        rw [← h1, ← h2, this]
      · exact congrFun heq ⟨k, mem_erase.mpr ⟨hk, mem_univ _⟩⟩
    have himg : (badFor p).image proj ⊆
        Fintype.piFinset (fun _ : {k : Fin M // k ∈ rem} => A) := by
      intro g hg
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hg
      have ha_pi := (mem_filter.mp ha).1
      exact Fintype.mem_piFinset.mpr fun k => (Fintype.mem_piFinset.mp ha_pi) k.1
    calc
      (badFor p).card = ((badFor p).image proj).card := (card_image_of_injOn hinj).symm
      _ ≤ (Fintype.piFinset (fun _ : {k : Fin M // k ∈ rem} => A)).card := card_le_card himg
      _ = A.card ^ (M - 1) := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, hrem_card]
  calc
    ((Fintype.piFinset fun _ : Fin M => A).filter (fun a => ¬ Function.Injective a)).card
      ≤ (pairs.biUnion badFor).card := card_le_card hcov
    _ ≤ ∑ p ∈ pairs, (badFor p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, A.card ^ (M - 1) := sum_le_sum hbad_bound
    _ = pairs.card * A.card ^ (M - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ (M * M) * A.card ^ (M - 1) := by
      apply Nat.mul_le_mul_right
      calc
        pairs.card ≤ (univ ×ˢ (univ : Finset (Fin M))).card := card_filter_le _ _
        _ = M * M := by simp

/-- For an injective tuple `a : Fin M → ℕ` in a set of squares `A`, if no `M × M` grid of
squares exists, at most `M - 1` elements `b₀ ∈ A` satisfy `(a 0 + b₀) - a i ∈ A` and
`a i ≤ a 0 + b₀` for all `i : Fin M`. -/
private lemma card_valid_shifts_lt {A : Finset ℕ} (hsq : ∀ x ∈ A, IsSquare x)
    {M : ℕ} [NeZero M] (hno : ∀ u v : Fin M → ℕ, ¬ IsSquareGrid M u v)
    (a : Fin M → ℕ) (hinj : Function.Injective a) :
    (A.filter (fun b₀ => ∀ i : Fin M, a i ≤ a 0 + b₀ ∧ (a 0 + b₀) - a i ∈ A)).card ≤ M - 1 := by
  let valid := A.filter (fun b₀ => ∀ i : Fin M, a i ≤ a 0 + b₀ ∧ (a 0 + b₀) - a i ∈ A)
  by_contra! hgt
  have hgeM : M ≤ valid.card := by dsimp [valid]; omega
  obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := exists_subset_card_eq hgeM
  let imgA := univ.image a
  have himgA_ne : imgA.Nonempty := univ_nonempty.image a
  let amax := imgA.max' himgA_ne
  obtain ⟨imax, _, himax⟩ := mem_image.mp (max'_mem imgA himgA_ne)
  have ha_le (i : Fin M) : a i ≤ amax := le_max' imgA (a i) (mem_image_of_mem a (mem_univ i))
  let Uset := univ.image (fun i : Fin M => amax - a i)
  have hU_card : Uset.card = M := by
    rw [card_image_of_injective]
    · simp
    · intro i₁ i₂ heq
      dsimp at heq
      have h1 : a i₁ ≤ amax := ha_le i₁
      have h2 : a i₂ ≤ amax := ha_le i₂
      exact hinj (by omega)
  let Vset := B₀.image (fun b₀ => (a 0 + b₀) - amax)
  have hV_card : Vset.card = M := by
    rw [card_image_of_injOn, hB₀_card]
    intro b₁ hb₁ b₂ hb₂ heq
    have hv₁ := (mem_filter.mp (hB₀_sub (mem_coe.mp hb₁))).2 imax
    have hv₂ := (mem_filter.mp (hB₀_sub (mem_coe.mp hb₂))).2 imax
    rw [himax] at hv₁ hv₂
    dsimp [amax] at heq
    omega
  let uEmb := Uset.orderEmbOfFin hU_card
  let vEmb := Vset.orderEmbOfFin hV_card
  refine hno (fun p => uEmb p) (fun q => vEmb q) ⟨uEmb.strictMono, vEmb.strictMono, ?_⟩
  intro p q
  have hu_mem : uEmb p ∈ Uset := orderEmbOfFin_mem Uset hU_card p
  have hv_mem : vEmb q ∈ Vset := orderEmbOfFin_mem Vset hV_card q
  obtain ⟨i, _, hi_eq⟩ := mem_image.mp hu_mem
  obtain ⟨b₀, hb₀, hb₀_eq⟩ := mem_image.mp hv_mem
  have hb₀_val := (mem_filter.mp (hB₀_sub hb₀)).2
  have hle_max : amax ≤ a 0 + b₀ := by
    change imgA.max' himgA_ne ≤ a 0 + b₀
    rw [← himax]
    exact (hb₀_val imax).1
  have hle_i : a i ≤ amax := ha_le i
  have hsum_eq : uEmb p + vEmb q = (a 0 + b₀) - a i := by
    rw [← hi_eq, ← hb₀_eq]
    omega
  rw [hsum_eq]
  exact hsq _ (hb₀_val i).2

/-- Absence of `M × M` square grids implies Ben Green's Open Problem 60: there exists an
absolute constant `c > 0` such that `|A + A| ≥ |A|^(1 + c)` for every finite set of squares
`A ⊆ ℕ` with `|A| ≥ 2`. -/
theorem green_60_of_no_square_grid {M : ℕ} (hM : 2 ≤ M)
    (hno : ∀ u v : Fin M → ℕ, ¬ IsSquareGrid M u v) :
    ∃ c > (0 : ℝ), ∀ (A : Finset ℕ), (∀ a ∈ A, IsSquare a) → 2 ≤ A.card →
      ((A + A).card : ℝ) ≥ (A.card : ℝ) ^ (1 + c) := by
  let C : ℕ := M * M + M
  have hC_pos : 0 < C := by positivity
  let K₀ : ℕ := max 2 (C ^ 2)
  have hK₀_ge2 : 2 ≤ K₀ := le_max_left _ _
  have hK₀_gt1 : (1 : ℝ) < K₀ := by exact_mod_cast (show 1 < K₀ by omega)
  have hlogK₀_pos : 0 < log (K₀ : ℝ) := log_pos hK₀_gt1
  let c₁ : ℝ := 1 / (2 * ((M : ℝ) - 1))
  let c₂ : ℝ := log (1 + 1 / (K₀ : ℝ)) / log (K₀ : ℝ)
  have hc₁_pos : 0 < c₁ := by
    unfold c₁
    have : (1 : ℝ) ≤ (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    positivity
  have hc₂_pos : 0 < c₂ := by
    unfold c₂
    refine div_pos (log_pos ?_) hlogK₀_pos
    have : (0 : ℝ) < 1 / (K₀ : ℝ) := by positivity
    linarith
  let c : ℝ := min c₁ c₂
  refine ⟨c, lt_min hc₁_pos hc₂_pos, ?_⟩
  intro A hsq hA
  let K := A.card
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  by_cases hsmall : K ≤ K₀
  · -- Small regime `2 ≤ |A| ≤ K₀`: bridge via `|A + A| ≥ |A| + 1`.
    have hsucc := card_add_self_ge_succ hA
    have hc_le : c ≤ c₂ := min_le_right _ _
    have hlogK_nonneg : 0 ≤ log (K : ℝ) := log_nonneg hK_ge1
    have hlogK_le : log (K : ℝ) ≤ log (K₀ : ℝ) :=
      log_le_log hK_pos (by exact_mod_cast hsmall)
    have hexp_le : c * log (K : ℝ) ≤ log (1 + 1 / (K₀ : ℝ)) := by
      calc
        c * log (K : ℝ) ≤ c₂ * log (K : ℝ) :=
          mul_le_mul_of_nonneg_right hc_le hlogK_nonneg
        _ ≤ c₂ * log (K₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hlogK_le hc₂_pos.le
        _ = log (1 + 1 / (K₀ : ℝ)) := div_mul_cancel₀ _ hlogK₀_pos.ne'
    have hrpow_c : (K : ℝ) ^ c ≤ 1 + 1 / (K : ℝ) := by
      rw [rpow_def_of_pos hK_pos]
      calc
        exp (log (K : ℝ) * c) = exp (c * log (K : ℝ)) := by ring_nf
        _ ≤ exp (log (1 + 1 / (K₀ : ℝ))) := exp_le_exp.mpr hexp_le
        _ = 1 + 1 / (K₀ : ℝ) := exp_log (by positivity)
        _ ≤ 1 + 1 / (K : ℝ) := by gcongr
    calc
      (K : ℝ) ^ (1 + c) = (K : ℝ) * (K : ℝ) ^ c := by
        rw [rpow_add hK_pos, rpow_one]
      _ ≤ (K : ℝ) * (1 + 1 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_c hK_pos.le
      _ = (K : ℝ) + 1 := by field_simp [hK_pos.ne']
      _ = ((K + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((A + A).card : ℝ) := by exact_mod_cast hsucc
  · -- Large regime `|A| > K₀ ≥ C²`: bound the `M`-th representation moment.
    push Not at hsmall
    let S := A + A
    let rep (s : ℕ) := A.filter (fun b => ∃ a ∈ A, a + b = s)
    -- Step 1: `∑ s ∈ S, #(rep s) = K²`.
    have hsum_rep : ∑ s ∈ S, (rep s).card = K * K := by
      rw [← card_sigma]
      have hbij : (S.sigma rep).card = (A ×ˢ A).card := by
        refine card_bij (fun sb _ => (sb.1 - sb.2, sb.2)) ?_ ?_ ?_
        · intro sb hsb
          obtain ⟨hs, hb_rep⟩ := mem_sigma.mp hsb
          obtain ⟨hbA, a, haA, hab⟩ := mem_filter.mp hb_rep
          have hsub : sb.1 - sb.2 = a := by omega
          rw [hsub]
          exact mem_product.mpr ⟨haA, hbA⟩
        · intro sb₁ hsb₁ sb₂ hsb₂ heq
          obtain ⟨_, hb₁⟩ := mem_sigma.mp hsb₁
          obtain ⟨_, a₁, _, hab₁⟩ := mem_filter.mp hb₁
          obtain ⟨_, hb₂⟩ := mem_sigma.mp hsb₂
          obtain ⟨_, a₂, _, hab₂⟩ := mem_filter.mp hb₂
          have hfst := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          dsimp at hfst hsnd
          exact Sigma.ext (by omega) (heq_of_eq hsnd)
        · intro ab hab
          obtain ⟨haA, hbA⟩ := mem_product.mp hab
          refine ⟨⟨ab.1 + ab.2, ab.2⟩, mem_sigma.mpr ⟨add_mem_add haA hbA,
            mem_filter.mpr ⟨hbA, ab.1, haA, rfl⟩⟩, ?_⟩
          dsimp
          ext <;> simp
      rw [hbij, card_product]
    -- Step 2: `∑ s ∈ S, (#(rep s))^M ≤ (M² + M) * K^M`.
    have : NeZero M := ⟨by omega⟩
    have hmoment_le : ∑ s ∈ S, (rep s).card ^ M ≤ C * K ^ M := by
      let lhsSet := S.sigma (fun s => Fintype.piFinset (fun _ : Fin M => rep s))
      have hlhs_card : lhsSet.card = ∑ s ∈ S, (rep s).card ^ M := by
        rw [card_sigma]
        refine sum_congr rfl fun s _ => ?_
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      let allTuples := Fintype.piFinset (fun _ : Fin M => A)
      let target := allTuples.sigma (fun a =>
        A.filter (fun b₀ => ∀ i : Fin M, a i ≤ a 0 + b₀ ∧ (a 0 + b₀) - a i ∈ A))
      have hinj_map : lhsSet.card ≤ target.card := by
        refine card_le_card_of_injOn
          (fun sb => ⟨fun i => sb.1 - sb.2 i, sb.2 0⟩) ?_ ?_
        · intro sb hsb
          obtain ⟨hs, hb_pi⟩ := mem_sigma.mp hsb
          have hb_mem (i : Fin M) := mem_filter.mp (Fintype.mem_piFinset.mp hb_pi i)
          have ha_in (i : Fin M) : sb.1 - sb.2 i ∈ A ∧ (sb.1 - sb.2 i) + sb.2 i = sb.1 := by
            obtain ⟨_, a', ha'A, ha'eq⟩ := hb_mem i
            have : sb.1 - sb.2 i = a' := by omega
            exact ⟨this ▸ ha'A, by omega⟩
          refine mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun i => (ha_in i).1,
            mem_filter.mpr ⟨(hb_mem 0).1, fun i => ?_⟩⟩
          dsimp only
          have h0 := (ha_in 0).2
          have hi := (ha_in i).2
          refine ⟨by omega, ?_⟩
          have heq_bi : (sb.1 - sb.2 0 + sb.2 0) - (sb.1 - sb.2 i) = sb.2 i := by omega
          rw [heq_bi]
          exact (hb_mem i).1
        · intro sb₁ hsb₁ sb₂ hsb₂ heq
          obtain ⟨_, hb₁_pi⟩ := mem_sigma.mp hsb₁
          obtain ⟨_, hb₂_pi⟩ := mem_sigma.mp hsb₂
          have h1 (i : Fin M) : sb₁.2 i ≤ sb₁.1 := by
            obtain ⟨_, a', _, ha'⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hb₁_pi i)
            omega
          have h2 (i : Fin M) : sb₂.2 i ≤ sb₂.1 := by
            obtain ⟨_, a', _, ha'⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hb₂_pi i)
            omega
          have hfst : (fun i => sb₁.1 - sb₁.2 i) = (fun i => sb₂.1 - sb₂.2 i) :=
            congrArg Sigma.fst heq
          have hsnd : sb₁.2 0 = sb₂.2 0 := by
            have hpair : (sb₁.1 - sb₁.2 0, sb₁.2 0) = (sb₂.1 - sb₂.2 0, sb₂.2 0) :=
              congrArg (fun p : Σ _ : Fin M → ℕ, ℕ => (p.1 0, p.2)) heq
            exact congrArg Prod.snd hpair
          have hs_eq : sb₁.1 = sb₂.1 := by
            have h0 : sb₁.1 - sb₁.2 0 = sb₂.1 - sb₂.2 0 := congrFun hfst 0
            have := h1 0
            have := h2 0
            omega
          have hb_eq : sb₁.2 = sb₂.2 := by
            funext i
            have hi : sb₁.1 - sb₁.2 i = sb₂.1 - sb₂.2 i := congrFun hfst i
            have := h1 i
            have := h2 i
            omega
          exact Sigma.ext hs_eq (heq_of_eq hb_eq)
      -- Bound `target.card` by splitting `allTuples` into injective and non-injective `a`.
      have htarget_le : target.card ≤ C * K ^ M := by
        rw [card_sigma]
        let nonInj := allTuples.filter (fun a => ¬ Function.Injective a)
        let isInj := allTuples.filter (fun a => Function.Injective a)
        have hsplit : ∑ a ∈ allTuples,
            (A.filter (fun b₀ => ∀ i : Fin M, a i ≤ a 0 + b₀ ∧ (a 0 + b₀) - a i ∈ A)).card =
          (∑ a ∈ nonInj,
            (A.filter (fun b₀ => ∀ i : Fin M, a i ≤ a 0 + b₀ ∧ (a 0 + b₀) - a i ∈ A)).card) +
          (∑ a ∈ isInj,
            (A.filter (fun b₀ => ∀ i : Fin M, a i ≤ a 0 + b₀ ∧ (a 0 + b₀) - a i ∈ A)).card) := by
          symm
          exact sum_filter_not_add_sum_filter allTuples (fun a => Function.Injective a) _
        rw [hsplit]
        have hnonInj_sum : ∑ a ∈ nonInj,
            (A.filter (fun b₀ => ∀ i : Fin M, a i ≤ a 0 + b₀ ∧ (a 0 + b₀) - a i ∈ A)).card ≤
            (M * M) * K ^ M := by
          calc
            ∑ a ∈ nonInj,
                (A.filter (fun b₀ => ∀ i : Fin M, a i ≤ a 0 + b₀ ∧ (a 0 + b₀) - a i ∈ A)).card
              ≤ ∑ _a ∈ nonInj, K := sum_le_sum fun a _ => card_filter_le A _
            _ = nonInj.card * K := by rw [sum_const, smul_eq_mul]
            _ ≤ (M * M * K ^ (M - 1)) * K :=
              Nat.mul_le_mul_right K card_noninjective_tuples
            _ = (M * M) * K ^ M := by
              rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ M)]
        have hisInj_sum : ∑ a ∈ isInj,
            (A.filter (fun b₀ => ∀ i : Fin M, a i ≤ a 0 + b₀ ∧ (a 0 + b₀) - a i ∈ A)).card ≤
            M * K ^ M := by
          calc
            ∑ a ∈ isInj,
                (A.filter (fun b₀ => ∀ i : Fin M, a i ≤ a 0 + b₀ ∧ (a 0 + b₀) - a i ∈ A)).card
              ≤ ∑ _a ∈ isInj, M := sum_le_sum fun a ha =>
                (card_valid_shifts_lt hsq hno a (mem_filter.mp ha).2).trans (Nat.sub_le M 1)
            _ = isInj.card * M := by rw [sum_const, smul_eq_mul]
            _ ≤ allTuples.card * M := Nat.mul_le_mul_right M (card_filter_le _ _)
            _ = M * K ^ M := by
              rw [mul_comm, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
        calc
          _ ≤ (M * M) * K ^ M + M * K ^ M := add_le_add hnonInj_sum hisInj_sum
          _ = C * K ^ M := by unfold C; ring
      exact hlhs_card ▸ hinj_map.trans htarget_le
    -- Step 3: Combine Hölder with `hmoment_le` and `K > C²`.
    have hholder := pow_sum_le_card_pow_mul_sum_pow S (by omega : 1 ≤ M) (fun s => (rep s).card)
    rw [hsum_rep] at hholder
    have hcomb : K ^ (2 * M) ≤ S.card ^ (M - 1) * (C * K ^ M) := by
      calc
        K ^ (2 * M) = (K * K) ^ M := by rw [pow_mul, sq]
        _ ≤ S.card ^ (M - 1) * ∑ s ∈ S, (rep s).card ^ M := hholder
        _ ≤ S.card ^ (M - 1) * (C * K ^ M) := Nat.mul_le_mul_left _ hmoment_le
    have hK_pow_pos : 0 < K ^ M := pow_pos (by omega) M
    have hcomb2 : K ^ M ≤ S.card ^ (M - 1) * C := by
      apply Nat.le_of_mul_le_mul_right _ hK_pow_pos
      calc
        K ^ M * K ^ M = K ^ (2 * M) := by rw [← pow_add, two_mul]
        _ ≤ S.card ^ (M - 1) * (C * K ^ M) := hcomb
        _ = (S.card ^ (M - 1) * C) * K ^ M := by ring
    -- Since `K > K₀ ≥ C²`, `(C : ℝ) ≤ K^(1/2)`, so `S.card^(M - 1) ≥ K^(M - 1/2)`.
    have hC2_lt : (C : ℝ) ^ 2 ≤ (K : ℝ) := by
      have : C ^ 2 ≤ K := (le_max_right 2 (C ^ 2)).trans hsmall.le
      exact_mod_cast this
    have hS_pos : (0 : ℝ) < S.card := by
      have hsucc : A.card + 1 ≤ S.card := card_add_self_ge_succ hA
      exact_mod_cast (show 0 < S.card by omega)
    have hcomb_real : (K : ℝ) ^ M ≤ (S.card : ℝ) ^ (M - 1) * (C : ℝ) := by
      exact_mod_cast hcomb2
    have hC_rpow : (C : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : ((C : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤ (K : ℝ) ^ ((1 : ℝ) / 2) :=
        rpow_le_rpow (by positivity) hC2_lt (by norm_num)
      have h2 : ((C : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = (C : ℝ) := by
        rw [← rpow_natCast (C : ℝ) 2, ← rpow_mul (by positivity)]
        norm_num
      linarith
    have hS_pow_ge : (K : ℝ) ^ ((M : ℝ) - 1 / 2) ≤ (S.card : ℝ) ^ (M - 1) := by
      have hmul_c : (K : ℝ) ^ ((M : ℝ) - 1 / 2) * (C : ℝ) ≤
          (S.card : ℝ) ^ (M - 1) * (C : ℝ) := by
        calc
          (K : ℝ) ^ ((M : ℝ) - 1 / 2) * (C : ℝ)
            ≤ (K : ℝ) ^ ((M : ℝ) - 1 / 2) * (K : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hC_rpow (rpow_nonneg hK_pos.le _)
          _ = (K : ℝ) ^ (M : ℝ) := by
              rw [← rpow_add hK_pos]
              ring_nf
          _ = (K : ℝ) ^ M := rpow_natCast (K : ℝ) M
          _ ≤ (S.card : ℝ) ^ (M - 1) * (C : ℝ) := hcomb_real
      exact le_of_mul_le_mul_right hmul_c (by exact_mod_cast hC_pos)
    have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < M - 1 by omega)
    have hM1_eq : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    have hexp_eq : ((M : ℝ) - 1 / 2) * (((M - 1 : ℕ) : ℝ))⁻¹ = 1 + c₁ := by
      rw [hM1_eq]
      unfold c₁
      have hne : (M : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ M := by exact_mod_cast hM
        linarith
      field_simp [hne]
      ring
    have hS_ge_c1 : (K : ℝ) ^ (1 + c₁) ≤ (S.card : ℝ) := by
      have hr := rpow_le_rpow (rpow_nonneg hK_pos.le _) hS_pow_ge
        (inv_nonneg.mpr hM1_pos.le)
      rw [← rpow_mul hK_pos.le, hexp_eq, ← rpow_natCast (S.card : ℝ) (M - 1),
        ← rpow_mul hS_pos.le, mul_inv_cancel₀ hM1_pos.ne', rpow_one] at hr
      exact hr
    exact (rpow_le_rpow_of_exponent_le hK_ge1 (add_le_add_right (min_le_left _ _) 1)).trans
      hS_ge_c1

end TruthMines.SumsetsOfSquares

end
