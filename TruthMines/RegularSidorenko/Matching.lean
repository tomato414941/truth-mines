module

public import TruthMines.RegularSidorenko.Basic
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Algebra.BigOperators.Field

/-!
For a random matching between two words, bound the average weight by
a polynomial times a sum of products of one-site tests. Only the frequency
table of the right word is needed. The bound is uniform over both words.
-/
@[expose] public section

open scoped Classical
open Equiv Finset Real
noncomputable section
namespace RegularSidorenko

private lemma fac_step (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : (n : ℝ) = x+1) :
    x ^ n * exp 1 ≤ (x+1) ^ n := by
  have hh : x * exp ((x+1)⁻¹) ≤ x+1 := by
    have h := add_one_le_exp (-(x+1)⁻¹)
    rw [exp_neg, ← one_div (exp _), le_div_iff₀ (exp_pos _)] at h
    have he : -(x+1)⁻¹ + 1 = x / (x+1) := by field_simp; ring
    rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul] at h
    exact h
  have h := pow_le_pow_left₀ (by positivity) hh n
  rwa [mul_pow, ← exp_nat_mul, hn, mul_inv_cancel₀ (by positivity)] at h

private lemma fac_upper (n m : ℕ) (hn : n ≤ m) :
    (n.factorial : ℝ) * exp n ≤ exp 1 * (m + 1 : ℝ) * (n : ℝ) ^ n := by
  suffices hh : 0 < n → (n.factorial : ℝ) * exp n ≤ exp 1 * n * (n : ℝ) ^ n by
    by_cases hz : n = 0
    · subst n
      simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, exp_zero, pow_zero, mul_one]
      exact one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num)) (by simp)
    exact (hh (by omega)).trans (by gcongr; exact (Nat.cast_le.mpr hn).trans (by linarith))
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    intro _
    by_cases h : n = 0
    · subst n; simp
    have hp : 0 < n := by omega
    have hs := fac_step n (by positivity) (n+1) (by simp)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, exp_add]
    calc
      _ = (n+1 : ℝ) * ((n.factorial : ℝ) * exp n) * exp 1 := by ring
      _ ≤ (n+1 : ℝ) * (exp 1 * n * (n : ℝ)^n) * exp 1 := by gcongr ?_ * _; exact mul_le_mul_of_nonneg_left (ih hp) (by positivity)
      _ = exp 1 * (n+1 : ℝ) * ((n : ℝ)^(n+1) * exp 1) := by ring
      _ ≤ _ := by gcongr

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I]

private def countAt (y : I → X) (x : X) := Fintype.card {i // y i = x}

omit [DecidableEq I] in
private lemma count_sum (y : I → X) : ∑ x, countAt y x = Fintype.card I := by
  simpa [countAt] using Fintype.sum_fiberwise y (fun _ => (1 : ℕ))

omit [DecidableEq I] in
private lemma count_prod (y : I → X) (w : X → ℝ) :
    ∏ i, w (y i) = ∏ x, w x ^ countAt y x := by
  rw [← Fintype.prod_fiberwise y (fun i => w (y i))]
  refine prod_congr rfl fun x _ => ?_
  rw [show (fun i : {i // y i = x} => w (y i)) = fun _ => w x by funext i; rw [i.property]]
  simp [countAt]

def cost (m a : ℕ) : ℝ := (exp 1 * (m+1 : ℝ))^a

private lemma ratio (y : I → X) :
    (∏ x, ((countAt y x).factorial : ℝ)) ≤
      cost (Fintype.card I) (Fintype.card X) * (Fintype.card (Perm I) : ℝ) *
      ∏ i, ((countAt y (y i) : ℝ) / Fintype.card I) := by
  let m := Fintype.card I
  have h := prod_le_prod₀ (s := univ) (fun x _ => by positivity)
    (fun x _ => fac_upper (countAt y x) m (Fintype.card_subtype_le _))
  rw [prod_mul_distrib, ← Real.exp_sum, ← Nat.cast_sum, count_sum, prod_mul_distrib,
    prod_const, card_univ] at h
  have hm := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
  rw [div_le_iff₀ (by positivity)] at hm
  have hpos : 0 < (m : ℝ)^m := by by_cases h0 : m = 0 <;> [simp [h0]; positivity]
  rw [Fintype.card_perm, prod_div_distrib, prod_const, card_univ, count_prod y (fun x => countAt y x),
    ← mul_div_assoc, le_div_iff₀ hpos]
  calc
    _ ≤ (∏ x, ((countAt y x).factorial : ℝ)) * (exp m * m.factorial) := by
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ((∏ x, ((countAt y x).factorial : ℝ)) * exp m) * m.factorial := by ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m.factorial))
      unfold cost m
      exact le_of_eq (by ring)

private lemma perm_le (y : I → X) (F : (I → X) → ℝ) (hf : ∀ z, 0 ≤ F z) :
    (∑ σ₀ : Perm I, F (y ∘ σ₀)) ≤
      (∏ x, ((countAt y x).factorial : ℝ)) * ∑ z, F z := by
  rw [← Fintype.sum_fiberwise (fun σ₀ : Perm I => y ∘ σ₀) (fun σ₀ => F (y ∘ σ₀)), mul_sum]
  refine sum_le_sum fun z _ => ?_
  let S := {σ₀ : Perm I // y ∘ σ₀ = z}
  change ∑ σ₀ : S, F (y ∘ σ₀.val) ≤ _
  rw [show (fun σ₀ : S => F (y ∘ σ₀.val)) = fun _ => F z by funext σ₀; rw [σ₀.property],
    sum_const, card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf _)
  unfold countAt
  rw [← Nat.cast_prod, ← DomMulAct.stabilizer_card y, Nat.cast_le]
  by_cases hs : Nonempty S
  · obtain ⟨σ⟩ := hs
    let j : S → {σ₀ : Perm I // y ∘ σ₀ = y} := fun σ₀ =>
      ⟨σ.val.symm.trans σ₀.val, by
        change (y ∘ σ₀.val) ∘ σ.val.symm = _
        rw [σ₀.property]; exact (congrArg (fun h => h ∘ σ.val.symm) σ.property.symm).trans (by ext i; simp)⟩
    refine Fintype.card_le_of_injective j fun a b hab => ?_
    apply Subtype.ext
    ext i
    simpa [j] using congrArg (fun p => p.val (σ.val i)) hab
  · simp [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hs)]

private lemma one_test {μ : X → ℝ} (hμ : ∀ z, 0 < μ z)
    {W : X → X → ℝ} (hw : ∀ x y, 0 ≤ W x y) {d : ℕ} (hd : 0 < d)
    (x y : I → X) (f : X → ℝ) (hf : ∀ z, 0 ≤ f z)
    (he : ∀ z, μ z * f z ^ d = (countAt y z : ℝ) / Fintype.card I) :
    (∑ σ₀ : Perm I, ∏ i, W (x i) (y (σ₀ i))) ≤
      cost (Fintype.card I) (Fintype.card X) * (Fintype.card (Perm I) : ℝ) *
      ∏ i, transfer μ W d f (x i) * f (y i) := by
  let a := fun z => μ z * f z ^ (d-1)
  have ha (z) : 0 ≤ a z := mul_nonneg (hμ z).le (pow_nonneg (hf _) _)
  have hap (i : I) : 0 < a (y i) := by
    have hc : 0 < countAt y (y i) :=
      Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
    have hI : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    have hff : 0 < f (y i) := by
      refine (hf _).lt_of_ne fun h => ?_
      have bad := he (y i)
      rw [← h, zero_pow hd.ne', mul_zero] at bad
      exact (by positivity : 0 < (countAt y (y i) : ℝ) / Fintype.card I).ne bad
    exact mul_pos (hμ _) (pow_pos hff _)
  have h := perm_le y (fun z => ∏ i, W (x i) (z i) * a (z i))
    (fun z => prod_nonneg fun _ _ => mul_nonneg (hw ..) (ha _))
  simp only [Function.comp_apply, prod_mul_distrib, Equiv.prod_comp _ (fun i => a (y i)),
    ← sum_mul] at h
  have ht : (∑ z : I → X, (∏ i, W (x i) (z i)) * ∏ i, a (z i)) =
      ∏ i, transfer μ W d f (x i) := by
    simp only [transfer]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    unfold a; ring
  rw [ht] at h
  apply le_of_mul_le_mul_right _ (prod_pos (s := univ) (fun i _ => hap i))
  refine h.trans ((mul_le_mul_of_nonneg_right (ratio y) (show 0 ≤ ∏ i, transfer μ W d f (x i)
    by rw [← ht]; exact sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hw ..)
        (prod_nonneg fun _ _ => ha _))).trans ?_)
  have ha' (i : I) : (countAt y (y i) : ℝ) / Fintype.card I = a (y i) * f (y i) := by
    rw [← he]; unfold a; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
  simp_rw [ha']
  simp only [prod_mul_distrib]
  exact le_of_eq (by ring)

lemma tr_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    {W : X → X → ℝ} (hw : ∀ x y, 0 ≤ W x y) (d : ℕ) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : X) : 0 ≤ transfer μ W d f x :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hμ _).le (hw ..)) (pow_nonneg (hf _) _)

abbrev Tables (I X : Type) [Fintype I] := X → Fin (Fintype.card I + 1)

theorem matching_bound (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (hprob : ∑ x, μ x = 1)
    {W : X → X → ℝ} (hw : ∀ x y, 0 ≤ W x y) {d : ℕ} (hd : 0 < d) :
    ∃ T : Tables I X → X → ℝ, (∀ a, T a ∈ unitSet μ d) ∧
    ∀ x y : I → X, (∑ σ : Perm I, ∏ i, W (x i) (y (σ i))) ≤
      cost (Fintype.card I) (Fintype.card X) * (Fintype.card (Perm I) : ℝ) *
      ∑ a, ∏ i, transfer μ W d (T a) (x i) * T a (y i) := by
  let val : Tables I X → X → ℝ := fun a z =>
    (((a z).val : ℝ) / Fintype.card I / μ z) ^ (d : ℝ)⁻¹
  let T : Tables I X → X → ℝ := fun a => if val a ∈ unitSet μ d then val a else 1
  have ht (a) : T a ∈ unitSet μ d := by
    unfold T
    split
    · assumption
    · exact ⟨fun _ => le_rfl.trans zero_le_one, by simpa using hprob⟩
  refine ⟨T, ht, ?_⟩
  intro x y
  let a : Tables I X := fun z => ⟨countAt y z, Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩
  have he (z) : μ z * val a z ^ d = (countAt y z : ℝ) / Fintype.card I := by
    dsimp [val,a]
    have := hμ z
    rw [Real.rpow_inv_natCast_pow (by positivity) hd.ne', mul_div_cancel₀ _ this.ne']
  have hv : val a ∈ unitSet μ d := by
    refine ⟨fun z => ?_, ?_⟩
    · unfold val; have := hμ z; positivity
    · simp_rw [he]
      rw [← sum_div, ← Nat.cast_sum, count_sum, div_self (by positivity)]
  have heq : T a = val a := by simp [T, hv]
  refine (one_test hμ hw hd x y (T a) (ht a).1 (by rwa [heq])).trans ?_
  refine mul_le_mul_of_nonneg_left (single_le_sum (f := fun b =>
    ∏ i, transfer μ W d (T b) (x i) * T b (y i)) ?_ (mem_univ a)) (by unfold cost; positivity)
  exact fun b _ => prod_nonneg fun i _ =>
    mul_nonneg (tr_nonneg hμ hw d (ht b).1 _) ((ht b).1 _)

end RegularSidorenko
