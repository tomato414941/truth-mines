module

public import TruthMines.RegularSidorenko.Matching
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
Glue independent copies of one weighted block by a permutation for each
class of ports. The number of types grows polynomially in the number of copies.
-/
@[expose] public section

open scoped Classical
open Equiv Finset Filter
noncomputable section
namespace RegularSidorenko

variable {X A B S I : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype S] [Fintype I]

def test (μ : X → ℝ) (W : X → X → ℝ) (d : ℕ) (w : A → ℝ) (l r : B → S → A → X)
    (f : B → X → ℝ) : ℝ :=
  ∑ a, w a * ∏ b, ∏ s, transfer μ W d (f b) (l b s a) * f b (r b s a)

def glued [DecidableEq I] (W : X → X → ℝ) (w : A → ℝ) (l r : B → S → A → X)
    (σ : B → Perm (I × S)) : ℝ :=
  ∑ z : I → A, (∏ i, w (z i)) * ∏ b, ∏ j : I × S,
    W (l b j.2 (z j.1)) (r b (σ b j).2 (z (σ b j).1))

set_option maxHeartbeats 250000 in
private theorem sum_bound [DecidableEq I] [Nonempty I] [Nonempty S] {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    (hprob : ∑ x, μ x = 1) {W : X → X → ℝ} (hw : ∀ x y, 0 ≤ W x y) {d : ℕ} (hd : 0 < d)
    {w : A → ℝ} (hw' : ∀ a, 0 ≤ w a) (l r : B → S → A → X)
    {ρ : ℝ} (hr : ∀ f, (∀ b, f b ∈ unitSet μ d) → test μ W d w l r f ≤ ρ) :
    (∑ σ : B → Perm (I × S), glued W w l r σ) ≤
    (cost (Fintype.card (I × S)) (Fintype.card X) *
      (Fintype.card (Perm (I × S)) : ℝ)) ^ Fintype.card B *
    ((Fintype.card (B → Tables (I × S) X) : ℝ) * ρ ^ Fintype.card I) := by
  obtain ⟨T, ht, hm⟩ := matching_bound (I × S) hμ hprob hw hd
  let L := fun (z : I → A) b (i : I × S) => l b i.2 (z i.1)
  let R := fun (z : I → A) b (i : I × S) => r b i.2 (z i.1)
  let C := cost (Fintype.card (I × S)) (Fintype.card X) *
    (Fintype.card (Perm (I × S)) : ℝ)
  let v := fun (f : B → Tables (I × S) X) a => w a *
    ∏ b, ∏ s, transfer μ W d (T (f b)) (l b s a) * T (f b) (r b s a)
  have hv (f a) : 0 ≤ v f a :=
    mul_nonneg (hw' a) (prod_nonneg fun b _ => prod_nonneg fun _ _ =>
      mul_nonneg (tr_nonneg hμ hw d (ht _).1 _) ((ht (f b)).1 _))
  have hz (z : I → A) :
      (∑ σ : B → Perm (I × S), (∏ i, w (z i)) * ∏ b,
        ∏ j, W (L z b j) (R z b (σ b j))) ≤
      C ^ Fintype.card B * ∑ f, ∏ i, v f (z i) := by
    rw [← mul_sum, ← Fintype.prod_sum (fun b (p : Perm (I × S)) =>
      ∏ j, W (L z b j) (R z b (p j)))]
    have h := prod_le_prod₀ (s := univ) (f := fun b => ∑ p : Perm (I × S), ∏ j, W (L z b j) (R z b (p j)))
      (fun b _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw ..)
      (fun b _ => hm (L z b) (R z b))
    refine (mul_le_mul_of_nonneg_left h (prod_nonneg (s := univ) (fun i _ => hw' (z i)))).trans ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.prod_sum, mul_left_comm, mul_sum]
    refine le_of_eq (congrArg (C ^ Fintype.card B * ·) (sum_congr rfl fun f _ => ?_))
    dsimp [v,L,R]
    rw [prod_mul_distrib (f := fun i => w (z i))]
    simp_rw [Fintype.prod_prod_type]
    rw [prod_comm (s := univ) (t := univ) (f := fun b i =>
      ∏ s, transfer μ W d (T (f b)) (l b s (z i)) * T (f b) (r b s (z i)))]
  unfold glued
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun z _ => hz z)).trans ?_
  rw [← mul_sum, sum_comm]
  have hC : 0 ≤ C := by unfold C cost; positivity
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
  rw [← card_univ (α := B → Tables (I × S) X), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun f _ => ?_
  rw [← Fintype.prod_sum (fun (_ : I) (a : A) => v f a), prod_const, card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun a _ => hv f a) (hr (T ∘ f) fun _ => ht _) _

private lemma small_bound (b s a : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    ∃ n : ℕ, 0 < n ∧ cost (n*s) a ^ b * (((n*s : ℕ) + 1 : ℝ) ^ a) ^ b * ρ ^ n < 1 := by
  let k := a * b
  let K := (Real.exp 1) ^ k * ((s : ℝ) + 1) ^ (k + k)
  have he := (tendsto_pow_const_mul_const_pow_of_lt_one (k+k) hρ hr).const_mul K
  rw [mul_zero] at he
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and
    (he.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  refine ⟨n, hn, lt_of_le_of_lt ?_ h⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold cost
  push_cast
  change _ ≤ K * ((n : ℝ) ^ (k+k) * ρ ^ n)
  rw [← pow_mul, ← pow_mul, mul_pow, mul_assoc ((Real.exp 1)^_), ← pow_add,
    mul_assoc, mul_assoc]
  unfold k
  rw [← mul_assoc (((s : ℝ)+1)^_), ← mul_pow]
  gcongr; nlinarith

theorem gluing [Nonempty S] {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    (hprob : ∑ x, μ x = 1) {W : X → X → ℝ} (hw : ∀ x y, 0 ≤ W x y) {d : ℕ} (hd : 0 < d)
    {w : A → ℝ} (hw' : ∀ a, 0 ≤ w a) (l r : B → S → A → X)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hr' : ρ < 1)
    (hr : ∀ f, (∀ b, f b ∈ unitSet μ d) → test μ W d w l r f ≤ ρ) :
    ∃ (n : ℕ) (σ : B → Perm (Fin n × S)), glued W w l r σ < 1 := by
  obtain ⟨n, hn, hn'⟩ := small_bound (Fintype.card B) (Fintype.card S) (Fintype.card X) hρ hr'
  let : NeZero n := ⟨hn.ne'⟩

  have h := sum_bound (I := Fin n) hμ hprob hw hd hw' l r hr
  by_contra! hcon
  have hg := sum_le_sum (s := univ) (fun σ _ => hcon n σ)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at hg
  have bad := hg.trans h
  simp only [Tables, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod (α := Fin n),
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, mul_pow] at bad
  push_cast at hn'
  have hp : 0 < (Fintype.card (Perm (Fin n × S)) : ℝ) ^ Fintype.card B := by positivity
  apply hn'.not_ge
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  refine bad.trans_eq ?_
  push_cast; ac_rfl

end RegularSidorenko
