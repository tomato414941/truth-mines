module

public import TruthMines.RegularSidorenko.Uniform

/-!
Each block consists of copies of the given pattern together with m layers
of isolated vertices. g indexes groups and i indexes the d copies inside a
group. Channel (g,p,i) connects the p-th missing incidence on copy i and
the p-th isolated vertex in each layer to the corresponding ports in
another group. The arbitrary shifts are chosen for simplicity later.
-/

@[expose] public section

open Finset Equiv
open scoped Classical
noncomputable section
namespace RegularSidorenko

abbrev Batch (G P : Type) (d : ℕ) := (G × P) × Fin d
abbrev Core (G V X : Type) (d : ℕ) := G × Fin d → (V → X) × (V → X)
abbrev Layer (G P X : Type) := G × P → X × X
abbrev Block (G P V X : Type) (d m : ℕ) := Core G V X d × (Fin m → Layer G P X)
abbrev Shift (G P : Type) (d : ℕ) := P × Fin d → Perm G

variable {X G P V E : Type} [Fintype X] [Fintype G] [Fintype V] [Fintype E] [Fintype P]
  {d m : ℕ}

def shift (s : Shift G P d) : Perm (Batch G P d) where
  toFun b := ((s (b.1.2,b.2) b.1.1, b.1.2), b.2)
  invFun b := (((s (b.1.2,b.2)).symm b.1.1, b.1.2), b.2)
  left_inv b := by simp
  right_inv b := by simp

def port (p : P → V) (b : Batch G P d) (j : Option (Fin m))
    (a : Block G P V X d m) : X :=
  match j with
  | none => (a.1 (b.1.1, b.2)).1 (p b.1.2)
  | some k => (a.2 k b.1).1

def port' (s : Shift G P d) (q : P → V) (b : Batch G P d) (j : Option (Fin m))
    (a : Block G P V X d m) : X :=
  match j with
  | none => (a.1 ((shift s b).1.1, b.2)).2 (q b.1.2)
  | some k => (a.2 k (shift s b).1).2

def base (μ : X → ℝ) (W : X → X → ℝ) (l r : E → V) (a : Core G V X d) : ℝ :=
  ∏ j, part μ W l r (a j).1 (a j).2

def mass (μ : X → ℝ) (a : Layer G P X) : ℝ := ∏ t, μ (a t).1 * μ (a t).2

def weight (μ : X → ℝ) (W : X → X → ℝ) (l r : E → V) (a : Block G P V X d m) : ℝ :=
  base μ W l r a.1 * ∏ k, mass μ (a.2 k)

def coreTest (μ : X → ℝ) (W : X → X → ℝ) (s : Shift G P d)
    (l r : E → V) (p q : P → V) (f : Batch G P d → X → ℝ) : ℝ :=
  ∑ a : Core G V X d, base μ W l r a * ∏ b,
    transfer μ W d (f b) ((a (b.1.1,b.2)).1 (p b.1.2)) *
    f b ((a ((shift s b).1.1,b.2)).2 (q b.1.2))

def layerTest (μ : X → ℝ) (W : X → X → ℝ) (s : Shift G P d)
    (f : Batch G P d → X → ℝ) : ℝ :=
  ∑ a : Layer G P X, mass μ a * ∏ b, transfer μ W d (f b) (a b.1).1 * f b (a (shift s b).1).2

lemma block_test (μ : X → ℝ) (W : X → X → ℝ) (s : Shift G P d)
    (l r : E → V) (p q : P → V) (f : Batch G P d → X → ℝ) (m : ℕ) :
    test μ W d (weight (m := m) μ W l r) (port p) (port' s q) f =
    coreTest μ W s l r p q f * layerTest μ W s f ^ m := by
  let L : Layer G P X → ℝ := fun a => mass μ a *
    ∏ b, transfer μ W d (f b) (a b.1).1 * f b (a (shift s b).1).2
  have h : layerTest μ W s f ^ m = ∑ z : Fin m → Layer G P X, ∏ k, L (z k) := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) => L), prod_const, card_univ, Fintype.card_fin]; rfl
  rw [h, test, Fintype.sum_prod_type, coreTest, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.prod_option, port, port', weight, L]
  rw [prod_mul_distrib (f := fun b => transfer μ W d (f b) ((a (b.1.1,b.2)).1 (p b.1.2)) *
    f b ((a ((shift s b).1.1,b.2)).2 (q b.1.2))), prod_mul_distrib (f := fun k => mass μ (z k)),
    prod_comm (f := fun b k => transfer μ W d (f b) (z k b.1).1 * f b (z k (shift s b).1).2)]
  ac_rfl

lemma core_one (μ : X → ℝ) (W : X → X → ℝ) (hrow : ∀ x, ∑ y, μ y * W x y = 1)
    (s : Shift G P d) (l r : E → V) (p q : P → V) :
    coreTest μ W s l r p q 1 = density μ W l r ^ Fintype.card (G × Fin d) := by
  simp only [coreTest, transfer, Pi.one_apply, one_pow, mul_one, hrow, prod_const_one, base]
  rw [← Fintype.prod_sum (fun (_ : G × Fin d) (x : (V → X) × (V → X)) =>
    part μ W l r x.1 x.2), prod_const, card_univ]; rfl

def single (μ : X → ℝ) (W : X → X → ℝ) (s : Shift G P d)
    (f : Batch G P d → X → ℝ) (t : G × P) : ℝ :=
  ∑ z : X × X, (μ z.1 * μ z.2) * ∏ i : Fin d, transfer μ W d (f (t,i)) z.1 *
    f ((shift s).symm (t,i)) z.2

lemma layer_eq (μ : X → ℝ) (W : X → X → ℝ) (s : Shift G P d)
    (f : Batch G P d → X → ℝ) : layerTest μ W s f = ∏ t, single μ W s f t := by
  unfold layerTest single
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold mass
  rw [prod_mul_distrib (f := fun t => μ (a t).1 * μ (a t).2),
    ← Fintype.prod_prod_type (fun b : Batch G P d =>
      transfer μ W d (f b) (a b.1).1 * f ((shift s).symm b) (a b.1).2)]
  congr 1
  rw [prod_mul_distrib, prod_mul_distrib]
  congr 1
  conv_rhs => rw [← Equiv.prod_comp (shift s)]
  simp

variable {μ : X → ℝ} {W : X → X → ℝ}

lemma tr_one (hrow : ∀ x, ∑ y, μ y * W x y = 1) (d : ℕ) :
    transfer μ W d 1 = 1 := by ext x; simp [transfer, hrow]

omit [Fintype G] [Fintype P] in
lemma single_bound (hμ : ∀ x, 0 < μ x) (hrow : ∀ x, ∑ y, μ y * W x y = 1)
    (hw : ∀ x y, 0 ≤ W x y) (hd : 0 < d) (hc : strictHC μ W d) (s : Shift G P d)
    {f : Batch G P d → X → ℝ} (hf : ∀ b, f b ∈ unitSet μ d) (t : G × P) :
    0 ≤ single μ W s f t ∧ single μ W s f t ≤ 1 ∧
      (single μ W s f t = 1 → ∀ i, f (t,i) = 1) := by
  let v := fun i (z : X × X) =>
    transfer μ W d (f (t,i)) z.1 * f ((shift s).symm (t,i)) z.2
  have hn : ∀ i z, 0 ≤ v i z := fun i z =>
    mul_nonneg (tr_nonneg hμ hw d (hf _).1 _) ((hf _).1 _)
  have hp := product_test (fun z : X × X => mul_pos (hμ z.1) (hμ z.2)) hd v hn
  let H := fun i => ∑ x, μ x * transfer μ W d (f (t,i)) x ^ d
  have he (i) : (∑ z : X × X, μ z.1 * μ z.2 * v i z ^ d) = H i := by
    rw [Fintype.sum_prod_type, ← mul_one (H i), ← (hf ((shift s).symm (t,i))).2]
    unfold H
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    dsimp [v]
    rw [mul_pow]; ring
  simp_rw [he] at hp
  have hb (i) : H i ≤ 1 := by
    by_cases h : f (t,i) = 1
    · have h' := (hf (t,i)).2
      unfold H
      rw [h, tr_one hrow]; rw [h] at h'; exact h'.le
    exact (hc _ (hf _) h).le
  have hsum : (∑ _ : Fin d, (d : ℝ)⁻¹ * 1) = 1 := by simp [hd.ne']
  have hb' (i : Fin d) (_ : i ∈ univ) : (d : ℝ)⁻¹ * H i ≤ (d : ℝ)⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left (hb i) (by positivity)
  refine ⟨sum_nonneg (fun z _ => mul_nonneg (mul_pos (hμ _) (hμ _)).le
    (prod_nonneg fun i _ => hn i z)), hp.trans ((sum_le_sum hb').trans_eq hsum), ?_⟩
  intro heq i
  by_contra hne
  have hl : H i < 1 := hc _ (hf _) hne
  have hh := sum_lt_sum hb' ⟨i, mem_univ _, mul_lt_mul_of_pos_left hl (by positivity)⟩
  exact heq.not_lt (hp.trans_lt (hh.trans_eq hsum))

lemma layer_bound (hμ : ∀ x, 0 < μ x) (hrow : ∀ x, ∑ y, μ y * W x y = 1)
    (hw : ∀ x y, 0 ≤ W x y) (hd : 0 < d) (hc : strictHC μ W d) (s : Shift G P d)
    {f : Batch G P d → X → ℝ} (hf : ∀ b, f b ∈ unitSet μ d) :
    0 ≤ layerTest μ W s f ∧ layerTest μ W s f ≤ 1 ∧
      (layerTest μ W s f = 1 → f = 1) := by
  rw [layer_eq]
  have h := single_bound hμ hrow hw hd hc s hf
  have hh (u : Finset (G × P)) : ∏ t ∈ u, single μ W s f t ≤ 1 :=
    (prod_le_prod₀ (s := u) (fun t _ => (h t).1) (fun t _ => (h t).2.1)).trans_eq (by simp)
  refine ⟨prod_nonneg (fun t _ => (h t).1), hh _, ?_⟩
  intro heq
  funext ⟨t,i⟩
  apply (h t).2.2 _ i
  apply le_antisymm (h t).2.1
  rw [← heq, ← mul_prod_erase _ _ (mem_univ t)]
  exact mul_le_of_le_one_right (h t).1 (hh _)

omit [Fintype X] in
lemma base_nn (hμ : ∀ x, 0 < μ x) (hw : ∀ x y, 0 ≤ W x y) (l r : E → V)
    (a : Core G V X d) : 0 ≤ base μ W l r a :=
  prod_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => (mul_pos (hμ _) (hμ _)).le)
    (prod_nonneg fun _ _ => hw ..)

theorem weighted_completion [Nonempty G] (hd : 0 < d) (hμ : ∀ x, 0 < μ x)
    (hp : ∑ x, μ x = 1) (hw : ∀ x y, 0 ≤ W x y) (hrow : ∀ x, ∑ y, μ y * W x y = 1)
    (hc : strictHC μ W d) (s : Shift G P d) {l r : E → V} (p q : P → V)
    (hbad : density μ W l r < 1) :
    ∃ (m n : ℕ) (σ : Batch G P d → Perm (Fin n × Option (Fin m))),
      glued W (weight μ W l r) (port p) (port' s q) σ < 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  have ha : Continuous (coreTest μ W s l r p q) := by
    unfold coreTest transfer
    fun_prop
  have hf : Continuous (layerTest μ W s) := by
    unfold layerTest transfer
    fun_prop
  have hnn : 0 ≤ density μ W l r :=
    sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => (mul_pos (hμ _) (hμ _)).le)
      (prod_nonneg fun _ _ => hw ..)
  have hlo : coreTest μ W s l r p q 1 < 1 := by
    rw [core_one μ W hrow]
    exact pow_lt_one₀ hnn hbad Fintype.card_pos.ne'
  have hu : ∀ b : Batch G P d, (1 : Batch G P d → X → ℝ) b ∈ unitSet μ d :=
    fun _ => ⟨fun _ => zero_le_one, by simpa using hp⟩
  have hb {f : Batch G P d → X → ℝ} (h : ∀ b, f b ∈ unitSet μ d) := layer_bound hμ hrow hw hd hc s h
  obtain ⟨m, ρ, hρ, hlt, htest⟩ := amplify hμ hp hd ha hf
    (fun f hu => sum_nonneg fun a _ => mul_nonneg (base_nn hμ hw l r a)
      (prod_nonneg fun b _ => mul_nonneg (tr_nonneg hμ hw d (hu b).1 _) ((hu b).1 _)))
    (fun _ hu => (hb hu).1)
    (fun _ hu hn => (hb hu).2.1.lt_of_ne (mt (hb hu).2.2 hn)) hlo (hb hu).2.1
  refine ⟨m, gluing hμ hp hw hd (w := weight μ W l r) ?_ (port p) (port' s q) hρ hlt ?_⟩
  · exact fun a => mul_nonneg (base_nn hμ hw l r _) (prod_nonneg fun _ _ =>
      prod_nonneg fun _ _ => (mul_pos (hμ _) (hμ _)).le)
  intro f h
  rw [block_test]
  exact htest f h

end RegularSidorenko
