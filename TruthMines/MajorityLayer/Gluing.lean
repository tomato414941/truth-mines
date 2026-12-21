module

public import TruthMines.MajorityLayer.PhasePrice
public import TruthMines.MajorityLayer.Rectangle

/-!
# Gluing and removal of unequal-control entries

This argument only needs injectivity at fixed control and a bound on the
number of left index pairs at unequal controls. In particular, no condition
is imposed on the nonzero weights or on which graph entries are missing.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype

variable {K A B C D E I : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype E] [Fintype I] {T : Triangle K} {R : Rectangle K}

theorem rectangle_sum (laws : PlanarLaws T R) (g : I → A → B → D → E → K) (b : ℝ)
    (h : ∀ i, R (g i) ≤ b) : R (∑ i, g i) ≤ (card I : ℝ) * b := by
  refine (laws.sum_le g).trans ?_
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_card_nsmul Finset.univ (fun i => R (g i)) b (fun i _ => h i))

omit [Fintype A] [Fintype B] in
private theorem glue_sum (g : I → A → B → C → K) :
    glue (∑ i, g i) (∑ i, g i) =
      ∑ i : I × I, glue (g i.1) (g i.2) := by
  funext a b d e
  simp only [Finset.sum_apply, glue, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem pair_cost (laws : PlanarLaws T R) (x y : A → B → C → K)
    {b : ℝ} (hb : 0 ≤ b) (hx : T x ^ 2 ≤ b ^ 322) (hy : T y ^ 2 ≤ b ^ 322) :
    R (glue x y) ≤ b := by
  apply le_of_pow_le_pow_left₀ (by decide : 322 ≠ 0) hb
  refine (laws.glue_le x y).trans ?_
  rcases le_total (T x) (T y) with h | h
  · rw [pow_two] at hy
    exact (mul_le_mul_of_nonneg_right h (laws.triangle_nonneg y)).trans hy
  · rw [pow_two] at hx
    exact (mul_le_mul_of_nonneg_left h (laws.triangle_nonneg x)).trans hx

theorem glued_phases [NeZero (2 : K)] [AddCommGroup A] [Module Bit A]
    [AddCommGroup B] [Module Bit B] [AddCommGroup C] [Module Bit C]
    (laws : PlanarLaws T R) {f : A → B → C → K} {s : ℕ}
    (hf : PhaseSum s (fun u : A × B × C => f u.1 u.2.1 u.2.2))
    {b : ℝ} (hb : 0 ≤ b) (hsize : ((card A : ℝ) * card B) ^ 289 * card C ≤ b ^ 322) :
    R (glue f f) ≤ (s : ℝ) ^ 2 * b := by
  obtain ⟨u,hu,he⟩ := hf
  let g (i : Fin s) (a : A) (y : B) (c : C) := u i (a,y,c)
  have h (i : Fin s) : T (g i) ^ 2 ≤ b ^ 322 := (phase_price laws (hu i)).trans hsize
  have e : f = ∑ i, g i := by
    funext a y c
    simp only [Finset.sum_apply]
    exact he (a,y,c)
  rw [e, glue_sum]
  have hh := rectangle_sum laws (fun i : Fin s × Fin s => glue (g i.1) (g i.2)) b
    (fun i => pair_cost laws _ _ hb (h i.1) (h i.2))
  simpa only [card_prod, card_fin, Nat.cast_mul, pow_two] using hh

variable {H X : Type} [Fintype H] [Fintype X]

/-- A graph over two data registers and a control. Its right-hand labels
determine the two data registers when the control is known. -/
def FiberInjective (p : H × X → B → C) : Prop :=
  ∀ a b d e, a.1 = d.1 → p a b = p d e → a = d ∧ b = e

/-- Support on a graph, with any subset of its entries allowed. -/
def Supported (p : H × X → B → C) (f : H × X → B → C → K) : Prop :=
  ∀ a b c, f a b c ≠ 0 → c = p a b

noncomputable def subtractPair (f : H × X → B → C → K) (i : H × H)
    (a : H × X) (b : B) (d : H × X) (e : B) : K := by
  classical
  exact if (a.1,d.1) = i then if a.1 = d.1 then 0 else -glue f f a b d e else 0

section Diagonal

variable {p : H × X → B → C} {f : H × X → B → C → K}

omit [Fintype B] [Fintype H] [Fintype X] in
private lemma glue_vanish (h : Supported p f) {a b d e}
    (hn : p a b ≠ p d e) : glue f f a b d e = 0 := by
  unfold glue
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : f a b c = 0
  · rw [hc,zero_mul]
  · have hz : f d e c = 0 := by
      by_contra h'
      exact hn ((h _ _ _ hc).symm.trans (h _ _ _ h'))
    rw [hz,mul_zero]

omit [Fintype B] [Fintype H] [Fintype X] in
private lemma glue_same (h : Supported p f) (a b) :
    glue f f a b a b = f a b (p a b) ^ 2 := by
  unfold glue
  rw [Finset.sum_eq_single_of_mem (p a b) (Finset.mem_univ _), pow_two]
  intro c _ hc
  have h0 : f a b c = 0 := by
    by_contra hn
    exact hc (h _ _ _ hn)
  rw [h0,zero_mul]

omit [Fintype B] [Fintype X] in
theorem glue_crossing (hp : FiberInjective p) (h : Supported p f) :
    crossing (fun a b => f a b (p a b)) =
      glue f f + ∑ i : H × H, subtractPair f i := by
  classical
  funext a b d e
  simp only [Pi.add_apply, Finset.sum_apply, subtractPair, Fintype.sum_ite_eq, crossing]
  by_cases hd : a.1 = d.1
  · rw [ite_eq_left hd, add_zero]
    by_cases hv : p a b = p d e
    · obtain ⟨rfl,rfl⟩ := hp a b d e hd hv
      simpa using (glue_same h a b).symm
    · have hn : ¬ (a = d ∧ b = e) := by rintro ⟨rfl,rfl⟩; exact hv rfl
      rw [ite_eq_right hn, glue_vanish h hv]
  · have hn : ¬ (a = d ∧ b = e) := fun h' => hd (congrArg Prod.fst h'.1)
    simp [hn,hd]

/-- The number of possible left indices is the only cut condition. -/
def LeftBound (p : H × X → B → C) (m : ℕ) : Prop :=
  ∀ t u : H, t ≠ u → ∃ S : Finset (B × X), S.card ≤ m ∧
    ∀ x b y e, p (t,x) b = p (u,y) e → (b,y) ∈ S

theorem subtract_bound (laws : PlanarLaws T R) (h : Supported p f) {m : ℕ}
    (hl : LeftBound p m) (i : H × H) :
    R (subtractPair f i) ^ 322 ≤
      (m : ℝ) ^ 288 * ((card X : ℝ) * card B) ^ 34 := by
  classical
  have hs : ∃ S : Finset (B × X), S.card ≤ m ∧
      ∀ x b y e, i.1 ≠ i.2 → p (i.1,x) b = p (i.2,y) e → (b,y) ∈ S := by
    by_cases hi : i.1 = i.2
    · exact ⟨∅, by simp, fun _ _ _ _ hn => (hn hi).elim⟩
    obtain ⟨S,hsm,hS⟩ := hl _ _ hi
    exact ⟨S,hsm,fun x b y e _ => hS x b y e⟩
  obtain ⟨S,hsm,hS⟩ := hs
  refine le_trans (left_price laws i.2 S (subtractPair f i) ?_) ?_
  · rintro ⟨t,x⟩ b ⟨u,y⟩ e hn
    by_cases he : (t,u) = i
    · subst i
      have htu : t ≠ u := by
        intro eq
        exact hn (by simp [subtractPair, eq])
      have hv : p (t,x) b = p (u,y) e := by
        by_contra hv
        exact hn (by simp only [subtractPair, glue_vanish h hv, neg_zero, ite_self])
      exact ⟨rfl,hS x b y e htu hv⟩
    · exact (hn (by simp only [subtractPair, ite_eq_right he])).elim
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hsm) _) (by positivity)

end Diagonal

end TruthMines.MajorityLayer
