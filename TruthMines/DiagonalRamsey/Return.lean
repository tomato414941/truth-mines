module

public import TruthMines.DiagonalRamsey.Exterior

/-!
# Using the conditional estimates in the original host

Feed the estimates from the two induced problems back into the
diagonal problem. Only a fixed fraction loss from regularizing the
host remains to be accounted for.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology


variable {Γ : Set (ℝ × ℝ)} {R D r t p q x y a b c d τ σ η ξ : ℝ} {ι : Type}
    {G : SimpleGraph ι} {W X : Finset ι}

theorem Degrees.weaken (h : Degrees G X W r) (hpr : p ≤ r) : Degrees G X W p :=
  fun i hi ↦ (mul_le_mul_of_nonneg_right hpr (Nat.cast_nonneg _)).trans (h i hi)

theorem Degrees.dense (h : Degrees G W W p) : Dense G W p := by
  have hh := sum_le_sum h
  rw [← edges_eq, sum_const, nsmul_eq_mul] at hh
  unfold Dense
  linarith only [hh, edges_add G W, Nat.cast_nonneg (α := ℝ) W.card]

/-- A diagonal bound in a graph with simultaneous minimum degree
conditions. The sum of the two minima is assumed at least D. -/
def Ceiling (Γ : Set (ℝ × ℝ)) (R D p q : ℝ) : Prop :=
  ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (N : ℕ),
    Fits Γ G C → Avoid G W N → Avoid Gᶜ W N →
    ∀ x y : ℝ, D ≤ x + y → p ≤ x → q ≤ y → Degrees G W W x → Degrees Gᶜ W W y →
      (W.card : ℝ) ≤ exp (R * N + C)

theorem Ceiling.join (h₁ : Ceiling Γ R D r q) (h₂ : Ceiling Γ R D p t) (h : r + t ≤ D) :
    Ceiling Γ R D p q := by
  filter_upwards [h₁, h₂] with C h₁ h₂
  intro n G W N hf hk hm x y hs hp hq hx hy
  rcases le_total r x with hr | hr
  · exact h₁ G W N hf hk hm x y hs hr hq hx hy
  exact h₂ G W N hf hk hm x y hs hp (by linarith) hx hy

theorem ceiling_of_density (hd : Density Γ p a b) (he : a + b ≤ R) (hp : p ≤ r) :
    Ceiling Γ R D r q := by
  filter_upwards [hd 0] with C hC
  intro n G W N hf hk hm x y _ hx _ hx' _
  apply (hC G hf W N N hk hm (hx'.weaken (hp.trans hx)).dense).trans
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg N)]

section
variable [DecidableEq ι]

/-- All terminal sets remain inside the given host. -/
private def Local (G : SimpleGraph ι) (W : Finset ι) (N : ℕ)
    (X Y Z : Finset ι) (k m : ℕ) :=
  Arena G X Y Z k m N N ∧ Y ⊆ W ∧ Z ⊆ W

private theorem local_stable (G : SimpleGraph ι) (W : Finset ι) (N : ℕ) :
    Stable G (Local G W N) where
  pos g := ⟨g.1.red.pos, g.1.blue.pos⟩
  shrink g h h' := ⟨g.1.shrink h h', h.trans g.2.1, h'.trans g.2.2⟩
  left g h := ⟨g.1.left h, nb_sub.trans g.2.1, g.2.2⟩
  right g h := ⟨g.1.right h, g.2.1, nb_sub.trans g.2.2⟩
end

/-- Apply the bounds inside W to both terminal columns in the original
two-colour descent. The estimate for the red column uses the external
*blue* degree condition, and conversely. -/
theorem ceiling_of_pair {θ L : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ)
    (hp : 0.16 ≤ p) (hp' : p ≤ 1) (hq : 0.16 ≤ q) (hq' : q ≤ 1)
    (hx : p < x) (hy : q < y) (hr : r ≤ x) (ht : t ≤ y)
    (ha : Inside Γ R t a c) (hb : Inside Γ R r b d)
    (prices : Prices θ L p q (τ + η) (σ + ξ) (τ * a) (σ * b))
    (hcost : τ * (a + c) + σ * (b + d) ≤ (1 + τ + σ) * R) : Ceiling Γ R D x y := by
  obtain ⟨B,hB⟩ := joint_log hτ hσ hη hξ hp hp' hq hq' hx hy prices one_pos
  filter_upwards [ha, hb, eventually_ge_atTop B] with C h₁ h₂ hC
  intro n G W N hf hk hm u v _ hu hv hd hd'
  by_contra! hlarge
  have hW := (exp_pos _).trans hlarge
  have g : Host Γ G W N C R r := ⟨hf,hk,hm,hlarge,hd.weaken (hr.trans hu)⟩
  have g' : Host Γ Gᶜ W N C R t := ⟨hf.swap,hm,by simpa,hlarge,hd'.weaken (ht.trans hv)⟩
  have f : Terminal (Local G W N) a (c * N + C) b (d * N + C) := by
    rintro X Y Z k m ⟨h,hs,ht⟩
    exact ⟨h₁ g' Y k hs (by simpa using h.red.mono (subset_union_right (s₁ := X) (s₂ := Y))),
      h₂ g Z m ht (h.blue.mono subset_union_right)⟩
  have start : Local G W N W W W N N :=
    ⟨⟨hk.mono (union_subset Subset.rfl Subset.rfl), hm.mono (union_subset Subset.rfl Subset.rfl),
      hm, hk⟩,Subset.rfl,Subset.rfl⟩
  have hl := hB (local_stable G W N) f start hW hW hW (by simp) (hd.weaken hu) (hd'.weaken hv)
  have hlog := (lt_log_iff_exp_lt hW).mpr hlarge
  linarith only [hl, hC, mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg N),
    mul_lt_mul_of_pos_left hlog (show 0 < 1 + τ + σ by positivity)]

theorem ceiling_wide {θ L e s : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ) (he : 0 < e)
    (hp : 0.16 ≤ p) (ht : 0.16 ≤ t) (hps : p < s) (heq : p + q = s + t)
    (hgap : p + q + 3 * e ≤ D) (hD : D ≤ 1)
    (h₀ : Prices θ L p q (τ + η) (σ + ξ) (τ * a) (σ * b))
    (h₁ : Prices θ L s t (τ + η) (σ + ξ) (τ * a) (σ * b))
    (ha : Inside Γ R t a c) (hb : Inside Γ R p b d)
    (hcost : τ * (a + c) + σ * (b + d) ≤ (1 + τ + σ) * R) :
    Ceiling Γ R D (p + e) (t + e) := by
  refine sweep_interval (P := Ceiling Γ R D) he hps heq ?_
    (fun h₀ h₁ h ↦ h₀.join h₁ (h.trans hgap))
  intro x y v w hx hy hh hx' hy'
  refine ceiling_of_pair (θ := θ) (L := L) hτ hσ hη hξ (hp.trans hx) (by linarith) (ht.trans hy) (by linarith)
    hx' hy' (hx.trans hx'.le) (hy.trans hy'.le) ha hb ?_ hcost
  simpa using Prices.scaled (d := 1) (by simpa using h₀) (by simpa using h₁)
    (by linarith : 0 < p) (by linarith : 0 < t) one_pos hps (add_pos hτ hη)
    (add_pos hσ hξ) heq hx hy hh

end TruthMines.DiagonalRamsey.Twin
