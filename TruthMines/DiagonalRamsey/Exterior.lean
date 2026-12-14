module

public import TruthMines.DiagonalRamsey.Rectangles
public import TruthMines.DiagonalRamsey.Symmetry

/-!
# A degree estimate using an external set

The first column is a product of the current subset T and its host W.
Each red pivot lowers the red order on both sides. A lower bound for
the size of W then gives an improved upper bound for the size of T.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology


variable {Γ : Set (ℝ × ℝ)} {R r U E V p q s t τ σ η ξ : ℝ}

/-- A putative large counterexample with an external red degree condition. -/
structure Host {n : ℕ} (Γ : Set (ℝ × ℝ)) (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (N : ℕ) (C R r : ℝ) : Prop where
  fits : Fits Γ G C
  red : Avoid G W N
  blue : Avoid Gᶜ W N
  large : exp (R * N + C) < (W.card : ℝ)
  degree : Degrees G W W r

/-- An improved bound inside this host. Only the blue clique order varies. -/
def Inside (Γ : Set (ℝ × ℝ)) (R r E V : ℝ) : Prop :=
  ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {N : ℕ},
    Host Γ G W N C R r → ∀ (T : Finset (Fin n)) (m : ℕ), T ⊆ W → Avoid Gᶜ T m →
      (T.card : ℝ) ≤ exp (E * m + (V * N + C))

theorem inside_of_supported (h : Supported Γ E V) : Inside Γ R r E V := by
  filter_upwards with C
  intro n G W N g T m ht hm
  rw [← add_assoc]
  exact h C Gᶜ g.fits.swap T m N hm (by simpa using g.red.mono ht)

/-- During the induction the current red order k may be smaller than N.
Only U of the total rate V is charged per red step. -/
def InnerBand (Γ : Set (ℝ × ℝ)) (R r U E V p q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ C : ℝ in atTop,
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {N : ℕ}, Host Γ G W N C R r →
    ∀ (X T : Finset (Fin n)) (k m : ℕ), X ⊆ T → T ⊆ W → k ≤ N → Avoid G T k → Avoid Gᶜ T m →
      ε * T.card ≤ X.card → Degrees G X T p → Degrees Gᶜ X T q →
      (T.card : ℝ) ≤ exp (U * k + E * m + ((V - U) * N + C))

theorem InnerBand.join (ha : InnerBand Γ R r U E V s q) (hb : InnerBand Γ R r U E V p t)
    (hu : 0 ≤ U) (hv : U ≤ V) (he : 0 ≤ E) (hst : s + t < 1) :
    InnerBand Γ R r U E V p q := by
  intro ε hε
  have he' : 0 < ε / 2 := by positivity
  filter_upwards [ha _ he', hb _ he', eventually_ge_atTop (1 / (1 - s - t))] with C h₁ h₂ hC
  intro n G W N g X T k m hs ht hk h₃ h₄ hx hp hq
  rcases le_total (T.card : ℝ) (1 / (1 - s - t)) with h | h
  · have hn := sub_nonneg.mpr hv
    have hh : 0 ≤ U * k + E * m + (V - U) * N := by positivity
    linarith only [h, hC, hh, add_one_le_exp (U * k + E * m + ((V - U) * N + C))]
  have hn := (div_le_iff₀ (by linarith : 0 < 1 - s - t)).mp h
  rw [mul_comm] at hn
  rcases split_degrees (G := G) hs hx hn with ⟨Y, hy, hc, hr⟩ | ⟨Y, hy, hc, hb⟩
  · exact h₁ g Y T k m (hy.trans hs) ht hk h₃ h₄ hc hr (hq.mono hy)
  · exact h₂ g Y T k m (hy.trans hs) ht hk h₃ h₄ hc (hp.mono hy) hb

theorem InnerBand.inside (h : InnerBand Γ R r U E V p q) (hu : 0 ≤ U) (hv : U ≤ V) (he : 0 ≤ E)
    (hr : exp (-U) < 1 - q) (ht : exp (-E) < 1 - p) : Inside Γ R r E V := by
  filter_upwards [h 1 one_pos, eventually_ge_atTop (1 / (1 - p - exp (-E))),
    eventually_ge_atTop (1 / (1 - q - exp (-U)))] with C hC hp hq
  intro n G W N g T m hs hm
  have hh : C ≤ (V - U) * N + C :=
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hv) (Nat.cast_nonneg _))
  rw [show E * m + (V * N + C) = U * N + E * m + ((V - U) * N + C) by ring]
  refine middle_bound hu he hr ht (hp.trans hh) (hq.trans hh)
    ?_ hs (le_refl N) (g.red.mono hs) hm
  intro S i j ht hi h₁ h₂
  exact hC g S S i j Subset.rfl ht hi h₁ h₂ (by simp)

private theorem inner_arith {B C M W a b c d f g : ℝ} {k m N : ℕ}
    (hj : 0 < τ) (hh : 0 < σ) (hM : 0 < M) (hW : exp (R * N + C) < W)
    (hC : B ≤ C) (hk : k ≤ N)
    (hu : (1 + τ + σ) * U ≤ τ * a + σ * d)
    (he : τ * c + σ * b ≤ (1 + τ + σ) * E)
    (hv : τ * (a + f + g) + σ * d ≤ (1 + τ + σ) * V + τ * R)
    (h : log M + τ * (log M + log W) + σ * log M ≤
      τ * ((a + f) * k + (c * m + f * ↑(N - k) + g * N + 2 * C)) +
        σ * (b * m + (d * k + C)) + B) :
    M ≤ exp (U * k + E * m + ((V - U) * N + C)) := by
  have h₀ := (lt_log_iff_exp_lt ((exp_pos _).trans hW)).mpr hW
  rw [Nat.cast_sub hk] at h
  apply (log_le_iff_le_exp hM).mp
  apply le_of_mul_le_mul_left _ (show 0 < 1 + τ + σ by positivity)
  have hn : (0 : ℝ) ≤ (N : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk)
  linarith only [h, hC, mul_le_mul_of_nonneg_left h₀.le hj.le,
    mul_le_mul_of_nonneg_right hu hn, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg N)]

variable {a b c d f g θ L : ℝ}

/-- The product charges the sum of the two red slopes. The external
column contributes a credit of R per unit of its weight. -/
theorem rectangular_band (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ)
    (hr : 0 < r) (hp : 0.16 ≤ p * r) (hp' : p * r ≤ 1) (hq : 0.16 ≤ q) (hq' : q ≤ 1)
    (hs : p < s) (ht : q < t)
    (ha : Supported Γ a c) (hb : Supported Γ b d) (hf : Supported Γ f g)
    (prices : Prices θ L (p * r) q (τ + η) (σ + ξ) (τ * (a + f)) (σ * b))
    (hu : (1 + τ + σ) * U ≤ τ * a + σ * d)
    (he : τ * c + σ * b ≤ (1 + τ + σ) * E)
    (hv : τ * (a + f + g) + σ * d ≤ (1 + τ + σ) * V + τ * R) :
    InnerBand Γ R r U E V s t := by
  intro ε hε
  obtain ⟨B,hB⟩ := joint_log hτ hσ hη hξ hp hp' hq hq' (mul_lt_mul_of_pos_right hs hr) ht prices hε
  filter_upwards [eventually_ge_atTop B] with C hC
  intro n G W N w X T k m hx ht' hk h₁ h₂ hX h₃ h₄
  rcases eq_or_ne T ∅ with h | h
  · rw [h, card_empty, Nat.cast_zero]; exact (exp_pos _).le
  have hT : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have hW := (exp_pos _).trans w.large
  have state := Rect.initial hk hx ht' h₁ h₂ w.red w.blue
  have term := Rect.terminal k m N (N - k) (ha C G w.fits) (hf C G w.fits) (hb C Gᶜ w.fits.swap)
  have hY : 0 < ((Rect.box T W).card : ℝ) := by rw [Rect.box_card, Nat.cast_mul]; positivity
  have hZ : 0 < ((Rect.points T).card : ℝ) := by simpa using hT
  have hl := hB (Rect.stable G k m N (N - k)) term state hT hY hZ
    (by simpa using hX) (Rect.red_degree hr.le h₃ (w.degree.mono (hx.trans ht'))) (Rect.blue_degree h₄)
  rw [Rect.box_card, Nat.cast_mul, log_mul hT.ne' hW.ne', Rect.points_card] at hl
  exact inner_arith hτ hσ hT w.large hC hk hu he hv hl

/-- Two checks suffice for an interval of internal degrees, even with
the external factor r on the first coordinate. -/
theorem rectangular_wide {e : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ) (he : 0 < e)
    (hr : 0 < r) (hr' : r ≤ 1) (hp : 0.16 ≤ p * r) (ht : 0.16 ≤ t) (hps : p < s)
    (heq : p + q = s + t) (hgap : p + q + 3 * e < 1)
    (h₀ : Prices θ L (p * r) q (τ + η) (σ + ξ) (τ * (a + f)) (σ * b))
    (h₁ : Prices θ L (s * r) t (τ + η) (σ + ξ) (τ * (a + f)) (σ * b))
    (ha : Supported Γ a c) (hb : Supported Γ b d) (hf : Supported Γ f g)
    (hu : 0 ≤ U) (hv : U ≤ V) (hE : 0 ≤ E)
    (hcost : (1 + τ + σ) * U ≤ τ * a + σ * d)
    (hcost' : τ * c + σ * b ≤ (1 + τ + σ) * E)
    (hcredit : τ * (a + f + g) + σ * d ≤ (1 + τ + σ) * V + τ * R) :
    InnerBand Γ R r U E V (p + e) (t + e) := by
  refine sweep_interval (P := InnerBand Γ R r U E V) he hps heq ?_
    (fun h₀ h₁ h ↦ h₀.join h₁ hu hv hE (h.trans_lt hgap))
  intro x y v w hx hy hh hx' hy'
  have hp' : 0 < p := pos_of_mul_pos_left (by linarith : 0 < p * r) hr.le
  exact rectangular_band hτ hσ hη hξ hr
    (hp.trans (mul_le_mul_of_nonneg_right hx hr.le))
    ((mul_le_of_le_one_left hr.le (show x ≤ 1 by linarith)).trans hr') (ht.trans hy) (by linarith) hx' hy' ha hb hf
    (h₀.scaled h₁ hp' (by linarith) hr hps (add_pos hτ hη) (add_pos hσ hξ) heq hx hy hh)
    hcost hcost' hcredit


end TruthMines.DiagonalRamsey.Twin
