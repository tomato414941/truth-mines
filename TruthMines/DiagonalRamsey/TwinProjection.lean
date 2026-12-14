module

public import TruthMines.DiagonalRamsey.Bands

/-!
# From the two-colour induction to degree bands

Take all column weights equal to one. Each row in the band gives a
positive contribution on both sides. The large row power is fixed before
the common additive constant in the Ramsey bounds.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology


variable {ι : Type} {Γ : Set (ℝ × ℝ)} {X S : Finset ι} {G : SimpleGraph ι}
    {p q r t U V h h' J K τ σ η ξ u z c d C ε : ℝ} {H k m : ℕ}

private theorem lower {i : ι} (hi : i ∈ X) (hd : Degrees G X S r) (hr : p < r)
    (h : ℝ) (H : ℕ) :
    ((r - p) * S.card) ^ H ≤ ((side G p h S).weight 1).part H i := by
  apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr.le) (by positivity))
  apply le_max_of_le_left
  simp only [Layer.base, Layer.raw, Layer.weight, side, Pi.one_apply, Real.one_rpow, one_mul, mul_one,
    sum_sub_distrib, sum_link, sum_const, nsmul_eq_mul]
  linarith only [hd i hi]

private theorem band_lower (hx : ε * S.card ≤ X.card)
    (hd : Degrees G X S r) (hd' : Degrees Gᶜ X S t) (hr : p < r) (ht : q < t)
    {D : ℝ} (hj : Joint H X (side G p h S) (side Gᶜ q h' S) D) :
    ε * S.card * (((r - p) * S.card) ^ H * ((t - q) * S.card) ^ H) ≤
      D * ((S.card : ℝ) ^ h) ^ H * ((S.card : ℝ) ^ h') ^ H := by
  have ha := hj 1 1 (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
  have heq : ∀ a b : ℝ, ∀ F : SimpleGraph ι,
      (side F a b S).norm H 1 = ((S.card : ℝ) ^ b) ^ H := by
    intro a b F
    simp [Layer.norm, side]
  rw [heq, heq] at ha
  have hp := sub_pos.mpr hr
  have hq := sub_pos.mpr ht
  refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity)) (le_trans ?_ ha)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  exact mul_le_mul (lower hi hd hr h H) (lower hi hd' ht h' H) (by positivity) (Layer.part_nn ..)

private theorem projected {N L : ℝ} (hN : 0 < N) (he : 0 < ε) (hr : p < r) (ht : q < t)
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hu : u + σ * d ≤ (1 + τ + σ) * U) (hz : z + τ * c ≤ (1 + τ + σ) * V)
    (ha : (1 - h) * H = τ + η) (hb : (1 - h') * H = σ + ξ)
    (hc : z - log 0.00001 - log ε - (H : ℝ) * (log (r - p) + log (t - q)) + (1 + τ + σ) * L ≤ C)
    (h₀ : ε * N * (((r - p) * N) ^ H * ((t - q) * N) ^ H) ≤
      exp (u * k + z * m + (τ * (c * m + C) + σ * (d * k + C) + z - log 0.00001)) *
        N ^ η * N ^ ξ * (N ^ h) ^ H * (N ^ h') ^ H) :
    N ≤ exp (U * k + V * m + (C - L)) := by
  have hp := sub_pos.mpr hr
  have hq := sub_pos.mpr ht
  have hlog := log_le_log (by positivity) h₀
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow] at hlog
  simp only [Real.log_rpow hN] at hlog
  apply (log_le_iff_le_exp hN).mp
  apply le_of_mul_le_mul_left _ (show 0 < 1 + τ + σ by positivity)
  linarith only [hlog, hc, congrArg (fun x ↦ x * log N) ha, congrArg (fun x ↦ x * log N) hb,
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg m)]

/-- Ordinary bounds on the two column sets make the diagonal term small. -/
private theorem terminal {n : ℕ} {F : SimpleGraph (Fin n)} {X Y Z : Finset (Fin n)}
    (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ)
    (ha : Plane F C (u / τ) c) (hb : Plane Fᶜ C (z / σ) d)
    {l j : ℕ} (g : Arena F X Y Z k m l j) :
    (Y.card : ℝ) ^ (τ + η) * (Z.card : ℝ) ^ (σ + ξ) ≤
      cap u z (τ * (c * l + C) + σ * (d * j + C) + z - log 0.00001) η ξ k m Y Z *
      (0.00001 * exp (-z)) := by
  have hx := ha Y k l (g.red.mono subset_union_right) g.onY
  have hy := hb Z m j (g.blue.mono subset_union_right) (by simpa using g.onZ)
  have h₁ := Real.rpow_le_rpow (by positivity) hx hτ.le
  have h₂ := Real.rpow_le_rpow (by positivity) hy hσ.le
  rw [Real.rpow_add_of_nonneg (by positivity) hτ.le hη.le,
    Real.rpow_add_of_nonneg (by positivity) hσ.le hξ.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  have he : exp (u / τ * k + c * l + C) ^ τ * exp (z / σ * m + d * j + C) ^ σ =
      exp (u * k + z * m + (τ * (c * l + C) + σ * (d * j + C) + z - log 0.00001)) *
        (0.00001 * exp (-z)) := by
    nth_rw 2 [← Real.exp_log (by norm_num : (0 : ℝ) < 0.00001)]
    rw [← exp_mul, ← exp_mul, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  unfold cap
  linarith only [congrArg (fun x ↦ x * (Y.card : ℝ) ^ η * (Z.card : ℝ) ^ ξ) he]

/-- Application of the simultaneous descent, with independent column slopes. -/
theorem joint_band {θ L₀ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ)
    (hp : 0.16 ≤ p) (hp' : p ≤ 1) (hq : 0.16 ≤ q) (hq' : q ≤ 1)
    (hr : p < r) (ht : q < t)
    (ha : Supported Γ (u / τ) c) (hb : Supported Γ (z / σ) d)
    (prices : Prices θ L₀ p q (τ + η) (σ + ξ) u z)
    (hu : u + σ * d ≤ (1 + τ + σ) * U) (hz : z + τ * c ≤ (1 + τ + σ) * V) :
    Band Γ r t U V := by
  let a := η / (2 * (τ + η))
  let b := ξ / (2 * (σ + ξ))
  have ha₀ : 0 < a := by unfold a; positivity
  have hb₀ : 0 < b := by unfold b; positivity
  have ha₁ : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb₁ : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hθ : 0 ≤ θ := by linarith [prices.valid.bounds.1]
  have hθ' := prices.valid.bounds.2
  obtain ⟨H, e₁, e₂⟩ := ((eventually_ready (add_pos hτ hη) ha₀ ha₁ hp hp' hθ hθ').and
    (eventually_ready (add_pos hσ hξ) hb₀ hb₁ hq hq' hθ hθ')).exists
  have he : 2 * a * (τ + η) = η := by unfold a; field_simp
  have hf : 2 * b * (σ + ξ) = ξ := by unfold b; field_simp
  intro ε hε L
  let δ := min ((r - p) / 2) 1
  let γ := min ((t - q) / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  have hγ : 0 < γ := lt_min (by linarith) zero_lt_one
  have hpr : p + δ < r := by linarith only [hr, show δ ≤ (r - p) / 2 from min_le_left ..]
  have hqt : q + γ < t := by linarith only [ht, show γ ≤ (t - q) / 2 from min_le_left ..]
  let W := (δ * γ) ^ H
  have hw : 0 < W := by unfold W; positivity
  filter_upwards [eventually_ge_atTop (z - log 0.00001 - log (ε * W) -
    (H : ℝ) * (log (r - (p + δ)) + log (t - (q + γ))) + (1 + τ + σ) * L)] with C hC
  intro n G hfit X S k m hk hm hs hx hd hd'
  rcases eq_or_ne S ∅ with h | h
  · rw [h, card_empty, Nat.cast_zero]; exact (exp_pos _).le
  have hN : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have g : Arena G X S S k m m k :=
    ⟨hk.mono (union_subset hs Subset.rfl), hm.mono (union_subset hs Subset.rfl), hm, hk⟩
  have hj := descent e₁ e₂ prices he hf hη hξ
    (fun _ _ _ _ _ ↦ terminal hτ hσ hη hξ (ha C G hfit) (hb C Gᶜ hfit.swap)) g
  have hl := band_lower hx hd hd' hpr hqt (hj δ γ hδ hγ (min_le_right ..) (min_le_right ..))
  refine projected hN (mul_pos hε hw) hpr hqt hτ hσ hu hz e₁.match_pow e₂.match_pow hC ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hl hw.le).trans_eq ?_)
  · ring
  unfold cap
  rw [mul_right_comm _ _ W, mul_right_comm _ _ W, div_mul_cancel₀ _ hw.ne']

end TruthMines.DiagonalRamsey.Twin
