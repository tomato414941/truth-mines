module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.QuaternionPairs
import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing

/-!
# Configurations of small twisted action

If all twisted plaquettes are within `ε` of the identity, then up to a gauge transformation and
center transformations in the two long directions the field is within a constant times `ε` of the
standard flat field `flatField`.  The constant depends only on the extents of the lattice.  With
flux also through the long directions no field has twisted plaquettes close to the identity.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open Matrix TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The sum of the extents. -/
def extent (L : Fin 4 → ℕ) : ℕ := ∑ μ, L μ

omit [∀ μ, NeZero (L μ)] in
theorem le_extent (μ : Fin 4) : L μ ≤ extent L :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)

theorem one_le_extent : (1 : ℝ) ≤ extent L := by
  exact_mod_cast (NeZero.one_le (n := L 0)).trans (le_extent 0)

omit [∀ μ, NeZero (L μ)] in
theorem shiftSite_update (x : Site4D L) (ν : Fin 4) (c : ZMod (L ν)) :
    shiftSite (Function.update x ν c) ν = Function.update x ν (c + 1) := by
  simp [shiftSite]

/-- A function that changes little along the non-wrapping links of a line is almost constant on
that line. -/
theorem line_near (F : Site4D L → SUN 2) (x : Site4D L) (ν : Fin 4) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ c : ZMod (L ν), c ≠ -1 →
      sd (F (shiftSite (Function.update x ν c) ν)) (F (Function.update x ν c)) ≤ δ) :
    sd (F x) (F (Function.update x ν 0)) ≤ extent L * δ := by
  have key : ∀ n : ℕ, n < L ν → sd (F (Function.update x ν (n : ZMod (L ν))))
      (F (Function.update x ν 0)) ≤ n * δ := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hc : (n : ZMod (L ν)) ≠ -1 := by
        intro hc
        have h1 : ((n + 1 : ℕ) : ZMod (L ν)) = 0 := by push_cast; rw [hc]; ring
        rw [ZMod.natCast_eq_zero_iff] at h1
        exact absurd (Nat.le_of_dvd (Nat.succ_pos n) h1) (by omega)
      have h1 := h _ hc
      rw [shiftSite_update] at h1
      have h2 := sd_triangle (F (Function.update x ν ((n : ZMod (L ν)) + 1)))
        (F (Function.update x ν (n : ZMod (L ν)))) (F (Function.update x ν 0))
      have h3 := ih (by omega)
      push_cast
      linarith
  have h1 := key (x ν).val (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val, Function.update_eq_self] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  exact_mod_cast (ZMod.val_lt (x ν)).le.trans (le_extent ν)

/-- The twisted plaquettes are within `ε` of the identity. -/
def NearlyFlat (k : ZMod 2) (U : GaugeConfig 2 L) (ε : ℝ) : Prop :=
  ∀ p : Plaquette4D L, sd (plaquetteTwist k p * plaquetteHolonomy U p) 1 ≤ ε

theorem nearlyFlat_of_action (k : ZMod 2) (U : GaugeConfig 2 L) :
    NearlyFlat k U (2 * √(twistedAction k U)) := by
  intro p
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [sd_sq_one, mul_pow, Real.sq_sqrt (twistedAction_nonneg k U)]
  have h := Finset.single_le_sum (fun p _ => twistDefect_nonneg k U p) (Finset.mem_univ p)
  unfold twistedAction
  linarith

omit [∀ μ, NeZero (L μ)] in
theorem NearlyFlat.gauge {k : ZMod 2} {U : GaugeConfig 2 L} {ε : ℝ}
    (h : NearlyFlat k U ε) (g : Site4D L → SUN 2) :
    NearlyFlat k (gaugeTransform g U) ε := by
  intro p
  have h1 : plaquetteTwist k p * plaquetteHolonomy (gaugeTransform g U) p =
      g p.1.1 * (plaquetteTwist k p * plaquetteHolonomy U p) * (g p.1.1)⁻¹ := by
    rw [plaquetteHolonomy_gaugeTransform]
    unfold plaquetteTwist
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, center_comm]
  have h2 : (1 : SUN 2) = g p.1.1 * 1 * (g p.1.1)⁻¹ := by group
  rw [h1, h2, sd_conj]
  exact h p

/-- The twist of the plaquette at `x` in the directions `μ, ν`. -/
def twistAt (k : ZMod 2) (x : Site4D L) (μ ν : Fin 4) : SUN 2 :=
  center ((if (μ, ν) = (2, 3) ∧ x 2 = -1 ∧ x 3 = -1 then 1 else 0) +
    (if (μ, ν) = (0, 1) ∧ x 0 = -1 ∧ x 1 = -1 then k else 0))

omit [∀ μ, NeZero (L μ)] in
theorem NearlyFlat.swap {k : ZMod 2} {U : GaugeConfig 2 L} {ε : ℝ} (h : NearlyFlat k U ε)
    (x : Site4D L) {μ ν : Fin 4} (hμν : μ < ν) :
    sd (U (x, μ) * U (shiftSite x μ, ν))
      (twistAt k x μ ν * (U (x, ν) * U (shiftSite x ν, μ))) ≤ ε := by
  refine le_of_eq_of_le ?_ (h ⟨(x, μ, ν), hμν⟩)
  set c := twistAt k x μ ν
  have hc : c * c = 1 := center_mul_self _
  change _ = sd (c * (U (x, μ) * U (shiftSite x μ, ν) * (U (shiftSite x ν, μ))⁻¹ *
    (U (x, ν))⁻¹)) 1
  rw [← sd_mul_right (c * _) 1 (U (x, ν) * U (shiftSite x ν, μ)), one_mul, ← sd_mul_left c,
    ← mul_assoc c c, hc, one_mul]
  congr 1
  group

omit [∀ μ, NeZero (L μ)] in
theorem twistAt_eq_one (k : ZMod 2) {x : Site4D L} {μ ν : Fin 4} (h : x μ ≠ -1 ∨ x ν ≠ -1) :
    twistAt k x μ ν = 1 := by
  have h1 : ¬ ((μ, ν) = (2, 3) ∧ x 2 = -1 ∧ x 3 = -1) := by
    rintro ⟨he, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h.elim (fun h => h h2) (fun h => h h3)
  have h2 : ¬ ((μ, ν) = (0, 1) ∧ x 0 = -1 ∧ x 1 = -1) := by
    rintro ⟨he, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h.elim (fun h => h h2) (fun h => h h3)
  rw [twistAt, ite_eq_right h1, ite_eq_right h2, add_zero, center_zero]

/-- Axial gauge: a link in direction `μ` that does not wrap is trivial if all higher coordinates
vanish. -/
def IsAxial (V : GaugeConfig 2 L) : Prop :=
  ∀ (x : Site4D L) (μ : Fin 4), x μ ≠ -1 → (∀ ν, μ < ν → x ν = 0) → V (x, μ) = 1

theorem exists_isAxial (U : GaugeConfig 2 L) :
    ∃ g : Site4D L → SUN 2, IsAxial (gaugeTransform g U) := by
  refine ⟨forestGauge (maximalAxialCombTree L) axialSiteRank fun e => U e.1, fun x μ hx h => ?_⟩
  have he : (x, μ) ∈ maximalAxialCombTree L := by
    simp only [maximalAxialCombTree, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, h⟩
    refine lt_of_le_of_ne (ZMod.val_lt (x μ)) fun hv => hx ?_
    rw [← ZMod.natCast_zmod_val (x μ), eq_neg_iff_add_eq_zero, ← Nat.cast_one, ← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Dvd.intro_left 1 (by omega))
  have h1 := forestGauge_target_eq (isRankedForest_maximalAxialCombTree L) (fun e => U e.1) ⟨_, he⟩
  dsimp only at h1
  unfold gaugeTransform
  rw [h1]
  group

section Axial

variable {k : ZMod 2} {V : GaugeConfig 2 L} {ε : ℝ}

omit [∀ μ, NeZero (L μ)] in
/-- Moving a link of direction `μ` along a direction `ν > μ` with trivial links. -/
theorem NearlyFlat.move_up (h : NearlyFlat k V ε) {x : Site4D L} {μ ν : Fin 4} (hμν : μ < ν)
    (hx : x ν ≠ -1) (h1 : V (x, ν) = 1) (h2 : V (shiftSite x μ, ν) = 1) :
    sd (V (shiftSite x ν, μ)) (V (x, μ)) ≤ ε := by
  have h3 := h.swap x hμν
  rw [twistAt_eq_one k (Or.inr hx), h1, h2, one_mul, one_mul, mul_one, sd_comm] at h3
  exact h3

theorem NearlyFlat.reset_three (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V)
    (x : Site4D L) {μ : Fin 4} (hμ : μ < 3) :
    sd (V (x, μ)) (V (Function.update x 3 0, μ)) ≤ extent L * ε := by
  have h3 : ∀ ν : Fin 4, 3 < ν → False := by decide
  refine line_near (fun y => V (y, μ)) x 3 hε fun c hc => ?_
  refine h.move_up hμ (by simpa using hc) (hV _ _ (by simpa using hc) fun ν hν => (h3 ν hν).elim) ?_
  refine hV _ _ ?_ fun ν hν => (h3 ν hν).elim
  rw [shiftSite, Function.update_of_ne hμ.ne']
  simpa using hc

theorem NearlyFlat.reset_two (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V)
    (x : Site4D L) (hx : x 3 = 0) {μ : Fin 4} (hμ : μ < 2) :
    sd (V (x, μ)) (V (Function.update x 2 0, μ)) ≤ extent L * ε := by
  have h3 : ∀ ν : Fin 4, 2 < ν → ν = 3 := by decide
  refine line_near (fun y => V (y, μ)) x 2 hε fun c hc => ?_
  have hy : ∀ ν, 2 < ν → Function.update x 2 c ν = 0 := fun ν hν => by
    obtain rfl := h3 ν hν
    rw [Function.update_of_ne (by decide), hx]
  refine h.move_up hμ (by simpa using hc) (hV _ _ (by simpa using hc) hy) ?_
  refine hV _ _ ?_ fun ν hν => ?_
  · rw [shiftSite, Function.update_of_ne hμ.ne']
    simpa using hc
  · rw [shiftSite, Function.update_of_ne (hμ.trans hν).ne', hy ν hν]

theorem NearlyFlat.reset_one (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V)
    (x : Site4D L) (hx2 : x 2 = 0) (hx3 : x 3 = 0) :
    sd (V (x, 0)) (V (Function.update x 1 0, 0)) ≤ extent L * ε := by
  have h3 : ∀ ν : Fin 4, 1 < ν → ν = 2 ∨ ν = 3 := by decide
  refine line_near (fun y => V (y, 0)) x 1 hε fun c hc => ?_
  have hy : ∀ ν, 1 < ν → Function.update x 1 c ν = 0 := fun ν hν => by
    rcases h3 ν hν with rfl | rfl
    · rw [Function.update_of_ne (by decide), hx2]
    · rw [Function.update_of_ne (by decide), hx3]
  have h01 : (0 : Fin 4) < 1 := by decide
  refine h.move_up h01 (by simpa using hc) (hV _ _ (by simpa using hc) hy) ?_
  refine hV _ _ ?_ fun ν hν => ?_
  · rw [shiftSite, Function.update_of_ne (by decide)]
    simpa using hc
  · rw [shiftSite, Function.update_of_ne (h01.trans hν).ne', hy ν hν]

/-- Set all coordinates above `μ` to zero. -/
def lowSite (x : Site4D L) (μ : Fin 4) : Site4D L := fun ν => if μ < ν then 0 else x ν

theorem NearlyFlat.near_lowSite (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V)
    (x : Site4D L) (μ : Fin 4) :
    sd (V (x, μ)) (V (lowSite x μ, μ)) ≤ 3 * (extent L * ε) := by
  have h0 : 0 ≤ extent L * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hcases : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by decide
  rcases hcases μ with rfl | rfl | rfl | rfl
  · have e : lowSite x 0 = Function.update (Function.update (Function.update x 3 0) 2 0) 1 0 := by
      funext ν
      rcases hcases ν with rfl | rfl | rfl | rfl <;> simp [lowSite]
    have h1 := h.reset_three hε hV x (μ := 0) (by decide)
    have h2 := h.reset_two hε hV (Function.update x 3 0) (by simp) (μ := 0) (by decide)
    have h3 := h.reset_one hε hV (Function.update (Function.update x 3 0) 2 0) (by simp) (by simp)
    rw [e]
    linarith [sd_triangle (V (x, 0)) (V (Function.update x 3 0, 0))
        (V (Function.update (Function.update (Function.update x 3 0) 2 0) 1 0, 0)),
      sd_triangle (V (Function.update x 3 0, 0)) (V (Function.update (Function.update x 3 0) 2 0, 0))
        (V (Function.update (Function.update (Function.update x 3 0) 2 0) 1 0, 0))]
  · have e : lowSite x 1 = Function.update (Function.update x 3 0) 2 0 := by
      funext ν
      rcases hcases ν with rfl | rfl | rfl | rfl <;> simp [lowSite]
    have h1 := h.reset_three hε hV x (μ := 1) (by decide)
    have h2 := h.reset_two hε hV (Function.update x 3 0) (by simp) (μ := 1) (by decide)
    rw [e]
    linarith [sd_triangle (V (x, 1)) (V (Function.update x 3 0, 1))
      (V (Function.update (Function.update x 3 0) 2 0, 1))]
  · have e : lowSite x 2 = Function.update x 3 0 := by
      funext ν
      rcases hcases ν with rfl | rfl | rfl | rfl <;> simp [lowSite]
    have h1 := h.reset_three hε hV x (μ := 2) (by decide)
    rw [e]
    linarith
  · have e : lowSite x 3 = x := by
      funext ν
      rcases hcases ν with rfl | rfl | rfl | rfl <;> simp [lowSite]
    rw [e, sd_self]
    linarith

/-- Links that do not wrap are close to the identity. -/
theorem NearlyFlat.near_one (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V)
    {x : Site4D L} {μ : Fin 4} (hx : x μ ≠ -1) : sd (V (x, μ)) 1 ≤ 3 * (extent L * ε) := by
  have h1 := h.near_lowSite hε hV x μ
  rwa [hV (lowSite x μ) μ (by simpa [lowSite] using hx) fun ν hν => by simp [lowSite, hν]] at h1

/-- Seam links of direction `μ` change little along a direction `l < μ`. -/
theorem NearlyFlat.reset_low (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V)
    (x : Site4D L) {l μ : Fin 4} (hl : l < μ) :
    sd (V (x, μ)) (V (Function.update x l 0, μ)) ≤ extent L * (ε + 6 * (extent L * ε)) := by
  have h0 : 0 ≤ extent L * ε := mul_nonneg (Nat.cast_nonneg _) hε
  refine line_near (fun y => V (y, μ)) x l (by linarith) fun c hc => ?_
  set y := Function.update x l c
  have hyl : y l ≠ -1 := by simpa [y] using hc
  have h1 := h.swap y hl
  rw [twistAt_eq_one k (Or.inl hyl), one_mul] at h1
  have h2 := h.near_one hε hV hyl
  have hyl' : (shiftSite y μ) l ≠ -1 := by
    rwa [shiftSite, Function.update_of_ne hl.ne]
  have h3 := h.near_one hε hV hyl'
  have h4 := sd_mul_right (V (y, l)) 1 (V (shiftSite y l, μ))
  have h5 := sd_mul_left (V (y, μ)) (V (shiftSite y μ, l)) 1
  rw [one_mul] at h4
  rw [mul_one] at h5
  have h6 := sd_triangle (V (shiftSite y l, μ)) (V (y, l) * V (shiftSite y l, μ)) (V (y, μ))
  have h7 := sd_triangle (V (y, l) * V (shiftSite y l, μ)) (V (y, μ) * V (shiftSite y μ, l))
    (V (y, μ))
  rw [sd_comm (V (shiftSite y l, μ)) (V (y, l) * V (shiftSite y l, μ))] at h6
  linarith

/-- The site at which the holonomy in direction `μ` is read off. -/
def seamSite (μ : Fin 4) : Site4D L := Function.update 0 μ (-1)

/-- Seam links are close to one holonomy for each direction. -/
theorem NearlyFlat.near_seam (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V)
    {x : Site4D L} {μ : Fin 4} (hx : x μ = -1) :
    sd (V (x, μ)) (V (seamSite μ, μ)) ≤
      3 * (extent L * ε) + 3 * (extent L * (ε + 6 * (extent L * ε))) := by
  have h0 : 0 ≤ extent L * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h00 : 0 ≤ extent L * (ε + 6 * (extent L * ε)) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hcases : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by decide
  have h1 := h.near_lowSite hε hV x μ
  have hy : lowSite x μ μ = -1 := by simpa [lowSite] using hx
  have hyz : ∀ ν, μ < ν → lowSite x μ ν = 0 := fun ν hν => by simp [lowSite, hν]
  generalize lowSite x μ = y at h1 hy hyz
  have h2 : sd (V (y, μ)) (V (seamSite μ, μ)) ≤ 3 * (extent L * (ε + 6 * (extent L * ε))) := by
    rcases hcases μ with rfl | rfl | rfl | rfl
    · have e : y = seamSite 0 := by
        funext ν
        rcases hcases ν with rfl | rfl | rfl | rfl <;> simp [seamSite, hy, hyz]
      rw [e, sd_self]; linarith
    · have e : Function.update y 0 0 = seamSite 1 := by
        funext ν
        rcases hcases ν with rfl | rfl | rfl | rfl <;> simp [seamSite, hy, hyz]
      have h3 := h.reset_low hε hV y (l := 0) (μ := 1) (by decide)
      rw [e] at h3; linarith
    · have e : Function.update (Function.update y 0 0) 1 0 = seamSite 2 := by
        funext ν
        rcases hcases ν with rfl | rfl | rfl | rfl <;> simp [seamSite, hy, hyz]
      have h3 := h.reset_low hε hV y (l := 0) (μ := 2) (by decide)
      have h4 := h.reset_low hε hV (Function.update y 0 0) (l := 1) (μ := 2) (by decide)
      rw [e] at h4
      linarith [sd_triangle (V (y, 2)) (V (Function.update y 0 0, 2)) (V (seamSite 2, 2))]
    · have e : Function.update (Function.update (Function.update y 0 0) 1 0) 2 0 = seamSite 3 := by
        funext ν
        rcases hcases ν with rfl | rfl | rfl | rfl <;> simp [seamSite, hy]
      have h3 := h.reset_low hε hV y (l := 0) (μ := 3) (by decide)
      have h4 := h.reset_low hε hV (Function.update y 0 0) (l := 1) (μ := 3) (by decide)
      have h5 := h.reset_low hε hV (Function.update (Function.update y 0 0) 1 0) (l := 2) (μ := 3)
        (by decide)
      rw [e] at h5
      linarith [sd_triangle (V (y, 3)) (V (Function.update y 0 0, 3)) (V (seamSite 3, 3)),
        sd_triangle (V (Function.update y 0 0, 3))
          (V (Function.update (Function.update y 0 0) 1 0, 3)) (V (seamSite 3, 3))]
  linarith [sd_triangle (V (x, μ)) (V (y, μ)) (V (seamSite μ, μ))]

/-- The scale of all errors. -/
def scale (L : Fin 4 → ℕ) : ℝ := 24 * (extent L : ℝ) ^ 2

theorem one_le_scale : 1 ≤ scale L := by
  have := one_le_extent (L := L)
  unfold scale
  nlinarith

theorem NearlyFlat.near_one' (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V)
    {x : Site4D L} {μ : Fin 4} (hx : x μ ≠ -1) : sd (V (x, μ)) 1 ≤ scale L * ε := by
  refine (h.near_one hε hV hx).trans ?_
  have := one_le_extent (L := L)
  have h1 : 0 ≤ (extent L : ℝ) * ε := by positivity
  have h2 : (extent L : ℝ) * ε ≤ (extent L : ℝ) * ((extent L : ℝ) * ε) :=
    le_mul_of_one_le_left h1 this
  unfold scale
  nlinarith

theorem NearlyFlat.near_seam' (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V)
    {x : Site4D L} {μ : Fin 4} (hx : x μ = -1) :
    sd (V (x, μ)) (V (seamSite μ, μ)) ≤ scale L * ε := by
  refine (h.near_seam hε hV hx).trans ?_
  have := one_le_extent (L := L)
  have h1 : 0 ≤ (extent L : ℝ) * ε := by positivity
  have h2 : (extent L : ℝ) * ε ≤ (extent L : ℝ) * ((extent L : ℝ) * ε) :=
    le_mul_of_one_le_left h1 this
  unfold scale
  nlinarith

/-- The holonomies commute up to the center element given by the flux. -/
theorem NearlyFlat.corner (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V)
    {μ ν : Fin 4} (hμν : μ < ν) :
    sd (V (seamSite μ, μ) * V (seamSite ν, ν))
      (center ((if (μ, ν) = (2, 3) then 1 else 0) + (if (μ, ν) = (0, 1) then k else 0)) *
        (V (seamSite ν, ν) * V (seamSite μ, μ))) ≤ 5 * (scale L * ε) := by
  let x : Site4D L := Function.update (Function.update 0 μ (-1)) ν (-1)
  have hxμ : x μ = -1 := by simp [x, Function.update_of_ne hμν.ne]
  have hxν : x ν = -1 := by simp [x]
  have h1 := h.swap x hμν
  have ht : twistAt k x μ ν =
      center ((if (μ, ν) = (2, 3) then 1 else 0) + (if (μ, ν) = (0, 1) then k else 0)) := by
    unfold twistAt
    congr 2
    · refine if_congr ⟨fun h => h.1, fun he => ⟨he, ?_⟩⟩ rfl rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨hxμ, hxν⟩
    · refine if_congr ⟨fun h => h.1, fun he => ⟨he, ?_⟩⟩ rfl rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨hxμ, hxν⟩
  rw [ht] at h1
  set c := center ((if (μ, ν) = (2, 3) then 1 else 0) + (if (μ, ν) = (0, 1) then k else 0))
  have a1 := h.near_seam' hε hV hxμ
  have a2 := h.near_seam' hε hV hxν
  have a3 := h.near_seam' hε hV (x := shiftSite x μ) (μ := ν)
    (by rw [shiftSite, Function.update_of_ne hμν.ne', hxν])
  have a4 := h.near_seam' hε hV (x := shiftSite x ν) (μ := μ)
    (by rw [shiftSite, Function.update_of_ne hμν.ne, hxμ])
  have b1 := sd_mul_mul_le (V (x, μ)) (V (seamSite μ, μ)) (V (shiftSite x μ, ν)) (V (seamSite ν, ν))
  have b2 := sd_mul_mul_le (V (x, ν)) (V (seamSite ν, ν)) (V (shiftSite x ν, μ)) (V (seamSite μ, μ))
  rw [← sd_mul_left c] at b2
  rw [sd_comm] at b1
  have hs : ε ≤ scale L * ε := le_mul_of_one_le_left hε one_le_scale
  linarith [sd_triangle (V (seamSite μ, μ) * V (seamSite ν, ν))
      (V (x, μ) * V (shiftSite x μ, ν)) (c * (V (seamSite ν, ν) * V (seamSite μ, μ))),
    sd_triangle (V (x, μ) * V (shiftSite x μ, ν)) (c * (V (x, ν) * V (shiftSite x ν, μ)))
      (c * (V (seamSite ν, ν) * V (seamSite μ, μ)))]

/-- The four holonomies are close to `±1, ±1, qI, qJ` in a common frame. -/
theorem NearlyFlat.holonomies (h : NearlyFlat k V ε) (hε : 0 ≤ ε) (hV : IsAxial V) :
    ∃ (g : SUN 2) (z : ZMod 2 × ZMod 2),
      sd (g * V (seamSite 0, 0) * g⁻¹) (center z.1) ≤ 45 * (scale L * ε) ∧
      sd (g * V (seamSite 1, 1) * g⁻¹) (center z.2) ≤ 45 * (scale L * ε) ∧
      sd (g * V (seamSite 2, 2) * g⁻¹) qI ≤ 45 * (scale L * ε) ∧
      sd (g * V (seamSite 3, 3) * g⁻¹) qJ ≤ 45 * (scale L * ε) := by
  have hR : 0 ≤ scale L * ε := mul_nonneg (by linarith [one_le_scale (L := L)]) hε
  set Q : Fin 4 → SUN 2 := fun μ => V (seamSite μ, μ)
  have h23 : sd (Q 2 * Q 3) (negOne * (Q 3 * Q 2)) ≤ 5 * (scale L * ε) := by
    simpa using h.corner hε hV (μ := 2) (ν := 3) (by decide)
  obtain ⟨g, hI, hJ⟩ := exists_conj_standard h23
  have key : ∀ μ : Fin 4, (sd (Q μ * Q 2) (Q 2 * Q μ) ≤ 5 * (scale L * ε)) →
      (sd (Q μ * Q 3) (Q 3 * Q μ) ≤ 5 * (scale L * ε)) →
      ∃ z, sd (g * Q μ * g⁻¹) (center z) ≤ 45 * (scale L * ε) := by
    intro μ h2 h3
    have aux : ∀ X q : SUN 2, sd (Q μ * X) (X * Q μ) ≤ 5 * (scale L * ε) →
        sd (g * X * g⁻¹) q ≤ 4 * (5 * (scale L * ε)) →
        sd (g * Q μ * g⁻¹ * q) (q * (g * Q μ * g⁻¹)) ≤ 45 * (scale L * ε) := by
      intro X q h4 h5
      have b1 := sd_mul_left (g * Q μ * g⁻¹) q (g * X * g⁻¹)
      have b2 := sd_mul_right (g * X * g⁻¹) q (g * Q μ * g⁻¹)
      have b3 := sd_conj g (Q μ * X) (X * Q μ)
      have e1 : g * Q μ * g⁻¹ * (g * X * g⁻¹) = g * (Q μ * X) * g⁻¹ := by group
      have e2 : g * X * g⁻¹ * (g * Q μ * g⁻¹) = g * (X * Q μ) * g⁻¹ := by group
      rw [e1, sd_comm q] at b1
      rw [e2] at b2
      linarith [sd_triangle (g * Q μ * g⁻¹ * q) (g * (Q μ * X) * g⁻¹) (q * (g * Q μ * g⁻¹)),
        sd_triangle (g * (Q μ * X) * g⁻¹) (g * (X * Q μ) * g⁻¹) (q * (g * Q μ * g⁻¹))]
    exact exists_center_near (aux _ _ h2 hI) (aux _ _ h3 hJ)
  have h02 := h.corner hε hV (μ := 0) (ν := 2) (by decide)
  have h03 := h.corner hε hV (μ := 0) (ν := 3) (by decide)
  have h12 := h.corner hε hV (μ := 1) (ν := 2) (by decide)
  have h13 := h.corner hε hV (μ := 1) (ν := 3) (by decide)
  simp only [Prod.mk.injEq, Fin.reduceEq, and_false, false_and, ite_false, add_zero, center_zero,
    one_mul] at h02 h03 h12 h13
  obtain ⟨z0, hz0⟩ := key 0 h02 h03
  obtain ⟨z1, hz1⟩ := key 1 h12 h13
  exact ⟨g, (z0, z1), hz0, hz1, hI.trans (by linarith), hJ.trans (by linarith)⟩

end Axial

/-- Center transformations in the long directions `0, 1`. -/
def longCenter (z : ZMod 2 × ZMod 2) (U : GaugeConfig 2 L) : GaugeConfig 2 L := fun e =>
  center (if e.2 = 0 ∧ e.1 0 = -1 then z.1 else if e.2 = 1 ∧ e.1 1 = -1 then z.2 else 0) * U e

/-- The standard field without twisted action: `qI` and `qJ` on the seams of the directions
`2` and `3`, the identity elsewhere. -/
def flatField (L : Fin 4 → ℕ) : GaugeConfig 2 L := fun e =>
  if e.1 e.2 = -1 then (![1, 1, qI, qJ] : Fin 4 → SUN 2) e.2 else 1

/-- **Quantitative flatness.**  A field whose twisted plaquettes are within `ε` of the identity is
within `46 * scale L * ε` of the standard flat field up to the symmetries. -/
theorem NearlyFlat.exists_near_flatField {U : GaugeConfig 2 L} {ε : ℝ} (h : NearlyFlat 0 U ε)
    (hε : 0 ≤ ε) : ∃ (g : Site4D L → SUN 2) (z : ZMod 2 × ZMod 2),
      ∀ e, sd (longCenter z (gaugeTransform g U) e) (flatField L e) ≤ 46 * (scale L * ε) := by
  have hR : 0 ≤ scale L * ε := mul_nonneg (by linarith [one_le_scale (L := L)]) hε
  obtain ⟨g, hV⟩ := exists_isAxial U
  have hF := h.gauge g
  set V := gaugeTransform g U with hVdef
  obtain ⟨a, z, h0, h1, h2, h3⟩ := hF.holonomies hε hV
  refine ⟨fun x => a * g x, z, fun e => ?_⟩
  obtain ⟨x, μ⟩ := e
  have hW : gaugeTransform (fun x => a * g x) U (x, μ) = a * V (x, μ) * a⁻¹ := by
    rw [hVdef]; unfold gaugeTransform; group
  have hcases : ∀ μ : Fin 4, μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by decide
  unfold longCenter flatField
  rw [hW]
  by_cases hx : x μ = -1
  · have h4 := hF.near_seam' hε hV hx
    rw [← sd_conj a] at h4
    have h5 : ∀ q, sd (a * V (seamSite μ, μ) * a⁻¹) q ≤ 45 * (scale L * ε) →
        sd (a * V (x, μ) * a⁻¹) q ≤ 46 * (scale L * ε) := fun q hq => by
      linarith [sd_triangle (a * V (x, μ) * a⁻¹) (a * V (seamSite μ, μ) * a⁻¹) q]
    rcases hcases μ with rfl | rfl | rfl | rfl
    · simp only [hx, and_self, ite_true, Matrix.cons_val_zero]
      rw [← sd_mul_left (center z.1), ← mul_assoc, center_mul_self, one_mul, mul_one]
      exact h5 _ h0
    · simp only [hx, one_ne_zero, false_and, ite_false, and_self, ite_true, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [← sd_mul_left (center z.2), ← mul_assoc, center_mul_self, one_mul, mul_one]
      exact h5 _ h1
    · simp only [hx, Fin.reduceEq, false_and, ite_false, ite_true, center_zero, one_mul]
      exact h5 _ h2
    · simp only [hx, Fin.reduceEq, false_and, ite_false, ite_true, center_zero, one_mul]
      exact h5 _ h3
  · have h4 := hF.near_one' hε hV hx
    have e1 : center (if μ = 0 ∧ x 0 = -1 then z.1 else if μ = 1 ∧ x 1 = -1 then z.2 else 0) = 1 := by
      rw [ite_eq_right, ite_eq_right, center_zero]
      · rintro ⟨rfl, h⟩; exact hx h
      · rintro ⟨rfl, h⟩; exact hx h
    rw [ite_eq_right hx, e1, one_mul, show (1 : SUN 2) = a * 1 * a⁻¹ by group, sd_conj]
    linarith

/-- With flux through the long directions no field has small twisted plaquettes. -/
theorem NearlyFlat.one_le {U : GaugeConfig 2 L} {ε : ℝ} (h : NearlyFlat 1 U ε) (hε : 0 ≤ ε) :
    1 ≤ 185 * (scale L * ε) := by
  obtain ⟨g, hV⟩ := exists_isAxial U
  have hF := h.gauge g
  set V := gaugeTransform g U
  obtain ⟨a, z, h0, h1, -, -⟩ := hF.holonomies hε hV
  have h2 := hF.corner hε hV (μ := 0) (ν := 1) (by decide)
  simp only [Prod.mk.injEq, Fin.reduceEq, ite_false, and_self, ite_true, zero_add, center_one] at h2
  set P := V (seamSite 0, 0)
  set Q := V (seamSite 1, 1)
  have h3 := sd_mul_mul_le (a * P * a⁻¹) (center z.1) (a * Q * a⁻¹) (center z.2)
  have h4 := sd_mul_mul_le (a * Q * a⁻¹) (center z.2) (a * P * a⁻¹) (center z.1)
  rw [← sd_mul_left negOne, ← center_comm] at h4
  rw [← sd_conj a] at h2
  have e1 : a * P * a⁻¹ * (a * Q * a⁻¹) = a * (P * Q) * a⁻¹ := by group
  have e2 : negOne * (a * Q * a⁻¹ * (a * P * a⁻¹)) = a * (negOne * (Q * P)) * a⁻¹ := by
    rw [← mul_assoc a negOne, ← negOne_comm a]; group
  rw [e1, sd_comm] at h3
  rw [e2] at h4
  have h5 : sd (center z.1 * center z.2) (negOne * (center z.1 * center z.2)) = sd 1 negOne := by
    have := sd_mul_right 1 negOne (center z.1 * center z.2)
    rwa [one_mul] at this
  have h6 : (1 : ℝ) ≤ sd 1 negOne := by
    refine abs_le_of_sq_le_sq' ?_ (sd_nonneg _ _) |>.2
    rw [sd_comm, sd_sq_one, negOne_val, Matrix.trace_neg, Matrix.trace_one]
    norm_num
  linarith [sd_triangle (center z.1 * center z.2) (a * (P * Q) * a⁻¹)
      (negOne * (center z.1 * center z.2)),
    sd_triangle (a * (P * Q) * a⁻¹) (a * (negOne * (Q * P)) * a⁻¹)
      (negOne * (center z.1 * center z.2))]

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
