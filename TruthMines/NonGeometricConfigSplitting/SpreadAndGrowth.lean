module

public import TruthMines.NonGeometricConfigSplitting.MultiColorAveraging

/-!
# Diameter-2 Non-Geometric Parameter Bounds, Multi-Color Spread Sets, and Unique-Neighbor Set Growth

Implements the diameter-2 non-geometric parameter estimates (`pcc_nongeom_regime_bounds`),
multi-color `K`-spread set machinery (`spread_pairs_lemma`, `spread_pairs_dom_lemma`, `set_lemma`),
and the `h = 2` dense-branch-free 3-step unique-`k`-neighbor set-growth theorem
(`two_mark_growth_splitting`) closing the regime `r_k > U^45` when `h = 2` capped averaging's
upper window bound does not apply (`r_k < 2 * U^37 * μ_k^4`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NonGeometricConfigSplitting

open TruthMines.CliqueGeometrySplitting
open scoped BigOperators

/-- Irreducible base parameter `W = nonGeomW β Γ₀` preventing tactic polynomial expansion
of high powers `W ^ 250`. -/
@[irreducible] def nonGeomW (β Γ₀ : ℕ) : ℕ :=
  (β + 2) * (Γ₀ + 2)

/-- Explicit polynomial-power density threshold denominator `(nonGeomW β Γ₀) ^ 250` governing
the finite diameter-2 non-geometric PCC regime `nonGeomDensityDenom β Γ₀ * ρ^3 ≤ |V|^2`
(a quantitative finite form of Sun & Wilmes's `ρ = o(|V|^{2/3})`, *STOC 2015*, Lemma 3.4(a)). -/
def nonGeomDensityDenom (β Γ₀ : ℕ) : ℕ :=
  (nonGeomW β Γ₀) ^ 250

/-- Irreducible base parameter `U = (7 * (nonGeomW β Γ₀)^3 + 2) * 4` matching
`averagingPinBound 2 (7 * W^3)` for the `h = 2` capped neighbor-averaging regime. -/
@[irreducible] def nonGeomBase (β Γ₀ : ℕ) : ℕ :=
  (7 * ((nonGeomW β Γ₀) ^ 3) + 2) * 4

/-- Explicit `O_{β, Γ₀}(log n)` individualization budget for non-geometric primitive coherent
configurations (`(nonGeomBase β Γ₀) ^ 250 * (⌊log n⌋ + 1)`). Summing the valency-balance
hypothesis `ρ ≤ β * n_j` over `j ∈ J` implies `|J| ≤ β` (hence `rank ≤ β + 2`), so for fixed
`(β, Γ₀)` this gives a bounded-rank logarithmic bound with explicit polynomial dependence on
`(β, Γ₀)`. -/
noncomputable def nonGeometricPinBound (β Γ₀ n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else ((nonGeomBase β Γ₀) ^ 250) * (Nat.floor (Real.log (n : ℝ)) + 1)

private lemma nonGeomW_def (β Γ₀ : ℕ) : nonGeomW β Γ₀ = (β + 2) * (Γ₀ + 2) := by
  unfold nonGeomW; rfl

lemma nonGeomBase_def (β Γ₀ : ℕ) : nonGeomBase β Γ₀ = (7 * ((nonGeomW β Γ₀) ^ 3) + 2) * 4 := by
  unfold nonGeomBase; rfl

lemma nonGeomW_le {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀) :
    9 ≤ nonGeomW β Γ₀ ∧ β ≤ nonGeomW β Γ₀ ∧ Γ₀ ≤ nonGeomW β Γ₀ := by
  rw [nonGeomW_def]
  exact ⟨Nat.mul_le_mul (show 3 ≤ β + 2 by omega) (show 3 ≤ Γ₀ + 2 by omega),
    (Nat.le_add_right β 2).trans (Nat.le_mul_of_pos_right _ (by omega)),
    (Nat.le_add_right Γ₀ 2).trans (Nat.le_mul_of_pos_left _ (by omega))⟩

lemma nonGeomBase_bounds {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀) :
    let W := nonGeomW β Γ₀
    let U := nonGeomBase β Γ₀
    9 ≤ W ∧ 20420 ≤ U ∧ W ≤ U ∧ W ^ 3 ≤ U ∧ U ≤ W ^ 5 ∧ U ^ 52 ≤ W ^ 247 := by
  intro W U
  have hW_ge9 : 9 ≤ W := (nonGeomW_le hβ hΓ₀).1
  have hW3_ge : 729 ≤ W ^ 3 := by
    have := Nat.pow_le_pow_left hW_ge9 3
    exact (by norm_num : 729 ≤ 9 ^ 3).trans this
  have hU_eq : U = 28 * W ^ 3 + 8 := by dsimp [U, W]; rw [nonGeomBase_def]; ring
  have hU_ge : 20420 ≤ U := by omega
  have hW3_le_U : W ^ 3 ≤ U := by omega
  have hW_le_U : W ≤ U := by
    have : W ≤ W ^ 3 := by
      have h1 : W ^ 1 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      rwa [pow_one] at h1
    exact this.trans hW3_le_U
  have hU_le_29W3 : U ≤ 29 * W ^ 3 := by omega
  have hU_le_W5 : U ≤ W ^ 5 := by
    have h29 : 29 ≤ W ^ 2 :=
      (by norm_num : 29 ≤ 9 ^ 2).trans (Nat.pow_le_pow_left hW_ge9 2)
    calc
      U ≤ 29 * W ^ 3 := hU_le_29W3
      _ ≤ W ^ 2 * W ^ 3 := Nat.mul_le_mul_right _ h29
      _ = W ^ 5 := by rw [← pow_add]
  have hU4_le_W19 : U ^ 4 ≤ W ^ 19 := by
    have h29_4 : 29 ^ 4 ≤ W ^ 7 :=
      (by norm_num : 29 ^ 4 ≤ 9 ^ 7).trans (Nat.pow_le_pow_left hW_ge9 7)
    calc
      U ^ 4 ≤ (29 * W ^ 3) ^ 4 := Nat.pow_le_pow_left hU_le_29W3 4
      _ = 29 ^ 4 * W ^ 12 := by rw [mul_pow, ← pow_mul]
      _ ≤ W ^ 7 * W ^ 12 := Nat.mul_le_mul_right _ h29_4
      _ = W ^ 19 := by rw [← pow_add]
  have hU52 : U ^ 52 ≤ W ^ 247 := by
    calc
      U ^ 52 = (U ^ 4) ^ 13 := by rw [← pow_mul]
      _ ≤ (W ^ 19) ^ 13 := Nat.pow_le_pow_left hU4_le_W19 13
      _ = W ^ 247 := by rw [← pow_mul]
  exact ⟨hW_ge9, hU_ge, hW_le_U, hW3_le_U, hU_le_W5, hU52⟩

/-! ## Diameter-2 Non-Geometric Parameter Inequalities (`n > U^250`) -/

section ParameterBounds

variable {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [DecidableEq C]

/-- Consolidated parameter estimates in the large-`|V|` diameter-2 non-geometric PCC regime
`(nonGeomBase β Γ₀) ^ 250 < |V|`. -/
lemma pcc_nongeom_regime_bounds
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hDensity : nonGeomDensityDenom β Γ₀ * (cfg.nondomDeg domColor) ^ 3 ≤ (Fintype.card V) ^ 2)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k)
    (hLargeN : (nonGeomBase β Γ₀) ^ 250 < Fintype.card V) :
    let W : ℕ := nonGeomW β Γ₀
    let H := cfg.toHomogeneousCoherentConfig
    let dk := cfg.valency k
    let μk := cfg.p domColor k k
    let Λk := nondomMaxOverlap H domColor k
    let pk : ℝ := (dk : ℝ) / (Fintype.card V : ℝ)
    let rk : ℝ := (Λk : ℝ) / (μk : ℝ)
    9 ≤ W ∧
    W ^ 250 * cfg.nondomDeg domColor < Fintype.card V ∧
    1 ≤ μk ∧
    cfg.valency domColor ≤ dk ^ 2 ∧
    (Fintype.card V : ℝ) ≤ 2 * ((dk : ℝ) ^ 2) ∧
    W ^ 249 ≤ dk ∧
    pk ≤ 1 / ((W : ℝ) ^ 250) ∧
    (7 : ℝ) / 8 * ((dk : ℝ) * pk) ≤ (μk : ℝ) ∧
    (μk : ℝ) ≤ (9 : ℝ) / 8 * ((dk : ℝ) * pk) ∧
    Λk ≤ β * cfg.nondomLambda domColor k ∧
    4 * Λk + 4 ≤ dk ∧
    pk * (rk ^ 2) ≤ 2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ) ∧
    pk * rk ≤ 1 / ((W : ℝ) ^ 123) := by
  intro W H dk μk Λk pk rk
  rcases nonGeomBase_bounds hβ hΓ₀ with ⟨hW_ge9, hU_ge0, hW_le_U, hW3_le_U, _hU_le_W5, _hU52⟩
  let U : ℕ := nonGeomBase β Γ₀
  change 9 ≤ W at hW_ge9
  change 20420 ≤ U at hU_ge0
  change W ≤ U at hW_le_U
  change W ^ 3 ≤ U at hW3_le_U
  change U ^ 250 < Fintype.card V at hLargeN
  change W ^ 250 * (cfg.nondomDeg domColor) ^ 3 ≤ (Fintype.card V) ^ 2 at hDensity
  have hβ_le_W : β ≤ W := (nonGeomW_le hβ hΓ₀).2.1
  have hΓ_le_W : Γ₀ ≤ W := (nonGeomW_le hβ hΓ₀).2.2
  have hW_pos_nat : 0 < W := by linarith
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos_nat
  let n := Fintype.card V
  let n₁ := cfg.valency domColor
  let ρ := cfg.nondomDeg domColor
  let lam := cfg.nondomLambda domColor k
  have hn_eq : n = 1 + n₁ + ρ := H.card_V_eq_one_add_dom_add_nondom hDomNe
  have hn_le_2n₁ : n ≤ 2 * n₁ := by linarith
  have hdk_pos_nat : 1 ≤ dk := H.valency_pos k
  have hdk_le_ρ : dk ≤ ρ := Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hk
  have hρ_pos : 1 ≤ ρ := hdk_pos_nat.trans hdk_le_ρ
  have hU_pos_nat : 0 < U := by linarith
  -- 1. `W^250 ≤ U^84`, so `(W^250)^2 ≤ U^168 ≤ U^250 < n`, hence `W^250 * ρ < n`:
  have hW250_sq_lt : (W ^ 250) ^ 2 < n := by
    have hW250_le : W ^ 250 ≤ U ^ 84 := by
      calc
        W ^ 250 = (W ^ 3) ^ 83 * W ^ 1 := by rw [← pow_mul, ← pow_add]
        _ ≤ U ^ 83 * U ^ 1 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hW3_le_U 83) (Nat.pow_le_pow_left hW_le_U 1)
        _ = U ^ 84 := by rw [← pow_add]
    have h1 : (W ^ 250) ^ 2 ≤ U ^ 250 := by
      calc
        (W ^ 250) ^ 2 ≤ (U ^ 84) ^ 2 := Nat.pow_le_pow_left hW250_le 2
        _ = U ^ 168 := by rw [← pow_mul]
        _ ≤ U ^ 250 := Nat.pow_le_pow_right hU_pos_nat (by norm_num)
    exact lt_of_le_of_lt h1 hLargeN
  have hW250_ρ_lt : W ^ 250 * ρ < n := by
    have hCubeLt : (W ^ 250 * ρ) ^ 3 < n ^ 3 := by
      obtain ⟨W250, hW250⟩ : ∃ x, W ^ 250 = x := ⟨_, rfl⟩
      rw [hW250] at hDensity hW250_sq_lt ⊢
      have h1 : (W250 * ρ) ^ 3 = (W250 ^ 2) * (W250 * ρ ^ 3) := by ring
      have h2 : (W250 ^ 2) * (W250 * ρ ^ 3) ≤ (W250 ^ 2) * n ^ 2 :=
        Nat.mul_le_mul_left (W250 ^ 2) hDensity
      have h3 : (W250 ^ 2) * n ^ 2 < n * n ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hW250_sq_lt (by positivity : 0 < n ^ 2)
      have h4 : n * n ^ 2 = n ^ 3 := by ring
      linarith
    by_contra hge
    have : n ^ 3 ≤ (W ^ 250 * ρ) ^ 3 := Nat.pow_le_pow_left (not_lt.1 hge) 3
    linarith
  -- 2. `ρ^3 < n₁^2`, hence `1 ≤ μk` and `n₁ ≤ dk^2`.
  have hCubeN1 : ρ ^ 3 < n₁ ^ 2 := by
    have hW250_ge5 : 5 ≤ W ^ 250 := by
      have h1 : W ^ 1 ≤ W ^ 250 := Nat.pow_le_pow_right hW_pos_nat (by norm_num)
      rw [pow_one] at h1
      exact (by norm_num : 5 ≤ 9).trans (hW_ge9.trans h1)
    have hρ3_pos : 1 ≤ ρ ^ 3 := Nat.one_le_pow 3 ρ hρ_pos
    have h5ρ3 : 5 * ρ ^ 3 ≤ 4 * n₁ ^ 2 := by
      calc
        5 * ρ ^ 3 ≤ W ^ 250 * ρ ^ 3 := Nat.mul_le_mul_right _ hW250_ge5
        _ ≤ n ^ 2 := hDensity
        _ ≤ (2 * n₁) ^ 2 := Nat.pow_le_pow_left hn_le_2n₁ 2
        _ = 4 * n₁ ^ 2 := by ring
    linarith
  rcases pcc_valency_sq_ge_dom_of_cube_lt cfg hDomNe hDomSymm hCubeN1 hk with ⟨hμk_pos, hn₁_le_dk2⟩
  have hn_le_2dk2_nat : n ≤ 2 * dk ^ 2 := hn_le_2n₁.trans (Nat.mul_le_mul_left 2 hn₁_le_dk2)
  have hn_le_2dk2 : (n : ℝ) ≤ 2 * ((dk : ℝ) ^ 2) := by exact_mod_cast hn_le_2dk2_nat
  -- 3. `W^249 ≤ dk` (from `2 * (W^249)^2 < (W^250)^2 < n ≤ 2 * dk^2`) and `pk ≤ 1 / W^250`.
  have hW249_le_dk : W ^ 249 ≤ dk := by
    by_contra hlt
    have hdk_lt : dk < W ^ 249 := not_le.1 hlt
    have h1 : 2 * dk ^ 2 < (W ^ 250) ^ 2 := by
      have hsq : dk ^ 2 ≤ (W ^ 249) ^ 2 := Nat.pow_le_pow_left (le_of_lt hdk_lt) 2
      have hEq : W ^ 2 * ((W ^ 249) ^ 2) = (W ^ 250) ^ 2 := by
        rw [← mul_pow, ← pow_succ']
      calc
        2 * dk ^ 2 ≤ 2 * ((W ^ 249) ^ 2) := Nat.mul_le_mul_left 2 hsq
        _ < W ^ 2 * ((W ^ 249) ^ 2) :=
          Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by norm_num : 2 < 9 ^ 2) (Nat.pow_le_pow_left hW_ge9 2))
            (Nat.pow_pos (Nat.pow_pos hW_pos_nat))
        _ = (W ^ 250) ^ 2 := hEq
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : (0 : ℝ) < (dk : ℝ) := by exact_mod_cast hdk_pos_nat
  have hW250_dk : W ^ 250 * dk < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hdk_le_ρ) hW250_ρ_lt
  have hpk_le : pk ≤ 1 / ((W : ℝ) ^ 250) := by
    have hR : ((W : ℝ) ^ 250) * (dk : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hW250_dk)
    dsimp [pk]
    rw [div_le_div_iff₀ hn_pos (pow_pos hW_pos 250)]
    linarith
  -- 4. Tight bounds on `μk`: `(7 / 8) * (dk * pk) ≤ μk ≤ (9 / 8) * (dk * pk)`.
  have hk_ne_diag : k ≠ cfg.diagColor := (H.mem_nondomColors_iff domColor k).1 hk |>.2
  have hTriDom : n₁ * μk = dk * cfg.p k k domColor := by
    have h := valency_mul_p_transpose_eq H domColor k
    rwa [hkSymm, hDomSymm] at h
  have hRowK : 1 + cfg.p k k domColor + lam = dk :=
    one_add_p_dom_add_nondomLambda_eq_valency H hDomNe hk_ne_diag
  have h16ρ_lt_n : 16 * (1 + ρ) ≤ n := by
    have hW250_ge32 : 32 ≤ W ^ 250 := by
      have h1 : W ^ 2 ≤ W ^ 250 := Nat.pow_le_pow_right hW_pos_nat (by norm_num)
      have h81 : 9 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hW_ge9 2
      linarith [show 32 ≤ 9 ^ 2 by norm_num]
    have h1 : 32 * ρ < n := lt_of_le_of_lt (Nat.mul_le_mul_right ρ hW250_ge32) hW250_ρ_lt
    linarith
  have hn₁_ge_15_16 : 15 * n ≤ 16 * n₁ := by linarith [hn_eq, h16ρ_lt_n]
  have hμk_ub : (μk : ℝ) ≤ (9 : ℝ) / 8 * ((dk : ℝ) * pk) := by
    have hn₁μ_le : n₁ * μk ≤ dk ^ 2 := by
      have hp_le : cfg.p k k domColor ≤ dk := by linarith [hRowK]
      calc
        n₁ * μk = dk * cfg.p k k domColor := hTriDom
        _ ≤ dk * dk := Nat.mul_le_mul_left dk hp_le
        _ = dk ^ 2 := (sq dk).symm
    have hNat : 15 * n * μk ≤ 16 * dk ^ 2 := by
      calc
        15 * n * μk = (15 * n) * μk := by ring
        _ ≤ (16 * n₁) * μk := Nat.mul_le_mul_right μk hn₁_ge_15_16
        _ = 16 * (n₁ * μk) := by ring
        _ ≤ 16 * dk ^ 2 := Nat.mul_le_mul_left 16 hn₁μ_le
    have hR : 15 * (n : ℝ) * (μk : ℝ) ≤ 16 * ((dk : ℝ) ^ 2) := by exact_mod_cast hNat
    dsimp [pk]
    rw [show (9 : ℝ) / 8 * ((dk : ℝ) * ((dk : ℝ) / (n : ℝ))) = (9 * ((dk : ℝ) ^ 2)) / (8 * (n : ℝ)) by
      ring]
    rw [le_div_iff₀ (by positivity)]
    linarith [hR]
  -- Bound `lam ≤ dk / 1024`:
  have h1024_lam_le_dk : 1024 * lam ≤ dk := by
    have hn₁μ_le : n₁ * μk ≤ dk ^ 2 := by
      have hp_le : cfg.p k k domColor ≤ dk := by linarith [hRowK]
      calc
        n₁ * μk = dk * cfg.p k k domColor := hTriDom
        _ ≤ dk * dk := Nat.mul_le_mul_left dk hp_le
        _ = dk ^ 2 := (sq dk).symm
    have hn_lam2 : 15 * n * lam ^ 2 ≤ 16 * Γ₀ * dk ^ 3 := by
      calc
        15 * n * lam ^ 2 ≤ 15 * n * (Γ₀ * dk * μk) := Nat.mul_le_mul_left _ hNonGeom
        _ = Γ₀ * dk * ((15 * n) * μk) := by ring
        _ ≤ Γ₀ * dk * ((16 * n₁) * μk) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right μk hn₁_ge_15_16)
        _ = 16 * Γ₀ * dk * (n₁ * μk) := by ring
        _ ≤ 16 * Γ₀ * dk * dk ^ 2 := Nat.mul_le_mul_left _ hn₁μ_le
        _ = 16 * Γ₀ * dk ^ 3 := by ring
    have hSqLt : (1024 * lam) ^ 2 * (W ^ 250 * dk) ≤ dk ^ 2 * (W ^ 250 * dk) := by
      have hW_pow : 1024 ^ 2 * 16 * W ≤ 15 * W ^ 250 := by
        have h1 : 1024 ^ 2 * 16 ≤ 15 * 9 ^ 8 := by norm_num
        have h2 : 9 ^ 8 ≤ W ^ 8 := Nat.pow_le_pow_left hW_ge9 8
        have h3 : W ^ 9 ≤ W ^ 250 := Nat.pow_le_pow_right hW_pos_nat (by norm_num)
        calc
          1024 ^ 2 * 16 * W ≤ (15 * 9 ^ 8) * W := Nat.mul_le_mul_right W h1
          _ ≤ (15 * W ^ 8) * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 15 h2)
          _ = 15 * W ^ 9 := by ring
          _ ≤ 15 * W ^ 250 := Nat.mul_le_mul_left 15 h3
      have hA : 15 * W ^ 250 * dk * lam ^ 2 ≤ 16 * W * dk ^ 3 := by
        have hEq1 : 15 * W ^ 250 * dk = 15 * (W ^ 250 * dk) := Nat.mul_assoc 15 _ dk
        calc
          15 * W ^ 250 * dk * lam ^ 2 = (15 * (W ^ 250 * dk)) * lam ^ 2 := by rw [hEq1]
          _ ≤ (15 * n) * lam ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (le_of_lt hW250_dk))
          _ = 15 * n * lam ^ 2 := rfl
          _ ≤ 16 * Γ₀ * dk ^ 3 := hn_lam2
          _ ≤ 16 * W * dk ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hΓ_le_W)
      have hB := Nat.mul_le_mul_left (1024 ^ 2) hA
      have hC : 1024 ^ 2 * (16 * W * dk ^ 3) ≤ (15 * W ^ 250) * dk ^ 3 := by
        have hAssoc : 1024 ^ 2 * (16 * W * dk ^ 3) = (1024 ^ 2 * 16 * W) * dk ^ 3 := by
          simp only [Nat.mul_assoc]
        rw [hAssoc]
        exact Nat.mul_le_mul_right _ hW_pow
      have hD : 15 * ((1024 * lam) ^ 2 * (W ^ 250 * dk)) ≤ 15 * (dk ^ 2 * (W ^ 250 * dk)) := by
        obtain ⟨W250, hW250⟩ : ∃ x, W ^ 250 = x := ⟨_, rfl⟩
        rw [hW250] at hB hC ⊢
        calc
          15 * ((1024 * lam) ^ 2 * (W250 * dk))
            = 1024 ^ 2 * (15 * W250 * dk * lam ^ 2) := by ring
          _ ≤ 1024 ^ 2 * (16 * W * dk ^ 3) := hB
          _ ≤ (15 * W250) * dk ^ 3 := hC
          _ = 15 * (dk ^ 2 * (W250 * dk)) := by ring
      exact Nat.le_of_mul_le_mul_left hD (by norm_num)
    have hSq : (1024 * lam) ^ 2 ≤ dk ^ 2 :=
      Nat.le_of_mul_le_mul_right hSqLt (Nat.mul_pos (Nat.pow_pos hW_pos_nat) hdk_pos_nat)
    by_contra hgt
    have : dk ^ 2 < (1024 * lam) ^ 2 := Nat.pow_lt_pow_left (not_le.1 hgt) (by norm_num)
    linarith
  have hμk_lb : (7 : ℝ) / 8 * ((dk : ℝ) * pk) ≤ (μk : ℝ) := by
    have hdk_ge1024 : 1024 ≤ dk := by
      have h1 : W ^ 4 ≤ W ^ 249 := Nat.pow_le_pow_right hW_pos_nat (by norm_num)
      have h9 : 9 ^ 4 ≤ W ^ 4 := Nat.pow_le_pow_left hW_ge9 4
      have h6561 : 6561 ≤ W ^ 249 := (show 6561 ≤ 9 ^ 4 by norm_num).trans (h9.trans h1)
      exact (show 1024 ≤ 6561 by norm_num).trans (h6561.trans hW249_le_dk)
    have hpDom_lb : 7 * dk ≤ 8 * cfg.p k k domColor := by
      linarith [hRowK, h1024_lam_le_dk, hdk_ge1024]
    have hNat : 7 * dk ^ 2 ≤ 8 * n * μk := by
      calc
        7 * dk ^ 2 = dk * (7 * dk) := by ring
        _ ≤ dk * (8 * cfg.p k k domColor) := Nat.mul_le_mul_left dk hpDom_lb
        _ = 8 * (dk * cfg.p k k domColor) := by ring
        _ = 8 * (n₁ * μk) := by rw [← hTriDom]
        _ ≤ 8 * (n * μk) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right μk (by linarith [hn_eq]))
        _ = 8 * n * μk := by ring
    have hR : 7 * ((dk : ℝ) ^ 2) ≤ 8 * (n : ℝ) * (μk : ℝ) := by exact_mod_cast hNat
    dsimp [pk]
    rw [show (7 : ℝ) / 8 * ((dk : ℝ) * ((dk : ℝ) / (n : ℝ))) = (7 * ((dk : ℝ) ^ 2)) / (8 * (n : ℝ)) by
      ring]
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- 5. `Λk ≤ β * lam`, `4 * Λk + 4 ≤ dk`, `pk * rk^2 ≤ 2 * β^2 * Γ₀`, `pk * rk ≤ 1 / W^123`.
  have hΛk_le_βlam : Λk ≤ β * lam := by
    dsimp only [Λk]
    unfold nondomMaxOverlap
    refine Finset.sup_le fun ℓ hℓJ => ?_
    have hTri := valency_mul_p_transpose_eq H ℓ k
    rw [hkSymm] at hTri
    have hℓtJ : cfg.transpose ℓ ∈ cfg.nondomColors domColor :=
      H.nondomColors_transpose_mem hDomSymm hℓJ
    have hp_le : cfg.p k k (cfg.transpose ℓ) ≤ lam :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hℓtJ
    have hBalℓ : dk ≤ β * cfg.valency ℓ := hdk_le_ρ.trans (hBalance ℓ hℓJ)
    have hMul : cfg.p ℓ k k * cfg.valency ℓ ≤ (β * lam) * cfg.valency ℓ := by
      calc
        cfg.p ℓ k k * cfg.valency ℓ = cfg.valency ℓ * cfg.p ℓ k k := Nat.mul_comm _ _
        _ = dk * cfg.p k k (cfg.transpose ℓ) := hTri
        _ ≤ (β * cfg.valency ℓ) * lam := Nat.mul_le_mul hBalℓ hp_le
        _ = (β * lam) * cfg.valency ℓ := by ring
    exact Nat.le_of_mul_le_mul_right hMul (H.valency_pos ℓ)
  have h4Λk_le_dk : 4 * Λk + 4 ≤ dk := by
    have hn₁μ_le : n₁ * μk ≤ dk ^ 2 := by
      have hp_le : cfg.p k k domColor ≤ dk := by linarith [hRowK]
      calc
        n₁ * μk = dk * cfg.p k k domColor := hTriDom
        _ ≤ dk * dk := Nat.mul_le_mul_left dk hp_le
        _ = dk ^ 2 := (sq dk).symm
    have h15_lam2 : 15 * W ^ 250 * dk * lam ^ 2 ≤ 16 * W * dk ^ 3 := by
      have hEq1 : 15 * W ^ 250 * dk = 15 * (W ^ 250 * dk) := Nat.mul_assoc 15 _ dk
      calc
        15 * W ^ 250 * dk * lam ^ 2 = (15 * (W ^ 250 * dk)) * lam ^ 2 := by rw [hEq1]
        _ ≤ (15 * n) * lam ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (le_of_lt hW250_dk))
        _ = 15 * n * lam ^ 2 := rfl
        _ ≤ 15 * n * (Γ₀ * dk * μk) := Nat.mul_le_mul_left _ hNonGeom
        _ = Γ₀ * dk * ((15 * n) * μk) := by ring
        _ ≤ Γ₀ * dk * ((16 * n₁) * μk) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right μk hn₁_ge_15_16)
        _ = 16 * Γ₀ * dk * (n₁ * μk) := by ring
        _ ≤ 16 * W * dk * dk ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right dk (Nat.mul_le_mul_left 16 hΓ_le_W)) hn₁μ_le
        _ = 16 * W * dk ^ 3 := by ring
    have h8βlam_le : 8 * β * lam ≤ dk := by
      have hPow : 64 * W ^ 2 * 16 * W ≤ 15 * W ^ 250 := by
        have h1 : 64 * 16 ≤ 15 * 9 ^ 3 := by norm_num
        have h2 : 9 ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left hW_ge9 3
        have h3 : W ^ 6 ≤ W ^ 250 := Nat.pow_le_pow_right hW_pos_nat (by norm_num)
        calc
          64 * W ^ 2 * 16 * W = (64 * 16) * W ^ 3 := by ring
          _ ≤ (15 * 9 ^ 3) * W ^ 3 := Nat.mul_le_mul_right _ h1
          _ ≤ (15 * W ^ 3) * W ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 h2)
          _ = 15 * W ^ 6 := by ring
          _ ≤ 15 * W ^ 250 := Nat.mul_le_mul_left 15 h3
      have hMul : 15 * W ^ 250 * dk * (8 * β * lam) ^ 2 ≤ 15 * W ^ 250 * dk * dk ^ 2 := by
        obtain ⟨W250, hW250⟩ : ∃ x, W ^ 250 = x := ⟨_, rfl⟩
        rw [hW250] at h15_lam2 hPow ⊢
        calc
          15 * W250 * dk * (8 * β * lam) ^ 2
            = 64 * β ^ 2 * (15 * W250 * dk * lam ^ 2) := by ring
          _ ≤ 64 * W ^ 2 * (16 * W * dk ^ 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hβ_le_W 2)) h15_lam2
          _ = (64 * W ^ 2 * 16 * W) * dk ^ 3 := by ring
          _ ≤ (15 * W250) * dk ^ 3 := Nat.mul_le_mul_right _ hPow
          _ = 15 * W250 * dk * dk ^ 2 := by ring
      have hSq : (8 * β * lam) ^ 2 ≤ dk ^ 2 :=
        Nat.le_of_mul_le_mul_left hMul (by positivity : 0 < 15 * W ^ 250 * dk)
      by_contra hgt
      have : dk ^ 2 < (8 * β * lam) ^ 2 := Nat.pow_lt_pow_left (not_le.1 hgt) (by norm_num)
      linarith
    have hdk_ge8 : 8 ≤ dk := by
      have h1 : W ^ 1 ≤ W ^ 249 := Nat.pow_le_pow_right hW_pos_nat (by norm_num)
      rw [pow_one] at h1
      exact (show 8 ≤ 9 by norm_num).trans ((hW_ge9.trans h1).trans hW249_le_dk)
    have h8Λ : 8 * Λk ≤ dk :=
      (Nat.mul_le_mul_left 8 hΛk_le_βlam).trans (by rw [← Nat.mul_assoc]; exact h8βlam_le)
    linarith [h8Λ, hdk_ge8]
  have hμk_pos_R : (0 : ℝ) < (μk : ℝ) := by exact_mod_cast hμk_pos
  have hpkrk2 : pk * (rk ^ 2) ≤ 2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ) := by
    dsimp [rk]
    have hΛR : (Λk : ℝ) ≤ (β : ℝ) * (lam : ℝ) := by exact_mod_cast hΛk_le_βlam
    have hNGR : (lam : ℝ) ^ 2 ≤ (Γ₀ : ℝ) * (dk : ℝ) * (μk : ℝ) := by exact_mod_cast hNonGeom
    have hΛ2 : (Λk : ℝ) ^ 2 ≤ ((β : ℝ) ^ 2) * (Γ₀ : ℝ) * (dk : ℝ) * (μk : ℝ) := by
      calc
        (Λk : ℝ) ^ 2 ≤ ((β : ℝ) * (lam : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hΛR 2
        _ = ((β : ℝ) ^ 2) * ((lam : ℝ) ^ 2) := by ring
        _ ≤ ((β : ℝ) ^ 2) * ((Γ₀ : ℝ) * (dk : ℝ) * (μk : ℝ)) :=
          mul_le_mul_of_nonneg_left hNGR (sq_nonneg _)
        _ = ((β : ℝ) ^ 2) * (Γ₀ : ℝ) * (dk : ℝ) * (μk : ℝ) := by ring
    have hpk_pos : 0 < pk := by dsimp [pk]; positivity
    rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hμk_pos_R 2)]
    calc
      pk * ((Λk : ℝ) ^ 2)
        ≤ pk * (((β : ℝ) ^ 2) * (Γ₀ : ℝ) * (dk : ℝ) * (μk : ℝ)) :=
          mul_le_mul_of_nonneg_left hΛ2 (le_of_lt hpk_pos)
      _ = ((β : ℝ) ^ 2) * (Γ₀ : ℝ) * ((dk : ℝ) * pk) * (μk : ℝ) := by ring
      _ ≤ ((β : ℝ) ^ 2) * (Γ₀ : ℝ) * ((8 : ℝ) / 7 * (μk : ℝ)) * (μk : ℝ) := by
          have h1 : (dk : ℝ) * pk ≤ (8 : ℝ) / 7 * (μk : ℝ) := by linarith [hμk_lb]
          have hnonneg : 0 ≤ ((β : ℝ) ^ 2) * (Γ₀ : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hnonneg) (le_of_lt hμk_pos_R)
      _ ≤ 2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ) * ((μk : ℝ) ^ 2) := by
          have : 0 ≤ ((β : ℝ) ^ 2) * (Γ₀ : ℝ) * ((μk : ℝ) ^ 2) := by positivity
          linarith
  have hpkrk_le : pk * rk ≤ 1 / ((W : ℝ) ^ 123) := by
    have hSq : (pk * rk) ^ 2 ≤ (1 / ((W : ℝ) ^ 123)) ^ 2 := by
      have h2β2Γ : 2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ) ≤ (W : ℝ) ^ 4 := by
        have hNat : 2 * β ^ 2 * Γ₀ ≤ W ^ 4 := by
          calc
            2 * β ^ 2 * Γ₀ ≤ 9 * W ^ 2 * W :=
              Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hβ_le_W 2)) hΓ_le_W
            _ ≤ W * W ^ 2 * W :=
              Nat.mul_le_mul_right W (Nat.mul_le_mul_right (W ^ 2) hW_ge9)
            _ = W ^ 4 := by ring
        exact_mod_cast hNat
      calc
        (pk * rk) ^ 2 = pk * (pk * (rk ^ 2)) := by ring
        _ ≤ (1 / ((W : ℝ) ^ 250)) * (2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ)) :=
            mul_le_mul hpk_le hpkrk2 (by dsimp [pk, rk]; positivity) (by positivity)
        _ ≤ (1 / ((W : ℝ) ^ 250)) * ((W : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left h2β2Γ (by positivity)
        _ = 1 / ((W : ℝ) ^ 246) := by
            have hne4 : ((W : ℝ) ^ 4) ≠ 0 := pow_ne_zero 4 (ne_of_gt hW_pos)
            rw [one_div_mul_eq_div, show (250 : ℕ) = 246 + 4 by norm_num, pow_add,
              show ((W : ℝ) ^ 4) / (((W : ℝ) ^ 246) * ((W : ℝ) ^ 4)) =
                (1 * ((W : ℝ) ^ 4)) / (((W : ℝ) ^ 246) * ((W : ℝ) ^ 4)) by rw [one_mul],
              mul_div_mul_right 1 _ hne4]
        _ = (1 / ((W : ℝ) ^ 123)) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hSq
  exact ⟨hW_ge9, hW250_ρ_lt, hμk_pos, hn₁_le_dk2, hn_le_2dk2, hW249_le_dk, hpk_le, hμk_lb,
    hμk_ub, hΛk_le_βlam, h4Λk_le_dk, hpkrk2, hpkrk_le⟩

/-- In the large-`|V|` diameter-2 non-geometric PCC regime, any mean cap `κ ≤ W ^ 119`
automatically satisfies both the global dominant-mass hypothesis
`((1 + ρ : ℕ) : ℝ) * κ ≤ |V| / 16` and the local overlap-cap hypothesis
`((maxInOverlap H k + 1 : ℕ) : ℝ) * κ ≤ n_k / 16` of `config_pair_criterion`. -/
private lemma pcc_density_caps_of_le
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hDensity : nonGeomDensityDenom β Γ₀ * (cfg.nondomDeg domColor) ^ 3 ≤ (Fintype.card V) ^ 2)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k)
    (hLargeN : (nonGeomBase β Γ₀) ^ 250 < Fintype.card V)
    {κ : ℝ} (hκ_nn : 0 ≤ κ) (hκ_le : κ ≤ ((nonGeomW β Γ₀ : ℕ) : ℝ) ^ 119) :
    let H := cfg.toHomogeneousCoherentConfig
    ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) * κ ≤ (Fintype.card V : ℝ) / 16 ∧
    ((maxInOverlap H k + 1 : ℕ) : ℝ) * κ ≤ (cfg.valency k : ℝ) / 16 := by
  intro H
  let W : ℕ := nonGeomW β Γ₀
  change κ ≤ ((W : ℕ) : ℝ) ^ 119 at hκ_le
  rcases pcc_nongeom_regime_bounds cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity
    hBalance hk hkSymm hNonGeom hLargeN with ⟨hW_ge9, hW250_ρ_lt, hμk_pos, _hn₁_le_dk2,
    _hn_le_2dk2, hW249_le_dk, hpk_le, _hμk_lb, hμk_ub, _hΛk_le, _h4Λk, _hpkrk2, hpkrk_le⟩
  let dk := cfg.valency k
  let μk := cfg.p domColor k k
  let Λk := nondomMaxOverlap H domColor k
  let pk : ℝ := (dk : ℝ) / (Fintype.card V : ℝ)
  let rk : ℝ := (Λk : ℝ) / (μk : ℝ)
  have hW_pos_nat : 0 < W := by omega
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos_nat
  have hdk_pos_nat : 1 ≤ dk := H.valency_pos k
  have hdk_le_ρ : dk ≤ cfg.nondomDeg domColor :=
    Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hk
  have hρ_pos : 1 ≤ cfg.nondomDeg domColor := hdk_pos_nat.trans hdk_le_ρ
  -- 1. Global dominant-mass cap:
  have hDomMass : ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) * κ ≤ (Fintype.card V : ℝ) / 16 := by
    have hNat : 32 * W ^ 119 * (1 + cfg.nondomDeg domColor) ≤ 2 * (W ^ 250 * cfg.nondomDeg domColor) := by
      have h1 : 1 + cfg.nondomDeg domColor ≤ 2 * cfg.nondomDeg domColor := by linarith [hρ_pos]
      have h2 : 32 * W ^ 119 ≤ W ^ 250 := by
        have ha : 32 ≤ W ^ 2 := by
          have : 9 ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hW_ge9 2
          linarith [show 32 ≤ 9 ^ 2 by norm_num]
        have hb : W ^ 121 ≤ W ^ 250 := Nat.pow_le_pow_right hW_pos_nat (by norm_num)
        calc
          32 * W ^ 119 ≤ W ^ 2 * W ^ 119 := Nat.mul_le_mul_right _ ha
          _ = W ^ 121 := by rw [← pow_add]
          _ ≤ W ^ 250 := hb
      calc
        32 * W ^ 119 * (1 + cfg.nondomDeg domColor)
          ≤ (W ^ 250) * (2 * cfg.nondomDeg domColor) := Nat.mul_le_mul h2 h1
        _ = 2 * (W ^ 250 * cfg.nondomDeg domColor) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (W ^ 250) 2, Nat.mul_assoc]
    have hNat2 : 16 * W ^ 119 * (1 + cfg.nondomDeg domColor) ≤ Fintype.card V := by
      have hLt : 2 * (W ^ 250 * cfg.nondomDeg domColor) ≤ 2 * Fintype.card V :=
        Nat.mul_le_mul_left 2 (le_of_lt hW250_ρ_lt)
      have h32 : 2 * (16 * W ^ 119 * (1 + cfg.nondomDeg domColor)) ≤ 2 * Fintype.card V := by
        have hEq : 2 * (16 * W ^ 119 * (1 + cfg.nondomDeg domColor)) =
            32 * W ^ 119 * (1 + cfg.nondomDeg domColor) := by
          simp only [← Nat.mul_assoc]
        rw [hEq]
        exact hNat.trans hLt
      exact Nat.le_of_mul_le_mul_left h32 (by norm_num)
    have hR : 16 * ((W : ℝ) ^ 119) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) ≤
        (Fintype.card V : ℝ) := by exact_mod_cast hNat2
    have hMul : ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) * κ ≤
        ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) * ((W : ℝ) ^ 119) :=
      mul_le_mul_of_nonneg_left hκ_le (Nat.cast_nonneg _)
    linarith
  -- 2. Local overlap cap:
  have hLocalCap : ((maxInOverlap H k + 1 : ℕ) : ℝ) * κ ≤ (dk : ℝ) / 16 := by
    have hMaxEq := maxInOverlap_eq_max_dom_nondom H hDomNe hkSymm
    have hμ_le : (μk : ℝ) ≤ 2 * (dk : ℝ) / ((W : ℝ) ^ 123) := by
      have hW_pow : (W : ℝ) ^ 123 ≤ (W : ℝ) ^ 250 :=
        pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ W by omega)) (by norm_num)
      have hpk123 : pk ≤ 1 / ((W : ℝ) ^ 123) :=
        hpk_le.trans (one_div_le_one_div_of_le (pow_pos hW_pos 123) hW_pow)
      calc
        (μk : ℝ) ≤ (9 : ℝ) / 8 * ((dk : ℝ) * pk) := hμk_ub
        _ ≤ 2 * (dk : ℝ) * pk := by
            have : 0 ≤ (dk : ℝ) * pk := by dsimp [pk]; positivity
            linarith
        _ ≤ 2 * (dk : ℝ) * (1 / ((W : ℝ) ^ 123)) :=
            mul_le_mul_of_nonneg_left hpk123 (by positivity)
        _ = 2 * (dk : ℝ) / ((W : ℝ) ^ 123) := mul_one_div _ _
    have hΛ_le : (Λk : ℝ) ≤ 2 * (dk : ℝ) / ((W : ℝ) ^ 123) := by
      have hμ_pos_R : (0 : ℝ) < (μk : ℝ) := by exact_mod_cast hμk_pos
      have hΛ_eq : (Λk : ℝ) = rk * (μk : ℝ) := by
        dsimp [rk]; exact (div_mul_cancel₀ _ (ne_of_gt hμ_pos_R)).symm
      have hrk_nn : 0 ≤ rk := by dsimp [rk]; positivity
      calc
        (Λk : ℝ) = rk * (μk : ℝ) := hΛ_eq
        _ ≤ rk * ((9 : ℝ) / 8 * ((dk : ℝ) * pk)) :=
            mul_le_mul_of_nonneg_left hμk_ub hrk_nn
        _ ≤ 2 * (dk : ℝ) * (pk * rk) := by
            have : 0 ≤ (dk : ℝ) * (pk * rk) := by dsimp [pk, rk]; positivity
            linarith
        _ ≤ 2 * (dk : ℝ) * (1 / ((W : ℝ) ^ 123)) :=
            mul_le_mul_of_nonneg_left hpkrk_le (by positivity)
        _ = 2 * (dk : ℝ) / ((W : ℝ) ^ 123) := mul_one_div _ _
    have hOne_le : (1 : ℝ) ≤ (dk : ℝ) / ((W : ℝ) ^ 123) := by
      rw [le_div_iff₀ (pow_pos hW_pos 123), one_mul]
      have h1 : W ^ 123 ≤ W ^ 249 := Nat.pow_le_pow_right hW_pos_nat (by norm_num)
      exact_mod_cast (h1.trans hW249_le_dk)
    have hMax_le : ((maxInOverlap H k + 1 : ℕ) : ℝ) ≤ 3 * (dk : ℝ) / ((W : ℝ) ^ 123) := by
      rw [hMaxEq]
      push_cast [Nat.cast_max]
      have hm : max (H.p domColor k k : ℝ) (nondomMaxOverlap H domColor k : ℝ) ≤
          2 * (dk : ℝ) / ((W : ℝ) ^ 123) :=
        max_le hμ_le hΛ_le
      calc
        max (H.p domColor k k : ℝ) (nondomMaxOverlap H domColor k : ℝ) + 1
          ≤ 2 * (dk : ℝ) / ((W : ℝ) ^ 123) + (dk : ℝ) / ((W : ℝ) ^ 123) :=
            add_le_add hm hOne_le
        _ = 3 * (dk : ℝ) / ((W : ℝ) ^ 123) := by ring
    calc
      ((maxInOverlap H k + 1 : ℕ) : ℝ) * κ
        ≤ (3 * (dk : ℝ) / ((W : ℝ) ^ 123)) * ((W : ℝ) ^ 119) :=
          mul_le_mul hMax_le hκ_le hκ_nn (by positivity)
      _ = 3 * (dk : ℝ) / ((W : ℝ) ^ 4) := by
          have hne119 : ((W : ℝ) ^ 119) ≠ 0 := pow_ne_zero 119 (ne_of_gt hW_pos)
          rw [div_mul_eq_mul_div, show (123 : ℕ) = 4 + 119 by norm_num, pow_add,
            mul_div_mul_right _ _ hne119]
      _ ≤ (dk : ℝ) / 16 := by
          rw [div_le_div_iff₀ (pow_pos hW_pos 4) (by norm_num)]
          have h48 : (48 : ℝ) ≤ (W : ℝ) ^ 4 := by
            have hNat : 48 ≤ W ^ 4 :=
              (by norm_num : 48 ≤ 9 ^ 4).trans (Nat.pow_le_pow_left hW_ge9 4)
            exact_mod_cast hNat
          have hdk_nn : (0 : ℝ) ≤ (dk : ℝ) := Nat.cast_nonneg dk
          calc
            3 * (dk : ℝ) * 16 = (dk : ℝ) * 48 := by ring
            _ ≤ (dk : ℝ) * ((W : ℝ) ^ 4) := mul_le_mul_of_nonneg_left h48 hdk_nn
  exact ⟨hDomMass, hLocalCap⟩

end ParameterBounds

/-- Converts a `config_pair_criterion` or `coherentConfig_directed_overlap_splitting` pin count
`k_step * (⌊64 * B^4 * log(2 * B * n^3)⌋ + 1)` with `k_step ≤ 6` and `1 ≤ B ≤ U ^ 58` into the
uniform top-level budget `nonGeometricPinBound β Γ₀ n` in the large-`n` regime `U ^ 250 < n`. -/
lemma pin_budget_le_nonGeometricPinBound {β Γ₀ n k_step : ℕ}
    (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hLargeN : (nonGeomBase β Γ₀) ^ 250 < n)
    (hk_step : k_step ≤ 6)
    {B : ℝ} (hB_ge1 : 1 ≤ B) (hB_le : B ≤ ((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 58) :
    k_step * (Nat.floor (64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1) ≤
      nonGeometricPinBound β Γ₀ n := by
  unfold nonGeometricPinBound
  rcases nonGeomBase_bounds hβ hΓ₀ with ⟨_, hU_ge0, _, _, _, _⟩
  obtain ⟨U, hU_def⟩ : ∃ U : ℕ, nonGeomBase β Γ₀ = U := ⟨_, rfl⟩
  change 20420 ≤ nonGeomBase β Γ₀ at hU_ge0
  rw [hU_def] at hLargeN hB_le hU_ge0 ⊢
  clear hU_def
  have hU_pos_nat : 0 < U := by omega
  have hn_ge2 : 2 ≤ n := by
    have h1 : 20420 ≤ U ^ 250 := by
      have hpow : U ^ 1 ≤ U ^ 250 := Nat.pow_le_pow_right hU_pos_nat (by norm_num)
      rw [pow_one] at hpow
      exact hU_ge0.trans hpow
    linarith
  have hn_not_le1 : ¬ n ≤ 1 := by linarith [hn_ge2]
  simp only [hn_not_le1, ↓reduceIte]
  -- `2 * B ≤ U * U^58 = U^59 ≤ U^250 < n`, so `2 * B * n^3 ≤ n^4`.
  have h2B_le_n : 2 * B ≤ (n : ℝ) := by
    have h2U : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 2 ≤ U by omega)
    have hU59_le_n : ((U : ℝ) ^ 59) ≤ (n : ℝ) := by
      have h1 : U ^ 59 ≤ U ^ 250 := Nat.pow_le_pow_right hU_pos_nat (by norm_num)
      exact_mod_cast (h1.trans (le_of_lt hLargeN))
    calc
      2 * B ≤ (U : ℝ) * ((U : ℝ) ^ 58) :=
        mul_le_mul h2U hB_le (by linarith) (by positivity)
      _ = (U : ℝ) ^ 59 := by rw [← pow_succ']
      _ ≤ (n : ℝ) := hU59_le_n
  have hLog_le : Real.log (2 * B * ((n : ℝ) ^ 3)) ≤
      4 * ((Nat.floor (Real.log (n : ℝ)) + 1 : ℕ) : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hn_ge2])
    have hProd_pos : 0 < 2 * B * ((n : ℝ) ^ 3) := by positivity
    have hProd_le : 2 * B * ((n : ℝ) ^ 3) ≤ (n : ℝ) ^ 4 := by
      calc
        2 * B * ((n : ℝ) ^ 3) ≤ (n : ℝ) * ((n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right h2B_le_n (by positivity)
        _ = (n : ℝ) ^ 4 := by ring
    have hLtSucc : Real.log (n : ℝ) ≤ ((Nat.floor (Real.log (n : ℝ)) + 1 : ℕ) : ℝ) :=
      by simpa only [Nat.cast_add, Nat.cast_one] using le_of_lt (Nat.lt_floor_add_one (Real.log (n : ℝ)))
    calc
      Real.log (2 * B * ((n : ℝ) ^ 3)) ≤ Real.log ((n : ℝ) ^ 4) :=
        Real.log_le_log hProd_pos hProd_le
      _ = 4 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * ((Nat.floor (Real.log (n : ℝ)) + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hLtSucc (by norm_num)
  let L : ℕ := Nat.floor (Real.log (n : ℝ)) + 1
  have hL_pos : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hFloor_le : Nat.floor (64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))) ≤
      256 * (U ^ 232) * L := by
    have h1n3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by linarith [hn_ge2]))
    have h1_2B : (1 : ℝ) ≤ 2 * B * ((n : ℝ) ^ 3) := by
      have : (1 : ℝ) * 1 ≤ (2 * B) * ((n : ℝ) ^ 3) :=
        mul_le_mul (by linarith) h1n3 (by norm_num) (by linarith)
      linarith
    refine Nat.floor_le_of_le ?_
    have hB4 : B ^ 4 ≤ ((U : ℝ) ^ 232) := by
      calc
        B ^ 4 ≤ (((U : ℝ) ^ 58) ^ 4) := pow_le_pow_left₀ (by linarith) hB_le 4
        _ = (U : ℝ) ^ 232 := by rw [← pow_mul]
    calc
      64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))
        ≤ (64 * ((U : ℝ) ^ 232)) * (4 * (L : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB4 (by norm_num)) hLog_le
            (Real.log_nonneg h1_2B) (by positivity)
      _ = ((256 * (U ^ 232) * L : ℕ) : ℝ) := by
          push_cast; ring
  have hCoeff : 6 * (256 * U ^ 232 + 1) ≤ U ^ 250 := by
    have h1 : 6 * (256 * U ^ 232 + 1) ≤ 1542 * U ^ 232 := by
      have hU232_pos : 1 ≤ U ^ 232 := Nat.one_le_pow 232 U hU_pos_nat
      linarith [hU232_pos]
    have h2 : 1542 ≤ U := by linarith [hU_ge0]
    have h3 : U ^ 233 ≤ U ^ 250 := Nat.pow_le_pow_right hU_pos_nat (by norm_num)
    calc
      6 * (256 * U ^ 232 + 1) ≤ 1542 * U ^ 232 := h1
      _ ≤ U * U ^ 232 := Nat.mul_le_mul_right _ h2
      _ = U ^ 233 := by rw [← pow_succ']
      _ ≤ U ^ 250 := h3
  calc
    k_step * (Nat.floor (64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1)
      ≤ 6 * (256 * U ^ 232 * L + L) :=
        Nat.mul_le_mul hk_step (Nat.add_le_add hFloor_le hL_pos)
    _ = (6 * (256 * U ^ 232 + 1)) * L := by
        obtain ⟨U232, hU232⟩ : ∃ x, U ^ 232 = x := ⟨_, rfl⟩
        rw [hU232]; ring
    _ ≤ U ^ 250 * L := Nat.mul_le_mul_right L hCoeff

/-! ## Normalized Set Densities and Multi-Color `K`-Spread Random Sets -/

section SetDensitiesAndSpread

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]

private lemma cfgSetDensity_nonneg (S : Finset V) (x : V) :
    0 ≤ cfgSetDensity S x := by
  unfold cfgSetDensity
  split_ifs
  · positivity
  · exact le_rfl

private lemma sum_cfgSetDensity_eq {S : Finset V} (hS : S.Nonempty) :
    ∑ x : V, cfgSetDensity S x = (Fintype.card V : ℝ) := by
  unfold cfgSetDensity
  rw [← Finset.sum_filter]
  have hF : (Finset.univ : Finset V).filter (fun x => x ∈ S) = S := by ext x; simp
  rw [hF, Finset.sum_const, nsmul_eq_mul]
  have hCardPos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  exact mul_div_cancel₀ _ (ne_of_gt hCardPos)

/-- Multi-color density `K`-spread random vertex subset `S : Ω → Finset V` on `(Ω, μ)` with
cardinality window `[m_min, m_max]` and `cfgWlColor`-constructive `stepPins` of length `≤ k_step`. -/
private structure IsCfgSpreadSet {Ω : Type*} [Fintype Ω]
    (μ : FinProb Ω) (cfg : HomogeneousCoherentConfig V C) (domColor k : C)
    (m_min m_max K : ℝ) (k_step : ℕ)
    (stepPins : Ω → List V) (S : Ω → Finset V) : Prop where
  nonempty : ∀ ω : Ω, (S ω).Nonempty
  card_lb : ∀ ω : Ω, m_min ≤ ((S ω).card : ℝ)
  card_ub : ∀ ω : Ω, ((S ω).card : ℝ) ≤ m_max
  pins_len : ∀ ω : Ω, (stepPins ω).length ≤ k_step
  visible : ∀ (ω : Ω) (pins : List V) (u v : V),
    cfgWlColor cfg.toEdgeConfig (pins ++ stepPins ω) u =
      cfgWlColor cfg.toEdgeConfig (pins ++ stepPins ω) v →
    (u ∈ S ω ↔ v ∈ S ω)
  dom_pair : ∀ x y : V, cfg.color x y = domColor →
    μ.expect (fun ω => cfgSetDensity (S ω) x * cfgSetDensity (S ω) y) ≤ K
  nondom_pair : ∀ x y : V, cfg.color x y ∈ cfg.nondomColors domColor →
    μ.expect (fun ω => cfgSetDensity (S ω) x * cfgSetDensity (S ω) y) ≤
      K * (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2)

/-- Any `K`-spread random set with `2 ≤ m_min` automatically satisfies the vertexwise mean bound
`𝔼[f_S(x)] ≤ 6 * W^4 * K` via summing off-diagonal pair expectations across `domColor` and `J`. -/
private lemma IsCfgSpreadSet.mean_le [Nonempty V] {Ω : Type*} [Fintype Ω]
    {μ : FinProb Ω} {cfg : HomogeneousCoherentConfig V C} {domColor k : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    (hk : k ∈ cfg.nondomColors domColor)
    (hpkrk2 : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
      (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) ≤
      2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ))
    {m_min m_max K : ℝ} {k_step : ℕ} {stepPins : Ω → List V} {S : Ω → Finset V}
    (hSp : IsCfgSpreadSet μ cfg domColor k m_min m_max K k_step stepPins S)
    (hm_ge2 : 2 ≤ m_min) (hK_pos : 0 ≤ K) (x : V) :
    μ.expect (fun ω => cfgSetDensity (S ω) x) ≤
      6 * (((nonGeomW β Γ₀ : ℕ) : ℝ) ^ 4) * K := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hPt : ∀ ω : Ω, (n / 2) * cfgSetDensity (S ω) x ≤
      ∑ y ∈ (Finset.univ : Finset V).erase x, cfgSetDensity (S ω) x * cfgSetDensity (S ω) y := by
    intro ω
    have hSum : ∑ y : V, cfgSetDensity (S ω) y = n := sum_cfgSetDensity_eq (hSp.nonempty ω)
    have hEr : ∑ y ∈ (Finset.univ : Finset V).erase x, cfgSetDensity (S ω) y =
        n - cfgSetDensity (S ω) x := by
      have := Finset.add_sum_erase (Finset.univ : Finset V) (fun y => cfgSetDensity (S ω) y)
        (Finset.mem_univ x)
      linarith
    rw [← Finset.mul_sum, hEr]
    have hCard_ge2 : (2 : ℝ) ≤ ((S ω).card : ℝ) := hm_ge2.trans (hSp.card_lb ω)
    have hUB : cfgSetDensity (S ω) x ≤ n / 2 := by
      unfold cfgSetDensity
      split_ifs
      · exact div_le_div_of_nonneg_left (le_of_lt hn_pos) (by norm_num) hCard_ge2
      · positivity
    have hnn : 0 ≤ cfgSetDensity (S ω) x := cfgSetDensity_nonneg (S ω) x
    have hSub : n / 2 ≤ n - cfgSetDensity (S ω) x := by linarith
    calc
      (n / 2) * cfgSetDensity (S ω) x = cfgSetDensity (S ω) x * (n / 2) := mul_comm _ _
      _ ≤ cfgSetDensity (S ω) x * (n - cfgSetDensity (S ω) x) :=
        mul_le_mul_of_nonneg_left hSub hnn
  -- Partition `Finset.univ.erase x` into `cfg.fiber x domColor` and `J`-neighbors of `x`.
  let Jset := (Finset.univ : Finset V).filter (fun y => cfg.color x y ∈ cfg.nondomColors domColor)
  have hPart : (Finset.univ : Finset V).erase x = cfg.fiber x domColor ∪ Jset ∧
      Disjoint (cfg.fiber x domColor) Jset := by
    refine ⟨?_, ?_⟩
    · ext y
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        HomogeneousCoherentConfig.fiber, Jset, Finset.mem_filter, true_and]
      constructor
      · intro hy_ne
        by_cases hdom : cfg.color x y = domColor
        · exact Or.inl hdom
        · have hnd : cfg.color x y ≠ cfg.diagColor :=
            fun h => hy_ne ((cfg.color_diag_iff x y).1 h).symm
          exact Or.inr ((cfg.mem_nondomColors_iff domColor _).2 ⟨hdom, hnd⟩)
      · rintro (hdom | hJ)
        · exact fun hEq => hDomNe ((cfg.color_diag_iff x y).2 hEq.symm ▸ hdom).symm
        · exact fun hEq =>
            cfg.diagColor_not_mem_nondomColors domColor ((cfg.color_diag_iff x y).2 hEq.symm ▸ hJ)
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact ((cfg.mem_nondomColors_iff domColor _).1 (Finset.mem_filter.1 hy2).2).1
        (Finset.mem_filter.1 hy1).2
  have hJCard : Jset.card = cfg.nondomDeg domColor := by
    have hEq : Jset = (cfg.nondominantGraph domColor hDomSymm).neighborFinset x := by
      ext y; simp [Jset, (cfg.nondominantGraph domColor hDomSymm).mem_neighborFinset,
        cfg.nondominantGraph_adj_iff]
    rw [hEq]
    exact cfg.card_nondominantGraph_neighborFinset hDomSymm x
  have hExpSum : (n / 2) * μ.expect (fun ω => cfgSetDensity (S ω) x) ≤
      n * K + ((cfg.nondomDeg domColor : ℝ) *
        (K * (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2))) := by
    calc
      (n / 2) * μ.expect (fun ω => cfgSetDensity (S ω) x)
        = μ.expect (fun ω => (n / 2) * cfgSetDensity (S ω) x) := (μ.expect_const_mul _ _).symm
      _ ≤ μ.expect (fun ω =>
          ∑ y ∈ (Finset.univ : Finset V).erase x, cfgSetDensity (S ω) x * cfgSetDensity (S ω) y) :=
          μ.expect_mono hPt
      _ = ∑ y ∈ (Finset.univ : Finset V).erase x,
          μ.expect (fun ω => cfgSetDensity (S ω) x * cfgSetDensity (S ω) y) := μ.expect_sum _ _
      _ = (∑ y ∈ cfg.fiber x domColor,
            μ.expect (fun ω => cfgSetDensity (S ω) x * cfgSetDensity (S ω) y)) +
          (∑ y ∈ Jset,
            μ.expect (fun ω => cfgSetDensity (S ω) x * cfgSetDensity (S ω) y)) := by
          rw [hPart.1, Finset.sum_union hPart.2]
      _ ≤ (∑ _y ∈ cfg.fiber x domColor, K) +
          (∑ _y ∈ Jset,
            (K * (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2))) :=
          add_le_add
            (Finset.sum_le_sum fun y hy => hSp.dom_pair x y (Finset.mem_filter.1 hy).2)
            (Finset.sum_le_sum fun y hy => hSp.nondom_pair x y (Finset.mem_filter.1 hy).2)
      _ ≤ n * K + ((cfg.nondomDeg domColor : ℝ) *
            (K * (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2))) := by
          rw [Finset.sum_const, Finset.sum_const, hJCard, nsmul_eq_mul, nsmul_eq_mul]
          have hSub : ((cfg.fiber x domColor).card : ℝ) ≤ n := by
            dsimp [n]; exact_mod_cast Finset.card_le_univ (cfg.fiber x domColor)
          exact add_le_add (mul_le_mul_of_nonneg_right hSub hK_pos) le_rfl
  -- Use `ρ ≤ β * dk`, so `ρ * rk^2 ≤ n * β * pk * rk^2 ≤ n * 2 * β^3 * Γ₀`.
  let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)
  have hρ_rk2 : (cfg.nondomDeg domColor : ℝ) * (K * (rk ^ 2)) ≤
      n * (2 * ((β : ℝ) ^ 3) * (Γ₀ : ℝ) * K) := by
    have hρ_le : (cfg.nondomDeg domColor : ℝ) ≤ (β : ℝ) * (cfg.valency k : ℝ) := by
      exact_mod_cast hBalance k hk
    have h1 : (cfg.nondomDeg domColor : ℝ) * (K * (rk ^ 2)) ≤
        ((β : ℝ) * (cfg.valency k : ℝ)) * (K * (rk ^ 2)) :=
      mul_le_mul_of_nonneg_right hρ_le (mul_nonneg hK_pos (sq_nonneg rk))
    have h2 : ((β : ℝ) * (cfg.valency k : ℝ)) * (K * (rk ^ 2)) =
        (n * (β : ℝ) * K) * (((cfg.valency k : ℝ) / n) * (rk ^ 2)) := by
      field_simp [ne_of_gt hn_pos]
    have h3 : (n * (β : ℝ) * K) * (((cfg.valency k : ℝ) / n) * (rk ^ 2)) ≤
        (n * (β : ℝ) * K) * (2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hpkrk2 (by positivity)
    calc
      (cfg.nondomDeg domColor : ℝ) * (K * (rk ^ 2))
        ≤ (n * (β : ℝ) * K) * (2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ)) := h1.trans (h2 ▸ h3)
      _ = n * (2 * ((β : ℝ) ^ 3) * (Γ₀ : ℝ) * K) := by ring
  have hW4_coeff : 1 + 2 * ((β : ℝ) ^ 3) * (Γ₀ : ℝ) ≤
      3 * (((nonGeomW β Γ₀ : ℕ) : ℝ) ^ 4) := by
    have hNat : 1 + 2 * β ^ 3 * Γ₀ ≤ 3 * (nonGeomW β Γ₀) ^ 4 := by
      let W := nonGeomW β Γ₀
      rcases nonGeomW_le hβ hΓ₀ with ⟨hW9, hβW, hΓW⟩
      have h1W : 1 ≤ W ^ 4 := Nat.one_le_pow 4 W (by omega)
      have h2W : 2 * β ^ 3 * Γ₀ ≤ 2 * W ^ 4 := by
        calc
          2 * β ^ 3 * Γ₀ ≤ 2 * W ^ 3 * W :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hβW 3)) hΓW
          _ = 2 * W ^ 4 := by ring
      linarith [h1W, h2W]
    exact_mod_cast hNat
  have hComb : (n / 2) * μ.expect (fun ω => cfgSetDensity (S ω) x) ≤
      (n / 2) * (6 * (((nonGeomW β Γ₀ : ℕ) : ℝ) ^ 4) * K) := by
    calc
      (n / 2) * μ.expect (fun ω => cfgSetDensity (S ω) x)
        ≤ n * K + n * (2 * ((β : ℝ) ^ 3) * (Γ₀ : ℝ) * K) := by
          dsimp [rk] at hρ_rk2
          linarith [hExpSum, hρ_rk2]
      _ = n * K * (1 + 2 * ((β : ℝ) ^ 3) * (Γ₀ : ℝ)) := by ring
      _ ≤ n * K * (3 * (((nonGeomW β Γ₀ : ℕ) : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hW4_coeff (mul_nonneg (le_of_lt hn_pos) hK_pos)
      _ = (n / 2) * (6 * (((nonGeomW β Γ₀ : ℕ) : ℝ) ^ 4) * K) := by ring
  exact le_of_mul_le_mul_left hComb (by positivity : 0 < n / 2)

/-- Exact pair-overlap `Spread Pairs Lemma` (generalizing Novotný, `arXiv:2612.29404`, Lemma 4.2 to
arbitrary-rank coherent configurations via `pcc_multicolor_offdiag_walk_bound`):
for any `K`-spread random set `S` with `2 ≤ m_min` and any `x ≠ y`,
`𝔼[(P_k f_S)_x (P_k f_S)_y] ≤ (12 * W^4 * ((|𝔛_k(x) ∩ 𝔛_k(y)| / μ_k) / m_min) + 15 * W^6) * K`. -/
private lemma spread_pairs_exact_lemma [Nonempty V] {Ω : Type*} [Fintype Ω]
    {μ : FinProb Ω} {cfg : HomogeneousCoherentConfig V C} {domColor k : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hValSqDom : cfg.valency domColor ≤ (cfg.valency k) ^ 2)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k)
    (hμk_pos : 1 ≤ cfg.p domColor k k)
    (hμk_ub : (cfg.p domColor k k : ℝ) ≤
      (9 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))))
    (hpkrk2 : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
      (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) ≤
      2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ))
    {m_min m_max K : ℝ} {k_step : ℕ} {stepPins : Ω → List V} {S : Ω → Finset V}
    (hSp : IsCfgSpreadSet μ cfg domColor k m_min m_max K k_step stepPins S)
    (hm_ge2 : 2 ≤ m_min) (hK_pos : 0 ≤ K)
    {x y : V} (hne : x ≠ y) :
    let ov : ℝ := ((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) / (cfg.p domColor k k : ℝ)
    let W : ℝ := ((nonGeomW β Γ₀ : ℕ) : ℝ)
    μ.expect (fun ω =>
      cfgWalkAvg cfg k (cfgSetDensity (S ω)) x *
        cfgWalkAvg cfg k (cfgSetDensity (S ω)) y) ≤
      (12 * (W ^ 4) * (ov / m_min) + 15 * (W ^ 6)) * K := by
  intro ov W
  let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)
  let n : ℝ := (Fintype.card V : ℝ)
  let dk : ℝ := (cfg.valency k : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : 0 < dk := by
    dsimp [dk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos k))
  have hm_pos : 0 < m_min := by linarith
  let Pprod : Finset (V × V) := cfg.fiber x k ×ˢ cfg.fiber y k
  -- Expand `𝔼[(P_k f)_x (P_k f)_y]` into `(1 / dk^2) * ∑ p ∈ Pprod, 𝔼[f p.1 * f p.2]`.
  have hExpand : μ.expect (fun ω =>
      cfgWalkAvg cfg k (cfgSetDensity (S ω)) x *
        cfgWalkAvg cfg k (cfgSetDensity (S ω)) y) =
      (1 / (dk ^ 2)) * ∑ p ∈ Pprod,
        μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2) := by
    have hPt : ∀ ω : Ω,
        cfgWalkAvg cfg k (cfgSetDensity (S ω)) x *
          cfgWalkAvg cfg k (cfgSetDensity (S ω)) y =
        (1 / (dk ^ 2)) * ∑ p ∈ Pprod, (cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2) := by
      intro ω
      dsimp [cfgWalkAvg, Pprod, dk]
      rw [Finset.sum_product, div_mul_div_comm, ← sq, div_eq_inv_mul, one_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    simp_rw [hPt]
    rw [μ.expect_const_mul, μ.expect_sum]
  rw [hExpand]
  -- Partition `Pprod` into `Pdiag` (`p.1 = p.2`), `Pdom` (`c = domColor`), and `PJ` (`c ∈ J`).
  let Pdiag := Pprod.filter (fun p => p.1 = p.2)
  let Pdom := Pprod.filter (fun p => cfg.color p.1 p.2 = domColor)
  let PJ := Pprod.filter (fun p => cfg.color p.1 p.2 ∈ cfg.nondomColors domColor)
  have hDisj12 : Disjoint Pdiag Pdom := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have hEq := (Finset.mem_filter.1 hp1).2
    have hC := (Finset.mem_filter.1 hp2).2
    exact hDomNe ((cfg.color_diag_iff p.1 p.2).2 hEq ▸ hC).symm
  have hDisj13 : Disjoint Pdiag PJ := by
    rw [Finset.disjoint_left]; intro p hp1 hp3
    have hEq := (Finset.mem_filter.1 hp1).2
    have hC := (Finset.mem_filter.1 hp3).2
    exact cfg.diagColor_not_mem_nondomColors domColor ((cfg.color_diag_iff p.1 p.2).2 hEq ▸ hC)
  have hDisj23 : Disjoint Pdom PJ := by
    rw [Finset.disjoint_left]; intro p hp2 hp3
    exact ((cfg.mem_nondomColors_iff domColor _).1 (Finset.mem_filter.1 hp3).2).1
      (Finset.mem_filter.1 hp2).2
  have hUnion : Pprod = (Pdiag ∪ Pdom) ∪ PJ := by
    ext ⟨a, b⟩
    simp only [Pdiag, Pdom, PJ, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hP
      by_cases hab : a = b
      · exact Or.inl (Or.inl ⟨hP, hab⟩)
      · by_cases hdom : cfg.color a b = domColor
        · exact Or.inl (Or.inr ⟨hP, hdom⟩)
        · have hnd : cfg.color a b ≠ cfg.diagColor :=
            fun h => hab ((cfg.color_diag_iff a b).1 h)
          exact Or.inr ⟨hP, (cfg.mem_nondomColors_iff domColor _).2 ⟨hdom, hnd⟩⟩
    · rintro ((⟨hP, _⟩ | ⟨hP, _⟩) | ⟨hP, _⟩) <;> exact hP
  have hSplit : ∑ p ∈ Pprod,
        μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2) =
      (∑ p ∈ Pdiag, μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2)) +
      (∑ p ∈ Pdom, μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2)) +
      (∑ p ∈ PJ, μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2)) := by
    conv_lhs => rw [hUnion]
    rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨hDisj13, hDisj23⟩),
      Finset.sum_union hDisj12]
  rw [hSplit, mul_add, mul_add]
  -- 1. Bound `Pdiag` contribution `≤ 12 * W^4 * (ov / m_min) * K`:
  have hDiagBound : (1 / (dk ^ 2)) *
      (∑ p ∈ Pdiag, μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2)) ≤
      12 * (W ^ 4) * (ov / m_min) * K := by
    have hEachDiag : ∀ p ∈ Pdiag,
        μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2) ≤
          (n / m_min) * (6 * (W ^ 4) * K) := by
      intro p hp
      rw [(Finset.mem_filter.1 hp).2]
      have hPtSq : ∀ ω : Ω, cfgSetDensity (S ω) p.2 * cfgSetDensity (S ω) p.2 ≤
          (n / m_min) * cfgSetDensity (S ω) p.2 := by
        intro ω
        have hUB : cfgSetDensity (S ω) p.2 ≤ n / m_min := by
          unfold cfgSetDensity
          split_ifs
          · exact div_le_div_of_nonneg_left (le_of_lt hn_pos) hm_pos (hSp.card_lb ω)
          · positivity
        exact mul_le_mul_of_nonneg_right hUB (cfgSetDensity_nonneg (S ω) p.2)
      calc
        μ.expect (fun ω => cfgSetDensity (S ω) p.2 * cfgSetDensity (S ω) p.2)
          ≤ μ.expect (fun ω => (n / m_min) * cfgSetDensity (S ω) p.2) := μ.expect_mono hPtSq
        _ = (n / m_min) * μ.expect (fun ω => cfgSetDensity (S ω) p.2) :=
            μ.expect_const_mul _ _
        _ ≤ (n / m_min) * (6 * (W ^ 4) * K) :=
            mul_le_mul_of_nonneg_left
              (hSp.mean_le hDomNe hDomSymm hβ hΓ₀ hBalance hk hpkrk2 hm_ge2 hK_pos p.2)
              (by positivity)
    have hBij : Pdiag.card = (cfg.fiber x k ∩ cfg.fiber y k).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpP, hEq⟩
        rcases Finset.mem_product.1 hpP with ⟨hx, hy⟩
        exact Finset.mem_inter.2 ⟨hx, hEq ▸ hy⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        exact Prod.ext hEq
          (((Finset.mem_filter.1 hp₁).2).symm.trans (hEq.trans (Finset.mem_filter.1 hp₂).2))
      · intro z hz
        rcases Finset.mem_inter.1 hz with ⟨hx, hy⟩
        exact ⟨(z, z), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩, rfl⟩
    have hOv_div : (((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) * n) / (dk ^ 2) ≤ 2 * ov := by
      rw [div_le_iff₀ (pow_pos hdk_pos 2)]
      have hμR_pos : (0 : ℝ) < (cfg.p domColor k k : ℝ) := by exact_mod_cast hμk_pos
      have hOv_eq : ((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) =
          ov * (cfg.p domColor k k : ℝ) := by
        dsimp [ov]; exact (div_mul_cancel₀ _ (ne_of_gt hμR_pos)).symm
      have hμ_n : (cfg.p domColor k k : ℝ) * n ≤ 2 * (dk ^ 2) := by
        have h1 : (cfg.p domColor k k : ℝ) ≤ 2 * (dk * (dk / n)) := by
          have : 0 ≤ dk * (dk / n) := by positivity
          linarith [hμk_ub]
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
        have hEq : 2 * (dk * (dk / n)) * n = 2 * (dk ^ 2) := by
          field_simp [ne_of_gt hn_pos]
        rwa [hEq] at h2
      have hov_nn : 0 ≤ ov := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc
        ((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) * n =
            ov * ((cfg.p domColor k k : ℝ) * n) := by rw [hOv_eq]; ring
        _ ≤ ov * (2 * (dk ^ 2)) := mul_le_mul_of_nonneg_left hμ_n hov_nn
        _ = 2 * ov * (dk ^ 2) := by ring
    calc
      (1 / (dk ^ 2)) *
          (∑ p ∈ Pdiag, μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2))
        ≤ (1 / (dk ^ 2)) * (∑ _p ∈ Pdiag, ((n / m_min) * (6 * (W ^ 4) * K))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hEachDiag) (by positivity)
      _ = (1 / (dk ^ 2)) * ((Pdiag.card : ℝ) * ((n / m_min) * (6 * (W ^ 4) * K))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) * n) / (dk ^ 2)) *
            ((6 * (W ^ 4) * K) / m_min) := by rw [hBij]; ring
      _ ≤ (2 * ov) * ((6 * (W ^ 4) * K) / m_min) :=
          mul_le_mul_of_nonneg_right hOv_div (by positivity)
      _ = 12 * (W ^ 4) * (ov / m_min) * K := by ring
  -- 2. Bound `Pdom` contribution `≤ K`:
  have hDomBound : (1 / (dk ^ 2)) *
      (∑ p ∈ Pdom, μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2)) ≤ K := by
    have hCardDom : (Pdom.card : ℝ) ≤ dk ^ 2 := by
      have h1 : Pdom.card ≤ Pprod.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : Pprod.card = cfg.valency k * cfg.valency k := by
        dsimp [Pprod]; rw [Finset.card_product, cfg.card_fiber x k, cfg.card_fiber y k]
      dsimp [dk]; rw [sq]; exact_mod_cast (h1.trans (le_of_eq h2))
    calc
      (1 / (dk ^ 2)) *
          (∑ p ∈ Pdom, μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2))
        ≤ (1 / (dk ^ 2)) * (∑ _p ∈ Pdom, K) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p hp => hSp.dom_pair p.1 p.2 (Finset.mem_filter.1 hp).2)
            (by positivity)
      _ = (1 / (dk ^ 2)) * ((Pdom.card : ℝ) * K) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / (dk ^ 2)) * ((dk ^ 2) * K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCardDom hK_pos) (by positivity)
      _ = K := by field_simp [ne_of_gt hdk_pos]
  -- 3. Bound `PJ` contribution `≤ 14 * W^6 * K`:
  have hJBound : (1 / (dk ^ 2)) *
      (∑ p ∈ PJ, μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2)) ≤
      14 * (W ^ 6) * K := by
    have hWalk := pcc_multicolor_offdiag_walk_bound cfg hDomNe hDomSymm hDomHalf hβ hΓ₀
      hBalance hk hkSymm hValSqDom hNonGeom hne
    have hCw_coeff : (16 * (Γ₀ : ℝ) + 26 + 6 * ((β : ℝ) ^ 3)) *
        (2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ)) ≤ 14 * (W ^ 6) := by
      have hNat : (16 * Γ₀ + 26 + 6 * β ^ 3) * (2 * β ^ 2 * Γ₀) ≤
          14 * (nonGeomW β Γ₀) ^ 6 := by
        let W₀ := nonGeomW β Γ₀
        rcases nonGeomW_le hβ hΓ₀ with ⟨hW₀_ge9, hβW, hΓW⟩
        have hA : 16 * Γ₀ + 26 + 6 * β ^ 3 ≤ 7 * W₀ ^ 3 := by
          have h1 : 16 * Γ₀ + 26 ≤ 19 * W₀ := by omega
          have h2 : 19 * W₀ ≤ W₀ ^ 3 := by
            have : 19 ≤ W₀ ^ 2 := (by norm_num : 19 ≤ 9 ^ 2).trans (Nat.pow_le_pow_left hW₀_ge9 2)
            calc
              19 * W₀ ≤ W₀ ^ 2 * W₀ := Nat.mul_le_mul_right W₀ this
              _ = W₀ ^ 3 := by ring
          have h3 : 6 * β ^ 3 ≤ 6 * W₀ ^ 3 :=
            Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hβW 3)
          omega
        have hB : 2 * β ^ 2 * Γ₀ ≤ 2 * W₀ ^ 3 := by
          calc
            2 * β ^ 2 * Γ₀ ≤ 2 * W₀ ^ 2 * W₀ :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hβW 2)) hΓW
            _ = 2 * W₀ ^ 3 := by ring
        calc
          (16 * Γ₀ + 26 + 6 * β ^ 3) * (2 * β ^ 2 * Γ₀)
            ≤ (7 * W₀ ^ 3) * (2 * W₀ ^ 3) := Nat.mul_le_mul hA hB
          _ = 14 * W₀ ^ 6 := by ring
      dsimp [W]; exact_mod_cast hNat
    calc
      (1 / (dk ^ 2)) *
          (∑ p ∈ PJ, μ.expect (fun ω => cfgSetDensity (S ω) p.1 * cfgSetDensity (S ω) p.2))
        ≤ (1 / (dk ^ 2)) * (∑ _p ∈ PJ, (K * (rk ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p hp => hSp.nondom_pair p.1 p.2 (Finset.mem_filter.1 hp).2)
            (by positivity)
      _ = ((PJ.card : ℝ) / (dk ^ 2)) * (K * (rk ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((16 * (Γ₀ : ℝ) + 26 + 6 * ((β : ℝ) ^ 3)) * (dk / n)) * (K * (rk ^ 2)) :=
          mul_le_mul_of_nonneg_right hWalk (mul_nonneg hK_pos (sq_nonneg rk))
      _ = (16 * (Γ₀ : ℝ) + 26 + 6 * ((β : ℝ) ^ 3)) * ((dk / n) * (rk ^ 2)) * K := by ring
      _ ≤ (16 * (Γ₀ : ℝ) + 26 + 6 * ((β : ℝ) ^ 3)) * (2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ)) * K :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpkrk2 (by positivity)) hK_pos
      _ ≤ (14 * (W ^ 6)) * K := mul_le_mul_of_nonneg_right hCw_coeff hK_pos
      _ = 14 * (W ^ 6) * K := by ring
  have h1_le_W6 : (1 : ℝ) ≤ W ^ 6 := by
    dsimp [W]
    have hW9 := (nonGeomW_le hβ hΓ₀).1
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ nonGeomW β Γ₀ by omega))
  have hK_le : K ≤ 1 * (W ^ 6) * K := by
    simpa only [one_mul] using le_mul_of_one_le_left hK_pos h1_le_W6
  linarith [hDiagBound, hDomBound, hJBound, hK_le]

/-- Uniform off-diagonal `Spread Pairs Lemma` (`ov ≤ r_k` when `1 < r_k`). -/
private lemma spread_pairs_lemma [Nonempty V] {Ω : Type*} [Fintype Ω]
    {μ : FinProb Ω} {cfg : HomogeneousCoherentConfig V C} {domColor k : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hValSqDom : cfg.valency domColor ≤ (cfg.valency k) ^ 2)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k)
    (hμk_pos : 1 ≤ cfg.p domColor k k)
    (hμk_ub : (cfg.p domColor k k : ℝ) ≤
      (9 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))))
    (hpkrk2 : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
      (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) ≤
      2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ))
    (hrk_gt1 : 1 < (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ))
    {m_min m_max K : ℝ} {k_step : ℕ} {stepPins : Ω → List V} {S : Ω → Finset V}
    (hSp : IsCfgSpreadSet μ cfg domColor k m_min m_max K k_step stepPins S)
    (hm_ge2 : 2 ≤ m_min) (hK_pos : 0 ≤ K)
    {x y : V} (hne : x ≠ y) :
    let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)
    let W : ℝ := ((nonGeomW β Γ₀ : ℕ) : ℝ)
    μ.expect (fun ω =>
      cfgWalkAvg cfg k (cfgSetDensity (S ω)) x *
        cfgWalkAvg cfg k (cfgSetDensity (S ω)) y) ≤
      (12 * (W ^ 4) * (rk / m_min) + 15 * (W ^ 6)) * K := by
  intro rk W
  have hEx := spread_pairs_exact_lemma hDomNe hDomSymm hDomHalf hβ hΓ₀ hBalance hk hkSymm
    hValSqDom hNonGeom hμk_pos hμk_ub hpkrk2 hSp hm_ge2 hK_pos hne
  have hLeMax : (cfg.fiber x k ∩ cfg.fiber y k).card ≤ maxInOverlap cfg k := by
    have h := card_fiber_transpose_inter_le_maxInOverlap cfg k hne
    rwa [hkSymm] at h
  rw [maxInOverlap_eq_max_dom_nondom cfg hDomNe hkSymm] at hLeMax
  have hμ_lt_Λ : cfg.p domColor k k ≤ nondomMaxOverlap cfg domColor k := by
    have hμR : (0 : ℝ) < (cfg.p domColor k k : ℝ) := by exact_mod_cast hμk_pos
    have : (cfg.p domColor k k : ℝ) < (nondomMaxOverlap cfg domColor k : ℝ) := by
      simpa only [one_mul] using (lt_div_iff₀ hμR).1 hrk_gt1
    exact le_of_lt (by exact_mod_cast this)
  have hCardLe : ((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) ≤
      (nondomMaxOverlap cfg domColor k : ℝ) := by
    exact_mod_cast (hLeMax.trans (max_le hμ_lt_Λ le_rfl))
  have hOvLe : (((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) / (cfg.p domColor k k : ℝ)) / m_min ≤
      rk / m_min :=
    div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hCardLe (Nat.cast_nonneg _))
      (by linarith)
  refine hEx.trans (mul_le_mul_of_nonneg_right ?_ hK_pos)
  have : 12 * (W ^ 4) *
      ((((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) / (cfg.p domColor k k : ℝ)) / m_min) ≤
      12 * (W ^ 4) * (rk / m_min) :=
    mul_le_mul_of_nonneg_left hOvLe (by dsimp [W]; positivity)
  linarith

/-- Multi-color `Set Lemma` (generalizing Novotný, `arXiv:2612.29404`, Lemma 4.3):
any `K`-spread random subset `S` with `r_k / U^38 ≤ m_min`, `1 ≤ K ≤ U^10`, `k_step ≤ 5`, and
`p_k * m_max ≤ 1 / U^52` yields complete individualization-refinement splitting within
`nonGeometricPinBound β Γ₀ |V|` pins. -/
private lemma set_lemma [Nonempty V] {Ω : Type*} [Fintype Ω]
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hDensity : nonGeomDensityDenom β Γ₀ * (cfg.nondomDeg domColor) ^ 3 ≤ (Fintype.card V) ^ 2)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k)
    (hLargeN : (nonGeomBase β Γ₀) ^ 250 < Fintype.card V)
    (hrk_large : (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 45) <
      (nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ))
    {μ : FinProb Ω} {m_min m_max K : ℝ} {k_step : ℕ}
    {stepPins : Ω → List V} {S : Ω → Finset V}
    (hSp : IsCfgSpreadSet μ cfg.toHomogeneousCoherentConfig domColor k m_min m_max K
      k_step stepPins S)
    (hk_step : k_step ≤ 5)
    (hK_ge1 : 1 ≤ K)
    (hK_le : K ≤ (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 10))
    (hm_lb : ((nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ)) /
        (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 38) ≤ m_min)
    (hpm_ub : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) * m_max ≤
        1 / (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 52)) :
    ∃ pins : List V,
      pins.length ≤ nonGeometricPinBound β Γ₀ (Fintype.card V) ∧
      IsDiscrete (cfgWlColor cfg.toHomogeneousCoherentConfig.toEdgeConfig pins) := by
  have hReg := pcc_nongeom_regime_bounds cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity
    hBalance hk hkSymm hNonGeom hLargeN
  dsimp only [] at hReg
  rcases hReg with ⟨hW_ge9, _hW250_ρ_lt, hμk_pos, hn₁_le_dk2, hn_le_2dk2, _hW249_le_dk,
    _hpk_le, hμk_lb, hμk_ub, _hΛk_le, _h4Λk, hpkrk2, _hpkrk_le⟩
  rcases nonGeomBase_bounds hβ hΓ₀ with ⟨_, hU_ge0, _hW_le_U, hW3_le_U, hU_le_W5, _hU52⟩
  let H := cfg.toHomogeneousCoherentConfig
  let W_nat : ℕ := nonGeomW β Γ₀
  let U_nat : ℕ := nonGeomBase β Γ₀
  let W : ℝ := (W_nat : ℝ)
  let U : ℝ := (U_nat : ℝ)
  let rk : ℝ := (nondomMaxOverlap H domColor k : ℝ) / (cfg.p domColor k k : ℝ)
  have hW_pos_nat : 0 < W_nat := by omega
  have hU_pos_nat : 0 < U_nat := by change 0 < nonGeomBase β Γ₀; omega
  have hW_pos : 0 < W := by dsimp only [W]; exact_mod_cast hW_pos_nat
  have hU_pos : 0 < U := by dsimp only [U]; exact_mod_cast hU_pos_nat
  have hW_ge9_R : (9 : ℝ) ≤ W := by dsimp only [W, W_nat]; exact_mod_cast hW_ge9
  have hU_ge_R : (20420 : ℝ) ≤ U := by dsimp only [U, U_nat]; exact_mod_cast hU_ge0
  have hW6_le_U2 : W ^ 6 ≤ U ^ 2 := by
    have hNat : W_nat ^ 6 ≤ U_nat ^ 2 := by
      calc
        W_nat ^ 6 = (W_nat ^ 3) ^ 2 := by rw [← pow_mul]
        _ ≤ U_nat ^ 2 := Nat.pow_le_pow_left hW3_le_U 2
    dsimp only [W, U]; exact_mod_cast hNat
  have hW4_le_U2 : W ^ 4 ≤ U ^ 2 :=
    (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 6)).trans hW6_le_U2
  have hm_ge2 : 2 ≤ m_min := by
    have hU39 : (2 : ℝ) * (U ^ 38) ≤ U ^ 45 := by
      have hNat : 2 * U_nat ^ 38 ≤ U_nat ^ 45 := by
        have h1 : 2 ≤ U_nat := by change 2 ≤ nonGeomBase β Γ₀; omega
        have h2 : U_nat ^ 39 ≤ U_nat ^ 45 := Nat.pow_le_pow_right hU_pos_nat (by norm_num)
        calc
          2 * U_nat ^ 38 ≤ U_nat * U_nat ^ 38 := Nat.mul_le_mul_right _ h1
          _ = U_nat ^ 39 := by rw [← pow_succ']
          _ ≤ U_nat ^ 45 := h2
      dsimp only [U]; exact_mod_cast hNat
    have h2 : (2 : ℝ) ≤ rk / (U ^ 38) := by
      rw [le_div_iff₀ (pow_pos hU_pos 38)]
      exact hU39.trans (le_of_lt hrk_large)
    exact h2.trans hm_lb
  have hrk_gt1 : 1 < rk := by
    have : (1 : ℝ) ≤ U ^ 45 := one_le_pow₀ (by linarith)
    exact lt_of_le_of_lt this hrk_large
  let Q : ℝ := 27 * (U ^ 40) * K
  let κ_max : ℝ := 6 * (W ^ 4) * K
  have hQ_ge1 : 1 ≤ Q := by
    dsimp [Q]
    have h1 : (1 : ℝ) ≤ 27 * (U ^ 40) := by
      have : (1 : ℝ) ≤ U ^ 40 := one_le_pow₀ (by linarith)
      linarith
    simpa only [one_mul] using mul_le_mul h1 hK_ge1 (by norm_num) (by linarith)
  have hκ_ge1 : 1 ≤ κ_max := by
    dsimp [κ_max]
    have h1 : (1 : ℝ) ≤ 6 * (W ^ 4) := by
      have : (1 : ℝ) ≤ W ^ 4 := one_le_pow₀ (by linarith)
      linarith
    simpa only [one_mul] using mul_le_mul h1 hK_ge1 (by norm_num) (by linarith)
  have hκ_le119 : κ_max ≤ W ^ 119 := by
    dsimp [κ_max]
    have hU10_le_W50 : U ^ 10 ≤ W ^ 50 := by
      have hNat : U_nat ^ 10 ≤ W_nat ^ 50 := by
        calc
          U_nat ^ 10 ≤ (W_nat ^ 5) ^ 10 := Nat.pow_le_pow_left hU_le_W5 10
          _ = W_nat ^ 50 := by rw [← pow_mul]
      dsimp only [W, U]; exact_mod_cast hNat
    have hK_W50 : K ≤ W ^ 50 := hK_le.trans hU10_le_W50
    have h1 : 6 * (W ^ 4) * K ≤ W * (W ^ 4) * (W ^ 50) := by
      have h6 : (6 : ℝ) ≤ W := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right h6 (by positivity)) hK_W50
        (by linarith) (by positivity)
    have h2 : W * (W ^ 4) * (W ^ 50) = W ^ 55 := by
      rw [mul_assoc, ← pow_add, ← pow_succ']
    have h3 : W ^ 55 ≤ W ^ 119 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact (h1.trans (le_of_eq h2)).trans h3
  rcases pcc_density_caps_of_le cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity hBalance
      hk hkSymm hNonGeom hLargeN (by linarith) hκ_le119 with ⟨hDomMass, hLocalCap⟩
  have hn_ge2 : 2 ≤ Fintype.card V := by
    have : 20420 ≤ U_nat ^ 250 := by
      have h1 : U_nat ^ 1 ≤ U_nat ^ 250 := Nat.pow_le_pow_right hU_pos_nat (by norm_num)
      rw [pow_one] at h1
      exact hU_ge0.trans h1
    change U_nat ^ 250 < Fintype.card V at hLargeN
    linarith
  have hMuLB' : (7 : ℝ) / 8 * (((cfg.valency k : ℝ) ^ 2) / (Fintype.card V : ℝ)) ≤
      (cfg.p domColor k k : ℝ) := by
    have hEq : (7 : ℝ) / 8 * (((cfg.valency k : ℝ) ^ 2) / (Fintype.card V : ℝ)) =
        (7 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))) := by
      ring
    rw [hEq]; exact hμk_lb
  have h256Q : 256 * Q ≤ U ^ 52 := by
    dsimp [Q]
    have hC : (256 * 27 : ℝ) ≤ U := by linarith
    have h1 : 256 * (27 * (U ^ 40) * K) ≤ (U * (U ^ 40)) * (U ^ 10) := by
      have hEq : 256 * (27 * (U ^ 40) * K) = ((256 * 27 : ℝ) * (U ^ 40)) * K := by
        simp only [mul_assoc]
      rw [hEq]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) hK_le
        (by linarith) (by positivity)
    have h2 : (U * (U ^ 40)) * (U ^ 10) = U ^ 51 := by
      rw [← pow_succ', ← pow_add]
    have h3 : U ^ 51 ≤ U ^ 52 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact (h1.trans (le_of_eq h2)).trans h3
  have hPosLB : ∀ (ω : Ω) (x : V), 0 < cfgSetDensity (S ω) x →
      256 * Q * (cfg.valency k : ℝ) ≤ cfgSetDensity (S ω) x := by
    intro ω x hpos
    unfold cfgSetDensity at hpos ⊢
    split_ifs at hpos with hx
    · simp only [hx, ↓reduceIte]
      have hCardPos : (0 : ℝ) < ((S ω).card : ℝ) :=
        lt_of_lt_of_le (by norm_num) (hm_ge2.trans (hSp.card_lb ω))
      rw [le_div_iff₀ hCardPos]
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos (α := V))
      have hCardLe : ((S ω).card : ℝ) ≤ m_max := hSp.card_ub ω
      have hpm : (cfg.valency k : ℝ) * ((S ω).card : ℝ) ≤
          (Fintype.card V : ℝ) / (U ^ 52) := by
        have h1 : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) * ((S ω).card : ℝ) ≤
            1 / (U ^ 52) :=
          (mul_le_mul_of_nonneg_left hCardLe (by positivity)).trans hpm_ub
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
        have hL : (Fintype.card V : ℝ) *
            (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) * ((S ω).card : ℝ)) =
            (cfg.valency k : ℝ) * ((S ω).card : ℝ) := by
          rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hn_pos)]
        rw [hL] at h2
        simpa [div_eq_mul_inv] using h2
      calc
        256 * Q * (cfg.valency k : ℝ) * ((S ω).card : ℝ)
          = (256 * Q) * ((cfg.valency k : ℝ) * ((S ω).card : ℝ)) := by
            simp only [mul_assoc]
        _ ≤ (U ^ 52) * ((Fintype.card V : ℝ) / (U ^ 52)) :=
            mul_le_mul h256Q hpm (by positivity) (by positivity)
        _ = (Fintype.card V : ℝ) :=
            mul_div_cancel₀ _ (pow_ne_zero 52 (ne_of_gt hU_pos))
    · exact absurd hpos (lt_irrefl 0)
  have hPairUB : ∀ x y : V, x ≠ y →
      μ.expect (fun ω =>
        cfgWalkAvg H k (cfgSetDensity (S ω)) x *
          cfgWalkAvg H k (cfgSetDensity (S ω)) y) ≤ Q := by
    intro x y hne
    have hSP := spread_pairs_lemma hDomNe hDomSymm hDomHalf hβ hΓ₀ hBalance hk hkSymm
      hn₁_le_dk2 hNonGeom hμk_pos hμk_ub hpkrk2 hrk_gt1 hSp hm_ge2 (by linarith) hne
    have hrk_div : rk / m_min ≤ U ^ 38 := by
      rw [div_le_iff₀ (by linarith : 0 < m_min)]
      have h1 := mul_le_mul_of_nonneg_left hm_lb (pow_nonneg (le_of_lt hU_pos) 38)
      have hEq : (U ^ 38) * (rk / (U ^ 38)) = rk :=
        mul_div_cancel₀ _ (pow_ne_zero 38 (ne_of_gt hU_pos))
      rw [hEq] at h1
      exact h1
    have hU2_le : U ^ 2 ≤ U ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hCoeff : 12 * (W ^ 4) * (rk / m_min) + 15 * (W ^ 6) ≤ 27 * (U ^ 40) := by
      have h1 : 12 * (W ^ 4) * (rk / m_min) ≤ 12 * (U ^ 2) * (U ^ 38) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW4_le_U2 (by norm_num)) hrk_div
          (by positivity) (by positivity)
      have h2 : 12 * (U ^ 2) * (U ^ 38) = 12 * (U ^ 40) := by
        rw [mul_assoc, ← pow_add]
      have h3 : 15 * (W ^ 6) ≤ 15 * (U ^ 2) :=
        mul_le_mul_of_nonneg_left hW6_le_U2 (by norm_num)
      linarith
    calc
      μ.expect (fun ω =>
          cfgWalkAvg H k (cfgSetDensity (S ω)) x *
            cfgWalkAvg H k (cfgSetDensity (S ω)) y)
        ≤ (12 * (W ^ 4) * (rk / m_min) + 15 * (W ^ 6)) * K := hSP
      _ ≤ (27 * (U ^ 40)) * K := mul_le_mul_of_nonneg_right hCoeff (by linarith)
      _ = Q := rfl
  rcases config_pair_criterion μ H hn_ge2 hDomNe hDomSymm hk hkSymm hn_le_2dk2 hMuLB'
      hSp.pins_len (isRandomCfgDensity_cfgSetDensity H stepPins S hSp.nonempty hSp.visible)
      hQ_ge1 hκ_ge1 hDomMass hLocalCap
      (hSp.mean_le hDomNe hDomSymm hβ hΓ₀ hBalance hk hpkrk2 hm_ge2 (by linarith))
      hPosLB hPairUB with ⟨pins, hLen, hDisc⟩
  refine ⟨pins, hLen.trans ?_, hDisc⟩
  refine pin_budget_le_nonGeometricPinBound hβ hΓ₀ hLargeN (hk_step.trans (by norm_num : 5 ≤ 6))
    (by linarith : 1 ≤ 256 * Q) ?_
  exact h256Q.trans (pow_le_pow_right₀ (by linarith) (by norm_num : 52 ≤ 58))

/-- Initial deterministic-size `2`-spread seed (`S₁(u₁, u₂) = 𝔛_k(u₁) ∩ 𝔛_k(u₂)` of exact size
`μ_k` on uniform `domColor`-pairs `(u₁, u₂)` with `stepPins = [u₁, u₂]` of length `2`). -/
private lemma dom_pair_seed [Nonempty V]
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C}
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hDomNe : domColor ≠ cfg.diagColor)
    (hkSymm : cfg.transpose k = k)
    (hμk_pos : 1 ≤ cfg.p domColor k k) :
    let DomSubtype := { p : V × V // cfg.color p.1 p.2 = domColor }
    ∃ (hNe : Nonempty DomSubtype),
      @IsCfgSpreadSet V C _ _ _ _ DomSubtype _
        (@finProbUniform DomSubtype _ hNe) cfg domColor k
        (cfg.p domColor k k : ℝ) (cfg.p domColor k k : ℝ) 2 2
        (fun ω => [ω.1.1, ω.1.2])
        (fun ω => cfg.fiber ω.1.1 k ∩ cfg.fiber ω.1.2 k) := by
  let DomSet := (Finset.univ ×ˢ (Finset.univ : Finset V)).filter
    (fun p => cfg.color p.1 p.2 = domColor)
  have hCardDomSet : DomSet.card = Fintype.card V * cfg.valency domColor := by
    rw [Finset.card_filter, Finset.sum_product]
    have hEach : ∀ x : V, (∑ y : V, if cfg.color x y = domColor then 1 else 0) =
        cfg.valency domColor := by
      intro x; rw [← Finset.card_filter]; exact cfg.card_fiber x domColor
    simp [hEach]
  have hn_eq : Fintype.card V = 1 + cfg.valency domColor + cfg.nondomDeg domColor :=
    cfg.card_V_eq_one_add_dom_add_nondom hDomNe
  have hn_le_2n₁ : Fintype.card V ≤ 2 * cfg.valency domColor := by omega
  have hDomCardPos : 0 < DomSet.card := by
    rw [hCardDomSet]
    have hn_pos : 0 < Fintype.card V := Fintype.card_pos (α := V)
    have hn₁_pos : 0 < cfg.valency domColor := by omega
    exact Nat.mul_pos hn_pos hn₁_pos
  rcases Finset.card_pos.1 hDomCardPos with ⟨p₀, hp₀⟩
  have hNe : Nonempty { p : V × V // cfg.color p.1 p.2 = domColor } :=
    ⟨⟨p₀, (Finset.mem_filter.1 hp₀).2⟩⟩
  refine ⟨hNe, ?_⟩
  have : Nonempty { p : V × V // cfg.color p.1 p.2 = domColor } := hNe
  have hSubtypeCard : Fintype.card { p : V × V // cfg.color p.1 p.2 = domColor } =
      Fintype.card V * cfg.valency domColor := by
    rw [← hCardDomSet, Fintype.card_subtype]
    congr 1
  have hEachCard : ∀ ω : { p : V × V // cfg.color p.1 p.2 = domColor },
      (cfg.fiber ω.1.1 k ∩ cfg.fiber ω.1.2 k).card = cfg.p domColor k k := by
    intro ω
    have h := card_fiber_transpose_inter_eq cfg k ω.1.1 ω.1.2
    rwa [hkSymm, ω.2] at h
  -- General pair bound on `𝔼[f(x) f(y)] ≤ 2 * (|𝔛_k(x) ∩ 𝔛_k(y)| / μ_k)^2`:
  have hPairGen : ∀ x y : V,
      (finProbUniform { p : V × V // cfg.color p.1 p.2 = domColor }).expect
        (fun ω => cfgSetDensity (cfg.fiber ω.1.1 k ∩ cfg.fiber ω.1.2 k) x *
          cfgSetDensity (cfg.fiber ω.1.1 k ∩ cfg.fiber ω.1.2 k) y) ≤
      2 * ((((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) := by
    intro x y
    rw [finProbUniform_expect, hSubtypeCard]
    let μk : ℝ := (cfg.p domColor k k : ℝ)
    let n : ℝ := (Fintype.card V : ℝ)
    have hμk_pos_R : 0 < μk := by dsimp [μk]; exact_mod_cast hμk_pos
    have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
    have hSymmMem : ∀ u z : V, z ∈ cfg.fiber u k ↔ u ∈ cfg.fiber z k := by
      intro u z
      simp only [HomogeneousCoherentConfig.fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by rw [cfg.color_symm u z, h, hkSymm],
             fun h => by rw [cfg.color_symm z u, h, hkSymm]⟩
    have hTerm : ∀ ω : { p : V × V // cfg.color p.1 p.2 = domColor },
        cfgSetDensity (cfg.fiber ω.1.1 k ∩ cfg.fiber ω.1.2 k) x *
          cfgSetDensity (cfg.fiber ω.1.1 k ∩ cfg.fiber ω.1.2 k) y =
        if ω.1 ∈ (cfg.fiber x k ∩ cfg.fiber y k) ×ˢ (cfg.fiber x k ∩ cfg.fiber y k)
        then (n / μk) ^ 2 else 0 := by
      intro ω
      unfold cfgSetDensity
      rw [hEachCard ω]
      by_cases hx : x ∈ cfg.fiber ω.1.1 k ∩ cfg.fiber ω.1.2 k <;>
      by_cases hy : y ∈ cfg.fiber ω.1.1 k ∩ cfg.fiber ω.1.2 k
      · have hMem : ω.1 ∈ (cfg.fiber x k ∩ cfg.fiber y k) ×ˢ (cfg.fiber x k ∩ cfg.fiber y k) := by
          rcases Finset.mem_inter.1 hx with ⟨hx1, hx2⟩
          rcases Finset.mem_inter.1 hy with ⟨hy1, hy2⟩
          exact Finset.mem_product.2
            ⟨Finset.mem_inter.2 ⟨(hSymmMem _ _).1 hx1, (hSymmMem _ _).1 hy1⟩,
             Finset.mem_inter.2 ⟨(hSymmMem _ _).1 hx2, (hSymmMem _ _).1 hy2⟩⟩
        simp [hx, hy, hMem, n, μk, sq]
      · have hNot : ω.1 ∉ (cfg.fiber x k ∩ cfg.fiber y k) ×ˢ (cfg.fiber x k ∩ cfg.fiber y k) := by
          intro hMem
          rcases Finset.mem_product.1 hMem with ⟨h1, h2⟩
          exact hy (Finset.mem_inter.2
            ⟨(hSymmMem _ _).2 (Finset.mem_inter.1 h1).2,
             (hSymmMem _ _).2 (Finset.mem_inter.1 h2).2⟩)
        simp [hx, hy, hNot]
      · have hNot : ω.1 ∉ (cfg.fiber x k ∩ cfg.fiber y k) ×ˢ (cfg.fiber x k ∩ cfg.fiber y k) := by
          intro hMem
          rcases Finset.mem_product.1 hMem with ⟨h1, h2⟩
          exact hx (Finset.mem_inter.2
            ⟨(hSymmMem _ _).2 (Finset.mem_inter.1 h1).1,
             (hSymmMem _ _).2 (Finset.mem_inter.1 h2).1⟩)
        simp [hx, hy, hNot]
      · have hNot : ω.1 ∉ (cfg.fiber x k ∩ cfg.fiber y k) ×ˢ (cfg.fiber x k ∩ cfg.fiber y k) := by
          intro hMem
          rcases Finset.mem_product.1 hMem with ⟨h1, h2⟩
          exact hx (Finset.mem_inter.2
            ⟨(hSymmMem _ _).2 (Finset.mem_inter.1 h1).1,
             (hSymmMem _ _).2 (Finset.mem_inter.1 h2).1⟩)
        simp [hx, hy, hNot]
    simp_rw [hTerm]
    have hCountLe : (∑ ω : { p : V × V // cfg.color p.1 p.2 = domColor },
        if ω.1 ∈ (cfg.fiber x k ∩ cfg.fiber y k) ×ˢ (cfg.fiber x k ∩ cfg.fiber y k)
        then (n / μk) ^ 2 else 0) ≤
        (((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) ^ 2) * ((n / μk) ^ 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hInj : ((Finset.univ : Finset { p : V × V // cfg.color p.1 p.2 = domColor }).filter
          (fun ω => ω.1 ∈ (cfg.fiber x k ∩ cfg.fiber y k) ×ˢ (cfg.fiber x k ∩ cfg.fiber y k))).card ≤
          ((cfg.fiber x k ∩ cfg.fiber y k) ×ˢ (cfg.fiber x k ∩ cfg.fiber y k)).card := by
        refine Finset.card_le_card_of_injOn (fun ω => ω.1)
          (fun ω hω => (Finset.mem_filter.1 hω).2)
          (fun ω₁ _ ω₂ _ hEq => Subtype.ext hEq)
      rw [Finset.card_product] at hInj
      rw [sq]
      exact_mod_cast hInj
    have hDenomGe : (n ^ 2) / 2 ≤ ((Fintype.card V * cfg.valency domColor : ℕ) : ℝ) := by
      push_cast
      have h2n₁ : n ≤ 2 * (cfg.valency domColor : ℝ) := by dsimp [n]; exact_mod_cast hn_le_2n₁
      have := mul_le_mul_of_nonneg_left h2n₁ (le_of_lt hn_pos)
      dsimp [n] at this ⊢
      linarith
    have hDenomPos : (0 : ℝ) < ((Fintype.card V * cfg.valency domColor : ℕ) : ℝ) := by
      linarith [pow_pos hn_pos 2]
    calc
      (∑ ω : { p : V × V // cfg.color p.1 p.2 = domColor },
          if ω.1 ∈ (cfg.fiber x k ∩ cfg.fiber y k) ×ˢ (cfg.fiber x k ∩ cfg.fiber y k)
          then (n / μk) ^ 2 else 0) /
          ((Fintype.card V * cfg.valency domColor : ℕ) : ℝ)
        ≤ ((((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) ^ 2) * ((n / μk) ^ 2)) /
            ((n ^ 2) / 2) := by
          exact div_le_div₀ (by positivity) hCountLe (by positivity) hDenomGe
      _ = 2 * ((((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) / μk) ^ 2) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hμk_pos_R]
  refine {
    nonempty := fun ω => Finset.card_pos.1 (by rw [hEachCard ω]; omega)
    card_lb := fun ω => by rw [hEachCard ω]
    card_ub := fun ω => by rw [hEachCard ω]
    pins_len := fun _ => by simp
    visible := fun ω pins u v huv => by
      have h1 := isVisible_fiber_of_mem_pins cfg (u₀ := ω.1.1) (pins := pins ++ [ω.1.1, ω.1.2])
        (by simp) k u v huv
      have h2 := isVisible_fiber_of_mem_pins cfg (u₀ := ω.1.2) (pins := pins ++ [ω.1.1, ω.1.2])
        (by simp) k u v huv
      simp only [Finset.mem_inter]
      exact and_congr h1 h2
    dom_pair := fun x y hxy => by
      have hCard := card_fiber_transpose_inter_eq cfg k x y
      rw [hkSymm, hxy] at hCard
      have hμ_pos : (0 : ℝ) < (cfg.p domColor k k : ℝ) := by exact_mod_cast hμk_pos
      calc
        _ ≤ 2 * ((((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) :=
          hPairGen x y
        _ = 2 * (((cfg.p domColor k k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) := by rw [hCard]
        _ = 2 := by rw [div_self (ne_of_gt hμ_pos)]; norm_num
    nondom_pair := fun x y hxy => by
      have hCard := card_fiber_transpose_inter_eq cfg k x y
      rw [hkSymm] at hCard
      have hLe : (cfg.fiber x k ∩ cfg.fiber y k).card ≤ nondomMaxOverlap cfg domColor k := by
        rw [hCard]
        exact Finset.le_sup (f := fun ℓ => cfg.p ℓ k k) hxy
      calc
        _ ≤ 2 * ((((cfg.fiber x k ∩ cfg.fiber y k).card : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) :=
          hPairGen x y
        _ ≤ 2 * (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (by exact_mod_cast hLe) (Nat.cast_nonneg _)) 2
  }

end SetDensitiesAndSpread

/-! ## Dense-Branch-Free Unique-`k`-Neighbor Set Growth (`h = 2`) -/

section UniqueNeighborGrowth

universe u v

variable {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [Fintype C]

private def uniqueKNeighbors [DecidableEq C]
    (H : HomogeneousCoherentConfig V C) (k : C) (A : Finset V) : Finset V :=
  Finset.univ.filter (fun y : V => (H.fiber y k ∩ A).card = 1)

private def domCone [DecidableEq C]
    (H : HomogeneousCoherentConfig V C) (domColor : C) (A : Finset V) : Finset V :=
  Finset.univ.filter (fun u : V => ∀ x ∈ A, H.color u x = domColor)

private def candSet [DecidableEq C]
    (H : HomogeneousCoherentConfig V C) (k : C) (A : Finset V) (u : V) : Finset V :=
  uniqueKNeighbors H k A ∩ H.fiber u k

private noncomputable def goodPins [DecidableEq C]
    (H : HomogeneousCoherentConfig V C) (domColor k : C) (A : Finset V) : Finset V :=
  (domCone H domColor A).filter (fun u : V =>
    (A.card : ℝ) * (H.p domColor k k : ℝ) / 4 ≤ ((candSet H k A u).card : ℝ))

private lemma mem_fiber_symm_iff [DecidableEq C]
    (H : HomogeneousCoherentConfig V C) {k : C} (hkSymm : H.transpose k = k) (u v : V) :
    v ∈ H.fiber u k ↔ u ∈ H.fiber v k := by
  simp only [HomogeneousCoherentConfig.fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => by rw [H.color_symm u v, h, hkSymm],
         fun h => by rw [H.color_symm v u, h, hkSymm]⟩

omit [Fintype V] in
private lemma card_mul_pred_eq_offDiag_card (S : Finset V) :
    S.card * (S.card - 1) = ((S ×ˢ S).filter (fun p : V × V => p.1 ≠ p.2)).card := by
  have hAdd : ((S ×ˢ S).filter (fun p : V × V => p.1 ≠ p.2)).card +
      ((S ×ˢ S).filter (fun p : V × V => ¬ p.1 ≠ p.2)).card = (S ×ˢ S).card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ S ×ˢ S,
        (if x.1 ≠ x.2 then 1 else 0) + (if ¬ x.1 ≠ x.2 then 1 else 0) = 1 := by
      intro x _; by_cases h : x.1 ≠ x.2 <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hDiag : ((S ×ˢ S).filter (fun p : V × V => ¬ p.1 ≠ p.2)) =
      S.image (fun x : V => (x, x)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨x, hx, hEq⟩
      injection hEq with ha hb
      subst ha; subst hb; exact ⟨⟨hx, hx⟩, rfl⟩
  have hDiagCard : (S.image (fun x : V => (x, x))).card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h => (Prod.mk.inj h).1)
  rw [hDiag, hDiagCard, Finset.card_product] at hAdd
  cases h : S.card with
  | zero => rw [h] at hAdd; omega
  | succ m =>
    rw [h] at hAdd
    have hMul : (m + 1) * (m + 1 - 1) + (m + 1) = (m + 1) * (m + 1) := by
      simp only [Nat.add_sub_cancel]; ring
    omega

private lemma nat_le_one_ind_add_mul_pred (n : ℕ) :
    n ≤ (if n = 1 then 1 else 0) + n * (n - 1) := by
  match n with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have hne : m + 2 ≠ 1 := by omega
    have hsub : m + 2 - 1 = m + 1 := by omega
    simp only [hne, ↓reduceIte, zero_add, hsub]
    exact Nat.le_mul_of_pos_right (m + 2) (by omega)

private lemma candSet_subset_biUnion [DecidableEq C]
    (H : HomogeneousCoherentConfig V C) {k : C} (hkSymm : H.transpose k = k)
    (A : Finset V) (u : V) :
    candSet H k A u ⊆ A.biUnion (fun x => H.fiber x k ∩ H.fiber u k) := by
  intro y hy
  simp only [candSet, uniqueKNeighbors, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and] at hy
  rcases Finset.card_pos.1 (by omega : 0 < (H.fiber y k ∩ A).card) with ⟨x, hx⟩
  rcases Finset.mem_inter.1 hx with ⟨hxy, hxA⟩
  refine Finset.mem_biUnion.2 ⟨x, hxA, Finset.mem_inter.2 ⟨?_, hy.2⟩⟩
  exact (mem_fiber_symm_iff H hkSymm y x).1 hxy

/-- Deterministic counting lemma for unique-`k`-neighbor set growth: for any subset `A ⊆ V` with
`1 ≤ |A| ≤ r_k / (9 * W^3)`, every `u ∈ domCone(A)` satisfies `|candSet(A, u)| ≤ |A| * μ_k`, and at
least `|V| / 6` vertices `u ∈ domCone(A)` satisfy `|candSet(A, u)| ≥ |A| * μ_k / 4`. -/
private lemma unique_neighbor_good_pins_card [DecidableEq C] [Nonempty V]
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hDensity : nonGeomDensityDenom β Γ₀ * (cfg.nondomDeg domColor) ^ 3 ≤ (Fintype.card V) ^ 2)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k)
    (hLargeN : (nonGeomBase β Γ₀) ^ 250 < Fintype.card V)
    (hrk_gt1 : 1 < (nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
      (cfg.p domColor k k : ℝ))
    {A : Finset V} (hA_ne : A.Nonempty)
    (hA_ub : (A.card : ℝ) ≤
      ((nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ)) /
        (9 * (((nonGeomW β Γ₀ : ℕ) : ℝ) ^ 3))) :
    let H := cfg.toHomogeneousCoherentConfig
    (∀ u ∈ domCone H domColor A, (candSet H k A u).card ≤ A.card * cfg.p domColor k k) ∧
      (Fintype.card V : ℝ) / 6 ≤ ((goodPins H domColor k A).card : ℝ) := by
  intro H
  have hReg := pcc_nongeom_regime_bounds cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity
    hBalance hk hkSymm hNonGeom hLargeN
  dsimp only [] at hReg
  rcases hReg with ⟨hW_ge9, _hW250_ρ_lt, hμk_pos, _hn₁_le_dk2, _hn_le_2dk2, hW249_le_dk,
    _hpk_le, _hμk_lb, hμk_ub, _hΛk_le, _h4Λk, hpkrk2, hpkrk_le⟩
  rcases nonGeomW_le hβ hΓ₀ with ⟨_, hβ_le_W, hΓ_le_W⟩
  let W_nat : ℕ := nonGeomW β Γ₀
  let W : ℝ := (W_nat : ℝ)
  let m : ℕ := A.card
  let dk : ℕ := cfg.valency k
  let μk : ℕ := cfg.p domColor k k
  let Λk : ℕ := nondomMaxOverlap H domColor k
  let ρ : ℕ := cfg.nondomDeg domColor
  let n : ℕ := Fintype.card V
  let pk : ℝ := (dk : ℝ) / (n : ℝ)
  let rk : ℝ := (Λk : ℝ) / (μk : ℝ)
  have hm_pos_nat : 1 ≤ m := hA_ne.card_pos
  have hW_pos_nat : 0 < W_nat := by omega
  have hW_pos : 0 < W := by dsimp only [W]; exact_mod_cast hW_pos_nat
  have hW_ge9_R : (9 : ℝ) ≤ W := by dsimp only [W, W_nat]; exact_mod_cast hW_ge9
  have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_ge16_nat : 16 ≤ dk := by
    have h2 : W_nat ^ 249 ≤ dk := hW249_le_dk
    have h16_le : 16 ≤ W_nat ^ 249 := by
      have h81 : 81 ≤ W_nat ^ 2 :=
        (by norm_num : 81 ≤ 9 ^ 2).trans (Nat.pow_le_pow_left hW_ge9 2)
      exact (by norm_num : 16 ≤ 81).trans
        (h81.trans (Nat.pow_le_pow_right hW_pos_nat (by norm_num)))
    exact h16_le.trans h2
  have hdk_pos : (0 : ℝ) < (dk : ℝ) := by
    have : 0 < dk := by omega
    exact_mod_cast this
  have hμk_pos_R : (0 : ℝ) < (μk : ℝ) := by dsimp only [μk]; exact_mod_cast hμk_pos
  have hm_pos_R : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; exact_mod_cast hm_pos_nat
  -- 1. Upper bound on `domCone`: `|candSet(A, u)| ≤ m * μ_k` for `u ∈ domCone`.
  have hUpperCone : ∀ u ∈ domCone H domColor A, (candSet H k A u).card ≤ m * μk := by
    intro u hu
    have hSub := candSet_subset_biUnion H hkSymm A u
    have hEach : ∀ x ∈ A, (H.fiber x k ∩ H.fiber u k).card = μk := by
      intro x hx
      have hux : H.color u x = domColor := (Finset.mem_filter.1 hu).2 x hx
      have hxu : H.color x u = domColor := by rw [H.color_symm u x, hux, hDomSymm]
      have hCard := card_fiber_transpose_inter_eq H k x u
      rwa [hkSymm, hxu] at hCard
    calc
      (candSet H k A u).card
        ≤ (A.biUnion (fun x => H.fiber x k ∩ H.fiber u k)).card := Finset.card_le_card hSub
      _ ≤ ∑ x ∈ A, (H.fiber x k ∩ H.fiber u k).card := Finset.card_biUnion_le
      _ = ∑ _x ∈ A, μk := Finset.sum_congr rfl hEach
      _ = m * μk := by rw [Finset.sum_const, smul_eq_mul]
  refine ⟨hUpperCone, ?_⟩
  -- 2. Unique-`k`-neighbor count: `|uniqueKNeighbors| ≥ (3 / 4) * m * dk`.
  have hSumDeg : (∑ y : V, (H.fiber y k ∩ A).card) = m * dk := by
    have hEachY : ∀ y : V, (H.fiber y k ∩ A).card =
        ∑ x ∈ A, if y ∈ H.fiber x k then 1 else 0 := by
      intro y
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨hyx, hxA⟩ => ⟨hxA, (mem_fiber_symm_iff H hkSymm y x).1 hyx⟩,
             fun ⟨hxA, hxy⟩ => ⟨(mem_fiber_symm_iff H hkSymm y x).2 hxy, hxA⟩⟩
    simp_rw [hEachY]
    rw [Finset.sum_comm]
    have hEachX : ∀ x ∈ A, (∑ y : V, if y ∈ H.fiber x k then 1 else 0) = dk := by
      intro x _
      rw [← Finset.card_filter]
      have hF : (Finset.univ : Finset V).filter (fun y => y ∈ H.fiber x k) = H.fiber x k := by
        ext y; simp
      rw [hF]
      exact H.card_fiber x k
    rw [Finset.sum_congr rfl hEachX, Finset.sum_const, smul_eq_mul]
  have hMaxEqΛ : maxInOverlap H k = Λk := by
    rw [maxInOverlap_eq_max_dom_nondom H hDomNe hkSymm]
    have hlt : (μk : ℝ) < (Λk : ℝ) := by
      simpa only [one_mul] using (lt_div_iff₀ hμk_pos_R).1 hrk_gt1
    exact max_eq_right (le_of_lt (by exact_mod_cast hlt))
  have hSumPairs : (∑ y : V, (H.fiber y k ∩ A).card * ((H.fiber y k ∩ A).card - 1)) ≤
      m * m * Λk := by
    let OffA := (A ×ˢ A).filter (fun p : V × V => p.1 ≠ p.2)
    have hEachY : ∀ y : V,
        (H.fiber y k ∩ A).card * ((H.fiber y k ∩ A).card - 1) =
          ∑ p ∈ OffA, if y ∈ H.fiber p.1 k ∩ H.fiber p.2 k then 1 else 0 := by
      intro y
      rw [card_mul_pred_eq_offDiag_card (H.fiber y k ∩ A), ← Finset.card_filter]
      congr 1
      ext ⟨a, b⟩
      simp only [OffA, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
      exact ⟨fun ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hne⟩ =>
              ⟨⟨⟨ha2, hb2⟩, hne⟩, (mem_fiber_symm_iff H hkSymm y a).1 ha1,
                (mem_fiber_symm_iff H hkSymm y b).1 hb1⟩,
             fun ⟨⟨⟨ha2, hb2⟩, hne⟩, ha1, hb1⟩ =>
              ⟨⟨⟨(mem_fiber_symm_iff H hkSymm y a).2 ha1, ha2⟩,
                ⟨(mem_fiber_symm_iff H hkSymm y b).2 hb1, hb2⟩⟩, hne⟩⟩
    simp_rw [hEachY]
    rw [Finset.sum_comm]
    have hEachP : ∀ p ∈ OffA,
        (∑ y : V, if y ∈ H.fiber p.1 k ∩ H.fiber p.2 k then 1 else 0) ≤ Λk := by
      intro p hp
      rw [← Finset.card_filter]
      have hF : (Finset.univ : Finset V).filter (fun y => y ∈ H.fiber p.1 k ∩ H.fiber p.2 k) =
          H.fiber p.1 k ∩ H.fiber p.2 k := by ext y; simp
      rw [hF, ← hMaxEqΛ]
      have h := card_fiber_transpose_inter_le_maxInOverlap H k (Finset.mem_filter.1 hp).2
      rwa [hkSymm] at h
    have hOffCard : OffA.card ≤ m * m := by
      calc
        OffA.card ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
        _ = m * m := Finset.card_product A A
    calc
      ∑ p ∈ OffA, ∑ y : V, (if y ∈ H.fiber p.1 k ∩ H.fiber p.2 k then 1 else 0)
        ≤ ∑ _p ∈ OffA, Λk := Finset.sum_le_sum hEachP
      _ = OffA.card * Λk := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (m * m) * Λk := Nat.mul_le_mul_right Λk hOffCard
  have hUniqNat : m * dk ≤ (uniqueKNeighbors H k A).card + m * m * Λk := by
    have h1 : (∑ y : V, (H.fiber y k ∩ A).card) ≤
        (∑ y : V, if (H.fiber y k ∩ A).card = 1 then 1 else 0) +
          ∑ y : V, (H.fiber y k ∩ A).card * ((H.fiber y k ∩ A).card - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ => nat_le_one_ind_add_mul_pred _
    rw [hSumDeg, ← Finset.card_filter] at h1
    exact h1.trans (Nat.add_le_add_left hSumPairs _)
  have hpkrk2_W3 : pk * (rk ^ 2) ≤ 2 * (W ^ 3) := by
    have hβW : (β : ℝ) ≤ W := by dsimp only [W, W_nat]; exact_mod_cast hβ_le_W
    have hΓW : (Γ₀ : ℝ) ≤ W := by dsimp only [W, W_nat]; exact_mod_cast hΓ_le_W
    have h1 : 2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ) ≤ 2 * (W ^ 2) * W :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβW 2) (by norm_num))
        hΓW (by positivity) (by positivity)
    calc
      pk * (rk ^ 2) ≤ 2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ) := hpkrk2
      _ ≤ 2 * (W ^ 2) * W := h1
      _ = 2 * (W ^ 3) := by ring
  have hmΛ_le : (m : ℝ) * (Λk : ℝ) ≤ (dk : ℝ) / 4 := by
    have hΛ_eq : (Λk : ℝ) = rk * (μk : ℝ) := by
      dsimp only [rk]; exact (div_mul_cancel₀ _ (ne_of_gt hμk_pos_R)).symm
    have hΛ_ub : (Λk : ℝ) ≤ (9 : ℝ) / 8 * (dk : ℝ) * pk * rk := by
      rw [hΛ_eq]
      have h1 := mul_le_mul_of_nonneg_left hμk_ub (show 0 ≤ rk by dsimp only [rk]; positivity)
      linarith [show rk * ((9 : ℝ) / 8 * ((dk : ℝ) * pk)) = (9 : ℝ) / 8 * (dk : ℝ) * pk * rk by ring]
    calc
      (m : ℝ) * (Λk : ℝ)
        ≤ (rk / (9 * (W ^ 3))) * ((9 : ℝ) / 8 * (dk : ℝ) * pk * rk) :=
          mul_le_mul hA_ub hΛ_ub (Nat.cast_nonneg _)
            (div_nonneg (by dsimp only [rk]; positivity) (by positivity))
      _ = ((pk * (rk ^ 2)) / (8 * (W ^ 3))) * (dk : ℝ) := by
          field_simp [ne_of_gt hW_pos]
      _ ≤ ((2 * (W ^ 3)) / (8 * (W ^ 3))) * (dk : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hdk_pos)
          exact div_le_div_of_nonneg_right hpkrk2_W3 (by positivity)
      _ = (dk : ℝ) / 4 := by
          field_simp [ne_of_gt hW_pos]; ring
  have hUniqLB : (3 : ℝ) / 4 * ((m : ℝ) * (dk : ℝ)) ≤ ((uniqueKNeighbors H k A).card : ℝ) := by
    have hR : (m : ℝ) * (dk : ℝ) ≤
        ((uniqueKNeighbors H k A).card : ℝ) + (m : ℝ) * ((m : ℝ) * (Λk : ℝ)) := by
      have : ((m * dk : ℕ) : ℝ) ≤
          (((uniqueKNeighbors H k A).card + m * m * Λk : ℕ) : ℝ) := by
        exact_mod_cast hUniqNat
      push_cast at this
      linarith [show (m : ℝ) * (m : ℝ) * (Λk : ℝ) = (m : ℝ) * ((m : ℝ) * (Λk : ℝ)) by ring]
    have h2 : (m : ℝ) * ((m : ℝ) * (Λk : ℝ)) ≤ (m : ℝ) * ((dk : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hmΛ_le (Nat.cast_nonneg _)
    linarith
  -- 3. Total candidate sum `∑_{u : V} |candSet(A, u)| = |uniqueKNeighbors| * dk`.
  have hTotalCand : (∑ u : V, (candSet H k A u).card) = (uniqueKNeighbors H k A).card * dk := by
    have hEachU : ∀ u : V, (candSet H k A u).card =
        ∑ y ∈ uniqueKNeighbors H k A, if u ∈ H.fiber y k then 1 else 0 := by
      intro u
      rw [← Finset.card_filter]
      congr 1
      ext y
      simp only [candSet, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨hy, huy⟩ => ⟨hy, (mem_fiber_symm_iff H hkSymm u y).1 huy⟩,
             fun ⟨hy, hyu⟩ => ⟨hy, (mem_fiber_symm_iff H hkSymm u y).2 hyu⟩⟩
    simp_rw [hEachU]
    rw [Finset.sum_comm]
    have hEachY : ∀ y ∈ uniqueKNeighbors H k A,
        (∑ u : V, if u ∈ H.fiber y k then 1 else 0) = dk := by
      intro y _
      rw [← Finset.card_filter]
      have hF : (Finset.univ : Finset V).filter (fun u => u ∈ H.fiber y k) = H.fiber y k := by
        ext u; simp
      rw [hF]
      exact H.card_fiber y k
    rw [Finset.sum_congr rfl hEachY, Finset.sum_const, smul_eq_mul]
  -- 4. Bound non-`domCone` contribution `∑_{u ∉ domCone} |candSet(A, u)| ≤ (1 / 4) * m * dk^2`.
  let Bad : Finset V := (Finset.univ : Finset V) \ domCone H domColor A
  let Gnd := H.nondominantGraph domColor hDomSymm
  have hBadCard : Bad.card ≤ m * (1 + ρ) := by
    have hSub : Bad ⊆ A ∪ A.biUnion (fun x => Gnd.neighborFinset x) := by
      intro u hu
      simp only [Bad, domCone, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_filter, not_forall] at hu
      rcases hu with ⟨x, hxA, hnotDom⟩
      by_cases hux : u = x
      · exact Finset.mem_union_left _ (hux ▸ hxA)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hxA, ?_⟩)
        rw [Gnd.mem_neighborFinset, H.nondominantGraph_adj_iff]
        refine (H.mem_nondomColors_iff domColor _).2 ⟨?_, ?_⟩
        · intro hxu
          apply hnotDom
          rw [H.color_symm x u, hxu, hDomSymm]
        · exact fun hdiag => hux ((H.color_diag_iff x u).1 hdiag).symm
    calc
      Bad.card
        ≤ (A ∪ A.biUnion (fun x => Gnd.neighborFinset x)).card := Finset.card_le_card hSub
      _ ≤ A.card + (A.biUnion (fun x => Gnd.neighborFinset x)).card := Finset.card_union_le _ _
      _ ≤ A.card + ∑ x ∈ A, (Gnd.neighborFinset x).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ = m + ∑ _x ∈ A, ρ := by
          congr 1
          exact Finset.sum_congr rfl fun x _ => H.card_nondominantGraph_neighborFinset hDomSymm x
      _ = m * (1 + ρ) := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hBadSumNat : (∑ u ∈ Bad, (candSet H k A u).card) ≤
      m * dk + m * Bad.card * μk + m * ρ * Λk := by
    have h1 : ∀ u ∈ Bad, (candSet H k A u).card ≤
        ∑ x ∈ A, (H.fiber x k ∩ H.fiber u k).card := by
      intro u _
      exact (Finset.card_le_card (candSet_subset_biUnion H hkSymm A u)).trans
        Finset.card_biUnion_le
    have hSwap : (∑ u ∈ Bad, ∑ x ∈ A, (H.fiber x k ∩ H.fiber u k).card) =
        ∑ x ∈ A, ∑ u ∈ Bad, (H.fiber x k ∩ H.fiber u k).card := Finset.sum_comm
    have hEachX : ∀ x ∈ A,
        (∑ u ∈ Bad, (H.fiber x k ∩ H.fiber u k).card) ≤
          dk + Bad.card * μk + ρ * Λk := by
      intro x _
      have hPt : ∀ u ∈ Bad,
          (H.fiber x k ∩ H.fiber u k).card ≤
            (if u = x then dk else 0) + μk +
              (if u ∈ Gnd.neighborFinset x then Λk else 0) := by
        intro u _
        by_cases hux : u = x
        · subst hux
          simp only [↓reduceIte]
          have hSub : H.fiber u k ∩ H.fiber u k ⊆ H.fiber u k := Finset.inter_subset_left
          have hLe : (H.fiber u k ∩ H.fiber u k).card ≤ dk :=
            (Finset.card_le_card hSub).trans (le_of_eq (H.card_fiber u k))
          omega
        · simp only [hux, ↓reduceIte, zero_add]
          by_cases hdom : H.color x u = domColor
          · have hCard := card_fiber_transpose_inter_eq H k x u
            rw [hkSymm, hdom] at hCard
            change (H.fiber x k ∩ H.fiber u k).card = μk at hCard
            omega
          · have hnd : H.color x u ≠ H.diagColor :=
              fun h => hux ((H.color_diag_iff x u).1 h).symm
            have hJ : H.color x u ∈ H.nondomColors domColor :=
              (H.mem_nondomColors_iff domColor _).2 ⟨hdom, hnd⟩
            have hNbr : u ∈ Gnd.neighborFinset x := by
              rw [Gnd.mem_neighborFinset, H.nondominantGraph_adj_iff]
              exact hJ
            have hCard := card_fiber_transpose_inter_eq H k x u
            rw [hkSymm] at hCard
            have hLeΛ : (H.fiber x k ∩ H.fiber u k).card ≤ Λk := by
              rw [hCard]
              exact Finset.le_sup (f := fun ℓ => H.p ℓ k k) hJ
            simp only [hNbr, ↓reduceIte]
            omega
      have hS1 : (∑ u ∈ Bad, if u = x then dk else 0) ≤ dk := by
        calc
          (∑ u ∈ Bad, if u = x then dk else 0)
            ≤ ∑ u : V, if u = x then dk else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = dk := by simp
      have hS2 : (∑ _u ∈ Bad, μk) = Bad.card * μk := by
        rw [Finset.sum_const, smul_eq_mul]
      have hS3 : (∑ u ∈ Bad, if u ∈ Gnd.neighborFinset x then Λk else 0) ≤ ρ * Λk := by
        calc
          (∑ u ∈ Bad, if u ∈ Gnd.neighborFinset x then Λk else 0)
            ≤ ∑ u : V, if u ∈ Gnd.neighborFinset x then Λk else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = (Gnd.neighborFinset x).card * Λk := by
              rw [← Finset.sum_filter]
              have hF : (Finset.univ : Finset V).filter (fun u => u ∈ Gnd.neighborFinset x) =
                  Gnd.neighborFinset x := by ext u; simp
              rw [hF, Finset.sum_const, smul_eq_mul]
          _ = ρ * Λk := by rw [H.card_nondominantGraph_neighborFinset hDomSymm x]
      calc
        (∑ u ∈ Bad, (H.fiber x k ∩ H.fiber u k).card)
          ≤ ∑ u ∈ Bad, ((if u = x then dk else 0) + μk +
              (if u ∈ Gnd.neighborFinset x then Λk else 0)) := Finset.sum_le_sum hPt
        _ = (∑ u ∈ Bad, if u = x then dk else 0) + (∑ _u ∈ Bad, μk) +
              (∑ u ∈ Bad, if u ∈ Gnd.neighborFinset x then Λk else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ dk + Bad.card * μk + ρ * Λk :=
            Nat.add_le_add (Nat.add_le_add hS1 (le_of_eq hS2)) hS3
    calc
      (∑ u ∈ Bad, (candSet H k A u).card)
        ≤ ∑ u ∈ Bad, ∑ x ∈ A, (H.fiber x k ∩ H.fiber u k).card := Finset.sum_le_sum h1
      _ = ∑ x ∈ A, ∑ u ∈ Bad, (H.fiber x k ∩ H.fiber u k).card := hSwap
      _ ≤ ∑ _x ∈ A, (dk + Bad.card * μk + ρ * Λk) := Finset.sum_le_sum hEachX
      _ = m * (dk + Bad.card * μk + ρ * Λk) := by rw [Finset.sum_const, smul_eq_mul]
      _ = m * dk + m * Bad.card * μk + m * ρ * Λk := by ring
  have hdk_le_ρ_nat : dk ≤ ρ :=
    Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hk
  have hρ_le_Wdk : (ρ : ℝ) ≤ W * (dk : ℝ) := by
    have hNat : ρ ≤ W_nat * dk :=
      (hBalance k hk).trans (Nat.mul_le_mul_right dk hβ_le_W)
    dsimp only [W]; exact_mod_cast hNat
  have h1ρ_le : (1 + (ρ : ℝ)) ≤ 2 * W * (dk : ℝ) := by
    have h1_le_ρ : (1 : ℝ) ≤ (ρ : ℝ) := by
      have : 1 ≤ ρ := (show 1 ≤ dk by omega).trans hdk_le_ρ_nat
      exact_mod_cast this
    linarith
  have hTerm1 : (m : ℝ) * (dk : ℝ) ≤ (1 : ℝ) / 16 * ((m : ℝ) * ((dk : ℝ) ^ 2)) := by
    have h16 : (16 : ℝ) ≤ (dk : ℝ) := by exact_mod_cast hdk_ge16_nat
    have hMul := mul_le_mul_of_nonneg_left h16 (mul_nonneg (le_of_lt hm_pos_R) (le_of_lt hdk_pos))
    linarith [show (m : ℝ) * (dk : ℝ) * 16 = 16 * ((m : ℝ) * (dk : ℝ)) by ring,
      show (m : ℝ) * (dk : ℝ) * (dk : ℝ) = (m : ℝ) * ((dk : ℝ) ^ 2) by ring]
  have hTerm3 : (m : ℝ) * (ρ : ℝ) * (Λk : ℝ) ≤ (1 : ℝ) / 16 * ((m : ℝ) * ((dk : ℝ) ^ 2)) := by
    have hΛ_eq : (Λk : ℝ) = rk * (μk : ℝ) := by
      dsimp only [rk]; exact (div_mul_cancel₀ _ (ne_of_gt hμk_pos_R)).symm
    have hΛ_le : (Λk : ℝ) ≤ 2 * (dk : ℝ) * (pk * rk) := by
      rw [hΛ_eq]
      have h1 := mul_le_mul_of_nonneg_left hμk_ub (show 0 ≤ rk by dsimp only [rk]; positivity)
      have hnn : 0 ≤ (dk : ℝ) * (pk * rk) := by dsimp only [pk, rk]; positivity
      linarith [show rk * ((9 : ℝ) / 8 * ((dk : ℝ) * pk)) = (9 : ℝ) / 8 * ((dk : ℝ) * (pk * rk)) by ring]
    have hΛ_le2 : (Λk : ℝ) ≤ 2 * (dk : ℝ) / (W ^ 123) := by
      calc
        (Λk : ℝ) ≤ 2 * (dk : ℝ) * (pk * rk) := hΛ_le
        _ ≤ 2 * (dk : ℝ) * (1 / (W ^ 123)) :=
          mul_le_mul_of_nonneg_left hpkrk_le (by positivity)
        _ = 2 * (dk : ℝ) / (W ^ 123) := mul_one_div _ _
    have hW122 : (32 : ℝ) ≤ W ^ 122 := by
      have : (9 : ℝ) ^ 2 ≤ W ^ 122 :=
        (pow_le_pow_left₀ (by norm_num) hW_ge9_R 2).trans
          (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 122))
      linarith
    have hρΛ : (ρ : ℝ) * (Λk : ℝ) ≤ (1 : ℝ) / 16 * ((dk : ℝ) ^ 2) := by
      calc
        (ρ : ℝ) * (Λk : ℝ)
          ≤ (W * (dk : ℝ)) * (2 * (dk : ℝ) / (W ^ 123)) :=
            mul_le_mul hρ_le_Wdk hΛ_le2 (Nat.cast_nonneg _) (by positivity)
        _ = (2 / (W ^ 122)) * ((dk : ℝ) ^ 2) := by
            have hne : W ^ 122 ≠ 0 := pow_ne_zero 122 (ne_of_gt hW_pos)
            rw [show (123 : ℕ) = 1 + 122 by norm_num, pow_add, pow_one]
            field_simp [ne_of_gt hW_pos, hne]
        _ ≤ ((1 : ℝ) / 16) * ((dk : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_div_iff₀ (pow_pos hW_pos 122) (by norm_num)]
            linarith
    calc
      (m : ℝ) * (ρ : ℝ) * (Λk : ℝ) = (m : ℝ) * ((ρ : ℝ) * (Λk : ℝ)) := by ring
      _ ≤ (m : ℝ) * ((1 : ℝ) / 16 * ((dk : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hρΛ (Nat.cast_nonneg _)
      _ = (1 : ℝ) / 16 * ((m : ℝ) * ((dk : ℝ) ^ 2)) := by ring
  have hTerm2 : (m : ℝ) * (Bad.card : ℝ) * (μk : ℝ) ≤
      (1 : ℝ) / 8 * ((m : ℝ) * ((dk : ℝ) ^ 2)) := by
    have hBadR : (Bad.card : ℝ) ≤ (m : ℝ) * (1 + (ρ : ℝ)) := by exact_mod_cast hBadCard
    have hpkrk_le1 : pk * rk ≤ 1 :=
      hpkrk_le.trans (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))
    have hm1ρμ : (m : ℝ) * (1 + (ρ : ℝ)) * (μk : ℝ) ≤ (1 : ℝ) / 8 * ((dk : ℝ) ^ 2) := by
      have h1 : (m : ℝ) * (1 + (ρ : ℝ)) ≤ (rk / (9 * (W ^ 3))) * (2 * W * (dk : ℝ)) :=
        mul_le_mul hA_ub h1ρ_le (by positivity)
          (div_nonneg (by dsimp only [rk]; positivity) (by positivity))
      calc
        (m : ℝ) * (1 + (ρ : ℝ)) * (μk : ℝ)
          ≤ ((rk / (9 * (W ^ 3))) * (2 * W * (dk : ℝ))) * ((9 : ℝ) / 8 * ((dk : ℝ) * pk)) :=
            mul_le_mul h1 hμk_ub (Nat.cast_nonneg _) (by positivity)
        _ = ((pk * rk) / (4 * (W ^ 2))) * ((dk : ℝ) ^ 2) := by
            field_simp [ne_of_gt hW_pos]; ring
        _ ≤ (1 / (4 * (W ^ 2))) * ((dk : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_right hpkrk_le1 (by positivity)
        _ ≤ ((1 : ℝ) / 8) * ((dk : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (81 : ℝ) ≤ W ^ 2 := by
              have := pow_le_pow_left₀ (by norm_num) hW_ge9_R 2
              linarith
            linarith
    calc
      (m : ℝ) * (Bad.card : ℝ) * (μk : ℝ)
        ≤ (m : ℝ) * ((m : ℝ) * (1 + (ρ : ℝ))) * (μk : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBadR (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = (m : ℝ) * ((m : ℝ) * (1 + (ρ : ℝ)) * (μk : ℝ)) := by ring
      _ ≤ (m : ℝ) * ((1 : ℝ) / 8 * ((dk : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hm1ρμ (Nat.cast_nonneg _)
      _ = (1 : ℝ) / 8 * ((m : ℝ) * ((dk : ℝ) ^ 2)) := by ring
  have hConeSumLB : (1 : ℝ) / 2 * ((m : ℝ) * ((dk : ℝ) ^ 2)) ≤
      (∑ u ∈ domCone H domColor A, ((candSet H k A u).card : ℝ)) := by
    have hPartNat : (∑ u ∈ domCone H domColor A, (candSet H k A u).card) +
        (∑ u ∈ Bad, (candSet H k A u).card) =
        ∑ u : V, (candSet H k A u).card := by
      have hDisj : Disjoint (domCone H domColor A) Bad := Finset.disjoint_sdiff
      have hUni : domCone H domColor A ∪ Bad = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [← Finset.sum_union hDisj, hUni]
    have hPartR : (∑ u ∈ domCone H domColor A, ((candSet H k A u).card : ℝ)) +
        (∑ u ∈ Bad, ((candSet H k A u).card : ℝ)) =
        ((uniqueKNeighbors H k A).card : ℝ) * (dk : ℝ) := by
      have : (((∑ u ∈ domCone H domColor A, (candSet H k A u).card) +
          (∑ u ∈ Bad, (candSet H k A u).card) : ℕ) : ℝ) =
          (((uniqueKNeighbors H k A).card * dk : ℕ) : ℝ) := by
        rw [hPartNat, hTotalCand]
      push_cast at this
      exact this
    have hBadR : (∑ u ∈ Bad, ((candSet H k A u).card : ℝ)) ≤
        (1 : ℝ) / 4 * ((m : ℝ) * ((dk : ℝ) ^ 2)) := by
      have h1 : (∑ u ∈ Bad, ((candSet H k A u).card : ℝ)) ≤
          (m : ℝ) * (dk : ℝ) + (m : ℝ) * (Bad.card : ℝ) * (μk : ℝ) +
            (m : ℝ) * (ρ : ℝ) * (Λk : ℝ) := by
        have : ((∑ u ∈ Bad, (candSet H k A u).card : ℕ) : ℝ) ≤
            ((m * dk + m * Bad.card * μk + m * ρ * Λk : ℕ) : ℝ) := by
          exact_mod_cast hBadSumNat
        push_cast at this
        exact this
      linarith [h1, hTerm1, hTerm2, hTerm3]
    have hTotalLB : (3 : ℝ) / 4 * ((m : ℝ) * ((dk : ℝ) ^ 2)) ≤
        ((uniqueKNeighbors H k A).card : ℝ) * (dk : ℝ) := by
      have hMul := mul_le_mul_of_nonneg_right hUniqLB (le_of_lt hdk_pos)
      linarith [show (3 : ℝ) / 4 * ((m : ℝ) * (dk : ℝ)) * (dk : ℝ) =
        (3 : ℝ) / 4 * ((m : ℝ) * ((dk : ℝ) ^ 2)) by ring]
    linarith [hPartR, hBadR, hTotalLB]
  -- 5. Reverse Markov on `domCone` gives `|goodPins| ≥ |V| / 6`.
  have hConeSumUB : (∑ u ∈ domCone H domColor A, ((candSet H k A u).card : ℝ)) ≤
      ((goodPins H domColor k A).card : ℝ) * ((m : ℝ) * (μk : ℝ)) +
        (n : ℝ) * ((m : ℝ) * (μk : ℝ) / 4) := by
    have hPt : ∀ u ∈ domCone H domColor A,
        ((candSet H k A u).card : ℝ) ≤
          (if u ∈ goodPins H domColor k A then (m : ℝ) * (μk : ℝ) else 0) +
            (m : ℝ) * (μk : ℝ) / 4 := by
      intro u hu
      by_cases hG : u ∈ goodPins H domColor k A
      · simp only [hG, ↓reduceIte]
        have h1 : ((candSet H k A u).card : ℝ) ≤ (m : ℝ) * (μk : ℝ) := by
          exact_mod_cast hUpperCone u hu
        have hnn : 0 ≤ (m : ℝ) * (μk : ℝ) / 4 := by positivity
        linarith
      · simp only [hG, ↓reduceIte, zero_add]
        have hnot : ¬ (m : ℝ) * (μk : ℝ) / 4 ≤ ((candSet H k A u).card : ℝ) := by
          intro hle
          exact hG (Finset.mem_filter.2 ⟨hu, hle⟩)
        linarith
    have hGoodSub : (∑ u ∈ domCone H domColor A,
        if u ∈ goodPins H domColor k A then (m : ℝ) * (μk : ℝ) else 0) =
        ((goodPins H domColor k A).card : ℝ) * ((m : ℝ) * (μk : ℝ)) := by
      rw [← Finset.sum_filter]
      have hF : (domCone H domColor A).filter (fun u => u ∈ goodPins H domColor k A) =
          goodPins H domColor k A := by
        ext u
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => (Finset.mem_filter.1 h).1
      rw [hF, Finset.sum_const, nsmul_eq_mul]
    have hConeLeN : ((domCone H domColor A).card : ℝ) ≤ (n : ℝ) := by
      dsimp only [n]; exact_mod_cast Finset.card_le_univ (domCone H domColor A)
    calc
      (∑ u ∈ domCone H domColor A, ((candSet H k A u).card : ℝ))
        ≤ ∑ u ∈ domCone H domColor A,
            ((if u ∈ goodPins H domColor k A then (m : ℝ) * (μk : ℝ) else 0) +
              (m : ℝ) * (μk : ℝ) / 4) := Finset.sum_le_sum hPt
      _ = (∑ u ∈ domCone H domColor A,
            if u ∈ goodPins H domColor k A then (m : ℝ) * (μk : ℝ) else 0) +
          (∑ _u ∈ domCone H domColor A, (m : ℝ) * (μk : ℝ) / 4) := Finset.sum_add_distrib
      _ = ((goodPins H domColor k A).card : ℝ) * ((m : ℝ) * (μk : ℝ)) +
          ((domCone H domColor A).card : ℝ) * ((m : ℝ) * (μk : ℝ) / 4) := by
          rw [hGoodSub, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((goodPins H domColor k A).card : ℝ) * ((m : ℝ) * (μk : ℝ)) +
          (n : ℝ) * ((m : ℝ) * (μk : ℝ) / 4) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hConeLeN (by positivity))
  have hdk2_lb : (8 : ℝ) / 9 * ((n : ℝ) * (μk : ℝ)) ≤ (dk : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hμk_ub (le_of_lt hn_pos)
    have hEq : (n : ℝ) * ((9 : ℝ) / 8 * ((dk : ℝ) * pk)) = (9 : ℝ) / 8 * ((dk : ℝ) ^ 2) := by
      dsimp only [pk]; field_simp [ne_of_gt hn_pos]
    rw [hEq] at h1
    linarith
  have hmμ_pos : 0 < (m : ℝ) * (μk : ℝ) := mul_pos hm_pos_R hμk_pos_R
  have hComb : (4 : ℝ) / 9 * (n : ℝ) * ((m : ℝ) * (μk : ℝ)) ≤
      (((goodPins H domColor k A).card : ℝ) + (n : ℝ) / 4) * ((m : ℝ) * (μk : ℝ)) := by
    have hLHS : (4 : ℝ) / 9 * (n : ℝ) * ((m : ℝ) * (μk : ℝ)) ≤
        (1 : ℝ) / 2 * ((m : ℝ) * ((dk : ℝ) ^ 2)) := by
      have hMul := mul_le_mul_of_nonneg_left hdk2_lb
        (show 0 ≤ (1 : ℝ) / 2 * (m : ℝ) by positivity)
      linarith [show (1 : ℝ) / 2 * (m : ℝ) * ((8 : ℝ) / 9 * ((n : ℝ) * (μk : ℝ))) =
        (4 : ℝ) / 9 * (n : ℝ) * ((m : ℝ) * (μk : ℝ)) by ring,
        show (1 : ℝ) / 2 * (m : ℝ) * ((dk : ℝ) ^ 2) =
        (1 : ℝ) / 2 * ((m : ℝ) * ((dk : ℝ) ^ 2)) by ring]
    linarith [hLHS, hConeSumLB, hConeSumUB,
      show ((goodPins H domColor k A).card : ℝ) * ((m : ℝ) * (μk : ℝ)) +
        (n : ℝ) * ((m : ℝ) * (μk : ℝ) / 4) =
        (((goodPins H domColor k A).card : ℝ) + (n : ℝ) / 4) * ((m : ℝ) * (μk : ℝ)) by ring]
  have hCancel := le_of_mul_le_mul_right hComb hmμ_pos
  linarith

/-- One-pin unique-`k`-neighbor set-growth step: given a `K`-spread random vertex subset `S` with
`2 ≤ m_min ≤ |S| ≤ m_max ≤ r_k / (9 * W^3)` and `8 ≤ μ_k`, individualizing one uniform `u ∈ V`
conditioned on `u ∈ goodPins(S)` produces a `(U^3 * K)`-spread random vertex subset `S'` of size in
`[m_min * μ_k / 4, m_max * μ_k]` using `k_step + 1` pins. -/
private lemma unique_neighbor_growth_step [LinearOrder C] [Nonempty V] {Ω : Type u} [Fintype Ω]
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hDensity : nonGeomDensityDenom β Γ₀ * (cfg.nondomDeg domColor) ^ 3 ≤ (Fintype.card V) ^ 2)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k)
    (hLargeN : (nonGeomBase β Γ₀) ^ 250 < Fintype.card V)
    (hμk_ge8 : (8 : ℝ) ≤ (cfg.p domColor k k : ℝ))
    {μ : FinProb Ω} {m_min m_max K : ℝ} {k_step : ℕ}
    {stepPins : Ω → List V} {S : Ω → Finset V}
    (hSp : IsCfgSpreadSet μ cfg.toHomogeneousCoherentConfig domColor k m_min m_max K
      k_step stepPins S)
    (hm_ge2 : 2 ≤ m_min)
    (hm_ub : m_max ≤
      ((nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ)) /
        (9 * (((nonGeomW β Γ₀ : ℕ) : ℝ) ^ 3)))
    (hK_pos : 0 ≤ K) :
    ∃ (Ω' : Type u) (_ : Fintype Ω') (μ' : FinProb Ω')
      (stepPins' : Ω' → List V) (S' : Ω' → Finset V),
      IsCfgSpreadSet μ' cfg.toHomogeneousCoherentConfig domColor k
        (m_min * (cfg.p domColor k k : ℝ) / 4)
        (m_max * (cfg.p domColor k k : ℝ))
        ((((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 3) * K)
        (k_step + 1) stepPins' S' := by
  have hReg := pcc_nongeom_regime_bounds cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity
    hBalance hk hkSymm hNonGeom hLargeN
  dsimp only [] at hReg
  rcases hReg with ⟨hW_ge9, _hW250_ρ_lt, hμk_pos, hn₁_le_dk2, _hn_le_2dk2, _hW249_le_dk,
    _hpk_le, hμk_lb, hμk_ub, _hΛk_le, _h4Λk, hpkrk2, _hpkrk_le⟩
  rcases nonGeomBase_bounds hβ hΓ₀ with ⟨_, hU_ge0, _hW_le_U, hW3_le_U, _hU_le_W5, _hU52⟩
  let H := cfg.toHomogeneousCoherentConfig
  let W_nat : ℕ := nonGeomW β Γ₀
  let U_nat : ℕ := nonGeomBase β Γ₀
  let W : ℝ := (W_nat : ℝ)
  let U : ℝ := (U_nat : ℝ)
  let n : ℝ := (Fintype.card V : ℝ)
  let dk : ℝ := (cfg.valency k : ℝ)
  let μk : ℝ := (cfg.p domColor k k : ℝ)
  let rk : ℝ := (nondomMaxOverlap H domColor k : ℝ) / μk
  have hW_ge9_R : (9 : ℝ) ≤ W := by dsimp only [W, W_nat]; exact_mod_cast hW_ge9
  have hU_ge_R : (20420 : ℝ) ≤ U := by dsimp only [U, U_nat]; exact_mod_cast hU_ge0
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : 0 < dk := by
    dsimp only [dk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (H.valency_pos k))
  have hμk_pos_R : 0 < μk := by linarith
  have hm_le_max : m_min ≤ m_max := by
    rcases (Finset.univ : Finset Ω).eq_empty_or_nonempty with hEmp | ⟨ω₀, _⟩
    · have h1 := μ.sum_prob
      rw [hEmp, Finset.sum_empty] at h1
      linarith
    · exact (hSp.card_lb ω₀).trans (hSp.card_ub ω₀)
  have hrk_gt1 : 1 < rk := by
    have hW3_ge1 : (1 : ℝ) ≤ W ^ 3 := one_le_pow₀ (by linarith)
    have h2 : (2 : ℝ) ≤ rk / (9 * (W ^ 3)) := hm_ge2.trans (hm_le_max.trans hm_ub)
    have h18 : (18 : ℝ) ≤ rk := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 9 * (W ^ 3))).1 h2
      linarith
    linarith
  have hGoodEach : ∀ ω : Ω,
      (∀ u ∈ domCone H domColor (S ω), (candSet H k (S ω) u).card ≤ (S ω).card * cfg.p domColor k k) ∧
        n / 6 ≤ ((goodPins H domColor k (S ω)).card : ℝ) := by
    intro ω
    exact unique_neighbor_good_pins_card cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity
      hBalance hk hkSymm hNonGeom hLargeN hrk_gt1 (hSp.nonempty ω)
      ((hSp.card_ub ω).trans hm_ub)
  let μ_V : FinProb V := finProbUniform V
  let μ₀ : FinProb (Ω × V) := finProbProd μ μ_V
  let Good : Ω × V → Prop := fun p => p.2 ∈ goodPins H domColor k (S p.1)
  have hGoodProb : (1 : ℝ) / 6 ≤ μ₀.expect (fun p => if Good p then (1 : ℝ) else 0) := by
    have hCond : ∀ ω : Ω, (1 : ℝ) / 6 ≤ μ_V.expect (fun u => if Good (ω, u) then (1 : ℝ) else 0) := by
      intro ω
      dsimp only [μ_V, Good]
      rw [finProbUniform_expect, ← Finset.sum_filter]
      have hF : (Finset.univ : Finset V).filter (fun u => u ∈ goodPins H domColor k (S ω)) =
          goodPins H domColor k (S ω) := by ext u; simp
      rw [hF, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hCard := (hGoodEach ω).2
      rw [div_le_div_iff₀ (by norm_num) hn_pos]
      linarith
    dsimp only [μ₀]
    rw [finProbProd_expect]
    calc
      (1 : ℝ) / 6 = μ.expect (fun _ => (1 : ℝ) / 6) := (μ.expect_const _).symm
      _ ≤ μ.expect (fun ω => μ_V.expect (fun u => if Good (ω, u) then (1 : ℝ) else 0)) :=
        μ.expect_mono hCond
  have hGoodPos : 0 < μ₀.expect (fun p => if Good p then (1 : ℝ) else 0) :=
    lt_of_lt_of_le (by norm_num) hGoodProb
  let Ω' := { p : Ω × V // Good p }
  let μ' : FinProb Ω' := finProbReweightOn μ₀ Good (fun _ => (1 : ℝ))
    (fun _ _ => by norm_num) hGoodPos
  let stepPins' : Ω' → List V := fun p' => stepPins p'.val.1 ++ [p'.val.2]
  let S' : Ω' → Finset V := fun p' => candSet H k (S p'.val.1) p'.val.2
  -- General pair bound on `μ'` for any distinct `z ≠ w`:
  have hPairBound : ∀ z w : V, z ≠ w →
      let ov : ℝ := ((H.fiber z k ∩ H.fiber w k).card : ℝ) / μk
      μ'.expect (fun p' => cfgSetDensity (S' p') z * cfgSetDensity (S' p') w) ≤
        110 * ov * ((12 * (W ^ 4) * (ov / m_min) + 15 * (W ^ 6)) * K) := by
    intro z w hzw ov
    have hLift := finProbReweightOn_expect_lift μ₀ Good (fun _ => (1 : ℝ))
      (fun _ _ => by norm_num) hGoodPos
      (fun p => cfgSetDensity (candSet H k (S p.1) p.2) z *
        cfgSetDensity (candSet H k (S p.1) p.2) w)
    change (finProbReweightOn μ₀ Good (fun _ => (1 : ℝ))
      (fun _ _ => by norm_num) hGoodPos).expect
      (fun p' => cfgSetDensity (candSet H k (S p'.val.1) p'.val.2) z *
        cfgSetDensity (candSet H k (S p'.val.1) p'.val.2) w) ≤ _
    rw [hLift]
    have hSingleWalk : ∀ (ω : Ω) (y : V), y ∈ uniqueKNeighbors H k (S ω) →
        n / ((S ω).card : ℝ) ≤ dk * cfgWalkAvg H k (cfgSetDensity (S ω)) y := by
      intro ω y hy
      have hCard1 : (H.fiber y k ∩ S ω).card = 1 := (Finset.mem_filter.1 hy).2
      rcases Finset.card_pos.1 (by omega : 0 < (H.fiber y k ∩ S ω).card) with ⟨x₀, hx₀⟩
      rcases Finset.mem_inter.1 hx₀ with ⟨hx₀_fib, hx₀_S⟩
      have hLeSum : cfgSetDensity (S ω) x₀ ≤ ∑ x ∈ H.fiber y k, cfgSetDensity (S ω) x :=
        Finset.single_le_sum (fun x _ => cfgSetDensity_nonneg (S ω) x) hx₀_fib
      have hx₀_val : cfgSetDensity (S ω) x₀ = n / ((S ω).card : ℝ) := by
        unfold cfgSetDensity; simp only [hx₀_S, ↓reduceIte]; rfl
      rw [hx₀_val] at hLeSum
      unfold cfgWalkAvg
      have hEq : dk * ((∑ x ∈ H.fiber y k, cfgSetDensity (S ω) x) / dk) =
          ∑ x ∈ H.fiber y k, cfgSetDensity (S ω) x :=
        mul_div_cancel₀ _ (ne_of_gt hdk_pos)
      change n / ((S ω).card : ℝ) ≤ dk * ((∑ x ∈ H.fiber y k, cfgSetDensity (S ω) x) / dk)
      rwa [hEq]
    have hPt : ∀ p : Ω × V,
        (if Good p then (1 : ℝ) *
          (cfgSetDensity (candSet H k (S p.1) p.2) z *
            cfgSetDensity (candSet H k (S p.1) p.2) w) else 0) ≤
        (((16 * (dk ^ 2)) / (μk ^ 2)) *
          (cfgWalkAvg H k (cfgSetDensity (S p.1)) z *
            cfgWalkAvg H k (cfgSetDensity (S p.1)) w)) *
          (if p.2 ∈ H.fiber z k ∩ H.fiber w k then (1 : ℝ) else 0) := by
      intro ⟨ω, u⟩
      have hWalk_nn : ∀ y : V, 0 ≤ cfgWalkAvg H k (cfgSetDensity (S ω)) y := by
        intro y; unfold cfgWalkAvg
        exact div_nonneg (Finset.sum_nonneg fun x _ => cfgSetDensity_nonneg (S ω) x)
          (Nat.cast_nonneg _)
      have hRHS_nn : 0 ≤ (((16 * (dk ^ 2)) / (μk ^ 2)) *
          (cfgWalkAvg H k (cfgSetDensity (S ω)) z *
            cfgWalkAvg H k (cfgSetDensity (S ω)) w)) *
          (if u ∈ H.fiber z k ∩ H.fiber w k then (1 : ℝ) else 0) := by
        refine mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (hWalk_nn z) (hWalk_nn w))) ?_
        split_ifs <;> norm_num
      by_cases hG : Good (ω, u)
      · simp only [hG, ↓reduceIte, one_mul]
        by_cases hz : z ∈ candSet H k (S ω) u
        · by_cases hw : w ∈ candSet H k (S ω) u
          · have hu_fib : u ∈ H.fiber z k ∩ H.fiber w k :=
              Finset.mem_inter.2
                ⟨(mem_fiber_symm_iff H hkSymm u z).1 (Finset.mem_inter.1 hz).2,
                 (mem_fiber_symm_iff H hkSymm u w).1 (Finset.mem_inter.1 hw).2⟩
            simp only [hu_fib, ↓reduceIte, mul_one]
            have hCandLB : ((S ω).card : ℝ) * μk / 4 ≤ ((candSet H k (S ω) u).card : ℝ) :=
              (Finset.mem_filter.1 hG).2
            have hS_pos : (0 : ℝ) < ((S ω).card : ℝ) :=
              lt_of_lt_of_le (by norm_num) (hm_ge2.trans (hSp.card_lb ω))
            have hLB_pos : 0 < ((S ω).card : ℝ) * μk / 4 := by positivity
            have hEachFactor : ∀ y : V, y ∈ candSet H k (S ω) u →
                cfgSetDensity (candSet H k (S ω) u) y ≤
                  ((4 * dk) / μk) * cfgWalkAvg H k (cfgSetDensity (S ω)) y := by
              intro y hy
              have hVal : cfgSetDensity (candSet H k (S ω) u) y =
                  n / ((candSet H k (S ω) u).card : ℝ) := by
                unfold cfgSetDensity; simp only [hy, ↓reduceIte]; rfl
              rw [hVal]
              calc
                n / ((candSet H k (S ω) u).card : ℝ)
                  ≤ n / (((S ω).card : ℝ) * μk / 4) :=
                    div_le_div_of_nonneg_left (le_of_lt hn_pos) hLB_pos hCandLB
                _ = (4 / μk) * (n / ((S ω).card : ℝ)) := by
                    field_simp [ne_of_gt hS_pos, ne_of_gt hμk_pos_R]
                _ ≤ (4 / μk) * (dk * cfgWalkAvg H k (cfgSetDensity (S ω)) y) :=
                    mul_le_mul_of_nonneg_left
                      (hSingleWalk ω y (Finset.mem_inter.1 hy).1) (by positivity)
                _ = ((4 * dk) / μk) * cfgWalkAvg H k (cfgSetDensity (S ω)) y := by ring
            calc
              cfgSetDensity (candSet H k (S ω) u) z *
                  cfgSetDensity (candSet H k (S ω) u) w
                ≤ (((4 * dk) / μk) * cfgWalkAvg H k (cfgSetDensity (S ω)) z) *
                    (((4 * dk) / μk) * cfgWalkAvg H k (cfgSetDensity (S ω)) w) :=
                  mul_le_mul (hEachFactor z hz) (hEachFactor w hw)
                    (cfgSetDensity_nonneg _ w) (mul_nonneg (by positivity) (hWalk_nn z))
              _ = ((16 * (dk ^ 2)) / (μk ^ 2)) *
                    (cfgWalkAvg H k (cfgSetDensity (S ω)) z *
                      cfgWalkAvg H k (cfgSetDensity (S ω)) w) := by ring
          · have hw0 : cfgSetDensity (candSet H k (S ω) u) w = 0 := by
              unfold cfgSetDensity; simp only [hw, ↓reduceIte]
            rw [hw0, mul_zero]; exact hRHS_nn
        · have hz0 : cfgSetDensity (candSet H k (S ω) u) z = 0 := by
            unfold cfgSetDensity; simp only [hz, ↓reduceIte]
          rw [hz0, zero_mul]; exact hRHS_nn
      · simp only [hG, ↓reduceIte]; exact hRHS_nn
    have hUProb : μ_V.expect (fun u => if u ∈ H.fiber z k ∩ H.fiber w k then (1 : ℝ) else 0) =
        (ov * μk) / n := by
      dsimp only [μ_V, ov]
      rw [finProbUniform_expect, ← Finset.sum_filter]
      have hF : (Finset.univ : Finset V).filter (fun u => u ∈ H.fiber z k ∩ H.fiber w k) =
          H.fiber z k ∩ H.fiber w k := by ext u; simp
      rw [hF, Finset.sum_const, nsmul_eq_mul, mul_one, div_mul_cancel₀ _ (ne_of_gt hμk_pos_R)]
    have hNum : μ₀.expect (fun p => if Good p then (1 : ℝ) *
        (cfgSetDensity (candSet H k (S p.1) p.2) z *
          cfgSetDensity (candSet H k (S p.1) p.2) w) else 0) ≤
        ((16 * (dk ^ 2) * ov) / (n * μk)) *
          μ.expect (fun ω =>
            cfgWalkAvg H k (cfgSetDensity (S ω)) z *
              cfgWalkAvg H k (cfgSetDensity (S ω)) w) := by
      calc
        μ₀.expect (fun p => if Good p then (1 : ℝ) *
            (cfgSetDensity (candSet H k (S p.1) p.2) z *
              cfgSetDensity (candSet H k (S p.1) p.2) w) else 0)
          ≤ (finProbProd μ μ_V).expect (fun p =>
              (((16 * (dk ^ 2)) / (μk ^ 2)) *
                (cfgWalkAvg H k (cfgSetDensity (S p.1)) z *
                  cfgWalkAvg H k (cfgSetDensity (S p.1)) w)) *
                (if p.2 ∈ H.fiber z k ∩ H.fiber w k then (1 : ℝ) else 0)) :=
            μ₀.expect_mono hPt
        _ = (μ.expect (fun ω =>
              ((16 * (dk ^ 2)) / (μk ^ 2)) *
                (cfgWalkAvg H k (cfgSetDensity (S ω)) z *
                  cfgWalkAvg H k (cfgSetDensity (S ω)) w))) *
              μ_V.expect (fun u => if u ∈ H.fiber z k ∩ H.fiber w k then (1 : ℝ) else 0) :=
            finProbProd_expect_mul μ μ_V
              (fun ω => ((16 * (dk ^ 2)) / (μk ^ 2)) *
                (cfgWalkAvg H k (cfgSetDensity (S ω)) z *
                  cfgWalkAvg H k (cfgSetDensity (S ω)) w))
              (fun u => if u ∈ H.fiber z k ∩ H.fiber w k then (1 : ℝ) else 0)
        _ = (((16 * (dk ^ 2)) / (μk ^ 2)) *
              μ.expect (fun ω =>
                cfgWalkAvg H k (cfgSetDensity (S ω)) z *
                  cfgWalkAvg H k (cfgSetDensity (S ω)) w)) *
              ((ov * μk) / n) := by
            rw [μ.expect_const_mul, hUProb]
        _ = ((16 * (dk ^ 2) * ov) / (n * μk)) *
              μ.expect (fun ω =>
                cfgWalkAvg H k (cfgSetDensity (S ω)) z *
                  cfgWalkAvg H k (cfgSetDensity (S ω)) w) := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hμk_pos_R]
    have hNum_nn : 0 ≤ μ₀.expect (fun p => if Good p then (1 : ℝ) *
        (cfgSetDensity (candSet H k (S p.1) p.2) z *
          cfgSetDensity (candSet H k (S p.1) p.2) w) else 0) := by
      refine μ₀.expect_nonneg fun p => ?_
      split_ifs
      · exact mul_nonneg (by norm_num)
          (mul_nonneg (cfgSetDensity_nonneg _ _) (cfgSetDensity_nonneg _ _))
      · exact le_rfl
    have hDiv6 : μ₀.expect (fun p => if Good p then (1 : ℝ) *
        (cfgSetDensity (candSet H k (S p.1) p.2) z *
          cfgSetDensity (candSet H k (S p.1) p.2) w) else 0) /
        μ₀.expect (fun p => if Good p then (1 : ℝ) else 0) ≤
        6 * μ₀.expect (fun p => if Good p then (1 : ℝ) *
          (cfgSetDensity (candSet H k (S p.1) p.2) z *
            cfgSetDensity (candSet H k (S p.1) p.2) w) else 0) := by
      have h1 := div_le_div_of_nonneg_left hNum_nn (by norm_num : (0 : ℝ) < 1 / 6) hGoodProb
      linarith [show μ₀.expect (fun p => if Good p then (1 : ℝ) *
          (cfgSetDensity (candSet H k (S p.1) p.2) z *
            cfgSetDensity (candSet H k (S p.1) p.2) w) else 0) / ((1 : ℝ) / 6) =
        6 * μ₀.expect (fun p => if Good p then (1 : ℝ) *
          (cfgSetDensity (candSet H k (S p.1) p.2) z *
            cfgSetDensity (candSet H k (S p.1) p.2) w) else 0) by ring]
    have h96_110 : 6 * ((16 * (dk ^ 2) * ov) / (n * μk)) ≤ 110 * ov := by
      have hov_nn : 0 ≤ ov := div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)
      have hRatio : (dk ^ 2) / (n * μk) ≤ (8 : ℝ) / 7 := by
        rw [div_le_div_iff₀ (mul_pos hn_pos hμk_pos_R) (by norm_num)]
        have h1 := mul_le_mul_of_nonneg_left hμk_lb (le_of_lt hn_pos)
        have hEq : n * ((7 : ℝ) / 8 * (dk * (dk / n))) = (7 : ℝ) / 8 * (dk ^ 2) := by
          field_simp [ne_of_gt hn_pos]
        rw [hEq] at h1
        linarith
      calc
        6 * ((16 * (dk ^ 2) * ov) / (n * μk))
          = (96 * ov) * ((dk ^ 2) / (n * μk)) := by ring
        _ ≤ (96 * ov) * ((8 : ℝ) / 7) :=
          mul_le_mul_of_nonneg_left hRatio (by positivity)
        _ ≤ 110 * ov := by linarith
    have hWalkExp_nn : 0 ≤ μ.expect (fun ω =>
        cfgWalkAvg H k (cfgSetDensity (S ω)) z *
          cfgWalkAvg H k (cfgSetDensity (S ω)) w) := by
      refine μ.expect_nonneg fun ω => mul_nonneg ?_ ?_ <;> {
        unfold cfgWalkAvg
        exact div_nonneg (Finset.sum_nonneg fun x _ => cfgSetDensity_nonneg _ x)
          (Nat.cast_nonneg _)
      }
    have hSP := spread_pairs_exact_lemma hDomNe hDomSymm hDomHalf hβ hΓ₀ hBalance hk hkSymm
      hn₁_le_dk2 hNonGeom hμk_pos hμk_ub hpkrk2 hSp hm_ge2 hK_pos hzw
    have hov_nn : 0 ≤ ov := div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)
    calc
      μ₀.expect (fun p => if Good p then (1 : ℝ) *
          (cfgSetDensity (candSet H k (S p.1) p.2) z *
            cfgSetDensity (candSet H k (S p.1) p.2) w) else 0) /
          μ₀.expect (fun p => if Good p then (1 : ℝ) else 0)
        ≤ 6 * (((16 * (dk ^ 2) * ov) / (n * μk)) *
            μ.expect (fun ω =>
              cfgWalkAvg H k (cfgSetDensity (S ω)) z *
                cfgWalkAvg H k (cfgSetDensity (S ω)) w)) :=
          hDiv6.trans (mul_le_mul_of_nonneg_left hNum (by norm_num))
      _ = (6 * ((16 * (dk ^ 2) * ov) / (n * μk))) *
            μ.expect (fun ω =>
              cfgWalkAvg H k (cfgSetDensity (S ω)) z *
                cfgWalkAvg H k (cfgSetDensity (S ω)) w) := by ring
      _ ≤ (110 * ov) *
            μ.expect (fun ω =>
              cfgWalkAvg H k (cfgSetDensity (S ω)) z *
                cfgWalkAvg H k (cfgSetDensity (S ω)) w) :=
          mul_le_mul_of_nonneg_right h96_110 hWalkExp_nn
      _ ≤ (110 * ov) * ((12 * (W ^ 4) * (ov / m_min) + 15 * (W ^ 6)) * K) :=
          mul_le_mul_of_nonneg_left hSP (by positivity)
  have hW6_le_U2 : W ^ 6 ≤ U ^ 2 := by
    have hNat : W_nat ^ 6 ≤ U_nat ^ 2 := by
      calc
        W_nat ^ 6 = (W_nat ^ 3) ^ 2 := by rw [← pow_mul]
        _ ≤ U_nat ^ 2 := Nat.pow_le_pow_left hW3_le_U 2
    dsimp only [W, U]; exact_mod_cast hNat
  have hW4_le_W6 : W ^ 4 ≤ W ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2310_W6 : 2310 * (W ^ 6) ≤ U ^ 3 := by
    have h2310 : (2310 : ℝ) ≤ U := by linarith
    calc
      2310 * (W ^ 6) ≤ U * (U ^ 2) :=
        mul_le_mul h2310 hW6_le_U2 (by positivity) (by positivity)
      _ = U ^ 3 := by rw [← pow_succ']
  refine ⟨Ω', inferInstance, μ', stepPins', S', {
    nonempty := fun p' => by
      have hLB : ((S p'.val.1).card : ℝ) * μk / 4 ≤ ((S' p').card : ℝ) :=
        (Finset.mem_filter.1 p'.property).2
      have h1 : (2 : ℝ) * 8 / 4 ≤ ((S p'.val.1).card : ℝ) * μk / 4 := by
        have := mul_le_mul (hm_ge2.trans (hSp.card_lb p'.val.1)) hμk_ge8
          (by norm_num) (by positivity)
        linarith
      have hPos : (0 : ℝ) < ((S' p').card : ℝ) := lt_of_lt_of_le (by norm_num) (h1.trans hLB)
      exact Finset.card_pos.1 (by exact_mod_cast hPos)
    card_lb := fun p' => by
      have hLB : ((S p'.val.1).card : ℝ) * μk / 4 ≤ ((S' p').card : ℝ) :=
        (Finset.mem_filter.1 p'.property).2
      have hMul := mul_le_mul_of_nonneg_right (hSp.card_lb p'.val.1) (le_of_lt hμk_pos_R)
      linarith
    card_ub := fun p' => by
      have hCone : p'.val.2 ∈ domCone H domColor (S p'.val.1) :=
        (Finset.mem_filter.1 p'.property).1
      have hUBNat := (hGoodEach p'.val.1).1 p'.val.2 hCone
      have hUBR : ((S' p').card : ℝ) ≤ ((S p'.val.1).card : ℝ) * μk := by
        dsimp only [S', μk]; exact_mod_cast hUBNat
      exact hUBR.trans (mul_le_mul_of_nonneg_right (hSp.card_ub p'.val.1) (le_of_lt hμk_pos_R))
    pins_len := fun p' => by
      dsimp only [stepPins']
      rw [List.length_append, List.length_singleton]
      exact Nat.add_le_add_right (hSp.pins_len p'.val.1) 1
    visible := fun p' pins u v huv => by
      dsimp only [S', candSet, stepPins'] at huv ⊢
      have hVisS : IsVisible
          (cfgWlColor H.toEdgeConfig (pins ++ (stepPins p'.val.1 ++ [p'.val.2])))
          (S p'.val.1) := by
        intro a b hab
        have hAssoc : pins ++ (stepPins p'.val.1 ++ [p'.val.2]) =
            (pins ++ stepPins p'.val.1) ++ [p'.val.2] := (List.append_assoc _ _ _).symm
        rw [hAssoc] at hab
        exact hSp.visible p'.val.1 pins a b
          (cfgWlColor_append_refines H.toEdgeConfig (pins ++ stepPins p'.val.1) [p'.val.2] a b hab)
      have hSt := cfgWlColor_stable H.toEdgeConfig (pins ++ (stepPins p'.val.1 ++ [p'.val.2]))
        u v huv k (S p'.val.1) hVisS
      have hFiltEq : ∀ x : V,
          ((S p'.val.1).filter (fun w => H.toEdgeConfig.color x w = k)) =
            H.fiber x k ∩ S p'.val.1 := by
        intro x; ext w
        simp [HomogeneousCoherentConfig.fiber, and_comm]
      rw [hFiltEq u, hFiltEq v] at hSt
      have hUniqIff : u ∈ uniqueKNeighbors H k (S p'.val.1) ↔
          v ∈ uniqueKNeighbors H k (S p'.val.1) := by
        simp only [uniqueKNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, hSt]
      have hFibIff := isVisible_fiber_of_mem_pins H (u₀ := p'.val.2)
        (pins := pins ++ (stepPins p'.val.1 ++ [p'.val.2])) (by simp) k u v huv
      simp only [Finset.mem_inter]
      exact and_congr hUniqIff hFibIff
    dom_pair := fun z w hzw => by
      have hne : z ≠ w := fun h => hDomNe ((H.color_diag_iff z w).2 h ▸ hzw).symm
      have hPB := hPairBound z w hne
      have hCard := card_fiber_transpose_inter_eq H k z w
      rw [hkSymm, hzw] at hCard
      have hov1 : ((H.fiber z k ∩ H.fiber w k).card : ℝ) / μk = 1 := by
        rw [hCard]; exact div_self (ne_of_gt hμk_pos_R)
      dsimp only [] at hPB
      rw [hov1] at hPB
      have h1_div : (1 : ℝ) / m_min ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_ge2
      have hIn : 12 * (W ^ 4) * ((1 : ℝ) / m_min) + 15 * (W ^ 6) ≤ 21 * (W ^ 6) := by
        have h1 : 12 * (W ^ 4) * ((1 : ℝ) / m_min) ≤ 6 * (W ^ 4) := by
          have := mul_le_mul_of_nonneg_left h1_div (show 0 ≤ 12 * (W ^ 4) by positivity)
          linarith
        linarith [h1, hW4_le_W6]
      calc
        μ'.expect (fun p' => cfgSetDensity (S' p') z * cfgSetDensity (S' p') w)
          ≤ (110 * 1) * ((12 * (W ^ 4) * ((1 : ℝ) / m_min) + 15 * (W ^ 6)) * K) := hPB
        _ ≤ 110 * ((21 * (W ^ 6)) * K) := by
            have := mul_le_mul_of_nonneg_right hIn hK_pos
            linarith
        _ = (2310 * (W ^ 6)) * K := by ring
        _ ≤ (U ^ 3) * K := mul_le_mul_of_nonneg_right h2310_W6 hK_pos
    nondom_pair := fun z w hzw => by
      have hne : z ≠ w :=
        fun h => H.diagColor_not_mem_nondomColors domColor ((H.color_diag_iff z w).2 h ▸ hzw)
      have hPB := hPairBound z w hne
      dsimp only [] at hPB
      let ov : ℝ := ((H.fiber z k ∩ H.fiber w k).card : ℝ) / μk
      have hov_nn : 0 ≤ ov := div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)
      have hov_le_rk : ov ≤ rk := by
        have hCard := card_fiber_transpose_inter_eq H k z w
        rw [hkSymm] at hCard
        have hLe : (H.fiber z k ∩ H.fiber w k).card ≤ nondomMaxOverlap H domColor k := by
          rw [hCard]; exact Finset.le_sup (f := fun ℓ => H.p ℓ k k) hzw
        exact div_le_div_of_nonneg_right (by exact_mod_cast hLe) (le_of_lt hμk_pos_R)
      have hov_div : ov / m_min ≤ rk / 2 := by
        calc
          ov / m_min ≤ rk / m_min :=
            div_le_div_of_nonneg_right hov_le_rk (by linarith)
          _ ≤ rk / 2 :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) hm_ge2
      have hIn : 12 * (W ^ 4) * (ov / m_min) + 15 * (W ^ 6) ≤ 21 * (W ^ 6) * rk := by
        have h1 : 12 * (W ^ 4) * (ov / m_min) ≤ 6 * (W ^ 6) * rk := by
          calc
            12 * (W ^ 4) * (ov / m_min) ≤ 12 * (W ^ 6) * (rk / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hW4_le_W6 (by norm_num)) hov_div
                (by positivity) (by positivity)
            _ = 6 * (W ^ 6) * rk := by ring
        have h2 : 15 * (W ^ 6) ≤ 15 * (W ^ 6) * rk := by
          have := mul_le_mul_of_nonneg_left (le_of_lt hrk_gt1) (show 0 ≤ 15 * (W ^ 6) by positivity)
          linarith
        linarith
      calc
        μ'.expect (fun p' => cfgSetDensity (S' p') z * cfgSetDensity (S' p') w)
          ≤ (110 * ov) * ((12 * (W ^ 4) * (ov / m_min) + 15 * (W ^ 6)) * K) := hPB
        _ ≤ (110 * rk) * ((21 * (W ^ 6) * rk) * K) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hov_le_rk (by norm_num))
              (mul_le_mul_of_nonneg_right hIn hK_pos)
              (mul_nonneg (by positivity) hK_pos)
              (by linarith)
        _ = ((2310 * (W ^ 6)) * K) * (rk ^ 2) := by ring
        _ ≤ ((U ^ 3) * K) * (rk ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2310_W6 hK_pos) (sq_nonneg rk)
  }⟩

/-- Stages 3–4 completion helper for `two_mark_growth_splitting` (factored out to keep per-theorem
tactic elaboration light and avoid inline `letI` instances). -/
private lemma two_mark_growth_stages34 [LinearOrder C] [Nonempty V] {Ω₃ : Type u} [Fintype Ω₃]
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hDensity : nonGeomDensityDenom β Γ₀ * (cfg.nondomDeg domColor) ^ 3 ≤ (Fintype.card V) ^ 2)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k)
    (hLargeN : (nonGeomBase β Γ₀) ^ 250 < Fintype.card V)
    (hrk_large : (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 45) <
      (nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ))
    (hμk_ge8 : (8 : ℝ) ≤ (cfg.p domColor k k : ℝ))
    (hμ_lt : (cfg.p domColor k k : ℝ) <
      ((nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ)) /
        (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 38))
    (hm2_lt : (cfg.p domColor k k : ℝ) * (cfg.p domColor k k : ℝ) / 4 <
      ((nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ)) /
        (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 38))
    (hStage4_lb : ((nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ)) /
        (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 38) ≤
      (((cfg.p domColor k k : ℝ) ^ 4) / 64))
    (hpm_later : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
        (16 * ((((nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
          (cfg.p domColor k k : ℝ)) /
          (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 38)) ^ 2)) ≤
      1 / (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 52))
    (hCap16 : 16 * (((nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ)) /
        (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 38)) ≤
      ((nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ)) /
        (9 * (((nonGeomW β Γ₀ : ℕ) : ℝ) ^ 3)))
    {μ₃ : FinProb Ω₃} {stepPins₃ : Ω₃ → List V} {S₃ : Ω₃ → Finset V}
    (hSp3 : IsCfgSpreadSet μ₃ cfg.toHomogeneousCoherentConfig domColor k
      (((cfg.p domColor k k : ℝ) * (cfg.p domColor k k : ℝ) / 4) * (cfg.p domColor k k : ℝ) / 4)
      (((cfg.p domColor k k : ℝ) * (cfg.p domColor k k : ℝ)) * (cfg.p domColor k k : ℝ))
      ((((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 3) * ((((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 3) * 2))
      (3 + 1) stepPins₃ S₃) :
    ∃ pins : List V,
      pins.length ≤ nonGeometricPinBound β Γ₀ (Fintype.card V) ∧
      IsDiscrete (cfgWlColor cfg.toHomogeneousCoherentConfig.toEdgeConfig pins) := by
  rcases nonGeomBase_bounds hβ hΓ₀ with ⟨_, hU_ge0, _, _, _, _⟩
  let U_nat : ℕ := nonGeomBase β Γ₀
  let U : ℝ := (U_nat : ℝ)
  let μk : ℝ := (cfg.p domColor k k : ℝ)
  let pk : ℝ := (cfg.valency k : ℝ) / (Fintype.card V : ℝ)
  let rk : ℝ := (nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) / μk
  have hU_ge_R : (20420 : ℝ) ≤ U := by dsimp only [U, U_nat]; exact_mod_cast hU_ge0
  have hU3_ge1 : (1 : ℝ) ≤ U ^ 3 := one_le_pow₀ (by linarith)
  have hK3_ge1 : (1 : ℝ) ≤ (U ^ 3) * ((U ^ 3) * 2) := by
    have hK2 : (1 : ℝ) ≤ (U ^ 3) * 2 := by linarith
    have := mul_le_mul hU3_ge1 hK2 (by norm_num) (by positivity)
    linarith
  have hK3_le : (U ^ 3) * ((U ^ 3) * 2) ≤ U ^ 10 := by
    calc
      (U ^ 3) * ((U ^ 3) * 2) ≤ (U ^ 3) * ((U ^ 3) * U) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      _ = U ^ 7 := by rw [← pow_succ U 3, ← pow_add]
      _ ≤ U ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hpm3 : pk * ((μk * μk) * μk) ≤ 1 / (U ^ 52) := by
    have hSq : (μk * μk) * μk ≤ 16 * ((rk / (U ^ 38)) ^ 2) := by
      have h1 : μk * μk ≤ 4 * (rk / (U ^ 38)) := by linarith
      have h2 := mul_le_mul h1 (le_of_lt hμ_lt) (by positivity) (by positivity)
      have hnn : 0 ≤ (rk / (U ^ 38)) ^ 2 := sq_nonneg _
      linarith [show 4 * (rk / (U ^ 38)) * (rk / (U ^ 38)) =
        4 * ((rk / (U ^ 38)) ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_left hSq (by dsimp only [pk]; positivity)).trans hpm_later
  by_cases hC3 : rk / (U ^ 38) ≤ (μk * μk / 4) * μk / 4
  · exact set_lemma cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity hBalance hk hkSymm
      hNonGeom hLargeN hrk_large hSp3 (by norm_num) hK3_ge1 hK3_le hC3 hpm3
  · have hm3_lt : (μk * μk / 4) * μk / 4 < rk / (U ^ 38) := not_le.1 hC3
    have hm3_ge2 : (2 : ℝ) ≤ (μk * μk / 4) * μk / 4 := by
      have hm2_ge2 : (2 : ℝ) ≤ μk * μk / 4 := by
        have := mul_le_mul hμk_ge8 hμk_ge8 (by norm_num) (by positivity)
        linarith
      have := mul_le_mul hm2_ge2 hμk_ge8 (by norm_num) (by positivity)
      linarith
    have hUB3 : (μk * μk) * μk ≤ rk / (9 * (((nonGeomW β Γ₀ : ℕ) : ℝ) ^ 3)) :=
      (by linarith : (μk * μk) * μk ≤ 16 * (rk / (U ^ 38))).trans hCap16
    rcases unique_neighbor_growth_step cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity hBalance
      hk hkSymm hNonGeom hLargeN hμk_ge8 hSp3 hm3_ge2 hUB3 (by linarith) with
      ⟨Ω₄, hFin₄, μ₄, stepPins₄, S₄, hSp4⟩
    have hK4_ge1 : (1 : ℝ) ≤ (U ^ 3) * ((U ^ 3) * ((U ^ 3) * 2)) := by
      have := mul_le_mul hU3_ge1 hK3_ge1 (by norm_num) (by positivity)
      linarith
    have hK4_le : (U ^ 3) * ((U ^ 3) * ((U ^ 3) * 2)) ≤ U ^ 10 := by
      calc
        (U ^ 3) * ((U ^ 3) * ((U ^ 3) * 2))
          ≤ (U ^ 3) * ((U ^ 3) * ((U ^ 3) * U)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (by positivity))
            (by positivity)
        _ = U ^ 10 := by rw [← pow_succ U 3, ← pow_add, ← pow_add]
    have hpm4 : pk * (((μk * μk) * μk) * μk) ≤ 1 / (U ^ 52) := by
      have hSq : ((μk * μk) * μk) * μk ≤ 16 * ((rk / (U ^ 38)) ^ 2) := by
        have h1 : (μk * μk) * μk ≤ 16 * (rk / (U ^ 38)) := by linarith
        have h2 := mul_le_mul h1 (le_of_lt hμ_lt) (by positivity) (by positivity)
        linarith [show 16 * (rk / (U ^ 38)) * (rk / (U ^ 38)) =
          16 * ((rk / (U ^ 38)) ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_left hSq (by dsimp only [pk]; positivity)).trans hpm_later
    have hC4 : rk / (U ^ 38) ≤ ((μk * μk / 4) * μk / 4) * μk / 4 := by
      linarith [hStage4_lb,
        show ((μk * μk / 4) * μk / 4) * μk / 4 = (μk ^ 4) / 64 by ring]
    exact @set_lemma V C _ _ _ _ _ Ω₄ hFin₄ cfg domColor hDomNe hDomSymm β Γ₀ hβ hΓ₀
      hDomHalf hDensity hBalance k hk hkSymm hNonGeom hLargeN hrk_large
      μ₄ _ _ _ _ stepPins₄ S₄ hSp4 (by norm_num) hK4_ge1 hK4_le hC4 hpm4

/-- `h = 2` dense-branch-free 3-step unique-`k`-neighbor set-growth splitting theorem:
when `|V| > U^250`, `r_k > U^45`, and `r_k / U^37 < (|V| * p_k^2)^4` (the exact complement of
the `h = 2` capped-averaging window upper bound `hWinUB` at `A₀ = 7 * W^3`), starting from the
`domColor`-pair seed `S₁` of exact size `μ_k` and applying up to 3 steps of
`unique_neighbor_growth_step` reaches the `set_lemma` threshold `r_k / U^38` using at most `5`
step pins per round and splits `cfg` within `nonGeometricPinBound β Γ₀ |V|` pins. -/
theorem two_mark_growth_splitting [LinearOrder C] [Nonempty V]
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hDensity : nonGeomDensityDenom β Γ₀ * (cfg.nondomDeg domColor) ^ 3 ≤ (Fintype.card V) ^ 2)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k)
    (hLargeN : (nonGeomBase β Γ₀) ^ 250 < Fintype.card V)
    (hrk_large : (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 45) <
      (nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ))
    (hGrowthWindow :
      ((nondomMaxOverlap cfg.toHomogeneousCoherentConfig domColor k : ℝ) /
        (cfg.p domColor k k : ℝ)) /
        (((nonGeomBase β Γ₀ : ℕ) : ℝ) ^ 37) <
      (((Fintype.card V : ℝ) *
        (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ 2)) ^ 4)) :
    ∃ pins : List V,
      pins.length ≤ nonGeometricPinBound β Γ₀ (Fintype.card V) ∧
      IsDiscrete (cfgWlColor cfg.toHomogeneousCoherentConfig.toEdgeConfig pins) := by
  have hReg := pcc_nongeom_regime_bounds cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity
    hBalance hk hkSymm hNonGeom hLargeN
  dsimp only [] at hReg
  rcases hReg with ⟨hW_ge9, _hW250_ρ_lt, hμk_pos, _hn₁_le_dk2, _hn_le_2dk2, _hW249_le_dk,
    _hpk_le, hμk_lb, hμk_ub, _hΛk_le, _h4Λk, hpkrk2, _hpkrk_le⟩
  rcases nonGeomW_le hβ hΓ₀ with ⟨_, hβ_le_W, hΓ_le_W⟩
  rcases nonGeomBase_bounds hβ hΓ₀ with ⟨_, hU_ge0, _hW_le_U, hW3_le_U, _hU_le_W5, hU52_le_W247⟩
  let H := cfg.toHomogeneousCoherentConfig
  let W_nat : ℕ := nonGeomW β Γ₀
  let U_nat : ℕ := nonGeomBase β Γ₀
  let W : ℝ := (W_nat : ℝ)
  let U : ℝ := (U_nat : ℝ)
  let n : ℝ := (Fintype.card V : ℝ)
  let dk : ℝ := (cfg.valency k : ℝ)
  let μk : ℝ := (cfg.p domColor k k : ℝ)
  let pk : ℝ := dk / n
  let rk : ℝ := (nondomMaxOverlap H domColor k : ℝ) / μk
  have hW_pos_nat : 0 < W_nat := by omega
  have hU_pos_nat : 0 < U_nat := by change 0 < nonGeomBase β Γ₀; omega
  have hW_pos : 0 < W := by dsimp only [W]; exact_mod_cast hW_pos_nat
  have hU_pos : 0 < U := by dsimp only [U]; exact_mod_cast hU_pos_nat
  have hW_ge9_R : (9 : ℝ) ≤ W := by dsimp only [W, W_nat]; exact_mod_cast hW_ge9
  have hU_ge_R : (20420 : ℝ) ≤ U := by dsimp only [U, U_nat]; exact_mod_cast hU_ge0
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hμk_pos_R : 0 < μk := by dsimp only [μk]; exact_mod_cast hμk_pos
  have hrk_pos : 0 < rk := lt_of_le_of_lt (by positivity) hrk_large
  -- 1. `rk < 2 * U^37 * μk^4`, `8 ≤ μk`, and `rk / U^38 ≤ μk^4 / 64`.
  have hrk_lt_μ4 : rk / (U ^ 37) < 2 * (μk ^ 4) := by
    have hnpk2 : n * (pk ^ 2) ≤ (8 : ℝ) / 7 * μk := by
      have hEq : n * (pk ^ 2) = dk * pk := by
        dsimp only [pk]; field_simp [ne_of_gt hn_pos]
      rw [hEq]
      linarith [hμk_lb]
    have hPow4 : (n * (pk ^ 2)) ^ 4 ≤ (((8 : ℝ) / 7) ^ 4) * (μk ^ 4) := by
      calc
        (n * (pk ^ 2)) ^ 4 ≤ ((8 : ℝ) / 7 * μk) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hnpk2 4
        _ = (((8 : ℝ) / 7) ^ 4) * (μk ^ 4) := mul_pow _ _ 4
    have h87 : (((8 : ℝ) / 7) ^ 4) * (μk ^ 4) ≤ 2 * (μk ^ 4) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact lt_of_lt_of_le hGrowthWindow (hPow4.trans h87)
  have hμk_ge8 : (8 : ℝ) ≤ μk := by
    have hU8 : U ^ 8 < 2 * (μk ^ 4) := by
      have h1 : U ^ 8 ≤ rk / (U ^ 37) := by
        rw [le_div_iff₀ (pow_pos hU_pos 37)]
        rw [show U ^ 8 * U ^ 37 = U ^ 45 by rw [← pow_add]]
        exact le_of_lt hrk_large
      exact lt_of_le_of_lt h1 hrk_lt_μ4
    have h8192 : (2 : ℝ) * (8 ^ 4) ≤ U ^ 8 := by
      have h1 : U ^ 1 ≤ U ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [pow_one] at h1
      linarith
    have hPowLt : (8 : ℝ) ^ 4 < μk ^ 4 := by linarith
    by_contra hlt
    have : μk ^ 4 ≤ (8 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hμk_pos_R) (le_of_lt (not_le.1 hlt)) 4
    linarith
  have hStage4_lb : rk / (U ^ 38) ≤ (μk ^ 4) / 64 := by
    have hEq : rk / (U ^ 38) = (rk / (U ^ 37)) / U := by
      rw [div_div rk (U ^ 37) U, ← pow_succ U 37]
    rw [hEq]
    calc
      (rk / (U ^ 37)) / U ≤ (2 * (μk ^ 4)) / U :=
        div_le_div_of_nonneg_right (le_of_lt hrk_lt_μ4) (le_of_lt hU_pos)
      _ ≤ (2 * (μk ^ 4)) / 128 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = (μk ^ 4) / 64 := by ring
  -- 2. Auxiliary upper-bound helpers for `pk * μk ≤ 1 / U^52`, `pk * (16 * (rk / U^38)^2) ≤ 1 / U^52`,
  -- and `16 * (rk / U^38) ≤ rk / (9 * W^3)`.
  have hpm_stage1 : pk * μk ≤ 1 / (U ^ 52) := by
    have hdk3_n2 : (dk ^ 3) / (n ^ 2) ≤ 1 / (W ^ 250) := by
      have hdk_le_ρ : cfg.valency k ≤ cfg.nondomDeg domColor :=
        Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hk
      have hNat : W_nat ^ 250 * (cfg.valency k) ^ 3 ≤ (Fintype.card V) ^ 2 := by
        calc
          W_nat ^ 250 * (cfg.valency k) ^ 3
            ≤ W_nat ^ 250 * (cfg.nondomDeg domColor) ^ 3 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdk_le_ρ 3)
          _ = nonGeomDensityDenom β Γ₀ * (cfg.nondomDeg domColor) ^ 3 := rfl
          _ ≤ (Fintype.card V) ^ 2 := hDensity
      obtain ⟨W250, hW250⟩ : ∃ x, W_nat ^ 250 = x := ⟨_, rfl⟩
      have hR : (W250 : ℝ) * (dk ^ 3) ≤ n ^ 2 := by
        rw [hW250] at hNat; dsimp only [dk, n]; exact_mod_cast hNat
      have hW250_eq : W ^ 250 = (W250 : ℝ) := by
        dsimp only [W]; rw [← hW250]; push_cast; rfl
      rw [hW250_eq, div_le_div_iff₀ (pow_pos hn_pos 2) (by rw [← hW250_eq]; positivity)]
      linarith
    have hW3_ge9 : (9 : ℝ) ≤ W ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hW_ge9_R 3
      linarith
    have hU52_R : U ^ 52 ≤ W ^ 247 := by dsimp only [U, W]; exact_mod_cast hU52_le_W247
    calc
      pk * μk ≤ pk * ((9 : ℝ) / 8 * (dk * pk)) :=
        mul_le_mul_of_nonneg_left hμk_ub (by dsimp only [pk]; positivity)
      _ = (9 : ℝ) / 8 * ((dk ^ 3) / (n ^ 2)) := by
          dsimp only [pk]; field_simp [ne_of_gt hn_pos]
      _ ≤ 9 * (1 / (W ^ 250)) :=
          mul_le_mul (by norm_num) hdk3_n2 (by positivity) (by norm_num)
      _ ≤ (W ^ 3) * (1 / (W ^ 250)) :=
          mul_le_mul_of_nonneg_right hW3_ge9 (by positivity)
      _ = 1 / (W ^ 247) := by
          have hne3 : W ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hW_pos)
          rw [mul_one_div, show (250 : ℕ) = 3 + 247 by norm_num, pow_add,
            div_mul_eq_div_div, div_self hne3]
      _ ≤ 1 / (U ^ 52) :=
          div_le_div_of_nonneg_left (by norm_num) (pow_pos hU_pos 52) hU52_R
  have hpm_later : pk * (16 * ((rk / (U ^ 38)) ^ 2)) ≤ 1 / (U ^ 52) := by
    have hpkrk2_U : 16 * (pk * (rk ^ 2)) ≤ U ^ 2 := by
      have hβW : (β : ℝ) ≤ W := by dsimp only [W, W_nat]; exact_mod_cast hβ_le_W
      have hΓW : (Γ₀ : ℝ) ≤ W := by dsimp only [W, W_nat]; exact_mod_cast hΓ_le_W
      have hW3_R : W ^ 3 ≤ U := by dsimp only [W, U]; exact_mod_cast hW3_le_U
      have h1 : pk * (rk ^ 2) ≤ 2 * (W ^ 3) := by
        calc
          pk * (rk ^ 2) ≤ 2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ) := hpkrk2
          _ ≤ 2 * (W ^ 2) * W :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβW 2) (by norm_num))
              hΓW (by positivity) (by positivity)
          _ = 2 * (W ^ 3) := by ring
      have h32 : (32 : ℝ) ≤ U := by linarith
      calc
        16 * (pk * (rk ^ 2)) ≤ 32 * (W ^ 3) := by linarith
        _ ≤ U * U := mul_le_mul h32 hW3_R (by positivity) (by positivity)
        _ = U ^ 2 := by ring
    have hU52_le_74 : U ^ 52 ≤ U ^ 74 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc
      pk * (16 * ((rk / (U ^ 38)) ^ 2))
        = (16 * (pk * (rk ^ 2))) / (U ^ 76) := by
            rw [div_pow, ← pow_mul]; norm_num; ring
      _ ≤ (U ^ 2) / (U ^ 76) :=
          div_le_div_of_nonneg_right hpkrk2_U (by positivity)
      _ = 1 / (U ^ 74) := by
          have hne2 : U ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hU_pos)
          rw [show (76 : ℕ) = 2 + 74 by norm_num, pow_add, div_mul_eq_div_div, div_self hne2]
      _ ≤ 1 / (U ^ 52) :=
          div_le_div_of_nonneg_left (by norm_num) (pow_pos hU_pos 52) hU52_le_74
  have hCap16 : 16 * (rk / (U ^ 38)) ≤ rk / (9 * (W ^ 3)) := by
    have hW3_R : W ^ 3 ≤ U := by dsimp only [W, U]; exact_mod_cast hW3_le_U
    have h144 : 144 * (W ^ 3) ≤ U ^ 38 := by
      have h1 : (144 : ℝ) * (W ^ 3) ≤ U * U :=
        mul_le_mul (by linarith) hW3_R (by positivity) (by positivity)
      have h2 : U ^ 2 ≤ U ^ 38 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc
        144 * (W ^ 3) ≤ U * U := h1
        _ = U ^ 2 := by ring
        _ ≤ U ^ 38 := h2
    rw [show 16 * (rk / (U ^ 38)) = rk / ((U ^ 38) / 16) by field_simp]
    refine div_le_div_of_nonneg_left (le_of_lt hrk_pos) (by positivity) ?_
    linarith
  -- 3. Stage 1: `dom_pair_seed` (`S₁` of size `μ_k`, `K₁ = 2`, `k_step₁ = 2`).
  rcases dom_pair_seed H hDomHalf hDomNe hkSymm hμk_pos with ⟨_hNeDom, hSp1⟩
  have hK1_le : (2 : ℝ) ≤ U ^ 10 := by
    have h1 : U ^ 1 ≤ U ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at h1; linarith
  by_cases hC1 : rk / (U ^ 38) ≤ μk
  · exact set_lemma cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity hBalance hk hkSymm
      hNonGeom hLargeN hrk_large hSp1 (by norm_num) (by norm_num) hK1_le hC1 hpm_stage1
  · have hμ_lt : μk < rk / (U ^ 38) := not_le.1 hC1
    have hUB1 : μk ≤ rk / (9 * (W ^ 3)) :=
      (le_of_lt hμ_lt).trans ((by linarith [div_pos hrk_pos (pow_pos hU_pos 38)] :
        rk / (U ^ 38) ≤ 16 * (rk / (U ^ 38))).trans hCap16)
    -- Stage 2 (`S₂` of size in `[μ_k^2 / 4, μ_k^2]`, `K₂ = U^3 * 2`, `k_step₂ = 3`).
    rcases unique_neighbor_growth_step cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity hBalance
      hk hkSymm hNonGeom hLargeN hμk_ge8 hSp1 (by linarith) hUB1 (by norm_num) with
      ⟨Ω₂, hFin₂, μ₂, stepPins₂, S₂, hSp2⟩
    have hK2_ge1 : (1 : ℝ) ≤ (U ^ 3) * 2 := by
      have : (1 : ℝ) ≤ U ^ 3 := one_le_pow₀ (by linarith)
      linarith
    have hK2_le : (U ^ 3) * 2 ≤ U ^ 10 := by
      calc
        (U ^ 3) * 2 ≤ (U ^ 3) * U :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = U ^ 4 := by rw [← pow_succ U 3]
        _ ≤ U ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hpm2 : pk * (μk * μk) ≤ 1 / (U ^ 52) := by
      have hSq : μk * μk ≤ 16 * ((rk / (U ^ 38)) ^ 2) := by
        have h1 : μk * μk ≤ (rk / (U ^ 38)) * (rk / (U ^ 38)) :=
          mul_le_mul (le_of_lt hμ_lt) (le_of_lt hμ_lt) (by positivity) (by positivity)
        have hnn : 0 ≤ (rk / (U ^ 38)) ^ 2 := sq_nonneg _
        linarith [show (rk / (U ^ 38)) * (rk / (U ^ 38)) = (rk / (U ^ 38)) ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left hSq (by dsimp only [pk]; positivity)).trans hpm_later
    by_cases hC2 : rk / (U ^ 38) ≤ μk * μk / 4
    · exact @set_lemma V C _ _ _ _ _ Ω₂ hFin₂ cfg domColor hDomNe hDomSymm β Γ₀ hβ hΓ₀
        hDomHalf hDensity hBalance k hk hkSymm hNonGeom hLargeN hrk_large
        μ₂ _ _ _ _ stepPins₂ S₂ hSp2 (by norm_num) hK2_ge1 hK2_le hC2 hpm2
    · have hm2_lt : μk * μk / 4 < rk / (U ^ 38) := not_le.1 hC2
      have hm2_ge2 : (2 : ℝ) ≤ μk * μk / 4 := by
        have := mul_le_mul hμk_ge8 hμk_ge8 (by norm_num) (by positivity)
        linarith
      have hUB2 : μk * μk ≤ rk / (9 * (W ^ 3)) :=
        (by linarith : μk * μk ≤ 16 * (rk / (U ^ 38))).trans hCap16
      rcases @unique_neighbor_growth_step V C _ _ _ _ _ Ω₂ hFin₂ cfg domColor hDomNe hDomSymm
        β Γ₀ hβ hΓ₀ hDomHalf hDensity hBalance k hk hkSymm hNonGeom hLargeN hμk_ge8
        μ₂ _ _ _ _ stepPins₂ S₂ hSp2 hm2_ge2 hUB2 (by linarith) with
        ⟨Ω₃, hFin₃, μ₃, stepPins₃, S₃, hSp3⟩
      exact @two_mark_growth_stages34 V C _ _ _ _ _ Ω₃ hFin₃ cfg domColor hDomNe hDomSymm
        β Γ₀ hβ hΓ₀ hDomHalf hDensity hBalance k hk hkSymm hNonGeom hLargeN hrk_large
        hμk_ge8 hμ_lt hm2_lt hStage4_lb hpm_later hCap16 μ₃ stepPins₃ S₃ hSp3

end UniqueNeighborGrowth

end TruthMines.NonGeometricConfigSplitting
