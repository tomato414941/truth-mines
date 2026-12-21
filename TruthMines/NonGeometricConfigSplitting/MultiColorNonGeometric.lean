module

public import TruthMines.NonGeometricConfigSplitting.SpreadAndGrowth

/-!
# Eigenvalue-Free Logarithmic 1-WL Splitting for Non-Geometric Diameter-2 PCCs

Resolves the unbounded-correlation (`r_k = (max_{ℓ ∈ J} p^ℓ_{k, k}) / p^{domColor}_{k, k} → ∞`)
non-geometric diameter-2 regime of primitive coherent configurations (`λ_k^2 ≤ Γ₀ * n_k * μ_k` with
valency balance `ρ ≤ β * n_j` across nondominant colors `j ∈ J`), exponentially improving the
`O(|V|^{1/4} (log |V|)^{1/2})` individualization bound of Sun & Wilmes (*STOC 2015* /
`arXiv:1510.02195`, Lemma 3.4(a)) to `O_{β, Γ₀}(log |V|)` without strongly-regular-graph
eigenvalue identities:

* **Scope and Rank Dependence**:
  Summing the valency-balance hypothesis `ρ ≤ β * n_j` over `j ∈ J` yields `|J| ≤ β` (hence
  configuration rank `≤ β + 2`), so for fixed `(β, Γ₀)`, `pcc_nongeometric_low_lambda_splitting`
  establishes a **bounded-rank diameter-2 non-geometric PCC dichotomy** with explicit polynomial
  dependence on `(β, Γ₀)` and uniform logarithmic splitting across unbounded correlation `r_k → ∞`.
  By contrast, the standalone general-`h` multi-color capped-averaging engine
  `coherentConfig_multicolor_averaging_splitting` in `MultiColorAveraging.lean` does **not** assume
  global nondominant valency balance `ρ ≤ β * n_j` and applies directly to multiscale configurations
  (such as the rank-4 non-SRG bilinear forms scheme `H_p(3, 4)` in `BilinearThreeByFourWitness.lean`
  where `n_2 / n_1 ~ p^4 → ∞` and `r_2 ≥ p - 1 → ∞`).

* **Three-Regime Proof Architecture**:
  1. **Bounded Correlation (`r_k ≤ U^45`)**:
     Handled directly by `coherentConfig_directed_overlap_splitting` (`DirectedProgress.lean`)
     in `O((min K₀ |V|)^4 log |V|) = O_{β, Γ₀}(log |V|)` individualizations.
  2. **Unbounded Correlation, Capped Neighbor-Averaging Window (`(|V| p_k^2)^4 ≤ A₀^2 + r_k / U^37`)**:
     Instantiates `coherentConfig_multicolor_averaging_splitting` (`MultiColorAveraging.lean`) at
     `(h = 2, A₀ = 7 * W^3)`, discharging the off-diagonal multi-color walk bound purely
     combinatorially via `pcc_multicolor_offdiag_walk_bound` (`WalkAndPairCriterion.lean`).
  3. **Unbounded Correlation, Set-Growth Window (`r_k / U^37 < (|V| p_k^2)^4` and `U^45 < r_k`)**:
     Handled by `two_mark_growth_splitting` (`SpreadAndGrowth.lean`), which avoids any rich-clique
     or least-eigenvalue dense branch by growing the `domColor`-pair seed `S₁` of size `μ_k` via
     at most `3` unique-`k`-neighbor intersection steps (`≤ 5` pins per round) up to `r_k / U^38`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NonGeometricConfigSplitting

open TruthMines.CliqueGeometrySplitting
open scoped BigOperators

/-- Eigenvalue-free logarithmic 1-dimensional naive-refinement splitting for primitive coherent
configurations in the diameter-2 balanced-valency non-geometric regime (exponentially improving
Sun & Wilmes, *STOC 2015* / `arXiv:1510.02195`, Lemma 3.4(a) from `O(|V|^{1/4} (log |V|)^{1/2})` to
`O_{β, Γ₀}(log |V|)` uniformly across unbounded correlation `r_k → ∞`):
whenever `2 * ρ + 2 ≤ |V|`, `nonGeomDensityDenom β Γ₀ * ρ^3 ≤ |V|^2`, `ρ ≤ β * n_j` (`∀ j ∈ J`,
which in particular implies `|J| ≤ β` and rank `≤ β + 2`), and some symmetric nondominant color
`k ∈ J` lies below the Metsch local-clique threshold `λ_k^2 ≤ Γ₀ * n_k * p^{domColor}_{k, k}`,
there exists a vertex tuple `pins` of length at most
`nonGeometricPinBound β Γ₀ |V| = O_{β, Γ₀}(log |V|)` whose naive 1-WL configuration refinement
`cfgWlColor` is discrete. -/
theorem pcc_nongeometric_low_lambda_splitting
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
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
      Γ₀ * cfg.valency k * cfg.p domColor k k) :
    ∃ pins : List V,
      pins.length ≤ nonGeometricPinBound β Γ₀ (Fintype.card V) ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  let H := cfg.toHomogeneousCoherentConfig
  let W_nat : ℕ := nonGeomW β Γ₀
  let U_nat : ℕ := nonGeomBase β Γ₀
  -- Regime 0: Small vertex count `|V| ≤ U^250`.
  by_cases hSmallN : Fintype.card V ≤ U_nat ^ 250
  · by_cases hn1 : Fintype.card V ≤ 1
    · refine ⟨[], by simp, ?_⟩
      intro u v _
      exact Fintype.card_le_one_iff.1 hn1 u v
    · refine ⟨(Finset.univ : Finset V).toList, ?_, ?_⟩
      · rw [Finset.length_toList, Finset.card_univ]
        unfold nonGeometricPinBound
        simp only [hn1, ↓reduceIte]
        have hPos : 1 ≤ Nat.floor (Real.log (Fintype.card V : ℝ)) + 1 :=
          Nat.succ_le_succ (Nat.zero_le _)
        exact hSmallN.trans (Nat.le_mul_of_pos_right _ hPos)
      · intro u v huv
        have hu : u ∈ (Finset.univ : Finset V).toList := by simp
        exact (cfgWlColor_isSingleton_of_mem cfg.toEdgeConfig hu v huv.symm).symm
  · have hLargeN : U_nat ^ 250 < Fintype.card V := not_le.1 hSmallN
    have hReg := pcc_nongeom_regime_bounds cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity
      hBalance hk hkSymm hNonGeom hLargeN
    dsimp only [] at hReg
    rcases hReg with ⟨hW_ge9, _hW250_ρ_lt, hμk_pos, hn₁_le_dk2, hn_le_2dk2, hW249_le_dk,
      hpk_le, hμk_lb, hμk_ub, _hΛk_le, h4Λk, hpkrk2, _hpkrk_le⟩
    rcases nonGeomW_le hβ hΓ₀ with ⟨_, hβ_le_W, hΓ_le_W⟩
    rcases nonGeomBase_bounds hβ hΓ₀ with ⟨_, hU_ge0, _, _, _, _⟩
    let W : ℝ := (W_nat : ℝ)
    let U : ℝ := (U_nat : ℝ)
    let n : ℝ := (Fintype.card V : ℝ)
    let dk : ℝ := (cfg.valency k : ℝ)
    let μk : ℝ := (cfg.p domColor k k : ℝ)
    let pk : ℝ := dk / n
    let rk : ℝ := (nondomMaxOverlap H domColor k : ℝ) / μk
    have hW_pos_nat : 0 < W_nat := by omega
    have hW_pos : 0 < W := by dsimp only [W]; exact_mod_cast hW_pos_nat
    have hW_ge9_R : (9 : ℝ) ≤ W := by dsimp only [W, W_nat]; exact_mod_cast hW_ge9
    have hU_ge_R : (20420 : ℝ) ≤ U := by dsimp only [U, U_nat]; exact_mod_cast hU_ge0
    have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast (Fintype.card_pos (α := V))
    have hdk_pos : 0 < dk := by
      dsimp only [dk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (H.valency_pos k))
    have hμk_pos_R : 0 < μk := by dsimp only [μk]; exact_mod_cast hμk_pos
    -- Common separation inequality `2 * maxInOverlap H k + 2 ≤ cfg.valency k`.
    have hSep : 2 * maxInOverlap H k + 2 ≤ cfg.valency k := by
      rw [maxInOverlap_eq_max_dom_nondom H hDomNe hkSymm]
      have hdk_ge8 : 8 ≤ cfg.valency k := by
        have h1 : 8 ≤ W_nat ^ 249 :=
          (by norm_num : 8 ≤ 9 ^ 1).trans
            ((Nat.pow_le_pow_left hW_ge9 1).trans (Nat.pow_le_pow_right hW_pos_nat (by norm_num)))
        exact h1.trans hW249_le_dk
      have h2μ : 2 * cfg.p domColor k k + 2 ≤ cfg.valency k := by
        have hW250_ge9 : (9 : ℝ) ≤ W ^ 250 :=
          hW_ge9_R.trans (by
            have h1 : W ^ 1 ≤ W ^ 250 := pow_le_pow_right₀ (by linarith) (by norm_num)
            rwa [pow_one] at h1)
        have hpk_le9 : pk ≤ 1 / 9 :=
          hpk_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hW250_ge9)
        have hμ_le_dk4 : μk ≤ dk / 4 := by
          calc
            μk ≤ (9 : ℝ) / 8 * (dk * pk) := hμk_ub
            _ ≤ (9 : ℝ) / 8 * (dk * (1 / 9)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpk_le9 (le_of_lt hdk_pos)) (by norm_num)
            _ = dk / 8 := by ring
            _ ≤ dk / 4 := by linarith
        have hNat : 4 * cfg.p domColor k k ≤ cfg.valency k := by
          have : 4 * μk ≤ dk := by linarith
          dsimp only [μk, dk] at this; exact_mod_cast this
        omega
      have h2Λ : 2 * nondomMaxOverlap H domColor k + 2 ≤ cfg.valency k := by
        change 4 * nondomMaxOverlap H domColor k + 4 ≤ cfg.valency k at h4Λk; omega
      rcases max_cases (H.p domColor k k) (nondomMaxOverlap H domColor k) with
        ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> rw [hEq]
      · exact h2μ
      · exact h2Λ
    -- Regime 1: Bounded correlation `rk ≤ U^45` via `coherentConfig_directed_overlap_splitting`.
    by_cases hrk_small : rk ≤ U ^ 45
    · let K₀ : ℕ := 3 * (U_nat ^ 45)
      have hK₀_pos : 1 ≤ K₀ := by
        have : 1 ≤ U_nat ^ 45 := Nat.one_le_pow 45 U_nat (by omega)
        dsimp only [K₀]; omega
      have hk_ne_diag : k ≠ H.diagColor := (H.mem_nondomColors_iff domColor k).1 hk |>.2
      have hn_μk_le : Fintype.card V * cfg.p domColor k k ≤ 2 * ((cfg.valency k) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hμk_ub (le_of_lt hn_pos)
        have hEq : n * ((9 : ℝ) / 8 * (dk * pk)) = (9 : ℝ) / 8 * (dk ^ 2) := by
          dsimp only [pk]; field_simp [ne_of_gt hn_pos]
        rw [hEq] at h1
        have hR : n * μk ≤ 2 * (dk ^ 2) := by
          have : 0 ≤ dk ^ 2 := sq_nonneg dk
          linarith
        dsimp only [n, μk, dk] at hR; exact_mod_cast hR
      have hOverlap : Fintype.card V * max 1 (maxInOverlap H k) ≤ K₀ * ((cfg.valency k) ^ 2) := by
        have hU45_pos : 1 ≤ U_nat ^ 45 := Nat.one_le_pow 45 U_nat (by omega)
        have h2_le_K₀ : 2 ≤ K₀ := by dsimp only [K₀]; omega
        rw [maxInOverlap_eq_max_dom_nondom H hDomNe hkSymm]
        rcases max_cases 1 (max (H.p domColor k k) (nondomMaxOverlap H domColor k)) with
          ⟨hEq1, _⟩ | ⟨hEq2, _⟩
        · rw [hEq1, Nat.mul_one]
          have hn_le_2dk2_nat : Fintype.card V ≤ 2 * ((cfg.valency k) ^ 2) := by
            exact_mod_cast hn_le_2dk2
          exact hn_le_2dk2_nat.trans (Nat.mul_le_mul_right _ h2_le_K₀)
        · rw [hEq2]
          rcases max_cases (H.p domColor k k) (nondomMaxOverlap H domColor k) with
            ⟨hEqD, _⟩ | ⟨hEqN, _⟩
          · rw [hEqD]
            exact hn_μk_le.trans (Nat.mul_le_mul_right _ h2_le_K₀)
          · rw [hEqN]
            have hΛ_le : (nondomMaxOverlap H domColor k : ℝ) ≤ μk * (U ^ 45) := by
              have h1 := (div_le_iff₀ hμk_pos_R).1 hrk_small
              linarith
            have hnμR : n * μk ≤ 2 * (dk ^ 2) := by dsimp only [n, μk, dk]; exact_mod_cast hn_μk_le
            have hMulR : n * (nondomMaxOverlap H domColor k : ℝ) ≤ (K₀ : ℝ) * (dk ^ 2) := by
              calc
                n * (nondomMaxOverlap H domColor k : ℝ)
                  ≤ n * (μk * (U ^ 45)) := mul_le_mul_of_nonneg_left hΛ_le (le_of_lt hn_pos)
                _ = (n * μk) * (U ^ 45) := by ring
                _ ≤ (2 * (dk ^ 2)) * (U ^ 45) :=
                    mul_le_mul_of_nonneg_right hnμR (by positivity)
                _ ≤ (3 * (U ^ 45)) * (dk ^ 2) := by
                    have : 0 ≤ (U ^ 45) * (dk ^ 2) := by positivity
                    linarith
                _ = (K₀ : ℝ) * (dk ^ 2) := by dsimp only [K₀, U]; push_cast; ring
            dsimp only [n, dk] at hMulR; exact_mod_cast hMulR
      rcases coherentConfig_directed_overlap_splitting H hk_ne_diag hK₀_pos hOverlap hSep with
        ⟨pins, hPinsLen, hDisc⟩
      refine ⟨pins, ?_, hDisc⟩
      have hn_not_le1 : ¬ Fintype.card V ≤ 1 := by
        have h1 : U_nat ^ 1 ≤ U_nat ^ 250 :=
          Nat.pow_le_pow_right (by omega : 0 < U_nat) (by norm_num)
        rw [pow_one] at h1
        omega
      dsimp only [directedOverlapPinBound] at hPinsLen
      simp only [hn_not_le1, ↓reduceIte] at hPinsLen
      let B : ℝ := 64 * (((min K₀ (Fintype.card V) : ℕ) : ℝ) + 1)
      have hB_ge1 : 1 ≤ B := by
        dsimp only [B]
        have : (0 : ℝ) ≤ ((min K₀ (Fintype.card V) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hB_le : B ≤ U ^ 58 := by
        have hMin : ((min K₀ (Fintype.card V) : ℕ) : ℝ) ≤ 3 * (U ^ 45) := by
          have h1 : min K₀ (Fintype.card V) ≤ K₀ := Nat.min_le_left _ _
          have hR : ((min K₀ (Fintype.card V) : ℕ) : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast h1
          have hK : (K₀ : ℝ) = 3 * (U ^ 45) := by dsimp only [K₀, U]; push_cast; rfl
          rwa [hK] at hR
        have hU45_ge1 : (1 : ℝ) ≤ U ^ 45 := one_le_pow₀ (by linarith)
        have h256 : B ≤ 256 * (U ^ 45) := by dsimp only [B]; linarith
        calc
          B ≤ U * (U ^ 45) :=
            h256.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          _ = U ^ 46 := by rw [← pow_succ']
          _ ≤ U ^ 58 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hBudget := pin_budget_le_nonGeometricPinBound hβ hΓ₀ hLargeN
        (show 1 ≤ 6 by norm_num) hB_ge1 hB_le
      rw [Nat.one_mul] at hBudget
      exact hPinsLen.trans hBudget
    · have hrk_large : U ^ 45 < rk := not_le.1 hrk_small
      let A₀ : ℕ := 7 * (W_nat ^ 3)
      have hBaseEq : (A₀ + 2) * (2 ^ 2) = U_nat := by
        dsimp only [A₀, U_nat, W_nat]
        exact (nonGeomBase_def β Γ₀).symm
      -- Branch between `h = 2` capped neighbor-averaging and 3-step unique-`k`-neighbor growth.
      by_cases hWinUB :
          ((n * (pk ^ 2)) ^ 4) ≤ ((A₀ : ℝ) ^ 2) + rk / ((((A₀ + 2) * (2 ^ 2) : ℕ) : ℝ) ^ 37)
      · -- Regime 2: Capped neighbor-averaging at `(h = 2, A₀ = 7 * W^3)`.
        have hA₀_pos : 1 ≤ A₀ := by
          have : 1 ≤ W_nat ^ 3 := Nat.one_le_pow 3 W_nat hW_pos_nat
          dsimp only [A₀]; omega
        have hDom : 2 * (1 + H.nondomDeg domColor) ≤ Fintype.card V := by
          change 2 * (1 + cfg.nondomDeg domColor) ≤ Fintype.card V; omega
        have hβ_le_A₀ : β ≤ A₀ := by
          have h1 : W_nat ^ 1 ≤ W_nat ^ 3 := Nat.pow_le_pow_right hW_pos_nat (by norm_num)
          rw [pow_one] at h1
          have h2 : W_nat ^ 3 ≤ A₀ := by dsimp only [A₀]; omega
          exact hβ_le_W.trans (h1.trans h2)
        have hBalK : H.nondomDeg domColor ≤ A₀ * H.valency k :=
          (hBalance k hk).trans (Nat.mul_le_mul_right _ hβ_le_A₀)
        have hWinLB : 1 / (A₀ : ℝ) ≤ n * (pk ^ 2) := by
          have hA₀_ge2 : (2 : ℝ) ≤ (A₀ : ℝ) := by
            have : 2 ≤ A₀ := by
              have : 1 ≤ W_nat ^ 3 := Nat.one_le_pow 3 W_nat hW_pos_nat
              dsimp only [A₀]; omega
            exact_mod_cast this
          have hHalf : (1 : ℝ) / 2 ≤ n * (pk ^ 2) := by
            have hEq : n * (pk ^ 2) = (dk ^ 2) / n := by
              dsimp only [pk]; field_simp [ne_of_gt hn_pos]
            rw [hEq, div_le_div_iff₀ (by norm_num) hn_pos]
            linarith
          exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA₀_ge2).trans hHalf
        have hPhi : multiColorWeightedCorr H domColor k 2 ≤ (A₀ : ℝ) * rk := by
          unfold multiColorWeightedCorr
          simp only [Nat.reduceSub, pow_one]
          have hEach : ∀ b ∈ H.nondomColors domColor,
              ((H.valency b : ℝ) / dk) * ((H.p b k k : ℝ) / μk) ≤
                ((H.valency b : ℝ) / dk) * rk := by
            intro b hb
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hLe : H.p b k k ≤ nondomMaxOverlap H domColor k :=
              Finset.le_sup (f := fun ℓ => H.p ℓ k k) hb
            exact div_le_div_of_nonneg_right (by exact_mod_cast hLe) (le_of_lt hμk_pos_R)
          have hSumVal : (∑ b ∈ H.nondomColors domColor, (H.valency b : ℝ) / dk) ≤ (A₀ : ℝ) := by
            rw [← Finset.sum_div]
            have hSumEq : (∑ b ∈ H.nondomColors domColor, (H.valency b : ℝ)) =
                (H.nondomDeg domColor : ℝ) := by
              unfold HomogeneousCoherentConfig.nondomDeg
              push_cast; rfl
            rw [hSumEq, div_le_iff₀ hdk_pos]
            dsimp only [dk]; exact_mod_cast hBalK
          calc
            ∑ b ∈ H.nondomColors domColor,
                ((H.valency b : ℝ) / dk) * ((H.p b k k : ℝ) / μk)
              ≤ ∑ b ∈ H.nondomColors domColor, ((H.valency b : ℝ) / dk) * rk :=
                Finset.sum_le_sum hEach
            _ = (∑ b ∈ H.nondomColors domColor, (H.valency b : ℝ) / dk) * rk :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ (A₀ : ℝ) * rk :=
                mul_le_mul_of_nonneg_right hSumVal (le_of_lt (lt_of_le_of_lt (by positivity) hrk_large))
        have hPR2 : pk * (rk ^ 2) ≤ (A₀ : ℝ) := by
          have hβW : (β : ℝ) ≤ W := by dsimp only [W]; exact_mod_cast hβ_le_W
          have hΓW : (Γ₀ : ℝ) ≤ W := by dsimp only [W]; exact_mod_cast hΓ_le_W
          have h1 : 2 * ((β : ℝ) ^ 2) * (Γ₀ : ℝ) ≤ 2 * (W ^ 2) * W :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβW 2) (by norm_num))
              hΓW (by positivity) (by positivity)
          have hA₀_eq : (A₀ : ℝ) = 7 * (W ^ 3) := by dsimp only [A₀, W]; push_cast; rfl
          rw [hA₀_eq]
          have hnn : 0 ≤ W ^ 3 := by positivity
          linarith [hpkrk2, h1, show 2 * (W ^ 2) * W = 2 * (W ^ 3) by ring]
        have hWalkOff : ∀ z w : V, z ≠ w →
            multiColorWeightedWalk H domColor k 2 z w ≤ (A₀ : ℝ) * (pk * rk) := by
          intro z w hzw
          unfold multiColorWeightedWalk
          simp only [Nat.reduceSub, pow_one]
          let F := (H.fiber z k ×ˢ H.fiber w k).filter
            (fun p => H.color p.1 p.2 ∈ H.nondomColors domColor)
          have hEach : ∀ p ∈ F, ((H.p (H.color p.1 p.2) k k : ℝ) / μk) ≤ rk := by
            intro p hp
            have hLe : H.p (H.color p.1 p.2) k k ≤ nondomMaxOverlap H domColor k :=
              Finset.le_sup (f := fun ℓ => H.p ℓ k k) (Finset.mem_filter.1 hp).2
            exact div_le_div_of_nonneg_right (by exact_mod_cast hLe) (le_of_lt hμk_pos_R)
          have hWalkCard := pcc_multicolor_offdiag_walk_bound H hDomNe hDomSymm hDomHalf
            hβ hΓ₀ hBalance hk hkSymm hn₁_le_dk2 hNonGeom hzw
          have hCoeff : 16 * (Γ₀ : ℝ) + 26 + 6 * ((β : ℝ) ^ 3) ≤ (A₀ : ℝ) := by
            have hβW : (β : ℝ) ≤ W := by dsimp only [W]; exact_mod_cast hβ_le_W
            have hΓW : (Γ₀ : ℝ) ≤ W := by dsimp only [W]; exact_mod_cast hΓ_le_W
            have hA₀_eq : (A₀ : ℝ) = 7 * (W ^ 3) := by dsimp only [A₀, W]; push_cast; rfl
            rw [hA₀_eq]
            have hβ3 : ((β : ℝ) ^ 3) ≤ W ^ 3 := pow_le_pow_left₀ (by positivity) hβW 3
            have hW3 : 16 * W + 26 ≤ W ^ 3 := by
              have h81 : (81 : ℝ) ≤ W ^ 2 := by
                have := pow_le_pow_left₀ (by norm_num) hW_ge9_R 2
                linarith
              have hMul := mul_le_mul_of_nonneg_right h81 (le_of_lt hW_pos)
              linarith [show (81 : ℝ) * W = 81 * W by rfl, show (W ^ 2) * W = W ^ 3 by ring]
            linarith
          have hrk_nn : 0 ≤ rk := le_of_lt (lt_of_le_of_lt (by positivity) hrk_large)
          calc
            (∑ p ∈ F, (H.p (H.color p.1 p.2) k k : ℝ) / μk) / (dk ^ 2)
              ≤ (∑ _p ∈ F, rk) / (dk ^ 2) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum hEach) (by positivity)
            _ = ((F.card : ℝ) / (dk ^ 2)) * rk := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
            _ ≤ ((16 * (Γ₀ : ℝ) + 26 + 6 * ((β : ℝ) ^ 3)) * pk) * rk :=
                mul_le_mul_of_nonneg_right hWalkCard hrk_nn
            _ ≤ ((A₀ : ℝ) * pk) * rk :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hCoeff (by dsimp only [pk]; positivity)) hrk_nn
            _ = (A₀ : ℝ) * (pk * rk) := by ring
        rcases coherentConfig_multicolor_averaging_splitting H hDomNe hDomSymm hk hkSymm
            (show 2 ≤ 2 from le_rfl) hA₀_pos hDom hBalK hSep hμk_lb hWinLB hWinUB
            hPhi hPR2 hWalkOff with ⟨pins, hPinsLen, hDisc⟩
        have hPinEq : averagingPinBound 2 A₀ (Fintype.card V) =
            nonGeometricPinBound β Γ₀ (Fintype.card V) := by
          unfold averagingPinBound nonGeometricPinBound
          rw [hBaseEq]
        rw [hPinEq] at hPinsLen
        exact ⟨pins, hPinsLen, hDisc⟩
      · -- Regime 3: Set-growth window `rk / U^37 < (|V| * pk^2)^4` and `U^45 < rk`.
        have hNot : ((A₀ : ℝ) ^ 2) + rk / ((((A₀ + 2) * (2 ^ 2) : ℕ) : ℝ) ^ 37) <
            ((n * (pk ^ 2)) ^ 4) := not_le.1 hWinUB
        rw [hBaseEq] at hNot
        have hGrowthWin : rk / (U ^ 37) < ((n * (pk ^ 2)) ^ 4) := by
          have : 0 ≤ (A₀ : ℝ) ^ 2 := sq_nonneg _
          linarith
        exact two_mark_growth_splitting cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity
          hBalance hk hkSymm hNonGeom hLargeN hrk_large hGrowthWin

/-- Configuration automorphism group and logarithmic splitting bound for diameter-2 balanced-valency
non-geometric primitive coherent configurations (`Nat.card (ConfigAut cfg) ≤ |V|^{O_{β, Γ₀}(log |V|)}`,
improving Sun & Wilmes, *STOC 2015*, Theorem 1.1 / Lemma 3.4(a) from `exp(O(|V|^{1/4} (log |V|)^{3/2}))`
to quasipolynomial `|V|^{O_{β, Γ₀}(log |V|)}`). -/
theorem pcc_nongeometric_low_lambda_card_aut_bound
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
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
      Γ₀ * cfg.valency k * cfg.p domColor k k) :
    (∃ pins : List V,
      pins.length ≤ nonGeometricPinBound β Γ₀ (Fintype.card V) ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins)) ∧
    Nat.card (ConfigAut cfg.toEdgeConfig) ≤
      (Fintype.card V) ^ (nonGeometricPinBound β Γ₀ (Fintype.card V)) := by
  rcases pcc_nongeometric_low_lambda_splitting cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity
      hBalance hk hkSymm hNonGeom with ⟨pins, hlen, hDisc⟩
  refine ⟨⟨pins, hlen, hDisc⟩, ?_⟩
  have hVpos : 0 < Fintype.card V := Fintype.card_pos
  exact (card_configAut_le_pow_of_isDiscrete cfg.toEdgeConfig hDisc).trans
    (Nat.pow_le_pow_right hVpos hlen)

end TruthMines.NonGeometricConfigSplitting
