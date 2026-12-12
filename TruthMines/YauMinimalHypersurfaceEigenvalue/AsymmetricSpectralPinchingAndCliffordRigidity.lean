import TruthMines.YauMinimalHypersurfaceEigenvalue.MinimalSurfaceCoareaAndFirstEigenvalue

/-!
# Intrinsic Asymmetric Bochner-Weingarten Yau Pinching on General Embedded Minimal Hypersurfaces

Develops the Choi-Wang-free asymmetric Shifted Bochner-Codazzi and 3-vector Rayleigh-Weingarten
curvature-pinching framework directly on `S : EmbeddedMinimalSphereHypersurface m` (`m ≥ 2`) with
respect to the constructed coarea Riemannian surface measure `minimalSurfaceRiemannianIntegral S`
and true variational first eigenvalue `trueFirstEigenvalue S`, expanding Section 7 (Proposition 7.1)
of Ruihan Chen (`arXiv:2611.26893v2`, December 2026):

1. **Variationally optimal asymmetric penalty `asymmetricRWBound` & minimal-cone tightening**:
   - Proves closed-form variational optimality over the normal-field weight `b ∈ ℝ`, antitonicity in
     `λ > 0`, symmetric recovery `2 k²` at `km = kp = k`, and strict asymmetric gain
     `asymmetricRWBound m λ km kp < 2 * max(km², kp²)` whenever `km ≠ kp`.
   - Proves coordinate-free minimal-cone tightening (`minimal_shapeOperator_asymmetric_cone_tightening`
     and `minimal_shapeOperator_effective_bounds_tighten`): because `tr A_x = 0`, any valid signed
     principal-curvature bounds `[-km, kp]` (`0 ≤ km`, `0 ≤ kp`) at `x ∈ S.carrier` tighten
     unconditionally to `[-min km ((m - 1) * kp), min kp ((m - 1) * km)]` (`km = 0` or `kp = 0`
     forces `|A_x|_F² = 0`).
2. **Intrinsic Choi-Wang-free spectral pinching & pointwise multiplicity rigidity**:
   - Combines `intrinsic_shifted_bochner_codazzi_eigenvalue_inequality` (`∀ β ∈ ℝ`) with the
     3-vector Rayleigh-Weingarten master inequality directly on `minimalSurfaceRiemannianIntegral S`
     and `trueFirstEigenvalue S` (with zero Choi-Wang hypothesis) to establish
     `intrinsic_asymmetric_yau_pinching_and_rigidity` under `intrinsicSpectralExcludes m km kp`
     and explicit `C³` defining-function / eigenfunction attainment hypotheses.
   - Proves unconditionally across all `m ≥ 3` that `intrinsicSpectralExcludes m km kp` expands the
     sufficient principal-curvature pinching regime on `S` to cover both Simons' symmetric regime
     (`0 ≤ km ≤ 1`, `0 ≤ kp ≤ 1`) and the asymmetric minimal-cone family
     `km = √((2 m - 1) / 3)`, `kp = √(2 / m)` (`kp < km < (m - 1) kp`), where
     `2 * max(km², kp²) = (4 m - 2) / 3 > m` (beyond Chen Prop. 7.1) and `m km kp > m`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Closed-Form Asymmetric Rayleigh-Weingarten Penalty & Variational Optimality -/

/-- Closed-form minimum over `b ∈ ℝ` of the 3-vector Rayleigh-Bochner-Weingarten curvature penalty
`2 * max (km² + 2 * b * km) (kp² - 2 * b * kp) + b² * (1 + m * km * kp / lam)`. -/
noncomputable def asymmetricRWBound (m : ℕ) (lam km kp : ℝ) : ℝ :=
  let M : ℝ := 1 + ((m : ℝ) * km * kp) / lam
  let K : ℝ := max km kp
  let D : ℝ := |kp - km|
  if M * D ≤ 4 * K then
    2 * km * kp + (M / 4) * D ^ 2
  else
    2 * K ^ 2 * (1 - 2 / M)

/-- Attainment of `asymmetricRWBound m lam km kp` at an explicit normal-trial weight `b ∈ ℝ`. -/
theorem exists_weingarten_param_eq_asymmetricRWBound (m : ℕ) {lam km kp : ℝ}
    (hlam : 0 < lam) (hkm : 0 ≤ km) (hkp : 0 ≤ kp) :
    ∃ b : ℝ,
      2 * max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) +
        b ^ 2 * (1 + ((m : ℝ) * km * kp) / lam) =
      asymmetricRWBound m lam km kp := by
  set M : ℝ := 1 + ((m : ℝ) * km * kp) / lam
  have hM_ge_one : 1 ≤ M := by
    dsimp [M]
    have hnn : 0 ≤ ((m : ℝ) * km * kp) / lam := by positivity
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  unfold asymmetricRWBound
  change ∃ b : ℝ,
    2 * max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) + b ^ 2 * M =
      if M * |kp - km| ≤ 4 * max km kp then
        2 * km * kp + (M / 4) * |kp - km| ^ 2
      else
        2 * (max km kp) ^ 2 * (1 - 2 / M)
  rcases le_total km kp with hle | hge
  · have hK : max km kp = kp := max_eq_right hle
    have hD : |kp - km| = kp - km := abs_of_nonneg (sub_nonneg.mpr hle)
    rw [hK, hD]
    by_cases hcond : M * (kp - km) ≤ 4 * kp
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      refine ⟨(kp - km) / 2, ?_⟩
      have h1 : km ^ 2 + 2 * ((kp - km) / 2) * km = km * kp := by ring
      have h2 : kp ^ 2 - 2 * ((kp - km) / 2) * kp = km * kp := by ring
      rw [h1, h2, max_self]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      have hgt : 4 * kp < M * (kp - km) := lt_of_not_ge hcond
      refine ⟨(2 * kp) / M, ?_⟩
      have hle_br :
          km ^ 2 + 2 * ((2 * kp) / M) * km ≤ kp ^ 2 - 2 * ((2 * kp) / M) * kp := by
        have hdiff :
            (kp ^ 2 - 2 * ((2 * kp) / M) * kp) - (km ^ 2 + 2 * ((2 * kp) / M) * km) =
              ((kp + km) * (M * (kp - km) - 4 * kp)) / M := by
          field_simp [hM_ne]; ring
        have hpos_num : 0 ≤ ((kp + km) * (M * (kp - km) - 4 * kp)) / M :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hM_pos)
        linarith
      rw [max_eq_right hle_br]
      field_simp [hM_ne]; ring
  · have hK : max km kp = km := max_eq_left hge
    have hD : |kp - km| = km - kp := by
      rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hge)
    rw [hK, hD]
    by_cases hcond : M * (km - kp) ≤ 4 * km
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      refine ⟨-((km - kp) / 2), ?_⟩
      have h1 : km ^ 2 + 2 * (-((km - kp) / 2)) * km = km * kp := by ring
      have h2 : kp ^ 2 - 2 * (-((km - kp) / 2)) * kp = km * kp := by ring
      rw [h1, h2, max_self]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      have hgt : 4 * km < M * (km - kp) := lt_of_not_ge hcond
      refine ⟨-((2 * km) / M), ?_⟩
      have hle_br :
          kp ^ 2 - 2 * (-((2 * km) / M)) * kp ≤ km ^ 2 + 2 * (-((2 * km) / M)) * km := by
        have hdiff :
            (km ^ 2 + 2 * (-((2 * km) / M)) * km) - (kp ^ 2 - 2 * (-((2 * km) / M)) * kp) =
              ((km + kp) * (M * (km - kp) - 4 * km)) / M := by
          field_simp [hM_ne]; ring
        have hpos_num : 0 ≤ ((km + kp) * (M * (km - kp) - 4 * km)) / M :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hM_pos)
        linarith
      rw [max_eq_left hle_br]
      field_simp [hM_ne]; ring

/-- Universal balanced-weight upper bound on `asymmetricRWBound`. -/
theorem asymmetricRWBound_le_balanced (m : ℕ) {lam km kp : ℝ}
    (hlam : 0 < lam) (hkm : 0 ≤ km) (hkp : 0 ≤ kp) :
    asymmetricRWBound m lam km kp ≤
      2 * km * kp + ((1 + ((m : ℝ) * km * kp) / lam) / 4) * (kp - km) ^ 2 := by
  set M : ℝ := 1 + ((m : ℝ) * km * kp) / lam
  have hM_pos : 0 < M := by
    dsimp [M]
    have : 0 ≤ ((m : ℝ) * km * kp) / lam := by positivity
    linarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  unfold asymmetricRWBound
  change (if M * |kp - km| ≤ 4 * max km kp then
      2 * km * kp + (M / 4) * |kp - km| ^ 2
    else
      2 * (max km kp) ^ 2 * (1 - 2 / M)) ≤
    2 * km * kp + (M / 4) * (kp - km) ^ 2
  by_cases hcond : M * |kp - km| ≤ 4 * max km kp
  · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), sq_abs]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
    rcases le_total km kp with hle | hge
    · rw [max_eq_right hle]
      have hid :
          (2 * km * kp + (M / 4) * (kp - km) ^ 2) - 2 * kp ^ 2 * (1 - 2 / M) =
            M * ((kp - km) / 2 - (2 * kp) / M) ^ 2 := by
        field_simp [hM_ne]; ring
      have hnn : 0 ≤ M * ((kp - km) / 2 - (2 * kp) / M) ^ 2 := by positivity
      linarith
    · rw [max_eq_left hge]
      have hid :
          (2 * km * kp + (M / 4) * (kp - km) ^ 2) - 2 * km ^ 2 * (1 - 2 / M) =
            M * ((km - kp) / 2 - (2 * km) / M) ^ 2 := by
        field_simp [hM_ne]; ring
      have hnn : 0 ≤ M * ((km - kp) / 2 - (2 * km) / M) ^ 2 := by positivity
      linarith

/-- Variational optimality of `asymmetricRWBound`: for every `b ∈ ℝ`, `asymmetricRWBound` is a
lower bound on `2 * max(km² + 2 b km, kp² - 2 b kp) + b² * (1 + m km kp / lam)`. -/
theorem asymmetricRWBound_le_obj (m : ℕ) {lam km kp : ℝ}
    (hlam : 0 < lam) (hkm : 0 ≤ km) (hkp : 0 ≤ kp) (b : ℝ) :
    asymmetricRWBound m lam km kp ≤
      2 * max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) +
        b ^ 2 * (1 + ((m : ℝ) * km * kp) / lam) := by
  set M : ℝ := 1 + ((m : ℝ) * km * kp) / lam
  have hM_pos : 0 < M := by
    dsimp [M]
    have : 0 ≤ ((m : ℝ) * km * kp) / lam := by positivity
    linarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hbal := asymmetricRWBound_le_balanced m hlam hkm hkp
  change asymmetricRWBound m lam km kp ≤ 2 * km * kp + (M / 4) * (kp - km) ^ 2 at hbal
  rcases le_total km kp with hle | hge
  · rcases le_total ((kp - km) / 2) b with hb_hi | hb_lo
    · have hmax_ge : km ^ 2 + 2 * b * km ≤ max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) :=
        le_max_left _ _
      have hdiff :
          (2 * (km ^ 2 + 2 * b * km) + b ^ 2 * M) -
            (2 * km * kp + (M / 4) * (kp - km) ^ 2) =
          (b - (kp - km) / 2) * (4 * km + M * (b + (kp - km) / 2)) := by ring
      have h1 : 0 ≤ b - (kp - km) / 2 := by linarith
      have h2 : 0 ≤ b + (kp - km) / 2 := by linarith
      have h3 : 0 ≤ (b - (kp - km) / 2) * (4 * km + M * (b + (kp - km) / 2)) :=
        mul_nonneg h1 (add_nonneg (by positivity) (mul_nonneg (le_of_lt hM_pos) h2))
      linarith
    · have hmax_ge : kp ^ 2 - 2 * b * kp ≤ max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) :=
        le_max_right _ _
      unfold asymmetricRWBound
      change (if M * |kp - km| ≤ 4 * max km kp then
          2 * km * kp + (M / 4) * |kp - km| ^ 2
        else
          2 * (max km kp) ^ 2 * (1 - 2 / M)) ≤
        2 * max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) + b ^ 2 * M
      rw [max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      by_cases hcond : M * (kp - km) ≤ 4 * kp
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        have hdiff :
            (2 * (kp ^ 2 - 2 * b * kp) + b ^ 2 * M) -
              (2 * km * kp + (M / 4) * (kp - km) ^ 2) =
            ((kp - km) / 2 - b) * (4 * kp - M * ((kp - km) / 2 + b)) := by ring
        have hsum_le : M * ((kp - km) / 2 + b) ≤ M * (kp - km) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hM_pos)
        have hnn : 0 ≤ ((kp - km) / 2 - b) * (4 * kp - M * ((kp - km) / 2 + b)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
        have hdiff :
            (2 * (kp ^ 2 - 2 * b * kp) + b ^ 2 * M) - 2 * kp ^ 2 * (1 - 2 / M) =
              M * (b - (2 * kp) / M) ^ 2 := by
          field_simp [hM_ne]; ring
        have hnn : 0 ≤ M * (b - (2 * kp) / M) ^ 2 := by positivity
        linarith
  · rcases le_total b (-((km - kp) / 2)) with hb_lo | hb_hi
    · have hmax_ge : kp ^ 2 - 2 * b * kp ≤ max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) :=
        le_max_right _ _
      have hdiff :
          (2 * (kp ^ 2 - 2 * b * kp) + b ^ 2 * M) -
            (2 * km * kp + (M / 4) * (kp - km) ^ 2) =
          (-((km - kp) / 2) - b) * (4 * kp + M * (-b + (km - kp) / 2)) := by ring
      have h1 : 0 ≤ -((km - kp) / 2) - b := by linarith
      have h2 : 0 ≤ -b + (km - kp) / 2 := by linarith
      have h3 : 0 ≤ (-((km - kp) / 2) - b) * (4 * kp + M * (-b + (km - kp) / 2)) :=
        mul_nonneg h1 (add_nonneg (by positivity) (mul_nonneg (le_of_lt hM_pos) h2))
      linarith
    · have hmax_ge : km ^ 2 + 2 * b * km ≤ max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) :=
        le_max_left _ _
      unfold asymmetricRWBound
      change (if M * |kp - km| ≤ 4 * max km kp then
          2 * km * kp + (M / 4) * |kp - km| ^ 2
        else
          2 * (max km kp) ^ 2 * (1 - 2 / M)) ≤
        2 * max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) + b ^ 2 * M
      have hD : |kp - km| = km - kp := by
        rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hge)
      rw [max_eq_left hge, hD]
      by_cases hcond : M * (km - kp) ≤ 4 * km
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        have hdiff :
            (2 * (km ^ 2 + 2 * b * km) + b ^ 2 * M) -
              (2 * km * kp + (M / 4) * (km - kp) ^ 2) =
            (b + (km - kp) / 2) * (4 * km - M * ((km - kp) / 2 - b)) := by ring
        have hsum_le : M * ((km - kp) / 2 - b) ≤ M * (km - kp) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hM_pos)
        have hnn : 0 ≤ (b + (km - kp) / 2) * (4 * km - M * ((km - kp) / 2 - b)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
        have hdiff :
            (2 * (km ^ 2 + 2 * b * km) + b ^ 2 * M) - 2 * km ^ 2 * (1 - 2 / M) =
              M * (b + (2 * km) / M) ^ 2 := by
          field_simp [hM_ne]; ring
        have hnn : 0 ≤ M * (b + (2 * km) / M) ^ 2 := by positivity
        linarith

/-- Antitonicity of `asymmetricRWBound m lam km kp` with respect to `lam > 0`. -/
theorem asymmetricRWBound_anti_lam (m : ℕ) {lam₁ lam₂ km kp : ℝ}
    (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂) (hkm : 0 ≤ km) (hkp : 0 ≤ kp) :
    asymmetricRWBound m lam₂ km kp ≤ asymmetricRWBound m lam₁ km kp := by
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam₁ hle
  obtain ⟨b₁, hb₁⟩ := exists_weingarten_param_eq_asymmetricRWBound m hlam₁ hkm hkp
  have hlo := asymmetricRWBound_le_obj m hlam₂ hkm hkp b₁
  have hdiv_le : ((m : ℝ) * km * kp) / lam₂ ≤ ((m : ℝ) * km * kp) / lam₁ :=
    div_le_div_of_nonneg_left (by positivity) hlam₁ hle
  have hM_le :
      b₁ ^ 2 * (1 + ((m : ℝ) * km * kp) / lam₂) ≤
        b₁ ^ 2 * (1 + ((m : ℝ) * km * kp) / lam₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg b₁)
  linarith

/-- **Strict Domination of `asymmetricRWBound` Over Ruihan Chen (`arXiv:2611.26893v2`, Prop. 7.1)**:
1. Symmetric recovery: `asymmetricRWBound m lam k k = 2 * k²`.
2. Strict asymmetric gain: whenever `km ≠ kp` (`0 < lam`, `0 ≤ km`, `0 ≤ kp`),
   `asymmetricRWBound m lam km kp < 2 * max (km²) (kp²)`. -/
theorem asymmetricRWBound_strict_domination_over_chen (m : ℕ) :
    (∀ {lam k : ℝ}, 0 ≤ k → asymmetricRWBound m lam k k = 2 * k ^ 2) ∧
    (∀ {lam km kp : ℝ}, 0 < lam → 0 ≤ km → 0 ≤ kp → km ≠ kp →
      asymmetricRWBound m lam km kp < 2 * max (km ^ 2) (kp ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro lam k hk
    unfold asymmetricRWBound
    simp [sub_self, hk]; ring
  · intro lam km kp _hlam hkm hkp hne
    set M : ℝ := 1 + ((m : ℝ) * km * kp) / lam
    have hM_pos : 0 < M := by
      dsimp [M]
      have : 0 ≤ ((m : ℝ) * km * kp) / lam := by positivity
      linarith
    let K : ℝ := max km kp
    let D : ℝ := |kp - km|
    have hD_pos : 0 < D := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hK_pos : 0 < K := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_of_le_of_lt hkm (lt_of_lt_of_le hlt (le_max_right km kp))
      · exact lt_of_le_of_lt hkp (lt_of_lt_of_le hgt (le_max_left km kp))
    have hK_sq : K ^ 2 = max (km ^ 2) (kp ^ 2) := by
      rcases le_total km kp with hle | hge
      · have hsq : km ^ 2 ≤ kp ^ 2 := by nlinarith
        dsimp [K]; rw [max_eq_right hle, max_eq_right hsq]
      · have hsq : kp ^ 2 ≤ km ^ 2 := by nlinarith
        dsimp [K]; rw [max_eq_left hge, max_eq_left hsq]
    rw [← hK_sq]
    unfold asymmetricRWBound
    change (if M * D ≤ 4 * K then 2 * km * kp + (M / 4) * D ^ 2 else 2 * K ^ 2 * (1 - 2 / M)) <
      2 * K ^ 2
    by_cases hcond : M * D ≤ 4 * K
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      have hprod_id : K ^ 2 - km * kp = K * D := by
        dsimp [K, D]
        rcases le_total km kp with hle | hge
        · rw [max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
        · rw [max_eq_left hge, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]; ring
      have hgap :
          2 * K ^ 2 - (2 * km * kp + (M / 4) * D ^ 2) = (D / 4) * (8 * K - M * D) := by
        linarith [hprod_id]
      have hpos : 0 < (D / 4) * (8 * K - M * D) :=
        mul_pos (div_pos hD_pos (by norm_num)) (by linarith)
      linarith
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      have hpos : 0 < (4 * K ^ 2) / M :=
        div_pos (mul_pos (by norm_num) (pow_pos hK_pos 2)) hM_pos
      have hid : 2 * K ^ 2 - 2 * K ^ 2 * (1 - 2 / M) = (4 * K ^ 2) / M := by
        field_simp [ne_of_gt hM_pos]; ring
      linarith

/-- **Coordinate-Free Minimal-Cone Tightening on `EmbeddedMinimalSphereHypersurface m`**:
Because `tr A_x = 0` on a minimal hypersurface `Σ^m`, any valid principal-curvature bound on one
side automatically implies a complementary bound on the other side (so any valid pair `[-km, kp]`
tightens unconditionally to `[-min km ((m - 1) * kp), min kp ((m - 1) * km)]`):
1. Any upper bound `⟨w, A_x w⟩ ≤ kp ‖P_x w‖²` (`0 ≤ kp`) implies
   `-((m - 1) kp) ‖P_x u‖² ≤ ⟨u, A_x u⟩` for all `u`, and `kp = 0` implies `|A_x|_F² = 0`.
2. Any lower bound `-km ‖P_x w‖² ≤ ⟨w, A_x w⟩` (`0 ≤ km`) implies
   `⟨u, A_x u⟩ ≤ ((m - 1) km) ‖P_x u‖²` for all `u`, and `km = 0` implies `|A_x|_F² = 0`. -/
theorem minimal_shapeOperator_asymmetric_cone_tightening {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0) :
    (∀ {kp : ℝ}, 0 ≤ kp →
      (∀ w : Fin (m + 2) → ℝ,
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * shapeOperatorEntry S.Phi x a b * w b) ≤
          kp * vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * w b)) →
      (∀ u : Fin (m + 2) → ℝ,
        -(((m : ℝ) - 1) * kp) *
            vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * u b) ≤
          ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * shapeOperatorEntry S.Phi x a b * u b) ∧
      (kp = 0 → shapeOperatorFrobSq S.Phi x = 0)) ∧
    (∀ {km : ℝ}, 0 ≤ km →
      (∀ w : Fin (m + 2) → ℝ,
        -km * vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * w b) ≤
          ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * shapeOperatorEntry S.Phi x a b * w b) →
      (∀ u : Fin (m + 2) → ℝ,
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * shapeOperatorEntry S.Phi x a b * u b) ≤
          (((m : ℝ) - 1) * km) *
            vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * u b)) ∧
      (km = 0 → shapeOperatorFrobSq S.Phi x = 0)) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast S.hDim
  have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
  let P := tangentialProjectorEntry S.Phi x
  let A := shapeOperatorEntry S.Phi x
  obtain ⟨hPsym, _, _, hPidem, hPtr⟩ :
      (∀ i j : Fin (m + 2), P i j = P j i) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
      (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * sphereUnitNormalVec S.Phi x j = 0) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
      (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
    tangentialProjector_basic_props S.Phi hx1 hreg
  obtain ⟨hAsym, hPA, hAP, hAtr⟩ :
      (∀ i j : Fin (m + 2), A i j = A j i) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * A k j = A i j) ∧
      (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), A i k * P k j = A i j) ∧
      (∑ i : Fin (m + 2), A i i) = 0 :=
    shapeOperator_basic_props S hx1 hx0
  -- Shared rank-(m - 1) orthogonal-complement trace identity for any `u`:
  have hcomp_id :
      ∀ u : Fin (m + 2) → ℝ,
        let v : Fin (m + 2) → ℝ := fun a => ∑ b : Fin (m + 2), P a b * u b
        let R : ℝ := vecNormSq v
        0 < R →
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * A a b * u b =
          ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b) ∧
        (∑ k : Fin (m + 2),
          ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
            (P a k - (v k / R) * v a) * A a b * (P b k - (v k / R) * v b)) =
          -(1 / R) * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b) ∧
        (∑ k : Fin (m + 2),
          vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * (P b k - (v k / R) * v b))) =
          (m : ℝ) - 1 := by
    intro u v R hR_pos
    have hR_ne : R ≠ 0 := ne_of_gt hR_pos
    have hPv : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), P a b * v b) = v a := by
      intro a
      dsimp [v]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have : (∑ b : Fin (m + 2), P a b * (P b c * u c)) =
          (∑ b : Fin (m + 2), P a b * P b c) * u c := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun b _ => by ring)
      rw [this, hPidem a c]
    have huAv :
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * A a b * u b) =
          ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b := by
      have hright : ∀ a : Fin (m + 2),
          (∑ b : Fin (m + 2), u a * A a b * u b) = ∑ j : Fin (m + 2), u a * A a j * v j := by
        intro a
        have hb : ∀ b : Fin (m + 2),
            u a * A a b * u b = ∑ j : Fin (m + 2), (u a * A a j) * (P j b * u b) := by
          intro b
          rw [← hAP a b, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        simp_rw [hb]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.mul_sum]
      simp_rw [hright]
      rw [Finset.sum_comm]
      have hleft : ∀ j : Fin (m + 2),
          (∑ a : Fin (m + 2), u a * A a j * v j) = ∑ i : Fin (m + 2), v i * A i j * v j := by
        intro j
        have ha : ∀ a : Fin (m + 2),
            u a * A a j * v j = ∑ i : Fin (m + 2), (P i a * u a) * (A i j * v j) := by
          intro a
          have h1 : A a j = ∑ i : Fin (m + 2), P a i * A i j := (hPA a j).symm
          have h2 : u a * (∑ i : Fin (m + 2), P a i * A i j) =
              ∑ i : Fin (m + 2), u a * (P a i * A i j) := Finset.mul_sum _ _ _
          calc
            u a * A a j * v j = (u a * (∑ i : Fin (m + 2), P a i * A i j)) * v j := by rw [h1]
            _ = (∑ i : Fin (m + 2), u a * (P a i * A i j)) * v j := by rw [h2]
            _ = ∑ i : Fin (m + 2), u a * (P a i * A i j) * v j := Finset.sum_mul _ _ _
            _ = ∑ i : Fin (m + 2), (P i a * u a) * (A i j * v j) :=
                  Finset.sum_congr rfl (fun i _ => by rw [hPsym a i]; ring)
        simp_rw [ha]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_mul]
        change v i * (A i j * v j) = v i * A i j * v j
        ring
      simp_rw [hleft]
      rw [Finset.sum_comm]
    refine ⟨?_, ?_, ?_⟩
    · exact huAv
    · -- Trace of Q A Q:
      have hterm :
          ∀ k : Fin (m + 2),
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
              (P a k - (v k / R) * v a) * A a b * (P b k - (v k / R) * v b)) =
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P a k * A a b * P b k) -
              (v k / R) * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P a k * A a b * v b) -
              (v k / R) * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * P b k) +
              (v k / R) ^ 2 * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b) := by
        intro k
        have hpt : ∀ a b : Fin (m + 2),
            (P a k - (v k / R) * v a) * A a b * (P b k - (v k / R) * v b) =
              P a k * A a b * P b k - (v k / R) * (P a k * A a b * v b) -
                (v k / R) * (v a * A a b * P b k) + (v k / R) ^ 2 * (v a * A a b * v b) := by
          intro a b; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hS1 :
          (∑ k : Fin (m + 2), ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P a k * A a b * P b k) = 0 := by
        rw [Finset.sum_comm]
        have ha : ∀ a : Fin (m + 2),
            (∑ k : Fin (m + 2), ∑ b : Fin (m + 2), P a k * A a b * P b k) = A a a := by
          intro a
          rw [Finset.sum_comm]
          have hb : ∀ b : Fin (m + 2),
              (∑ k : Fin (m + 2), P a k * A a b * P b k) = A a b * P b a := by
            intro b
            have : ∀ k : Fin (m + 2), P a k * A a b * P b k = A a b * (P b k * P k a) := by
              intro k; rw [hPsym a k]; ring
            simp_rw [this, ← Finset.mul_sum, hPidem b a]
          simp_rw [hb]
          exact hAP a a
        simp_rw [ha]
        exact hAtr
      have hS2 :
          (∑ k : Fin (m + 2), (v k / R) *
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P a k * A a b * v b)) =
          (1 / R) * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have ha : ∀ a : Fin (m + 2),
            (∑ k : Fin (m + 2), ∑ b : Fin (m + 2), (v k / R) * (P a k * A a b * v b)) =
              (1 / R) * (∑ b : Fin (m + 2), v a * A a b * v b) := by
          intro a
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          have : ∀ k : Fin (m + 2),
              (v k / R) * (P a k * A a b * v b) = ((1 / R) * A a b * v b) * (P a k * v k) := by
            intro k; ring
          simp_rw [this, ← Finset.mul_sum, hPv a]; ring
        simp_rw [ha, ← Finset.mul_sum]
      have hS3 :
          (∑ k : Fin (m + 2), (v k / R) *
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * P b k)) =
          (1 / R) * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b) := by
        have hsym_k : ∀ k : Fin (m + 2),
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * P b k) =
              ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), P a k * A a b * v b := by
          intro k
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
          rw [hAsym a b]; ring
        simp_rw [hsym_k]
        exact hS2
      have hS4 :
          (∑ k : Fin (m + 2), (v k / R) ^ 2 *
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b)) =
          (1 / R) * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b) := by
        rw [← Finset.sum_mul]
        have hsum_vk : (∑ k : Fin (m + 2), (v k / R) ^ 2) = 1 / R := by
          have : ∀ k : Fin (m + 2), (v k / R) ^ 2 = (1 / R ^ 2) * (v k) ^ 2 := by
            intro k; ring
          simp_rw [this, ← Finset.mul_sum]
          change (1 / R ^ 2) * R = 1 / R
          field_simp [hR_ne]
        rw [hsum_vk]
      rw [hS1, hS2, hS3, hS4]; ring
    · -- Sum of norms squared of P q_k:
      have hPq : ∀ (k a : Fin (m + 2)),
          (∑ b : Fin (m + 2), P a b * (P b k - (v k / R) * v b)) = P a k - (v k / R) * v a := by
        intro k a
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h2 : (∑ b : Fin (m + 2), P a b * ((v k / R) * v b)) = (v k / R) * v a := by
          have : ∀ b : Fin (m + 2), P a b * ((v k / R) * v b) = (v k / R) * (P a b * v b) := by
            intro b; ring
          simp_rw [this, ← Finset.mul_sum, hPv a]
        rw [hPidem a k, h2]
      have hnorm_k : ∀ k : Fin (m + 2),
          vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * (P b k - (v k / R) * v b)) =
            P k k - (v k) ^ 2 / R := by
        intro k
        unfold vecNormSq
        simp_rw [hPq k]
        have hsq : ∀ a : Fin (m + 2),
            (P a k - (v k / R) * v a) ^ 2 =
              P k a * P a k - 2 * (v k / R) * (P k a * v a) + (v k / R) ^ 2 * (v a) ^ 2 := by
          intro a; rw [hPsym a k]; ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hvnorm : (∑ a : Fin (m + 2), (v a) ^ 2) = R := rfl
        rw [hPidem k k, hPv k, hvnorm]
        field_simp [hR_ne]; ring
      simp_rw [hnorm_k, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      have hvnorm : (∑ k : Fin (m + 2), (v k) ^ 2) = R := rfl
      rw [hPtr, hvnorm, mul_inv_cancel₀ hR_ne]
  -- Helper when `R = vecNormSq (P u) = 0`:
  have hzero_case :
      ∀ u : Fin (m + 2) → ℝ,
        vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) = 0 →
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * A a b * u b) = 0 := by
    intro u hR0
    let v : Fin (m + 2) → ℝ := fun a => ∑ b : Fin (m + 2), P a b * u b
    have hva0 : ∀ a : Fin (m + 2), v a = 0 := by
      intro a
      have hle : (v a) ^ 2 ≤ vecNormSq v :=
        Finset.single_le_sum (fun b _ => sq_nonneg (v b)) (Finset.mem_univ a)
      have hsq0 : (v a) ^ 2 ≤ 0 := by dsimp [v] at hle; linarith [hR0]
      nlinarith [sq_nonneg (v a)]
    have hAu0 : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), A a b * u b) = 0 := by
      intro a
      have h1 : ∀ b : Fin (m + 2), A a b * u b = (∑ c : Fin (m + 2), A a c * P c b) * u b :=
        fun b => by rw [hAP a b]
      simp_rw [h1, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h2 : ∀ c : Fin (m + 2), (∑ b : Fin (m + 2), A a c * P c b * u b) = A a c * v c := by
        intro c
        dsimp [v]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)
      simp_rw [h2, hva0, mul_zero, Finset.sum_const_zero]
    have hsum : ∀ a : Fin (m + 2), (∑ b : Fin (m + 2), u a * A a b * u b) =
        u a * (∑ b : Fin (m + 2), A a b * u b) := by
      intro a
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    simp_rw [hsum, hAu0, mul_zero, Finset.sum_const_zero]
  refine ⟨?_, ?_⟩
  · intro kp hkp hHigh
    have hLow_derived :
        ∀ u : Fin (m + 2) → ℝ,
          -(((m : ℝ) - 1) * kp) *
              vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) ≤
            ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * A a b * u b := by
      intro u
      let v : Fin (m + 2) → ℝ := fun a => ∑ b : Fin (m + 2), P a b * u b
      rcases eq_or_lt_of_le (vecNormSq_nonneg v) with h0 | hpos
      · rw [← h0, mul_zero, hzero_case u h0.symm]
      · obtain ⟨huAv, htrQ, hnormQ⟩ := hcomp_id u hpos
        have hsum_le :
            (∑ k : Fin (m + 2),
              ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
                (P a k - (v k / vecNormSq v) * v a) * A a b *
                  (P b k - (v k / vecNormSq v) * v b)) ≤
            kp * (∑ k : Fin (m + 2),
              vecNormSq (fun a => ∑ b : Fin (m + 2),
                P a b * (P b k - (v k / vecNormSq v) * v b))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun k _ => hHigh (fun a => P a k - (v k / vecNormSq v) * v a))
        rw [htrQ, hnormQ] at hsum_le
        have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hpos)
        have hsimp :
            (-(1 / vecNormSq v) * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b)) *
              vecNormSq v =
            -(∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b) := by
          field_simp [ne_of_gt hpos]
        rw [hsimp, ← huAv] at hmul
        linarith
    refine ⟨hLow_derived, fun hkp0 => ?_⟩
    subst hkp0
    have hLow0 : ∀ w : Fin (m + 2) → ℝ,
        -(0 : ℝ) * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * w b) ≤
          ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * A a b * w b := by
      intro w
      simpa using hLow_derived w
    have hfrob_le :=
      (asymmetric_shapeOperator_frob_and_quadratic_bounds S hx1 hx0
        (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : (0 : ℝ) ≤ 0) hLow0 hHigh).1
    have hfrob_nn : 0 ≤ shapeOperatorFrobSq S.Phi x := matFrobSq_nonneg _
    linarith
  · intro km hkm hLow
    have hHigh_derived :
        ∀ u : Fin (m + 2) → ℝ,
          (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * A a b * u b) ≤
            (((m : ℝ) - 1) * km) *
              vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * u b) := by
      intro u
      let v : Fin (m + 2) → ℝ := fun a => ∑ b : Fin (m + 2), P a b * u b
      rcases eq_or_lt_of_le (vecNormSq_nonneg v) with h0 | hpos
      · rw [← h0, mul_zero, hzero_case u h0.symm]
      · obtain ⟨huAv, htrQ, hnormQ⟩ := hcomp_id u hpos
        have hsum_ge :
            -km * (∑ k : Fin (m + 2),
              vecNormSq (fun a => ∑ b : Fin (m + 2),
                P a b * (P b k - (v k / vecNormSq v) * v b))) ≤
            (∑ k : Fin (m + 2),
              ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
                (P a k - (v k / vecNormSq v) * v a) * A a b *
                  (P b k - (v k / vecNormSq v) * v b)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun k _ => hLow (fun a => P a k - (v k / vecNormSq v) * v a))
        rw [htrQ, hnormQ] at hsum_ge
        have hmul := mul_le_mul_of_nonneg_right hsum_ge (le_of_lt hpos)
        have hsimp :
            (-(1 / vecNormSq v) * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b)) *
              vecNormSq v =
            -(∑ a : Fin (m + 2), ∑ b : Fin (m + 2), v a * A a b * v b) := by
          field_simp [ne_of_gt hpos]
        rw [hsimp, ← huAv] at hmul
        linarith
    refine ⟨hHigh_derived, fun hkm0 => ?_⟩
    subst hkm0
    have hHigh0 : ∀ w : Fin (m + 2) → ℝ,
        (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * A a b * w b) ≤
          (0 : ℝ) * vecNormSq (fun a => ∑ b : Fin (m + 2), P a b * w b) := by
      intro w
      simpa using hHigh_derived w
    have hfrob_le :=
      (asymmetric_shapeOperator_frob_and_quadratic_bounds S hx1 hx0
        (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : (0 : ℝ) ≤ 0) hLow hHigh0).1
    have hfrob_nn : 0 ≤ shapeOperatorFrobSq S.Phi x := matFrobSq_nonneg _
    linarith

/-! ## Section 2: Unconditional Pointwise 3-Vector Rayleigh-Bochner-Weingarten Divergence Bound -/

/-- Ambient partial-derivative matrix `DV_{i j}(y)` of the 3-vector trial field
`V_i(y) = g_i(y) - a (f(y) y_i) - b (f(y) ν_i(y))` (and of `U_i(y) = V_i(y) + b c_{ν, i}`). -/
noncomputable def ambientTrialThreeVecDeriv {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2)) (a b : ℝ)
    (y : Fin (m + 2) → ℝ) (i j : Fin (m + 2)) : ℝ :=
  ambientGradJacobian Phi f y i j - a * ambientFXDeriv f y i j - b * ambientFNuDeriv Phi f y i j

/-- **Unconditional Pointwise Asymmetric 3-Vector Rayleigh-Bochner-Weingarten Divergence Bound**:
Directly on any `S : EmbeddedMinimalSphereHypersurface m` (`Phi3.toTwiceDiffAmbientFunction = S.Phi`)
and any `C³` eigenfunction `f3` (`f = f3.toTwiceDiffAmbientFunction`, `Δ_Σ f + λ f = 0` on
`S.carrier`, `0 < λ`) under asymmetric signed principal-curvature bounds `[-km, kp]` on `S.carrier`
(`0 ≤ km`, `0 ≤ kp`), for every `lamOne : ℝ` with `lamOne ≤ m`, and for `a = -2 λ / (m + λ - lamOne)`
and ANY weight `b ∈ ℝ`, there exists an explicit `C¹` tangential vector field `W` with ambient
Jacobian `DW` on `regularOpenSet S.Phi` (`P_x W(x) = W(x)` on `S.carrier`) such that at EVERY
point `x ∈ S.carrier`:
`(‖D^Σ V(x)‖_F² - lamOne * (‖g(x)‖² + a² f(x)²)) - div_Σ W(x) ≤`
`λ * ((2 * max(km² + 2 b km, kp² - 2 b kp) + b² * (1 + m km kp / λ)) -`
`(m - 2 + lamOne - λ + 4 λ / (m + λ - lamOne))) * f(x)²`
(and at the optimal `b` from `exists_weingarten_param_eq_asymmetricRWBound`, the penalty factor
equals `asymmetricRWBound m λ km kp`). -/
theorem pointwise_asymmetric_rayleigh_weingarten_divergence_bound {m : ℕ}
    (Phi3 f3 : ThriceDiffAmbientFunction (m + 2))
    (S : EmbeddedMinimalSphereHypersurface m)
    (hPhi3 : Phi3.toTwiceDiffAmbientFunction = S.Phi)
    {lam lamOne km kp : ℝ}
    (hlam : 0 < lam) (hlamOne_le : lamOne ≤ (m : ℝ))
    (hkm : 0 ≤ km) (hkp : 0 ≤ kp)
    (hEigen : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami S.Phi f3.toTwiceDiffAmbientFunction x +
        lam * f3.toTwiceDiffAmbientFunction.val x = 0)
    (hCurvLow : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        -km * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * u j) ≤
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry S.Phi x i j * u j)
    (hCurvHigh : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry S.Phi x i j * u j) ≤
        kp * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * u j))
    (b : ℝ) :
    let f := f3.toTwiceDiffAmbientFunction
    let a : ℝ := -(2 * lam) / ((m : ℝ) + lam - lamOne)
    ∃ (W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
      (DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ),
      (∀ i : Fin (m + 2),
        HasContPartialsOn (regularOpenSet S.Phi) (fun y => W y i) (fun y j => DW y i j)) ∧
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
        (∀ i : Fin (m + 2),
          (∑ j : Fin (m + 2), tangentialProjectorEntry S.Phi x i j * W x j) = W x i) ∧
        (matFrobSq (tangentialJacobianEntry S.Phi (ambientTrialThreeVecDeriv S.Phi f a b) x) -
          lamOne * (vecNormSq (tangentialGradVec S.Phi f x) + a ^ 2 * (f.val x) ^ 2)) -
          tangentialDivExpr S.Phi DW x ≤
        lam *
          ((2 * max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) +
              b ^ 2 * (1 + ((m : ℝ) * km * kp) / lam)) -
            (((m : ℝ) - 2) + lamOne - lam +
              (4 * lam) / ((m : ℝ) + lam - lamOne))) *
          (f.val x) ^ 2) := by
  intro f a
  have hden_pos : 0 < (m : ℝ) + lam - lamOne := by linarith
  have hden_ne : (m : ℝ) + lam - lamOne ≠ 0 := ne_of_gt hden_pos
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  obtain ⟨DZ, hDZ_p, hDZ_id⟩ := pointwise_bochner_divergence_identity Phi3 f3 S hPhi3
  obtain ⟨DV₁, hDV₁_p, hDV₁_id⟩ := pointwise_codazzi_divergence_identity Phi3 S hPhi3 f
  obtain ⟨DG, hDG_p, hDG_id⟩ := pointwise_green_divergence_identity S f f
  let Bq : ℝ := max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp)
  let cG : ℝ := -((m : ℝ) - 2) - lamOne + a ^ 2 + b ^ 2 + 2 * a + 2 * Bq
  let W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ :=
    fun y i =>
      ambientBochnerField S.Phi f y i +
        (2 * b) * (f.val y * ∑ c : Fin (m + 2),
          shapeOperatorEntry S.Phi y i c * tangentialGradVec S.Phi f y c) +
        cG * (f.val y * tangentialGradVec S.Phi f y i)
  let DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
    fun y i j =>
      DZ y i j + (2 * b) * DV₁ y i j + cG * DG y i j
  let U := regularOpenSet S.Phi
  refine ⟨W, DW, ?_, ?_⟩
  · intro i
    have hc1 :
        HasContPartialsOn U
          (fun y => (2 * b) * (f.val y * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi y i c * tangentialGradVec S.Phi f y c))
          (fun y j => 0 * (f.val y * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi y i c * tangentialGradVec S.Phi f y c) +
            (2 * b) * DV₁ y i j) := by
      obtain ⟨_, ⟨dA, hdA0⟩, _⟩ := thriceDiff_normal_shape_meanCurv_hasContPartialsOn Phi3
      rw [hPhi3] at hdA0
      have hV1_c : ContinuousOn
          (fun y => f.val y * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi y i c * tangentialGradVec S.Phi f y c) U :=
        f.continuous_val.continuousOn.mul
          (continuousOn_finsetSum Finset.univ (fun c _ =>
            (hdA0 i c).1.mul (tangentialGradVec_hasContPartialsOn S.Phi f c).1))
      exact (HasContPartialsOn.const U (2 * b)).mul continuousOn_const hV1_c (hDV₁_p i)
    have hc1' :
        HasContPartialsOn U
          (fun y => (2 * b) * (f.val y * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi y i c * tangentialGradVec S.Phi f y c))
          (fun y j => (2 * b) * DV₁ y i j) := by
      refine ⟨fun j => by simpa [zero_mul, zero_add] using hc1.grad_contOn j, ?_⟩
      intro y hy u
      simpa [zero_mul, zero_add] using hc1.hasDerivAt_line y hy u
    have hfg_c : ContinuousOn (fun y => f.val y * tangentialGradVec S.Phi f y i) U :=
      f.continuous_val.continuousOn.mul (tangentialGradVec_hasContPartialsOn S.Phi f i).1
    have hc2 := (HasContPartialsOn.const U cG).mul continuousOn_const hfg_c (hDG_p i)
    have hc2' :
        HasContPartialsOn U
          (fun y => cG * (f.val y * tangentialGradVec S.Phi f y i))
          (fun y j => cG * DG y i j) := by
      refine ⟨fun j => by simpa [zero_mul, zero_add] using hc2.grad_contOn j, ?_⟩
      intro y hy u
      simpa [zero_mul, zero_add] using hc2.hasDerivAt_line y hy u
    exact ((hDZ_p i).add hc1').add hc2'
  · intro x hx1 hx0
    have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
    let P := tangentialProjectorEntry S.Phi x
    let g := tangentialGradVec S.Phi f x
    obtain ⟨hPsym, _, _, hPidem, _⟩ :
        (∀ i j : Fin (m + 2), P i j = P j i) ∧
        (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * x j = 0) ∧
        (∀ i : Fin (m + 2), ∑ j : Fin (m + 2), P i j * sphereUnitNormalVec S.Phi x j = 0) ∧
        (∀ i j : Fin (m + 2), ∑ k : Fin (m + 2), P i k * P k j = P i j) ∧
        (∑ i : Fin (m + 2), P i i) = (m : ℝ) :=
      tangentialProjector_basic_props S.Phi hx1 hreg
    obtain ⟨htanZ, hdivZ⟩ := hDZ_id x hx1 hx0
    obtain ⟨htanV1, _, hcodV1⟩ := hDV₁_id x hx1 hx0
    obtain ⟨htanG, hdivG⟩ := hDG_id x hx1 hx0
    refine ⟨?_, ?_⟩
    · intro i
      dsimp [W]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 := htanZ i
      have h2 :
          (∑ j : Fin (m + 2),
            P i j * ((2 * b) * (f.val x * ∑ c : Fin (m + 2),
              shapeOperatorEntry S.Phi x j c * g c))) =
          (2 * b) * (f.val x * ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi x i c * g c) := by
        have hp : ∀ j : Fin (m + 2),
            P i j * ((2 * b) * (f.val x * ∑ c : Fin (m + 2),
              shapeOperatorEntry S.Phi x j c * g c)) =
            (2 * b) * (P i j * (f.val x * ∑ c : Fin (m + 2),
              shapeOperatorEntry S.Phi x j c * g c)) := fun _ => by ring
        rw [Finset.sum_congr rfl (fun j _ => hp j), ← Finset.mul_sum, htanV1 i]
      have h3 :
          (∑ j : Fin (m + 2), P i j * (cG * (f.val x * g j))) =
            cG * (f.val x * g i) := by
        have hp : ∀ j : Fin (m + 2),
            P i j * (cG * (f.val x * g j)) = cG * (P i j * (f.val x * g j)) :=
          fun _ => by ring
        rw [Finset.sum_congr rfl (fun j _ => hp j), ← Finset.mul_sum, htanG i]
      change (∑ j, P i j * ambientBochnerField S.Phi f x j) +
          (∑ j, P i j * ((2 * b) * (f.val x * ∑ c, shapeOperatorEntry S.Phi x j c * g c))) +
          (∑ j, P i j * (cG * (f.val x * g j))) = _
      rw [h1, h2, h3]
    · -- Pointwise Rayleigh-Bochner-Weingarten expansion:
      let Dg := tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x
      let DfX := tangentialJacobianEntry S.Phi (ambientFXDeriv f) x
      let Dfnu := tangentialJacobianEntry S.Phi (ambientFNuDeriv S.Phi f) x
      let DVx := tangentialJacobianEntry S.Phi (ambientTrialThreeVecDeriv S.Phi f a b) x
      have hDVx_eq : ∀ i j : Fin (m + 2), DVx i j = Dg i j - a * DfX i j - b * Dfnu i j := by
        intro i j
        dsimp [DVx, Dg, DfX, Dfnu]
        unfold tangentialJacobianEntry ambientTrialThreeVecDeriv
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have hDVx_frob :
          matFrobSq DVx =
            matFrobSq Dg + a ^ 2 * matFrobSq DfX + b ^ 2 * matFrobSq Dfnu -
              2 * a * matDot Dg DfX - 2 * b * matDot Dg Dfnu +
              2 * a * b * matDot DfX Dfnu := by
        unfold matFrobSq matDot
        simp_rw [hDVx_eq]
        have hp : ∀ i j : Fin (m + 2),
            (Dg i j - a * DfX i j - b * Dfnu i j) ^ 2 =
              (Dg i j) ^ 2 + a ^ 2 * (DfX i j) ^ 2 + b ^ 2 * (Dfnu i j) ^ 2 -
                (2 * a) * (Dg i j * DfX i j) - (2 * b) * (Dg i j * Dfnu i j) +
                (2 * a * b) * (DfX i j * Dfnu i j) := fun _ _ => by ring
        simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have htrial := pointwise_trial_field_jacobian_identities S f hx1 hx0
      have hDfX_frob : matFrobSq DfX = vecNormSq g + (m : ℝ) * (f.val x) ^ 2 := htrial.2.1
      have hDfnu_frob : matFrobSq Dfnu = vecNormSq g + shapeOperatorFrobSq S.Phi x * (f.val x) ^ 2 :=
        htrial.2.2.2.1
      have hDfX_Dfnu : matDot DfX Dfnu = 0 := htrial.2.2.2.2.1
      have hDg_DfX : matDot Dg DfX = f.val x * minimalSurfaceLaplaceBeltrami S.Phi f x - vecNormSq g :=
        htrial.2.2.2.2.2.2.2.2.2.1
      have hLap : minimalSurfaceLaplaceBeltrami S.Phi f x = -lam * f.val x := by
        linarith [hEigen x hx1 hx0]
      have hdivW :
          tangentialDivExpr S.Phi DW x =
            tangentialDivExpr S.Phi DZ x +
              (2 * b) * tangentialDivExpr S.Phi DV₁ x +
              cG * tangentialDivExpr S.Phi DG x := by
        unfold tangentialDivExpr
        dsimp [DW]
        have hp : ∀ i j : Fin (m + 2),
            tangentialProjectorEntry S.Phi x i j * (DZ x i j + (2 * b) * DV₁ x i j + cG * DG x i j) =
              tangentialProjectorEntry S.Phi x i j * DZ x i j +
                (2 * b) * (tangentialProjectorEntry S.Phi x i j * DV₁ x i j) +
                cG * (tangentialProjectorEntry S.Phi x i j * DG x i j) :=
          fun _ _ => by ring
        simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
      -- Curvature polarization bounds at x:
      obtain ⟨hAfrob_le, hAquad_le⟩ :=
        asymmetric_shapeOperator_frob_and_quadratic_bounds S hx1 hx0 hkm hkp
          (hCurvLow x hx1 hx0) (hCurvHigh x hx1 hx0)
      have hPg : ∀ i : Fin (m + 2), (∑ j : Fin (m + 2), P i j * g j) = g i := by
        intro i
        dsimp [g]; unfold tangentialGradVec
        have h1 :
            (∑ j : Fin (m + 2), P i j * ∑ c : Fin (m + 2), P j c * f.grad x c) =
              ∑ c : Fin (m + 2), (∑ j : Fin (m + 2), P i j * P j c) * f.grad x c := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1]; refine Finset.sum_congr rfl (fun c _ => by rw [hPidem i c])
      have hPg_norm :
          vecNormSq (fun i => ∑ j : Fin (m + 2), P i j * g j) = vecNormSq g := by
        unfold vecNormSq
        refine Finset.sum_congr rfl (fun i _ => by dsimp only; rw [hPg i])
      have hAq_g := hAquad_le b g
      change vecNormSq (fun i => ∑ c, shapeOperatorEntry S.Phi x i c * g c) -
          2 * b * (∑ i, ∑ c, g i * shapeOperatorEntry S.Phi x i c * g c) ≤
        Bq * vecNormSq (fun i => ∑ j, P i j * g j) at hAq_g
      rw [hPg_norm] at hAq_g
      have hb2_Afrob :
          b ^ 2 * (shapeOperatorFrobSq S.Phi x * (f.val x) ^ 2) ≤
            b ^ 2 * (((m : ℝ) * km * kp) * (f.val x) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hAfrob_le (sq_nonneg (f.val x)))
          (sq_nonneg b)
      have hgg : (∑ i : Fin (m + 2), g i * g i) = vecNormSq g :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have hDg_DfX' : matDot Dg DfX = -lam * (f.val x) ^ 2 - vecNormSq g := by
        rw [hDg_DfX, hLap]; ring
      have hdivG' : tangentialDivExpr S.Phi DG x = vecNormSq g - lam * (f.val x) ^ 2 := by
        have h0 : tangentialDivExpr S.Phi DG x =
            (∑ i, g i * g i) + f.val x * minimalSurfaceLaplaceBeltrami S.Phi f x := hdivG
        rw [h0, hgg, hLap]; ring
      have hdivZ' :
          tangentialDivExpr S.Phi DZ x =
            matFrobSq Dg + ((m : ℝ) - 2) * vecNormSq g -
              2 * vecNormSq (fun i => ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi x i c * g c) -
              lam ^ 2 * (f.val x) ^ 2 := by
        have h0 :
            tangentialDivExpr S.Phi DZ x =
              matFrobSq Dg + ((m : ℝ) - 2) * vecNormSq g -
                2 * vecNormSq (fun i => ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi x i c * g c) -
                (minimalSurfaceLaplaceBeltrami S.Phi f x) ^ 2 := hdivZ
        rw [h0, hLap]; ring
      have hDgnu_eq :
          matDot Dg Dfnu =
            2 * (∑ i : Fin (m + 2), ∑ c : Fin (m + 2),
              g i * shapeOperatorEntry S.Phi x i c * g c) -
            tangentialDivExpr S.Phi DV₁ x := by
        have h0 :
            matDot Dg Dfnu + tangentialDivExpr S.Phi DV₁ x =
              2 * (∑ i : Fin (m + 2), ∑ c : Fin (m + 2),
                g i * shapeOperatorEntry S.Phi x i c * g c) := hcodV1
        linarith
      -- Algebraic combination of all identities and the two curvature bounds:
      have ha_opt :
          a ^ 2 * ((m : ℝ) + lam - lamOne) + 4 * a * lam =
            -((4 * lam ^ 2) / ((m : ℝ) + lam - lamOne)) := by
        dsimp [a]; field_simp [hden_ne]; ring
      have hcomb :
          (matFrobSq DVx - lamOne * (vecNormSq g + a ^ 2 * (f.val x) ^ 2)) -
            tangentialDivExpr S.Phi DW x ≤
          (lam * ((2 * Bq + b ^ 2 * (1 + ((m : ℝ) * km * kp) / lam)) -
              (((m : ℝ) - 2) + lamOne - lam)) +
            (a ^ 2 * ((m : ℝ) + lam - lamOne) + 4 * a * lam)) * (f.val x) ^ 2 := by
        rw [hDVx_frob, hDfX_frob, hDfnu_frob, hDfX_Dfnu, hDg_DfX', hDgnu_eq, hdivW, hdivZ', hdivG']
        have halg :
            (matFrobSq Dg + a ^ 2 * (vecNormSq g + (m : ℝ) * (f.val x) ^ 2) +
                b ^ 2 * (vecNormSq g + shapeOperatorFrobSq S.Phi x * (f.val x) ^ 2) -
                2 * a * (-lam * (f.val x) ^ 2 - vecNormSq g) -
                2 * b * (2 * (∑ i, ∑ c, g i * shapeOperatorEntry S.Phi x i c * g c) -
                  tangentialDivExpr S.Phi DV₁ x) +
                2 * a * b * 0 -
                lamOne * (vecNormSq g + a ^ 2 * (f.val x) ^ 2)) -
              ((matFrobSq Dg + ((m : ℝ) - 2) * vecNormSq g -
                  2 * vecNormSq (fun i => ∑ c, shapeOperatorEntry S.Phi x i c * g c) -
                  lam ^ 2 * (f.val x) ^ 2) +
                2 * b * tangentialDivExpr S.Phi DV₁ x +
                cG * (vecNormSq g - lam * (f.val x) ^ 2)) =
            2 * (vecNormSq (fun i => ∑ c, shapeOperatorEntry S.Phi x i c * g c) -
                2 * b * (∑ i, ∑ c, g i * shapeOperatorEntry S.Phi x i c * g c) -
                Bq * vecNormSq g) +
              (b ^ 2 * (shapeOperatorFrobSq S.Phi x * (f.val x) ^ 2) -
                b ^ 2 * (((m : ℝ) * km * kp) * (f.val x) ^ 2)) +
              (lam * ((2 * Bq + b ^ 2 * (1 + ((m : ℝ) * km * kp) / lam)) -
                  (((m : ℝ) - 2) + lamOne - lam)) +
                (a ^ 2 * ((m : ℝ) + lam - lamOne) + 4 * a * lam)) * (f.val x) ^ 2 := by
          dsimp [cG]
          field_simp [hlam_ne]
          ring
        linarith [halg, hAq_g, hb2_Afrob]
      have hrhs_eq :
          (lam * ((2 * Bq + b ^ 2 * (1 + ((m : ℝ) * km * kp) / lam)) -
              (((m : ℝ) - 2) + lamOne - lam)) +
            (a ^ 2 * ((m : ℝ) + lam - lamOne) + 4 * a * lam)) * (f.val x) ^ 2 =
          lam *
            ((2 * Bq + b ^ 2 * (1 + ((m : ℝ) * km * kp) / lam)) -
              (((m : ℝ) - 2) + lamOne - lam +
                (4 * lam) / ((m : ℝ) + lam - lamOne))) *
            (f.val x) ^ 2 := by
        rw [ha_opt]; field_simp [hden_ne]; ring
      linarith



/-! ## Section 3: `SmoothMinimalHypersurfaceSpectralGeometry` & Flagship Spectral Theorems -/



/-- Pointwise square `ContinuousOn` helper preserving `(fun p => (g p) ^ 2)`. -/
lemma contOn_sq {X : Type*} [TopologicalSpace X] {g : X → ℝ} {s : Set X}
    (hg : ContinuousOn g s) :
    ContinuousOn (fun p => (g p) ^ 2) s :=
  hg.pow 2

/-- Continuity of ambient coordinate `p ↦ p.1 i` on `S.carrier`. -/
lemma cont_carrier_coord {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) (i : Fin (m + 2)) :
    Continuous (fun p : S.carrier => p.1 i) :=
  (continuous_apply i).comp continuous_subtype_val

/-- Continuity of `p ↦ f.val p.1` on `S.carrier` for `f : TwiceDiffAmbientFunction (m + 2)`. -/
lemma cont_carrier_val {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    (f : TwiceDiffAmbientFunction (m + 2)) :
    Continuous (fun p : S.carrier => f.val p.1) :=
  f.continuous_val.comp continuous_subtype_val

/-- Finite-sum linearity helper for `SurfaceIntegralFunctional.eval`. -/
lemma SurfaceIntegralFunctional.eval_finset_sum {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) {ι : Type*} (s : Finset ι)
    (F : ι → Sigma → ℝ) (hF : ∀ i : ι, Continuous (F i)) :
    I.eval (fun p => ∑ i ∈ s, F i p) (continuous_finsetSum s (fun i _ => hF i)) =
      ∑ i ∈ s, I.eval (F i) (hF i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact I.map_zero
  | @insert a s ha ih =>
      have hcs : Continuous (fun p => ∑ i ∈ s, F i p) :=
        continuous_finsetSum s (fun i _ => hF i)
      have hcs_ins : Continuous (fun p => ∑ i ∈ insert a s, F i p) :=
        continuous_finsetSum (insert a s) (fun i _ => hF i)
      have hcongr :
          I.eval (fun p => ∑ i ∈ insert a s, F i p) hcs_ins =
            I.eval (fun p => F a p + ∑ i ∈ s, F i p) (cont_add (hF a) hcs) :=
        I.eval_congr hcs_ins (cont_add (hF a) hcs) (fun _ => Finset.sum_insert ha)
      rw [hcongr, I.map_add (F a) (fun p => ∑ i ∈ s, F i p) (hF a) hcs, ih,
        Finset.sum_insert ha]

/-- `Fintype` specialization of `SurfaceIntegralFunctional.eval_finset_sum`. -/
lemma SurfaceIntegralFunctional.eval_finset_univ {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) {ι : Type*} [Fintype ι]
    (F : ι → Sigma → ℝ) (hF : ∀ i : ι, Continuous (F i)) :
    I.eval (fun p => ∑ i : ι, F i p) (continuous_finsetSum Finset.univ (fun i _ => hF i)) =
      ∑ i : ι, I.eval (F i) (hF i) :=
  I.eval_finset_sum Finset.univ F hF



/-- Continuity of `matFrobSq (tangentialJacobianEntry S.Phi DV)` on `S.carrier` for any ambient
partial-derivative matrix `DV` whose entries are `ContinuousOn (regularOpenSet S.Phi)`. -/
lemma continuous_tangentialJacobianFrobSq_on_carrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {DV : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ}
    (hDV : ∀ i j : Fin (m + 2), ContinuousOn (fun y => DV y i j) (regularOpenSet S.Phi)) :
    Continuous (fun p : S.carrier =>
      matFrobSq (tangentialJacobianEntry S.Phi DV p.1)) := by
  have hP := (ambient_basic_hasContPartialsOn S.Phi).2.2.2
  refine continuous_on_carrier_of_regularOpenSet S
    (F := fun y => matFrobSq (tangentialJacobianEntry S.Phi DV y)) ?_
  unfold matFrobSq tangentialJacobianEntry
  exact continuousOn_finsetSum Finset.univ (fun i _ =>
    continuousOn_finsetSum Finset.univ (fun k _ =>
      contOn_sq (continuousOn_finsetSum Finset.univ (fun j _ =>
        (hDV i j).mul (hP j k).1))))

/-- Spectral-geometric interface on a concrete `C³` embedded minimal hypersurface
`S : EmbeddedMinimalSphereHypersurface m`: equips `S` with a faithful positive continuous-function
surface integral `surf` (`0 < Vol(Σ)` and `g ≥ 0 ∧ ∫_Σ g = 0 ⟹ g ≡ 0`), the first-order tangential
Stokes theorem `∫_Σ div_Σ W = 0` on tangent `C¹` vector fields, and the scalar Rayleigh-Ritz
inequality `λ₁ ∫_Σ u² ≤ ∫_Σ |∇_Σ u|²` on mean-zero `C¹` functions (`0 < λ₁`). Concretely realized
across every dimension `m ≥ 2` on `Σ_{1, m-1}` with the true Riemannian surface measure in
`CliffordRiemannianMeasureAndSpectrum`. -/
structure SmoothMinimalHypersurfaceSpectralGeometry (m : ℕ) where
  S : EmbeddedMinimalSphereHypersurface m
  Phi3 : ThriceDiffAmbientFunction (m + 2)
  hPhi3 : Phi3.toTwiceDiffAmbientFunction = S.Phi
  surf : SurfaceIntegralFunctional S.carrier
  hVolPos : 0 < surf.eval (fun _ => (1 : ℝ)) (cont_const 1)
  hFaithful :
    ∀ (g : S.carrier → ℝ) (hg : Continuous g),
      (∀ p : S.carrier, 0 ≤ g p) →
      surf.eval g hg = 0 →
      ∀ p : S.carrier, g p = 0
  lamOne : ℝ
  hLamOnePos : 0 < lamOne
  hStokesDivZero :
    ∀ (W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
      (DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
      (hDW : ∀ i : Fin (m + 2),
        HasContPartialsOn (regularOpenSet S.Phi) (fun y => W y i) (fun y j => DW y i j)),
      (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
        ∀ i : Fin (m + 2),
          (∑ j : Fin (m + 2), tangentialProjectorEntry S.Phi x i j * W x j) = W x i) →
      surf.eval (fun p : S.carrier => tangentialDivExpr S.Phi DW p.1)
        (continuous_tangentialDivExpr_on_carrier S hDW) = 0
  hRayleighRitz :
    ∀ (u : (Fin (m + 2) → ℝ) → ℝ) (du : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
      (huCont : ContinuousOn u (regularOpenSet S.Phi))
      (hdu : HasContPartialsOn (regularOpenSet S.Phi) u du),
      surf.eval (fun p : S.carrier => u p.1)
        (continuous_on_carrier_of_regularOpenSet S huCont) = 0 →
      lamOne *
        surf.eval (fun p : S.carrier => (u p.1) ^ 2)
          (cont_sq (continuous_on_carrier_of_regularOpenSet S huCont)) ≤
      surf.eval
        (fun p : S.carrier =>
          vecNormSq (fun i => ∑ j : Fin (m + 2),
            tangentialProjectorEntry S.Phi p.1 i j * du p.1 j))
        (continuous_tangentialGradNormSq_on_carrier S hdu)

/-- Strict `L²` positivity on `G.S.carrier` from faithfulness of `G.surf`: any continuous function
`g : G.S.carrier → ℝ` that is non-zero at some point `p₀ ∈ G.S.carrier` satisfies `0 < ∫_Σ g²`. -/
lemma SmoothMinimalHypersurfaceSpectralGeometry.sq_integral_pos_of_exists_ne_zero {m : ℕ}
    (G : SmoothMinimalHypersurfaceSpectralGeometry m)
    {g : G.S.carrier → ℝ} (hg : Continuous g) (hne : ∃ p : G.S.carrier, g p ≠ 0) :
    0 < G.surf.eval (fun p => (g p) ^ 2) (cont_sq hg) := by
  have hnn : 0 ≤ G.surf.eval (fun p => (g p) ^ 2) (cont_sq hg) :=
    G.surf.nonneg_of_pointwise _ (cont_sq hg) (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · exfalso
    obtain ⟨p₀, hp₀⟩ := hne
    have hpt0 := G.hFaithful (fun p => (g p) ^ 2) (cont_sq hg) (fun _ => sq_nonneg _) hzero.symm p₀
    exact hp₀ (sq_eq_zero_iff.mp hpt0)
  · exact hpos



/-- **Derived Green First Identity on `G.S.carrier`**:
For any `f, h : TwiceDiffAmbientFunction (m + 2)`,
`∫_Σ ⟨∇_Σ f, ∇_Σ h⟩ + ∫_Σ f Δ_Σ h = 0`. -/
theorem derived_green_first_identity {m : ℕ}
    (G : SmoothMinimalHypersurfaceSpectralGeometry m)
    (f h : TwiceDiffAmbientFunction (m + 2)) :
    have hg_cont : ∀ (q : TwiceDiffAmbientFunction (m + 2)) (i : Fin (m + 2)),
        Continuous (fun p : G.S.carrier => tangentialGradVec G.S.Phi q p.1 i) :=
      fun q i => continuous_on_carrier_of_regularOpenSet G.S
        (tangentialGradVec_hasContPartialsOn G.S.Phi q i).1
    G.surf.eval
      (fun p : G.S.carrier =>
        ∑ i : Fin (m + 2),
          tangentialGradVec G.S.Phi f p.1 i * tangentialGradVec G.S.Phi h p.1 i)
      (continuous_finsetSum Finset.univ (fun i _ => cont_mul (hg_cont f i) (hg_cont h i))) +
    G.surf.eval
      (fun p : G.S.carrier => f.val p.1 * minimalSurfaceLaplaceBeltrami G.S.Phi h p.1)
      (cont_mul (cont_carrier_val G.S f) (continuous_laplaceBeltrami_on_carrier G.S h)) = 0 := by
  intro hg_cont
  have hc1 : Continuous (fun p : G.S.carrier =>
      ∑ i : Fin (m + 2),
        tangentialGradVec G.S.Phi f p.1 i * tangentialGradVec G.S.Phi h p.1 i) :=
    continuous_finsetSum Finset.univ (fun i _ => cont_mul (hg_cont f i) (hg_cont h i))
  have hc2 : Continuous (fun p : G.S.carrier =>
      f.val p.1 * minimalSurfaceLaplaceBeltrami G.S.Phi h p.1) :=
    cont_mul (cont_carrier_val G.S f) (continuous_laplaceBeltrami_on_carrier G.S h)
  obtain ⟨DW, hDW_p, hDW_id⟩ := pointwise_green_divergence_identity G.S f h
  have hst := G.hStokesDivZero
    (fun y i => f.val y * tangentialGradVec G.S.Phi h y i) DW hDW_p
    (fun x hx1 hx0 i => (hDW_id x hx1 hx0).1 i)
  have hcongr :
      G.surf.eval (fun p : G.S.carrier => tangentialDivExpr G.S.Phi DW p.1)
        (continuous_tangentialDivExpr_on_carrier G.S hDW_p) =
      G.surf.eval
        (fun p : G.S.carrier =>
          (∑ i : Fin (m + 2),
            tangentialGradVec G.S.Phi f p.1 i * tangentialGradVec G.S.Phi h p.1 i) +
          f.val p.1 * minimalSurfaceLaplaceBeltrami G.S.Phi h p.1)
        (cont_add hc1 hc2) :=
    G.surf.eval_congr _ (cont_add hc1 hc2) (fun p => (hDW_id p.1 p.2.1 p.2.2).2)
  rw [hcongr, G.surf.map_add _ _ hc1 hc2] at hst
  exact hst

/-- Ambient coordinate evaluation `y ↦ y i` as a named curried function (avoiding lambda redexes). -/
def coordVal {d : ℕ} (i : Fin d) (y : Fin d → ℝ) : ℝ := y i

/-- Ambient coordinate gradient `(y, b) ↦ δ_{b, i}` as a named curried function. -/
def coordGrad {d : ℕ} (i : Fin d) (_ : Fin d → ℝ) (b : Fin d) : ℝ :=
  if b = i then 1 else 0

/-- `HasContPartialsOn` for `coordVal i` with named derivative `coordGrad i`. -/
lemma hasContPartialsOn_coordVal {d : ℕ} (U : Set (Fin d → ℝ)) (i : Fin d) :
    HasContPartialsOn U (coordVal i) (coordGrad i) :=
  HasContPartialsOn.coord U i

/-- Component-first curried wrapper around `ambientTrialThreeVecDeriv` so `du := ... i` has zero
unreduced `(fun y j => ...)` beta-redexes inside `vecNormSq`. -/
noncomputable def ambientTrialThreeVecCompDeriv {m : ℕ}
    (Phi f : TwiceDiffAmbientFunction (m + 2)) (a b : ℝ)
    (i : Fin (m + 2)) (y : Fin (m + 2) → ℝ) (j : Fin (m + 2)) : ℝ :=
  ambientTrialThreeVecDeriv Phi f a b y i j

/-- **Derived Takahashi Center-of-Mass & First-Eigenvalue Upper Bound (`∫_Σ x_i = 0`, `λ₁ ≤ m`)**:
Derived purely from `hStokesDivZero` and `hRayleighRitz` on `G.S`. -/
theorem derived_takahashi_mean_zero_and_lamOne_le_dim {m : ℕ}
    (G : SmoothMinimalHypersurfaceSpectralGeometry m) :
    (∀ i : Fin (m + 2),
      G.surf.eval (fun p : G.S.carrier => p.1 i) (cont_carrier_coord G.S i) = 0) ∧
    G.lamOne ≤ (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast G.S.hDim
    linarith
  have hmean :
      ∀ i : Fin (m + 2),
        G.surf.eval (fun p : G.S.carrier => p.1 i) (cont_carrier_coord G.S i) = 0 := by
    intro i
    have hgr := derived_green_first_identity G (ambientConstOneFunction (m + 2)) (ambientCoordFunction i)
    dsimp only at hgr
    have hg0 :
        ∀ p : G.S.carrier,
          (∑ k : Fin (m + 2),
            tangentialGradVec G.S.Phi (ambientConstOneFunction (m + 2)) p.1 k *
              tangentialGradVec G.S.Phi (ambientCoordFunction i) p.1 k) = 0 := by
      intro p
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hz : tangentialGradVec G.S.Phi (ambientConstOneFunction (m + 2)) p.1 k = 0 := by
        unfold tangentialGradVec ambientConstOneFunction; simp
      rw [hz, zero_mul]
    have hpt :
        ∀ p : G.S.carrier,
          (ambientConstOneFunction (m + 2)).val p.1 *
            minimalSurfaceLaplaceBeltrami G.S.Phi (ambientCoordFunction i) p.1 =
          (-(m : ℝ)) * p.1 i := by
      intro p
      have htak := takahashi_coordinate_eigenvalue_identity G.S.Phi i p.1
      change minimalSurfaceLaplaceBeltrami G.S.Phi (ambientCoordFunction i) p.1 +
          (m : ℝ) * p.1 i = 0 at htak
      change 1 * minimalSurfaceLaplaceBeltrami G.S.Phi (ambientCoordFunction i) p.1 = _
      linarith
    rw [G.surf.eval_congr _ (cont_const 0) hg0, G.surf.map_zero, zero_add,
      G.surf.eval_congr _ (cont_const_mul (-(m : ℝ)) (cont_carrier_coord G.S i)) hpt,
      G.surf.map_const_mul (-(m : ℝ)) _ (cont_carrier_coord G.S i)] at hgr
    have hm_ne : -(m : ℝ) ≠ 0 := by linarith
    exact (mul_eq_zero.mp hgr).resolve_left hm_ne
  refine ⟨hmean, ?_⟩
  have hcoord_contOn : ∀ i : Fin (m + 2), ContinuousOn (coordVal i) (regularOpenSet G.S.Phi) :=
    fun i => (continuous_apply i).continuousOn
  have hmean_coordVal :
      ∀ i : Fin (m + 2),
        G.surf.eval (fun p : G.S.carrier => coordVal i p.1)
          (continuous_on_carrier_of_regularOpenSet G.S (hcoord_contOn i)) = 0 :=
    fun i => (G.surf.eval_congr _ (cont_carrier_coord G.S i) (fun _ => rfl)).trans (hmean i)
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    G.hRayleighRitz (coordVal i) (coordGrad i)
      (hcoord_contOn i)
      (hasContPartialsOn_coordVal (regularOpenSet G.S.Phi) i)
      (hmean_coordVal i))
  rw [← Finset.mul_sum] at hsum_le
  have hlhs_vol :
      (∑ i : Fin (m + 2),
        G.surf.eval (fun p : G.S.carrier => (coordVal i p.1) ^ 2)
          (cont_sq (continuous_on_carrier_of_regularOpenSet G.S (hcoord_contOn i)))) =
      G.surf.eval (fun _ => (1 : ℝ)) (cont_const 1) := by
    rw [← G.surf.eval_finset_univ
      (fun i (p : G.S.carrier) => (coordVal i p.1) ^ 2)
      (fun i => cont_sq (continuous_on_carrier_of_regularOpenSet G.S (hcoord_contOn i)))]
    exact G.surf.eval_congr _ (cont_const 1) (fun p => p.2.1)
  have hrhs_vol :
      (∑ i : Fin (m + 2),
        G.surf.eval
          (fun p : G.S.carrier =>
            vecNormSq (fun a => ∑ b : Fin (m + 2),
              tangentialProjectorEntry G.S.Phi p.1 a b * coordGrad i p.1 b))
          (continuous_tangentialGradNormSq_on_carrier G.S
            (hasContPartialsOn_coordVal (regularOpenSet G.S.Phi) i))) =
      (m : ℝ) * G.surf.eval (fun _ => (1 : ℝ)) (cont_const 1) := by
    rw [← G.surf.eval_finset_univ
      (fun i (p : G.S.carrier) =>
        vecNormSq (fun a => ∑ b : Fin (m + 2),
          tangentialProjectorEntry G.S.Phi p.1 a b * coordGrad i p.1 b))
      (fun i => continuous_tangentialGradNormSq_on_carrier G.S
        (hasContPartialsOn_coordVal (regularOpenSet G.S.Phi) i))]
    have hpt :
        ∀ p : G.S.carrier,
          (∑ i : Fin (m + 2),
            vecNormSq (fun a => ∑ b : Fin (m + 2),
              tangentialProjectorEntry G.S.Phi p.1 a b * coordGrad i p.1 b)) =
          (m : ℝ) * 1 := by
      intro p
      unfold coordGrad
      have hreg := G.S.hRegular p.1 p.2.1 p.2.2
      obtain ⟨hPsym, _, _, hPidem, hPtr⟩ := tangentialProjector_basic_props G.S.Phi p.2.1 hreg
      have hcol :
          ∀ i : Fin (m + 2),
            vecNormSq (fun a => ∑ b : Fin (m + 2),
              tangentialProjectorEntry G.S.Phi p.1 a b * (if b = i then (1 : ℝ) else 0)) =
            tangentialProjectorEntry G.S.Phi p.1 i i := by
        intro i
        unfold vecNormSq
        have ha : ∀ a : Fin (m + 2),
            (∑ b : Fin (m + 2),
              tangentialProjectorEntry G.S.Phi p.1 a b * (if b = i then (1 : ℝ) else 0)) ^ 2 =
            tangentialProjectorEntry G.S.Phi p.1 i a *
              tangentialProjectorEntry G.S.Phi p.1 a i := by
          intro a
          have hs :
              (∑ b : Fin (m + 2),
                tangentialProjectorEntry G.S.Phi p.1 a b * (if b = i then (1 : ℝ) else 0)) =
              tangentialProjectorEntry G.S.Phi p.1 a i := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            have hoff : ∑ b ∈ Finset.univ.erase i,
                tangentialProjectorEntry G.S.Phi p.1 a b * (if b = i then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
            rw [hoff, add_zero]; simp
          rw [hs, hPsym i a]; ring
        rw [Finset.sum_congr rfl (fun a _ => ha a), hPidem i i]
      rw [Finset.sum_congr rfl (fun i _ => hcol i), hPtr]; ring
    rw [G.surf.eval_congr _ (cont_const_mul (m : ℝ) (cont_const 1)) hpt,
      G.surf.map_const_mul (m : ℝ) _ (cont_const 1)]
  rw [hlhs_vol, hrhs_vol] at hsum_le
  exact le_of_mul_le_mul_right hsum_le G.hVolPos

/-- **Derived Eigenfunction Energy, Automatic `V_X`-Orthogonality (`λ ≠ m`), and Mean-Zero Gradient**:
For any `f : TwiceDiffAmbientFunction (m + 2)` satisfying `Δ_Σ f + λ f = 0` on `G.S.carrier`:
1. `∫_Σ |∇_Σ f|² = λ ∫_Σ f²`,
2. for every `i`, `∫_Σ (∇_Σ f)_i = m ∫_Σ f x_i`,
3. if `λ ≠ m`, then `∫_Σ f x_i = 0` for every `i : Fin (m + 2)`. -/
theorem derived_eigenfunction_energy_and_coord_orthogonality {m : ℕ}
    (G : SmoothMinimalHypersurfaceSpectralGeometry m)
    (f : TwiceDiffAmbientFunction (m + 2)) {lam : ℝ}
    (hEigen : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami G.S.Phi f x + lam * f.val x = 0) :
    have hg_cont : ∀ i : Fin (m + 2),
        Continuous (fun p : G.S.carrier => tangentialGradVec G.S.Phi f p.1 i) :=
      fun i => continuous_on_carrier_of_regularOpenSet G.S
        (tangentialGradVec_hasContPartialsOn G.S.Phi f i).1
    (G.surf.eval (fun p : G.S.carrier => vecNormSq (tangentialGradVec G.S.Phi f p.1))
        (continuous_vecNormSq_of_coord hg_cont) =
      lam * G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2)
        (cont_sq (cont_carrier_val G.S f))) ∧
    (∀ i : Fin (m + 2),
      G.surf.eval (fun p : G.S.carrier => tangentialGradVec G.S.Phi f p.1 i) (hg_cont i) =
        (m : ℝ) * G.surf.eval (fun p : G.S.carrier => f.val p.1 * p.1 i)
          (cont_mul (cont_carrier_val G.S f) (cont_carrier_coord G.S i))) ∧
    (lam ≠ (m : ℝ) →
      ∀ i : Fin (m + 2),
        G.surf.eval (fun p : G.S.carrier => f.val p.1 * p.1 i)
          (cont_mul (cont_carrier_val G.S f) (cont_carrier_coord G.S i)) = 0) := by
  intro hg_cont
  have hf_cont : Continuous (fun p : G.S.carrier => f.val p.1) := cont_carrier_val G.S f
  -- 1) Energy ∫ |g|² = λ ∫ f²:
  have henergy :
      G.surf.eval (fun p : G.S.carrier => vecNormSq (tangentialGradVec G.S.Phi f p.1))
        (continuous_vecNormSq_of_coord hg_cont) =
      lam * G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) := by
    have hgr := derived_green_first_identity G f f
    dsimp only at hgr
    have hp1 : ∀ p : G.S.carrier,
        (∑ i : Fin (m + 2),
          tangentialGradVec G.S.Phi f p.1 i * tangentialGradVec G.S.Phi f p.1 i) =
        vecNormSq (tangentialGradVec G.S.Phi f p.1) := by
      intro p; unfold vecNormSq; exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hp2 : ∀ p : G.S.carrier,
        f.val p.1 * minimalSurfaceLaplaceBeltrami G.S.Phi f p.1 = (-lam) * (f.val p.1) ^ 2 := by
      intro p
      have he := hEigen p.1 p.2.1 p.2.2
      have hL : minimalSurfaceLaplaceBeltrami G.S.Phi f p.1 = -lam * f.val p.1 := by linarith
      rw [hL]; ring
    rw [G.surf.eval_congr _ (continuous_vecNormSq_of_coord hg_cont) hp1,
      G.surf.eval_congr _ (cont_const_mul (-lam) (cont_sq hf_cont)) hp2,
      G.surf.map_const_mul (-lam) _ (cont_sq hf_cont)] at hgr
    linarith
  -- Pointwise identity ⟨∇_Σ f, ∇_Σ x_i⟩ = (∇_Σ f)_i:
  have hdot_xi :
      ∀ (i : Fin (m + 2)) (p : G.S.carrier),
        (∑ k : Fin (m + 2),
          tangentialGradVec G.S.Phi f p.1 k *
            tangentialGradVec G.S.Phi (ambientCoordFunction i) p.1 k) =
        tangentialGradVec G.S.Phi f p.1 i := by
    intro i p
    have hreg := G.S.hRegular p.1 p.2.1 p.2.2
    obtain ⟨hPsym, _, _, hPidem, _⟩ := tangentialProjector_basic_props G.S.Phi p.2.1 hreg
    have hgxi : ∀ k : Fin (m + 2),
        tangentialGradVec G.S.Phi (ambientCoordFunction i) p.1 k =
          tangentialProjectorEntry G.S.Phi p.1 k i := by
      intro k
      unfold tangentialGradVec ambientCoordFunction
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hoff : ∑ j ∈ Finset.univ.erase i,
          tangentialProjectorEntry G.S.Phi p.1 k j * (if j = i then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun j hj => by simp [Finset.ne_of_mem_erase hj])
      rw [hoff, add_zero]; simp
    simp_rw [hgxi]
    unfold tangentialGradVec
    have hswap :
        (∑ k : Fin (m + 2),
          (∑ c : Fin (m + 2), tangentialProjectorEntry G.S.Phi p.1 k c * f.grad p.1 c) *
            tangentialProjectorEntry G.S.Phi p.1 k i) =
        ∑ c : Fin (m + 2),
          (∑ k : Fin (m + 2),
            tangentialProjectorEntry G.S.Phi p.1 i k *
              tangentialProjectorEntry G.S.Phi p.1 k c) * f.grad p.1 c := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ =>
        Finset.sum_congr rfl (fun k _ => by rw [hPsym i k]; ring))
    rw [hswap]
    exact Finset.sum_congr rfl (fun c _ => by rw [hPidem i c])
  -- 2) Green first identity on (f, x_i) gives ∫ g_i = m ∫ f x_i:
  have hgrad_mean :
      ∀ i : Fin (m + 2),
        G.surf.eval (fun p : G.S.carrier => tangentialGradVec G.S.Phi f p.1 i) (hg_cont i) =
          (m : ℝ) * G.surf.eval (fun p : G.S.carrier => f.val p.1 * p.1 i)
            (cont_mul hf_cont (cont_carrier_coord G.S i)) := by
    intro i
    have hgr1 := derived_green_first_identity G f (ambientCoordFunction i)
    dsimp only at hgr1
    have hp : ∀ p : G.S.carrier,
        f.val p.1 * minimalSurfaceLaplaceBeltrami G.S.Phi (ambientCoordFunction i) p.1 =
          (-(m : ℝ)) * (f.val p.1 * p.1 i) := by
      intro p
      have htak := takahashi_coordinate_eigenvalue_identity G.S.Phi i p.1
      change minimalSurfaceLaplaceBeltrami G.S.Phi (ambientCoordFunction i) p.1 +
          (m : ℝ) * p.1 i = 0 at htak
      have hL : minimalSurfaceLaplaceBeltrami G.S.Phi (ambientCoordFunction i) p.1 =
          -(m : ℝ) * p.1 i := by linarith
      rw [hL]; ring
    rw [G.surf.eval_congr _ (hg_cont i) (hdot_xi i),
      G.surf.eval_congr _ (cont_const_mul (-(m : ℝ)) (cont_mul hf_cont (cont_carrier_coord G.S i))) hp,
      G.surf.map_const_mul (-(m : ℝ)) _ (cont_mul hf_cont (cont_carrier_coord G.S i))] at hgr1
    linarith
  -- 3) Green first identity on (x_i, f) also gives ∫ g_i = λ ∫ f x_i, so (λ - m) ∫ f x_i = 0:
  refine ⟨henergy, hgrad_mean, ?_⟩
  intro hne i
  have hgr2 := derived_green_first_identity G (ambientCoordFunction i) f
  dsimp only at hgr2
  have hdot_sym : ∀ p : G.S.carrier,
      (∑ k : Fin (m + 2),
        tangentialGradVec G.S.Phi (ambientCoordFunction i) p.1 k *
          tangentialGradVec G.S.Phi f p.1 k) =
      tangentialGradVec G.S.Phi f p.1 i := by
    intro p
    rw [← hdot_xi i p]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hp_lam : ∀ p : G.S.carrier,
      (ambientCoordFunction i).val p.1 * minimalSurfaceLaplaceBeltrami G.S.Phi f p.1 =
        (-lam) * (f.val p.1 * p.1 i) := by
    intro p
    have he := hEigen p.1 p.2.1 p.2.2
    have hL : minimalSurfaceLaplaceBeltrami G.S.Phi f p.1 = -lam * f.val p.1 := by linarith
    change p.1 i * minimalSurfaceLaplaceBeltrami G.S.Phi f p.1 = _
    rw [hL]; ring
  rw [G.surf.eval_congr _ (hg_cont i) hdot_sym,
    G.surf.eval_congr _ (cont_const_mul (-lam) (cont_mul hf_cont (cont_carrier_coord G.S i))) hp_lam,
    G.surf.map_const_mul (-lam) _ (cont_mul hf_cont (cont_carrier_coord G.S i)),
    hgrad_mean i] at hgr2
  have hdiff :
      (lam - (m : ℝ)) * G.surf.eval (fun p : G.S.carrier => f.val p.1 * p.1 i)
        (cont_mul hf_cont (cont_carrier_coord G.S i)) = 0 := by
    linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- **Flagship Theorem 1 — Unconditional Asymmetric 3-Vector Rayleigh-Bochner-Weingarten Master
Inequality on `SmoothMinimalHypersurfaceSpectralGeometry m`**:
For every `C³` eigenfunction `f3` (`f = f3.toTwiceDiffAmbientFunction`, `Δ_Σ f + λ f = 0`, `0 < λ`,
`0 < ∫_Σ f²`) orthogonal to coordinate linear functions `V_X` (`∀ i, ∫_Σ f x_i = 0`, which holds
automatically by `derived_eigenfunction_energy_and_coord_orthogonality` whenever `λ ≠ m`), if
`-km |P_x u|² ≤ ⟨u, A_x u⟩ ≤ kp |P_x u|²` on `G.S.carrier` (`0 ≤ km`, `0 ≤ kp`), then:
1. `(m - 2) + G.lamOne - λ + 4 * λ / (m + λ - G.lamOne) ≤ asymmetricRWBound m λ km kp`.
2. If in addition `f ⊥ V_ν` (`∀ i, ∫_Σ f ν_i = 0`), then
   `(m - 2) + G.lamOne - λ + 4 * λ / (m + λ - G.lamOne) ≤`
   `2 * km * kp + ((1 + (m * km * kp - G.lamOne) / λ) / 4) * (kp - km)²`. -/
theorem asymmetric_rayleigh_weingarten_master_inequality {m : ℕ}
    (G : SmoothMinimalHypersurfaceSpectralGeometry m)
    (f3 : ThriceDiffAmbientFunction (m + 2))
    {lam km kp : ℝ} (hlam : 0 < lam) (hkm : 0 ≤ km) (hkp : 0 ≤ kp)
    (hEigen : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami G.S.Phi f3.toTwiceDiffAmbientFunction x +
        lam * f3.toTwiceDiffAmbientFunction.val x = 0)
    (hL2Pos : 0 < G.surf.eval
      (fun p : G.S.carrier => (f3.toTwiceDiffAmbientFunction.val p.1) ^ 2)
      (cont_sq (cont_carrier_val G.S f3.toTwiceDiffAmbientFunction)))
    (hOrthX : ∀ i : Fin (m + 2),
      G.surf.eval (fun p : G.S.carrier => f3.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
        (cont_mul (cont_carrier_val G.S f3.toTwiceDiffAmbientFunction)
          (cont_carrier_coord G.S i)) = 0)
    (hCurvLow : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        -km * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry G.S.Phi x i j * u j) ≤
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry G.S.Phi x i j * u j)
    (hCurvHigh : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry G.S.Phi x i j * u j) ≤
        kp * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry G.S.Phi x i j * u j)) :
    (((m : ℝ) - 2) + G.lamOne - lam + (4 * lam) / ((m : ℝ) + lam - G.lamOne) ≤
      asymmetricRWBound m lam km kp) ∧
    ((∀ i : Fin (m + 2),
        G.surf.eval
          (fun p : G.S.carrier =>
            f3.toTwiceDiffAmbientFunction.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i)
          (cont_mul (cont_carrier_val G.S f3.toTwiceDiffAmbientFunction)
            (continuous_on_carrier_of_regularOpenSet G.S
              ((ambient_basic_hasContPartialsOn G.S.Phi).2.2.1 i).1)) = 0) →
      ((m : ℝ) - 2) + G.lamOne - lam + (4 * lam) / ((m : ℝ) + lam - G.lamOne) ≤
        2 * km * kp + ((1 + ((m : ℝ) * km * kp - G.lamOne) / lam) / 4) * (kp - km) ^ 2) := by
  let f := f3.toTwiceDiffAmbientFunction
  have hlamOne_le : G.lamOne ≤ (m : ℝ) := (derived_takahashi_mean_zero_and_lamOne_le_dim G).2
  have hB := ambient_basic_hasContPartialsOn G.S.Phi
  have hg_cont : ∀ i : Fin (m + 2),
      Continuous (fun p : G.S.carrier => tangentialGradVec G.S.Phi f p.1 i) :=
    fun i => continuous_on_carrier_of_regularOpenSet G.S
      (tangentialGradVec_hasContPartialsOn G.S.Phi f i).1
  have hf_cont : Continuous (fun p : G.S.carrier => f.val p.1) :=
    cont_carrier_val G.S f
  have hnu_cont : ∀ i : Fin (m + 2),
      Continuous (fun p : G.S.carrier => sphereUnitNormalVec G.S.Phi p.1 i) :=
    fun i => continuous_on_carrier_of_regularOpenSet G.S (hB.2.2.1 i).1
  obtain ⟨henergy, hgrad_mean, _⟩ := derived_eigenfunction_energy_and_coord_orthogonality G f hEigen
  clear henergy
  have hg_mean_zero : ∀ i : Fin (m + 2),
      G.surf.eval (fun p : G.S.carrier => tangentialGradVec G.S.Phi f p.1 i) (hg_cont i) = 0 := by
    intro i; rw [hgrad_mean i, hOrthX i, mul_zero]
  let a : ℝ := -(2 * lam) / ((m : ℝ) + lam - G.lamOne)
  let vol : ℝ := G.surf.eval (fun _ => (1 : ℝ)) (cont_const 1)
  have hvol_ne : vol ≠ 0 := ne_of_gt G.hVolPos
  let cnu : Fin (m + 2) → ℝ :=
    fun i =>
      (G.surf.eval (fun q : G.S.carrier => f.val q.1 * sphereUnitNormalVec G.S.Phi q.1 i)
        (cont_mul hf_cont (hnu_cont i))) / vol
  have hfnu_centered_sq_cont : ∀ i : Fin (m + 2),
      Continuous (fun p : G.S.carrier =>
        (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2) :=
    fun i => cont_sq (cont_sub (cont_mul hf_cont (hnu_cont i)) (cont_const (cnu i)))
  -- Core integral bound valid for ANY b ∈ ℝ:
  have hmaster_b :
      ∀ b : ℝ,
        G.lamOne * b ^ 2 *
          (∑ i : Fin (m + 2),
            G.surf.eval
              (fun p : G.S.carrier =>
                (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2)
              (hfnu_centered_sq_cont i)) ≤
        (lam *
          ((2 * max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) +
              b ^ 2 * (1 + ((m : ℝ) * km * kp) / lam)) -
            (((m : ℝ) - 2) + G.lamOne - lam +
              (4 * lam) / ((m : ℝ) + lam - G.lamOne)))) *
          G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) := by
    intro b
    obtain ⟨W, DW, hDW_p, hpt_W⟩ :=
      pointwise_asymmetric_rayleigh_weingarten_divergence_bound
        G.Phi3 f3 G.S G.hPhi3 hlam hlamOne_le hkm hkp hEigen hCurvLow hCurvHigh b
    let Ufn : Fin (m + 2) → (Fin (m + 2) → ℝ) → ℝ :=
      fun i y =>
        tangentialGradVec G.S.Phi f y i - a * (f.val y * y i) -
          b * (f.val y * sphereUnitNormalVec G.S.Phi y i - cnu i)
    have hU_contOn : ∀ i : Fin (m + 2), ContinuousOn (Ufn i) (regularOpenSet G.S.Phi) := by
      intro i
      exact (((tangentialGradVec_hasContPartialsOn G.S.Phi f i).1).sub
        (continuousOn_const.mul (f.continuous_val.continuousOn.mul (continuous_apply i).continuousOn))).sub
        (continuousOn_const.mul
          ((f.continuous_val.continuousOn.mul (hB.2.2.1 i).1).sub continuousOn_const))
    have hU_p : ∀ i : Fin (m + 2),
        HasContPartialsOn (regularOpenSet G.S.Phi) (Ufn i)
          (ambientTrialThreeVecCompDeriv G.S.Phi f a b i) := by
      intro i
      have hFX_FNu_i := ambientFX_FNu_hasContPartialsOn G.S.Phi f cnu i
      have h1 := (tangentialGradVec_hasContPartialsOn G.S.Phi f i).2
      have hfx_c : ContinuousOn (fun y => f.val y * y i) (regularOpenSet G.S.Phi) :=
        f.continuous_val.continuousOn.mul (continuous_apply i).continuousOn
      have h2_raw := (HasContPartialsOn.const (regularOpenSet G.S.Phi) a).mul
        continuousOn_const hfx_c hFX_FNu_i.1
      have h2 : HasContPartialsOn (regularOpenSet G.S.Phi)
          (fun y => a * (f.val y * y i)) (fun y j => a * ambientFXDeriv f y i j) :=
        ⟨fun j => by simpa [zero_mul, zero_add] using h2_raw.grad_contOn j,
         fun y hy u => by simpa [zero_mul, zero_add] using h2_raw.hasDerivAt_line y hy u⟩
      have hfnu_c : ContinuousOn
          (fun y => f.val y * sphereUnitNormalVec G.S.Phi y i - cnu i)
          (regularOpenSet G.S.Phi) :=
        (f.continuous_val.continuousOn.mul (hB.2.2.1 i).1).sub continuousOn_const
      have h3_raw := (HasContPartialsOn.const (regularOpenSet G.S.Phi) b).mul
        continuousOn_const hfnu_c hFX_FNu_i.2
      have h3 : HasContPartialsOn (regularOpenSet G.S.Phi)
          (fun y => b * (f.val y * sphereUnitNormalVec G.S.Phi y i - cnu i))
          (fun y j => b * ambientFNuDeriv G.S.Phi f y i j) :=
        ⟨fun j => by simpa [zero_mul, zero_add] using h3_raw.grad_contOn j,
         fun y hy u => by simpa [zero_mul, zero_add] using h3_raw.hasDerivAt_line y hy u⟩
      exact (h1.sub h2).sub h3
    -- Mean of Ufn i on G.S.carrier is 0:
    have hU_mean : ∀ i : Fin (m + 2),
        G.surf.eval (fun p : G.S.carrier => Ufn i p.1)
          (continuous_on_carrier_of_regularOpenSet G.S (hU_contOn i)) = 0 := by
      intro i
      have hc_xi : Continuous (fun p : G.S.carrier => f.val p.1 * p.1 i) :=
        cont_mul hf_cont (cont_carrier_coord G.S i)
      have hc_fnu : Continuous (fun p : G.S.carrier => f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i) :=
        cont_mul hf_cont (hnu_cont i)
      have hc_part1 : Continuous (fun p : G.S.carrier =>
          tangentialGradVec G.S.Phi f p.1 i - a * (f.val p.1 * p.1 i)) :=
        cont_sub (hg_cont i) (cont_const_mul a hc_xi)
      have hc_part2_inner : Continuous (fun p : G.S.carrier =>
          f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i * 1) :=
        cont_sub hc_fnu (cont_const_mul (cnu i) (cont_const 1))
      have hc_part2 : Continuous (fun p : G.S.carrier =>
          b * (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i * 1)) :=
        cont_const_mul b hc_part2_inner
      have hcongr :
          G.surf.eval (fun p : G.S.carrier => Ufn i p.1)
            (continuous_on_carrier_of_regularOpenSet G.S (hU_contOn i)) =
          G.surf.eval
            (fun p : G.S.carrier =>
              (tangentialGradVec G.S.Phi f p.1 i - a * (f.val p.1 * p.1 i)) -
                b * (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i * 1))
            (cont_sub hc_part1 hc_part2) :=
        G.surf.eval_congr _ (cont_sub hc_part1 hc_part2) (fun _ => by dsimp [Ufn]; ring)
      rw [hcongr,
        G.surf.map_sub _ _ hc_part1 hc_part2,
        G.surf.map_sub _ _ (hg_cont i) (cont_const_mul a hc_xi),
        G.surf.map_const_mul a _ hc_xi,
        G.surf.map_const_mul b _ hc_part2_inner,
        G.surf.map_sub _ _ hc_fnu (cont_const_mul (cnu i) (cont_const 1)),
        G.surf.map_const_mul (cnu i) _ (cont_const 1),
        hg_mean_zero i, hOrthX i]
      dsimp [cnu, vol]
      rw [div_mul_cancel₀ _ hvol_ne]; ring
    -- Apply Rayleigh-Ritz to each Ufn i and sum over i : Fin (m + 2):
    have hRR_sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      G.hRayleighRitz (Ufn i) (ambientTrialThreeVecCompDeriv G.S.Phi f a b i)
        (hU_contOn i) (hU_p i) (hU_mean i))
    rw [← Finset.mul_sum] at hRR_sum
    -- Identify RHS of hRR_sum with ∫ matFrobSq (D^Σ V):
    have hDV_cont : Continuous (fun p : G.S.carrier =>
        matFrobSq (tangentialJacobianEntry G.S.Phi (ambientTrialThreeVecDeriv G.S.Phi f a b) p.1)) :=
      continuous_tangentialJacobianFrobSq_on_carrier G.S (fun i j => (hU_p i).grad_contOn j)
    have hrhs_frob :
        (∑ i : Fin (m + 2),
          G.surf.eval
            (fun p : G.S.carrier =>
              vecNormSq (fun k => ∑ j : Fin (m + 2),
                tangentialProjectorEntry G.S.Phi p.1 k j *
                  ambientTrialThreeVecCompDeriv G.S.Phi f a b i p.1 j))
            (continuous_tangentialGradNormSq_on_carrier G.S (hU_p i))) =
        G.surf.eval
          (fun p : G.S.carrier =>
            matFrobSq (tangentialJacobianEntry G.S.Phi
              (ambientTrialThreeVecDeriv G.S.Phi f a b) p.1))
          hDV_cont := by
      rw [← G.surf.eval_finset_univ
        (fun i (p : G.S.carrier) =>
          vecNormSq (fun k => ∑ j : Fin (m + 2),
            tangentialProjectorEntry G.S.Phi p.1 k j *
              ambientTrialThreeVecCompDeriv G.S.Phi f a b i p.1 j))
        (fun i => continuous_tangentialGradNormSq_on_carrier G.S (hU_p i))]
      refine G.surf.eval_congr _ hDV_cont (fun p => ?_)
      have hreg := G.S.hRegular p.1 p.2.1 p.2.2
      have hPsym := (tangentialProjector_basic_props G.S.Phi p.2.1 hreg).1
      unfold matFrobSq vecNormSq tangentialJacobianEntry ambientTrialThreeVecCompDeriv
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      have hs : (∑ j : Fin (m + 2),
          tangentialProjectorEntry G.S.Phi p.1 k j *
            ambientTrialThreeVecDeriv G.S.Phi f a b p.1 i j) =
        ∑ j : Fin (m + 2),
          ambientTrialThreeVecDeriv G.S.Phi f a b p.1 i j *
            tangentialProjectorEntry G.S.Phi p.1 j k :=
        Finset.sum_congr rfl (fun j _ => by rw [hPsym k j]; ring)
      exact congrArg (· ^ 2) hs
    -- Identify LHS of hRR_sum: ∫ ∑_i U_i² = ∫ (|g|² + a² f²) + b² ∑_i ∫ (f ν_i - cnu_i)²:
    have hc_base : Continuous (fun p : G.S.carrier =>
        vecNormSq (tangentialGradVec G.S.Phi f p.1) + a ^ 2 * (f.val p.1) ^ 2) :=
      cont_add (continuous_vecNormSq_of_coord hg_cont) (cont_const_mul (a ^ 2) (cont_sq hf_cont))
    have hlhs_U2 :
        (∑ i : Fin (m + 2),
          G.surf.eval (fun p : G.S.carrier => (Ufn i p.1) ^ 2)
            (cont_sq (continuous_on_carrier_of_regularOpenSet G.S (hU_contOn i)))) =
        G.surf.eval
          (fun p : G.S.carrier =>
            vecNormSq (tangentialGradVec G.S.Phi f p.1) + a ^ 2 * (f.val p.1) ^ 2)
          hc_base +
        b ^ 2 *
          (∑ i : Fin (m + 2),
            G.surf.eval
              (fun p : G.S.carrier => (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2)
              (hfnu_centered_sq_cont i)) := by
      rw [← G.surf.eval_finset_univ
        (fun i (p : G.S.carrier) => (Ufn i p.1) ^ 2)
        (fun i => cont_sq (continuous_on_carrier_of_regularOpenSet G.S (hU_contOn i)))]
      have hpt_U2 :
          ∀ p : G.S.carrier,
            (∑ i : Fin (m + 2), (Ufn i p.1) ^ 2) =
              ((vecNormSq (tangentialGradVec G.S.Phi f p.1) + a ^ 2 * (f.val p.1) ^ 2) +
                b ^ 2 * (∑ i : Fin (m + 2),
                  (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2)) +
                (2 * b) * (∑ i : Fin (m + 2),
                  cnu i * (tangentialGradVec G.S.Phi f p.1 i - a * (f.val p.1 * p.1 i))) := by
        intro p
        have hreg := G.S.hRegular p.1 p.2.1 p.2.2
        obtain ⟨hPsym, hPx, hPnu, _, _⟩ := tangentialProjector_basic_props G.S.Phi p.2.1 hreg
        have hnu_x : (∑ i : Fin (m + 2), p.1 i * sphereUnitNormalVec G.S.Phi p.1 i) = 0 := by
          have ho := (sphereUnitNormal_normSq_and_orth G.S.Phi p.2.1 hreg).2
          unfold vecDot at ho
          have hp2 : ∀ i : Fin (m + 2),
              p.1 i * sphereUnitNormalVec G.S.Phi p.1 i =
                sphereUnitNormalVec G.S.Phi p.1 i * p.1 i := fun _ => by ring
          rw [Finset.sum_congr rfl (fun i _ => hp2 i), ho]
        have hg_x : (∑ i : Fin (m + 2), tangentialGradVec G.S.Phi f p.1 i * p.1 i) = 0 := by
          unfold tangentialGradVec
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero (fun c _ => ?_)
          have hp2 : ∀ i : Fin (m + 2),
              tangentialProjectorEntry G.S.Phi p.1 i c * f.grad p.1 c * p.1 i =
                (tangentialProjectorEntry G.S.Phi p.1 c i * p.1 i) * f.grad p.1 c :=
            fun i => by rw [hPsym i c]; ring
          rw [Finset.sum_congr rfl (fun i _ => hp2 i), ← Finset.sum_mul, hPx c, zero_mul]
        have hg_nu :
            (∑ i : Fin (m + 2),
              tangentialGradVec G.S.Phi f p.1 i * sphereUnitNormalVec G.S.Phi p.1 i) = 0 := by
          unfold tangentialGradVec
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero (fun c _ => ?_)
          have hp2 : ∀ i : Fin (m + 2),
              tangentialProjectorEntry G.S.Phi p.1 i c * f.grad p.1 c *
                sphereUnitNormalVec G.S.Phi p.1 i =
              (tangentialProjectorEntry G.S.Phi p.1 c i *
                sphereUnitNormalVec G.S.Phi p.1 i) * f.grad p.1 c :=
            fun i => by rw [hPsym i c]; ring
          rw [Finset.sum_congr rfl (fun i _ => hp2 i), ← Finset.sum_mul, hPnu c, zero_mul]
        have hp_sq :
            ∀ i : Fin (m + 2),
              (Ufn i p.1) ^ 2 =
                (tangentialGradVec G.S.Phi f p.1 i) ^ 2 +
                  a ^ 2 * (f.val p.1) ^ 2 * (p.1 i) ^ 2 -
                  2 * a * f.val p.1 * (tangentialGradVec G.S.Phi f p.1 i * p.1 i) +
                  b ^ 2 * (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2 -
                  2 * b * f.val p.1 *
                    (tangentialGradVec G.S.Phi f p.1 i * sphereUnitNormalVec G.S.Phi p.1 i) +
                  2 * a * b * (f.val p.1) ^ 2 * (p.1 i * sphereUnitNormalVec G.S.Phi p.1 i) +
                  (2 * b) * (cnu i * (tangentialGradVec G.S.Phi f p.1 i - a * (f.val p.1 * p.1 i))) :=
          fun _ => by dsimp [Ufn]; ring
        rw [Finset.sum_congr rfl (fun i _ => hp_sq i)]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change (vecNormSq (tangentialGradVec G.S.Phi f p.1) +
            a ^ 2 * (f.val p.1) ^ 2 * vecNormSq p.1 -
            2 * a * f.val p.1 * (∑ i, tangentialGradVec G.S.Phi f p.1 i * p.1 i) +
            b ^ 2 * (∑ i, (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2) -
            2 * b * f.val p.1 * (∑ i, tangentialGradVec G.S.Phi f p.1 i * sphereUnitNormalVec G.S.Phi p.1 i) +
            2 * a * b * (f.val p.1) ^ 2 * (∑ i, p.1 i * sphereUnitNormalVec G.S.Phi p.1 i)) +
          (2 * b) * (∑ i, cnu i * (tangentialGradVec G.S.Phi f p.1 i - a * (f.val p.1 * p.1 i))) = _
        rw [p.2.1, hg_x, hg_nu, hnu_x]; ring
      have hc_B : Continuous (fun p : G.S.carrier =>
          ∑ i : Fin (m + 2), (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2) :=
        continuous_finsetSum Finset.univ (fun i _ => hfnu_centered_sq_cont i)
      have hc_C_term : ∀ i : Fin (m + 2),
          Continuous (fun p : G.S.carrier =>
            tangentialGradVec G.S.Phi f p.1 i - a * (f.val p.1 * p.1 i)) :=
        fun i => cont_sub (hg_cont i) (cont_const_mul a (cont_mul hf_cont (cont_carrier_coord G.S i)))
      have hc_C : Continuous (fun p : G.S.carrier =>
          ∑ i : Fin (m + 2),
            cnu i * (tangentialGradVec G.S.Phi f p.1 i - a * (f.val p.1 * p.1 i))) :=
        continuous_finsetSum Finset.univ (fun i _ => cont_const_mul (cnu i) (hc_C_term i))
      rw [G.surf.eval_congr _
          (cont_add (cont_add hc_base (cont_const_mul (b ^ 2) hc_B)) (cont_const_mul (2 * b) hc_C))
          hpt_U2,
        G.surf.map_add _ _ (cont_add hc_base (cont_const_mul (b ^ 2) hc_B))
          (cont_const_mul (2 * b) hc_C),
        G.surf.map_add _ _ hc_base (cont_const_mul (b ^ 2) hc_B),
        G.surf.map_const_mul (b ^ 2) _ hc_B,
        G.surf.map_const_mul (2 * b) _ hc_C,
        G.surf.eval_finset_univ
          (fun i (p : G.S.carrier) =>
            (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2)
          hfnu_centered_sq_cont]
      have hcross_zero :
          G.surf.eval
            (fun p : G.S.carrier =>
              ∑ i : Fin (m + 2),
                cnu i * (tangentialGradVec G.S.Phi f p.1 i - a * (f.val p.1 * p.1 i)))
            hc_C = 0 := by
        rw [G.surf.eval_finset_univ
          (fun i (p : G.S.carrier) =>
            cnu i * (tangentialGradVec G.S.Phi f p.1 i - a * (f.val p.1 * p.1 i)))
          (fun i => cont_const_mul (cnu i) (hc_C_term i))]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [G.surf.map_const_mul (cnu i) _ (hc_C_term i),
          G.surf.map_sub _ _ (hg_cont i)
            (cont_const_mul a (cont_mul hf_cont (cont_carrier_coord G.S i))),
          G.surf.map_const_mul a _ (cont_mul hf_cont (cont_carrier_coord G.S i)),
          hg_mean_zero i, hOrthX i]
        ring
      rw [hcross_zero]; ring
    rw [hlhs_U2, hrhs_frob] at hRR_sum
    -- Integrate the pointwise divergence bound over G.S.carrier:
    have hc_divW : Continuous (fun p : G.S.carrier => tangentialDivExpr G.S.Phi DW p.1) :=
      continuous_tangentialDivExpr_on_carrier G.S hDW_p
    let C_rhs : ℝ :=
      lam *
        ((2 * max (km ^ 2 + 2 * b * km) (kp ^ 2 - 2 * b * kp) +
            b ^ 2 * (1 + ((m : ℝ) * km * kp) / lam)) -
          (((m : ℝ) - 2) + G.lamOne - lam +
            (4 * lam) / ((m : ℝ) + lam - G.lamOne)))
    have hint_mono := G.surf.mono
      (cont_sub (cont_sub hDV_cont (cont_const_mul G.lamOne hc_base)) hc_divW)
      (cont_const_mul C_rhs (cont_sq hf_cont))
      (fun p => (hpt_W p.1 p.2.1 p.2.2).2)
    rw [G.surf.map_sub _ _ (cont_sub hDV_cont (cont_const_mul G.lamOne hc_base)) hc_divW,
      G.surf.map_sub _ _ hDV_cont (cont_const_mul G.lamOne hc_base),
      G.surf.map_const_mul G.lamOne _ hc_base,
      G.surf.map_const_mul C_rhs _ (cont_sq hf_cont)] at hint_mono
    have hdivW_zero :
        G.surf.eval (fun p : G.S.carrier => tangentialDivExpr G.S.Phi DW p.1) hc_divW = 0 :=
      G.hStokesDivZero W DW hDW_p (fun x hx1 hx0 i => (hpt_W x hx1 hx0).1 i)
    rw [hdivW_zero, sub_zero] at hint_mono
    dsimp [C_rhs] at hint_mono
    linarith [hRR_sum, hint_mono]
  refine ⟨?_, ?_⟩
  · -- Part 1: Choose optimal b for asymmetricRWBound!
    obtain ⟨b, hb⟩ := exists_weingarten_param_eq_asymmetricRWBound m hlam hkm hkp
    have hm_b := hmaster_b b
    rw [hb] at hm_b
    have hlhs_nn :
        0 ≤ G.lamOne * b ^ 2 *
          (∑ i : Fin (m + 2),
            G.surf.eval
              (fun p : G.S.carrier =>
                (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2)
              (hfnu_centered_sq_cont i)) := by
      refine mul_nonneg (mul_nonneg (le_of_lt G.hLamOnePos) (sq_nonneg b)) ?_
      refine Finset.sum_nonneg (fun i _ => ?_)
      exact G.surf.nonneg_of_pointwise _ (hfnu_centered_sq_cont i) (fun _ => sq_nonneg _)
    have hrhs_nn :
        0 ≤ (lam *
          (asymmetricRWBound m lam km kp -
            (((m : ℝ) - 2) + G.lamOne - lam +
              (4 * lam) / ((m : ℝ) + lam - G.lamOne)))) *
          G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) :=
      le_trans hlhs_nn hm_b
    have h1 : 0 ≤ lam *
        (asymmetricRWBound m lam km kp -
          (((m : ℝ) - 2) + G.lamOne - lam + (4 * lam) / ((m : ℝ) + lam - G.lamOne))) :=
      nonneg_of_mul_nonneg_left hrhs_nn hL2Pos
    have h2 : 0 ≤ asymmetricRWBound m lam km kp -
        (((m : ℝ) - 2) + G.lamOne - lam + (4 * lam) / ((m : ℝ) + lam - G.lamOne)) :=
      nonneg_of_mul_nonneg_right h1 hlam
    linarith
  · -- Part 2: When f ⊥ V_ν (cnu i = 0 for all i), ∑_i ∫ (f ν_i)² = ∫ f²!
    intro hOrthNu
    let b0 : ℝ := (kp - km) / 2
    have hm_b0 := hmaster_b b0
    have hsum_fnu2 :
        (∑ i : Fin (m + 2),
          G.surf.eval
            (fun p : G.S.carrier =>
              (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2)
            (hfnu_centered_sq_cont i)) =
        G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) := by
      rw [← G.surf.eval_finset_univ
        (fun i (p : G.S.carrier) =>
          (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2)
        hfnu_centered_sq_cont]
      refine G.surf.eval_congr _ (cont_sq hf_cont) (fun p => ?_)
      have hreg := G.S.hRegular p.1 p.2.1 p.2.2
      have hnu_norm := (sphereUnitNormal_normSq_and_orth G.S.Phi p.2.1 hreg).1
      have hi_eq : ∀ i : Fin (m + 2),
          (f.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i - cnu i) ^ 2 =
          (f.val p.1) ^ 2 * (sphereUnitNormalVec G.S.Phi p.1 i) ^ 2 := by
        intro i
        dsimp [cnu]
        rw [hOrthNu i, zero_div, sub_zero]; ring
      rw [Finset.sum_congr rfl (fun i _ => hi_eq i), ← Finset.mul_sum]
      change (f.val p.1) ^ 2 * vecNormSq (sphereUnitNormalVec G.S.Phi p.1) = (f.val p.1) ^ 2
      rw [hnu_norm, mul_one]
    rw [hsum_fnu2] at hm_b0
    have hmax_b0 : max (km ^ 2 + 2 * b0 * km) (kp ^ 2 - 2 * b0 * kp) = km * kp := by
      have h1 : km ^ 2 + 2 * b0 * km = km * kp := by dsimp [b0]; ring
      have h2 : kp ^ 2 - 2 * b0 * kp = km * kp := by dsimp [b0]; ring
      rw [h1, h2, max_self]
    rw [hmax_b0] at hm_b0
    have hdiff_nn :
        0 ≤ (lam *
            ((2 * km * kp + ((1 + ((m : ℝ) * km * kp - G.lamOne) / lam) / 4) * (kp - km) ^ 2) -
              (((m : ℝ) - 2) + G.lamOne - lam +
                (4 * lam) / ((m : ℝ) + lam - G.lamOne)))) *
          G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) := by
      have hid :
          (lam *
            ((2 * (km * kp) + b0 ^ 2 * (1 + ((m : ℝ) * km * kp) / lam)) -
              (((m : ℝ) - 2) + G.lamOne - lam +
                (4 * lam) / ((m : ℝ) + lam - G.lamOne)))) *
            G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) -
          G.lamOne * b0 ^ 2 *
            G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) =
          (lam *
            ((2 * km * kp + ((1 + ((m : ℝ) * km * kp - G.lamOne) / lam) / 4) * (kp - km) ^ 2) -
              (((m : ℝ) - 2) + G.lamOne - lam +
                (4 * lam) / ((m : ℝ) + lam - G.lamOne)))) *
            G.surf.eval (fun p : G.S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) := by
        dsimp [b0]; field_simp [ne_of_gt hlam]; ring
      linarith [hm_b0, hid]
    have h1 := nonneg_of_mul_nonneg_left hdiff_nn hL2Pos
    have h2 := nonneg_of_mul_nonneg_right h1 hlam
    linarith

/-- **Conditional General Asymmetric Variable-Curvature Yau First-Eigenvalue Pinching & Pointwise
Multiplicity Rigidity**:
Conditionally on `G : SmoothMinimalHypersurfaceSpectralGeometry m` and the Choi-Wang lower bound
`hChoiWang : (m : ℝ) / 2 < G.lamOne` (Choi-Wang 1983), under asymmetric signed principal-curvature
bounds `[-km, kp]` (`0 ≤ km`, `0 ≤ kp`) satisfying `asymmetricRWBound m ((m : ℝ) / 2) km kp ≤ (m : ℝ)`:
1. **First-eigenvalue equality**: if `G.lamOne` is attained by a `C³` eigenfunction `f1` that is
   non-zero at some point of `G.S.carrier`, then `G.lamOne = (m : ℝ)`.
2. **Pointwise first-eigenspace multiplicity rigidity**: when `G.lamOne = (m : ℝ)`, every `C³`
   eigenfunction `f` at eigenvalue `m` (`Δ_Σ f + m f = 0`) orthogonal to coordinate functions `V_X`
   (`∀ i, ∫_Σ f x_i = 0`) vanishes **pointwise** at every `p : G.S.carrier` (`ker(-Δ_Σ - m) = V_X`). -/
theorem asymmetric_variableCurvature_yau_pinching {m : ℕ}
    (G : SmoothMinimalHypersurfaceSpectralGeometry m)
    {km kp : ℝ} (hkm : 0 ≤ km) (hkp : 0 ≤ kp)
    (hChoiWang : (m : ℝ) / 2 < G.lamOne)
    (hPinch : asymmetricRWBound m ((m : ℝ) / 2) km kp ≤ (m : ℝ))
    (hCurvLow : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        -km * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry G.S.Phi x i j * u j) ≤
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry G.S.Phi x i j * u j)
    (hCurvHigh : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry G.S.Phi x i j * u j) ≤
        kp * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry G.S.Phi x i j * u j)) :
    ((∃ f1 : ThriceDiffAmbientFunction (m + 2),
        (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
          minimalSurfaceLaplaceBeltrami G.S.Phi f1.toTwiceDiffAmbientFunction x +
            G.lamOne * f1.toTwiceDiffAmbientFunction.val x = 0) ∧
        (∃ p : G.S.carrier, f1.toTwiceDiffAmbientFunction.val p.1 ≠ 0)) →
      G.lamOne = (m : ℝ)) ∧
    (G.lamOne = (m : ℝ) →
      ∀ f : ThriceDiffAmbientFunction (m + 2),
        (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
          minimalSurfaceLaplaceBeltrami G.S.Phi f.toTwiceDiffAmbientFunction x +
            (m : ℝ) * f.toTwiceDiffAmbientFunction.val x = 0) →
        (∀ i : Fin (m + 2),
          G.surf.eval (fun p : G.S.carrier => f.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
            (cont_mul (cont_carrier_val G.S f.toTwiceDiffAmbientFunction)
              (cont_carrier_coord G.S i)) = 0) →
        ∀ p : G.S.carrier, f.toTwiceDiffAmbientFunction.val p.1 = 0) := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast G.S.hDim
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  refine ⟨?_, ?_⟩
  · rintro ⟨f1, hEig1, hNe1⟩
    have hPos1 :
        0 < G.surf.eval
          (fun p : G.S.carrier => (f1.toTwiceDiffAmbientFunction.val p.1) ^ 2)
          (cont_sq (cont_carrier_val G.S f1.toTwiceDiffAmbientFunction)) :=
      G.sq_integral_pos_of_exists_ne_zero (cont_carrier_val G.S f1.toTwiceDiffAmbientFunction) hNe1
    by_contra hne_m
    have hOrth1 : ∀ i : Fin (m + 2),
        G.surf.eval (fun p : G.S.carrier => f1.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
          (cont_mul (cont_carrier_val G.S f1.toTwiceDiffAmbientFunction)
            (cont_carrier_coord G.S i)) = 0 :=
      (derived_eigenfunction_energy_and_coord_orthogonality G f1.toTwiceDiffAmbientFunction hEig1).2.2
        hne_m
    have hmaster :=
      (asymmetric_rayleigh_weingarten_master_inequality
        G f1 G.hLamOnePos hkm hkp hEig1 hPos1 hOrth1 hCurvLow hCurvHigh).1
    have hanti := asymmetricRWBound_anti_lam m hm2_pos (le_of_lt hChoiWang) hkm hkp
    have hlhs_gt :
        (m : ℝ) < ((m : ℝ) - 2) + G.lamOne - G.lamOne +
          (4 * G.lamOne) / ((m : ℝ) + G.lamOne - G.lamOne) := by
      have hsimp :
          ((m : ℝ) - 2) + G.lamOne - G.lamOne +
            (4 * G.lamOne) / ((m : ℝ) + G.lamOne - G.lamOne) =
          (m : ℝ) - 2 + (4 * G.lamOne) / (m : ℝ) := by ring
      rw [hsimp]
      have hdiv_gt : 2 < (4 * G.lamOne) / (m : ℝ) := by
        rw [lt_div_iff₀ hm_pos]; linarith
      linarith
    linarith [hmaster, hanti, hPinch, hlhs_gt]
  · intro hlam_eq f hEig_m hOrth_m p
    by_contra hp_ne
    have hpos :
        0 < G.surf.eval
          (fun q : G.S.carrier => (f.toTwiceDiffAmbientFunction.val q.1) ^ 2)
          (cont_sq (cont_carrier_val G.S f.toTwiceDiffAmbientFunction)) :=
      G.sq_integral_pos_of_exists_ne_zero
        (cont_carrier_val G.S f.toTwiceDiffAmbientFunction) ⟨p, hp_ne⟩
    have hmaster :=
      (asymmetric_rayleigh_weingarten_master_inequality
        G f hm_pos hkm hkp hEig_m hpos hOrth_m hCurvLow hCurvHigh).1
    have hanti := asymmetricRWBound_anti_lam m hm2_pos (by linarith : (m : ℝ) / 2 ≤ (m : ℝ)) hkm hkp
    rw [hlam_eq] at hmaster
    have hlhs_m :
        ((m : ℝ) - 2) + (m : ℝ) - (m : ℝ) +
          (4 * (m : ℝ)) / ((m : ℝ) + (m : ℝ) - (m : ℝ)) =
        (m : ℝ) + 2 := by
      field_simp [ne_of_gt hm_pos]; ring
    linarith [hmaster, hanti, hPinch, hlhs_m]

/-- **Flagship Theorem 3 — Every Clifford Curvature Profile `Σ_{p, m-p}` (`1 ≤ p ≤ m - 1`, `m ≥ 3`)
Lies Strictly Inside the Asymmetric Yau Pinching Domain**:
1. For every `m ≥ 3` and `1 ≤ p ≤ m - 1`, the Clifford principal-curvature profile
   `km = √((m - p) / p)`, `kp = √(p / (m - p))` satisfies
   `asymmetricRWBound m ((m : ℝ) / 2) km kp ≤ (m : ℝ) - ((m : ℝ)² - 4) / (4 ((m : ℝ) - 1)) < (m : ℝ)`.
2. By contrast, at `p = 1` (`Σ_{1, m-1}`), Ruihan Chen's symmetric 2-vector penalty
   `2 * max(km², kp²) = 2 (m - 1)` strictly exceeds `m` for every `m ≥ 3`. -/
theorem clifford_profiles_strictly_inside_asymmetric_pinching {m : ℕ} (hm : 3 ≤ m) :
    (∀ p : ℕ, 1 ≤ p → p ≤ m - 1 →
      let km := Real.sqrt (((m : ℝ) - (p : ℝ)) / (p : ℝ))
      let kp := Real.sqrt ((p : ℝ) / ((m : ℝ) - (p : ℝ)))
      asymmetricRWBound m ((m : ℝ) / 2) km kp ≤
        (m : ℝ) - ((m : ℝ) ^ 2 - 4) / (4 * ((m : ℝ) - 1)) ∧
      (m : ℝ) - ((m : ℝ) ^ 2 - 4) / (4 * ((m : ℝ) - 1)) < (m : ℝ)) ∧
    ((m : ℝ) <
      2 * max ((Real.sqrt ((m : ℝ) - 1)) ^ 2) ((1 / Real.sqrt ((m : ℝ) - 1)) ^ 2)) := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) / 2 := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  refine ⟨?_, ?_⟩
  · intro p hp1 hpm1
    dsimp only
    set km := Real.sqrt (((m : ℝ) - (p : ℝ)) / (p : ℝ))
    set kp := Real.sqrt ((p : ℝ) / ((m : ℝ) - (p : ℝ)))
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    have hp_le : (p : ℝ) ≤ (m : ℝ) - 1 := by
      have h1 : p + 1 ≤ m := by omega
      have h2 : (p : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hmp_pos : (0 : ℝ) < (m : ℝ) - (p : ℝ) := by linarith
    have hkm_nn : 0 ≤ km := Real.sqrt_nonneg _
    have hkp_nn : 0 ≤ kp := Real.sqrt_nonneg _
    have hkm_sq : km ^ 2 = ((m : ℝ) - (p : ℝ)) / (p : ℝ) :=
      Real.sq_sqrt (div_nonneg (le_of_lt hmp_pos) (le_of_lt hp_pos))
    have hkp_sq : kp ^ 2 = (p : ℝ) / ((m : ℝ) - (p : ℝ)) :=
      Real.sq_sqrt (div_nonneg (le_of_lt hp_pos) (le_of_lt hmp_pos))
    have hprod_one : km * kp = 1 := by
      dsimp [km, kp]
      rw [← Real.sqrt_mul (div_nonneg (le_of_lt hmp_pos) (le_of_lt hp_pos))]
      have hmul : (((m : ℝ) - (p : ℝ)) / (p : ℝ)) * ((p : ℝ) / ((m : ℝ) - (p : ℝ))) = 1 := by
        field_simp [ne_of_gt hp_pos, ne_of_gt hmp_pos]
      rw [hmul, Real.sqrt_one]
    have h2prod : 2 * km * kp = 2 * (1 : ℝ) := by
      calc 2 * km * kp = 2 * (km * kp) := by ring
        _ = 2 * (1 : ℝ) := by rw [hprod_one]
    have hm_prod : (m : ℝ) * km * kp = (m : ℝ) := by
      calc (m : ℝ) * km * kp = (m : ℝ) * (km * kp) := by ring
        _ = (m : ℝ) := by rw [hprod_one]; ring
    have hbal := asymmetricRWBound_le_balanced m hm2_pos hkm_nn hkp_nn
    have hM_eq : (1 + ((m : ℝ) * km * kp) / ((m : ℝ) / 2)) / 4 = (3 / 4 : ℝ) := by
      rw [hm_prod]; field_simp [ne_of_gt hm2_pos]; ring
    have hdiff_sq :
        (kp - km) ^ 2 = ((m : ℝ) - (p : ℝ)) / (p : ℝ) + (p : ℝ) / ((m : ℝ) - (p : ℝ)) - 2 := by
      have : (kp - km) ^ 2 = km ^ 2 + kp ^ 2 - 2 * (km * kp) := by ring
      rw [this, hkm_sq, hkp_sq, hprod_one]; ring
    rw [hM_eq, h2prod, hdiff_sq] at hbal
    have hp_mp_ge : (m : ℝ) - 1 ≤ (p : ℝ) * ((m : ℝ) - (p : ℝ)) := by
      have hfac :
          (p : ℝ) * ((m : ℝ) - (p : ℝ)) - ((m : ℝ) - 1) =
            ((p : ℝ) - 1) * (((m : ℝ) - 1) - (p : ℝ)) := by ring
      have hnn : 0 ≤ ((p : ℝ) - 1) * (((m : ℝ) - 1) - (p : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hfrac_le :
        ((m : ℝ) - (p : ℝ)) / (p : ℝ) + (p : ℝ) / ((m : ℝ) - (p : ℝ)) ≤
          (m : ℝ) - 1 + 1 / ((m : ℝ) - 1) := by
      have hid1 :
          ((m : ℝ) - (p : ℝ)) / (p : ℝ) + (p : ℝ) / ((m : ℝ) - (p : ℝ)) =
            (m : ℝ) ^ 2 / ((p : ℝ) * ((m : ℝ) - (p : ℝ))) - 2 := by
        field_simp [ne_of_gt hp_pos, ne_of_gt hmp_pos]; ring
      have hid2 :
          (m : ℝ) - 1 + 1 / ((m : ℝ) - 1) = (m : ℝ) ^ 2 / ((m : ℝ) - 1) - 2 := by
        field_simp [ne_of_gt hm1_pos]; ring
      rw [hid1, hid2]
      have hdiv_le :
          (m : ℝ) ^ 2 / ((p : ℝ) * ((m : ℝ) - (p : ℝ))) ≤ (m : ℝ) ^ 2 / ((m : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by positivity) hm1_pos hp_mp_ge
      linarith
    have hrhs_eq :
        2 * (1 : ℝ) + (3 / 4 : ℝ) * ((m : ℝ) - 1 + 1 / ((m : ℝ) - 1) - 2) =
          (m : ℝ) - ((m : ℝ) ^ 2 - 4) / (4 * ((m : ℝ) - 1)) := by
      field_simp [ne_of_gt hm1_pos]; ring
    have hmargin_pos : 0 < ((m : ℝ) ^ 2 - 4) / (4 * ((m : ℝ) - 1)) := by
      refine div_pos ?_ (by positivity)
      have : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      linarith
    exact ⟨by linarith, by linarith⟩
  · have hs_sq : (Real.sqrt ((m : ℝ) - 1)) ^ 2 = (m : ℝ) - 1 :=
      Real.sq_sqrt (le_of_lt hm1_pos)
    have hle_max : (m : ℝ) - 1 ≤ max ((Real.sqrt ((m : ℝ) - 1)) ^ 2)
        ((1 / Real.sqrt ((m : ℝ) - 1)) ^ 2) := by
      rw [hs_sq]; exact le_max_left _ _
    linarith

/-- **Flagship Theorem 4 — Linear Growth of Higher Eigenvalues Under Clifford `Σ_{1, m-1}` Pinching**:
On `G : SmoothMinimalHypersurfaceSpectralGeometry m` with `G.lamOne = (m : ℝ)` and asymmetric
principal-curvature bounds `[-√(m - 1), 1 / √(m - 1)]` (satisfied in particular on
`cliffordMinimalHypersurface m hm` by `clifford_shapeOperator_asymmetric_bounds`), every `C³`
higher eigenfunction `f3` (`Δ_Σ f + λ f = 0`, `λ ≥ m`, `0 < ∫_Σ f²`, `∀ i, ∫_Σ f x_i = 0`) satisfies:
1. `(3 / 2 : ℝ) * (m : ℝ) + 1 ≤ lam` (with strict `<` whenever `3 ≤ m`, growing linearly with `m`
   vs. Ruihan Chen's dimension-independent constant `2 (m + 1 - (m - 1)) = 4`).
2. If in addition `f ⊥ V_ν` (`∀ i, ∫_Σ f ν_i = 0`), then
   `(7 * (m : ℝ)² - 4 * (m : ℝ) - 4) / (4 * ((m : ℝ) - 1)) ≤ lam`. -/
theorem asymmetric_higher_eigenvalue_linear_growth {m : ℕ}
    (G : SmoothMinimalHypersurfaceSpectralGeometry m)
    (hlamOne : G.lamOne = (m : ℝ))
    (f3 : ThriceDiffAmbientFunction (m + 2))
    {lam : ℝ} (hlam_ge : (m : ℝ) ≤ lam)
    (hEigen : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami G.S.Phi f3.toTwiceDiffAmbientFunction x +
        lam * f3.toTwiceDiffAmbientFunction.val x = 0)
    (hL2Pos : 0 < G.surf.eval
      (fun p : G.S.carrier => (f3.toTwiceDiffAmbientFunction.val p.1) ^ 2)
      (cont_sq (cont_carrier_val G.S f3.toTwiceDiffAmbientFunction)))
    (hOrthX : ∀ i : Fin (m + 2),
      G.surf.eval (fun p : G.S.carrier => f3.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
        (cont_mul (cont_carrier_val G.S f3.toTwiceDiffAmbientFunction)
          (cont_carrier_coord G.S i)) = 0)
    (hCurvLow : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        -(Real.sqrt ((m : ℝ) - 1)) * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry G.S.Phi x i j * u j) ≤
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry G.S.Phi x i j * u j)
    (hCurvHigh : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → G.S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry G.S.Phi x i j * u j) ≤
        (1 / Real.sqrt ((m : ℝ) - 1)) * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry G.S.Phi x i j * u j)) :
    ((3 / 2 : ℝ) * (m : ℝ) + 1 ≤ lam ∧
      (3 ≤ m → (3 / 2 : ℝ) * (m : ℝ) + 1 < lam)) ∧
    ((∀ i : Fin (m + 2),
        G.surf.eval
          (fun p : G.S.carrier =>
            f3.toTwiceDiffAmbientFunction.val p.1 * sphereUnitNormalVec G.S.Phi p.1 i)
          (cont_mul (cont_carrier_val G.S f3.toTwiceDiffAmbientFunction)
            (continuous_on_carrier_of_regularOpenSet G.S
              ((ambient_basic_hasContPartialsOn G.S.Phi).2.2.1 i).1)) = 0) →
      (7 * (m : ℝ) ^ 2 - 4 * (m : ℝ) - 4) / (4 * ((m : ℝ) - 1)) ≤ lam) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast G.S.hDim
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hs_pos : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
  have hs_ne : Real.sqrt ((m : ℝ) - 1) ≠ 0 := ne_of_gt hs_pos
  have hs_sq : (Real.sqrt ((m : ℝ) - 1)) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (le_of_lt hm1_pos)
  have hlam_pos : 0 < lam := by linarith
  let km := Real.sqrt ((m : ℝ) - 1)
  let kp := 1 / Real.sqrt ((m : ℝ) - 1)
  have hkm_nn : 0 ≤ km := le_of_lt hs_pos
  have hkp_nn : 0 ≤ kp := by dsimp [kp]; positivity
  have hprod : km * kp = 1 := by dsimp [km, kp]; field_simp [hs_ne]
  have h2prod : 2 * km * kp = 2 * (1 : ℝ) := by
    calc 2 * km * kp = 2 * (km * kp) := by ring
      _ = 2 * (1 : ℝ) := by rw [hprod]
  have hm_prod : (m : ℝ) * km * kp = (m : ℝ) := by
    calc (m : ℝ) * km * kp = (m : ℝ) * (km * kp) := by ring
      _ = (m : ℝ) := by rw [hprod]; ring
  have hdiff_sq : (kp - km) ^ 2 = ((m : ℝ) - 2) ^ 2 / ((m : ℝ) - 1) := by
    dsimp [km, kp]
    have : (1 / Real.sqrt ((m : ℝ) - 1) - Real.sqrt ((m : ℝ) - 1)) ^ 2 =
        1 / (Real.sqrt ((m : ℝ) - 1)) ^ 2 + (Real.sqrt ((m : ℝ) - 1)) ^ 2 - 2 := by
      field_simp [hs_ne]; ring
    rw [this, hs_sq]; field_simp [ne_of_gt hm1_pos]; ring
  obtain ⟨hmaster1, hmaster2⟩ :=
    asymmetric_rayleigh_weingarten_master_inequality
      G f3 hlam_pos hkm_nn hkp_nn hEigen hL2Pos hOrthX hCurvLow hCurvHigh
  have hlhs_simp :
      ((m : ℝ) - 2) + G.lamOne - lam + (4 * lam) / ((m : ℝ) + lam - G.lamOne) =
        2 * (m : ℝ) + 2 - lam := by
    rw [hlamOne]; field_simp [ne_of_gt hlam_pos]; ring
  rw [hlhs_simp] at hmaster1 hmaster2
  refine ⟨?_, ?_⟩
  · have hbal := asymmetricRWBound_le_balanced m hlam_pos hkm_nn hkp_nn
    have hineq : 2 * (m : ℝ) + 2 - lam ≤
        2 * (1 : ℝ) + ((1 + (m : ℝ) / lam) / 4) * (((m : ℝ) - 2) ^ 2 / ((m : ℝ) - 1)) := by
      rw [hm_prod, h2prod, hdiff_sq] at hbal
      linarith [hmaster1, hbal]
    have hden_pos : 0 < 4 * ((m : ℝ) - 1) * lam := by positivity
    have hquad_nn :
        0 ≤ 4 * ((m : ℝ) - 1) * lam ^ 2 -
          (7 * (m : ℝ) ^ 2 - 4 * (m : ℝ) - 4) * lam +
          (m : ℝ) * ((m : ℝ) - 2) ^ 2 := by
      have hid :
          (2 * (1 : ℝ) + ((1 + (m : ℝ) / lam) / 4) * (((m : ℝ) - 2) ^ 2 / ((m : ℝ) - 1)) -
            (2 * (m : ℝ) + 2 - lam)) * (4 * ((m : ℝ) - 1) * lam) =
          4 * ((m : ℝ) - 1) * lam ^ 2 -
            (7 * (m : ℝ) ^ 2 - 4 * (m : ℝ) - 4) * lam +
            (m : ℝ) * ((m : ℝ) - 2) ^ 2 := by
        field_simp [ne_of_gt hlam_pos, ne_of_gt hm1_pos]; ring
      have hm0 :
          0 ≤ (2 * (1 : ℝ) + ((1 + (m : ℝ) / lam) / 4) * (((m : ℝ) - 2) ^ 2 / ((m : ℝ) - 1)) -
            (2 * (m : ℝ) + 2 - lam)) * (4 * ((m : ℝ) - 1) * lam) :=
        mul_nonneg (by linarith) (le_of_lt hden_pos)
      linarith
    -- Exact Lagrange quadratic interpolation on `[m, (3/2) m + 1]` (width `(m + 2)/2 > 0`):
    have hconv_id :
        (((m : ℝ) + 2) / 2) *
          (4 * ((m : ℝ) - 1) * lam ^ 2 -
            (7 * (m : ℝ) ^ 2 - 4 * (m : ℝ) - 4) * lam +
            (m : ℝ) * ((m : ℝ) - 2) ^ 2) -
        4 * ((m : ℝ) - 1) * (((m : ℝ) + 2) / 2) *
          (lam - (m : ℝ)) * (lam - ((3 / 2 : ℝ) * (m : ℝ) + 1)) =
        -((2 * (m : ℝ) * ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 4)) *
            (((3 / 2 : ℝ) * (m : ℝ) + 1) - lam)) -
          (((m : ℝ) * ((m : ℝ) - 2) * ((m : ℝ) + 6)) / 2) * (lam - (m : ℝ)) := by
      ring
    have hw_pos : 0 < ((m : ℝ) + 2) / 2 := by linarith
    have hc0_pos : 0 < 2 * (m : ℝ) * ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 4) := by nlinarith
    have hwQ_nn :
        0 ≤ (((m : ℝ) + 2) / 2) *
          (4 * ((m : ℝ) - 1) * lam ^ 2 -
            (7 * (m : ℝ) ^ 2 - 4 * (m : ℝ) - 4) * lam +
            (m : ℝ) * ((m : ℝ) - 2) ^ 2) :=
      mul_nonneg (le_of_lt hw_pos) hquad_nn
    constructor
    · by_contra hlt
      have hlt' : lam < (3 / 2 : ℝ) * (m : ℝ) + 1 := lt_of_not_ge hlt
      have h1 :
          4 * ((m : ℝ) - 1) * (((m : ℝ) + 2) / 2) *
            (lam - (m : ℝ)) * (lam - ((3 / 2 : ℝ) * (m : ℝ) + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (by positivity) (le_of_lt hw_pos)) (by linarith))
          (by linarith)
      have h2 :
          0 < (2 * (m : ℝ) * ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 4)) *
            (((3 / 2 : ℝ) * (m : ℝ) + 1) - lam) :=
        mul_pos hc0_pos (by linarith)
      have h3 :
          0 ≤ (((m : ℝ) * ((m : ℝ) - 2) * ((m : ℝ) + 6)) / 2) * (lam - (m : ℝ)) :=
        mul_nonneg
          (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
            (by norm_num))
          (by linarith)
      linarith [hwQ_nn, hconv_id, h1, h2, h3]
    · intro hm3
      have hm3R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      by_contra hle
      have hle' : lam ≤ (3 / 2 : ℝ) * (m : ℝ) + 1 := le_of_not_gt hle
      have h1 :
          4 * ((m : ℝ) - 1) * (((m : ℝ) + 2) / 2) *
            (lam - (m : ℝ)) * (lam - ((3 / 2 : ℝ) * (m : ℝ) + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (by positivity) (le_of_lt hw_pos)) (by linarith))
          (by linarith)
      have hc1_pos : 0 < ((m : ℝ) * ((m : ℝ) - 2) * ((m : ℝ) + 6)) / 2 :=
        div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)
      rcases eq_or_lt_of_le hlam_ge with h_eq | hgt_m
      · have h2 :
            0 < (2 * (m : ℝ) * ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 4)) *
              (((3 / 2 : ℝ) * (m : ℝ) + 1) - lam) :=
          mul_pos hc0_pos (by linarith)
        have h3 :
            0 ≤ (((m : ℝ) * ((m : ℝ) - 2) * ((m : ℝ) + 6)) / 2) * (lam - (m : ℝ)) :=
          mul_nonneg (le_of_lt hc1_pos) (by linarith)
        linarith [hwQ_nn, hconv_id, h1, h2, h3]
      · have h2 :
            0 ≤ (2 * (m : ℝ) * ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 4)) *
              (((3 / 2 : ℝ) * (m : ℝ) + 1) - lam) :=
          mul_nonneg (le_of_lt hc0_pos) (by linarith)
        have h3 :
            0 < (((m : ℝ) * ((m : ℝ) - 2) * ((m : ℝ) + 6)) / 2) * (lam - (m : ℝ)) :=
          mul_pos hc1_pos (by linarith)
        linarith [hwQ_nn, hconv_id, h1, h2, h3]
  · intro hOrthNu
    have hm2 := hmaster2 hOrthNu
    rw [hm_prod, h2prod, hlamOne, sub_self, zero_div, add_zero, hdiff_sq] at hm2
    have hrhs_id :
        2 * (m : ℝ) + 2 - (2 * (1 : ℝ) + ((1 : ℝ) / 4) * (((m : ℝ) - 2) ^ 2 / ((m : ℝ) - 1))) =
          (7 * (m : ℝ) ^ 2 - 4 * (m : ℝ) - 4) / (4 * ((m : ℝ) - 1)) := by
      field_simp [ne_of_gt hm1_pos]; ring
    linarith

/-- **Minimal-Cone Boundary Pinching Regime Comparison (`km = (m - 1) kp`, `m km kp = (7 / 6) m`)**:
For every dimension `m ≥ 3`, the minimal-cone boundary principal-curvature pair
`km = √(((m - 1) * 7) / 6)`, `kp = √(7 / (6 * (m - 1)))` satisfies `km = ((m : ℝ) - 1) * kp`,
`(m : ℝ) * km * kp = (7 / 6 : ℝ) * (m : ℝ) > (m : ℝ)`,
`asymmetricRWBound m ((m : ℝ) / 2) km kp < (m : ℝ)`, and `(m : ℝ) < 2 * max (km ^ 2) (kp ^ 2)`
(comparing sufficient principal-curvature pinching regimes without asserting existence of new
closed minimal hypersurfaces attaining that bound). -/
theorem supercritical_variableCurvature_inside_asymmetric_pinching {m : ℕ} (hm : 3 ≤ m) :
    let km : ℝ := Real.sqrt ((((m : ℝ) - 1) * 7) / 6)
    let kp : ℝ := Real.sqrt (7 / (6 * ((m : ℝ) - 1)))
    0 < kp ∧
    km = ((m : ℝ) - 1) * kp ∧
    (m : ℝ) * km * kp = (7 / 6 : ℝ) * (m : ℝ) ∧
    (m : ℝ) < (m : ℝ) * km * kp ∧
    asymmetricRWBound m ((m : ℝ) / 2) km kp < (m : ℝ) ∧
    (m : ℝ) < 2 * max (km ^ 2) (kp ^ 2) := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) / 2 := by linarith
  dsimp only
  set km : ℝ := Real.sqrt ((((m : ℝ) - 1) * 7) / 6)
  set kp : ℝ := Real.sqrt (7 / (6 * ((m : ℝ) - 1)))
  have hkp_pos : 0 < kp := Real.sqrt_pos.mpr (by positivity)
  have hkm_nn : 0 ≤ km := Real.sqrt_nonneg _
  have hkp_nn : 0 ≤ kp := le_of_lt hkp_pos
  have hkm_sq : km ^ 2 = (((m : ℝ) - 1) * 7) / 6 := Real.sq_sqrt (by positivity)
  have hkp_sq : kp ^ 2 = 7 / (6 * ((m : ℝ) - 1)) := Real.sq_sqrt (by positivity)
  have hratio : km = ((m : ℝ) - 1) * kp := by
    have h1 : (((m : ℝ) - 1) * kp) ^ 2 = km ^ 2 := by
      rw [mul_pow, hkp_sq, hkm_sq]
      field_simp [ne_of_gt hm1_pos]
    have hnn_rhs : 0 ≤ ((m : ℝ) - 1) * kp := by positivity
    nlinarith [sq_nonneg (km - ((m : ℝ) - 1) * kp)]
  have hprod : km * kp = 7 / 6 := by
    rw [hratio]
    have : (((m : ℝ) - 1) * kp) * kp = ((m : ℝ) - 1) * kp ^ 2 := by ring
    rw [this, hkp_sq]
    field_simp [ne_of_gt hm1_pos]
  have hm_prod : (m : ℝ) * km * kp = (7 / 6 : ℝ) * (m : ℝ) := by
    calc (m : ℝ) * km * kp = (m : ℝ) * (km * kp) := by ring
      _ = (7 / 6 : ℝ) * (m : ℝ) := by rw [hprod]; ring
  have hbal := asymmetricRWBound_le_balanced m hm2_pos hkm_nn hkp_nn
  have hdiff_sq : (kp - km) ^ 2 = (7 / 6 : ℝ) * (((m : ℝ) - 2) ^ 2 / ((m : ℝ) - 1)) := by
    have : (kp - km) ^ 2 = km ^ 2 + kp ^ 2 - 2 * (km * kp) := by ring
    rw [this, hkm_sq, hkp_sq, hprod]
    field_simp [ne_of_gt hm1_pos]; ring
  have hM_eq : (1 + ((m : ℝ) * km * kp) / ((m : ℝ) / 2)) / 4 = (5 / 6 : ℝ) := by
    rw [hm_prod]; field_simp [ne_of_gt hm2_pos]; ring
  have h2prod : 2 * km * kp = 7 / 3 := by linarith [hprod]
  rw [h2prod, hM_eq, hdiff_sq] at hbal
  have hgap_pos :
      (7 / 3 : ℝ) + (5 / 6 : ℝ) * ((7 / 6 : ℝ) * (((m : ℝ) - 2) ^ 2 / ((m : ℝ) - 1))) <
        (m : ℝ) := by
    have hden_pos : 0 < 36 * ((m : ℝ) - 1) := by positivity
    have hid :
        ((m : ℝ) - ((7 / 3 : ℝ) + (5 / 6 : ℝ) *
          ((7 / 6 : ℝ) * (((m : ℝ) - 2) ^ 2 / ((m : ℝ) - 1))))) * (36 * ((m : ℝ) - 1)) =
        (m : ℝ) ^ 2 + 20 * (m : ℝ) - 56 := by
      field_simp [ne_of_gt hm1_pos]; ring
    have hquad_pos : 0 < (m : ℝ) ^ 2 + 20 * (m : ℝ) - 56 := by nlinarith
    nlinarith
  have hchen_viol : (m : ℝ) < 2 * max (km ^ 2) (kp ^ 2) := by
    have hle : (((m : ℝ) - 1) * 7) / 6 ≤ max (km ^ 2) (kp ^ 2) := by
      rw [← hkm_sq]; exact le_max_left _ _
    linarith
  exact ⟨hkp_pos, hratio, hm_prod, by linarith, lt_of_le_of_lt hbal hgap_pos, hchen_viol⟩



/-! ## Section 4: Intrinsic Coarea Realization & Choi-Wang-Free Bochner-Weingarten Pinching -/

/-- Effective two-sided minimal-cone tightening of any valid signed principal-curvature bounds
`[-km, kp]` (`0 ≤ km`, `0 ≤ kp`) at `x ∈ S.carrier` to
`[-min km ((m - 1) * kp), min kp ((m - 1) * km)]`. -/
theorem minimal_shapeOperator_effective_bounds_tighten {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {x : Fin (m + 2) → ℝ} (hx1 : vecNormSq x = 1) (hx0 : S.Phi.val x = 0)
    {km kp : ℝ} (hkm : 0 ≤ km) (hkp : 0 ≤ kp)
    (hLow : ∀ w : Fin (m + 2) → ℝ,
      -km * vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * w b) ≤
        ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * shapeOperatorEntry S.Phi x a b * w b)
    (hHigh : ∀ w : Fin (m + 2) → ℝ,
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), w a * shapeOperatorEntry S.Phi x a b * w b) ≤
        kp * vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * w b)) :
    let km_eff : ℝ := min km (((m : ℝ) - 1) * kp)
    let kp_eff : ℝ := min kp (((m : ℝ) - 1) * km)
    (∀ u : Fin (m + 2) → ℝ,
      -km_eff *
          vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * u b) ≤
        ∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * shapeOperatorEntry S.Phi x a b * u b) ∧
    (∀ u : Fin (m + 2) → ℝ,
      (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), u a * shapeOperatorEntry S.Phi x a b * u b) ≤
        kp_eff *
          vecNormSq (fun a => ∑ b : Fin (m + 2), tangentialProjectorEntry S.Phi x a b * u b)) := by
  obtain ⟨h1, h2⟩ := minimal_shapeOperator_asymmetric_cone_tightening S hx1 hx0
  have hLow2 := (h1 hkp hHigh).1
  have hHigh2 := (h2 hkm hLow).1
  refine ⟨fun u => ?_, fun u => ?_⟩
  · rcases le_total km (((m : ℝ) - 1) * kp) with hle | hge
    · simpa [min_eq_left hle] using hLow u
    · simpa [min_eq_right hge] using hLow2 u
  · rcases le_total kp (((m : ℝ) - 1) * km) with hle | hge
    · simpa [min_eq_left hle] using hHigh u
    · simpa [min_eq_right hge] using hHigh2 u

/-- Concrete realization of `SmoothMinimalHypersurfaceSpectralGeometry m` on **every** `C³`-defined
`S : EmbeddedMinimalSphereHypersurface m` (`0 < trueFirstEigenvalue S`) using the constructed
coarea Riemannian surface measure `minimalSurfaceRiemannianIntegral S` and true variational
infimum `trueFirstEigenvalue S`. -/
noncomputable def intrinsicMinimalSurfaceGeometry {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (Phi3 : ThriceDiffAmbientFunction (m + 2))
    (hPhi3 : Phi3.toTwiceDiffAmbientFunction = S.Phi)
    (hLamPos : 0 < trueFirstEigenvalue S) :
    SmoothMinimalHypersurfaceSpectralGeometry m where
  S := S
  Phi3 := Phi3
  hPhi3 := hPhi3
  surf := minimalSurfaceRiemannianIntegral S
  hVolPos := minimalSurfaceRiemannianIntegral_vol_pos S
  hFaithful := fun g hg hnn hz => minimalSurfaceRiemannianIntegral_faithful S g hg hnn hz
  lamOne := trueFirstEigenvalue S
  hLamOnePos := hLamPos
  hStokesDivZero := fun W DW hDW htan => minimalSurfaceRiemannianIntegral_stokes S W DW hDW htan
  hRayleighRitz := fun u du huCont hdu hmean =>
    trueFirstEigenvalue_rayleigh_ritz S u du huCont hdu hmean

/-- **Intrinsic Shifted Bochner-Codazzi Eigenvalue Inequality on `minimalSurfaceRiemannianIntegral S`**:
For every `S : EmbeddedMinimalSphereHypersurface m` (`Phi3.toTwiceDiffAmbientFunction = S.Phi`),
every non-zero `C³` eigenfunction `f3` at `0 < lam` under signed principal-curvature bounds
`[-km, kp]` (`0 ≤ km`, `0 ≤ kp`), and **every** real shift weight `beta ∈ ℝ`,
`(((m : ℝ) - 1) - max (km² + 2 * beta * km) (kp² - 2 * beta * kp)) * lam ≤`
`(((m : ℝ) - 1) / (m : ℝ)) * lam² + (m : ℝ) * km * kp * beta²`. -/
theorem intrinsic_shifted_bochner_codazzi_eigenvalue_inequality {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (Phi3 f3 : ThriceDiffAmbientFunction (m + 2))
    (hPhi3 : Phi3.toTwiceDiffAmbientFunction = S.Phi)
    {lam km kp : ℝ} (_hlam : 0 < lam) (hkm : 0 ≤ km) (hkp : 0 ≤ kp)
    (hEigen : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      minimalSurfaceLaplaceBeltrami S.Phi f3.toTwiceDiffAmbientFunction x +
        lam * f3.toTwiceDiffAmbientFunction.val x = 0)
    (hNe : ∃ p : S.carrier, f3.toTwiceDiffAmbientFunction.val p.1 ≠ 0)
    (hCurvLow : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        -km * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * u j) ≤
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry S.Phi x i j * u j)
    (hCurvHigh : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry S.Phi x i j * u j) ≤
        kp * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * u j))
    (beta : ℝ) :
    (((m : ℝ) - 1) - max (km ^ 2 + 2 * beta * km) (kp ^ 2 - 2 * beta * kp)) * lam ≤
      (((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 + (m : ℝ) * km * kp * beta ^ 2 := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast S.hDim
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  let f := f3.toTwiceDiffAmbientFunction
  let Bq : ℝ := max (km ^ 2 + 2 * beta * km) (kp ^ 2 - 2 * beta * kp)
  obtain ⟨DZ, hDZ_p, hDZ_id⟩ := pointwise_bochner_divergence_identity Phi3 f3 S hPhi3
  obtain ⟨DV₁, hDV₁_p, hDV₁_id⟩ := pointwise_codazzi_divergence_identity Phi3 S hPhi3 f
  let U := regularOpenSet S.Phi
  let W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ :=
    fun y i =>
      ambientBochnerField S.Phi f y i +
        (2 * beta) * (f.val y * ∑ c : Fin (m + 2),
          shapeOperatorEntry S.Phi y i c * tangentialGradVec S.Phi f y c)
  let DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
    fun y i j => DZ y i j + (2 * beta) * DV₁ y i j
  have hDW_p : ∀ i : Fin (m + 2),
      HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j) := by
    intro i
    have hc1 :
        HasContPartialsOn U
          (fun y => (2 * beta) * (f.val y * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi y i c * tangentialGradVec S.Phi f y c))
          (fun y j => 0 * (f.val y * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi y i c * tangentialGradVec S.Phi f y c) +
            (2 * beta) * DV₁ y i j) := by
      obtain ⟨_, ⟨dA, hdA0⟩, _⟩ := thriceDiff_normal_shape_meanCurv_hasContPartialsOn Phi3
      rw [hPhi3] at hdA0
      have hV1_c : ContinuousOn
          (fun y => f.val y * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi y i c * tangentialGradVec S.Phi f y c) U :=
        f.continuous_val.continuousOn.mul
          (continuousOn_finsetSum Finset.univ (fun c _ =>
            (hdA0 i c).1.mul (tangentialGradVec_hasContPartialsOn S.Phi f c).1))
      exact (HasContPartialsOn.const U (2 * beta)).mul continuousOn_const hV1_c (hDV₁_p i)
    have hc1' :
        HasContPartialsOn U
          (fun y => (2 * beta) * (f.val y * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi y i c * tangentialGradVec S.Phi f y c))
          (fun y j => (2 * beta) * DV₁ y i j) :=
      ⟨fun j => by simpa [zero_mul, zero_add] using hc1.grad_contOn j,
       fun y hy u => by simpa [zero_mul, zero_add] using hc1.hasDerivAt_line y hy u⟩
    exact (hDZ_p i).add hc1'
  have hW_tan : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ i : Fin (m + 2),
        (∑ j : Fin (m + 2), tangentialProjectorEntry S.Phi x i j * W x j) = W x i := by
    intro x hx1 hx0 i
    obtain ⟨htanZ, _⟩ := hDZ_id x hx1 hx0
    obtain ⟨htanV1, _, _⟩ := hDV₁_id x hx1 hx0
    dsimp [W]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h2 :
        (∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * ((2 * beta) * (f.val x * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi x j c * tangentialGradVec S.Phi f x c))) =
        (2 * beta) * (f.val x * ∑ c : Fin (m + 2),
          shapeOperatorEntry S.Phi x i c * tangentialGradVec S.Phi f x c) := by
      have hp : ∀ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * ((2 * beta) * (f.val x * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi x j c * tangentialGradVec S.Phi f x c)) =
          (2 * beta) * (tangentialProjectorEntry S.Phi x i j * (f.val x * ∑ c : Fin (m + 2),
            shapeOperatorEntry S.Phi x j c * tangentialGradVec S.Phi f x c)) := fun _ => by ring
      rw [Finset.sum_congr rfl (fun j _ => hp j), ← Finset.mul_sum, htanV1 i]
    rw [htanZ i, h2]
  have hpt :
      ∀ p : S.carrier,
        (((m : ℝ) - 1) - Bq) * vecNormSq (tangentialGradVec S.Phi f p.1) -
          ((((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 + (m : ℝ) * km * kp * beta ^ 2) *
            (f.val p.1) ^ 2 ≤
        tangentialDivExpr S.Phi DW p.1 := by
    intro p
    let x : Fin (m + 2) → ℝ := p.1
    have hx1 : vecNormSq x = 1 := p.2.1
    have hx0 : S.Phi.val x = 0 := p.2.2
    have hreg : 0 < vecNormSq (sphereGradientVec S.Phi x) := S.hRegular x hx1 hx0
    let P := tangentialProjectorEntry S.Phi x
    let g := tangentialGradVec S.Phi f x
    let H := minimalSurfaceHessianEntry S.Phi f x
    let Dg := tangentialJacobianEntry S.Phi (ambientGradJacobian S.Phi f) x
    obtain ⟨_, _, _, hPidem, _⟩ := tangentialProjector_basic_props S.Phi hx1 hreg
    have hDg_frob :
        matFrobSq Dg =
          matFrobSq H +
            vecNormSq (fun a => ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi x a c * g c) +
            vecNormSq g :=
      (pointwise_trial_field_jacobian_identities S f hx1 hx0).2.2.2.2.2.2.2.2.1
    have hdivZ := (hDZ_id x hx1 hx0).2
    have hdivV1 := (hDV₁_id x hx1 hx0).2.1
    have hLap : minimalSurfaceLaplaceBeltrami S.Phi f x = -lam * f.val x := by
      linarith [hEigen x hx1 hx0]
    have hdivW :
        tangentialDivExpr S.Phi DW x =
          tangentialDivExpr S.Phi DZ x + (2 * beta) * tangentialDivExpr S.Phi DV₁ x := by
      unfold tangentialDivExpr; dsimp [DW]
      have hp : ∀ i j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * (DZ x i j + (2 * beta) * DV₁ x i j) =
            tangentialProjectorEntry S.Phi x i j * DZ x i j +
              (2 * beta) * (tangentialProjectorEntry S.Phi x i j * DV₁ x i j) := fun _ _ => by ring
      simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs := pointwise_shifted_hessian_trace_cauchy_schwarz S f hx1 hx0 beta
    rw [hLap] at hcs
    have hcs_div :
        (lam ^ 2 / (m : ℝ)) * (f.val x) ^ 2 ≤
          matFrobSq H +
            2 * beta * f.val x * matDot H (shapeOperatorEntry S.Phi x) +
            beta ^ 2 * (f.val x) ^ 2 * shapeOperatorFrobSq S.Phi x := by
      have h1 : (lam ^ 2 * (f.val x) ^ 2) / (m : ℝ) ≤
          matFrobSq H +
            2 * beta * f.val x * matDot H (shapeOperatorEntry S.Phi x) +
            beta ^ 2 * (f.val x) ^ 2 * shapeOperatorFrobSq S.Phi x := by
        rw [div_le_iff₀ hm_pos]
        have : (-lam * f.val x) ^ 2 = lam ^ 2 * (f.val x) ^ 2 := by ring
        linarith
      have : (lam ^ 2 / (m : ℝ)) * (f.val x) ^ 2 = (lam ^ 2 * (f.val x) ^ 2) / (m : ℝ) := by ring
      linarith
    obtain ⟨hAfrob_le, hAquad_le⟩ :=
      asymmetric_shapeOperator_frob_and_quadratic_bounds S hx1 hx0 hkm hkp
        (hCurvLow x hx1 hx0) (hCurvHigh x hx1 hx0)
    have hPg : ∀ i : Fin (m + 2), (∑ j : Fin (m + 2), P i j * g j) = g i := by
      intro i
      dsimp [g]; unfold tangentialGradVec
      have h1 :
          (∑ j : Fin (m + 2), P i j * ∑ c : Fin (m + 2), P j c * f.grad x c) =
            ∑ c : Fin (m + 2), (∑ j : Fin (m + 2), P i j * P j c) * f.grad x c := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1]; refine Finset.sum_congr rfl (fun c _ => by rw [hPidem i c])
    have hPg_norm :
        vecNormSq (fun i => ∑ j : Fin (m + 2), P i j * g j) = vecNormSq g := by
      unfold vecNormSq; refine Finset.sum_congr rfl (fun i _ => by dsimp only; rw [hPg i])
    have hAq_g := hAquad_le beta g
    change vecNormSq (fun i => ∑ c, shapeOperatorEntry S.Phi x i c * g c) -
        2 * beta * (∑ i, ∑ c, g i * shapeOperatorEntry S.Phi x i c * g c) ≤
      Bq * vecNormSq (fun i => ∑ j, P i j * g j) at hAq_g
    rw [hPg_norm] at hAq_g
    have hb2_Afrob :
        beta ^ 2 * (f.val x) ^ 2 * shapeOperatorFrobSq S.Phi x ≤
          ((m : ℝ) * km * kp * beta ^ 2) * (f.val x) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hAfrob_le (mul_nonneg (sq_nonneg beta) (sq_nonneg (f.val x)))
      linarith
    have hdivZ' :
        tangentialDivExpr S.Phi DZ x =
          matFrobSq H + ((m : ℝ) - 1) * vecNormSq g -
            vecNormSq (fun a => ∑ c : Fin (m + 2), shapeOperatorEntry S.Phi x a c * g c) -
            lam ^ 2 * (f.val x) ^ 2 := by
      rw [hdivZ, hDg_frob, hLap]; ring
    change (((m : ℝ) - 1) - Bq) * vecNormSq g -
        ((((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 + (m : ℝ) * km * kp * beta ^ 2) * (f.val x) ^ 2 ≤
      tangentialDivExpr S.Phi DW x
    rw [hdivW, hdivZ', hdivV1]
    have halg :
        (matFrobSq H + ((m : ℝ) - 1) * vecNormSq g -
            vecNormSq (fun a => ∑ c, shapeOperatorEntry S.Phi x a c * g c) -
            lam ^ 2 * (f.val x) ^ 2 +
          2 * beta * ((∑ a, ∑ c, g a * shapeOperatorEntry S.Phi x a c * g c) +
            f.val x * matDot H (shapeOperatorEntry S.Phi x))) -
        ((((m : ℝ) - 1) - Bq) * vecNormSq g -
          ((((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 + (m : ℝ) * km * kp * beta ^ 2) * (f.val x) ^ 2) =
        (matFrobSq H + 2 * beta * f.val x * matDot H (shapeOperatorEntry S.Phi x) +
          beta ^ 2 * (f.val x) ^ 2 * shapeOperatorFrobSq S.Phi x -
          (lam ^ 2 / (m : ℝ)) * (f.val x) ^ 2) +
        (((m : ℝ) * km * kp * beta ^ 2) * (f.val x) ^ 2 -
          beta ^ 2 * (f.val x) ^ 2 * shapeOperatorFrobSq S.Phi x) +
        (Bq * vecNormSq g -
          (vecNormSq (fun a => ∑ c, shapeOperatorEntry S.Phi x a c * g c) -
            2 * beta * (∑ a, ∑ c, g a * shapeOperatorEntry S.Phi x a c * g c))) := by
      field_simp [hm_ne]; ring
    linarith [halg, hcs_div, hb2_Afrob, hAq_g]
  let I := minimalSurfaceRiemannianIntegral S
  have hg_cont : ∀ i : Fin (m + 2),
      Continuous (fun p : S.carrier => tangentialGradVec S.Phi f p.1 i) :=
    fun i => continuous_on_carrier_of_regularOpenSet S
      (tangentialGradVec_hasContPartialsOn S.Phi f i).1
  have hg_norm_c : Continuous (fun p : S.carrier => vecNormSq (tangentialGradVec S.Phi f p.1)) :=
    continuous_vecNormSq_of_coord hg_cont
  have hf_cont : Continuous (fun p : S.carrier => f.val p.1) := cont_carrier_val S f
  have hdiv_c : Continuous (fun p : S.carrier => tangentialDivExpr S.Phi DW p.1) :=
    continuous_tangentialDivExpr_on_carrier S hDW_p
  let C1 : ℝ := ((m : ℝ) - 1) - Bq
  let C2 : ℝ := (((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 + (m : ℝ) * km * kp * beta ^ 2
  have hint := I.mono
    (cont_sub (cont_const_mul C1 hg_norm_c) (cont_const_mul C2 (cont_sq hf_cont)))
    hdiv_c hpt
  rw [I.map_sub _ _ (cont_const_mul C1 hg_norm_c) (cont_const_mul C2 (cont_sq hf_cont)),
    I.map_const_mul C1 _ hg_norm_c,
    I.map_const_mul C2 _ (cont_sq hf_cont),
    minimalSurfaceRiemannianIntegral_stokes S W DW hDW_p hW_tan] at hint
  -- Energy identity ∫ |∇_S f|² = lam * ∫ f² from Green first identity:
  have hgr := minimalSurface_green_first_identity S f f
  dsimp only at hgr
  have hp1 : ∀ p : S.carrier,
      (∑ i : Fin (m + 2),
        tangentialGradVec S.Phi f p.1 i * tangentialGradVec S.Phi f p.1 i) =
      vecNormSq (tangentialGradVec S.Phi f p.1) := by
    intro p; unfold vecNormSq; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hp2 : ∀ p : S.carrier,
      f.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi f p.1 = (-lam) * (f.val p.1) ^ 2 := by
    intro p
    have he := hEigen p.1 p.2.1 p.2.2
    have hL : minimalSurfaceLaplaceBeltrami S.Phi f p.1 = -lam * f.val p.1 := by linarith
    rw [hL]; ring
  rw [I.eval_congr _ hg_norm_c hp1,
    I.eval_congr _ (cont_const_mul (-lam) (cont_sq hf_cont)) hp2,
    I.map_const_mul (-lam) _ (cont_sq hf_cont)] at hgr
  have henergy :
      I.eval (fun p : S.carrier => vecNormSq (tangentialGradVec S.Phi f p.1)) hg_norm_c =
        lam * I.eval (fun p : S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) := by
    linarith
  rw [henergy] at hint
  have hL2_pos : 0 < I.eval (fun p : S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) :=
    minimalSurface_sq_integral_pos_of_exists_ne_zero S hf_cont hNe
  have hprod_nn :
      0 ≤ (C2 - C1 * lam) * I.eval (fun p : S.carrier => (f.val p.1) ^ 2) (cont_sq hf_cont) := by
    linarith
  have hdiff_nn := nonneg_of_mul_nonneg_left hprod_nn hL2_pos
  dsimp [C1, C2, Bq] at hdiff_nn
  linarith

/-- **Intrinsic Choi-Wang-Free Spectral Exclusion Predicate**:
Holds when every `0 < lam < m` is excluded either by the 3-vector Rayleigh-Weingarten bound
`asymmetricRWBound m lam km kp < (m - 2) + 4 * lam / m` or by the Shifted Bochner-Codazzi bound
for some `beta ∈ ℝ`, and `asymmetricRWBound m m km kp < m + 2` (for first-eigenspace multiplicity
rigidity at `lam = m`). -/
def intrinsicSpectralExcludes (m : ℕ) (km kp : ℝ) : Prop :=
  (∀ lam : ℝ, 0 < lam → lam < (m : ℝ) →
    asymmetricRWBound m lam km kp < ((m : ℝ) - 2) + (4 * lam) / (m : ℝ) ∨
    ∃ beta : ℝ,
      (((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 + (m : ℝ) * km * kp * beta ^ 2 <
        (((m : ℝ) - 1) - max (km ^ 2 + 2 * beta * km) (kp ^ 2 - 2 * beta * kp)) * lam) ∧
  asymmetricRWBound m (m : ℝ) km kp < (m : ℝ) + 2

/-- **Headline Theorem — Intrinsic Choi-Wang-Free Asymmetric Yau First-Eigenvalue Pinching and
Pointwise Multiplicity Rigidity on General Embedded Minimal Hypersurfaces**:
Directly on any `S : EmbeddedMinimalSphereHypersurface m` equipped with a `C³` ambient defining
extension `Phi3` (`Phi3.toTwiceDiffAmbientFunction = S.Phi`), the constructed coarea Riemannian
surface measure `minimalSurfaceRiemannianIntegral S`, and the true variational first eigenvalue
`trueFirstEigenvalue S`, under signed principal-curvature bounds `[-km, kp]` (`0 ≤ km`, `0 ≤ kp`)
satisfying `intrinsicSpectralExcludes m km kp` (with **zero** Choi-Wang hypothesis):
1. **First-eigenvalue equality**: if `0 < trueFirstEigenvalue S` and `trueFirstEigenvalue S` is
   attained by a `C³` eigenfunction `f1` non-zero at some point of `S.carrier`, then
   `trueFirstEigenvalue S = (m : ℝ)`.
2. **Pointwise first-eigenspace multiplicity rigidity**: when `trueFirstEigenvalue S = (m : ℝ)`,
   every `C³` eigenfunction `f` at eigenvalue `m` (`Δ_S f + m f = 0`) orthogonal to coordinate
   functions `V_X` with respect to `minimalSurfaceRiemannianIntegral S` vanishes **pointwise** at
   every `p : S.carrier`. -/
theorem intrinsic_asymmetric_yau_pinching_and_rigidity {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (Phi3 : ThriceDiffAmbientFunction (m + 2))
    (hPhi3 : Phi3.toTwiceDiffAmbientFunction = S.Phi)
    {km kp : ℝ} (hkm : 0 ≤ km) (hkp : 0 ≤ kp)
    (hExcl : intrinsicSpectralExcludes m km kp)
    (hCurvLow : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        -km * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * u j) ≤
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry S.Phi x i j * u j)
    (hCurvHigh : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ u : Fin (m + 2) → ℝ,
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          u i * shapeOperatorEntry S.Phi x i j * u j) ≤
        kp * vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi x i j * u j)) :
    ((0 < trueFirstEigenvalue S ∧
      ∃ f1 : ThriceDiffAmbientFunction (m + 2),
        (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
          minimalSurfaceLaplaceBeltrami S.Phi f1.toTwiceDiffAmbientFunction x +
            trueFirstEigenvalue S * f1.toTwiceDiffAmbientFunction.val x = 0) ∧
        (∃ p : S.carrier, f1.toTwiceDiffAmbientFunction.val p.1 ≠ 0)) →
      trueFirstEigenvalue S = (m : ℝ)) ∧
    (trueFirstEigenvalue S = (m : ℝ) →
      ∀ f : ThriceDiffAmbientFunction (m + 2),
        (∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
          minimalSurfaceLaplaceBeltrami S.Phi f.toTwiceDiffAmbientFunction x +
            (m : ℝ) * f.toTwiceDiffAmbientFunction.val x = 0) →
        (∀ i : Fin (m + 2),
          (minimalSurfaceRiemannianIntegral S).eval
            (fun p : S.carrier => f.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
            (cont_mul (cont_carrier_val S f.toTwiceDiffAmbientFunction)
              (cont_carrier_coord S i)) = 0) →
        ∀ p : S.carrier, f.toTwiceDiffAmbientFunction.val p.1 = 0) := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast S.hDim
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · rintro ⟨hLamPos, f1, hEig1, hNe1⟩
    by_contra hne_m
    have hlt_m : trueFirstEigenvalue S < (m : ℝ) :=
      lt_of_le_of_ne (trueFirstEigenvalue_le_dim S) hne_m
    rcases hExcl.1 (trueFirstEigenvalue S) hLamPos hlt_m with hRW_lt | ⟨beta, hBoch_lt⟩
    · let G := intrinsicMinimalSurfaceGeometry S Phi3 hPhi3 hLamPos
      have hPos1 :
          0 < G.surf.eval
            (fun p : G.S.carrier => (f1.toTwiceDiffAmbientFunction.val p.1) ^ 2)
            (cont_sq (cont_carrier_val G.S f1.toTwiceDiffAmbientFunction)) :=
        G.sq_integral_pos_of_exists_ne_zero
          (cont_carrier_val G.S f1.toTwiceDiffAmbientFunction) hNe1
      have hOrth1 : ∀ i : Fin (m + 2),
          G.surf.eval (fun p : G.S.carrier => f1.toTwiceDiffAmbientFunction.val p.1 * p.1 i)
            (cont_mul (cont_carrier_val G.S f1.toTwiceDiffAmbientFunction)
              (cont_carrier_coord G.S i)) = 0 :=
        (derived_eigenfunction_energy_and_coord_orthogonality G f1.toTwiceDiffAmbientFunction hEig1).2.2
          hne_m
      have hmaster :=
        (asymmetric_rayleigh_weingarten_master_inequality
          G f1 hLamPos hkm hkp hEig1 hPos1 hOrth1 hCurvLow hCurvHigh).1
      change ((m : ℝ) - 2) + trueFirstEigenvalue S - trueFirstEigenvalue S +
          (4 * trueFirstEigenvalue S) / ((m : ℝ) + trueFirstEigenvalue S - trueFirstEigenvalue S) ≤
        asymmetricRWBound m (trueFirstEigenvalue S) km kp at hmaster
      have hsimp :
          ((m : ℝ) - 2) + trueFirstEigenvalue S - trueFirstEigenvalue S +
            (4 * trueFirstEigenvalue S) / ((m : ℝ) + trueFirstEigenvalue S - trueFirstEigenvalue S) =
          ((m : ℝ) - 2) + (4 * trueFirstEigenvalue S) / (m : ℝ) := by ring
      linarith [hmaster, hsimp, hRW_lt]
    · have hBoch :=
        intrinsic_shifted_bochner_codazzi_eigenvalue_inequality
          S Phi3 f1 hPhi3 hLamPos hkm hkp hEig1 hNe1 hCurvLow hCurvHigh beta
      linarith [hBoch, hBoch_lt]
  · intro hlam_eq f hEig_m hOrth_m p
    by_contra hp_ne
    have hLamPos_m : 0 < trueFirstEigenvalue S := by linarith
    let G := intrinsicMinimalSurfaceGeometry S Phi3 hPhi3 hLamPos_m
    have hpos :
        0 < G.surf.eval
          (fun q : G.S.carrier => (f.toTwiceDiffAmbientFunction.val q.1) ^ 2)
          (cont_sq (cont_carrier_val G.S f.toTwiceDiffAmbientFunction)) :=
      G.sq_integral_pos_of_exists_ne_zero
        (cont_carrier_val G.S f.toTwiceDiffAmbientFunction) ⟨p, hp_ne⟩
    have hmaster :=
      (asymmetric_rayleigh_weingarten_master_inequality
        G f hm_pos hkm hkp hEig_m hpos hOrth_m hCurvLow hCurvHigh).1
    change ((m : ℝ) - 2) + trueFirstEigenvalue S - (m : ℝ) +
        (4 * (m : ℝ)) / ((m : ℝ) + (m : ℝ) - trueFirstEigenvalue S) ≤
      asymmetricRWBound m (m : ℝ) km kp at hmaster
    rw [hlam_eq] at hmaster
    have hlhs_m :
        ((m : ℝ) - 2) + (m : ℝ) - (m : ℝ) +
          (4 * (m : ℝ)) / ((m : ℝ) + (m : ℝ) - (m : ℝ)) =
        (m : ℝ) + 2 := by
      field_simp [ne_of_gt hm_pos]; ring
    linarith [hmaster, hlhs_m, hExcl.2]

/-- Universal `b = 0` upper bound `asymmetricRWBound m lam km kp ≤ 2 * max (km²) (kp²)`. -/
lemma asymmetricRWBound_le_two_max_sq (m : ℕ) {lam km kp : ℝ}
    (hlam : 0 < lam) (hkm : 0 ≤ km) (hkp : 0 ≤ kp) :
    asymmetricRWBound m lam km kp ≤ 2 * max (km ^ 2) (kp ^ 2) := by
  have h0 := asymmetricRWBound_le_obj m hlam hkm hkp 0
  simpa using h0

/-- **Unconditional Choi-Wang-Free Inclusion of Simons' Symmetric Pinching Regime (`max(km, kp) ≤ 1`)**:
For every dimension `m ≥ 3` and `0 ≤ km ≤ 1`, `0 ≤ kp ≤ 1`, `intrinsicSpectralExcludes m km kp`
holds unconditionally (with zero Choi-Wang hypothesis). -/
theorem simons_regime_inside_intrinsic_pinching {m : ℕ} (hm : 3 ≤ m)
    {km kp : ℝ} (hkm : 0 ≤ km) (hkp : 0 ≤ kp) (hkm1 : km ≤ 1) (hkp1 : kp ≤ 1) :
    intrinsicSpectralExcludes m km kp := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hkm_sq : km ^ 2 ≤ 1 := by nlinarith
  have hkp_sq : kp ^ 2 ≤ 1 := by nlinarith
  have hmax_le1 : max (km ^ 2) (kp ^ 2) ≤ 1 := max_le hkm_sq hkp_sq
  refine ⟨?_, ?_⟩
  · intro lam hlam _hlam_lt
    rcases le_or_gt lam (5 / 4 : ℝ) with hlo | hhi
    · right
      refine ⟨0, ?_⟩
      have hmax0 : max (km ^ 2 + 2 * (0 : ℝ) * km) (kp ^ 2 - 2 * (0 : ℝ) * kp) ≤ 1 := by
        simpa using hmax_le1
      have h1 : ((m : ℝ) - 2) * lam ≤
          (((m : ℝ) - 1) - max (km ^ 2 + 2 * (0 : ℝ) * km) (kp ^ 2 - 2 * (0 : ℝ) * kp)) * lam :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlam)
      have h2 : (((m : ℝ) - 1) / (m : ℝ)) * lam < (m : ℝ) - 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos]
        nlinarith
      have h3 : (((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 < ((m : ℝ) - 2) * lam := by
        have hsq_eq : (((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 =
            ((((m : ℝ) - 1) / (m : ℝ)) * lam) * lam := by ring
        rw [hsq_eq]
        exact mul_lt_mul_of_pos_right h2 hlam
      have hzero : (m : ℝ) * km * kp * (0 : ℝ) ^ 2 = 0 := by ring
      change (((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 + (m : ℝ) * km * kp * (0 : ℝ) ^ 2 <
        (((m : ℝ) - 1) - max (km ^ 2 + 2 * (0 : ℝ) * km) (kp ^ 2 - 2 * (0 : ℝ) * kp)) * lam
      rw [hzero, add_zero]
      exact lt_of_lt_of_le h3 h1
    · left
      have hub : asymmetricRWBound m lam km kp ≤ 2 :=
        le_trans (asymmetricRWBound_le_two_max_sq m hlam hkm hkp) (by linarith)
      have hgt2 : (2 : ℝ) < ((m : ℝ) - 2) + (4 * lam) / (m : ℝ) := by
        have hdiv : 4 - (m : ℝ) < (4 * lam) / (m : ℝ) := by
          rw [lt_div_iff₀ hm_pos]
          rcases eq_or_lt_of_le hm with rfl | hm4
          · norm_num at *; linarith
          · have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
            nlinarith
        linarith
      linarith
  · have hub : asymmetricRWBound m (m : ℝ) km kp ≤ 2 :=
      le_trans (asymmetricRWBound_le_two_max_sq m hm_pos hkm hkp) (by linarith)
    linarith

/-- Helper 1 for `super_chen_regime_inside_intrinsic_pinching`: at `ls = (3 m + 2) / 10` (`m ≥ 3`),
`asymmetricRWBound m ls km kp < (m - 2) + (4 * ls) / m`. -/
private lemma super_chen_rw_at_split {m : ℕ} (hm : 3 ≤ m) :
    let km : ℝ := Real.sqrt ((2 * (m : ℝ) - 1) / 3)
    let kp : ℝ := Real.sqrt (2 / (m : ℝ))
    let ls : ℝ := (3 * (m : ℝ) + 2) / 10
    asymmetricRWBound m ls km kp < ((m : ℝ) - 2) + (4 * ls) / (m : ℝ) := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  dsimp only
  set km : ℝ := Real.sqrt ((2 * (m : ℝ) - 1) / 3)
  set kp : ℝ := Real.sqrt (2 / (m : ℝ))
  set ls : ℝ := (3 * (m : ℝ) + 2) / 10
  have hkm_nn : 0 ≤ km := Real.sqrt_nonneg _
  have hkp_nn : 0 ≤ kp := Real.sqrt_nonneg _
  have hkm_sq : km ^ 2 = (2 * (m : ℝ) - 1) / 3 :=
    Real.sq_sqrt (div_nonneg (le_of_lt h2m1_pos) (by norm_num))
  have hkp_sq : kp ^ 2 = 2 / (m : ℝ) :=
    Real.sq_sqrt (div_nonneg (by norm_num) (le_of_lt hm_pos))
  let P : ℝ := km * kp
  have hP_nn : 0 ≤ P := mul_nonneg hkm_nn hkp_nn
  have hP_sq : P ^ 2 = (2 * (2 * (m : ℝ) - 1)) / (3 * (m : ℝ)) := by
    dsimp [P]; rw [mul_pow, hkm_sq, hkp_sq]; field_simp [hm_ne]
  have hls_pos : 0 < ls := by dsimp [ls]; positivity
  have hls_ne : ls ≠ 0 := ne_of_gt hls_pos
  have hbal := asymmetricRWBound_le_balanced m hls_pos hkm_nn hkp_nn
  have hdiff_sq : (kp - km) ^ 2 = km ^ 2 + kp ^ 2 - 2 * P := by dsimp [P]; ring
  have hexp :
      2 * km * kp + ((1 + ((m : ℝ) * km * kp) / ls) / 4) * (kp - km) ^ 2 =
        (km ^ 2 + kp ^ 2) / 4 - ((m : ℝ) / (2 * ls)) * P ^ 2 +
          ((3 / 2 : ℝ) + ((m : ℝ) * (km ^ 2 + kp ^ 2)) / (4 * ls)) * P := by
    rw [hdiff_sq]; dsimp [P]; field_simp [hls_ne]; ring
  have hcoeffP_pos : 0 < (3 / 2 : ℝ) + ((m : ℝ) * (km ^ 2 + kp ^ 2)) / (4 * ls) := by
    have hsum_nn : 0 ≤ km ^ 2 + kp ^ 2 := add_nonneg (sq_nonneg km) (sq_nonneg kp)
    have hdiv_nn : 0 ≤ ((m : ℝ) * (km ^ 2 + kp ^ 2)) / (4 * ls) :=
      div_nonneg (mul_nonneg (le_of_lt hm_pos) hsum_nn) (by linarith)
    linarith
  rcases eq_or_lt_of_le hm with rfl | hm4
  · have hP_3 : P < (19 / 18 : ℝ) := by
      have hsq : P ^ 2 < (19 / 18 : ℝ) ^ 2 := by rw [hP_sq]; norm_num
      nlinarith
    have hmulP := mul_lt_mul_of_pos_left hP_3 hcoeffP_pos
    rw [hexp, hkm_sq, hkp_sq, hP_sq] at hbal
    rw [hkm_sq, hkp_sq] at hmulP
    dsimp [ls] at hbal hmulP ⊢
    norm_num at hbal hmulP ⊢
    linarith
  · have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hP_lt_76 : P < (7 / 6 : ℝ) := by
      have hsq_lt : P ^ 2 < (7 / 6 : ℝ) ^ 2 := by
        rw [hP_sq, div_lt_iff₀ (mul_pos (by norm_num) hm_pos)]; linarith
      nlinarith
    have hmulP := mul_lt_mul_of_pos_left hP_lt_76 hcoeffP_pos
    have hub :
        asymmetricRWBound m ls km kp <
          (km ^ 2 + kp ^ 2) / 4 - ((m : ℝ) / (2 * ls)) * P ^ 2 +
            ((3 / 2 : ℝ) + ((m : ℝ) * (km ^ 2 + kp ^ 2)) / (4 * ls)) * (7 / 6 : ℝ) := by
      linarith [hbal, hexp, hmulP]
    have hpoly :
        (km ^ 2 + kp ^ 2) / 4 - ((m : ℝ) / (2 * ls)) * P ^ 2 +
          ((3 / 2 : ℝ) + ((m : ℝ) * (km ^ 2 + kp ^ 2)) / (4 * ls)) * (7 / 6 : ℝ) <
        ((m : ℝ) - 2) + (4 * ls) / (m : ℝ) := by
      rw [hkm_sq, hkp_sq, hP_sq]
      dsimp [ls]
      rw [← sub_pos]
      have h3m2_pos : (0 : ℝ) < 3 * (m : ℝ) + 2 := by linarith
      have hid :
          (((m : ℝ) - 2) + (4 * ((3 * (m : ℝ) + 2) / 10)) / (m : ℝ) -
            (((2 * (m : ℝ) - 1) / 3 + 2 / (m : ℝ)) / 4 -
              ((m : ℝ) / (2 * ((3 * (m : ℝ) + 2) / 10))) *
                ((2 * (2 * (m : ℝ) - 1)) / (3 * (m : ℝ))) +
              ((3 / 2 : ℝ) +
                ((m : ℝ) * ((2 * (m : ℝ) - 1) / 3 + 2 / (m : ℝ))) /
                  (4 * ((3 * (m : ℝ) + 2) / 10))) * (7 / 6 : ℝ))) =
          (100 * ((m : ℝ) - 4) ^ 3 + 1543 * ((m : ℝ) - 4) ^ 2 +
              5168 * ((m : ℝ) - 4) + 2492) /
            (180 * (m : ℝ) * (3 * (m : ℝ) + 2)) := by
        field_simp [hm_ne, ne_of_gt h3m2_pos]; ring
      rw [hid]
      have hm4_nn : (0 : ℝ) ≤ (m : ℝ) - 4 := by linarith
      have hnum_pos :
          0 < 100 * ((m : ℝ) - 4) ^ 3 + 1543 * ((m : ℝ) - 4) ^ 2 +
            5168 * ((m : ℝ) - 4) + 2492 := by positivity
      have hden_pos : 0 < 180 * (m : ℝ) * (3 * (m : ℝ) + 2) := by positivity
      exact div_pos hnum_pos hden_pos
    linarith [hub, hpoly]

/-- Helper 2 for `super_chen_regime_inside_intrinsic_pinching`: Shifted Bochner-Codazzi exclusion
across the entire low-eigenvalue range `0 < lam < (3 m + 2) / 10` (`m ≥ 3`). -/
private lemma super_chen_bochner_below_split {m : ℕ} (hm : 3 ≤ m)
    {lam : ℝ} (hlam : 0 < lam) (hlo : lam < (3 * (m : ℝ) + 2) / 10) :
    let km : ℝ := Real.sqrt ((2 * (m : ℝ) - 1) / 3)
    let kp : ℝ := Real.sqrt (2 / (m : ℝ))
    ∃ beta : ℝ,
      (((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 + (m : ℝ) * km * kp * beta ^ 2 <
        (((m : ℝ) - 1) - max (km ^ 2 + 2 * beta * km) (kp ^ 2 - 2 * beta * kp)) * lam := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  dsimp only
  set km : ℝ := Real.sqrt ((2 * (m : ℝ) - 1) / 3)
  set kp : ℝ := Real.sqrt (2 / (m : ℝ))
  have hkm_pos : 0 < km := Real.sqrt_pos.mpr (div_pos h2m1_pos (by norm_num))
  have hkp_pos : 0 < kp := Real.sqrt_pos.mpr (div_pos (by norm_num) hm_pos)
  have hkm_sq : km ^ 2 = (2 * (m : ℝ) - 1) / 3 :=
    Real.sq_sqrt (div_nonneg (le_of_lt h2m1_pos) (by norm_num))
  have hkp_sq : kp ^ 2 = 2 / (m : ℝ) :=
    Real.sq_sqrt (div_nonneg (by norm_num) (le_of_lt hm_pos))
  let P : ℝ := km * kp
  have hP_pos : 0 < P := mul_pos hkm_pos hkp_pos
  have hP_sq : P ^ 2 = (2 * (2 * (m : ℝ) - 1)) / (3 * (m : ℝ)) := by
    dsimp [P]; rw [mul_pow, hkm_sq, hkp_sq]; field_simp [hm_ne]
  have hP_gt_one : 1 < P := by
    have hsq_gt : (1 : ℝ) < P ^ 2 := by
      rw [hP_sq, lt_div_iff₀ (mul_pos (by norm_num) hm_pos)]; linarith
    nlinarith
  have hP_lt_76 : P < (7 / 6 : ℝ) := by
    have hsq_lt : P ^ 2 < (7 / 6 : ℝ) ^ 2 := by
      rw [hP_sq, div_lt_iff₀ (mul_pos (by norm_num) hm_pos)]; linarith
    nlinarith
  rcases le_or_gt (2 * lam) ((m : ℝ) * P - 2) with hbrA | hbrB
  · -- Branch A: beta = -lam / (m * kp)
    refine ⟨-lam / ((m : ℝ) * kp), ?_⟩
    let beta : ℝ := -lam / ((m : ℝ) * kp)
    have hkp_ne : kp ≠ 0 := ne_of_gt hkp_pos
    have hmkp_pos : 0 < (m : ℝ) * kp := mul_pos hm_pos hkp_pos
    have hmkp_ne : (m : ℝ) * kp ≠ 0 := ne_of_gt hmkp_pos
    have hmkp2 : (m : ℝ) * kp ^ 2 = 2 := by rw [hkp_sq]; field_simp [hm_ne]
    have hbr_le : kp ^ 2 - 2 * beta * kp ≤ km ^ 2 + 2 * beta * km := by
      have hdiff :
          (km ^ 2 + 2 * beta * km) - (kp ^ 2 - 2 * beta * kp) =
            ((km + kp) / ((m : ℝ) * kp)) * ((m : ℝ) * P - (m : ℝ) * kp ^ 2 - 2 * lam) := by
        dsimp [beta, P]; field_simp [hmkp_ne, hm_ne, hkp_ne]; ring
      rw [hmkp2] at hdiff
      have hnn : 0 ≤ ((km + kp) / ((m : ℝ) * kp)) * ((m : ℝ) * P - 2 - 2 * lam) :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt hmkp_pos)) (by linarith)
      linarith
    change (((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 + (m : ℝ) * km * kp * beta ^ 2 <
      (((m : ℝ) - 1) - max (km ^ 2 + 2 * beta * km) (kp ^ 2 - 2 * beta * kp)) * lam
    rw [max_eq_left hbr_le]
    have halg :
        (((m : ℝ) - 1) - (km ^ 2 + 2 * beta * km)) * lam -
          ((((m : ℝ) - 1) / (m : ℝ)) * lam ^ 2 + (m : ℝ) * km * kp * beta ^ 2) =
        lam * (((m : ℝ) - 1 - km ^ 2) + (km ^ 2 / ((m : ℝ) * P) - ((m : ℝ) - 1) / (m : ℝ)) * lam) := by
      dsimp [beta, P]; field_simp [hm_ne, hkp_ne]; ring
    have hslope_lo :
        (2 * (2 * (m : ℝ) - 1)) / (7 * (m : ℝ)) ≤ km ^ 2 / ((m : ℝ) * P) := by
      have h1 : (m : ℝ) * P ≤ (m : ℝ) * (7 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hP_lt_76) (le_of_lt hm_pos)
      have h2 : ((2 * (m : ℝ) - 1) / 3) / ((m : ℝ) * (7 / 6 : ℝ)) ≤
          ((2 * (m : ℝ) - 1) / 3) / ((m : ℝ) * P) :=
        div_le_div_of_nonneg_left (div_nonneg (le_of_lt h2m1_pos) (by norm_num))
          (mul_pos hm_pos hP_pos) h1
      have h3 : ((2 * (m : ℝ) - 1) / 3) / ((m : ℝ) * (7 / 6 : ℝ)) =
          (2 * (2 * (m : ℝ) - 1)) / (7 * (m : ℝ)) := by field_simp [hm_ne]; ring
      rw [hkm_sq]; linarith
    have hmul_lam :
        ((2 * (2 * (m : ℝ) - 1)) / (7 * (m : ℝ)) - ((m : ℝ) - 1) / (m : ℝ)) * lam ≤
          (km ^ 2 / ((m : ℝ) * P) - ((m : ℝ) - 1) / (m : ℝ)) * lam :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlam)
    have hneg_slope :
        (2 * (2 * (m : ℝ) - 1)) / (7 * (m : ℝ)) - ((m : ℝ) - 1) / (m : ℝ) =
          (5 - 3 * (m : ℝ)) / (7 * (m : ℝ)) := by
      field_simp [hm_ne]; ring
    have hsl_nonpos : (5 - 3 * (m : ℝ)) / (7 * (m : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h2 :
        ((5 - 3 * (m : ℝ)) / (7 * (m : ℝ))) * ((3 * (m : ℝ) + 2) / 10) ≤
          ((5 - 3 * (m : ℝ)) / (7 * (m : ℝ))) * lam :=
      mul_le_mul_of_nonpos_left (le_of_lt hlo) hsl_nonpos
    have h3 :
        0 < ((m : ℝ) - 1 - (2 * (m : ℝ) - 1) / 3) +
          ((5 - 3 * (m : ℝ)) / (7 * (m : ℝ))) * ((3 * (m : ℝ) + 2) / 10) := by
      have hid :
          ((m : ℝ) - 1 - (2 * (m : ℝ) - 1) / 3) +
            ((5 - 3 * (m : ℝ)) / (7 * (m : ℝ))) * ((3 * (m : ℝ) + 2) / 10) =
          (((m : ℝ) - 3) * (43 * (m : ℝ) + 16) + 78) / (210 * (m : ℝ)) := by
        field_simp [hm_ne]; ring
      rw [hid]
      have hm3_nn : (0 : ℝ) ≤ (m : ℝ) - 3 := by linarith
      have hnum_pos : 0 < ((m : ℝ) - 3) * (43 * (m : ℝ) + 16) + 78 := by positivity
      exact div_pos hnum_pos (by positivity)
    have hinner_pos :
        0 < ((m : ℝ) - 1 - km ^ 2) +
          (km ^ 2 / ((m : ℝ) * P) - ((m : ℝ) - 1) / (m : ℝ)) * lam := by
      have hbase : (m : ℝ) - 1 - km ^ 2 = (m : ℝ) - 1 - (2 * (m : ℝ) - 1) / 3 := by rw [hkm_sq]
      rw [hneg_slope] at hmul_lam
      linarith [hbase, hmul_lam, h2, h3]
    have hprod_pos := mul_pos hlam hinner_pos
    linarith [halg, hprod_pos]
  · -- Branch B: m * P - 2 < 2 * lam < 2 * ((3 * m + 2) / 10) forces m = 3 or m = 4!
    have hm_lt6 : m < 6 := by
      by_contra hge6
      have hm6R : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hge6)
      have h1 : (m : ℝ) * 1 < (m : ℝ) * P := mul_lt_mul_of_pos_left hP_gt_one hm_pos
      linarith
    have hm_cases : m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · -- m = 3:
      have hP_lo : (21 / 20 : ℝ) < P := by
        have hsq : (21 / 20 : ℝ) ^ 2 < P ^ 2 := by rw [hP_sq]; norm_num
        nlinarith
      have hP_hi : P < (19 / 18 : ℝ) := by
        have hsq : P ^ 2 < (19 / 18 : ℝ) ^ 2 := by rw [hP_sq]; norm_num
        nlinarith
      refine ⟨(kp - km) / 2, ?_⟩
      let b0 : ℝ := (kp - km) / 2
      have hmax_b0 : max (km ^ 2 + 2 * b0 * km) (kp ^ 2 - 2 * b0 * kp) = P := by
        have h1 : km ^ 2 + 2 * b0 * km = P := by dsimp [b0, P]; ring
        have h2 : kp ^ 2 - 2 * b0 * kp = P := by dsimp [b0, P]; ring
        rw [h1, h2, max_self]
      change (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) * lam ^ 2 + ((3 : ℕ) : ℝ) * km * kp * b0 ^ 2 <
        ((((3 : ℕ) : ℝ) - 1) - max (km ^ 2 + 2 * b0 * km) (kp ^ 2 - 2 * b0 * kp)) * lam
      rw [hmax_b0]
      have hb0_term :
          ((3 : ℕ) : ℝ) * km * kp * b0 ^ 2 =
            (((3 : ℕ) : ℝ) * (km ^ 2 + kp ^ 2) / 4) * P - (((3 : ℕ) : ℝ) / 2) * P ^ 2 := by
        dsimp [b0, P]; ring
      rw [hb0_term, hkm_sq, hkp_sq, hP_sq]
      norm_num at hbrB hlo ⊢
      have hlam_gt : (23 / 40 : ℝ) < lam := by linarith
      have hlam_lt : lam < (11 / 10 : ℝ) := by linarith
      have hP_lin : P * lam + (7 / 4 : ℝ) * P < (19 / 18 : ℝ) * lam + (7 / 4 : ℝ) * (19 / 18 : ℝ) := by
        have hc : 0 < lam + (7 / 4 : ℝ) := by linarith
        have hm1 := mul_lt_mul_of_pos_right hP_hi hc
        linarith
      have hQ_pos :
          0 < (2 - (19 / 18 : ℝ)) * lam - (2 / 3 : ℝ) * lam ^ 2 -
            ((7 / 4 : ℝ) * (19 / 18 : ℝ) - (5 / 3 : ℝ)) := by
        have hid :
            (2 - (19 / 18 : ℝ)) * lam - (2 / 3 : ℝ) * lam ^ 2 -
              ((7 / 4 : ℝ) * (19 / 18 : ℝ) - (5 / 3 : ℝ)) =
            (2 / 3 : ℝ) * (lam - 23 / 40) * (11 / 10 - lam) +
              (31 / 315 : ℝ) * (lam - 23 / 40) +
              (341 / 1260 : ℝ) * (11 / 10 - lam) := by ring
        rw [hid]
        have hd1 : 0 < lam - 23 / 40 := by linarith
        have hd2 : 0 < (11 / 10 : ℝ) - lam := by linarith
        positivity
      linarith
    · -- m = 4:
      have hP_lo : (53 / 50 : ℝ) < P := by
        have hsq : (53 / 50 : ℝ) ^ 2 < P ^ 2 := by rw [hP_sq]; norm_num
        nlinarith
      have hP_hi : P < (11 / 10 : ℝ) := by
        have hsq : P ^ 2 < (11 / 10 : ℝ) ^ 2 := by rw [hP_sq]; norm_num
        nlinarith
      refine ⟨(kp - km) / 2, ?_⟩
      let b0 : ℝ := (kp - km) / 2
      have hmax_b0 : max (km ^ 2 + 2 * b0 * km) (kp ^ 2 - 2 * b0 * kp) = P := by
        have h1 : km ^ 2 + 2 * b0 * km = P := by dsimp [b0, P]; ring
        have h2 : kp ^ 2 - 2 * b0 * kp = P := by dsimp [b0, P]; ring
        rw [h1, h2, max_self]
      change (((4 : ℕ) : ℝ) - 1) / ((4 : ℕ) : ℝ) * lam ^ 2 + ((4 : ℕ) : ℝ) * km * kp * b0 ^ 2 <
        ((((4 : ℕ) : ℝ) - 1) - max (km ^ 2 + 2 * b0 * km) (kp ^ 2 - 2 * b0 * kp)) * lam
      rw [hmax_b0]
      have hb0_term :
          ((4 : ℕ) : ℝ) * km * kp * b0 ^ 2 =
            (((4 : ℕ) : ℝ) * (km ^ 2 + kp ^ 2) / 4) * P - (((4 : ℕ) : ℝ) / 2) * P ^ 2 := by
        dsimp [b0, P]; ring
      rw [hb0_term, hkm_sq, hkp_sq, hP_sq]
      norm_num at hbrB hlo ⊢
      have hlam_gt : (28 / 25 : ℝ) < lam := by linarith
      have hlam_lt : lam < (7 / 5 : ℝ) := by linarith
      have hP_lin : P * lam + (17 / 6 : ℝ) * P < (11 / 10 : ℝ) * lam + (17 / 6 : ℝ) * (11 / 10 : ℝ) := by
        have hc : 0 < lam + (17 / 6 : ℝ) := by linarith
        have hm1 := mul_lt_mul_of_pos_right hP_hi hc
        linarith
      have hQ_pos :
          0 < (3 - (11 / 10 : ℝ)) * lam - (3 / 4 : ℝ) * lam ^ 2 -
            ((17 / 6 : ℝ) * (11 / 10 : ℝ) - (7 / 3 : ℝ)) := by
        have hid :
            (3 - (11 / 10 : ℝ)) * lam - (3 / 4 : ℝ) * lam ^ 2 -
              ((17 / 6 : ℝ) * (11 / 10 : ℝ) - (7 / 3 : ℝ)) =
            (3 / 4 : ℝ) * (lam - 28 / 25) * (7 / 5 - lam) +
              (61 / 42 : ℝ) * (lam - 28 / 25) +
              (3029 / 2100 : ℝ) * (7 / 5 - lam) := by ring
        rw [hid]
        have hd1 : 0 < lam - 28 / 25 := by linarith
        have hd2 : 0 < (7 / 5 : ℝ) - lam := by linarith
        positivity
      linarith
    · -- m = 5: impossible since P > 27 / 25 implies 5 * P - 2 > 17 / 5 = 2 * ls > 2 * lam!
      exfalso
      have hP_lo : (27 / 25 : ℝ) < P := by
        have hsq : (27 / 25 : ℝ) ^ 2 < P ^ 2 := by rw [hP_sq]; norm_num
        nlinarith
      norm_num at hbrB hlo
      linarith

/-- **Unconditional Choi-Wang-Free Asymmetric Pinching Regime Beyond Ruihan Chen Prop. 7.1 and Simons**:
For every dimension `m ≥ 3`, the minimal-cone principal-curvature pair
`km = √((2 m - 1) / 3)`, `kp = √(2 / m)` satisfies unconditionally:
1. Strict minimal-cone interior admissibility `0 < kp`, `kp < km`, and `km < (m - 1) * kp`,
2. Strict expansion beyond Ruihan Chen Prop. 7.1: `(m : ℝ) < 2 * max (km²) (kp²)`
   (`2 * max (km²) (kp²) = (4 m - 2) / 3`),
3. Strict expansion beyond Simons' symmetric Frobenius threshold: `(m : ℝ) < (m : ℝ) * km * kp`,
4. Full Choi-Wang-free spectral exclusion `intrinsicSpectralExcludes m km kp`. -/
theorem super_chen_regime_inside_intrinsic_pinching {m : ℕ} (hm : 3 ≤ m) :
    let km : ℝ := Real.sqrt ((2 * (m : ℝ) - 1) / 3)
    let kp : ℝ := Real.sqrt (2 / (m : ℝ))
    0 < kp ∧
    kp < km ∧
    km < ((m : ℝ) - 1) * kp ∧
    (m : ℝ) < 2 * max (km ^ 2) (kp ^ 2) ∧
    (m : ℝ) < (m : ℝ) * km * kp ∧
    intrinsicSpectralExcludes m km kp := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  dsimp only
  set km : ℝ := Real.sqrt ((2 * (m : ℝ) - 1) / 3)
  set kp : ℝ := Real.sqrt (2 / (m : ℝ))
  have hkm_pos : 0 < km := Real.sqrt_pos.mpr (div_pos h2m1_pos (by norm_num))
  have hkp_pos : 0 < kp := Real.sqrt_pos.mpr (div_pos (by norm_num) hm_pos)
  have hkm_nn : 0 ≤ km := le_of_lt hkm_pos
  have hkp_nn : 0 ≤ kp := le_of_lt hkp_pos
  have hkm_sq : km ^ 2 = (2 * (m : ℝ) - 1) / 3 :=
    Real.sq_sqrt (div_nonneg (le_of_lt h2m1_pos) (by norm_num))
  have hkp_sq : kp ^ 2 = 2 / (m : ℝ) :=
    Real.sq_sqrt (div_nonneg (by norm_num) (le_of_lt hm_pos))
  have hP_gt_one : 1 < km * kp := by
    have hP_nn : 0 ≤ km * kp := mul_nonneg hkm_nn hkp_nn
    have hsq_gt : (1 : ℝ) < (km * kp) ^ 2 := by
      rw [mul_pow, hkm_sq, hkp_sq]
      have hid : ((2 * (m : ℝ) - 1) / 3) * (2 / (m : ℝ)) =
          (2 * (2 * (m : ℝ) - 1)) / (3 * (m : ℝ)) := by field_simp [hm_ne]
      rw [hid, lt_div_iff₀ (mul_pos (by norm_num) hm_pos)]; linarith
    nlinarith
  have hkp_lt_km : kp < km := by
    have hsq : kp ^ 2 < km ^ 2 := by
      rw [hkp_sq, hkm_sq, div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    nlinarith
  have hkm_lt_cone : km < ((m : ℝ) - 1) * kp := by
    have hsq : km ^ 2 < (((m : ℝ) - 1) * kp) ^ 2 := by
      rw [mul_pow, hkm_sq, hkp_sq]
      have hid : ((m : ℝ) - 1) ^ 2 * (2 / (m : ℝ)) = (2 * ((m : ℝ) - 1) ^ 2) / (m : ℝ) := by ring
      rw [hid, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hm_pos]
      nlinarith
    have hnn_rhs : 0 ≤ ((m : ℝ) - 1) * kp := mul_nonneg (by linarith) hkp_nn
    nlinarith
  have hchen_gt : (m : ℝ) < 2 * max (km ^ 2) (kp ^ 2) := by
    have hle : (2 * (m : ℝ) - 1) / 3 ≤ max (km ^ 2) (kp ^ 2) := by
      rw [← hkm_sq]; exact le_max_left _ _
    linarith
  have hsimons_gt : (m : ℝ) < (m : ℝ) * km * kp := by
    calc
      (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
      _ < (m : ℝ) * (km * kp) := mul_lt_mul_of_pos_left hP_gt_one hm_pos
      _ = (m : ℝ) * km * kp := by ring
  let ls : ℝ := (3 * (m : ℝ) + 2) / 10
  have hls_pos : 0 < ls := by dsimp [ls]; positivity
  have hRW_ls : asymmetricRWBound m ls km kp < ((m : ℝ) - 2) + (4 * ls) / (m : ℝ) :=
    super_chen_rw_at_split hm
  refine ⟨hkp_pos, hkp_lt_km, hkm_lt_cone, hchen_gt, hsimons_gt, ?_, ?_⟩
  · intro lam hlam _hlam_lt
    rcases le_or_gt ls lam with hhi | hlo
    · left
      have hanti := asymmetricRWBound_anti_lam m hls_pos hhi hkm_nn hkp_nn
      have hmono : ((m : ℝ) - 2) + (4 * ls) / (m : ℝ) ≤ ((m : ℝ) - 2) + (4 * lam) / (m : ℝ) := by
        have hdiv : (4 * ls) / (m : ℝ) ≤ (4 * lam) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)
        linarith
      linarith [hanti, hRW_ls, hmono]
    · right
      exact super_chen_bochner_below_split hm hlam hlo
  · have hls_le_m : ls ≤ (m : ℝ) := by dsimp [ls]; linarith
    have hanti := asymmetricRWBound_anti_lam m hls_pos hls_le_m hkm_nn hkp_nn
    have hmono : ((m : ℝ) - 2) + (4 * ls) / (m : ℝ) ≤ (m : ℝ) + 2 := by
      have hdiv : (4 * ls) / (m : ℝ) ≤ 4 := by
        rw [div_le_iff₀ hm_pos]; linarith
      linarith
    linarith [hanti, hRW_ls, hmono]

end TruthMines.YauMinimalHypersurfaceEigenvalue
