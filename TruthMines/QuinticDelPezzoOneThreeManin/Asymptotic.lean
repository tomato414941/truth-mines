module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.QuinticDelPezzoOneThreeManin.EulerProduct
public import TruthMines.QuinticDelPezzoOneThreeManin.LatticeSieve
public import TruthMines.QuinticDelPezzoOneThreeManin.NormalForm
public import TruthMines.QuinticDelPezzoOneThreeManin.RealDensity
public import TruthMines.QuinticDelPezzoOneThreeManin.Torsor

/-!
# Manin–Peyre Conjecture for Non-Split `(1, 3)` Smooth Quintic Del Pezzo Surfaces over `ℚ`

This module proves the full Manin–Peyre conjecture—including Peyre's exact Tamagawa leading
constant `peyreConstant c = (5 / 24) · τ_∞(S_c) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c) > 0` and a
quantitative `O_c(B (log B) log log B)` error term—for **every** fixed non-split `(1, 3)` smooth
quintic del Pezzo surface

`S_c : y₀ (x₁ x₂ - x₀²) + y₁ (x₀ x₂ + a₁ x₀² + a₂ x₀ x₁ + a₃ x₁²) = 0  ⊂  ℙ²_ℚ × ℙ¹_ℚ`

parameterized by any monic binary cubic form `f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³ ∈ ℤ[u, v]`
with no rational root (`NoRatRoot c`, Picard rank `ρ(S_c) = 3`, covering **both** cyclic `C₃` and
non-abelian `S₃` cubic splitting fields), counting rational points in the open complement
`U_c ⊂ S_c` of all ten geometric `(-1)`-curves with respect to the normal-form `ℓ_∞` biprojective
anticanonical height `H(x, y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|) ≤ B` on `S_c`.

Combining the normal-form asymptotic with the machine-checked `GL₃(ℚ) × GL₂(ℚ)` coordinate
normalization (`NormalForm.exists_normalForm_of_one_three_pencil` and
`NormalForm.card_openPencilSet_eq_card_openPoints`), `manin_peyre_general_one_three_pencil`
establishes the Manin–Peyre asymptotic for **every** rational bidegree-`(2, 1)` conic-bundle pencil
`(Q_a, Q_b)` of non-split `(1, 3)` blow-up type over any cubic field `K / ℚ` (`IsOneThreePencil`),
with respect to the pulled-back normal-form `ℓ_∞` biprojective anticanonical height
`pulledBackHeight A My`.

We also expose both individual half-cone asymptotics (`tendsto_chamberOne_half_cone` and
`tendsto_chamberTwo_half_cone`), each with leading constant
`(5 / 48) · τ_∞(S_c) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c)` summing to `(5 / 24) = α(S_c)`; in
particular, `chamberOne_asymptotic_error` and `tendsto_chamberOne_half_cone` independently recover
the `H(x) ≤ H(y)` half-cone asymptotic of Heath-Brown and Loughran (`arXiv:2506.02829`, June 2025,
Theorem 1.3), while `chamberTwo_asymptotic_error` and `tendsto_chamberTwo_half_cone` establish the
previously open second chamber `H(y) < H(x)`. Concrete non-vacuity witnesses are provided for both
cyclic (`Gal = C₃`, `Δ = 81 = 9²`, `exampleCyclicCubic`) and non-abelian (`Gal = S₃`, `Δ = -31`,
`exampleNonAbelianCubic`) cubic splitting fields.
-/

open Finset Filter Matrix
open scoped Topology

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

private lemma tendsto_div_B_log_sq_of_error {f : ℝ → ℝ} {L C : ℝ} (hC_pos : 0 < C)
    (herr : ∀ B : ℝ, 16 ≤ B →
      |f B - L * B * (Real.log B) ^ 2| ≤ C * B * Real.log B * Real.log (Real.log B)) :
    Tendsto (fun B : ℝ => f B / (B * (Real.log B) ^ 2)) atTop (𝓝 L) := by
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  have hll_div : Tendsto (fun B : ℝ => C * (Real.log (Real.log B) / Real.log B)) atTop (𝓝 0) := by
    simpa [mul_zero] using (hlog_div.comp Real.tendsto_log_atTop).const_mul C
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hll_div ε hε),
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_ge_atTop (16 : ℝ)] with B hB1 hlogB_gt1 hB16
  rw [Real.dist_eq] at hB1 ⊢
  rw [sub_zero] at hB1
  have hB_pos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := by linarith
  have _hllB_pos : 0 < Real.log (Real.log B) := Real.log_pos hlogB_gt1
  have hdenom_pos : 0 < B * (Real.log B) ^ 2 := by positivity
  have hdiff_eq :
      f B / (B * (Real.log B) ^ 2) - L =
        (f B - L * B * (Real.log B) ^ 2) / (B * (Real.log B) ^ 2) := by
    field_simp [hB_pos.ne', hlogB_pos.ne']
  rw [hdiff_eq, abs_div, abs_of_pos hdenom_pos]
  have hbound :
      |f B - L * B * (Real.log B) ^ 2| / (B * (Real.log B) ^ 2) ≤
        C * (Real.log (Real.log B) / Real.log B) := by
    calc |f B - L * B * (Real.log B) ^ 2| / (B * (Real.log B) ^ 2)
        ≤ (C * B * Real.log B * Real.log (Real.log B)) / (B * (Real.log B) ^ 2) :=
          div_le_div_of_nonneg_right (herr B hB16) hdenom_pos.le
      _ = C * (Real.log (Real.log B) / Real.log B) := by
          field_simp [hB_pos.ne', hlogB_pos.ne']
  have hnn : 0 ≤ C * (Real.log (Real.log B) / Real.log B) := by positivity
  rw [abs_of_nonneg hnn] at hB1
  exact lt_of_le_of_lt hbound hB1

/-- **Strict positivity of Peyre's Tamagawa constant**:
For every binary cubic coefficient triple `c` with `NoRatRoot c`, the real density `τ_∞(S_c)` and
the ordered prime-cutoff Euler product `lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c)` (`eulerProductAdic c`)
converge unconditionally to strictly positive real numbers, so `0 < peyreConstant c`. -/
theorem peyreConstant_pos {c : CubicCoeffs} (hc : NoRatRoot c) :
    0 < peyreConstant c := by
  unfold peyreConstant alphaPeyre
  exact mul_pos (mul_pos (by norm_num) (tauInfty_pos hc)) (eulerProductAdic_pos hc)

/-- **Half-cone Chamber 1 (`H(x) ≤ H(y)`) asymptotic** (recovering Heath-Brown and Loughran,
`arXiv:2506.02829`, Theorem 1.3):
`#(chamberOne c B) / (B (log B)²) → (5 / 48) · τ_∞(S_c) · eulerProductAdic c` as `B → ∞`. -/
theorem tendsto_chamberOne_half_cone {c : CubicCoeffs} (hc : NoRatRoot c) :
    Tendsto (fun B : ℝ => (#(chamberOne c B) : ℝ) / (B * (Real.log B) ^ 2))
      atTop (𝓝 ((5 / 48 : ℝ) * tauInfty c * eulerProductAdic c)) := by
  obtain ⟨C, hC_pos, herr⟩ := chamberOne_asymptotic_error hc
  exact tendsto_div_B_log_sq_of_error hC_pos herr

/-- **Half-cone Chamber 2 (`H(y) < H(x)`) asymptotic**:
`#(chamberTwo c B) / (B (log B)²) → (5 / 48) · τ_∞(S_c) · eulerProductAdic c` as `B → ∞`. -/
theorem tendsto_chamberTwo_half_cone {c : CubicCoeffs} (hc : NoRatRoot c) :
    Tendsto (fun B : ℝ => (#(chamberTwo c B) : ℝ) / (B * (Real.log B) ^ 2))
      atTop (𝓝 ((5 / 48 : ℝ) * tauInfty c * eulerProductAdic c)) := by
  obtain ⟨C, hC_pos, herr⟩ := chamberTwo_asymptotic_error hc
  exact tendsto_div_B_log_sq_of_error hC_pos herr

/-- **Quantitative Manin–Peyre asymptotic with `O_c(B (log B) log log B)` error term**:
For every binary cubic coefficient triple `c` with `NoRatRoot c`, there exists `C > 0` such that
for all `B ≥ 16`,
`|#(openPoints c B) - peyreConstant c · B · (log B)²| ≤ C · B · (log B) · log (log B)`. -/
theorem manin_peyre_error {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B →
      |(#(openPoints c B) : ℝ) - peyreConstant c * B * (Real.log B) ^ 2| ≤
        C * B * Real.log B * Real.log (Real.log B) :=
  manin_peyre_error_all hc

/-- **Manin–Peyre Conjecture for non-split `(1, 3)` smooth quintic del Pezzo surfaces (`S_c`)**:
For every binary cubic coefficient triple `c` with `NoRatRoot c`,
`#(openPoints c B) / (B (log B)²) → peyreConstant c` as `B → ∞`. -/
theorem manin_peyre_nonsplit_one_three_quintic_del_pezzo {c : CubicCoeffs} (hc : NoRatRoot c) :
    Tendsto (fun B : ℝ => (#(openPoints c B) : ℝ) / (B * (Real.log B) ^ 2))
      atTop (𝓝 (peyreConstant c)) := by
  obtain ⟨C, hC_pos, herr⟩ := manin_peyre_error hc
  exact tendsto_div_B_log_sq_of_error hC_pos herr

/-- **Universal `(1, 3)` Conic-Bundle Pencil Manin–Peyre Theorem**:
Every rational bidegree-`(2, 1)` conic-bundle pencil `(Q_a, Q_b)` of non-split `(1, 3)` blow-up
type over any cubic field `K / ℚ` (`IsOneThreePencil K v0 w Q_a Q_b`) admits an integral normal-form
cubic `c : CubicCoeffs` (`NoRatRoot c`, `0 < peyreConstant c`), an invertible transformation
`(A, My) ∈ GL₃(ℚ) × GL₂(ℚ)` sending `[v₀]` to `[0 : 0 : 1]` and `[w]` to `[θ : 1 : θ²]` and
identifying `S(Q_a, Q_b)` and its open complement `U(Q_a, Q_b)` with `S_c` and `U_c`, and an error
constant `C > 0` such that `openPencilSet Q_a Q_b A My B` (counting `U(Q_a, Q_b)(ℚ)` by the
pulled-back normal-form `ℓ_∞` biprojective anticanonical height `pulledBackHeight A My ≤ B`) is
finite for every `B : ℝ` and satisfies both the `O_c(B (log B) log log B)` error bound and
`Nat.card (openPencilSet Q_a Q_b A My B) / (B (log B)²) → peyreConstant c` as `B → ∞`. -/
theorem manin_peyre_general_one_three_pencil
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {v0 : Fin 3 → ℚ} {w : Fin 3 → K} {Q_a Q_b : TernaryQuadRat}
    (hp : IsOneThreePencil K v0 w Q_a Q_b) :
    ∃ (c : CubicCoeffs) (θ : K) (A : Matrix (Fin 3) (Fin 3) ℚ) (My : Matrix (Fin 2) (Fin 2) ℚ)
      (C : ℝ),
      NoRatRoot c ∧
      0 < peyreConstant c ∧
      IsUnit A.det ∧
      IsUnit My.det ∧
      A.mulVec v0 = ![0, 0, 1] ∧
      (∃ μ : K, μ ≠ 0 ∧ (A.map (algebraMap ℚ K)).mulVec w = ![μ * θ, μ, μ * θ ^ 2]) ∧
      (∀ (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ),
        wy 0 * Q_a.evalAlgebra z + wy 1 * Q_b.evalAlgebra z =
          (My.mulVec wy) 0 * canonicalQ0.evalAlgebra (A.mulVec z) +
            (My.mulVec wy) 1 * (canonicalQ1 c).evalAlgebra (A.mulVec z)) ∧
      (∀ (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ),
        OffPencilExceptional Q_a Q_b z wy ↔
          OffPencilExceptional canonicalQ0 (canonicalQ1 c) (A.mulVec z) (My.mulVec wy)) ∧
      (∀ B : ℝ, (openPencilSet Q_a Q_b A My B).Finite) ∧
      0 < C ∧
      (∀ B : ℝ, 16 ≤ B →
        |((Nat.card (openPencilSet Q_a Q_b A My B) : ℕ) : ℝ) -
            peyreConstant c * B * (Real.log B) ^ 2| ≤
          C * B * Real.log B * Real.log (Real.log B)) ∧
      Tendsto (fun B : ℝ =>
          ((Nat.card (openPencilSet Q_a Q_b A My B) : ℕ) : ℝ) / (B * (Real.log B) ^ 2))
        atTop (𝓝 (peyreConstant c)) := by
  obtain ⟨c, θ, A, My, hc, _, _, hA, hMy, hAv0, hAw, hsurf, hoff⟩ :=
    exists_normalForm_of_one_three_pencil hp
  obtain ⟨C, hC_pos, herr⟩ := manin_peyre_error hc
  have hcard : ∀ B : ℝ, (openPencilSet Q_a Q_b A My B).Finite ∧
      Nat.card (openPencilSet Q_a Q_b A My B) = #(openPoints c B) :=
    card_openPencilSet_eq_card_openPoints hA hMy hsurf hoff
  have herr_pencil : ∀ B : ℝ, 16 ≤ B →
      |((Nat.card (openPencilSet Q_a Q_b A My B) : ℕ) : ℝ) -
          peyreConstant c * B * (Real.log B) ^ 2| ≤
        C * B * Real.log B * Real.log (Real.log B) := by
    intro B hB
    rw [(hcard B).2]
    exact herr B hB
  refine ⟨c, θ, A, My, C, hc, peyreConstant_pos hc, hA, hMy, hAv0, hAw, hsurf, hoff,
    fun B => (hcard B).1, hC_pos, herr_pencil,
    tendsto_div_B_log_sq_of_error hC_pos herr_pencil⟩

/-! ### Explicit Concrete Non-Vacuity Witnesses (`Gal = C₃` and `Gal = S₃`) -/

private lemma noRatRoot_of_zmod2_anisotropic {c : CubicCoeffs}
    (h2 : ∀ x y : ZMod 2, (x ≠ 0 ∨ y ≠ 0) →
      x ^ 3 + (c.a1 : ZMod 2) * x ^ 2 * y + (c.a2 : ZMod 2) * x * y ^ 2 +
        (c.a3 : ZMod 2) * y ^ 3 ≠ 0) :
    NoRatRoot c := by
  intro u v huv hev
  let gn : ℕ := Nat.gcd u.natAbs v.natAbs
  have hgn_pos : 0 < gn := by
    by_contra h0
    have hgn0 : gn = 0 := by omega
    rcases huv with hu | hv
    · exact hu (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hgn0).1)
    · exact hv (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hgn0).2)
  let g : ℤ := (gn : ℤ)
  have hgu : g ∣ u := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hgv : g ∣ v := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  let u' : ℤ := u / g
  let v' : ℤ := v / g
  have hu_eq : u = g * u' := (Int.mul_ediv_cancel' hgu).symm
  have hv_eq : v = g * v' := (Int.mul_ediv_cancel' hgv).symm
  have hcop : Nat.gcd u'.natAbs v'.natAbs = 1 := by
    dsimp only [u', v']
    rw [Int.natAbs_ediv_of_dvd hgu, Int.natAbs_ediv_of_dvd hgv, Int.natAbs_natCast,
      Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)]
    exact Nat.div_self hgn_pos
  have hhom : evalCubic c u v = g ^ 3 * evalCubic c u' v' := by
    rw [hu_eq, hv_eq]; unfold evalCubic; ring
  have hg3_ne : g ^ 3 ≠ 0 := pow_ne_zero 3 (Int.ofNat_ne_zero.mpr hgn_pos.ne')
  have hev' : evalCubic c u' v' = 0 := by
    rw [hhom] at hev; exact (mul_eq_zero.mp hev).resolve_left hg3_ne
  have hne_zmod2 : (u' : ZMod 2) ≠ 0 ∨ (v' : ZMod 2) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hdu : 2 ∣ u'.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd u' 2).mp hboth.1)
    have hdv : 2 ∣ v'.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd v' 2).mp hboth.2)
    have hd1 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd hdu hdv
    omega
  have hev_zmod2 : (u' : ZMod 2) ^ 3 + (c.a1 : ZMod 2) * (u' : ZMod 2) ^ 2 * (v' : ZMod 2) +
      (c.a2 : ZMod 2) * (u' : ZMod 2) * (v' : ZMod 2) ^ 2 +
      (c.a3 : ZMod 2) * (v' : ZMod 2) ^ 3 = 0 := by
    have hz := congrArg (Int.cast : ℤ → ZMod 2) hev'
    unfold evalCubic at hz
    simpa using hz
  exact h2 (u' : ZMod 2) (v' : ZMod 2) hne_zmod2 hev_zmod2

/-- Concrete cyclic cubic (`Gal = C₃`, `Δ = 81 = 9²`) witness `f(u, v) = u³ - 3 u v² + v³`. -/
def exampleCyclicCubic : CubicCoeffs := ⟨0, -3, 1⟩

/-- The concrete cyclic witness has square discriminant `Δ = 9²` and satisfies `NoRatRoot`,
`0 < peyreConstant`, and the full Manin–Peyre asymptotic. -/
theorem exampleCyclicCubic_manin_peyre :
    discCubic exampleCyclicCubic = 9 ^ 2 ∧
    NoRatRoot exampleCyclicCubic ∧
    0 < peyreConstant exampleCyclicCubic ∧
    Tendsto (fun B : ℝ =>
        (#(openPoints exampleCyclicCubic B) : ℝ) / (B * (Real.log B) ^ 2))
      atTop (𝓝 (peyreConstant exampleCyclicCubic)) := by
  have hc : NoRatRoot exampleCyclicCubic := noRatRoot_of_zmod2_anisotropic (by decide)
  exact ⟨rfl, hc, peyreConstant_pos hc, manin_peyre_nonsplit_one_three_quintic_del_pezzo hc⟩

/-- Concrete non-abelian cubic (`Gal = S₃`, `Δ = -31`) witness `f(u, v) = u³ + u v² + v³`. -/
def exampleNonAbelianCubic : CubicCoeffs := ⟨0, 1, 1⟩

/-- The concrete non-abelian witness has non-square discriminant `Δ = -31` (`¬ IsSquare Δ`) and
satisfies `NoRatRoot`, `0 < peyreConstant`, and the full Manin–Peyre asymptotic. -/
theorem exampleNonAbelianCubic_manin_peyre :
    discCubic exampleNonAbelianCubic = -31 ∧
    ¬ IsSquare (discCubic exampleNonAbelianCubic) ∧
    NoRatRoot exampleNonAbelianCubic ∧
    0 < peyreConstant exampleNonAbelianCubic ∧
    Tendsto (fun B : ℝ =>
        (#(openPoints exampleNonAbelianCubic B) : ℝ) / (B * (Real.log B) ^ 2))
      atTop (𝓝 (peyreConstant exampleNonAbelianCubic)) := by
  have hc : NoRatRoot exampleNonAbelianCubic := noRatRoot_of_zmod2_anisotropic (by decide)
  have hnsq : ¬ IsSquare (discCubic exampleNonAbelianCubic) := by
    rintro ⟨r, hr⟩
    change (-31 : ℤ) = r * r at hr
    nlinarith
  exact ⟨rfl, hnsq, hc, peyreConstant_pos hc, manin_peyre_nonsplit_one_three_quintic_del_pezzo hc⟩

end QuinticDelPezzoOneThreeManin
