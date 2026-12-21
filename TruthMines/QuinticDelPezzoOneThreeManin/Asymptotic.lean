module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.QuinticDelPezzoOneThreeManin.EulerProduct
public import TruthMines.QuinticDelPezzoOneThreeManin.LatticeSieve
public import TruthMines.QuinticDelPezzoOneThreeManin.RealDensity
public import TruthMines.QuinticDelPezzoOneThreeManin.Torsor

/-!
# Manin–Peyre Conjecture for Non-Split `(1, 3)` Smooth Quintic Del Pezzo Surfaces over `ℚ`

This module states the full Manin–Peyre conjecture—including Peyre's exact Tamagawa leading
constant `peyreConstant c = (5 / 24) · τ_∞(S_c) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c) > 0` and a
quantitative `O_c(B (log B) log log B)` error term—for every fixed non-split `(1, 3)` smooth
quintic del Pezzo surface

`S_c : y₀ (x₁ x₂ - x₀²) + y₁ (x₀ x₂ + a₁ x₀² + a₂ x₀ x₁ + a₃ x₁²) = 0  ⊂  ℙ²_ℚ × ℙ¹_ℚ`

parameterized by any monic binary cubic form `f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³ ∈ ℤ[u, v]`
with no rational root (`NoRatRoot c`, Picard rank `ρ(S_c) = 3`, covering **both** cyclic `C₃` and
non-abelian `S₃` cubic splitting fields), counting rational points in the open complement
`U_c ⊂ S_c` of all ten geometric `(-1)`-curves with respect to the `ℓ_∞` biprojective anticanonical
height `H(x) H(y) ≤ B` on `S_c`.

As surveyed in Heath-Brown and Loughran (`arXiv:2506.02829`, June 2025, §1.1), no smooth quintic
del Pezzo surface over `ℚ` of blow-up type `(1, 3)` previously had Manin's conjecture established
for any anticanonical height; Heath-Brown and Loughran (`arXiv:2506.02829`) proved only the
order-of-magnitude bounds `B (log B)² ≪ #(openPoints c B) ≪ B (log B)²` (Theorem 1.1) and the
half-cone asymptotic for `N₁(U_c, B)` (`H(x) ≤ H(y)`, Theorem 1.3).
-/

open Finset Filter
open scoped Topology

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-- **Strict positivity of Peyre's Tamagawa constant**:
For every binary cubic coefficient triple `c` with `NoRatRoot c`, the real density `τ_∞(S_c)` and
the ordered prime-cutoff Euler product `lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c)` (`eulerProductAdic c`)
converge to strictly positive real numbers, so `0 < peyreConstant c`. -/
theorem peyreConstant_pos {c : CubicCoeffs} (hc : NoRatRoot c) :
    0 < peyreConstant c := by
  unfold peyreConstant alphaPeyre
  exact mul_pos (mul_pos (by norm_num) (tauInfty_pos hc)) (eulerProductAdic_pos hc)

/-- **Quantitative Manin–Peyre asymptotic with `O_c(B (log B) log log B)` error term**:
For every binary cubic coefficient triple `c` with `NoRatRoot c`, there exists `C > 0` such that
for all `B ≥ 16`,
`|#(openPoints c B) - peyreConstant c · B · (log B)²| ≤ C · B · (log B) · log (log B)`. -/
theorem manin_peyre_error {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 16 ≤ B →
      |(#(openPoints c B) : ℝ) - peyreConstant c * B * (Real.log B) ^ 2| ≤
        C * B * Real.log B * Real.log (Real.log B) :=
  manin_peyre_error_all hc

/-- **Manin–Peyre Conjecture for non-split `(1, 3)` smooth quintic del Pezzo surfaces**:
For every binary cubic coefficient triple `c` with `NoRatRoot c`,
`#(openPoints c B) / (B (log B)²) → peyreConstant c` as `B → ∞`. -/
theorem manin_peyre_nonsplit_one_three_quintic_del_pezzo {c : CubicCoeffs} (hc : NoRatRoot c) :
    Tendsto (fun B : ℝ => (#(openPoints c B) : ℝ) / (B * (Real.log B) ^ 2))
      atTop (𝓝 (peyreConstant c)) := by
  obtain ⟨C, hC_pos, herr⟩ := manin_peyre_error hc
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
  have hllB_pos : 0 < Real.log (Real.log B) := Real.log_pos hlogB_gt1
  have hdenom_pos : 0 < B * (Real.log B) ^ 2 := by positivity
  have hdiff_eq :
      (#(openPoints c B) : ℝ) / (B * (Real.log B) ^ 2) - peyreConstant c =
        ((#(openPoints c B) : ℝ) - peyreConstant c * B * (Real.log B) ^ 2) /
          (B * (Real.log B) ^ 2) := by
    field_simp [hB_pos.ne', hlogB_pos.ne']
  rw [hdiff_eq, abs_div, abs_of_pos hdenom_pos]
  have hbound :
      |(#(openPoints c B) : ℝ) - peyreConstant c * B * (Real.log B) ^ 2| /
          (B * (Real.log B) ^ 2) ≤
        C * (Real.log (Real.log B) / Real.log B) := by
    calc |(#(openPoints c B) : ℝ) - peyreConstant c * B * (Real.log B) ^ 2| /
            (B * (Real.log B) ^ 2)
        ≤ (C * B * Real.log B * Real.log (Real.log B)) / (B * (Real.log B) ^ 2) :=
          div_le_div_of_nonneg_right (herr B hB16) hdenom_pos.le
      _ = C * (Real.log (Real.log B) / Real.log B) := by
          field_simp [hB_pos.ne', hlogB_pos.ne']
  have hnn : 0 ≤ C * (Real.log (Real.log B) / Real.log B) := by positivity
  rw [abs_of_nonneg hnn] at hB1
  exact lt_of_le_of_lt hbound hB1

end QuinticDelPezzoOneThreeManin
