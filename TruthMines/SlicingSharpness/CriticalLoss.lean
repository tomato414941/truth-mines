module

public import TruthMines.SlicingSharpness.Logarithm

/-!
# Logarithmic obstruction at the critical moment under weak tails
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d m : ℕ} [NeZero d] {V : Submodule ℝ (Space d)} {q : ℝ}

/-- The tail budget and the lower constant are independent of the sliced distance.
Each individual example has bounded support. The support radii are allowed to grow. -/
theorem critical_loss (hm : 0 < m) (hd : m < d) (hv : Module.finrank ℝ V = m) (hq : 1 < q) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (μ ν : Measure (Space d)) (R : ℝ),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ R ∧ Inside ν R ∧ Tails μ q M ∧ Tails ν q M ∧
        0 < average μ ν V ∧ average μ ν V < min 1 ε ∧
        ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
          Integrable (fun z => dist z.1 z.2 ^ critical m q) γ ∧
          c * average μ ν V ^ mix m q * log (1 / average μ ν V) ^ (1 - mix m q) ≤
            ∫ z, dist z.1 z.2 ^ critical m q ∂γ := by
  let B := bandCost V m * share q
  let a := mix m q
  let K := B^a * logSlope m q B a ^ (1-a)
  have hB : 0 < B := mul_pos (bandCost_pos ..) (share_pos hq)
  have ha := mix_pos m hq
  have hu := mix_lt hm hq
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hB _)
    (Real.rpow_pos_of_pos (logSlope_pos m q B ha hu) _)
  refine ⟨extent (2*m)^q,costRate m q / K,Real.rpow_pos_of_pos (extent_pos _) _,
    div_pos (costRate_pos m hq) hK,?_⟩
  intro ε hε
  obtain ⟨N,hN,hT⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((level_decay m hq B).eventually (gt_mem_nhds (lt_min one_pos hε)))).exists
  have hS := pile_positive hm hd hv hq hN
  have hs := pile_average V hm hv hq N
  refine ⟨pile d m q N true,pile d m q N false,extent (2*m)*radius N,
    pile_prob d m hq N true,pile_prob d m hq N false,pile_inside d m hq N true,
    pile_inside d m hq N false,pile_tails d m hq N true,pile_tails d m hq N false,
    hS,lt_of_le_of_lt hs hT,?_⟩
  intro γ hγ hl hr
  obtain ⟨hi,hc⟩ := plan_cost hm hq hl hr
  have hb := loss_bound m q hB ha hu hN hS hs ((lt_min_iff.mp hT).1.le)
  refine ⟨hi,le_trans ?_ hc⟩
  rw [mul_assoc (costRate m q / K)]
  refine (mul_le_mul_of_nonneg_left hb (div_pos (costRate_pos m hq) hK).le).trans_eq ?_
  change costRate m q / K * (K * (N:ℝ) * level m q N ^ a) = _
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hK.ne']

end TruthMines.SlicingSharpness
