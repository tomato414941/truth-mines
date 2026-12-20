module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Bounded
public import TruthMines.ExactSdpFeasibility.Defs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero Dual Singularity Degree, Reformulation Invariance, and Dual Condition Numbers

This module establishes the general structural theory governing semidefinite feasibility at
dual singularity degree zero (`L^⊥ ∩ S_{++}^n ≠ ∅`):

1. **Trace pairing nonnegativity**: `trace (X * Y) ≥ 0` for all `X, Y ∈ S_+^n(ℝ)`.
2. **Proposition 1 of Pataki–Touzov (2024)**: existence of `Y ∈ L^⊥ ∩ S_{++}^n` implies
   `L ∩ S_+^n = {0}` (`TrivialLinearPSDIntersection`).
3. **Obstruction to regular facial reduction**: if `Y ∈ S_{++}^n` is orthogonal to a regular
   facial reduction sequence `(C_0, ..., C_{k-1})` (Definition 1, with completely arbitrary
   `×` blocks on earlier rows and columns), every identity-block size `r_i` vanishes.
4. **Reformulation invariance**: `StrictlyDualFeasible` is preserved by all Pataki–Touzov
   Definition 2 reformulations `(M, T) ∈ GL_m(ℝ) × GL_n(ℝ)` as well as arbitrary affine
   variable translations `B ← B + ∑ c_j A_j`; consequently no reformulation admits any
   nontrivial regular facial reduction step.
5. **Dual spectral condition-number inequality**: whenever `Y ∈ L^⊥ ∩ S_{++}^n` and `x ∈ F(P)`,
   $$\operatorname{tr}(S(x)) \cdot \lambda_{\min}(Y) \le \operatorname{tr}(B Y)
     \le K n^2 \lambda_{\max}(Y).$$
6. **Compactness criterion**: `F(P)` is closed, and any coordinatewise bound makes `F(P)` compact.
-/

@[expose] public section

namespace TruthMines.ExactSdpFeasibility

open Matrix

/-- Frobenius inner product of two positive semidefinite real matrices is nonnegative. -/
theorem posSemidef_trace_mul_nonneg {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace := by
  have hXY : (X ⊙ Y).PosSemidef := hX.hadamard hY
  have hquad := hXY.dotProduct_mulVec_nonneg (fun _ : Fin n => (1 : ℝ))
  have hsymm : Y.IsSymm := by simpa [isHermitian_iff_isSymm] using hY.isHermitian
  have heq : star (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ ((X ⊙ Y) *ᵥ fun _ : Fin n => (1 : ℝ)) =
      (X * Y).trace := by
    simp only [dotProduct, mulVec, hadamard_apply, trace, diag_apply, mul_apply, Pi.star_apply,
      star_trivial, one_mul, mul_one]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsymm.apply a b]
  rwa [heq] at hquad

lemma homEval_trace_mul_eq_zero {m n : ℕ} {P : RealSDP m n} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : P.DualOrthogonal Y) (x : Fin m → ℝ) :
    (P.homEval x * Y).trace = 0 := by
  unfold RealSDP.homEval
  rw [Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc, trace_smul, hY.2 i, smul_eq_mul, mul_zero]

lemma eval_trace_mul_eq_of_dualOrthogonal {m n : ℕ} {P : RealSDP m n}
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : P.DualOrthogonal Y) (x : Fin m → ℝ) :
    (P.eval x * Y).trace = (P.B * Y).trace := by
  unfold RealSDP.eval
  change ((P.B + P.homEval x) * Y).trace = (P.B * Y).trace
  rw [add_mul, trace_add, homEval_trace_mul_eq_zero hY x, add_zero]

/-- Subtracting a lower bound `μ` on all eigenvalues of a Hermitian matrix yields a positive
semidefinite matrix `Y - μ I_n ⪰ 0`. -/
lemma sub_smul_one_posSemidef_of_le_eigenvalues {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hH : Y.IsHermitian) {μ : ℝ} (hμ : ∀ i : Fin n, μ ≤ hH.eigenvalues i) :
    (Y - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU : U * Uᴴ = 1 := by
    have hmem := hH.eigenvectorUnitary.2
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : Y = U * diagonal hH.eigenvalues * Uᴴ := by
    have hs := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hs
  have hmu_id : μ • (1 : Matrix (Fin n) (Fin n) ℝ) = U * diagonal (fun _ => μ) * Uᴴ := by
    calc
      μ • (1 : Matrix (Fin n) (Fin n) ℝ) = μ • (U * Uᴴ) := by rw [hU]
      _ = U * (μ • 1) * Uᴴ := by simp
      _ = U * diagonal (fun _ => μ) * Uᴴ := by
        congr 2
        ext a b
        by_cases h : a = b <;> simp [diagonal, h]
  have hdiff :
      Y - μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        U * diagonal (fun i => hH.eigenvalues i - μ) * Uᴴ := by
    let ev : Fin n → ℝ := hH.eigenvalues
    change Y - μ • (1 : Matrix (Fin n) (Fin n) ℝ) = U * diagonal (fun i => ev i - μ) * Uᴴ
    have hspec' : Y = U * diagonal ev * Uᴴ := hspec
    rw [hspec', hmu_id, ← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_sub]
  rw [hdiff]
  have hdiag : (diagonal (fun i : Fin n => hH.eigenvalues i - μ)).PosSemidef :=
    PosSemidef.diagonal fun i => sub_nonneg.mpr (hμ i)
  exact hdiag.mul_mul_conjTranspose_same U

/-- **Proposition 1 of Pataki–Touzov (2024)**: if `L^⊥ ∩ S_{++}^n` is nonempty, then
`L ∩ S_+^n = {0}`. -/
theorem RealSDP.StrictlyDualFeasible.trivialLinearPSDIntersection {m n : ℕ} {P : RealSDP m n}
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : P.StrictlyDualFeasible Y) :
    P.TrivialLinearPSDIntersection := by
  intro x hX
  by_cases hn : n = 0
  · subst hn
    ext a
    exact Fin.elim0 a
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    obtain ⟨i_min, _, hmin⟩ :=
      Finset.exists_min_image Finset.univ hY.1.isHermitian.eigenvalues Finset.univ_nonempty
    let μ : ℝ := hY.1.isHermitian.eigenvalues i_min
    have hμ_pos : 0 < μ := hY.1.eigenvalues_pos i_min
    have hYμ : (Y - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
      sub_smul_one_posSemidef_of_le_eigenvalues hY.1.isHermitian fun i =>
        hmin i (Finset.mem_univ i)
    have htr_nonneg : 0 ≤ (P.homEval x * (Y - μ • 1)).trace :=
      posSemidef_trace_mul_nonneg hX hYμ
    have htr_expand :
        (P.homEval x * (Y - μ • 1)).trace = -μ * (P.homEval x).trace := by
      rw [mul_sub, trace_sub, homEval_trace_mul_eq_zero hY.2 x, mul_smul_comm, mul_one,
        trace_smul, smul_eq_mul]
      ring
    have hX_tr_nonneg : 0 ≤ (P.homEval x).trace := hX.trace_nonneg
    have hX_tr_zero : (P.homEval x).trace = 0 := by
      nlinarith [htr_nonneg, htr_expand, hμ_pos, hX_tr_nonneg]
    exact hX.trace_eq_zero_iff.mp hX_tr_zero

private lemma posSemidef_entry_eq_zero_of_diag_eq_zero {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosSemidef) {a : Fin n} (ha : Y a a = 0) (b : Fin n) :
    Y a b = 0 ∧ Y b a = 0 := by
  let ea : Fin n → ℝ := Pi.single a 1
  have hquad : star ea ⬝ᵥ (Y *ᵥ ea) = 0 := by
    simpa [ea, dotProduct, mulVec, Pi.single_apply] using ha
  have hmul : Y *ᵥ ea = 0 := hY.dotProduct_mulVec_zero_iff.mp hquad
  have hba : Y b a = 0 := by
    have hb := congrFun hmul b
    simpa [ea, mulVec, Pi.single_apply] using hb
  have hsymm : Y.IsSymm := by simpa [isHermitian_iff_isSymm] using hY.isHermitian
  exact ⟨(hsymm.apply b a).trans hba, hba⟩

/-- Facial reduction zeroing lemma: any `Y ⪰ 0` orthogonal to a regular facial reduction sequence
`(C_0, ..., C_{k-1})` vanishes identically on its first `r_0 + ... + r_{k-1}` rows and columns,
regardless of the unconstrained `×` entries of `C_i`. -/
lemma regularFacialReduction_zero_of_posSemidef {n k : ℕ} {r : Fin k → ℕ}
    {C : Fin k → Matrix (Fin n) (Fin n) ℝ} (hC : IsRegularFacialReductionSeq r C)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosSemidef)
    (horth : ∀ i : Fin k, (C i * Y).trace = 0) :
    ∀ (a b : Fin n), a.1 < (∑ i : Fin k, r i) → Y a b = 0 := by
  let pref : ℕ → ℕ := fun t => ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < t), r j
  suffices hstep : ∀ t : ℕ, t ≤ k → ∀ (a b : Fin n), a.1 < pref t → Y a b = 0 by
    intro a b ha
    have hpref_k : pref k = ∑ i : Fin k, r i := by
      unfold pref
      have hfilt : Finset.univ.filter (fun j : Fin k => j.1 < k) = Finset.univ := by
        ext j
        simp
      rw [hfilt]
    exact hstep k le_rfl a b (hpref_k.symm ▸ ha)
  intro t
  induction t with
  | zero =>
      intro _ a _ ha
      have h0 : pref 0 = 0 := by simp [pref]
      omega
  | succ t ih =>
      intro htk a b ha
      have hlt : t < k := Nat.lt_of_succ_le htk
      let i : Fin k := ⟨t, hlt⟩
      have hi_pref : pref t = blockPrefixSum r i := by
        unfold pref blockPrefixSum
        rfl
      have hnext : pref (t + 1) = blockPrefixSum r i + r i := by
        unfold pref blockPrefixSum
        have hsplit :
            Finset.univ.filter (fun j : Fin k => j.1 < t + 1) =
              insert i (Finset.univ.filter (fun j : Fin k => j < i)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.lt_def, i]
          omega
        rw [hsplit, Finset.sum_insert]
        · omega
        · simp [i]
      have hprev := ih (Nat.le_of_lt hlt)
      have hsymm : Y.IsSymm := by simpa [isHermitian_iff_isSymm] using hY.isHermitian
      -- Evaluate `trace (C i * Y)` by splitting off zeroed rows/columns `< blockPrefixSum r i`.
      let S : Finset (Fin n) :=
        Finset.univ.filter (fun u : Fin n => blockPrefixSum r i ≤ u.1 ∧ u.1 < blockPrefixSum r i + r i)
      have htr_eq : (C i * Y).trace = ∑ u ∈ S, Y u u := by
        rw [trace, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [diag_apply, mul_apply]
        by_cases hu : blockPrefixSum r i ≤ u.1
        · have hinner :
              ∑ v : Fin n, C i u v * Y v u =
                if u.1 < blockPrefixSum r i + r i then Y u u else 0 := by
            split_ifs with hu2
            · rw [Finset.sum_eq_single u]
              · have hC_uu := hC.trailing_block i u u hu hu
                simp [hu2] at hC_uu
                simp [hC_uu]
              · intro v _ hvu
                by_cases hv : blockPrefixSum r i ≤ v.1
                · have hC_uv := hC.trailing_block i u v hu hv
                  by_cases hv2 : v.1 < blockPrefixSum r i + r i
                  · simp [hu2, hv2, hvu.symm] at hC_uv
                    simp [hC_uv]
                  · simp [hu2, hv2] at hC_uv
                    simp [hC_uv]
                · have hYv : Y v u = 0 :=
                    hprev v u (by rw [hi_pref]; exact Nat.lt_of_not_ge hv)
                  simp [hYv]
              · simp
            · refine Finset.sum_eq_zero fun v _ => ?_
              by_cases hv : blockPrefixSum r i ≤ v.1
              · have hC_uv := hC.trailing_block i u v hu hv
                simp [hu2] at hC_uv
                simp [hC_uv]
              · have hYv : Y v u = 0 :=
                  hprev v u (by rw [hi_pref]; exact Nat.lt_of_not_ge hv)
                simp [hYv]
          simpa [hu] using hinner
        · have hu_lt : u.1 < pref t := by
            rw [hi_pref]
            exact Nat.lt_of_not_ge hu
          have hzero : ∑ v : Fin n, C i u v * Y v u = 0 := by
            refine Finset.sum_eq_zero fun v _ => ?_
            have hYuv : Y u v = 0 := hprev u v hu_lt
            have hYvu : Y v u = 0 := (hsymm.apply u v).trans hYuv
            simp [hYvu]
          simp [hu, hzero]
      have hsum_zero : ∑ u ∈ S, Y u u = 0 := by linarith [horth i, htr_eq]
      have hall_zero : ∀ u ∈ S, Y u u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hY.diag_nonneg).mp hsum_zero
      rw [hnext] at ha
      by_cases ha_old : a.1 < blockPrefixSum r i
      · exact hprev a b (by rwa [hi_pref])
      · have ha_mem : a ∈ S := by
          simp [S, Nat.le_of_not_lt ha_old, ha]
        exact (posSemidef_entry_eq_zero_of_diag_eq_zero hY (hall_zero a ha_mem) b).1

/-- Any regular facial reduction sequence orthogonal to a strictly positive definite matrix
`Y ≻ 0` has identically zero block sizes (`∑ i, r_i = 0` and `r_i = 0` for all `i`). -/
theorem regularFacialReduction_blocks_zero_of_posDef {n k : ℕ} {r : Fin k → ℕ}
    {C : Fin k → Matrix (Fin n) (Fin n) ℝ} (hC : IsRegularFacialReductionSeq r C)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef)
    (horth : ∀ i : Fin k, (C i * Y).trace = 0) :
    ∑ i : Fin k, r i = 0 := by
  by_contra hne
  have hpos : 0 < ∑ i : Fin k, r i := Nat.pos_of_ne_zero hne
  have hn_pos : 0 < n := lt_of_lt_of_le hpos hC.total_le
  let a0 : Fin n := ⟨0, hn_pos⟩
  have h00 : Y a0 a0 = 0 :=
    regularFacialReduction_zero_of_posSemidef hC hY.posSemidef horth a0 a0 hpos
  exact (hY.diag_pos (i := a0)).ne' h00

/-- A semidefinite program with a strictly positive definite dual-orthogonal witness admits no
nontrivial regular facial reduction sequence. -/
theorem RealSDP.StrictlyDualFeasible.not_hasNontrivialRegularFacialReduction {m n : ℕ}
    {P : RealSDP m n} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : P.StrictlyDualFeasible Y) :
    ¬ P.HasNontrivialRegularFacialReduction := by
  rintro ⟨k, r, idx, hC, hpos⟩
  have hzero : ∑ i : Fin k, r i = 0 :=
    regularFacialReduction_blocks_zero_of_posDef hC hY.1 fun i => hY.2.2 (idx i)
  omega

/-- Strict dual feasibility (`L^⊥ ∩ S_{++}^n ≠ ∅`) is invariant under all affine reformulations
`(M, T, c) ∈ GL_m(ℝ) × GL_n(ℝ) × ℝ^m` (and in particular all Definition 2 reformulations). -/
theorem RealSDP.StrictlyDualFeasible.of_affineReformulation {m n : ℕ} {P P' : RealSDP m n}
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : P.StrictlyDualFeasible Y)
    (href : P.AffineReformulation P') :
    ∃ Y' : Matrix (Fin n) (Fin n) ℝ, P'.StrictlyDualFeasible Y' := by
  rcases href with ⟨M, T, c, hA, _⟩
  let S : Matrix (Fin n) (Fin n) ℝ := (T⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ).1
  refine ⟨S * Y * Sᵀ, ?_, ?_, ?_⟩
  · have hS_unit : IsUnit S := Units.isUnit T⁻¹
    have hstar : star S = Sᵀ := rfl
    rw [← hstar]
    exact (hS_unit.posDef_star_right_conjugate_iff).mpr hY.1
  · have hsymm : Y.IsSymm := hY.2.1
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hsymm.eq, mul_assoc]
  · intro i
    rw [hA i]
    have hTS : T.1 * S = 1 := Units.mul_inv T
    have hSTt : Sᵀ * T.1ᵀ = 1 := by
      rw [← transpose_mul, hTS, transpose_one]
    let X : Matrix (Fin n) (Fin n) ℝ := ∑ j : Fin m, M.1 i j • P.A j
    calc
      ((T.1ᵀ * X * T.1) * (S * Y * Sᵀ)).trace
          = (Sᵀ * ((T.1ᵀ * X * T.1) * (S * Y))).trace := by
              rw [show (T.1ᵀ * X * T.1) * (S * Y * Sᵀ) =
                  ((T.1ᵀ * X * T.1) * (S * Y)) * Sᵀ by simp [mul_assoc]]
              exact trace_mul_comm _ Sᵀ
      _ = ((Sᵀ * T.1ᵀ) * X * (T.1 * S) * Y).trace := by
            simp only [mul_assoc]
      _ = (X * Y).trace := by
            rw [hSTt, hTS, one_mul, mul_one]
      _ = 0 := by
            dsimp [X]
            rw [Finset.sum_mul, trace_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [smul_mul_assoc, trace_smul, hY.2.2 j, smul_eq_mul, mul_zero]

/-- If `P` admits a strictly positive definite dual-orthogonal matrix `Y`, then **no** affine
reformulation `P'` of `P` (hence no Pataki–Touzov Definition 2 reformulation and no congruence
transformation) admits a nontrivial regular facial reduction sequence. -/
theorem RealSDP.StrictlyDualFeasible.not_hasNontrivialRegularFacialReduction_of_affineReformulation
    {m n : ℕ} {P P' : RealSDP m n} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : P.StrictlyDualFeasible Y) (href : P.AffineReformulation P') :
    ¬ P'.HasNontrivialRegularFacialReduction := by
  obtain ⟨Y', hY'⟩ := hY.of_affineReformulation href
  exact hY'.not_hasNontrivialRegularFacialReduction

theorem RealSDP.StrictlyDualFeasible.not_hasNontrivialRegularFacialReduction_of_reformulation
    {m n : ℕ} {P P' : RealSDP m n} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : P.StrictlyDualFeasible Y) (href : P.Reformulation P') :
    ¬ P'.HasNontrivialRegularFacialReduction :=
  hY.not_hasNontrivialRegularFacialReduction_of_affineReformulation href.toAffineReformulation

theorem RealSDP.StrictlyDualFeasible.not_hasNontrivialRegularFacialReduction_of_congruence
    {m n : ℕ} {P P' : RealSDP m n} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : P.StrictlyDualFeasible Y) (href : P.CongruenceReformulation P') :
    ¬ P'.HasNontrivialRegularFacialReduction :=
  hY.not_hasNontrivialRegularFacialReduction_of_reformulation href.toReformulation

private lemma posDef_abs_entry_le_avg_diag {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosDef) (a b : Fin n) :
    |Y a b| ≤ (Y a a + Y b b) / 2 := by
  have hcs := hY.star_dotProduct_mulVec_mul_le (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ))
  have hsq : Y a b * Y a b ≤ Y a a * Y b b := by
    have hsymm : Y.IsSymm := by simpa [isHermitian_iff_isSymm] using hY.isHermitian
    simpa [dotProduct, mulVec, Pi.single_apply, hsymm.apply b a] using hcs
  have ha : 0 ≤ Y a a := (hY.diag_pos (i := a)).le
  have hb : 0 ≤ Y b b := (hY.diag_pos (i := b)).le
  have h4 : (2 * |Y a b|) ^ 2 ≤ (Y a a + Y b b) ^ 2 := by
    have hab2 : |Y a b| ^ 2 = Y a b * Y a b := by rw [sq_abs, sq]
    nlinarith [sq_nonneg (Y a a - Y b b)]
  have hnonneg : 0 ≤ Y a a + Y b b := add_nonneg ha hb
  have hle : 2 * |Y a b| ≤ Y a a + Y b b := by
    nlinarith [sq_abs (2 * |Y a b|), abs_nonneg (Y a b)]
  linarith

private lemma posDef_trace_eq_sum_eigenvalues {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hH : Y.IsHermitian) :
    Y.trace = ∑ i : Fin n, hH.eigenvalues i := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let ev : Fin n → ℝ := hH.eigenvalues
  have hU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hspec : Y = U * diagonal ev * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  change Y.trace = ∑ i : Fin n, ev i
  calc
    Y.trace = ((U * diagonal ev) * Uᴴ).trace := congrArg Matrix.trace hspec
    _ = (Uᴴ * (U * diagonal ev)).trace := trace_mul_comm _ Uᴴ
    _ = ((Uᴴ * U) * diagonal ev).trace := by rw [mul_assoc]
    _ = (diagonal ev).trace := by rw [hU, one_mul]
    _ = ∑ i : Fin n, ev i := by simp [trace, diagonal]

/-- **Dual spectral condition-number inequality**: for every feasible `x ∈ F(P)` and every
strictly positive definite dual-orthogonal witness `Y ∈ L^⊥ ∩ S_{++}^n`, if `|B_{a,b}| ≤ K`, then
$$\operatorname{tr}(S(x)) \cdot \lambda_{\min}(Y) \le (B * Y).\operatorname{trace}
  \le K \cdot n^2 \cdot \lambda_{\max}(Y).$$ -/
theorem dual_spectral_condition_bound {m n : ℕ} (hn : 0 < n) {P : RealSDP m n}
    {K : ℝ} (hK : 0 ≤ K) (hB : ∀ a b : Fin n, |P.B a b| ≤ K)
    {x : Fin m → ℝ} (hx : P.Feasible x)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : P.StrictlyDualFeasible Y) :
    ∃ i_min i_max : Fin n,
      0 < hY.1.isHermitian.eigenvalues i_min ∧
      (P.eval x).trace * hY.1.isHermitian.eigenvalues i_min ≤ (P.B * Y).trace ∧
      (P.B * Y).trace ≤ K * (n : ℝ) ^ 2 * hY.1.isHermitian.eigenvalues i_max := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let hH := hY.1.isHermitian
  obtain ⟨i_min, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  obtain ⟨i_max, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  refine ⟨i_min, i_max, hY.1.eigenvalues_pos i_min, ?_, ?_⟩
  · let μ : ℝ := hH.eigenvalues i_min
    have hYμ : (Y - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
      sub_smul_one_posSemidef_of_le_eigenvalues hH fun i => hmin i (Finset.mem_univ i)
    have hnonneg : 0 ≤ (P.eval x * (Y - μ • 1)).trace :=
      posSemidef_trace_mul_nonneg hx hYμ
    have hexp :
        (P.eval x * (Y - μ • 1)).trace =
          (P.B * Y).trace - (P.eval x).trace * μ := by
      rw [mul_sub, trace_sub, eval_trace_mul_eq_of_dualOrthogonal hY.2 x,
        mul_smul_comm, mul_one, trace_smul, smul_eq_mul]
      ring
    linarith
  · have hBY_le : (P.B * Y).trace ≤ ∑ a : Fin n, ∑ b : Fin n, K * |Y b a| := by
      rw [trace]
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [diag_apply, mul_apply]
      refine Finset.sum_le_sum fun b _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hB a b) (abs_nonneg _)
    have hsum_abs : (∑ a : Fin n, ∑ b : Fin n, |Y b a|) ≤ (n : ℝ) * Y.trace := by
      have h1 :
          (∑ a : Fin n, ∑ b : Fin n, |Y b a|) ≤
            ∑ a : Fin n, ∑ b : Fin n, (Y b b + Y a a) / 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          posDef_abs_entry_le_avg_diag hY.1 b a
      have h2 : (∑ a : Fin n, ∑ b : Fin n, (Y b b + Y a a) / 2) = (n : ℝ) * Y.trace := by
        have hsplit :
            (∑ a : Fin n, ∑ b : Fin n, (Y b b + Y a a) / 2) =
              ((∑ a : Fin n, ∑ b : Fin n, Y b b) + (∑ a : Fin n, ∑ b : Fin n, Y a a)) / 2 := by
          simp_rw [← Finset.sum_div, ← Finset.sum_add_distrib]
        rw [hsplit]
        have hs1 : (∑ a : Fin n, ∑ b : Fin n, Y b b) = (n : ℝ) * Y.trace := by
          simp [trace, diag_apply]
        have hs2 : (∑ a : Fin n, ∑ b : Fin n, Y a a) = (n : ℝ) * Y.trace := by
          simp [trace, diag_apply, ← Finset.sum_mul, mul_comm]
        rw [hs1, hs2]
        ring
      exact h1.trans_eq h2
    have htr_le : Y.trace ≤ (n : ℝ) * hH.eigenvalues i_max := by
      rw [posDef_trace_eq_sum_eigenvalues hH]
      have hle :
          (∑ i : Fin n, hH.eigenvalues i) ≤ ∑ _i : Fin n, hH.eigenvalues i_max :=
        Finset.sum_le_sum fun i _ => hmax i (Finset.mem_univ i)
      simpa using hle
    have hpull :
        (∑ a : Fin n, ∑ b : Fin n, K * |Y b a|) = K * ∑ a : Fin n, ∑ b : Fin n, |Y b a| := by
      simp_rw [← Finset.mul_sum]
    calc
      (P.B * Y).trace ≤ ∑ a : Fin n, ∑ b : Fin n, K * |Y b a| := hBY_le
      _ = K * ∑ a : Fin n, ∑ b : Fin n, |Y b a| := hpull
      _ ≤ K * ((n : ℝ) * Y.trace) := mul_le_mul_of_nonneg_left hsum_abs hK
      _ ≤ K * ((n : ℝ) * ((n : ℝ) * hH.eigenvalues i_max)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htr_le (Nat.cast_nonneg n)) hK
      _ = K * (n : ℝ) ^ 2 * hH.eigenvalues i_max := by ring

/-- The feasible spectrahedron of any real semidefinite program is closed in `ℝ^m`. -/
theorem RealSDP.isClosed_feasibleSet {m n : ℕ} (P : RealSDP m n) :
    IsClosed P.feasibleSet := by
  have hcont : Continuous P.eval := by
    unfold RealSDP.eval
    refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_apply i).smul continuous_const
  exact Matrix.posSemidef_is_closed.preimage hcont

/-- Any real semidefinite program whose feasible solutions are coordinatewise bounded by `R` has
a compact feasible spectrahedron in `ℝ^m`. -/
theorem RealSDP.isCompact_feasibleSet_of_coord_bound {m n : ℕ} (P : RealSDP m n) {R : ℝ}
    (hbound : ∀ x ∈ P.feasibleSet, ∀ i : Fin m, |x i| ≤ R) :
    IsCompact P.feasibleSet := by
  refine Metric.isCompact_of_isClosed_isBounded P.isClosed_feasibleSet ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℝ)]
  refine ⟨max R 0, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
  intro i
  simpa [Real.norm_eq_abs] using (hbound x hx i).trans (le_max_left R 0)

end TruthMines.ExactSdpFeasibility
