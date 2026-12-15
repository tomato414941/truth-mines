import TruthMines.ShannonCapacityComputability.FiniteTensorSoundness

/-!
# Model-Fidelity Analysis of the Literal Section 6.2 Mixed Positivity Formula `0 ≤ U_{g,0} U_{0,g}† ≤ 1`

In Section 6.2 (`\subsection{Quantizing Transitions}`, line 346) of `arXiv:2403.10985v1`,
Meiburg writes:
> *"The requirement that they are isometries reads `0 ⪯ U_{i,0} U_{0,i}† ⪯ I`."*

whereas Section 6.4.1 (*Completeness*, embedding any `k`-state reversible partial DFA on
`ℂ^k ⊗ ℂ^k` via subpermutation matrices `U_{g,0} = T_g ⊗ I_k`, `U_{0,g} = I_k ⊗ T_g`) and
Appendix B display the unmixed partial-isometry / contraction bounds
`0 ⪯ U_{i,0}† U_{i,0} ⪯ I`, `0 ⪯ U_{i,0} U_{i,0}† ⪯ I`.

This module provides **model-fidelity justification** for adopting the unmixed §6.4.1 / Appendix-B
transition formulation in our headline separation, while recording the exact behavior of the
literal §6.2 mixed formula `0 ≤ U_{g,0} U_{0,g}† ≤ 1` (`IsLiteralMixedCoreValid`):

1. **Exact Finite-Dimensional Tensor Value `= 1` on Complete Graphs Under Literal §6.2**:
   Even if the unmixed partial-isometry / contraction hypotheses are omitted altogether and
   replaced solely by the literal mixed inequality `0 ≤ U_{g,0} U_{0,g}† ≤ 1`, swap conjugation
   `S U_{g,0} S = U_{0,g}` (`S = S†`, `S² = 1`) automatically implies `‖A_g‖ ≤ 1` and `‖B_g‖ ≤ 1`
   on every nonempty finite bipartite tensor space `ℂ^{d_A} ⊗ ℂ^{d_B}` (for arbitrary swap
   involutions `S`), yielding
   `meiburgLiteralForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1` and
   `meiburgLiteralBackwardFiniteTensorValue (⊤ : SimpleGraph V) = 1`.

2. **Incompatibility of Literal §6.2 With Meiburg's §6.4.1 Reversible-DFA Completeness**:
   * For **every** finite simple graph `G : SimpleGraph V`, **every** state count `k : ℕ`, and
     **every** `k`-state reversible partial DFA `M` embedded on `ℂ^k ⊗ ℂ^k` via Meiburg's §6.4.1
     prescription (`U_{g,0} = T_g ⊗ I_k`, `U_{0,g} = I_k ⊗ T_g`, `D = diag`), satisfying the
     literal mixed condition `0 ≤ U_{g,0} U_{0,g}† ≤ 1` (under **either** §6.2 forward closure or
     Algorithm-1 backwards closure of `F`) forces every transition operator `T_g` to be
     self-adjoint (`star T_g = T_g`), forces the enabled symbols at every state to form an
     independent set of `G`, and caps every achievable objective score at `G.indepNum` (`α(G)`).
   * On the `5`-cycle `C_5 = SimpleGraph.cycleGraph 5` (where `α(C_5) = 2 < √5 ≤ Θ(C_5)`),
     Meiburg's explicit Appendix-A `6`-state reversible partial DFA embedding `meiburgC5NPO` on
     `ℂ^6 ⊗ ℂ^6` satisfies our unmixed `IsMeiburgBackwardNPO (cycleGraph 5)` constraints and
     achieves exact objective eigenvalue `√5` (`√5 ≤ meiburgBackwardFiniteTensorValue (cycleGraph 5)`),
     whereas under the literal §6.2 mixed condition `meiburgC5NPO` is infeasible and **no**
     `k`-state §6.4.1 reversible-DFA embedding of any size `k` can exceed `2 < √5`.

Whether the finite-dimensional tensor-product value and the general commuting-operator value agree
under the literal §6.2 mixed inequality `0 ≤ U_{g,0} U_{0,g}† ≤ 1` remains open.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph ContinuousLinearMap InnerProductSpace RCLike TruthMines.ShannonCapacitySevenCycle
open scoped ComplexConjugate

noncomputable section

/-! ## Part 1: Automatic contraction and exact tensor value `= 1` on `K_V` under literal §6.2 -/

/-- Product vector `(u ⊗ v)(a, b) = u_a * v_b` in `EuclideanSpace ℂ (Fin dA × Fin dB)`. -/
def prodVec {dA dB : ℕ}
    (u : EuclideanSpace ℂ (Fin dA)) (v : EuclideanSpace ℂ (Fin dB)) :
    EuclideanSpace ℂ (Fin dA × Fin dB) :=
  WithLp.toLp 2 (fun p => u.ofLp p.1 * v.ofLp p.2)

theorem norm_prodVec {dA dB : ℕ}
    (u : EuclideanSpace ℂ (Fin dA)) (v : EuclideanSpace ℂ (Fin dB)) :
    ‖prodVec u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖prodVec u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ p : Fin dA × Fin dB, ‖u.ofLp p.1 * v.ofLp p.2‖ ^ 2) = _
    simp_rw [norm_mul, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp hsq

theorem kronLeft_prodVec {dA dB : ℕ}
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (u : EuclideanSpace ℂ (Fin dA)) (v : EuclideanSpace ℂ (Fin dB)) :
    kronLeft T (prodVec u v) = prodVec (T u) v := by
  ext ⟨a, b⟩
  have hslice : sliceLeft b (prodVec u v) = (v.ofLp b) • u := by
    ext a'
    change u.ofLp a' * v.ofLp b = v.ofLp b * u.ofLp a'
    ring
  change (T (sliceLeft b (prodVec u v))).ofLp a = (T u).ofLp a * v.ofLp b
  rw [hslice, map_smul]
  change v.ofLp b * (T u).ofLp a = (T u).ofLp a * v.ofLp b
  ring

theorem kronRight_prodVec {dA dB : ℕ}
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (u : EuclideanSpace ℂ (Fin dA)) (v : EuclideanSpace ℂ (Fin dB)) :
    kronRight R (prodVec u v) = prodVec u (R v) := by
  ext ⟨a, b⟩
  have hslice : sliceRight a (prodVec u v) = (u.ofLp a) • v := by
    ext b'
    rfl
  change (R (sliceRight a (prodVec u v))).ofLp b = u.ofLp a * (R v).ofLp b
  rw [hslice, map_smul]
  rfl

theorem norm_kronLeft_le {dA dB : ℕ}
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :
    ‖kronLeft (dB := dB) T‖ ≤ ‖T‖ := by
  refine opNorm_le_bound _ (norm_nonneg T) fun ψ => ?_
  have hsq : ‖kronLeft (dB := dB) T ψ‖ ^ 2 ≤ (‖T‖ * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    have hslice_le : ∀ b : Fin dB,
        (∑ a : Fin dA, ‖(kronLeft T ψ).ofLp (a, b)‖ ^ 2) ≤
          ‖T‖ ^ 2 * (∑ a : Fin dA, ‖ψ.ofLp (a, b)‖ ^ 2) := by
      intro b
      have h1 : (∑ a : Fin dA, ‖(kronLeft T ψ).ofLp (a, b)‖ ^ 2) = ‖T (sliceLeft b ψ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      have h2 : (∑ a : Fin dA, ‖ψ.ofLp (a, b)‖ ^ 2) = ‖sliceLeft b ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      rw [h1, h2, ← mul_pow]
      exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg _)) |>.mpr
        (le_opNorm T (sliceLeft b ψ))
    calc
      (∑ b : Fin dB, ∑ a : Fin dA, ‖(kronLeft T ψ).ofLp (a, b)‖ ^ 2)
          ≤ ∑ b : Fin dB, ‖T‖ ^ 2 * (∑ a : Fin dA, ‖ψ.ofLp (a, b)‖ ^ 2) :=
            Finset.sum_le_sum fun b _ => hslice_le b
      _ = ‖T‖ ^ 2 * (∑ b : Fin dB, ∑ a : Fin dA, ‖ψ.ofLp (a, b)‖ ^ 2) := by
            rw [← Finset.mul_sum]
      _ = (‖T‖ * ‖ψ‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg ψ))).mp hsq

theorem norm_kronRight_le {dA dB : ℕ}
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    ‖kronRight (dA := dA) R‖ ≤ ‖R‖ := by
  refine opNorm_le_bound _ (norm_nonneg R) fun ψ => ?_
  have hsq : ‖kronRight (dA := dA) R ψ‖ ^ 2 ≤ (‖R‖ * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hslice_le : ∀ a : Fin dA,
        (∑ b : Fin dB, ‖(kronRight R ψ).ofLp (a, b)‖ ^ 2) ≤
          ‖R‖ ^ 2 * (∑ b : Fin dB, ‖ψ.ofLp (a, b)‖ ^ 2) := by
      intro a
      have h1 : (∑ b : Fin dB, ‖(kronRight R ψ).ofLp (a, b)‖ ^ 2) = ‖R (sliceRight a ψ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      have h2 : (∑ b : Fin dB, ‖ψ.ofLp (a, b)‖ ^ 2) = ‖sliceRight a ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      rw [h1, h2, ← mul_pow]
      exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg _)) |>.mpr
        (le_opNorm R (sliceRight a ψ))
    calc
      (∑ a : Fin dA, ∑ b : Fin dB, ‖(kronRight R ψ).ofLp (a, b)‖ ^ 2)
          ≤ ∑ a : Fin dA, ‖R‖ ^ 2 * (∑ b : Fin dB, ‖ψ.ofLp (a, b)‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => hslice_le a
      _ = ‖R‖ ^ 2 * (∑ a : Fin dA, ∑ b : Fin dB, ‖ψ.ofLp (a, b)‖ ^ 2) := by
            rw [← Finset.mul_sum]
      _ = (‖R‖ * ‖ψ‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg ψ))).mp hsq

theorem norm_kronLeft_eq {dA dB : ℕ} (hdB : 0 < dB)
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :
    ‖kronLeft (dB := dB) T‖ = ‖T‖ := by
  apply le_antisymm (norm_kronLeft_le T)
  let e₀ : EuclideanSpace ℂ (Fin dB) := EuclideanSpace.single ⟨0, hdB⟩ (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine opNorm_le_bound T (norm_nonneg _) fun u => ?_
  have h1 := le_opNorm (kronLeft (dB := dB) T) (prodVec u e₀)
  rwa [kronLeft_prodVec, norm_prodVec, norm_prodVec, he₀, mul_one, mul_one] at h1

theorem norm_kronRight_eq {dA dB : ℕ} (hdA : 0 < dA)
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    ‖kronRight (dA := dA) R‖ = ‖R‖ := by
  apply le_antisymm (norm_kronRight_le R)
  let e₀ : EuclideanSpace ℂ (Fin dA) := EuclideanSpace.single ⟨0, hdA⟩ (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine opNorm_le_bound R (norm_nonneg _) fun v => ?_
  have h1 := le_opNorm (kronRight (dA := dA) R) (prodVec e₀ v)
  rwa [kronRight_prodVec, norm_prodVec, norm_prodVec, he₀, one_mul, one_mul] at h1

theorem norm_eq_of_swap_intertwine {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S L R : H →L[ℂ] H} (hsa : star S = S) (hsq : S * S = 1) (hint : S * L = R * S) :
    ‖L‖ = ‖R‖ := by
  have hS_le : ‖S‖ ≤ 1 := by
    apply norm_le_one_of_star_mul_le_one
    rw [hsa, hsq]
  have hR_eq : R = S * L * S := by
    calc
      R = R * 1 := (mul_one R).symm
      _ = R * (S * S) := by rw [hsq]
      _ = (R * S) * S := (mul_assoc R S S).symm
      _ = S * L * S := by rw [← hint]
  have hL_eq : L = S * R * S := by
    calc
      L = 1 * L := (one_mul L).symm
      _ = (S * S) * L := by rw [hsq]
      _ = S * (S * L) := mul_assoc S S L
      _ = S * (R * S) := by rw [hint]
      _ = S * R * S := (mul_assoc S R S).symm
  apply le_antisymm
  · calc
      ‖L‖ = ‖S * R * S‖ := by rw [hL_eq]
      _ ≤ ‖S * R‖ * ‖S‖ := opNorm_comp_le _ _
      _ ≤ (‖S‖ * ‖R‖) * ‖S‖ := mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖R‖) * 1 := by
          have h1 : ‖S‖ * ‖R‖ ≤ 1 * ‖R‖ := mul_le_mul_of_nonneg_right hS_le (norm_nonneg _)
          exact mul_le_mul h1 hS_le (norm_nonneg _) (by positivity)
      _ = ‖R‖ := by ring
  · calc
      ‖R‖ = ‖S * L * S‖ := by rw [hR_eq]
      _ ≤ ‖S * L‖ * ‖S‖ := opNorm_comp_le _ _
      _ ≤ (‖S‖ * ‖L‖) * ‖S‖ := mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖L‖) * 1 := by
          have h1 : ‖S‖ * ‖L‖ ≤ 1 * ‖L‖ := mul_le_mul_of_nonneg_right hS_le (norm_nonneg _)
          exact mul_le_mul h1 hS_le (norm_nonneg _) (by positivity)
      _ = ‖L‖ := by ring

/-- On any nonempty finite bipartite tensor space `ℂ^{dA} ⊗ ℂ^{dB}` (`0 < dA`, `0 < dB`), the
literal §6.2 mixed condition `0 ≤ U_{g,0} U_{0,g}† ≤ 1` together with swap conjugation
`S U_{g,0} S = U_{0,g}` automatically implies the individual contraction bounds
`‖U_{g,0}‖ ≤ 1` and `‖U_{0,g}‖ ≤ 1` (for arbitrary swap involutions `S`). -/
theorem IsLiteralMixedCoreValid.toContractionCoreValid {V : Type*} {G : SimpleGraph V}
    {dA dB : ℕ} (hdA : 0 < dA) (hdB : 0 < dB)
    {A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))}
    {B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))}
    {op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))}
    (h : IsLiteralMixedCoreValid G op)
    (hUL : ∀ g : V, op.U_L g = kronLeft (A g))
    (hUR : ∀ h : V, op.U_R h = kronRight (B h)) :
    IsContractionCoreValid G op := by
  have hnorm_ul : ∀ g : V, ‖op.U_L g‖ ≤ 1 := by
    intro g
    have hX_le : ‖op.U_L g * star (op.U_R g)‖ ≤ 1 :=
      norm_le_one_of_nonneg_of_le_one (h.mixed_le g).1 (h.mixed_le g).2
    have hAB_eq : ‖A g‖ = ‖B g‖ := by
      rw [← norm_kronLeft_eq hdB (A g), ← norm_kronRight_eq hdA (B g), ← hUL g, ← hUR g]
      exact norm_eq_of_swap_intertwine h.swap_selfAdjoint h.swap_sq (h.swap_intertwine g)
    have hprod_le : ∀ (u : EuclideanSpace ℂ (Fin dA)) (v : EuclideanSpace ℂ (Fin dB)),
        ‖A g u‖ * ‖(star (B g)) v‖ ≤ ‖u‖ * ‖v‖ := by
      intro u v
      have hvec : (op.U_L g * star (op.U_R g)) (prodVec u v) =
          prodVec (A g u) ((star (B g)) v) := by
        rw [hUL g, hUR g, kronRight_star]
        change kronLeft (A g) (kronRight (star (B g)) (prodVec u v)) = _
        rw [kronRight_prodVec, kronLeft_prodVec]
      calc
        ‖A g u‖ * ‖(star (B g)) v‖ = ‖prodVec (A g u) ((star (B g)) v)‖ :=
          (norm_prodVec _ _).symm
        _ = ‖(op.U_L g * star (op.U_R g)) (prodVec u v)‖ := by rw [← hvec]
        _ ≤ ‖op.U_L g * star (op.U_R g)‖ * ‖prodVec u v‖ := le_opNorm _ _
        _ ≤ 1 * ‖prodVec u v‖ := mul_le_mul_of_nonneg_right hX_le (norm_nonneg _)
        _ = ‖u‖ * ‖v‖ := by rw [one_mul, norm_prodVec]
    have hmul_norm : ‖A g‖ * ‖star (B g)‖ ≤ 1 := by
      have h1 : ∀ v : EuclideanSpace ℂ (Fin dB), ‖A g‖ * ‖(star (B g)) v‖ ≤ ‖v‖ := by
        intro v
        by_cases hv0 : ‖(star (B g)) v‖ = 0
        · rw [hv0, mul_zero]; exact norm_nonneg v
        · have hv_pos : 0 < ‖(star (B g)) v‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
          rw [← le_div_iff₀ hv_pos]
          refine opNorm_le_bound (A g) (div_nonneg (norm_nonneg v) hv_pos.le) fun u => ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ hv_pos, mul_comm ‖v‖ ‖u‖]
          exact hprod_le u v
      by_cases hA0 : ‖A g‖ = 0
      · rw [hA0, zero_mul]; exact zero_le_one
      · have hA_pos : 0 < ‖A g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0)
        rw [mul_comm, ← le_div_iff₀ hA_pos]
        refine opNorm_le_bound (star (B g)) (by positivity) fun v => ?_
        rw [one_div_mul_eq_div, le_div_iff₀ hA_pos, mul_comm]
        exact h1 v
    have hstarB : ‖star (B g)‖ = ‖A g‖ := by
      change ‖adjoint (B g)‖ = ‖A g‖
      rw [LinearIsometryEquiv.norm_map, hAB_eq]
    rw [hstarB] at hmul_norm
    have hAsq : ‖A g‖ ^ 2 ≤ 1 ^ 2 := by simpa [sq] using hmul_norm
    have hA_le : ‖A g‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hAsq
    rwa [hUL g, norm_kronLeft_eq hdB (A g)]
  have hnorm_ur : ∀ g : V, ‖op.U_R g‖ ≤ 1 := by
    intro g
    rw [← norm_eq_of_swap_intertwine h.swap_selfAdjoint h.swap_sq (h.swap_intertwine g)]
    exact hnorm_ul g
  exact
    { comm := h.comm
      prod_eq := h.prod_eq
      norm_ul_le := hnorm_ul
      norm_ur_le := hnorm_ur
      swap_selfAdjoint := h.swap_selfAdjoint
      swap_sq := h.swap_sq
      swap_intertwine := h.swap_intertwine
      diag_selfAdjoint := h.diag_selfAdjoint
      diag_idem := h.diag_idem
      final_selfAdjoint := h.final_selfAdjoint
      final_idem := h.final_idem
      swap_comm_diag := h.swap_comm_diag
      swap_comm_final := h.swap_comm_final
      diag_comm_final := h.diag_comm_final
      diag_le_final := h.diag_le_final
      diag_closed := h.diag_closed
      confusable_orth := h.confusable_orth }

/-- Set of achievable finite-dimensional tensor-product scores under the literal §6.2 mixed
condition `0 ≤ U_{g,0} U_{0,g}† ≤ 1` and forward closure of `F`. -/
def literalForwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (dA dB : ℕ)
      (A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)))
      (B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)))
      (op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))),
      IsMeiburgLiteralForwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeft (A g)) ∧
      (∀ h : V, op.U_R h = kronRight (B h)) ∧
      HasHermitianSqEigenvalue (objectiveOp op) lam }

/-- Set of achievable finite-dimensional tensor-product scores under the literal §6.2 mixed
condition `0 ≤ U_{g,0} U_{0,g}† ≤ 1` and Algorithm-1 backwards closure of `F`. -/
def literalBackwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (dA dB : ℕ)
      (A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)))
      (B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)))
      (op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))),
      IsMeiburgLiteralBackwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeft (A g)) ∧
      (∀ h : V, op.U_R h = kronRight (B h)) ∧
      HasHermitianSqEigenvalue (objectiveOp op) lam }

/-- Finite-dimensional tensor-product value under the literal §6.2 mixed condition (forward
closure). -/
def meiburgLiteralForwardFiniteTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (literalForwardFiniteTensorScoreSet G)

/-- Finite-dimensional tensor-product value under the literal §6.2 mixed condition (backwards
closure). -/
def meiburgLiteralBackwardFiniteTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (literalBackwardFiniteTensorScoreSet G)

private lemma eigenvalue_eq_zero_of_dim_zero {dA dB : ℕ} (h0 : dA = 0 ∨ dB = 0)
    (M : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB))
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue M lam) :
    lam = 0 := by
  have hempty : IsEmpty (Fin dA × Fin dB) := by
    rcases h0 with rfl | rfl
    · exact ⟨fun p => Fin.elim0 p.1⟩
    · exact ⟨fun p => Fin.elim0 p.2⟩
  rcases (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hlam.1).mpr hlam with
      rfl | ⟨_, ψ, hψ, _⟩
  · rfl
  · exfalso
    apply hψ
    ext p
    exact hempty.elim p

theorem bddAbove_literalForwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (literalForwardFiniteTensorScoreSet G) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro lam (rfl | ⟨dA, dB, A, B, op, hvalid, hUL, hUR, hlam⟩)
  · positivity
  · by_cases hd : 0 < dA ∧ 0 < dB
    · exact (hvalid.1.toContractionCoreValid hd.1 hd.2 hUL hUR).eigenvalue_le_card hlam
    · have h0 : dA = 0 ∨ dB = 0 := by omega
      rw [eigenvalue_eq_zero_of_dim_zero h0 _ hlam]
      positivity

theorem bddAbove_literalBackwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (literalBackwardFiniteTensorScoreSet G) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro lam (rfl | ⟨dA, dB, A, B, op, hvalid, hUL, hUR, hlam⟩)
  · positivity
  · by_cases hd : 0 < dA ∧ 0 < dB
    · exact (hvalid.1.toContractionCoreValid hd.1 hd.2 hUL hUR).eigenvalue_le_card hlam
    · have h0 : dA = 0 ∨ dB = 0 := by omega
      rw [eigenvalue_eq_zero_of_dim_zero h0 _ hlam]
      positivity

theorem one_mem_literalFiniteTensorScoreSets {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (1 : ℝ) ∈ literalForwardFiniteTensorScoreSet G ∧ (1 : ℝ) ∈ literalBackwardFiniteTensorScoreSet G := by
  classical
  inhabit V
  let g₀ : V := default
  let E₁ := EuclideanSpace ℂ (Fin 1)
  let H₁ := EuclideanSpace ℂ (Fin 1 × Fin 1)
  let A : V → (E₁ →L[ℂ] E₁) := fun g => if g = g₀ then 1 else 0
  let op : MeiburgNPOOperatorData V H₁ :=
    { U_L := fun g => kronLeft (A g)
      U_R := fun h => kronRight (A h)
      U := fun g h => kronLeft (A g) * kronRight (A h)
      S := swapBipartite 1
      D := 1
      F := 1 }
  have hUgh_zero : ∀ g h : V, G.Adj g h → op.U g h = 0 := by
    intro g h hadj
    have hne : g ≠ h := G.ne_of_adj hadj
    dsimp only [op, A]
    by_cases hg : g = g₀
    · have hh : h ≠ g₀ := fun hh => hne (hg.trans hh.symm)
      simp [hg, hh]
    · simp [hg]
  have h01 : (0 : H₁ →L[ℂ] H₁) ≤ 1 := by
    rw [ContinuousLinearMap.le_def, sub_zero]
    exact isPositive_one
  have hstar1 : star (1 : H₁ →L[ℂ] H₁) = 1 := isPositive_one.isSelfAdjoint
  have hcore : IsLiteralMixedCoreValid G op :=
    { comm := fun g h => kronRight_mul_kronLeft (A g) (A h)
      prod_eq := fun _ _ => rfl
      mixed_le := fun g => by
        dsimp only [op, A]
        split_ifs <;> simp [hstar1, h01]
      swap_selfAdjoint := swapBipartite_star 1
      swap_sq := swapBipartite_sq 1
      swap_intertwine := fun g => swapBipartite_intertwine (A g)
      diag_selfAdjoint := hstar1
      diag_idem := one_mul 1
      final_selfAdjoint := hstar1
      final_idem := one_mul 1
      swap_comm_diag := by simp [op]
      swap_comm_final := by simp [op]
      diag_comm_final := by simp [op]
      diag_le_final := le_refl _
      diag_closed := fun g => by simp [op]
      confusable_orth := fun g h hadj => by
        rw [hUgh_zero g h hadj]; simp }
  have hfwd : IsForwardFinalClosed G op := ⟨fun _ => by simp [op], fun _ _ _ => by simp [op]⟩
  have hbwd : IsBackwardFinalClosed G op := ⟨fun _ => by simp [op], fun _ _ _ => by simp [op]⟩
  have hobj : objectiveOp op = 1 := by
    unfold objectiveOp
    dsimp only [op]
    rw [one_mul, mul_one, Finset.sum_eq_single g₀]
    · simp [A]
    · intro g _ hg; simp [A, hg]
    · intro h; exact False.elim (h (Finset.mem_univ g₀))
  let ψ₁ : H₁ := WithLp.toLp 2 (fun _ => (1 : ℂ))
  have hψ₁ : ψ₁ ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) (0, 0)
    change (1 : ℂ) = 0 at h1
    exact one_ne_zero h1
  have hscore : HasHermitianSqEigenvalue (objectiveOp op) 1 := by
    rw [← hasRightEigenvalue_iff_hasHermitianSqEigenvalue zero_le_one]
    refine Or.inr ⟨zero_lt_one, ψ₁, hψ₁, ?_⟩
    rw [hobj]
    simp
  exact ⟨Or.inr ⟨1, 1, A, A, op, ⟨hcore, hfwd⟩, fun _ => rfl, fun _ => rfl, hscore⟩,
    Or.inr ⟨1, 1, A, A, op, ⟨hcore, hbwd⟩, fun _ => rfl, fun _ => rfl, hscore⟩⟩

/-- **Exact Finite-Dimensional Tensor Value on Complete Graphs Under Literal §6.2 (Forward
Closure)**: `meiburgLiteralForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1`. -/
theorem meiburgLiteralForwardFiniteTensorValue_top_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    meiburgLiteralForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 := by
  apply le_antisymm
  · have h0 : (0 : ℝ) ∈ literalForwardFiniteTensorScoreSet (⊤ : SimpleGraph V) := Or.inl rfl
    apply csSup_le ⟨0, h0⟩
    rintro lam (rfl | ⟨dA, dB, A, B, op, hvalid, hUL, hUR, hlam⟩)
    · norm_num
    · by_cases hd : 0 < dA ∧ 0 < dB
      · exact contractionForward_tensor_eigenvalue_le_one
          ⟨hvalid.1.toContractionCoreValid hd.1 hd.2 hUL hUR, hvalid.2⟩ hUL hUR hlam
      · have h0 : dA = 0 ∨ dB = 0 := by omega
        rw [eigenvalue_eq_zero_of_dim_zero h0 _ hlam]
        norm_num
  · exact le_csSup (bddAbove_literalForwardFiniteTensorScoreSet _)
      (one_mem_literalFiniteTensorScoreSets _).1

/-- **Exact Finite-Dimensional Tensor Value on Complete Graphs Under Literal §6.2 (Backwards
Closure)**: `meiburgLiteralBackwardFiniteTensorValue (⊤ : SimpleGraph V) = 1`. -/
theorem meiburgLiteralBackwardFiniteTensorValue_top_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    meiburgLiteralBackwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 := by
  apply le_antisymm
  · have h0 : (0 : ℝ) ∈ literalBackwardFiniteTensorScoreSet (⊤ : SimpleGraph V) := Or.inl rfl
    apply csSup_le ⟨0, h0⟩
    rintro lam (rfl | ⟨dA, dB, A, B, op, hvalid, hUL, hUR, hlam⟩)
    · norm_num
    · by_cases hd : 0 < dA ∧ 0 < dB
      · exact contractionBackward_tensor_eigenvalue_le_one
          ⟨hvalid.1.toContractionCoreValid hd.1 hd.2 hUL hUR, hvalid.2⟩ hUL hUR hlam
      · have h0 : dA = 0 ∨ dB = 0 := by omega
        rw [eigenvalue_eq_zero_of_dim_zero h0 _ hlam]
        norm_num
  · exact le_csSup (bddAbove_literalBackwardFiniteTensorScoreSet _)
      (one_mem_literalFiniteTensorScoreSets _).2

/-! ## Part 2: Reversible partial DFA §6.4.1 embeddings and the literal §6.2 obstruction on `C_5` -/

/-- Coordinate-mask orthogonal projection on finite-dimensional `EuclideanSpace ℂ α`. -/
def finMaskCLM {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => if P i then v.ofLp i else 0)
      map_add' := fun v w => by
        ext i
        change (if P i then v.ofLp i + w.ofLp i else 0) =
          (if P i then v.ofLp i else 0) + (if P i then w.ofLp i else 0)
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext i
        change (if P i then c * v.ofLp i else 0) = c * (if P i then v.ofLp i else 0)
        split_ifs <;> simp }

@[simp]
theorem finMaskCLM_apply_ofLp {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (v : EuclideanSpace ℂ α) (i : α) :
    (finMaskCLM P v).ofLp i = if P i then v.ofLp i else 0 := rfl

theorem finMaskCLM_star {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    star (finMaskCLM P) = finMaskCLM P := by
  symm
  change finMaskCLM P = adjoint (finMaskCLM P)
  rw [eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, finMaskCLM_apply_ofLp]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem finMaskCLM_idem {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    finMaskCLM P * finMaskCLM P = finMaskCLM P := by
  ext v i
  simp only [mul_apply_eq_comp, finMaskCLM_apply_ofLp]
  split_ifs <;> rfl

theorem finMaskCLM_nonneg {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (0 : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) ≤ finMaskCLM P := by
  rw [ContinuousLinearMap.le_def, sub_zero]
  exact IsPositive.of_isStarProjection ⟨finMaskCLM_idem P, finMaskCLM_star P⟩

theorem finMaskCLM_le_one {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    finMaskCLM P ≤ (1 : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) := by
  rw [ContinuousLinearMap.le_def]
  have hstar1 : star (1 : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) = 1 :=
    isPositive_one.isSelfAdjoint
  refine IsPositive.of_isStarProjection ⟨?_, ?_⟩
  · simp only [IsIdempotentElem, sub_mul, mul_sub, one_mul, mul_one, finMaskCLM_idem, sub_self,
      sub_zero]
  · simp only [IsSelfAdjoint, star_sub, hstar1, finMaskCLM_star]

theorem finMaskCLM_mono {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ i : α, P i → Q i) :
    finMaskCLM P ≤ finMaskCLM Q := by
  rw [proj_le_iff_mul_eq (finMaskCLM_star P) (finMaskCLM_idem P)
    (finMaskCLM_star Q) (finMaskCLM_idem Q)]
  ext v i
  simp only [mul_apply_eq_comp, finMaskCLM_apply_ofLp]
  by_cases hP : P i
  · simp [hP, hPQ i hP]
  · simp [hP]

/-- A `k`-state reversible partial deterministic finite automaton over alphabet `V`
(Meiburg `arXiv:2403.10985v1`, §5 & §6.4.1): each symbol `g : V` induces an injective partial
transition function `step g : Fin k → Option (Fin k)`. -/
structure ReversiblePartialDFA (V : Type*) (k : ℕ) where
  step : V → Fin k → Option (Fin k)
  step_inj : ∀ (g : V) {s₁ s₂ t : Fin k},
    step g s₁ = some t → step g s₂ = some t → s₁ = s₂

/-- Subpermutation linear operator `T_g` on `ℂ^k` associated with symbol `g` of a reversible
partial DFA `M` (`(T_g e_s) = e_t` when `M.step g s = some t`, and `0` when `none`). -/
def dfaSubpermOp {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) (g : V) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        WithLp.toLp 2 (fun t => ∑ s : Fin k, if M.step g s = some t then v.ofLp s else 0)
      map_add' := fun v w => by
        ext t
        change (∑ s : Fin k, if M.step g s = some t then v.ofLp s + w.ofLp s else 0) =
          (∑ s : Fin k, if M.step g s = some t then v.ofLp s else 0) +
          (∑ s : Fin k, if M.step g s = some t then w.ofLp s else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext t
        change (∑ s : Fin k, if M.step g s = some t then c * v.ofLp s else 0) =
          c * (∑ s : Fin k, if M.step g s = some t then v.ofLp s else 0)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp }

/-- Explicit adjoint operator of `dfaSubpermOp M g`. -/
def dfaSubpermAdjOp {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) (g : V) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w =>
        WithLp.toLp 2 (fun s => match M.step g s with
          | some t => w.ofLp t
          | none => 0)
      map_add' := fun u w => by
        ext s
        change (match M.step g s with | some t => u.ofLp t + w.ofLp t | none => 0) =
          (match M.step g s with | some t => u.ofLp t | none => 0) +
          (match M.step g s with | some t => w.ofLp t | none => 0)
        cases M.step g s <;> simp
      map_smul' := fun c w => by
        ext s
        change (match M.step g s with | some t => c * w.ofLp t | none => 0) =
          c * (match M.step g s with | some t => w.ofLp t | none => 0)
        cases M.step g s <;> simp }

theorem dfaSubpermOp_star {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) (g : V) :
    star (dfaSubpermOp M g) = dfaSubpermAdjOp M g := by
  symm
  change dfaSubpermAdjOp M g = adjoint (dfaSubpermOp M g)
  rw [eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, dfaSubpermAdjOp, dfaSubpermOp]
  change (∑ s : Fin k, ⟪(match M.step g s with | some t => x.ofLp t | none => 0), y.ofLp s⟫_ℂ) =
    ∑ t : Fin k, ⟪x.ofLp t, ∑ s : Fin k, if M.step g s = some t then y.ofLp s else 0⟫_ℂ
  simp_rw [inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases hs : M.step g s with
  | none => simp
  | some t₀ =>
      rw [Finset.sum_eq_single t₀]
      · simp
      · intro t _ ht
        have hne : some t₀ ≠ some t := fun h => ht (Option.some.inj h).symm
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ t₀))

theorem star_dfaSubpermOp_mul {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) (g : V) :
    star (dfaSubpermOp M g) * dfaSubpermOp M g =
      finMaskCLM (fun s : Fin k => (M.step g s).isSome) := by
  rw [dfaSubpermOp_star]
  ext v s
  simp only [mul_apply_eq_comp, finMaskCLM_apply_ofLp, dfaSubpermAdjOp, dfaSubpermOp]
  change (match M.step g s with
    | some t => ∑ s' : Fin k, if M.step g s' = some t then v.ofLp s' else 0
    | none => 0) = if (M.step g s).isSome = true then v.ofLp s else 0
  cases hs : M.step g s with
  | none => simp
  | some t =>
      simp only [Option.isSome_some, ↓reduceIte]
      rw [Finset.sum_eq_single s]
      · simp [hs]
      · intro s' _ hs'
        have hne : M.step g s' ≠ some t := fun h => hs' (M.step_inj g h hs)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ s))

theorem dfaSubpermOp_mul_star {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) (g : V) :
    dfaSubpermOp M g * star (dfaSubpermOp M g) =
      open Classical in finMaskCLM (fun t : Fin k => ∃ s, M.step g s = some t) := by
  classical
  rw [dfaSubpermOp_star]
  ext v t
  simp only [mul_apply_eq_comp, finMaskCLM_apply_ofLp, dfaSubpermOp, dfaSubpermAdjOp]
  change (∑ s : Fin k, if M.step g s = some t then
    (match M.step g s with | some t' => v.ofLp t' | none => 0) else 0) =
    if ∃ s, M.step g s = some t then v.ofLp t else 0
  by_cases hex : ∃ s, M.step g s = some t
  · rcases hex with ⟨s₀, hs₀⟩
    have hex' : ∃ s, M.step g s = some t := ⟨s₀, hs₀⟩
    simp only [hex', ↓reduceIte]
    rw [Finset.sum_eq_single s₀]
    · simp [hs₀]
    · intro s _ hs
      have hne : M.step g s ≠ some t := fun h => hs (M.step_inj g h hs₀)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ s₀))
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hne : M.step g s ≠ some t := fun h => hex ⟨s, h⟩
    simp [hne]

theorem dfaSubpermOp_partialIso {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) (g : V) :
    dfaSubpermOp M g * star (dfaSubpermOp M g) * dfaSubpermOp M g = dfaSubpermOp M g := by
  rw [mul_assoc, star_dfaSubpermOp_mul]
  ext v t
  simp only [mul_apply_eq_comp, dfaSubpermOp]
  change (∑ s : Fin k, if M.step g s = some t then
    (if (M.step g s).isSome = true then v.ofLp s else 0) else 0) =
    ∑ s : Fin k, if M.step g s = some t then v.ofLp s else 0
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : M.step g s = some t
  · simp [hs]
  · simp [hs]

/-- **Structural Obstruction Under Literal §6.2 Mixed Positivity**:
If Meiburg's §6.4.1 tensor embedding `U_{g,0} = T_g ⊗ I_k`, `U_{0,g} = I_k ⊗ T_g` of a reversible
partial DFA `M` satisfies `0 ≤ U_{g,0} * star U_{0,g}`, then `M.step g` is symmetric
(`M.step g s = some t ↔ M.step g t = some s`) and `star T_g = T_g`. -/
theorem dfaTensor_literalMixed_imp_step_symm {V : Type*} {k : ℕ}
    (M : ReversiblePartialDFA V k) (g : V)
    (hmix : (0 : EuclideanSpace ℂ (Fin k × Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k × Fin k)) ≤
      kronLeft (dB := k) (dfaSubpermOp M g) * star (kronRight (dA := k) (dfaSubpermOp M g))) :
    (∀ s t : Fin k, M.step g s = some t ↔ M.step g t = some s) ∧
      star (dfaSubpermOp M g) = dfaSubpermOp M g := by
  let X := kronLeft (dB := k) (dfaSubpermOp M g) * star (kronRight (dA := k) (dfaSubpermOp M g))
  have hpos : X.IsPositive := by simpa [X, ContinuousLinearMap.le_def] using hmix
  have hX_sa : star X = X := hpos.isSelfAdjoint
  have hdir : ∀ s t : Fin k, M.step g s = some t → M.step g t = some s := by
    intro s t hst
    let es : EuclideanSpace ℂ (Fin k) := EuclideanSpace.single s (1 : ℂ)
    let et : EuclideanSpace ℂ (Fin k) := EuclideanSpace.single t (1 : ℂ)
    let z : EuclideanSpace ℂ (Fin k × Fin k) := prodVec es et
    have hXz : (X z).ofLp (t, s) = 1 := by
      have h1 : X z = prodVec (dfaSubpermOp M g es) (dfaSubpermAdjOp M g et) := by
        dsimp only [X]
        rw [kronRight_star, dfaSubpermOp_star]
        change kronLeft (dfaSubpermOp M g) (kronRight (dfaSubpermAdjOp M g) z) = _
        rw [kronRight_prodVec, kronLeft_prodVec]
      rw [h1]
      change ((dfaSubpermOp M g es).ofLp t) * ((dfaSubpermAdjOp M g et).ofLp s) = 1
      have hL : (dfaSubpermOp M g es).ofLp t = 1 := by
        change (∑ s' : Fin k, if M.step g s' = some t then es.ofLp s' else 0) = 1
        rw [Finset.sum_eq_single s]
        · simp [hst, es]
        · intro s' _ hs'; simp [es, hs']
        · intro h; exact False.elim (h (Finset.mem_univ s))
      have hR : (dfaSubpermAdjOp M g et).ofLp s = 1 := by
        change (match M.step g s with | some t' => et.ofLp t' | none => 0) = 1
        simp [hst, et]
      rw [hL, hR, one_mul]
    have hstarXz : ((star X) z).ofLp (t, s) =
        ((dfaSubpermAdjOp M g es).ofLp t) * ((dfaSubpermOp M g et).ofLp s) := by
      have h1 : (star X) z = prodVec (dfaSubpermAdjOp M g es) (dfaSubpermOp M g et) := by
        dsimp only [X]
        rw [star_mul, star_star, kronLeft_star, kronRight_mul_kronLeft, dfaSubpermOp_star]
        change kronLeft (dfaSubpermAdjOp M g) (kronRight (dfaSubpermOp M g) z) = _
        rw [kronRight_prodVec, kronLeft_prodVec]
      rw [h1]
      rfl
    rw [hX_sa] at hstarXz
    rw [hXz] at hstarXz
    by_contra hnot
    have hzero : (dfaSubpermAdjOp M g es).ofLp t = 0 := by
      change (match M.step g t with | some u => es.ofLp u | none => 0) = 0
      cases hgt : M.step g t with
      | none => rfl
      | some u =>
          have hne : u ≠ s := fun hus => hnot (hus ▸ hgt)
          simp [es, hne]
    rw [hzero, zero_mul] at hstarXz
    exact one_ne_zero hstarXz
  have hsymm : ∀ s t : Fin k, M.step g s = some t ↔ M.step g t = some s :=
    fun s t => ⟨hdir s t, hdir t s⟩
  refine ⟨hsymm, ?_⟩
  rw [dfaSubpermOp_star]
  ext v s
  change (match M.step g s with | some t => v.ofLp t | none => 0) =
    ∑ t : Fin k, if M.step g t = some s then v.ofLp t else 0
  cases hs : M.step g s with
  | none =>
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : M.step g t ≠ some s := fun h => by
        rw [(hsymm s t).mpr h] at hs; nomatch hs
      simp [hne]
  | some t₀ =>
      symm
      rw [Finset.sum_eq_single t₀]
      · simp [(hsymm s t₀).mp hs]
      · intro t _ ht
        have hne : M.step g t ≠ some s := fun h => by
          have hs' := (hsymm s t).mpr h
          rw [hs] at hs'
          exact ht (Option.some.inj hs').symm
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ t₀))

/-- **Universal `α(G)` Ceiling on §6.4.1 Reversible-DFA Embeddings Under Literal §6.2**:
For every finite graph `G : SimpleGraph V`, every state count `k : ℕ`, and every `k`-state
reversible partial DFA `M` embedded via Meiburg's §6.4.1 prescription (`U_{g,0} = T_g ⊗ I_k`,
`U_{0,h} = I_k ⊗ T_h`, `D = diag`), if the assignment satisfies the literal §6.2 mixed condition
(under **either** forward closure `IsMeiburgLiteralForwardNPO G op` **or** backwards closure
`IsMeiburgLiteralBackwardNPO G op`), then every achievable objective score `lam` satisfies
`lam ≤ G.indepNum`. -/
theorem dfaTensor_literalMixed_eigenvalue_le_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (M : ReversiblePartialDFA V k)
    (op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin k × Fin k)))
    (hUL : ∀ g : V, op.U_L g = kronLeft (dfaSubpermOp M g))
    (hUR : ∀ h : V, op.U_R h = kronRight (dfaSubpermOp M h))
    (hD : op.D = finMaskCLM (fun p : Fin k × Fin k => p.1 = p.2))
    (hvalid : IsMeiburgLiteralForwardNPO G op ∨ IsMeiburgLiteralBackwardNPO G op)
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue (objectiveOp op) lam) :
    lam ≤ (G.indepNum : ℝ) := by
  classical
  have hcore : IsLiteralMixedCoreValid G op := hvalid.elim And.left And.left
  have hT_symm : ∀ g : V,
      (∀ s t : Fin k, M.step g s = some t ↔ M.step g t = some s) ∧
        star (dfaSubpermOp M g) = dfaSubpermOp M g := by
    intro g
    have hm := (hcore.mixed_le g).1
    rw [hUL g, hUR g] at hm
    exact dfaTensor_literalMixed_imp_step_symm M g hm
  have hU_sa : ∀ g h : V, star (op.U g h) = op.U g h := by
    intro g h
    rw [hcore.prod_eq g h, hUL g, hUR h, star_mul, kronLeft_star, kronRight_star,
      (hT_symm g).2, (hT_symm h).2, kronRight_mul_kronLeft]
  have hF_edge : ∀ g h : V, G.Adj g h → op.F * op.U g h * op.F = op.U g h * op.F := by
    intro g h hadj
    rcases hvalid with ⟨_, hfwd⟩ | ⟨_, hbwd⟩
    · exact (proj_conj_eq_iff hcore.final_selfAdjoint hcore.final_idem (op.U g h)).mp
        (hfwd.2 g h hadj)
    · have hc := hbwd.2 g h hadj
      rw [hU_sa g h] at hc
      exact (proj_conj_eq_iff hcore.final_selfAdjoint hcore.final_idem (op.U g h)).mp
        (by simpa [hU_sa g h] using hc)
  have hFD : op.F * op.D = op.D :=
    (proj_le_iff_mul_eq hcore.diag_selfAdjoint hcore.diag_idem
      hcore.final_selfAdjoint hcore.final_idem).mp hcore.diag_le_final
  have hUD_zero : ∀ g h : V, G.Adj g h → op.U g h * op.D = 0 := by
    intro g h hadj
    have hFUD : op.F * op.U g h * op.D = 0 :=
      (confusable_orth_iff hcore.diag_selfAdjoint hcore.diag_idem
        hcore.final_selfAdjoint (op.U g h)).mp (hcore.confusable_orth g h hadj)
    calc
      op.U g h * op.D = op.U g h * (op.F * op.D) := by rw [hFD]
      _ = (op.U g h * op.F) * op.D := by simp only [mul_assoc]
      _ = (op.F * op.U g h * op.F) * op.D := by rw [← hF_edge g h hadj]
      _ = op.F * op.U g h * (op.F * op.D) := by simp only [mul_assoc]
      _ = op.F * op.U g h * op.D := by rw [hFD]
      _ = 0 := hFUD
  have henabled_indep : ∀ s : Fin k,
      (Finset.univ.filter (fun g : V => (M.step g s).isSome)).card ≤ G.indepNum := by
    intro s
    let E_s : Finset V := Finset.univ.filter (fun g : V => (M.step g s).isSome)
    have hind : G.IsIndepSet (E_s : Set V) := by
      rw [isIndepSet_iff]
      intro g hg h hh _ hadj
      have hgs : (M.step g s).isSome := (Finset.mem_filter.mp hg).2
      have hhs : (M.step h s).isSome := (Finset.mem_filter.mp hh).2
      rcases Option.isSome_iff_exists.mp hgs with ⟨t₁, ht₁⟩
      rcases Option.isSome_iff_exists.mp hhs with ⟨t₂, ht₂⟩
      let es : EuclideanSpace ℂ (Fin k) := EuclideanSpace.single s (1 : ℂ)
      let zs : EuclideanSpace ℂ (Fin k × Fin k) := prodVec es es
      have hDzs : op.D zs = zs := by
        rw [hD]
        ext ⟨a, b⟩
        simp only [finMaskCLM_apply_ofLp, zs, prodVec]
        by_cases hab : a = b
        · simp [hab]
        · have hsa : es.ofLp a = 0 ∨ es.ofLp b = 0 := by
            by_cases has : a = s
            · right; subst has; simp [es, Ne.symm hab]
            · left; simp [es, has]
          rcases hsa with ha0 | hb0
          · simp [hab, ha0]
          · simp [hab, hb0]
      have hzero : ((op.U g h * op.D) zs).ofLp (t₁, t₂) = 0 := by
        rw [hUD_zero g h hadj]; rfl
      have hone : ((op.U g h * op.D) zs).ofLp (t₁, t₂) = 1 := by
        change (op.U g h (op.D zs)).ofLp (t₁, t₂) = 1
        rw [hDzs, hcore.prod_eq g h, hUL g, hUR h]
        change (kronLeft (dfaSubpermOp M g) (kronRight (dfaSubpermOp M h) zs)).ofLp (t₁, t₂) = 1
        rw [kronRight_prodVec, kronLeft_prodVec]
        change ((dfaSubpermOp M g es).ofLp t₁) * ((dfaSubpermOp M h es).ofLp t₂) = 1
        have h1 : (dfaSubpermOp M g es).ofLp t₁ = 1 := by
          change (∑ s' : Fin k, if M.step g s' = some t₁ then es.ofLp s' else 0) = 1
          rw [Finset.sum_eq_single s]
          · simp [ht₁, es]
          · intro s' _ hs'; simp [es, hs']
          · intro h0; exact False.elim (h0 (Finset.mem_univ s))
        have h2 : (dfaSubpermOp M h es).ofLp t₂ = 1 := by
          change (∑ s' : Fin k, if M.step h s' = some t₂ then es.ofLp s' else 0) = 1
          rw [Finset.sum_eq_single s]
          · simp [ht₂, es]
          · intro s' _ hs'; simp [es, hs']
          · intro h0; exact False.elim (h0 (Finset.mem_univ s))
        rw [h1, h2, one_mul]
      rw [hone] at hzero
      exact one_ne_zero hzero
    exact hind.card_le_indepNum
  rcases (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hlam.1).mpr hlam with
      rfl | ⟨hpos, ψ, hψ, hMψ⟩
  · positivity
  · have hDψ : op.D ψ = ψ := by
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have h1 : op.D ((lam : ℂ) • ψ) = (lam : ℂ) • ψ := by
        rw [← hMψ]
        unfold objectiveOp
        change (op.D * (op.D * (∑ g : V, op.U g g) * op.D)) ψ = _
        rw [← mul_assoc, ← mul_assoc, hcore.diag_idem]
      rw [map_smul] at h1
      exact smul_right_injective _ hlamC h1
    have hex_diag : ∃ s₁ : Fin k, ψ.ofLp (s₁, s₁) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hψ
      ext ⟨a, b⟩
      have hDa : (op.D ψ).ofLp (a, b) = ψ.ofLp (a, b) := by rw [hDψ]
      rw [hD, finMaskCLM_apply_ofLp] at hDa
      by_cases hab : a = b
      · subst hab; exact hno a
      · simpa [hab] using hDa.symm
    rcases hex_diag with ⟨s₁, hs₁⟩
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨s₁, Finset.mem_univ s₁⟩
    rcases Finset.exists_max_image Finset.univ (fun s : Fin k => ‖ψ.ofLp (s, s)‖) huniv_ne with
      ⟨s₀, _, hs₀_max⟩
    let Mmax : ℝ := ‖ψ.ofLp (s₀, s₀)‖
    have hMmax_pos : 0 < Mmax :=
      lt_of_lt_of_le (norm_pos_iff.mpr hs₁) (hs₀_max s₁ (Finset.mem_univ s₁))
    have hcoord : (objectiveOp op ψ).ofLp (s₀, s₀) = (lam : ℂ) * ψ.ofLp (s₀, s₀) := by
      rw [hMψ]; rfl
    have hUgg_diag : ∀ g : V, (op.U g g ψ).ofLp (s₀, s₀) =
        match M.step g s₀ with
        | some t => ψ.ofLp (t, t)
        | none => 0 := by
      intro g
      rw [hcore.prod_eq g g, hUL g, hUR g]
      change (kronLeft (dfaSubpermOp M g) (kronRight (dfaSubpermOp M g) ψ)).ofLp (s₀, s₀) = _
      rw [kronLeft_apply_ofLp]
      change (∑ u : Fin k, if M.step g u = some s₀ then
        (sliceLeft s₀ (kronRight (dfaSubpermOp M g) ψ)).ofLp u else 0) = _
      have hslice : ∀ u : Fin k,
          (sliceLeft s₀ (kronRight (dfaSubpermOp M g) ψ)).ofLp u =
            ∑ v : Fin k, if M.step g v = some s₀ then ψ.ofLp (u, v) else 0 := by
        intro u
        change (kronRight (dfaSubpermOp M g) ψ).ofLp (u, s₀) = _
        rw [kronRight_apply_ofLp]
        rfl
      simp_rw [hslice]
      cases hgs₀ : M.step g s₀ with
      | none =>
          refine Finset.sum_eq_zero fun u _ => ?_
          have hne : M.step g u ≠ some s₀ := fun h => by
            rw [((hT_symm g).1 u s₀).mp h] at hgs₀; nomatch hgs₀
          simp [hne]
      | some t =>
          have hts₀ : M.step g t = some s₀ := ((hT_symm g).1 s₀ t).mp hgs₀
          rw [Finset.sum_eq_single t]
          · simp only [hts₀, ↓reduceIte]
            rw [Finset.sum_eq_single t]
            · simp [hts₀]
            · intro v _ hv
              have hne : M.step g v ≠ some s₀ := fun h => hv (M.step_inj g h hts₀)
              simp [hne]
            · intro h0; exact False.elim (h0 (Finset.mem_univ t))
          · intro u _ hu
            have hne : M.step g u ≠ some s₀ := fun h => hu (M.step_inj g h hts₀)
            simp [hne]
          · intro h0; exact False.elim (h0 (Finset.mem_univ t))
    have hlhs : (objectiveOp op ψ).ofLp (s₀, s₀) =
        ∑ g ∈ Finset.univ.filter (fun g : V => (M.step g s₀).isSome),
          (op.U g g ψ).ofLp (s₀, s₀) := by
      unfold objectiveOp
      change (op.D (((∑ g : V, op.U g g) (op.D ψ)))).ofLp (s₀, s₀) = _
      rw [hDψ, hD, finMaskCLM_apply_ofLp]
      simp only [↓reduceIte, sum_apply]
      have hsum_ofLp : ((∑ g : V, op.U g g ψ)).ofLp (s₀, s₀) =
          ∑ g : V, (op.U g g ψ).ofLp (s₀, s₀) := by simp
      rw [hsum_ofLp]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
      have hnone : M.step g s₀ = none := by
        cases h : M.step g s₀ with
        | none => rfl
        | some t => exfalso; apply hg; simp [h]
      rw [hUgg_diag g, hnone]
    have hnorm_eq : lam * Mmax = ‖(objectiveOp op ψ).ofLp (s₀, s₀)‖ := by
      rw [hcoord, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hbound : lam * Mmax ≤ (G.indepNum : ℝ) * Mmax := by
      rw [hnorm_eq, hlhs]
      let E₀ := Finset.univ.filter (fun g : V => (M.step g s₀).isSome)
      calc
        ‖∑ g ∈ E₀, (op.U g g ψ).ofLp (s₀, s₀)‖
            ≤ ∑ g ∈ E₀, ‖(op.U g g ψ).ofLp (s₀, s₀)‖ := norm_sum_le E₀ _
        _ ≤ ∑ _g ∈ E₀, Mmax := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [hUgg_diag g]
            cases h : M.step g s₀ with
            | none => simp [hMmax_pos.le]
            | some t => exact hs₀_max t (Finset.mem_univ t)
        _ = (E₀.card : ℝ) * Mmax := by simp
        _ ≤ (G.indepNum : ℝ) * Mmax :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast henabled_indep s₀) hMmax_pos.le
    exact le_of_mul_le_mul_right hbound hMmax_pos


/-! ## Part 2c: Concrete separation on the 5-cycle `C_5` (Meiburg Appendix A) -/

theorem finMaskCLM_mul {α : Type*} [Fintype α] (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    finMaskCLM P * finMaskCLM Q = finMaskCLM (fun i => P i ∧ Q i) := by
  ext v i
  simp only [mul_apply_eq_comp, finMaskCLM_apply_ofLp]
  by_cases hP : P i <;> by_cases hQ : Q i <;> simp [hP, hQ]

theorem finMaskCLM_comm {α : Type*} [Fintype α] (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    finMaskCLM P * finMaskCLM Q = finMaskCLM Q * finMaskCLM P := by
  rw [finMaskCLM_mul, finMaskCLM_mul]
  ext v i
  simp only [finMaskCLM_apply_ofLp]
  by_cases hP : P i <;> by_cases hQ : Q i <;> simp [hP, hQ]

theorem kronLeft_finMaskCLM {dA dB : ℕ} (P : Fin dA → Prop) [DecidablePred P] :
    kronLeft (dB := dB) (finMaskCLM P) = finMaskCLM (fun p : Fin dA × Fin dB => P p.1) := by
  ext ψ ⟨a, b⟩
  rw [kronLeft_apply_ofLp, finMaskCLM_apply_ofLp, finMaskCLM_apply_ofLp]
  rfl

theorem kronRight_finMaskCLM {dA dB : ℕ} (Q : Fin dB → Prop) [DecidablePred Q] :
    kronRight (dA := dA) (finMaskCLM Q) = finMaskCLM (fun p : Fin dA × Fin dB => Q p.2) := by
  ext ψ ⟨a, b⟩
  rw [kronRight_apply_ofLp, finMaskCLM_apply_ofLp, finMaskCLM_apply_ofLp]
  rfl

theorem kronAdj_apply_ofLp {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) (g h : V)
    (ψ : EuclideanSpace ℂ (Fin k × Fin k)) (s₁ s₂ : Fin k) :
    (kronLeft (dfaSubpermAdjOp M g) (kronRight (dfaSubpermAdjOp M h) ψ)).ofLp (s₁, s₂) =
      match M.step g s₁, M.step h s₂ with
      | some t₁, some t₂ => ψ.ofLp (t₁, t₂)
      | _, _ => 0 := by
  rw [kronLeft_apply_ofLp]
  change (match M.step g s₁ with
    | some t₁ => (sliceLeft s₂ (kronRight (dfaSubpermAdjOp M h) ψ)).ofLp t₁
    | none => 0) = _
  cases h₁ : M.step g s₁ with
  | none => rfl
  | some t₁ =>
      change (kronRight (dfaSubpermAdjOp M h) ψ).ofLp (t₁, s₂) = _
      rw [kronRight_apply_ofLp]
      change (match M.step h s₂ with | some t₂ => ψ.ofLp (t₁, t₂) | none => 0) = _
      cases M.step h s₂ <;> rfl

private lemma c5_finset_indep_card_le_two :
    ∀ s : Finset (Fin 5),
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ (SimpleGraph.cycleGraph 5).Adj x y) → s.card ≤ 2 := by
  decide

/-- The independence number of the 5-cycle `C_5` is `2`. -/
theorem cycleGraph5_indepNum_eq_two :
    (SimpleGraph.cycleGraph 5).indepNum = 2 := by
  apply le_antisymm
  · rcases (SimpleGraph.cycleGraph 5).exists_isNIndepSet_indepNum with ⟨s, hs, hcard⟩
    rw [← hcard]
    apply c5_finset_indep_card_le_two s
    intro x hx y hy hne
    rw [isIndepSet_iff] at hs
    exact hs hx hy hne
  · let s₀ : Finset (Fin 5) := {0, 2}
    have hcard : s₀.card = 2 := by decide
    have hind : (SimpleGraph.cycleGraph 5).IsIndepSet (s₀ : Set (Fin 5)) := by
      rw [isIndepSet_iff]
      intro x hx y hy hne
      change x ∈ s₀ at hx
      change y ∈ s₀ at hy
      revert hx hy hne
      fin_cases x <;> fin_cases y <;> decide
    simpa [hcard] using hind.card_le_indepNum

/-- Lovász–Shannon 5-word code `i ↦ (i, 2i mod 5)` in `C_5^{\boxtimes 2}`. -/
def c5Word (i : Fin 5) : Fin 2 → Fin 5 :=
  fun j => if j = 0 then i else ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩

private lemma c5Word_injective : Function.Injective c5Word := by
  intro i₁ i₂ h
  have h0 := congrFun h 0
  simpa [c5Word] using h0

private lemma c5Word_separated (i₁ i₂ : Fin 5) (hne : i₁ ≠ i₂) :
    WordSeparated (SimpleGraph.cycleGraph 5) (c5Word i₁) (c5Word i₂) := by
  unfold WordSeparated
  revert hne
  fin_cases i₁ <;> fin_cases i₂ <;> decide

/-- Standard Shannon lower bound `√5 ≤ Θ(C_5)` from the 5-word independent set in `C_5^{\boxtimes 2}`. -/
theorem sqrt_five_le_shannonCapacity_cycleGraph5 :
    Real.sqrt 5 ≤ shannonCapacity (SimpleGraph.cycleGraph 5) := by
  let S5 : Finset (Fin 2 → Fin 5) := Finset.univ.map ⟨c5Word, c5Word_injective⟩
  have hcard : S5.card = 5 := by simp [S5]
  have hind : (strongPower (SimpleGraph.cycleGraph 5) 2).IsIndepSet (S5 : Set (Fin 2 → Fin 5)) := by
    apply isIndepSet_strongPower_of_pairwise_separated
    intro f hf g hg hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hf) with ⟨i₁, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hg) with ⟨i₂, _, rfl⟩
    exact c5Word_separated i₁ i₂ (fun h => hne (congrArg c5Word h))
  have h5 : (5 : ℕ) ≤ (strongPower (SimpleGraph.cycleGraph 5) 2).indepNum := by
    simpa [hcard] using hind.card_le_indepNum
  calc
    Real.sqrt 5 = (5 : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) := Real.sqrt_eq_rpow 5
    _ ≤ ((strongPower (SimpleGraph.cycleGraph 5) 2).indepNum : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h5) (by positivity)
    _ ≤ shannonCapacity (SimpleGraph.cycleGraph 5) :=
        le_ciSup (bddAbove_shannonCapacity_range (SimpleGraph.cycleGraph 5)) ⟨2, by decide⟩

/-- Transition function of Meiburg's Appendix-A 6-state reversible partial DFA for `C_5`
(`arXiv:2403.10985v1`, Appendix A): state `0` is the initial/accepting state and states `1..5`
encode the first symbol `g` while verifying `h ≡ 2g (mod 5)` on return to `0`. -/
def c5Step (g : Fin 5) (s : Fin 6) : Option (Fin 6) :=
  if s.val = 0 then
    some ⟨g.val + 1, by omega⟩
  else if g.val = (2 * (s.val - 1)) % 5 then
    some 0
  else
    none

private lemma c5Step_inj (g : Fin 5) {s₁ s₂ t : Fin 6}
    (h₁ : c5Step g s₁ = some t) (h₂ : c5Step g s₂ = some t) : s₁ = s₂ := by
  revert h₁ h₂
  fin_cases g <;> fin_cases s₁ <;> fin_cases s₂ <;> simp [c5Step] <;> (rintro rfl; decide)

/-- Meiburg's Appendix-A 6-state reversible partial DFA on `C_5`. -/
def meiburgC5DFA : ReversiblePartialDFA (Fin 5) 6 where
  step := c5Step
  step_inj := fun g {_ _ _} h₁ h₂ => c5Step_inj g h₁ h₂

/-- Boolean form of the backwards-closed final-subspace coordinate predicate on `Fin 6 × Fin 6`
for `meiburgC5DFA`: diagonal pairs `(s, s)` together with non-confusable intermediate pairs
`(1+a, 1+b)` with `(a - b) mod 5 ∈ {2, 3}`. -/
def c5FinalBool (p : Fin 6 × Fin 6) : Bool :=
  (p.1 == p.2) ||
    (p.1.val != 0 && p.2.val != 0 &&
      ((p.1.val + 5 - p.2.val) % 5 == 2 || (p.1.val + 5 - p.2.val) % 5 == 3))

/-- Backwards-closed final-subspace coordinate predicate on `Fin 6 × Fin 6` for `meiburgC5DFA`. -/
def c5FinalPred (p : Fin 6 × Fin 6) : Prop :=
  c5FinalBool p = true

instance : DecidablePred c5FinalPred := fun p => by
  unfold c5FinalPred
  infer_instance

private lemma c5FinalPred_of_eq {p : Fin 6 × Fin 6} (h : p.1 = p.2) : c5FinalPred p := by
  rcases p with ⟨a, b⟩
  dsimp only at h
  subst h
  fin_cases a <;> decide

private lemma c5FinalPred_swap (p : Fin 6 × Fin 6) :
    c5FinalPred (p.2, p.1) ↔ c5FinalPred p := by
  fin_cases p <;> decide

private lemma c5_confusable_orth_bool :
    ∀ g h : Fin 5, (SimpleGraph.cycleGraph 5).Adj g h →
      ∀ s : Fin 6,
        (match c5Step g s, c5Step h s with
        | some t₁, some t₂ => !c5FinalBool (t₁, t₂)
        | _, _ => true) = true := by
  decide

private lemma c5_backward_closed_bool :
    ∀ g h : Fin 5, (g = h ∨ (SimpleGraph.cycleGraph 5).Adj g h) →
      ∀ p : Fin 6 × Fin 6,
        (match c5Step g p.1, c5Step h p.2 with
        | some t₁, some t₂ => !c5FinalBool (t₁, t₂) || c5FinalBool p
        | _, _ => true) = true := by
  decide

/-- Meiburg's §6.4.1 tensor-product operator witness on `ℂ^6 ⊗ ℂ^6` built from `meiburgC5DFA`. -/
def meiburgC5NPO : MeiburgNPOOperatorData (Fin 5) (EuclideanSpace ℂ (Fin 6 × Fin 6)) where
  U_L := fun g => kronLeft (dfaSubpermOp meiburgC5DFA g)
  U_R := fun h => kronRight (dfaSubpermOp meiburgC5DFA h)
  U := fun g h => kronLeft (dfaSubpermOp meiburgC5DFA g) * kronRight (dfaSubpermOp meiburgC5DFA h)
  S := swapBipartite 6
  D := finMaskCLM (fun p : Fin 6 × Fin 6 => p.1 = p.2)
  F := finMaskCLM c5FinalPred

/-- Meiburg's 6-state `C_5` reversible-DFA witness satisfies `IsMeiburgBackwardNPO` under the
unmixed partial-isometry constraints. -/
theorem meiburgC5NPO_backwardValid :
    IsMeiburgBackwardNPO (SimpleGraph.cycleGraph 5) meiburgC5NPO := by
  have hD_sa : star meiburgC5NPO.D = meiburgC5NPO.D := finMaskCLM_star _
  have hD_idem : meiburgC5NPO.D * meiburgC5NPO.D = meiburgC5NPO.D := finMaskCLM_idem _
  have hF_sa : star meiburgC5NPO.F = meiburgC5NPO.F := finMaskCLM_star _
  have hF_idem : meiburgC5NPO.F * meiburgC5NPO.F = meiburgC5NPO.F := finMaskCLM_idem _
  have hU_star : ∀ g h : Fin 5,
      star (meiburgC5NPO.U g h) =
        kronLeft (dfaSubpermAdjOp meiburgC5DFA g) * kronRight (dfaSubpermAdjOp meiburgC5DFA h) := by
    intro g h
    change star (kronLeft (dfaSubpermOp meiburgC5DFA g) *
      kronRight (dfaSubpermOp meiburgC5DFA h)) = _
    rw [star_mul, kronRight_star, kronLeft_star, kronRight_mul_kronLeft,
      dfaSubpermOp_star, dfaSubpermOp_star]
  have hbwd_pair : ∀ g h : Fin 5, (g = h ∨ (SimpleGraph.cycleGraph 5).Adj g h) →
      meiburgC5NPO.F * star (meiburgC5NPO.U g h) * meiburgC5NPO.F * meiburgC5NPO.U g h *
        meiburgC5NPO.F =
      star (meiburgC5NPO.U g h) * meiburgC5NPO.F * meiburgC5NPO.U g h := by
    intro g h hgh
    have h1 : meiburgC5NPO.F * star (meiburgC5NPO.U g h) * meiburgC5NPO.F =
        star (meiburgC5NPO.U g h) * meiburgC5NPO.F := by
      rw [hU_star g h]
      ext ψ ⟨s₁, s₂⟩
      simp only [meiburgC5NPO, meiburgC5DFA, mul_apply_eq_comp, finMaskCLM_apply_ofLp,
        kronAdj_apply_ofLp]
      have hchk := c5_backward_closed_bool g h hgh (s₁, s₂)
      cases h₁ : c5Step g s₁ with
      | none => simp
      | some t₁ =>
          cases h₂ : c5Step h s₂ with
          | none => simp
          | some t₂ =>
              rw [h₁, h₂] at hchk
              by_cases ht : c5FinalPred (t₁, t₂)
              · have hs : c5FinalPred (s₁, s₂) := by
                  unfold c5FinalPred at ht ⊢
                  simpa [ht] using hchk
                simp [ht, hs]
              · simp [ht]
    simpa [star_star] using (proj_conj_eq_iff hF_sa hF_idem (star (meiburgC5NPO.U g h))).mpr h1
  refine ⟨?_, ⟨fun g => hbwd_pair g g (Or.inl rfl), fun g h hadj => hbwd_pair g h (Or.inr hadj)⟩⟩
  refine
    { comm := fun g h => kronRight_mul_kronLeft _ _
      prod_eq := fun _ _ => rfl
      ul_dom_le := fun g => by
        dsimp only [meiburgC5NPO]
        rw [kronLeft_star, ← kronLeft_mul, star_dfaSubpermOp_mul, kronLeft_finMaskCLM]
        exact ⟨finMaskCLM_nonneg _, finMaskCLM_le_one _⟩
      ul_cod_le := fun g => by
        classical
        dsimp only [meiburgC5NPO]
        rw [kronLeft_star, ← kronLeft_mul, dfaSubpermOp_mul_star, kronLeft_finMaskCLM]
        exact ⟨finMaskCLM_nonneg _, finMaskCLM_le_one _⟩
      ul_partialIso := fun g => by
        dsimp only [meiburgC5NPO]
        rw [kronLeft_star, ← kronLeft_mul, ← kronLeft_mul, dfaSubpermOp_partialIso]
      ur_dom_le := fun g => by
        dsimp only [meiburgC5NPO]
        rw [kronRight_star, ← kronRight_mul, star_dfaSubpermOp_mul, kronRight_finMaskCLM]
        exact ⟨finMaskCLM_nonneg _, finMaskCLM_le_one _⟩
      ur_cod_le := fun g => by
        classical
        dsimp only [meiburgC5NPO]
        rw [kronRight_star, ← kronRight_mul, dfaSubpermOp_mul_star, kronRight_finMaskCLM]
        exact ⟨finMaskCLM_nonneg _, finMaskCLM_le_one _⟩
      ur_partialIso := fun g => by
        dsimp only [meiburgC5NPO]
        rw [kronRight_star, ← kronRight_mul, ← kronRight_mul, dfaSubpermOp_partialIso]
      swap_selfAdjoint := swapBipartite_star 6
      swap_sq := swapBipartite_sq 6
      swap_intertwine := fun g => swapBipartite_intertwine _
      diag_selfAdjoint := hD_sa
      diag_idem := hD_idem
      final_selfAdjoint := hF_sa
      final_idem := hF_idem
      swap_comm_diag := by
        ext ψ ⟨a, b⟩
        simp only [meiburgC5NPO, mul_apply_eq_comp, swapBipartite, finMaskCLM_apply_ofLp]
        change (if b = a then ψ.ofLp (b, a) else 0) = if a = b then ψ.ofLp (b, a) else 0
        by_cases hab : a = b <;> simp [hab, eq_comm]
      swap_comm_final := by
        ext ψ ⟨a, b⟩
        simp only [meiburgC5NPO, mul_apply_eq_comp, swapBipartite, finMaskCLM_apply_ofLp]
        change (if c5FinalPred (b, a) then ψ.ofLp (b, a) else 0) =
          if c5FinalPred (a, b) then ψ.ofLp (b, a) else 0
        by_cases h : c5FinalPred (a, b)
        · simp [h, (c5FinalPred_swap (a, b)).mpr h]
        · have h' : ¬ c5FinalPred (b, a) := fun hba => h ((c5FinalPred_swap (a, b)).mp hba)
          simp [h, h']
      diag_comm_final := finMaskCLM_comm _ _
      diag_le_final := finMaskCLM_mono (fun _ hp => c5FinalPred_of_eq hp)
      diag_closed := fun g => by
        apply (proj_conj_eq_iff hD_sa hD_idem (meiburgC5NPO.U g g)).mpr
        ext ψ ⟨t₁, t₂⟩
        simp only [meiburgC5NPO, mul_apply_eq_comp, finMaskCLM_apply_ofLp]
        by_cases ht : t₁ = t₂
        · simp [ht]
        · simp only [ht, ↓reduceIte]
          symm
          change (kronLeft (dfaSubpermOp meiburgC5DFA g)
            (kronRight (dfaSubpermOp meiburgC5DFA g)
              (finMaskCLM (fun p : Fin 6 × Fin 6 => p.1 = p.2) ψ))).ofLp (t₁, t₂) = 0
          rw [kronLeft_apply_ofLp]
          change (∑ s₁ : Fin 6, if c5Step g s₁ = some t₁ then
            (sliceLeft t₂ (kronRight (dfaSubpermOp meiburgC5DFA g)
              (finMaskCLM (fun p : Fin 6 × Fin 6 => p.1 = p.2) ψ))).ofLp s₁ else 0) = 0
          refine Finset.sum_eq_zero fun s₁ _ => ?_
          by_cases hs₁ : c5Step g s₁ = some t₁
          · simp only [hs₁, ↓reduceIte]
            change (kronRight (dfaSubpermOp meiburgC5DFA g)
              (finMaskCLM (fun p : Fin 6 × Fin 6 => p.1 = p.2) ψ)).ofLp (s₁, t₂) = 0
            rw [kronRight_apply_ofLp]
            change (∑ s₂ : Fin 6, if c5Step g s₂ = some t₂ then
              (if s₁ = s₂ then ψ.ofLp (s₁, s₂) else 0) else 0) = 0
            refine Finset.sum_eq_zero fun s₂ _ => ?_
            by_cases hs₁₂ : s₁ = s₂
            · subst hs₁₂
              have hne : c5Step g s₁ ≠ some t₂ := fun h => ht (Option.some.inj (hs₁.symm.trans h))
              simp [hne]
            · simp [hs₁₂]
          · simp [hs₁]
      confusable_orth := fun g h hadj => by
        apply (confusable_orth_iff hD_sa hD_idem hF_sa (meiburgC5NPO.U g h)).mpr
        rw [← star_eq_zero]
        have hst : star (meiburgC5NPO.F * meiburgC5NPO.U g h * meiburgC5NPO.D) =
            meiburgC5NPO.D * star (meiburgC5NPO.U g h) * meiburgC5NPO.F := by
          simp [star_mul, hD_sa, hF_sa, mul_assoc]
        rw [hst, hU_star g h]
        ext ψ ⟨s₁, s₂⟩
        simp only [meiburgC5NPO, meiburgC5DFA, mul_apply_eq_comp, finMaskCLM_apply_ofLp,
          kronAdj_apply_ofLp, zero_apply]
        have hz : (0 : EuclideanSpace ℂ (Fin 6 × Fin 6)).ofLp (s₁, s₂) = 0 := rfl
        rw [hz]
        by_cases hs : s₁ = s₂
        · subst hs
          simp only [↓reduceIte]
          have hchk := c5_confusable_orth_bool g h hadj s₁
          cases h₁ : c5Step g s₁ with
          | none => rfl
          | some t₁ =>
              cases h₂ : c5Step h s₁ with
              | none => rfl
              | some t₂ =>
                  rw [h₁, h₂] at hchk
                  have hnot : ¬ c5FinalPred (t₁, t₂) := by
                    unfold c5FinalPred
                    simpa using hchk
                  simp [hnot]
        · simp [hs] }

private lemma c5_in_degree_zero :
    (∑ g : Fin 5, ∑ s : Fin 6, if c5Step g s = some 0 then (1 : ℕ) else 0) = 5 := by
  decide

private lemma c5_from_zero_count (t : Fin 6) (ht : t ≠ 0) :
    (∑ g : Fin 5, if c5Step g 0 = some t then (1 : ℕ) else 0) = 1 := by
  revert ht
  fin_cases t <;> decide

private lemma c5Step_eq_some_zero_imp_ne_zero {g : Fin 5} {s : Fin 6}
    (h : c5Step g s = some 0) : s ≠ 0 := by
  revert h
  fin_cases g <;> fin_cases s <;> decide

private lemma c5Step_eq_some_nonzero_imp_eq_zero {g : Fin 5} {s t : Fin 6}
    (ht : t ≠ 0) (h : c5Step g s = some t) : s = 0 := by
  revert ht h
  fin_cases g <;> fin_cases s <;> fin_cases t <;> decide

/-- Meiburg's 6-state `C_5` witness achieves exact objective eigenvalue `√5`. -/
theorem meiburgC5NPO_hasEigenvalue_sqrt5 :
    HasHermitianSqEigenvalue (objectiveOp meiburgC5NPO) (Real.sqrt 5) := by
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [← hasRightEigenvalue_iff_hasHermitianSqEigenvalue hsqrt_pos.le]
  let c : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  let ψ : EuclideanSpace ℂ (Fin 6 × Fin 6) :=
    WithLp.toLp 2 (fun p => if p.1 = p.2 then (if p.1 = 0 then c else 1) else 0)
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) (1, 1)
    change (1 : ℂ) = 0 at h1
    exact one_ne_zero h1
  refine Or.inr ⟨hsqrt_pos, ψ, hψ_ne, ?_⟩
  have hDψ : meiburgC5NPO.D ψ = ψ := by
    ext ⟨a, b⟩
    simp only [meiburgC5NPO, finMaskCLM_apply_ofLp, ψ]
    by_cases hab : a = b <;> simp [hab]
  have hUgg_diag : ∀ (g : Fin 5) (t : Fin 6),
      (meiburgC5NPO.U g g ψ).ofLp (t, t) =
        ∑ s : Fin 6, if c5Step g s = some t then (if s = 0 then c else 1) else 0 := by
    intro g t
    change (kronLeft (dfaSubpermOp meiburgC5DFA g)
      (kronRight (dfaSubpermOp meiburgC5DFA g) ψ)).ofLp (t, t) = _
    rw [kronLeft_apply_ofLp]
    change (∑ s₁ : Fin 6, if c5Step g s₁ = some t then
      (sliceLeft t (kronRight (dfaSubpermOp meiburgC5DFA g) ψ)).ofLp s₁ else 0) = _
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    by_cases hs₁ : c5Step g s₁ = some t
    · simp only [hs₁, ↓reduceIte]
      change (kronRight (dfaSubpermOp meiburgC5DFA g) ψ).ofLp (s₁, t) =
        if s₁ = 0 then c else 1
      rw [kronRight_apply_ofLp]
      change (∑ s₂ : Fin 6, if c5Step g s₂ = some t then ψ.ofLp (s₁, s₂) else 0) = _
      rw [Finset.sum_eq_single s₁]
      · simp [hs₁, ψ]
      · intro s₂ _ hs₂
        simp [ψ, Ne.symm hs₂]
      · intro h0; exact False.elim (h0 (Finset.mem_univ s₁))
    · simp [hs₁]
  ext ⟨t₁, t₂⟩
  unfold objectiveOp
  change (meiburgC5NPO.D (((∑ g : Fin 5, meiburgC5NPO.U g g) (meiburgC5NPO.D ψ)))).ofLp (t₁, t₂) =
    c * ψ.ofLp (t₁, t₂)
  rw [hDψ]
  change (finMaskCLM (fun p : Fin 6 × Fin 6 => p.1 = p.2)
    (((∑ g : Fin 5, meiburgC5NPO.U g g) ψ))).ofLp (t₁, t₂) = c * ψ.ofLp (t₁, t₂)
  rw [finMaskCLM_apply_ofLp]
  by_cases ht : t₁ = t₂
  · subst ht
    simp only [↓reduceIte, sum_apply]
    have hsum_ofLp : ((∑ g : Fin 5, meiburgC5NPO.U g g ψ)).ofLp (t₁, t₁) =
        ∑ g : Fin 5, (meiburgC5NPO.U g g ψ).ofLp (t₁, t₁) := by simp
    rw [hsum_ofLp]
    simp_rw [hUgg_diag _ t₁]
    by_cases ht₀ : t₁ = 0
    · subst ht₀
      have hrewrite :
          (∑ g : Fin 5, ∑ s : Fin 6,
            if c5Step g s = some 0 then (if s = 0 then c else (1 : ℂ)) else 0) =
          (((∑ g : Fin 5, ∑ s : Fin 6,
            if c5Step g s = some 0 then (1 : ℕ) else 0) : ℕ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s _ => ?_
        by_cases hgs : c5Step g s = some 0
        · simp [hgs, c5Step_eq_some_zero_imp_ne_zero hgs]
        · simp [hgs]
      rw [hrewrite, c5_in_degree_zero]
      have hψ₀ : ψ.ofLp (0, 0) = c := by simp [ψ]
      rw [hψ₀]
      dsimp only [c]
      exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)).symm
    · have hrewrite :
          (∑ g : Fin 5, ∑ s : Fin 6,
            if c5Step g s = some t₁ then (if s = 0 then c else (1 : ℂ)) else 0) =
          (((∑ g : Fin 5,
            if c5Step g 0 = some t₁ then (1 : ℕ) else 0) : ℕ) : ℂ) * c := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single 0]
        · by_cases hg0 : c5Step g 0 = some t₁ <;> simp [hg0]
        · intro s _ hs
          have hne : c5Step g s ≠ some t₁ :=
            fun h => hs (c5Step_eq_some_nonzero_imp_eq_zero ht₀ h)
          simp [hne]
        · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
      rw [hrewrite, c5_from_zero_count t₁ ht₀]
      simp [ψ, ht₀]
  · simp [ψ, ht]

/-- Under the unmixed partial-isometry formulation, `√5 ≤ meiburgBackwardFiniteTensorValue C_5`. -/
theorem sqrt_five_le_meiburgBackwardFiniteTensorValue_cycleGraph5 :
    Real.sqrt 5 ≤ meiburgBackwardFiniteTensorValue (SimpleGraph.cycleGraph 5) := by
  apply le_csSup (bddAbove_backwardFiniteTensorScoreSet _)
  exact Or.inr ⟨6, 6, dfaSubpermOp meiburgC5DFA, dfaSubpermOp meiburgC5DFA, meiburgC5NPO,
    meiburgC5NPO_backwardValid, fun _ => rfl, fun _ => rfl, meiburgC5NPO_hasEigenvalue_sqrt5⟩

/-- Meiburg's Appendix-A `C_5` witness violates the literal §6.2 mixed positivity inequality
`0 ≤ U_{g,0} U_{0,g}† ≤ 1`. -/
theorem meiburgC5NPO_not_literalMixed :
    ¬ IsLiteralMixedCoreValid (SimpleGraph.cycleGraph 5) meiburgC5NPO := by
  intro hlit
  have hm := (hlit.mixed_le 1).1
  have hsym := (dfaTensor_literalMixed_imp_step_symm meiburgC5DFA 1 hm).1 0 2
  have h10 : meiburgC5DFA.step 1 0 = some 2 := rfl
  have h12 : meiburgC5DFA.step 1 2 = none := rfl
  have hbad := hsym.mp h10
  rw [h12] at hbad
  nomatch hbad

/-- **Refutation of §6.4.1 Reversible-DFA Completeness on `C_5` Under Literal §6.2**:
For every state count `k : ℕ` and every `k`-state reversible partial DFA `M` embedded on
`ℂ^k ⊗ ℂ^k` via Meiburg's §6.4.1 prescription (`U_{g,0} = T_g ⊗ I_k`, `U_{0,h} = I_k ⊗ T_h`,
`D = diag`), satisfying the literal §6.2 mixed condition (under either forward or backwards closure
of `F`) caps every achievable objective score `lam` at `lam ≤ 2 < √5 ≤ Θ(C_5)`. -/
theorem c5_dfaTensor_literalMixed_lt_shannonCapacity {k : ℕ}
    (M : ReversiblePartialDFA (Fin 5) k)
    (op : MeiburgNPOOperatorData (Fin 5) (EuclideanSpace ℂ (Fin k × Fin k)))
    (hUL : ∀ g : Fin 5, op.U_L g = kronLeft (dfaSubpermOp M g))
    (hUR : ∀ h : Fin 5, op.U_R h = kronRight (dfaSubpermOp M h))
    (hD : op.D = finMaskCLM (fun p : Fin k × Fin k => p.1 = p.2))
    (hvalid : IsMeiburgLiteralForwardNPO (SimpleGraph.cycleGraph 5) op ∨
      IsMeiburgLiteralBackwardNPO (SimpleGraph.cycleGraph 5) op)
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue (objectiveOp op) lam) :
    lam ≤ 2 ∧ lam < Real.sqrt 5 ∧ lam < shannonCapacity (SimpleGraph.cycleGraph 5) := by
  have hle : lam ≤ 2 := by
    have h1 := dfaTensor_literalMixed_eigenvalue_le_indepNum (SimpleGraph.cycleGraph 5)
      M op hUL hUR hD hvalid hlam
    rwa [cycleGraph5_indepNum_eq_two] at h1
  have h2_lt_sqrt5 : (2 : ℝ) < Real.sqrt 5 := by
    calc
      (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt_sqrt5 : lam < Real.sqrt 5 := lt_of_le_of_lt hle h2_lt_sqrt5
  exact ⟨hle, hlt_sqrt5, lt_of_lt_of_le hlt_sqrt5 sqrt_five_le_shannonCapacity_cycleGraph5⟩

end

end TruthMines.ShannonCapacityComputability
