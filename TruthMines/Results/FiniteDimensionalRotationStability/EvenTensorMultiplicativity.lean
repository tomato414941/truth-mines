module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
public import TruthMines.Results.FiniteDimensionalRotationStability.Statement
public import TruthMines.Results.FiniteDimensionalRotationStability.CompactConvex
public import TruthMines.Results.FiniteDimensionalRotationStability.LpBanachMazur
public import TruthMines.Results.FiniteDimensionalRotationStability.EvenObstruction
public import TruthMines.Results.FiniteDimensionalRotationStability.LinfExtension
public import TruthMines.Results.FiniteDimensionalRotationStability.PlotkinRudinExtension

/-!
# Exact Tensor Multiplicativity at Even Exponents `2k ≥ 4` and Complete Exponent Classification

This module proves:
1. `evenExponent_tensorPower_exact_extension_norm_proof` (Theorem 3): for every even exponent
   `p = 2k ≥ 4` (`k ≥ 2`) and `𝕂 ∈ {ℝ, ℂ}`, the binomially weighted planes `evenPlaneGen 𝕂 k` and
   `oddPlaneGen 𝕂 k` in `ℓ_{2k}^{k+1}` are isometric via `u` with minimum linear extension norm
   `λ_k > 1`, and for every `h : ℕ` the `h`-fold tensor power isometry `u^{⊗h}` on the
   `2^h`-dimensional subspace `E_h ⊆ ℓ_{2k}^{(k+1)^h}` has exact minimum linear extension norm
   `λ_k^h`.
2. `uniformAutomorphismExtension_iff_proof`: complete characterization for all `1 ≤ p ≤ ∞` over
   `𝕂 ∈ {ℝ, ℂ}`: `HasUniformAutomorphismExtension 𝕂 p ↔ ¬ ∃ k ≥ 2, p = 2k`.
-/

open scoped ENNReal BigOperators

namespace TruthMines.Results.FiniteDimensionalRotationStability

section TensorHelpers

/-- Evaluation of a finite sum in `PiLp` at a coordinate. -/
private lemma piLp_sum_apply' {𝕂 ι α : Type*} [RCLike 𝕂] {p : ℝ≥0∞}
    (s : Finset α) (f : α → PiLp p (fun _ : ι => 𝕂)) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  have h := map_sum (WithLp.linearEquiv p 𝕂 (ι → 𝕂)) f s
  exact (congrFun h i).trans (Finset.sum_apply i s (fun a => (f a).ofLp))

/-- Apply a linear operator `A` on `ℓ_{2k}^{k+1}` to a single tensor slot `l : Fin h` of
`ℓ_{2k}^{(k+1)^h}`. -/
private noncomputable def slotOp {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ}
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1))
    (l : Fin h) :
    PiLp ((2 * k : ℕ) : ℝ≥0∞) (fun _ : Fin h → Fin (k + 1) => 𝕂) →L[𝕂]
      PiLp ((2 * k : ℕ) : ℝ≥0∞) (fun _ : Fin h → Fin (k + 1) => 𝕂) :=
  let p : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
  let L : PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂) →ₗ[𝕂]
      PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂) :=
    { toFun := fun x => WithLp.toLp p fun w =>
        (A (WithLp.toLp p fun i : Fin (k + 1) => x (Function.update w l i))) (w l)
      map_add' := fun x y => by
        ext w
        have hfib : WithLp.toLp p (fun i : Fin (k + 1) => (x + y) (Function.update w l i)) =
            WithLp.toLp p (fun i : Fin (k + 1) => x (Function.update w l i)) +
            WithLp.toLp p (fun i : Fin (k + 1) => y (Function.update w l i)) := by
          ext i; rfl
        change (A (WithLp.toLp p fun i => (x + y) (Function.update w l i))) (w l) =
          (A (WithLp.toLp p fun i => x (Function.update w l i))) (w l) +
          (A (WithLp.toLp p fun i => y (Function.update w l i))) (w l)
        rw [hfib, map_add, PiLp.add_apply]
      map_smul' := fun c x => by
        ext w
        have hfib : WithLp.toLp p (fun i : Fin (k + 1) => (c • x) (Function.update w l i)) =
            c • WithLp.toLp p (fun i : Fin (k + 1) => x (Function.update w l i)) := by
          ext i; rfl
        change (A (WithLp.toLp p fun i => (c • x) (Function.update w l i))) (w l) =
          c * (A (WithLp.toLp p fun i => x (Function.update w l i))) (w l)
        rw [hfib, map_smul, PiLp.smul_apply, smul_eq_mul] }
  L.toContinuousLinearMap

private lemma slotOp_apply {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ}
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1))
    (l : Fin h)
    (x : PiLp ((2 * k : ℕ) : ℝ≥0∞) (fun _ : Fin h → Fin (k + 1) => 𝕂))
    (w : Fin h → Fin (k + 1)) :
    slotOp A l x w =
      (A (WithLp.toLp ((2 * k : ℕ) : ℝ≥0∞) fun i : Fin (k + 1) => x (Function.update w l i))) (w l) :=
  rfl

/-- Action of `slotOp A l` on an elementary tensor `tensorPowGen f`. -/
private lemma slotOp_tensorPowGen {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ}
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1))
    (l : Fin h)
    (f : Fin h → LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1)) :
    slotOp A l (tensorPowGen f) = tensorPowGen (Function.update f l (A (f l))) := by
  classical
  let p : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
  ext w
  rw [slotOp_apply]
  have hfib : WithLp.toLp p (fun i : Fin (k + 1) => tensorPowGen f (Function.update w l i)) =
      (∏ m ∈ Finset.univ.erase l, f m (w m)) • f l := by
    ext i
    change (∏ m : Fin h, f m (Function.update w l i m)) =
      (∏ m ∈ Finset.univ.erase l, f m (w m)) * f l i
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [hfib, map_smul, PiLp.smul_apply, smul_eq_mul]
  change (∏ m ∈ Finset.univ.erase l, f m (w m)) * (A (f l)) (w l) =
    ∏ m : Fin h, (Function.update f l (A (f l)) m) (w m)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

/-- `‖slotOp A l‖ ≤ ‖A‖`. -/
private lemma norm_slotOp_le {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ} (hk : 1 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1))
    (l : Fin h) :
    ‖slotOp A l‖ ≤ ‖A‖ := by
  classical
  let p : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))
    (by omega : 2 * k ≠ 0)).mp ?_
  rw [mul_pow, norm_pow_two_mul_pi hk, norm_pow_two_mul_pi hk]
  let e := Equiv.piSplitAt l (fun _ : Fin h => Fin (k + 1))
  have hLHS : ∑ w : Fin h → Fin (k + 1), ‖slotOp A l x w‖ ^ (2 * k) =
      ∑ w' : { m : Fin h // m ≠ l } → Fin (k + 1),
        ∑ i : Fin (k + 1), ‖slotOp A l x (e.symm (i, w'))‖ ^ (2 * k) := by
    calc ∑ w : Fin h → Fin (k + 1), ‖slotOp A l x w‖ ^ (2 * k)
        = ∑ p : Fin (k + 1) × ({ m : Fin h // m ≠ l } → Fin (k + 1)),
            ‖slotOp A l x (e.symm p)‖ ^ (2 * k) :=
          (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
      _ = ∑ w' : { m : Fin h // m ≠ l } → Fin (k + 1),
            ∑ i : Fin (k + 1), ‖slotOp A l x (e.symm (i, w'))‖ ^ (2 * k) :=
          Fintype.sum_prod_type_right _
  have hRHS : ∑ w : Fin h → Fin (k + 1), ‖x w‖ ^ (2 * k) =
      ∑ w' : { m : Fin h // m ≠ l } → Fin (k + 1),
        ∑ i : Fin (k + 1), ‖x (e.symm (i, w'))‖ ^ (2 * k) := by
    calc ∑ w : Fin h → Fin (k + 1), ‖x w‖ ^ (2 * k)
        = ∑ p : Fin (k + 1) × ({ m : Fin h // m ≠ l } → Fin (k + 1)),
            ‖x (e.symm p)‖ ^ (2 * k) :=
          (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
      _ = ∑ w' : { m : Fin h // m ≠ l } → Fin (k + 1),
            ∑ i : Fin (k + 1), ‖x (e.symm (i, w'))‖ ^ (2 * k) :=
          Fintype.sum_prod_type_right _
  rw [hLHS, hRHS, Finset.mul_sum]
  refine Finset.sum_le_sum fun w' _ => ?_
  let fib : LpSpace 𝕂 p (k + 1) := WithLp.toLp p fun i => x (e.symm (i, w'))
  have hupd : ∀ (i j : Fin (k + 1)), Function.update (e.symm (i, w')) l j = e.symm (j, w') := by
    intro i j
    ext m
    by_cases hm : m = l
    · subst hm; simp [e]
    · simp [e, hm]
  have hslot_eq : ∀ i : Fin (k + 1), slotOp A l x (e.symm (i, w')) = (A fib) i := by
    intro i
    rw [slotOp_apply]
    have hl : e.symm (i, w') l = i := by simp [e]
    rw [hl]
    have harg : (WithLp.toLp p fun j : Fin (k + 1) => x (Function.update (e.symm (i, w')) l j)) = fib := by
      ext j
      change x (Function.update (e.symm (i, w')) l j) = x (e.symm (j, w'))
      rw [hupd i j]
    rw [harg]
  simp_rw [hslot_eq]
  rw [← norm_pow_two_mul_pi hk (A fib)]
  have hfib_norm : ∑ i : Fin (k + 1), ‖x (e.symm (i, w'))‖ ^ (2 * k) = ‖fib‖ ^ (2 * k) := by
    rw [norm_pow_two_mul_pi hk fib]
  rw [hfib_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm fib) (2 * k)

/-- If `A` preserves the norm of every fiber of `x` along slot `l`, then `slotOp A l` preserves
the norm of `x`. -/
private lemma norm_slotOp_eq_of_fibers {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ} (hk : 1 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1))
    (l : Fin h)
    {x : PiLp ((2 * k : ℕ) : ℝ≥0∞) (fun _ : Fin h → Fin (k + 1) => 𝕂)}
    (hfib_iso : ∀ w : Fin h → Fin (k + 1),
      ‖A (WithLp.toLp ((2 * k : ℕ) : ℝ≥0∞) fun i : Fin (k + 1) => x (Function.update w l i))‖ =
        ‖WithLp.toLp ((2 * k : ℕ) : ℝ≥0∞) fun i : Fin (k + 1) => x (Function.update w l i)‖) :
    ‖slotOp A l x‖ = ‖x‖ := by
  classical
  let p : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : 2 * k ≠ 0)).mp ?_
  rw [norm_pow_two_mul_pi hk, norm_pow_two_mul_pi hk]
  let e := Equiv.piSplitAt l (fun _ : Fin h => Fin (k + 1))
  have hLHS : ∑ w : Fin h → Fin (k + 1), ‖slotOp A l x w‖ ^ (2 * k) =
      ∑ w' : { m : Fin h // m ≠ l } → Fin (k + 1),
        ∑ i : Fin (k + 1), ‖slotOp A l x (e.symm (i, w'))‖ ^ (2 * k) := by
    calc ∑ w : Fin h → Fin (k + 1), ‖slotOp A l x w‖ ^ (2 * k)
        = ∑ p : Fin (k + 1) × ({ m : Fin h // m ≠ l } → Fin (k + 1)),
            ‖slotOp A l x (e.symm p)‖ ^ (2 * k) :=
          (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
      _ = ∑ w' : { m : Fin h // m ≠ l } → Fin (k + 1),
            ∑ i : Fin (k + 1), ‖slotOp A l x (e.symm (i, w'))‖ ^ (2 * k) :=
          Fintype.sum_prod_type_right _
  have hRHS : ∑ w : Fin h → Fin (k + 1), ‖x w‖ ^ (2 * k) =
      ∑ w' : { m : Fin h // m ≠ l } → Fin (k + 1),
        ∑ i : Fin (k + 1), ‖x (e.symm (i, w'))‖ ^ (2 * k) := by
    calc ∑ w : Fin h → Fin (k + 1), ‖x w‖ ^ (2 * k)
        = ∑ p : Fin (k + 1) × ({ m : Fin h // m ≠ l } → Fin (k + 1)),
            ‖x (e.symm p)‖ ^ (2 * k) :=
          (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
      _ = ∑ w' : { m : Fin h // m ≠ l } → Fin (k + 1),
            ∑ i : Fin (k + 1), ‖x (e.symm (i, w'))‖ ^ (2 * k) :=
          Fintype.sum_prod_type_right _
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun w' _ => ?_
  let w₀ : Fin h → Fin (k + 1) := e.symm (⟨0, by omega⟩, w')
  let fib : LpSpace 𝕂 p (k + 1) := WithLp.toLp p fun i => x (e.symm (i, w'))
  have hupd : ∀ (i j : Fin (k + 1)), Function.update (e.symm (i, w')) l j = e.symm (j, w') := by
    intro i j
    ext m
    by_cases hm : m = l
    · subst hm; simp [e]
    · simp [e, hm]
  have hslot_eq : ∀ i : Fin (k + 1), slotOp A l x (e.symm (i, w')) = (A fib) i := by
    intro i
    rw [slotOp_apply]
    have hl : e.symm (i, w') l = i := by simp [e]
    rw [hl]
    have harg : (WithLp.toLp p fun j : Fin (k + 1) => x (Function.update (e.symm (i, w')) l j)) = fib := by
      ext j
      change x (Function.update (e.symm (i, w')) l j) = x (e.symm (j, w'))
      rw [hupd i j]
    rw [harg]
  simp_rw [hslot_eq]
  rw [← norm_pow_two_mul_pi hk (A fib)]
  have hfib_eq : fib = WithLp.toLp p fun i => x (Function.update w₀ l i) := by
    ext j; change x (e.symm (j, w')) = x (Function.update (e.symm (⟨0, by omega⟩, w')) l j)
    rw [hupd]
  rw [hfib_eq, hfib_iso w₀, ← hfib_eq, norm_pow_two_mul_pi hk fib]

/-- Partial tensor operator applying `A` to slots `0, …, r - 1` of `ℓ_{2k}^{(k+1)^h}`. -/
private noncomputable def tensorOpPartial {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ}
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1)) :
    ∀ (r : ℕ), r ≤ h →
      PiLp ((2 * k : ℕ) : ℝ≥0∞) (fun _ : Fin h → Fin (k + 1) => 𝕂) →L[𝕂]
        PiLp ((2 * k : ℕ) : ℝ≥0∞) (fun _ : Fin h → Fin (k + 1) => 𝕂)
  | 0, _ => ContinuousLinearMap.id 𝕂 _
  | r + 1, hr => (slotOp A ⟨r, by omega⟩).comp (tensorOpPartial A r (by omega))

/-- Full `h`-fold tensor power operator `A^{⊗h}` on `ℓ_{2k}^{(k+1)^h}`. -/
private noncomputable def tensorOp {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ}
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1)) :
    PiLp ((2 * k : ℕ) : ℝ≥0∞) (fun _ : Fin h → Fin (k + 1) => 𝕂) →L[𝕂]
      PiLp ((2 * k : ℕ) : ℝ≥0∞) (fun _ : Fin h → Fin (k + 1) => 𝕂) :=
  tensorOpPartial A h le_rfl

private lemma norm_tensorOpPartial_le {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ} (hk : 1 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1)) :
    ∀ (r : ℕ) (hr : r ≤ h), ‖tensorOpPartial A r hr‖ ≤ ‖A‖ ^ r
  | 0, _ => by
      simp [tensorOpPartial]
  | r + 1, hr => by
      dsimp only [tensorOpPartial]
      calc ‖(slotOp A ⟨r, by omega⟩).comp (tensorOpPartial A r (by omega))‖
          ≤ ‖slotOp A ⟨r, by omega⟩‖ * ‖tensorOpPartial A r (by omega)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖A‖ * ‖A‖ ^ r :=
            mul_le_mul (norm_slotOp_le hk A _) (norm_tensorOpPartial_le hk A r (by omega))
              (norm_nonneg _) (norm_nonneg A)
        _ = ‖A‖ ^ (r + 1) := by rw [pow_succ']

private lemma norm_tensorOp_le {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ} (hk : 1 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1)) :
    ‖tensorOp (h := h) A‖ ≤ ‖A‖ ^ h :=
  norm_tensorOpPartial_le hk A h le_rfl

private lemma tensorOpPartial_tensorPowGen {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ}
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1))
    (f : Fin h → LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1)) :
    ∀ (r : ℕ) (hr : r ≤ h),
      tensorOpPartial A r hr (tensorPowGen f) =
        tensorPowGen (fun l : Fin h => if l.1 < r then A (f l) else f l)
  | 0, _ => by simp [tensorOpPartial]
  | r + 1, hr => by
      dsimp only [tensorOpPartial, ContinuousLinearMap.comp_apply]
      rw [tensorOpPartial_tensorPowGen A f r (by omega), slotOp_tensorPowGen]
      congr 1
      ext l
      by_cases hl : l = ⟨r, by omega⟩
      · subst hl; simp
      · have hne : l.1 ≠ r := fun h => hl (Fin.ext h)
        rw [Function.update_of_ne hl]
        by_cases hlt : l.1 < r
        · have hlt' : l.1 < r + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ l.1 < r + 1 := by omega
          simp [hlt, hlt']

private lemma tensorOp_tensorPowGen {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ}
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (A : LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂]
         LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1))
    (f : Fin h → LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1)) :
    tensorOp A (tensorPowGen f) = tensorPowGen (fun l => A (f l)) := by
  simpa [tensorOp] using tensorOpPartial_tensorPowGen A f h le_rfl

/-- Norm of an elementary tensor is the product of the norms of its factors. -/
private lemma norm_tensorPowGen {𝕂 : Type*} [RCLike 𝕂] {k h : ℕ} (hk : 1 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))]
    (f : Fin h → LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1)) :
    ‖tensorPowGen f‖ = ∏ l : Fin h, ‖f l‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (by omega : 2 * k ≠ 0)).mp ?_
  rw [norm_pow_two_mul_pi hk, ← Finset.prod_pow]
  have hterm : ∀ l : Fin h, ‖f l‖ ^ (2 * k) = ∑ i : Fin (k + 1), ‖f l i‖ ^ (2 * k) :=
    fun l => norm_pow_two_mul_pi hk (f l)
  simp_rw [hterm, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change ‖∏ l : Fin h, f l (w l)‖ ^ (2 * k) = ∏ l : Fin h, ‖f l (w l)‖ ^ (2 * k)
  rw [norm_prod, Finset.prod_pow]

/-- Inductive dual-norm multiplicativity for tensorized linear functionals on `ℓ_{2k}^{(k+1)^h}`:
no Hölder conjugate exponent is needed. -/
private lemma norm_tensorDual_le {𝕂 : Type*} [RCLike 𝕂] {k : ℕ} (hk : 1 ≤ k)
    [Fact (1 ≤ ((2 * k : ℕ) : ℝ≥0∞))] :
    ∀ (h : ℕ)
      (g : Fin h → (LpSpace 𝕂 ((2 * k : ℕ) : ℝ≥0∞) (k + 1) →L[𝕂] 𝕂))
      (y : PiLp ((2 * k : ℕ) : ℝ≥0∞) (fun _ : Fin h → Fin (k + 1) => 𝕂)),
      ‖∑ α : Fin h → Fin (k + 1),
          (∏ l : Fin h, g l (WithLp.toLp ((2 * k : ℕ) : ℝ≥0∞) (Pi.single (α l) (1 : 𝕂)))) * y α‖ ≤
        (∏ l : Fin h, ‖g l‖) * ‖y‖
  | 0, g, y => by
      let p : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
      have huniq : (Finset.univ : Finset (Fin 0 → Fin (k + 1))) = {Fin.elim0} := by
        ext α
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim α Fin.elim0
      rw [huniq, Finset.sum_singleton, Fin.prod_univ_zero, Fin.prod_univ_zero, one_mul, one_mul]
      have hynorm : ‖y‖ = ‖y Fin.elim0‖ := by
        refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : 2 * k ≠ 0)).mp ?_
        rw [norm_pow_two_mul_pi hk, huniq, Finset.sum_singleton]
      rw [hynorm]
  | h + 1, g, y => by
      let p : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
      let e := Fin.consEquiv (fun _ : Fin (h + 1) => Fin (k + 1))
      let slice : Fin (k + 1) → PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂) :=
        fun i₀ => WithLp.toLp p fun α' => y (Fin.cons i₀ α')
      let uVec : LpSpace 𝕂 p (k + 1) :=
        WithLp.toLp p fun i₀ =>
          ∑ α' : Fin h → Fin (k + 1),
            (∏ l : Fin h, g l.succ (WithLp.toLp p (Pi.single (α' l) (1 : 𝕂)))) * slice i₀ α'
      have hsum_eq : ∑ α : Fin (h + 1) → Fin (k + 1),
            (∏ l : Fin (h + 1), g l (WithLp.toLp p (Pi.single (α l) (1 : 𝕂)))) * y α =
          g 0 uVec := by
        have hdecomp : uVec = ∑ i₀ : Fin (k + 1),
            (uVec i₀) • WithLp.toLp p (Pi.single i₀ (1 : 𝕂)) := by
          ext j
          rw [piLp_sum_apply', Finset.sum_eq_single j]
          · simp
          · intro i₀ _ hne
            change uVec i₀ * Pi.single (M := fun _ : Fin (k + 1) => 𝕂) i₀ (1 : 𝕂) j = 0
            rw [Pi.single_eq_of_ne hne.symm, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        conv_rhs => rw [hdecomp]
        rw [map_sum]
        have hsplit : ∑ α : Fin (h + 1) → Fin (k + 1),
              (∏ l : Fin (h + 1), g l (WithLp.toLp p (Pi.single (α l) (1 : 𝕂)))) * y α =
            ∑ i₀ : Fin (k + 1), ∑ α' : Fin h → Fin (k + 1),
              (∏ l : Fin (h + 1),
                g l (WithLp.toLp p (Pi.single ((Fin.cons (α := fun _ : Fin (h + 1) => Fin (k + 1)) i₀ α') l) (1 : 𝕂)))) *
                y (Fin.cons i₀ α') := by
          rw [← Fintype.sum_prod_type']
          exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
        rw [hsplit]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [map_smul, smul_eq_mul]
        rw [mul_comm (uVec i₀)]
        simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        change (∑ α' : Fin h → Fin (k + 1),
            g 0 (WithLp.toLp p (Pi.single i₀ (1 : 𝕂))) *
              (∏ l : Fin h, g l.succ (WithLp.toLp p (Pi.single (α' l) (1 : 𝕂)))) *
              y (Fin.cons i₀ α')) =
          g 0 (WithLp.toLp p (Pi.single i₀ (1 : 𝕂))) *
            (∑ α' : Fin h → Fin (k + 1),
              (∏ l : Fin h, g l.succ (WithLp.toLp p (Pi.single (α' l) (1 : 𝕂)))) *
                y (Fin.cons i₀ α'))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α' _ => ?_
        ring
      have hu_norm : ‖uVec‖ ≤ (∏ l : Fin h, ‖g l.succ‖) * ‖y‖ := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
          (by omega : 2 * k ≠ 0)).mp ?_
        rw [mul_pow, norm_pow_two_mul_pi hk uVec, norm_pow_two_mul_pi hk y]
        have hy_split : ∑ α : Fin (h + 1) → Fin (k + 1), ‖y α‖ ^ (2 * k) =
            ∑ i₀ : Fin (k + 1), ‖slice i₀‖ ^ (2 * k) := by
          have h1 : ∑ α : Fin (h + 1) → Fin (k + 1), ‖y α‖ ^ (2 * k) =
              ∑ i₀ : Fin (k + 1), ∑ α' : Fin h → Fin (k + 1), ‖y (Fin.cons i₀ α')‖ ^ (2 * k) := by
            rw [← Fintype.sum_prod_type']
            exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
          rw [h1]
          refine Finset.sum_congr rfl fun i₀ _ => ?_
          rw [norm_pow_two_mul_pi hk (slice i₀)]
        rw [hy_split, Finset.mul_sum]
        refine Finset.sum_le_sum fun i₀ _ => ?_
        have hih := norm_tensorDual_le hk h (fun l => g l.succ) (slice i₀)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hih (2 * k)
      rw [hsum_eq, Fin.prod_univ_succ, mul_assoc]
      exact ((g 0).le_opNorm uVec).trans (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _))

/-- Hahn–Banach dual functional separating a vector `T₀` from a subspace `W` at distance `≥ lam`. -/
private lemma exists_dual_functional_of_dist_ge {𝕂 V : Type*} [RCLike 𝕂]
    [SeminormedAddCommGroup V] [NormedSpace 𝕂 V]
    (W : Subspace 𝕂 V) (T₀ : V) {lam : ℝ} (hlam_pos : 0 < lam)
    (hdist : ∀ A ∈ W, lam ≤ ‖T₀ - A‖) :
    ∃ Λ : StrongDual 𝕂 V, ‖Λ‖ ≤ 1 ∧ (∀ A ∈ W, Λ A = 0) ∧ Λ T₀ = (lam : 𝕂) := by
  let S_sub : Subspace 𝕂 V := W ⊔ Submodule.span 𝕂 ({T₀} : Set V)
  have hS_decomp : ∀ y : S_sub, ∃ (A : V) (c : 𝕂), A ∈ W ∧ (y : V) = A + c • T₀ := by
    intro y
    rcases Submodule.mem_sup.mp y.2 with ⟨A, hA, B, hB, hAB⟩
    rcases Submodule.mem_span_singleton.mp hB with ⟨c, rfl⟩
    exact ⟨A, c, hA, hAB.symm⟩
  have hS_bound : ∀ {A : V} {c : 𝕂}, A ∈ W → ‖c * (lam : 𝕂)‖ ≤ ‖A + c • T₀‖ := by
    intro A c hA
    by_cases hc : c = 0
    · subst hc; rw [zero_mul, norm_zero]; exact norm_nonneg _
    · have hB : -(c⁻¹ • A) ∈ W := W.neg_mem (W.smul_mem c⁻¹ hA)
      have h1 : lam ≤ ‖T₀ - (-(c⁻¹ • A))‖ := hdist _ hB
      have hrew : A + c • T₀ = c • (T₀ - (-(c⁻¹ • A))) := by
        rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, add_comm]
      rw [hrew, norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_pos hlam_pos]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
  have hS_uniq : ∀ {A₁ A₂ : V} {c₁ c₂ : 𝕂},
      A₁ ∈ W → A₂ ∈ W → A₁ + c₁ • T₀ = A₂ + c₂ • T₀ → c₁ = c₂ := by
    intro A₁ A₂ c₁ c₂ hA₁ hA₂ heq
    have hsub : (A₁ - A₂) + (c₁ - c₂) • T₀ = 0 := by
      have h1 : (A₁ - A₂) + (c₁ - c₂) • T₀ = (A₁ + c₁ • T₀) - (A₂ + c₂ • T₀) := by
        rw [sub_smul]; abel
      rw [h1, heq, sub_self]
    have hle := hS_bound (W.sub_mem hA₁ hA₂) (c := c₁ - c₂)
    rw [hsub, norm_zero] at hle
    have h0 : (c₁ - c₂) * (lam : 𝕂) = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hlam_ne : (lam : 𝕂) ≠ 0 := RCLike.ofReal_ne_zero.mpr (ne_of_gt hlam_pos)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hlam_ne)
  choose decompA decompC hdecompA hdecompEq using hS_decomp
  let φ₀_lin : S_sub →ₗ[𝕂] 𝕂 :=
    { toFun := fun y => decompC y * (lam : 𝕂)
      map_add' := fun y₁ y₂ => by
        have hsum : (y₁ + y₂ : V) = (decompA y₁ + decompA y₂) + (decompC y₁ + decompC y₂) • T₀ := by
          rw [hdecompEq y₁, hdecompEq y₂, add_smul]
          abel
        have hc := hS_uniq (hdecompA (y₁ + y₂)) (W.add_mem (hdecompA y₁) (hdecompA y₂))
          ((hdecompEq (y₁ + y₂)).symm.trans hsum)
        rw [hc, add_mul]
      map_smul' := fun a y => by
        have hsm : ((a • y : S_sub) : V) = (a • decompA y) + (a * decompC y) • T₀ := by
          change a • (y : V) = _
          rw [hdecompEq y, smul_add, smul_smul]
        have hc := hS_uniq (hdecompA (a • y)) (W.smul_mem a (hdecompA y))
          ((hdecompEq (a • y)).symm.trans hsm)
        simp only [RingHom.id_apply, smul_eq_mul, hc, mul_assoc] }
  have hφ₀_bound : ∀ y : S_sub, ‖φ₀_lin y‖ ≤ 1 * ‖y‖ := fun y => by
    rw [one_mul]
    change ‖decompC y * (lam : 𝕂)‖ ≤ ‖(y : V)‖
    rw [hdecompEq y]
    exact hS_bound (hdecompA y)
  let φ₀ : StrongDual 𝕂 S_sub :=
    { toLinearMap := φ₀_lin
      cont := AddMonoidHomClass.continuous_of_bound φ₀_lin 1 hφ₀_bound }
  have hφ₀_norm : ‖φ₀‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one hφ₀_bound
  obtain ⟨Λ, hΛ_ext, hΛ_norm_eq⟩ := exists_extension_norm_eq S_sub φ₀
  refine ⟨Λ, hΛ_norm_eq.le.trans hφ₀_norm, ?_, ?_⟩
  · intro A hA
    have hmem : A ∈ S_sub := Submodule.mem_sup_left hA
    have h1 := hΛ_ext ⟨A, hmem⟩
    have hc : decompC ⟨A, hmem⟩ = 0 :=
      hS_uniq (hdecompA ⟨A, hmem⟩) hA (by simpa using (hdecompEq ⟨A, hmem⟩).symm)
    change Λ A = decompC ⟨A, hmem⟩ * (lam : 𝕂) at h1
    rw [h1, hc, zero_mul]
  · have hmem : T₀ ∈ S_sub := Submodule.mem_sup_right (Submodule.mem_span_singleton_self T₀)
    have h1 := hΛ_ext ⟨T₀, hmem⟩
    have hc : decompC ⟨T₀, hmem⟩ = 1 :=
      hS_uniq (hdecompA ⟨T₀, hmem⟩) W.zero_mem (by simpa using (hdecompEq ⟨T₀, hmem⟩).symm)
    change Λ T₀ = decompC ⟨T₀, hmem⟩ * (lam : 𝕂) at h1
    rw [h1, hc, one_mul]

/-- Any continuous linear functional `Λ` of norm `≤ 1` on `X →L[𝕂] X` (for finite-dimensional `X`)
is a finite convex combination of rank-one evaluations `A ↦ g (A z)` with `‖z‖ ≤ 1` and `‖g‖ ≤ 1`. -/
private lemma exists_convex_rep_of_dual_norm_le {𝕂 X : Type*} [RCLike 𝕂]
    [NormedAddCommGroup X] [NormedSpace 𝕂 X] [FiniteDimensional 𝕂 X]
    (Λ : StrongDual 𝕂 (X →L[𝕂] X)) (hΛ_norm : ‖Λ‖ ≤ 1) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (zRep : Fin m → X) (gRep : Fin m → StrongDual 𝕂 X),
      (∀ a : Fin m, 0 ≤ w a) ∧ (∑ a : Fin m, w a = 1) ∧
      (∀ a : Fin m, ‖zRep a‖ ≤ 1) ∧ (∀ a : Fin m, ‖gRep a‖ ≤ 1) ∧
      (∀ A : X →L[𝕂] X, Λ A = ∑ a : Fin m, ((w a : ℝ) : 𝕂) * gRep a (A (zRep a))) := by
  let elemEval (z : X) (g : StrongDual 𝕂 X) : StrongDual 𝕂 (X →L[𝕂] X) :=
    ({ toFun := fun A => g (A z)
       map_add' := fun A B => by simp
       map_smul' := fun c A => by simp } : (X →L[𝕂] X) →ₗ[𝕂] 𝕂).toContinuousLinearMap
  let S_elem : Set (StrongDual 𝕂 (X →L[𝕂] X)) :=
    { φ | ∃ (z : X) (g : StrongDual 𝕂 X), ‖z‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧ φ = elemEval z g }
  have hS_ne : S_elem.Nonempty := ⟨elemEval 0 0, 0, 0, by simp, by simp, rfl⟩
  have hS_comp : IsCompact S_elem := by
    have : ProperSpace X := FiniteDimensional.proper 𝕂 X
    have : ProperSpace (StrongDual 𝕂 X) := FiniteDimensional.proper 𝕂 (StrongDual 𝕂 X)
    have hprod : IsCompact (Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall (0 : StrongDual 𝕂 X) 1) :=
      (isCompact_closedBall (0 : X) 1).prod (isCompact_closedBall (0 : StrongDual 𝕂 X) 1)
    have hcont : Continuous (fun q : X × StrongDual 𝕂 X => elemEval q.1 q.2) := by
      refine (Metric.continuous_iff (α := X × StrongDual 𝕂 X) (β := StrongDual 𝕂 (X →L[𝕂] X))).mpr ?_
      rintro ⟨z₀, g₀⟩ ε hε
      let B : ℝ := max ‖z₀‖ ‖g₀‖ + 1
      have hB_pos : 0 < B := by positivity
      refine ⟨min 1 (ε / (3 * B)), lt_min zero_lt_one (by positivity), fun ⟨z, g⟩ hdist => ?_⟩
      have hdz : ‖z - z₀‖ < min 1 (ε / (3 * B)) :=
        lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
      have hdg : ‖g - g₀‖ < min 1 (ε / (3 * B)) :=
        lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
      have hz_le : ‖z‖ ≤ B := by
        have := norm_sub_norm_le z z₀
        have h1 : ‖z - z₀‖ < 1 := lt_of_lt_of_le hdz (min_le_left _ _)
        linarith [le_max_left ‖z₀‖ ‖g₀‖]
      have hdiff_le : ‖elemEval z g - elemEval z₀ g₀‖ ≤ ‖g - g₀‖ * ‖z‖ + ‖g₀‖ * ‖z - z₀‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
        have hident : (elemEval z g - elemEval z₀ g₀) A = (g - g₀) (A z) + g₀ (A (z - z₀)) := by
          change g (A z) - g₀ (A z₀) = (g (A z) - g₀ (A z)) + g₀ (A (z - z₀))
          rw [map_sub, map_sub]; ring
        rw [hident]
        calc ‖(g - g₀) (A z) + g₀ (A (z - z₀))‖
            ≤ ‖(g - g₀) (A z)‖ + ‖g₀ (A (z - z₀))‖ := norm_add_le _ _
          _ ≤ ‖g - g₀‖ * ‖A z‖ + ‖g₀‖ * ‖A (z - z₀)‖ :=
              add_le_add ((g - g₀).le_opNorm _) (g₀.le_opNorm _)
          _ ≤ ‖g - g₀‖ * (‖A‖ * ‖z‖) + ‖g₀‖ * (‖A‖ * ‖z - z₀‖) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (A.le_opNorm z) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (A.le_opNorm (z - z₀)) (norm_nonneg _))
          _ = (‖g - g₀‖ * ‖z‖ + ‖g₀‖ * ‖z - z₀‖) * ‖A‖ := by ring
      dsimp only
      have hdist_eq :
          @dist (StrongDual 𝕂 (X →L[𝕂] X)) ContinuousLinearMap.toPseudoMetricSpace.toDist
            (elemEval z g) (elemEval z₀ g₀) = ‖elemEval z g - elemEval z₀ g₀‖ :=
        @dist_eq_norm (StrongDual 𝕂 (X →L[𝕂] X)) ContinuousLinearMap.toSeminormedAddCommGroup _ _
      rw [hdist_eq]
      have hdg_lt : ‖g - g₀‖ < ε / (3 * B) := lt_of_lt_of_le hdg (min_le_right _ _)
      have hdz_lt : ‖z - z₀‖ < ε / (3 * B) := lt_of_lt_of_le hdz (min_le_right _ _)
      have ht1 : ‖g - g₀‖ * ‖z‖ ≤ (ε / (3 * B)) * B :=
        mul_le_mul hdg_lt.le hz_le (norm_nonneg _) (by positivity)
      have ht2 : ‖g₀‖ * ‖z - z₀‖ ≤ B * (ε / (3 * B)) :=
        mul_le_mul (by linarith [le_max_right ‖z₀‖ ‖g₀‖]) hdz_lt.le (norm_nonneg _) hB_pos.le
      have hcancel : (ε / (3 * B)) * B = ε / 3 := by field_simp [hB_pos.ne']
      linarith
    have himg : S_elem = (fun q : X × StrongDual 𝕂 X => elemEval q.1 q.2) ''
        (Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall (0 : StrongDual 𝕂 X) 1) := by
      ext φ
      simp [S_elem, Metric.mem_closedBall, dist_zero_right, eq_comm]
    rw [himg]
    exact hprod.image hcont
  have hS_bal : ∀ φ ∈ S_elem, ∀ ω : 𝕂, ‖ω‖ = 1 → ω • φ ∈ S_elem := by
    rintro φ ⟨z, g, hz, hg, rfl⟩ ω hω
    refine ⟨z, ω • g, hz, ?_, ?_⟩
    · rw [norm_smul, hω, one_mul]; exact hg
    · ext A; simp [elemEval]
  have hS_norm : ∀ A : X →L[𝕂] X, (∀ φ ∈ S_elem, ‖φ A‖ ≤ 1) → ‖A‖ ≤ 1 := by
    intro A hA
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    by_cases hx : x = 0
    · subst hx; simp
    · let z : X := ((‖x‖ : ℝ) : 𝕂)⁻¹ • x
      have hz1 : ‖z‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hx),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' (𝕜 := 𝕂) (A z)
      have hmem : elemEval z g ∈ S_elem := ⟨z, g, hz1.le, hg1, rfl⟩
      have hle := hA (elemEval z g) hmem
      change ‖g (A z)‖ ≤ 1 at hle
      rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hle
      have hAz : ‖A z‖ = ‖x‖⁻¹ * ‖A x‖ := by
        dsimp only [z]
        rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hx)]
      rw [hAz] at hle
      exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hx)).mp hle |>.trans (by linarith)
  have hΛ_hull : Λ ∈ convexHull ℝ S_elem :=
    mem_convexHull_of_norm_le hS_ne hS_comp hS_bal hS_norm hΛ_norm
  rw [convexHull_eq] at hΛ_hull
  rcases hΛ_hull with ⟨ι, t, w₀, φs, hw_nn, hw_sum, hφ_mem, hcenter⟩
  let eFin := t.equivFin
  have hex_zg : ∀ a : Fin t.card, ∃ (z : X) (g : StrongDual 𝕂 X),
      ‖z‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧ φs (eFin.symm a).1 = elemEval z g :=
    fun a => hφ_mem (eFin.symm a).1 (eFin.symm a).2
  choose zRep gRep hzRep hgRep hφRep using hex_zg
  refine ⟨t.card, fun a => w₀ (eFin.symm a).1, zRep, gRep,
    fun a => hw_nn _ (eFin.symm a).2, ?_, hzRep, hgRep, ?_⟩
  · calc ∑ a : Fin t.card, w₀ (eFin.symm a).1
        = ∑ a : t, w₀ a.1 := Fintype.sum_equiv eFin.symm _ _ fun _ => rfl
      _ = ∑ a ∈ t, w₀ a := Finset.sum_attach t w₀
      _ = 1 := hw_sum
  · intro A
    have hcm : t.centerMass w₀ φs = ∑ a ∈ t, w₀ a • φs a := Finset.centerMass_eq_of_sum_1 t φs hw_sum
    rw [← hcenter, hcm]
    have hsum_apply : (∑ a ∈ t, w₀ a • φs a) A = ∑ a ∈ t, (w₀ a • φs a) A := by simp
    rw [hsum_apply]
    calc ∑ a ∈ t, (w₀ a • φs a) A
        = ∑ a : t, (w₀ a.1 • φs a.1) A := (Finset.sum_attach t (fun a => (w₀ a • φs a) A)).symm
      _ = ∑ a : Fin t.card, (w₀ (eFin.symm a).1 • φs (eFin.symm a).1) A :=
            (Fintype.sum_equiv eFin.symm _ _ fun _ => rfl).symm
      _ = ∑ a : Fin t.card, ((w₀ (eFin.symm a).1 : ℝ) : 𝕂) * gRep a (A (zRep a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            change w₀ (eFin.symm a).1 • φs (eFin.symm a).1 A = ((w₀ (eFin.symm a).1 : ℝ) : 𝕂) * gRep a (A (zRep a))
            rw [hφRep a, RCLike.real_smul_eq_coe_mul]
            rfl

/-- Product of reals in `[0, 1]` is at most `1`. -/
private lemma finset_prod_le_one_of_bounds {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∏ i ∈ s, f i ≤ 1 :=
        ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

end TensorHelpers

section ExactTensorMultiplicativity

/-- **Theorem 3 (all even integers `p = 2k ≥ 4` and exact tensor multiplicativity)**. -/
public theorem evenExponent_tensorPower_exact_extension_norm_proof :
    Claim.evenExponent_tensorPower_exact_extension_norm := by
  classical
  intro 𝕂 _ k hk p hp
  have hk1 : 1 ≤ k := by omega
  let E : Submodule 𝕂 (LpSpace 𝕂 p (k + 1)) := LinearMap.range (evenPlaneGen 𝕂 k)
  let F : Submodule 𝕂 (LpSpace 𝕂 p (k + 1)) := LinearMap.range (oddPlaneGen 𝕂 k)
  let u : E ≃ₗᵢ[𝕂] F := evenPlaneIsometry 𝕂 k hk
  let uMap : E →ₗ[𝕂] LpSpace 𝕂 p (k + 1) := F.subtype.comp u.toLinearMap
  obtain ⟨T₀, hT₀_ext, hlam_gt1, hmin_eq⟩ := exists_min_extension_evenPlane 𝕂 hk
  set lam : ℝ := ‖T₀‖
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt1
  -- Explicit dual functionals ψ_false, ψ_true on LpSpace 𝕂 p (k + 1) extracting (s, t) from evenPlaneGen 𝕂 k (s, t)
  have hw0_ne : ((evenWeight k 0 : ℝ) : 𝕂) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (evenWeight_pos hk1 (by omega)).ne'
  have hw2_ne : ((evenWeight k 2 : ℝ) : 𝕂) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (evenWeight_pos hk1 (by omega)).ne'
  have h2_ne : (2 : 𝕂) ≠ 0 := by
    have : ((2 : ℝ) : 𝕂) ≠ 0 := RCLike.ofReal_ne_zero.mpr (by norm_num)
    simp
  let stdPair : Bool → 𝕂 × 𝕂 := fun c => if c then (0, 1) else (1, 0)
  let eVec : Bool → LpSpace 𝕂 p (k + 1) := fun c => evenPlaneGen 𝕂 k (stdPair c)
  let ψCoeff : Bool → Fin (k + 1) → 𝕂 := fun c i =>
    if c then
      if i.1 = 0 then -((2 : 𝕂)⁻¹ * ((evenWeight k 0 : ℝ) : 𝕂)⁻¹)
      else if i.1 = 1 then (2 : 𝕂)⁻¹ * ((evenWeight k 2 : ℝ) : 𝕂)⁻¹
      else 0
    else
      if i.1 = 0 then ((evenWeight k 0 : ℝ) : 𝕂)⁻¹ else 0
  let ψ : Bool → (LpSpace 𝕂 p (k + 1) →L[𝕂] 𝕂) := fun c =>
    ({ toFun := fun x => ∑ i : Fin (k + 1), ψCoeff c i * x i
       map_add' := fun x y => by
         change ∑ i, ψCoeff c i * (x i + y i) = (∑ i, ψCoeff c i * x i) + ∑ i, ψCoeff c i * y i
         simp only [mul_add, Finset.sum_add_distrib]
       map_smul' := fun a x => by
         change ∑ i, ψCoeff c i * (a * x i) = a * ∑ i, ψCoeff c i * x i
         rw [Finset.mul_sum]
         refine Finset.sum_congr rfl fun i _ => by ring } : LpSpace 𝕂 p (k + 1) →ₗ[𝕂] 𝕂).toContinuousLinearMap
  have hψ_eval : ∀ (c : Bool) (z : 𝕂 × 𝕂),
      ψ c (evenPlaneGen 𝕂 k z) = if c then z.2 else z.1 := by
    intro c z
    have hidx0 : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by
      intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    have hsum2 : ∀ f : Fin (k + 1) → 𝕂,
        (∀ i : Fin (k + 1), i ≠ ⟨0, by omega⟩ → i ≠ ⟨1, by omega⟩ → f i = 0) →
        ∑ i : Fin (k + 1), f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
      intro f hf
      rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hidx0]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hf i hi.1 hi.2
    change ∑ i : Fin (k + 1), ψCoeff c i * (evenPlaneGen 𝕂 k z) i = if c then z.2 else z.1
    rw [hsum2]
    · cases c
      · simp only [ψCoeff, Bool.false_eq_true, ↓reduceIte, one_ne_zero, zero_mul, add_zero,
          evenPlaneGen, evenPlaneMapGen, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
          mul_zero, Nat.cast_zero]
        rw [← mul_assoc, inv_mul_cancel₀ hw0_ne, one_mul]
      · simp only [ψCoeff, ↓reduceIte, one_ne_zero, evenPlaneGen, evenPlaneMapGen,
          LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, mul_zero, Nat.cast_zero,
          zero_mul, add_zero, mul_one, Nat.cast_ofNat]
        field_simp [h2_ne, hw0_ne, hw2_ne]
        ring
    · intro i h0 h1
      have hi0 : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
      have hi1 : i.1 ≠ 1 := fun h => h1 (Fin.ext h)
      cases c <;> simp only [ψCoeff, Bool.false_eq_true, hi0, hi1, ↓reduceIte, zero_mul]
  have hψ_dual : ∀ c c' : Bool, ψ c (eVec c') = if c = c' then 1 else 0 := by
    intro c c'; dsimp only [eVec, stdPair]; rw [hψ_eval]
    cases c <;> cases c' <;> simp
  -- Step 1: Build Hahn–Banach dual functional Λ on (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1)) = (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1)) with ‖Λ‖ ≤ 1, Λ|_W = 0, Λ T₀ = lam
  let W : Submodule 𝕂 (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1)) :=
    { carrier := { A : (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1)) | ∀ x : E, A (x : LpSpace 𝕂 p (k + 1)) = 0 }
      add_mem' := fun hA hB x => by simp [hA x, hB x]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c A hA x => by simp [hA x] }
  have hdist_W : ∀ A ∈ W, lam ≤ ‖T₀ - A‖ := by
    intro A hA
    have hext : ∀ x : E, (T₀ - A) (x : LpSpace 𝕂 p (k + 1)) = uMap x := by
      intro x
      change T₀ (x : LpSpace 𝕂 p (k + 1)) - A (x : LpSpace 𝕂 p (k + 1)) = (u x : LpSpace 𝕂 p (k + 1))
      rw [hT₀_ext x, hA x, sub_zero]
    have hle : minLinearExtensionNorm 𝕂 uMap ≤ ‖T₀ - A‖ :=
      minLinearExtensionNorm_le (T₀ - A) hext
    rwa [hmin_eq] at hle
  obtain ⟨Λ, hΛ_norm, hΛ_W, hΛ_T₀⟩ := exists_dual_functional_of_dist_ge W T₀ hlam_pos hdist_W
  -- Step 2: Matrix entries M i j = Λ (rank1 j i) and Representation 1 (via f_false, f_true)
  let eStd : Fin (k + 1) → LpSpace 𝕂 p (k + 1) := fun i => WithLp.toLp p (Pi.single i (1 : 𝕂))
  let rank1Op (j i : Fin (k + 1)) : (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1)) :=
    ({ toFun := fun x => (x j) • eStd i
       map_add' := fun x y => by simp [add_smul]
       map_smul' := fun c x => by simp [smul_smul] } : LpSpace 𝕂 p (k + 1) →ₗ[𝕂] LpSpace 𝕂 p (k + 1)).toContinuousLinearMap
  have hA_matrix : ∀ A : (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1)), A = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (A (eStd j) i) • rank1Op j i := by
    intro A
    ext x i₀
    have hx : x = ∑ j : Fin (k + 1), (x j) • eStd j := by
      ext j₀
      rw [piLp_sum_apply', Finset.sum_eq_single j₀]
      · simp [eStd]
      · intro j _ hne
        change x j * Pi.single (M := fun _ : Fin (k + 1) => 𝕂) j (1 : 𝕂) j₀ = 0
        rw [Pi.single_eq_of_ne hne.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hsum_eval : ∀ (s : Finset (Fin (k + 1))) (F : Fin (k + 1) → (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1))),
        (∑ a ∈ s, F a) x = ∑ a ∈ s, F a x := fun s F => by simp
    conv_lhs => rw [hx, map_sum]
    rw [piLp_sum_apply', hsum_eval, piLp_sum_apply']
    conv_rhs =>
      rw [Finset.sum_eq_single i₀
        (fun i _ hne => by
          rw [hsum_eval, piLp_sum_apply']
          refine Finset.sum_eq_zero fun j _ => ?_
          change A (eStd j) i * (x j * Pi.single (M := fun _ : Fin (k + 1) => 𝕂) i (1 : 𝕂) i₀) = 0
          rw [Pi.single_eq_of_ne hne.symm, mul_zero, mul_zero])
        (fun hnot => absurd (Finset.mem_univ _) hnot)]
    rw [hsum_eval, piLp_sum_apply']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul]
    change x j * A (eStd j) i₀ = (A (eStd j) i₀) * (x j * (eStd i₀ i₀))
    simp [eStd, mul_comm]
  let M : Fin (k + 1) → Fin (k + 1) → 𝕂 := fun i j => Λ (rank1Op j i)
  have hΛ_matrix : ∀ A : (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1)), Λ A = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), M i j * A (eStd j) i := by
    intro A
    conv_lhs => rw [hA_matrix A]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- Representation 1: Λ A = ∑ c : Bool, fDual c (A (eVec c))
  let outOp (y : LpSpace 𝕂 p (k + 1)) (φ : LpSpace 𝕂 p (k + 1) →L[𝕂] 𝕂) : (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1)) :=
    ({ toFun := fun x => (φ x) • y
       map_add' := fun x₁ x₂ => by simp [add_smul]
       map_smul' := fun a x => by simp [smul_smul] } : LpSpace 𝕂 p (k + 1) →ₗ[𝕂] LpSpace 𝕂 p (k + 1)).toContinuousLinearMap
  let fDual : Bool → (LpSpace 𝕂 p (k + 1) →L[𝕂] 𝕂) := fun c =>
    ({ toFun := fun y => Λ (outOp y (ψ c))
       map_add' := fun y₁ y₂ => by
         have h : outOp (y₁ + y₂) (ψ c) = outOp y₁ (ψ c) + outOp y₂ (ψ c) := by
           ext x i
           change (ψ c x) * (y₁ i + y₂ i) = (ψ c x) * y₁ i + (ψ c x) * y₂ i
           ring
         rw [h, map_add]
       map_smul' := fun a y => by
         have h : outOp (a • y) (ψ c) = a • outOp y (ψ c) := by
           ext x i
           change (ψ c x) * (a * y i) = a * ((ψ c x) * y i)
           ring
         rw [h, map_smul, RingHom.id_apply] } : LpSpace 𝕂 p (k + 1) →ₗ[𝕂] 𝕂).toContinuousLinearMap
  have hRep1 : ∀ A : (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1)), Λ A = ∑ c : Bool, fDual c (A (eVec c)) := by
    intro A
    let Aproj : (LpSpace 𝕂 p (k + 1) →L[𝕂] LpSpace 𝕂 p (k + 1)) := outOp (A (eVec false)) (ψ false) + outOp (A (eVec true)) (ψ true)
    have hdiff : A - Aproj ∈ W := by
      rintro ⟨_, ⟨z, rfl⟩⟩
      change A (evenPlaneGen 𝕂 k z) -
        ((ψ false (evenPlaneGen 𝕂 k z)) • A (eVec false) +
         (ψ true (evenPlaneGen 𝕂 k z)) • A (eVec true)) = 0
      rw [hψ_eval false z, hψ_eval true z]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hz : evenPlaneGen 𝕂 k z = z.1 • eVec false + z.2 • eVec true := by
        dsimp only [eVec, stdPair]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1; ext <;> simp
      rw [hz, map_add, map_smul, map_smul, sub_self]
    have hEq : Λ A = Λ Aproj := sub_eq_zero.mp (by rw [← map_sub]; exact hΛ_W _ hdiff)
    rw [hEq]
    dsimp only [Aproj]
    rw [map_add, Fintype.sum_bool]
    change Λ (outOp (A (eVec false)) (ψ false)) + Λ (outOp (A (eVec true)) (ψ true)) =
      Λ (outOp (A (eVec true)) (ψ true)) + Λ (outOp (A (eVec false)) (ψ false))
    rw [add_comm]
  have hM_rep1 : ∀ i j : Fin (k + 1), M i j = ∑ c : Bool, fDual c (eStd i) * eVec c j := by
    intro i j
    dsimp only [M]
    rw [hRep1 (rank1Op j i)]
    refine Finset.sum_congr rfl fun c _ => ?_
    change fDual c ((eVec c j) • eStd i) = fDual c (eStd i) * eVec c j
    rw [map_smul, smul_eq_mul, mul_comm]
  -- Step 3: Representation 2 via CompactConvex.mem_convexHull_of_norm_le
  obtain ⟨mRep, w, zRep, gRep, hw_nn, hw_sum, hzRep, hgRep, hRep2⟩ :=
    exists_convex_rep_of_dual_norm_le Λ hΛ_norm
  have hM_rep2 : ∀ i j : Fin (k + 1),
      M i j = ∑ a : Fin mRep, ((w a : ℝ) : 𝕂) * gRep a (eStd i) * (zRep a j) := by
    intro i j
    dsimp only [M]
    rw [hRep2 (rank1Op j i)]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ((w a : ℝ) : 𝕂) * gRep a ((zRep a j) • eStd i) = _
    rw [map_smul, smul_eq_mul]; ring
  -- Step 4: Now prove the claim for u, lam, and every h : ℕ
  refine ⟨u, lam, fun z => evenPlaneIsometry_apply 𝕂 hk z, hlam_gt1, hmin_eq, fun h => ?_⟩
  let Eh : Submodule 𝕂 (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) :=
    Submodule.span 𝕂 (Set.range fun z : Fin h → 𝕂 × 𝕂 =>
      tensorPowGen (k := k) (fun l => evenPlaneGen 𝕂 k (z l)))
  let Fh : Submodule 𝕂 (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) :=
    Submodule.span 𝕂 (Set.range fun z : Fin h → 𝕂 × 𝕂 =>
      tensorPowGen (k := k) (fun l => oddPlaneGen 𝕂 k (z l)))
  -- Basis of Eh indexed by Fin h → Bool
  let basisVec : (Fin h → Bool) → (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) := fun b =>
    tensorPowGen (k := k) (fun l => eVec (b l))
  have hbasis_mem : ∀ b : Fin h → Bool, basisVec b ∈ Eh := fun b =>
    Submodule.subset_span ⟨fun l => stdPair (b l), rfl⟩
  have hgen_in_span : ∀ z : Fin h → 𝕂 × 𝕂,
      tensorPowGen (k := k) (fun l => evenPlaneGen 𝕂 k (z l)) =
        ∑ b : Fin h → Bool, (∏ l : Fin h, if b l then (z l).2 else (z l).1) • basisVec b := by
    intro z
    ext w
    rw [piLp_sum_apply']
    change (∏ l : Fin h, evenPlaneGen 𝕂 k (z l) (w l)) =
      ∑ b : Fin h → Bool, (∏ l : Fin h, if b l then (z l).2 else (z l).1) *
        (∏ l : Fin h, eVec (b l) (w l))
    have hfac : ∀ l : Fin h, evenPlaneGen 𝕂 k (z l) (w l) =
        ∑ c : Bool, (if c then (z l).2 else (z l).1) * eVec c (w l) := by
      intro l
      have hz : evenPlaneGen 𝕂 k (z l) = (z l).1 • eVec false + (z l).2 • eVec true := by
        dsimp only [eVec, stdPair]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1; ext <;> simp
      rw [hz, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      simp [add_comm]
    simp_rw [hfac, Fintype.prod_sum, ← Finset.prod_mul_distrib]
  have hbasis_li : LinearIndependent 𝕂 basisVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b₀
    let Ψb : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) →ₗ[𝕂] 𝕂 :=
      { toFun := fun y => ∑ w : Fin h → Fin (k + 1), (∏ l : Fin h, ψCoeff (b₀ l) (w l)) * y w
        map_add' := fun y₁ y₂ => by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun a y => by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by ring }
    have hΨ_eval : ∀ b : Fin h → Bool, Ψb (basisVec b) = if b = b₀ then 1 else 0 := by
      intro b
      change ∑ w : Fin h → Fin (k + 1),
          (∏ l : Fin h, ψCoeff (b₀ l) (w l)) * (∏ l : Fin h, eVec (b l) (w l)) =
        if b = b₀ then 1 else 0
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun l i => ψCoeff (b₀ l) i * (eVec (b l)) i)]
      have hterm : ∀ l : Fin h,
          ∑ i : Fin (k + 1), ψCoeff (b₀ l) i * eVec (b l) i = if b₀ l = b l then 1 else 0 :=
        fun l => hψ_dual (b₀ l) (b l)
      simp_rw [hterm]
      by_cases hbb : b = b₀
      · subst hbb; simp
      · simp only [hbb, ↓reduceIte]
        have ⟨l₀, hl₀⟩ : ∃ l₀ : Fin h, b₀ l₀ ≠ b l₀ := by
          by_contra hall; push Not at hall
          exact hbb (funext fun l => (hall l).symm)
        exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀])
    have h0 := congrArg Ψb hc
    rw [map_sum, map_zero] at h0
    simp_rw [map_smul, smul_eq_mul, hΨ_eval] at h0
    rw [Finset.sum_eq_single b₀] at h0
    · simpa using h0
    · intro b _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hEh_eq_span : Eh = Submodule.span 𝕂 (Set.range basisVec) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      dsimp only
      rw [hgen_in_span z]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact hbasis_mem b
  have hfinEh : Module.finrank 𝕂 Eh = 2 ^ h := by
    rw [hEh_eq_span, finrank_span_eq_card hbasis_li]
    simp
  -- Step 5: Show tensorOp T₀ restricts to an isometric equivalence uh : Eh ≃ₗᵢ[𝕂] Fh
  let Emid : ℕ → Submodule 𝕂 (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) := fun r =>
    Submodule.span 𝕂 (Set.range fun z : Fin h → 𝕂 × 𝕂 =>
      tensorPowGen (k := k) (fun l =>
        if l.1 < r then oddPlaneGen 𝕂 k (z l) else evenPlaneGen 𝕂 k (z l)))
  have hEmid0 : Emid 0 = Eh := by simp [Emid, Eh]
  have hEmidh : Emid h = Fh := by
    have hlt : ∀ l : Fin h, l.1 < h := fun l => l.2
    simp [Emid, Fh, hlt]
  have hslot_iso : ∀ (r : ℕ) (hr : r < h) (x : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂))), x ∈ Emid r →
      ‖slotOp T₀ ⟨r, hr⟩ x‖ = ‖x‖ ∧ slotOp T₀ ⟨r, hr⟩ x ∈ Emid (r + 1) := by
    intro r hr x hx
    let l : Fin h := ⟨r, hr⟩
    -- All fibers of x ∈ Emid r along slot l belong to E = range (evenPlaneGen 𝕂 k)
    let FibInE : Submodule 𝕂 (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) :=
      { carrier := { y : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) | ∀ w : Fin h → Fin (k + 1),
          (WithLp.toLp p fun i : Fin (k + 1) => y (Function.update w l i)) ∈ E }
        add_mem' := fun {y₁ y₂} hy₁ hy₂ w => by
          have hadd : (WithLp.toLp p fun i => (y₁ + y₂) (Function.update w l i)) =
              (WithLp.toLp p fun i => y₁ (Function.update w l i)) +
              (WithLp.toLp p fun i => y₂ (Function.update w l i)) := by ext i; rfl
          rw [hadd]
          exact E.add_mem (hy₁ w) (hy₂ w)
        zero_mem' := fun w => by
          have : (WithLp.toLp p fun i : Fin (k + 1) => (0 : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂))) (Function.update w l i)) = 0 := by
            ext i; rfl
          rw [this]; exact E.zero_mem
        smul_mem' := fun c y hy w => E.smul_mem c (hy w) }
    have hEmid_sub : Emid r ≤ FibInE := by
      rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩ w
      let f : Fin h → LpSpace 𝕂 p (k + 1) := fun m =>
        if m.1 < r then oddPlaneGen 𝕂 k (z m) else evenPlaneGen 𝕂 k (z m)
      have hfib : (WithLp.toLp p fun i : Fin (k + 1) => tensorPowGen f (Function.update w l i)) =
          (∏ m ∈ Finset.univ.erase l, f m (w m)) • evenPlaneGen 𝕂 k (z l) := by
        ext i
        change (∏ m : Fin h, f m (Function.update w l i m)) =
          (∏ m ∈ Finset.univ.erase l, f m (w m)) * evenPlaneGen 𝕂 k (z l) i
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self, mul_comm]
        have hfl : f l = evenPlaneGen 𝕂 k (z l) := by simp [f, l]
        rw [hfl]
        congr 1
        refine Finset.prod_congr rfl fun m hm => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [hfib]
      exact E.smul_mem _ (LinearMap.mem_range_self _ (z l))
    constructor
    · refine norm_slotOp_eq_of_fibers hk1 T₀ l fun w => ?_
      have hmem : (WithLp.toLp p fun i : Fin (k + 1) => x (Function.update w l i)) ∈ E :=
        hEmid_sub hx w
      rcases hmem with ⟨z, hz⟩
      rw [← hz]
      have h1 := hT₀_ext ⟨evenPlaneGen 𝕂 k z, LinearMap.mem_range_self _ z⟩
      rw [evenPlaneIsometry_apply] at h1
      rw [h1]
      exact norm_oddPlaneGen_eq_norm_evenPlaneGen hk1 z
    · have hmap_le : (Emid r).map (slotOp T₀ l).toLinearMap ≤ Emid (r + 1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨z, rfl⟩
        change slotOp T₀ l (tensorPowGen (k := k) (fun m =>
          if m.1 < r then oddPlaneGen 𝕂 k (z m) else evenPlaneGen 𝕂 k (z m))) ∈ Emid (r + 1)
        rw [slotOp_tensorPowGen]
        have heq_f : Function.update
              (fun m : Fin h => if m.1 < r then oddPlaneGen 𝕂 k (z m) else evenPlaneGen 𝕂 k (z m))
              l (T₀ (if l.1 < r then oddPlaneGen 𝕂 k (z l) else evenPlaneGen 𝕂 k (z l))) =
            fun m : Fin h => if m.1 < r + 1 then oddPlaneGen 𝕂 k (z m) else evenPlaneGen 𝕂 k (z m) := by
          funext m
          by_cases hm : m = l
          · subst hm
            simp only [Function.update_self, l, lt_self_iff_false, ↓reduceIte, lt_add_iff_pos_right,
              zero_lt_one]
            have h1 := hT₀_ext ⟨evenPlaneGen 𝕂 k (z ⟨r, hr⟩), LinearMap.mem_range_self _ _⟩
            rwa [evenPlaneIsometry_apply] at h1
          · have hne : m.1 ≠ r := fun h => hm (Fin.ext h)
            rw [Function.update_of_ne hm]
            by_cases hlt : m.1 < r
            · have hlt' : m.1 < r + 1 := by omega
              simp [hlt, hlt']
            · have hlt' : ¬ m.1 < r + 1 := by omega
              simp [hlt, hlt']
        rw [heq_f]
        exact Submodule.subset_span ⟨z, rfl⟩
      exact hmap_le (Submodule.mem_map_of_mem hx)
  have hpart_iso : ∀ (r : ℕ) (hr : r ≤ h) (x : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂))), x ∈ Eh →
      ‖tensorOpPartial T₀ r hr x‖ = ‖x‖ ∧ tensorOpPartial T₀ r hr x ∈ Emid r := by
    intro r
    induction r with
    | zero =>
        intro _ x hx
        exact ⟨rfl, hEmid0.symm ▸ hx⟩
    | succ r ih =>
        intro hr x hx
        obtain ⟨hnorm_r, hmem_r⟩ := ih (by omega) x hx
        obtain ⟨hnorm_s, hmem_s⟩ := hslot_iso r (by omega) (tensorOpPartial T₀ r (by omega) x) hmem_r
        exact ⟨hnorm_s.trans hnorm_r, hmem_s⟩
  have hT₀h_iso : ∀ x : Eh, ‖tensorOp T₀ (x : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)))‖ = ‖(x : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)))‖ := fun x =>
    (hpart_iso h le_rfl x.1 x.2).1
  have hT₀h_mem : ∀ x : Eh, tensorOp T₀ (x : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂))) ∈ Fh := fun x =>
    hEmidh ▸ (hpart_iso h le_rfl x.1 x.2).2
  have hT₀h_gen : ∀ z : Fin h → 𝕂 × 𝕂,
      tensorOp T₀ (tensorPowGen (k := k) (fun l => evenPlaneGen 𝕂 k (z l))) =
        tensorPowGen (k := k) (fun l => oddPlaneGen 𝕂 k (z l)) := by
    intro z
    rw [tensorOp_tensorPowGen]
    congr 1; funext l
    have h1 := hT₀_ext ⟨evenPlaneGen 𝕂 k (z l), LinearMap.mem_range_self _ (z l)⟩
    rwa [evenPlaneIsometry_apply] at h1
  let uh_lin : Eh →ₗ[𝕂] Fh :=
    { toFun := fun x => ⟨tensorOp T₀ x.1, hT₀h_mem x⟩
      map_add' := fun x y => Subtype.ext (map_add (tensorOp T₀) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (tensorOp T₀) c x.1) }
  have huh_inj : Function.Injective uh_lin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ‖tensorOp T₀ (x : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)))‖ = 0 := by change ‖(uh_lin x).1‖ = 0; rw [hx]; simp
    rw [hT₀h_iso x, norm_eq_zero] at h0
    exact Subtype.ext h0
  have huh_surj : Function.Surjective uh_lin := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro ⟨y, hy⟩ _
    have hmap : Fh ≤ Eh.map (tensorOp T₀).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      refine ⟨tensorPowGen (k := k) (fun l => evenPlaneGen 𝕂 k (z l)),
        Submodule.subset_span ⟨z, rfl⟩, hT₀h_gen z⟩
    rcases hmap hy with ⟨x, hxE, hxy⟩
    exact ⟨⟨x, hxE⟩, Subtype.ext hxy⟩
  let uh : Eh ≃ₗᵢ[𝕂] Fh :=
    { LinearEquiv.ofBijective uh_lin ⟨huh_inj, huh_surj⟩ with
      norm_map' := fun x => hT₀h_iso x }
  -- Step 6: Prove minLinearExtensionNorm 𝕂 (Fh.subtype.comp uh.toLinearMap) = lam ^ h
  refine ⟨Eh, Fh, uh, hfinEh, ?_, ?_⟩
  · intro z
    exact ⟨Submodule.subset_span ⟨z, rfl⟩, hT₀h_gen z⟩
  · refine le_antisymm ?_ ?_
    · -- Upper bound: tensorOp T₀ extends uh and has norm ≤ lam ^ h
      have hle1 : minLinearExtensionNorm 𝕂 (Fh.subtype.comp uh.toLinearMap) ≤ ‖tensorOp (h := h) T₀‖ :=
        minLinearExtensionNorm_le (tensorOp T₀) (fun x => rfl)
      exact hle1.trans (norm_tensorOp_le hk1 T₀)
    · -- Lower bound via tensorized functional Λh
      have hne_ext : ∃ T : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) →L[𝕂] (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)),
          ∀ x : Eh, T (x : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂))) = (Fh.subtype.comp uh.toLinearMap) x :=
        ⟨tensorOp T₀, fun _ => rfl⟩
      refine le_minLinearExtensionNorm hne_ext fun S hS => ?_
      let stdH (β : Fin h → Fin (k + 1)) : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) := WithLp.toLp p (Pi.single β (1 : 𝕂))
      let Λh (Op : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) →L[𝕂] (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂))) : 𝕂 :=
        ∑ α : Fin h → Fin (k + 1), ∑ β : Fin h → Fin (k + 1),
          (∏ l : Fin h, M (α l) (β l)) * (Op (stdH β)) α
      have htensor_std : ∀ (f : Fin h → LpSpace 𝕂 p (k + 1)),
          tensorPowGen f = ∑ β : Fin h → Fin (k + 1), (∏ l : Fin h, f l (β l)) • stdH β := by
        intro f
        ext w
        rw [piLp_sum_apply', Finset.sum_eq_single w]
        · simp [tensorPowGen, stdH]
        · intro β _ hne
          change (∏ l : Fin h, f l (β l)) *
            Pi.single (M := fun _ : Fin h → Fin (k + 1) => 𝕂) β (1 : 𝕂) w = 0
          rw [Pi.single_eq_of_ne hne.symm, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      -- (a) By Rep 1, Λh S depends only on S|_{Eh}, so Λh S = Λh (tensorOp T₀)
      have hΛh_rep1 : ∀ Op : (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)) →L[𝕂] (PiLp p (fun _ : Fin h → Fin (k + 1) => 𝕂)),
          Λh Op = ∑ b : Fin h → Bool, ∑ α : Fin h → Fin (k + 1),
            (∏ l : Fin h, fDual (b l) (eStd (α l))) * (Op (basisVec b)) α := by
        intro Op
        dsimp only [Λh]
        simp_rw [hM_rep1, Fintype.prod_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hstep1 : ∀ α : Fin h → Fin (k + 1),
            ∑ β : Fin h → Fin (k + 1), ∑ b : Fin h → Bool,
              (∏ l : Fin h, fDual (b l) (eStd (α l)) * eVec (b l) (β l)) * Op (stdH β) α =
            ∑ b : Fin h → Bool, (∏ l : Fin h, fDual (b l) (eStd (α l))) *
              (Op (basisVec b)) α := by
          intro α
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hbasis_eq : basisVec b =
              ∑ β : Fin h → Fin (k + 1), (∏ l : Fin h, eVec (b l) (β l)) • stdH β :=
            htensor_std (fun l => eVec (b l))
          conv_rhs => rw [hbasis_eq, map_sum, piLp_sum_apply']
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [map_smul, PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
          ring
        rw [Finset.sum_comm]
        simp_rw [hstep1]
        rw [Finset.sum_comm]
      have hΛh_eq_T₀ : Λh S = Λh (tensorOp T₀) := by
        rw [hΛh_rep1 S, hΛh_rep1 (tensorOp T₀)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun α _ => ?_
        have hSb : S (basisVec b) = tensorOp T₀ (basisVec b) := hS ⟨basisVec b, hbasis_mem b⟩
        rw [hSb]
      -- (b) Value Λh (tensorOp T₀) = lam ^ h
      have hΛh_T₀_val : Λh (tensorOp T₀) = (lam : 𝕂) ^ h := by
        dsimp only [Λh]
        have hstd_tp : ∀ β : Fin h → Fin (k + 1),
            stdH β = tensorPowGen (k := k) (fun l => eStd (β l)) := by
          intro β
          ext w
          change Pi.single (M := fun _ : Fin h → Fin (k + 1) => 𝕂) β (1 : 𝕂) w =
            ∏ l : Fin h, Pi.single (M := fun _ : Fin (k + 1) => 𝕂) (β l) (1 : 𝕂) (w l)
          by_cases hw : w = β
          · subst hw; simp
          · rw [Pi.single_eq_of_ne hw]
            have ⟨l₀, hl₀⟩ : ∃ l₀ : Fin h, w l₀ ≠ β l₀ := by
              by_contra hall; push Not at hall; exact hw (funext hall)
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ l₀) (Pi.single_eq_of_ne hl₀ _)
        have hT₀_entry : ∀ α β : Fin h → Fin (k + 1),
            (tensorOp T₀ (stdH β)) α = ∏ l : Fin h, (T₀ (eStd (β l))) (α l) := by
          intro α β
          rw [hstd_tp β, tensorOp_tensorPowGen]; rfl
        simp_rw [hT₀_entry, ← Finset.prod_mul_distrib]
        rw [← Fintype.sum_prod_type']
        have hpair : ∑ p_ab : (Fin h → Fin (k + 1)) × (Fin h → Fin (k + 1)),
              ∏ l : Fin h, M (p_ab.1 l) (p_ab.2 l) * (T₀ (eStd (p_ab.2 l))) (p_ab.1 l) =
            ∏ l : Fin h, ∑ ij : Fin (k + 1) × Fin (k + 1), M ij.1 ij.2 * (T₀ (eStd ij.2)) ij.1 := by
          rw [Fintype.prod_sum]
          exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ fun _ => rfl
        rw [hpair]
        have hone : ∑ ij : Fin (k + 1) × Fin (k + 1), M ij.1 ij.2 * (T₀ (eStd ij.2)) ij.1 = (lam : 𝕂) := by
          rw [Fintype.sum_prod_type, ← hΛ_matrix T₀, hΛ_T₀]
        simp_rw [hone, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      -- (c) By Rep 2, ‖Λh S‖ ≤ ‖S‖
      have hΛh_rep2 : Λh S = ∑ τ : Fin h → Fin mRep,
          ((∏ l : Fin h, w (τ l) : ℝ) : 𝕂) *
            ∑ α : Fin h → Fin (k + 1),
              (∏ l : Fin h, gRep (τ l) (eStd (α l))) *
                (S (tensorPowGen (k := k) (fun l => zRep (τ l)))) α := by
        dsimp only [Λh]
        simp_rw [hM_rep2, Fintype.prod_sum, Finset.sum_mul]
        have hinner : ∀ α : Fin h → Fin (k + 1),
            ∑ β : Fin h → Fin (k + 1), ∑ τ : Fin h → Fin mRep,
              (∏ l : Fin h, ((w (τ l) : ℝ) : 𝕂) * gRep (τ l) (eStd (α l)) * zRep (τ l) (β l)) *
                S (stdH β) α =
            ∑ τ : Fin h → Fin mRep, ((∏ l : Fin h, w (τ l) : ℝ) : 𝕂) *
              (∏ l : Fin h, gRep (τ l) (eStd (α l))) *
              (S (tensorPowGen (k := k) (fun l => zRep (τ l)))) α := by
          intro α
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [htensor_std (fun l => zRep (τ l)), map_sum, piLp_sum_apply', Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [map_smul, PiLp.smul_apply, smul_eq_mul]
          simp only [Finset.prod_mul_distrib, map_prod]
          ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      have hnorm_Λh : ‖Λh S‖ ≤ ‖S‖ := by
        rw [hΛh_rep2]
        calc ‖∑ τ : Fin h → Fin mRep,
                ((∏ l : Fin h, w (τ l) : ℝ) : 𝕂) *
                  ∑ α : Fin h → Fin (k + 1),
                    (∏ l : Fin h, gRep (τ l) (eStd (α l))) *
                      (S (tensorPowGen (k := k) (fun l => zRep (τ l)))) α‖
            ≤ ∑ τ : Fin h → Fin mRep,
                ‖((∏ l : Fin h, w (τ l) : ℝ) : 𝕂) *
                  ∑ α : Fin h → Fin (k + 1),
                    (∏ l : Fin h, gRep (τ l) (eStd (α l))) *
                      (S (tensorPowGen (k := k) (fun l => zRep (τ l)))) α‖ := norm_sum_le _ _
          _ ≤ ∑ τ : Fin h → Fin mRep, (∏ l : Fin h, w (τ l)) * ‖S‖ := by
              refine Finset.sum_le_sum fun τ _ => ?_
              have hw_prod_nn : 0 ≤ ∏ l : Fin h, w (τ l) :=
                Finset.prod_nonneg fun l _ => hw_nn (τ l)
              rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hw_prod_nn]
              refine mul_le_mul_of_nonneg_left ?_ hw_prod_nn
              have h1 := norm_tensorDual_le hk1 h (fun l => gRep (τ l))
                (S (tensorPowGen (k := k) (fun l => zRep (τ l))))
              have hg_prod : ∏ l : Fin h, ‖gRep (τ l)‖ ≤ 1 :=
                finset_prod_le_one_of_bounds (fun l _ => norm_nonneg _) (fun l _ => hgRep (τ l))
              have hz_prod : ‖tensorPowGen (k := k) (fun l => zRep (τ l))‖ ≤ 1 := by
                rw [norm_tensorPowGen hk1]
                exact finset_prod_le_one_of_bounds (fun l _ => norm_nonneg _) (fun l _ => hzRep (τ l))
              calc ‖∑ α : Fin h → Fin (k + 1),
                      (∏ l : Fin h, gRep (τ l) (eStd (α l))) *
                        (S (tensorPowGen (k := k) (fun l => zRep (τ l)))) α‖
                  ≤ (∏ l : Fin h, ‖gRep (τ l)‖) *
                      ‖S (tensorPowGen (k := k) (fun l => zRep (τ l)))‖ := h1
                _ ≤ 1 * (‖S‖ * ‖tensorPowGen (k := k) (fun l => zRep (τ l))‖) :=
                    mul_le_mul hg_prod (S.le_opNorm _) (norm_nonneg _) zero_le_one
                _ ≤ 1 * (‖S‖ * 1) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hz_prod (norm_nonneg S)) zero_le_one
                _ = ‖S‖ := by ring
          _ = (∑ τ : Fin h → Fin mRep, ∏ l : Fin h, w (τ l)) * ‖S‖ := (Finset.sum_mul _ _ _).symm
          _ = (∏ _l : Fin h, ∑ a : Fin mRep, w a) * ‖S‖ := by rw [Fintype.prod_sum]
          _ = ‖S‖ := by simp [hw_sum]
      have hlam_norm : ‖Λh S‖ = lam ^ h := by
        rw [hΛh_eq_T₀, hΛh_T₀_val, norm_pow, RCLike.norm_ofReal, abs_of_pos hlam_pos]
      linarith

end ExactTensorMultiplicativity

section CompleteClassification

/-- **Complete exponent classification for `1 ≤ p ≤ ∞`**:
`HasUniformAutomorphismExtension 𝕂 p ↔ ¬ ∃ k ≥ 2, p = 2k`. -/
public theorem uniformAutomorphismExtension_iff_proof :
    Claim.uniformAutomorphismExtension_iff := by
  intro 𝕂 _ p hp
  constructor
  · rintro ⟨C, hC⟩ ⟨k, hk, rfl⟩
    obtain ⟨u, lam, _, hlam_gt1, _, hpow⟩ :=
      evenExponent_tensorPower_exact_extension_norm_proof 𝕂 k hk
    -- Choose h : ℕ such that C < lam ^ h
    have hd_pos : 0 < lam - 1 := by linarith
    let h : ℕ := Nat.ceil (max C 0 / (lam - 1)) + 1
    have hlt : C < lam ^ h := by
      have hbern : 1 + (h : ℝ) * (lam - 1) ≤ (1 + (lam - 1)) ^ h := by
        simpa [mul_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ lam - 1) h
      have h1 : max C 0 / (lam - 1) < (h : ℝ) := by
        have := Nat.le_ceil (max C 0 / (lam - 1))
        dsimp only [h]; push_cast; linarith
      have h2 : max C 0 < (h : ℝ) * (lam - 1) := (div_lt_iff₀ hd_pos).mp h1
      have h3 : 1 + (lam - 1) = lam := by ring
      rw [h3] at hbern
      linarith [le_max_left C 0]
    obtain ⟨Eh, Fh, uh, _, _, hmin_eq⟩ := hpow h
    -- Transport Eh, Fh, uh to LpSpace 𝕂 (2k) ((k + 1) ^ h) via Fintype.equivFin
    let q : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
    let N : ℕ := (k + 1) ^ h
    have hcard : Fintype.card (Fin h → Fin (k + 1)) = N := by simp [N]
    let idxEquiv : (Fin h → Fin (k + 1)) ≃ Fin N :=
      (Fintype.equivFin (Fin h → Fin (k + 1))).trans (finCongr hcard)
    let e : PiLp q (fun _ : Fin h → Fin (k + 1) => 𝕂) ≃ₗᵢ[𝕂] LpSpace 𝕂 q N :=
      { toFun := fun x => WithLp.toLp q fun j => x (idxEquiv.symm j)
        invFun := fun y => WithLp.toLp q fun w => y (idxEquiv w)
        left_inv := fun x => by ext w; simp
        right_inv := fun y => by ext j; simp
        map_add' := fun x y => by ext j; rfl
        map_smul' := fun c x => by ext j; rfl
        norm_map' := fun x => by
          refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : 2 * k ≠ 0)).mp ?_
          change ‖WithLp.toLp q fun j => x (idxEquiv.symm j)‖ ^ (2 * k) = ‖x‖ ^ (2 * k)
          rw [norm_pow_two_mul_pi (by omega : 1 ≤ k), norm_pow_two_mul_pi (by omega : 1 ≤ k)]
          exact Fintype.sum_equiv idxEquiv.symm _ _ fun j => rfl }
    let Eh' : Submodule 𝕂 (LpSpace 𝕂 q N) := Eh.map e.toLinearEquiv.toLinearMap
    let Fh' : Submodule 𝕂 (LpSpace 𝕂 q N) := Fh.map e.toLinearEquiv.toLinearMap
    let eE : Eh ≃ₗᵢ[𝕂] Eh' :=
      { e.toLinearEquiv.submoduleMap Eh with
        norm_map' := fun x => e.norm_map x.1 }
    let eF : Fh ≃ₗᵢ[𝕂] Fh' :=
      { e.toLinearEquiv.submoduleMap Fh with
        norm_map' := fun x => e.norm_map x.1 }
    let uh' : Eh' ≃ₗᵢ[𝕂] Fh' := (eE.symm.trans uh).trans eF
    obtain ⟨T, hText, hTnorm⟩ := hC N Eh' Fh' uh'
    -- Conjugate T back to a continuous linear extension S of uh
    let S : PiLp q (fun _ : Fin h → Fin (k + 1) => 𝕂) →L[𝕂]
        PiLp q (fun _ : Fin h → Fin (k + 1) => 𝕂) :=
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.toContinuousLinearMap.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
    have hSext : ∀ x : Eh, S (x : PiLp q (fun _ : Fin h → Fin (k + 1) => 𝕂)) =
        (Fh.subtype.comp uh.toLinearMap) x := by
      intro x
      change e.symm (T (e x.1)) = (uh x).1
      have h1 : e x.1 = (eE x : LpSpace 𝕂 q N) := rfl
      rw [h1, hText (eE x)]
      have h2 : (uh' (eE x) : LpSpace 𝕂 q N) = e (uh x).1 := by
        simp only [uh', LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]; rfl
      rw [h2, LinearIsometryEquiv.symm_apply_apply]
    have hSnorm : ‖S‖ ≤ C := by
      have he1 : ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [e.norm_map]
      have he2 : ‖e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [e.symm.norm_map]
      calc ‖S‖
          ≤ ‖e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ *
              ‖T.toContinuousLinearMap.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖T.toContinuousLinearMap‖ * ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖) :=
            mul_le_mul he2 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (C * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (le_trans (le_max_left _ _) hTnorm) he1 (norm_nonneg _)
                (le_trans (norm_nonneg _) (le_trans (le_max_left _ _) hTnorm)))
              zero_le_one
        _ = C := by ring
    have hmin_le : lam ^ h ≤ ‖S‖ := by
      rw [← hmin_eq]
      exact minLinearExtensionNorm_le S hSext
    linarith
  · intro hnot_even
    by_cases hptop : p = ∞
    · subst hptop
      exact ⟨3, fun n => lpSpace_inf_subspace_isometry_extension_proof 𝕂 n⟩
    · refine ⟨(18 : ℝ) ^ (lpExponentGap p), fun n => ?_⟩
      exact lpSpace_subspace_isometry_extension_nonEven_proof 𝕂 p hptop
        (fun k hk heq => hnot_even ⟨k, hk, heq⟩) n

end CompleteClassification

end TruthMines.Results.FiniteDimensionalRotationStability
