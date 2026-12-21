module

public import TruthMines.BoundedDepthSymmetricIPS.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Explicit `O(log n)`-Depth, Polynomial-Size Symmetric `IPS_LIN` Upper Bound

Constructs an explicit `(Sym_n × Sym_n)`-symmetric `y`-linear Ideal Proof System (`sym-IPS_LIN`)
refutation `bijTraceCircuit r` of `bijTraceAxiom r` (`n = 2^{r + 1}`) over `ℚ` of depth at most
`12 r + 32` (`O(log n)`) and gate size at most `64 (r + 2) n^6` (`O(n^6 log n)`), proving
`bijTrace_log_depth_sym_ips_lin_upper_bound`.

## Mathematical Structure
1. **Row-sum and row-orthogonality propagation (`O(log n)` depth):**
   Along `r` matrix-squaring steps from `U V` to `M = (U V)^{2^r}`, we propagate `y`-linear
   certificates for all row-sum residuals `r_M(i) = (∑_l M_{i, l}) - 1` and row-orthogonality
   residuals `o_M(i, l₁ ≠ l₂) = M_{i, l₁} M_{i, l₂}`, yielding `y`-linear certificates for
   diagonal Booleanity `b_M(i, i) = d_i^2 - d_i` (`d_i := M_{i, i}`).
2. **Constant-depth `Sym_n`-symmetric falling-factorial extraction:**
   Using Chu–Vandermonde for falling factorials, univariate Lagrange coefficient extraction at
   `z ∈ {0, …, n(n + 1)}`, and formal `[0, 1]`-quadrature of the symmetric product-difference
   derivative, we express `∏_{t = 0}^n (S - t)` (`S = ∑_i d_i`) as a constant-depth
   `Sym_n`-invariant `y`-linear combination of `b_M(i, i)`.
3. **Telescoping division by `S + 1 = f_{.trace}`:**
   Subtracting `Q_n(S) · y_{.trace}` where `(S + 1) Q_n(S) = ∏_{t = 0}^n (S - t) - (-1)^{n + 1} (n + 1)!`
   and normalizing by `(-1)^{n + 1} (n + 1)! = -(n + 1)!` yields `1`.
-/

@[expose] public section

namespace TruthMines.BoundedDepthSymmetricIPS

open TruthMines.CFILinearSymmetricIPS

/-! ## 1. Matrix row-sum, row-orthogonality, and diagonal Booleanity identities -/

/-- Row-sum residual `(∑_j A_{i, j}) - 1` of an `n × n` matrix `A`. -/
def rowSumRes {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (i : Fin n) : R :=
  (∑ j : Fin n, A i j) - 1

/-- Row-orthogonality residual `A_{i, p.1} · A_{i, p.2}` (`p.1 ≠ p.2`) of an `n × n` matrix `A`. -/
def rowOrthRes {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) (p : DistinctFinPair n) : R :=
  A i p.1.1 * A i p.1.2

lemma rowSumRes_mul {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    rowSumRes (A * B) i = rowSumRes A i + ∑ j : Fin n, A i j * rowSumRes B j := by
  simp only [rowSumRes, Matrix.mul_apply, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hmul : ∀ j : Fin n, (∑ l : Fin n, A i j * B j l) = A i j * ∑ l : Fin n, B j l :=
    fun j => (Finset.mul_sum Finset.univ (fun l => B j l) (A i j)).symm
  simp_rw [hmul]
  ring

lemma rowOrthRes_mul {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) (i : Fin n) (p : DistinctFinPair n) :
    rowOrthRes (A * B) i p =
      (∑ j : Fin n, (A i j) ^ 2 * rowOrthRes B j p) +
      (∑ q : DistinctFinPair n, rowOrthRes A i q * B q.1.1 p.1.1 * B q.1.2 p.1.2) := by
  classical
  simp only [rowOrthRes, Matrix.mul_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Partition `(j₁, j₂) : Fin n × Fin n` into diagonal `j₁ = j₂` and off-diagonal `j₁ ≠ j₂`.
  have hprod :
      (∑ j₁ : Fin n, ∑ j₂ : Fin n, (A i j₁ * B j₁ p.1.1) * (A i j₂ * B j₂ p.1.2)) =
        ∑ pair : Fin n × Fin n,
          (A i pair.1 * B pair.1 p.1.1) * (A i pair.2 * B pair.2 p.1.2) := by
    rw [← Fintype.sum_prod_type']
  rw [hprod]
  let f : Fin n × Fin n → R :=
    fun pair => (A i pair.1 * B pair.1 p.1.1) * (A i pair.2 * B pair.2 p.1.2)
  change (∑ pair : Fin n × Fin n, f pair) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun pair : Fin n × Fin n => pair.1 = pair.2) f]
  congr 1
  · refine Finset.sum_bij (fun pair _ => pair.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hEq
      have ha' : a.1 = a.2 := (Finset.mem_filter.mp ha).2
      have hb' : b.1 = b.2 := (Finset.mem_filter.mp hb).2
      exact Prod.ext hEq (ha'.symm.trans (hEq.trans hb'))
    · intro j _
      exact ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro pair hp_eq
      have hEq : pair.1 = pair.2 := (Finset.mem_filter.mp hp_eq).2
      dsimp only [f]
      rw [← hEq]
      ring
  · refine Finset.sum_bij
      (fun pair hp_ne => (⟨pair, (Finset.mem_filter.mp hp_ne).2⟩ : DistinctFinPair n))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hEq; exact congrArg Subtype.val hEq
    · intro q _
      exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Subtype.ext rfl⟩
    · intro pair _
      dsimp only [f]
      ring

lemma boolDiagRes_eq {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (M i i) ^ 2 - M i i =
      M i i * rowSumRes M i - ∑ j ∈ Finset.univ.erase i, M i i * M i j := by
  simp only [rowSumRes, mul_sub, mul_one, Finset.mul_sum]
  rw [← Finset.add_sum_erase Finset.univ (fun j => M i i * M i j) (Finset.mem_univ i)]
  ring

/-! ## 2. Univariate Lagrange interpolation and symmetric `[0, 1]`-quadrature over `ℚ`-algebras -/

/-- Lagrange basis polynomial `L_s(X) = ∏_{t ≠ s} ((s - t)⁻¹ · (X - t)) ∈ ℚ[X]` on `{0, …, N - 1}`. -/
noncomputable def lagrangeBasis (N : ℕ) (s : Fin N) : Polynomial ℚ :=
  ∏ t ∈ Finset.univ.erase s,
    Polynomial.C (((s.1 : ℚ) - (t.1 : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (t.1 : ℚ))

lemma lagrangeBasis_natDegree_lt {N : ℕ} (s : Fin N) :
    (lagrangeBasis N s).natDegree < if N = 0 then 1 else N := by
  by_cases hN : N = 0
  · exact Fin.elim0 (hN ▸ s)
  · simp only [hN, ↓reduceIte]
    have hdeg_le :
        (lagrangeBasis N s).natDegree ≤
          ∑ _t ∈ Finset.univ.erase s, 1 := by
      dsimp only [lagrangeBasis]
      refine le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum fun t _ => ?_)
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      have hX : (Polynomial.X - Polynomial.C (t.1 : ℚ)).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        simp
      exact hX
    have hcard : (∑ _t ∈ Finset.univ.erase s, 1) = N - 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    omega

lemma eval_lagrangeBasis {N : ℕ} (s u : Fin N) :
    Polynomial.eval (u.1 : ℚ) (lagrangeBasis N s) = if u = s then 1 else 0 := by
  dsimp only [lagrangeBasis]
  rw [Polynomial.eval_prod]
  by_cases hus : u = s
  · subst u
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun t ht => ?_
    have hne : (s.1 : ℚ) - (t.1 : ℚ) ≠ 0 := by
      have hne_nat : s.1 ≠ t.1 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h).symm
      exact sub_ne_zero.mpr (Nat.cast_injective.ne hne_nat)
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      inv_mul_cancel₀ hne]
  · simp only [hus, ↓reduceIte]
    have hu_mem : u ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hus, Finset.mem_univ u⟩
    refine Finset.prod_eq_zero hu_mem ?_
    simp

/-- Over `ℚ[X]`, every monomial `X^m` (`m < N`) equals `∑_{s : Fin N} s^m · L_s(X)`. -/
lemma monomial_eq_sum_lagrangeBasis {N m : ℕ} (hm : m < N) :
    (Polynomial.X : Polynomial ℚ) ^ m =
      ∑ s : Fin N, Polynomial.C ((s.1 : ℚ) ^ m) * lagrangeBasis N s := by
  have hN0 : N ≠ 0 := by omega
  let diff : Polynomial ℚ :=
    (Polynomial.X : Polynomial ℚ) ^ m -
      ∑ s : Fin N, Polynomial.C ((s.1 : ℚ) ^ m) * lagrangeBasis N s
  suffices hzero : diff = 0 by exact sub_eq_zero.mp hzero
  by_contra hne
  have hdeg : diff.natDegree < N := by
    dsimp only [diff]
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
    · simpa using hm
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun s _ => ?_⟩
      refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
      have hL := lagrangeBasis_natDegree_lt s
      simpa [hN0] using hL
  let pts : Finset ℚ := Finset.univ.image (fun u : Fin N => (u.1 : ℚ))
  have hpts_card : pts.card = N := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Nat.cast_injective h)),
        Finset.card_univ, Fintype.card_fin]
  have hroots : pts.val ≤ diff.roots := by
    rw [Multiset.le_iff_count]
    intro q
    by_cases hq : q ∈ pts
    · have hqv : q ∈ pts.val := hq
      rw [Multiset.count_eq_one_of_mem pts.nodup hqv]
      rcases Finset.mem_image.mp hq with ⟨u, _, rfl⟩
      have hev : Polynomial.eval (u.1 : ℚ) diff = 0 := by
        dsimp only [diff]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_finsetSum]
        have hterm : ∀ s : Fin N,
            Polynomial.eval (u.1 : ℚ) (Polynomial.C ((s.1 : ℚ) ^ m) * lagrangeBasis N s) =
              if u = s then (u.1 : ℚ) ^ m else 0 := by
          intro s
          rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lagrangeBasis]
          by_cases hus : u = s
          · subst u; simp
          · simp [hus]
        simp_rw [hterm]
        simp
      have hmem_root : (u.1 : ℚ) ∈ diff.roots :=
        (Polynomial.mem_roots hne).mpr hev
      exact Multiset.one_le_count_iff_mem.mpr hmem_root
    · have hqv : q ∉ pts.val := hq
      rw [Multiset.count_eq_zero_of_notMem hqv]
      exact Nat.zero_le _
  have hcard_le : pts.card ≤ diff.roots.card := Multiset.card_le_card hroots
  have hroots_le : diff.roots.card ≤ diff.natDegree := Polynomial.card_roots' diff
  omega

/-- **Lagrange interpolation over an arbitrary commutative `ℚ`-algebra `R`:**
Every polynomial `P ∈ R[X]` whose coefficients vanish in degrees `≥ N` satisfies
`P = ∑_{s : Fin N} C(P.eval s) · (lagrangeBasis N s).map (algebraMap ℚ R)`. -/
lemma poly_eq_sum_lagrangeBasis_algebra {R : Type*} [CommRing R] [Algebra ℚ R]
    {N : ℕ} (P : Polynomial R) (hdeg : ∀ k ≥ N, P.coeff k = 0) :
    P = ∑ s : Fin N,
      Polynomial.C (P.eval (algebraMap ℚ R (s.1 : ℚ))) *
        (lagrangeBasis N s).map (algebraMap ℚ R) := by
  have hP_sum : P = ∑ m ∈ Finset.range N, Polynomial.C (P.coeff m) * Polynomial.X ^ m := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ m : ℕ,
        (Polynomial.C (P.coeff m) * (Polynomial.X : Polynomial R) ^ m).coeff k =
          if k = m then P.coeff k else 0 := by
      intro m
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm]
    simp_rw [hterm]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [Ne.symm hmk]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [hdeg k (Nat.le_of_not_lt hk)]
      symm
      refine Finset.sum_eq_zero fun m hm => ?_
      have hkm : k ≠ m := by have := Finset.mem_range.mp hm; omega
      simp [hkm]
  have heval_s : ∀ s : Fin N,
      P.eval (algebraMap ℚ R (s.1 : ℚ)) =
        ∑ m ∈ Finset.range N, P.coeff m * algebraMap ℚ R ((s.1 : ℚ) ^ m) := by
    intro s
    conv_lhs => rw [hP_sum]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_pow]
  conv_lhs => rw [hP_sum]
  have hXm : ∀ m ∈ Finset.range N,
      (Polynomial.X : Polynomial R) ^ m =
        ∑ s : Fin N,
          Polynomial.C (algebraMap ℚ R ((s.1 : ℚ) ^ m)) *
            (lagrangeBasis N s).map (algebraMap ℚ R) := by
    intro m hm
    have hQ := congrArg (Polynomial.map (algebraMap ℚ R))
      (monomial_eq_sum_lagrangeBasis (Finset.mem_range.mp hm))
    simpa [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X] using hQ
  calc (∑ m ∈ Finset.range N, Polynomial.C (P.coeff m) * (Polynomial.X : Polynomial R) ^ m)
      = ∑ m ∈ Finset.range N,
          Polynomial.C (P.coeff m) *
            ∑ s : Fin N,
              Polynomial.C (algebraMap ℚ R ((s.1 : ℚ) ^ m)) *
                (lagrangeBasis N s).map (algebraMap ℚ R) :=
        Finset.sum_congr rfl fun m hm => by rw [hXm m hm]
    _ = ∑ m ∈ Finset.range N, ∑ s : Fin N,
          Polynomial.C (P.coeff m * algebraMap ℚ R ((s.1 : ℚ) ^ m)) *
            (lagrangeBasis N s).map (algebraMap ℚ R) :=
        Finset.sum_congr rfl fun m _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_assoc, ← Polynomial.C_mul]
    _ = ∑ s : Fin N,
          Polynomial.C (P.eval (algebraMap ℚ R (s.1 : ℚ))) *
            (lagrangeBasis N s).map (algebraMap ℚ R) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [heval_s s, map_sum, Finset.sum_mul]

/-- Rational Lagrange weight extracting `[z^{n + 1}] F(z)` from evaluations at
`z ∈ {0, …, n(n + 1)}`. -/
noncomputable def lamWeight (n : ℕ) (l : Fin (n * (n + 1) + 1)) : ℚ :=
  (lagrangeBasis (n * (n + 1) + 1) l).coeff (n + 1)

lemma coeff_eq_sum_lamWeight {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (F : Polynomial R) (hdeg : ∀ k ≥ n * (n + 1) + 1, F.coeff k = 0) :
    F.coeff (n + 1) =
      ∑ l : Fin (n * (n + 1) + 1),
        algebraMap ℚ R (lamWeight n l) * F.eval (algebraMap ℚ R (l.1 : ℚ)) := by
  conv_lhs => rw [poly_eq_sum_lagrangeBasis_algebra F hdeg]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
  rfl

/-- Rational quadrature weight `∫_0^1 L_s(w) dw` for `s ∈ Fin n`. -/
noncomputable def muWeight (n : ℕ) (s : Fin n) : ℚ :=
  ∑ m ∈ Finset.range n, (lagrangeBasis n s).coeff m * ((m + 1 : ℚ)⁻¹)

/-- **Symmetric product-difference formula over any commutative `ℚ`-algebra `R`:**
`(∏ i : Fin n, u i) - (∏ i : Fin n, v i)` equals the `Sym_n`-invariant sum over `i` and
quadrature nodes `s ∈ Fin n` of `(u i - v i) · μ_s · ∏_{j ≠ i} ((1 - s) v_j + s u_j)`. -/
lemma prod_sub_prod_eq_sym_quadrature {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u v : Fin n → R) :
    (∏ i : Fin n, u i) - (∏ i : Fin n, v i) =
      ∑ i : Fin n, (u i - v i) *
        ∑ s : Fin n, algebraMap ℚ R (muWeight n s) *
          ∏ j ∈ Finset.univ.erase i,
            (algebraMap ℚ R (1 - (s.1 : ℚ)) * v j + algebraMap ℚ R (s.1 : ℚ) * u j) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  let h : Polynomial R :=
    ∏ i : Fin n, (Polynomial.C (v i) + Polynomial.X * Polynomial.C (u i - v i))
  have hh_deg : h.natDegree ≤ n := by
    dsimp only [h]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (Polynomial.C (v i) + Polynomial.X * Polynomial.C (u i - v i)).natDegree ≤ 1 := by
      intro i _
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      rw [mul_comm]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
    calc (∑ i : Fin n, (Polynomial.C (v i) + Polynomial.X * Polynomial.C (u i - v i)).natDegree)
        ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (s := Finset.univ)
            (f := fun i : Fin n =>
              (Polynomial.C (v i) + Polynomial.X * Polynomial.C (u i - v i)).natDegree)
            (g := fun _ => 1) h1
      _ = n := by simp
  have hh1 : h.eval 1 = ∏ i : Fin n, u i := by
    dsimp only [h]
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hh0 : h.eval 0 = ∏ i : Fin n, v i := by
    dsimp only [h]
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  -- `h.eval 1 - h.eval 0 = ∑_{m = 0}^{n - 1} (derivative h).coeff m * (m + 1)⁻¹`.
  have hFTC :
      h.eval 1 - h.eval 0 =
        ∑ m ∈ Finset.range n,
          (Polynomial.derivative h).coeff m * algebraMap ℚ R ((m + 1 : ℚ)⁻¹) := by
    have hsum1 : h.eval 1 = ∑ k ∈ Finset.range (n + 1), h.coeff k := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hh_deg (Nat.lt_succ_self n))]
      simp
    have hsum0 : h.eval 0 = h.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero h).symm
    rw [hsum1, Finset.sum_range_succ', hsum0, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_derivative]
    have hcast : ((m + 1 : ℕ) : R) = algebraMap ℚ R (m + 1 : ℚ) := by simp
    have hne : (m + 1 : ℚ) ≠ 0 := by positivity
    calc h.coeff (m + 1)
        = h.coeff (m + 1) * algebraMap ℚ R ((m + 1 : ℚ) * (m + 1 : ℚ)⁻¹) := by
            rw [mul_inv_cancel₀ hne, map_one, mul_one]
      _ = (h.coeff (m + 1) * ((m + 1 : ℕ) : R)) * algebraMap ℚ R ((m + 1 : ℚ)⁻¹) := by
            rw [map_mul, ← hcast, mul_assoc]
      _ = (h.coeff (m + 1) * ((m : R) + 1)) * algebraMap ℚ R ((m + 1 : ℚ)⁻¹) := by
            push_cast; rfl
  -- `(derivative h)` has coefficients `0` for `k ≥ n`.
  have hderiv_deg : ∀ k ≥ n, (Polynomial.derivative h).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_derivative]
    have hgt : h.natDegree < k + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  -- Evaluate `derivative h` at any `x : R`.
  have hderiv_eval : ∀ x : R,
      (Polynomial.derivative h).eval x =
        ∑ i : Fin n, (u i - v i) *
          ∏ j ∈ Finset.univ.erase i, ((1 - x) * v j + x * u j) := by
    intro x
    dsimp only [h]
    rw [Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd_factor :
        Polynomial.derivative (Polynomial.C (v i) + Polynomial.X * Polynomial.C (u i - v i)) =
          Polynomial.C (u i - v i) := by
      have hcomm : (Polynomial.X : Polynomial R) * Polynomial.C (u i - v i) =
          Polynomial.C (u i - v i) * Polynomial.X := mul_comm _ _
      rw [hcomm]
      simp
    rw [hd_factor, Polynomial.eval_mul, Polynomial.eval_C, mul_comm _ (u i - v i),
        Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [← hh1, ← hh0, hFTC]
  have hLag := poly_eq_sum_lagrangeBasis_algebra (Polynomial.derivative h) hderiv_deg
  have hFTC2 :
      (∑ m ∈ Finset.range n,
        (Polynomial.derivative h).coeff m * algebraMap ℚ R ((m + 1 : ℚ)⁻¹)) =
      ∑ s : Fin n,
        (Polynomial.derivative h).eval (algebraMap ℚ R (s.1 : ℚ)) *
          algebraMap ℚ R (muWeight n s) := by
    calc (∑ m ∈ Finset.range n,
            (Polynomial.derivative h).coeff m * algebraMap ℚ R ((m + 1 : ℚ)⁻¹))
        = ∑ m ∈ Finset.range n,
            (∑ s : Fin n,
              (Polynomial.derivative h).eval (algebraMap ℚ R (s.1 : ℚ)) *
                algebraMap ℚ R ((lagrangeBasis n s).coeff m)) *
              algebraMap ℚ R ((m + 1 : ℚ)⁻¹) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          congr 1
          conv_lhs => rw [hLag]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      _ = ∑ s : Fin n,
            (Polynomial.derivative h).eval (algebraMap ℚ R (s.1 : ℚ)) *
              algebraMap ℚ R (muWeight n s) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [muWeight]
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul, mul_assoc]
  rw [hFTC2]
  simp_rw [hderiv_eval, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1s : 1 - algebraMap ℚ R (s.1 : ℚ) = algebraMap ℚ R (1 - (s.1 : ℚ)) := by
    rw [map_sub, map_one]
  simp_rw [h1s]
  ring

/-! ## 3. Chu–Vandermonde falling-factorial identity and complete `IPS` certificate identity -/

/-- Falling factorial `x^{\underline{m}} := ∏_{c = 0}^{m - 1} (x - c)` in any `CommRing R`. -/
def fallPow {R : Type*} [CommRing R] (x : R) (m : ℕ) : R :=
  ∏ c ∈ Finset.range m, (x - (c : R))

lemma fallPow_zero {R : Type*} [CommRing R] (x : R) : fallPow x 0 = 1 := rfl

lemma fallPow_succ {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    fallPow x (m + 1) = fallPow x m * (x - (m : R)) :=
  Finset.prod_range_succ (fun c => x - (c : R)) m

/-- **Algebraic Chu–Vandermonde theorem for falling factorials over any `CommRing R`:**
`(x + y)^{\underline{m}} = ∑_{a = 0}^m m.choose a · x^{\underline{a}} · y^{\underline{m - a}}`. -/
lemma fallPow_add {R : Type*} [CommRing R] (x y : R) :
    ∀ m : ℕ,
      fallPow (x + y) m =
        ∑ a ∈ Finset.range (m + 1),
          (Nat.choose m a : R) * fallPow x a * fallPow y (m - a)
  | 0 => by simp [fallPow_zero]
  | m + 1 => by
      rw [fallPow_succ, fallPow_add x y m, Finset.sum_mul]
      -- Split `(x + y - m) = (x - a) + (y - (m - a))` for `a ≤ m`!
      have hsplit : ∀ a ∈ Finset.range (m + 1),
          ((Nat.choose m a : R) * fallPow x a * fallPow y (m - a)) * (x + y - (m : R)) =
            (Nat.choose m a : R) * fallPow x (a + 1) * fallPow y (m - a) +
            (Nat.choose m a : R) * fallPow x a * fallPow y (m - a + 1) := by
        intro a ha
        have hle : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hcast_m : (m : R) = (a : R) + ((m - a : ℕ) : R) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hle]
        rw [fallPow_succ x a, fallPow_succ y (m - a), hcast_m]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      -- Reindex first sum `a ↦ a + 1` and combine with Pascal's identity.
      let f₁ : ℕ → R := fun a => (Nat.choose m a : R) * fallPow x (a + 1) * fallPow y (m - a)
      let f₂ : ℕ → R := fun a => (Nat.choose m a : R) * fallPow x a * fallPow y (m + 1 - a)
      have hf₂_eq :
          (∑ a ∈ Finset.range (m + 1),
            (Nat.choose m a : R) * fallPow x a * fallPow y (m - a + 1)) =
            ∑ a ∈ Finset.range (m + 1), f₂ a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hle : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hsub : m - a + 1 = m + 1 - a := by omega
        dsimp only [f₂]
        rw [hsub]
      change (∑ a ∈ Finset.range (m + 1), f₁ a) + _ = _
      rw [hf₂_eq]
      -- Split `range (m + 2)` at `0` (`sum_range_succ'`) on RHS and `f₂`, and at `m + 1` on RHS!
      rw [Finset.sum_range_succ (fun a =>
            (Nat.choose (m + 1) a : R) * fallPow x a * fallPow y (m + 1 - a)) (m + 1)]
      rw [Finset.sum_range_succ' (fun a =>
            (Nat.choose (m + 1) a : R) * fallPow x a * fallPow y (m + 1 - a)) m]
      rw [Finset.sum_range_succ f₁ m]
      rw [Finset.sum_range_succ' f₂ m]
      -- Now match `a = 0` (`f₂ 0`), `a = m + 1` (`f₁ m`), and `1 ≤ a ≤ m` (`f₁ j + f₂ (j + 1)`).
      have h0 : f₂ 0 = (Nat.choose (m + 1) 0 : R) * fallPow x 0 * fallPow y (m + 1 - 0) := by
        simp [f₂]
      have hm_last :
          f₁ m = (Nat.choose (m + 1) (m + 1) : R) * fallPow x (m + 1) *
            fallPow y (m + 1 - (m + 1)) := by
        simp [f₁]
      have hmid :
          (∑ j ∈ Finset.range m, f₁ j) + (∑ j ∈ Finset.range m, f₂ (j + 1)) =
            ∑ j ∈ Finset.range m,
              (Nat.choose (m + 1) (j + 1) : R) * fallPow x (j + 1) *
                fallPow y (m + 1 - (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [f₁, f₂]
        have hsub : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
        have hchoose : (Nat.choose (m + 1) (j + 1) : R) =
            (Nat.choose m j : R) + (Nat.choose m (j + 1) : R) := by
          rw [← Nat.cast_add, Nat.choose_succ_succ]
        rw [hsub, hchoose]
        ring
      rw [h0, hm_last, ← hmid]
      ring

/-- Divided falling factorial `fallBinom x a := (a!)⁻¹ · x^{\underline{a}}` over a `ℚ`-algebra `R`. -/
noncomputable def fallBinom {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (a : ℕ) : R :=
  algebraMap ℚ R ((Nat.factorial a : ℚ)⁻¹) * fallPow x a

lemma fallBinom_add {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) (m : ℕ) :
    fallBinom (x + y) m =
      ∑ a ∈ Finset.range (m + 1), fallBinom x a * fallBinom y (m - a) := by
  dsimp only [fallBinom]
  rw [fallPow_add x y m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hnat : (Nat.choose m a : ℚ) * (Nat.factorial a : ℚ) * (Nat.factorial (m - a) : ℚ) =
      (Nat.factorial m : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hc : (Nat.choose m a : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hle))
  have hrat : ((Nat.factorial m : ℚ)⁻¹) * (Nat.choose m a : ℚ) =
      ((Nat.factorial a : ℚ)⁻¹) * ((Nat.factorial (m - a) : ℚ)⁻¹) := by
    rw [← hnat, mul_assoc (Nat.choose m a : ℚ), mul_inv, mul_inv,
        mul_comm ((Nat.choose m a : ℚ)⁻¹), mul_assoc, inv_mul_cancel₀ hc, mul_one]
  have hcast_choose : (Nat.choose m a : R) = algebraMap ℚ R (Nat.choose m a : ℚ) := by simp
  rw [hcast_choose]
  calc algebraMap ℚ R ((Nat.factorial m : ℚ)⁻¹) *
          (algebraMap ℚ R (Nat.choose m a : ℚ) * fallPow x a * fallPow y (m - a))
      = (algebraMap ℚ R (((Nat.factorial m : ℚ)⁻¹) * (Nat.choose m a : ℚ))) *
          (fallPow x a * fallPow y (m - a)) := by
        rw [map_mul]; ring
    _ = (algebraMap ℚ R ((Nat.factorial a : ℚ)⁻¹) * fallPow x a) *
          (algebraMap ℚ R ((Nat.factorial (m - a) : ℚ)⁻¹) * fallPow y (m - a)) := by
        rw [hrat, map_mul]; ring

/-- Truncated binomial generating polynomial `B_K(x, z) := ∑_{a = 0}^K fallBinom x a · z^a ∈ R[z]`. -/
noncomputable def truncBinomPoly {R : Type*} [CommRing R] [Algebra ℚ R] (K : ℕ) (x : R) :
    Polynomial R :=
  ∑ a ∈ Finset.range (K + 1), Polynomial.C (fallBinom x a) * Polynomial.X ^ a

lemma coeff_truncBinomPoly {R : Type*} [CommRing R] [Algebra ℚ R] (K : ℕ) (x : R) (m : ℕ) :
    (truncBinomPoly K x).coeff m = if m ≤ K then fallBinom x m else 0 := by
  dsimp only [truncBinomPoly]
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ a : ℕ,
      (Polynomial.C (fallBinom x a) * (Polynomial.X : Polynomial R) ^ a).coeff m =
        if m = a then fallBinom x m else 0 := by
    intro a
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : m = a
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  by_cases hm : m ≤ K
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro a _ ham; simp [Ne.symm ham]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : m ≠ a := by have := Finset.mem_range.mp ha; omega
    simp [hne]

lemma coeff_prod_truncBinomPoly {ι R : Type*} [CommRing R] [Algebra ℚ R]
    (K : ℕ) (s : Finset ι) (d : ι → R) :
    ∀ {m : ℕ}, m ≤ K →
      (∏ i ∈ s, truncBinomPoly K (d i)).coeff m = fallBinom (∑ i ∈ s, d i) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro m _
      simp only [Finset.prod_empty, Finset.sum_empty]
      cases m with
      | zero => simp [fallBinom, fallPow_zero]
      | succ m =>
          have h0 : fallPow (0 : R) (m + 1) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) ?_
            simp
          simp [Polynomial.coeff_one, fallBinom, h0]
  | @insert i₀ s hi₀ ih =>
      intro m hm
      rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, fallBinom_add]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have haK : a ≤ K := le_trans ha_le hm
      rw [coeff_truncBinomPoly, ih (le_trans (Nat.sub_le m a) hm)]
      simp [haK]

/-- Decomposition `B_{n + 1}(x, l) = (1 + l x) + (x^2 - x) · γ_n(x, l)`. -/
noncomputable def gammaVal {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) (l : ℚ) : R :=
  ∑ a : Fin n,
    algebraMap ℚ R (l ^ (a.1 + 2) * ((Nat.factorial (a.1 + 2) : ℚ)⁻¹)) *
      ∏ c ∈ Finset.range a.1, (x - algebraMap ℚ R ((c + 2 : ℕ) : ℚ))

lemma eval_truncBinomPoly_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) (l : ℚ) :
    (truncBinomPoly (n + 1) x).eval (algebraMap ℚ R l) =
      (1 + algebraMap ℚ R l * x) + (x ^ 2 - x) * gammaVal n x l := by
  dsimp only [truncBinomPoly, gammaVal]
  rw [Polynomial.eval_finsetSum]
  -- Split `range (n + 2)` into `a = 0`, `a = 1`, and `a = k + 2` (`k ∈ range n`).
  rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ n]
  have h0 :
      (Polynomial.C (fallBinom x 0) * (Polynomial.X : Polynomial R) ^ 0).eval
        (algebraMap ℚ R l) = 1 := by
    simp [fallBinom, fallPow_zero]
  have h1 :
      (Polynomial.C (fallBinom x 1) * (Polynomial.X : Polynomial R) ^ 1).eval
        (algebraMap ℚ R l) = algebraMap ℚ R l * x := by
    simp [fallBinom, fallPow_succ, fallPow_zero]
    ring
  have htail :
      (∑ k ∈ Finset.range n,
        (Polynomial.C (fallBinom x (k + 2)) * (Polynomial.X : Polynomial R) ^ (k + 2)).eval
          (algebraMap ℚ R l)) =
      (x ^ 2 - x) * ∑ a : Fin n,
        algebraMap ℚ R (l ^ (a.1 + 2) * ((Nat.factorial (a.1 + 2) : ℚ)⁻¹)) *
          ∏ c ∈ Finset.range a.1, (x - algebraMap ℚ R ((c + 2 : ℕ) : ℚ)) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← map_pow, fallBinom]
    have hfp :
        fallPow x (a.1 + 2) =
          (x ^ 2 - x) * ∏ c ∈ Finset.range a.1, (x - algebraMap ℚ R ((c + 2 : ℕ) : ℚ)) := by
      dsimp only [fallPow]
      rw [Finset.prod_range_succ' _ (a.1 + 1), Finset.prod_range_succ' _ a.1]
      have hquad : (x - ((0 : ℕ) : R)) * (x - ((1 : ℕ) : R)) = x ^ 2 - x := by
        push_cast; ring
      have hprod_cast :
          (∏ c ∈ Finset.range a.1, (x - ((c + 1 + 1 : ℕ) : R))) =
            ∏ c ∈ Finset.range a.1, (x - algebraMap ℚ R ((c + 2 : ℕ) : ℚ)) := by
        refine Finset.prod_congr rfl fun c _ => ?_
        have hEq : c + 1 + 1 = c + 2 := rfl
        rw [hEq, ← map_natCast (algebraMap ℚ R) (c + 2)]
      rw [hprod_cast]
      calc (∏ c ∈ Finset.range a.1, (x - algebraMap ℚ R ((c + 2 : ℕ) : ℚ))) *
              (x - ((1 : ℕ) : R)) * (x - ((0 : ℕ) : R))
          = ((x - ((0 : ℕ) : R)) * (x - ((1 : ℕ) : R))) *
              ∏ c ∈ Finset.range a.1, (x - algebraMap ℚ R ((c + 2 : ℕ) : ℚ)) := by ring
        _ = (x ^ 2 - x) *
              ∏ c ∈ Finset.range a.1, (x - algebraMap ℚ R ((c + 2 : ℕ) : ℚ)) := by rw [hquad]
    rw [hfp, map_mul]
    ring
  rw [h0, h1, htail]
  ring

/-- Telescoping quotient polynomial `Q_n(S) = ∑_{k = 0}^n (-1)^k k! · ∏_{t = k + 1}^n (S - t)`. -/
def qPolyVal {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (S : R) : R :=
  ∑ k : Fin (n + 1),
    algebraMap ℚ R ((-1 : ℚ) ^ k.1 * (Nat.factorial k.1 : ℚ)) *
      ∏ t ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun t => k.1 < t.1),
        (S - algebraMap ℚ R (t.1 : ℚ))

lemma mul_qPolyVal_eq_fallPow_sub {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (S : R) :
    (S + 1) * qPolyVal n S =
      fallPow S (n + 1) - algebraMap ℚ R ((-1 : ℚ) ^ (n + 1) * (Nat.factorial (n + 1) : ℚ)) := by
  dsimp only [qPolyVal]
  rw [Finset.mul_sum]
  let gNat : ℕ → R := fun k =>
    (S + 1) *
      (algebraMap ℚ R ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)) *
        ∏ t ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun t => k < t.1),
          (S - algebraMap ℚ R (t.1 : ℚ)))
  change (∑ k : Fin (n + 1), gNat k.1) = _
  rw [Fin.sum_univ_eq_sum_range gNat (n + 1)]
  let A : ℕ → R := fun k =>
    algebraMap ℚ R ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)) *
      ∏ t ∈ (Finset.range (n + 1)).filter (fun t => k ≤ t), (S - algebraMap ℚ R (t : ℚ))
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (S + 1) *
        (algebraMap ℚ R ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)) *
          ∏ t ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun t => k < t.1),
            (S - algebraMap ℚ R (t.1 : ℚ))) =
        A k - A (k + 1) := by
    intro k hk
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hprod_fin :
        (∏ t ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun t => k < t.1),
          (S - algebraMap ℚ R (t.1 : ℚ))) =
        ∏ t ∈ (Finset.range (n + 1)).filter (fun t => k + 1 ≤ t),
          (S - algebraMap ℚ R (t : ℚ)) := by
      refine Finset.prod_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
      · intro t ht
        have hlt : k < t.1 := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t.2, hlt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htr, htle⟩
        exact ⟨⟨t, Finset.mem_range.mp htr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htle⟩, rfl⟩
      · intro _ _; rfl
    have hfilt_split :
        (Finset.range (n + 1)).filter (fun t => k ≤ t) =
          insert k ((Finset.range (n + 1)).filter (fun t => k + 1 ≤ t)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      omega
    have hknot : k ∉ (Finset.range (n + 1)).filter (fun t => k + 1 ≤ t) := by
      simp
    have hAk :
        A k =
          algebraMap ℚ R ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)) *
            (S - algebraMap ℚ R (k : ℚ)) *
            ∏ t ∈ (Finset.range (n + 1)).filter (fun t => k + 1 ≤ t),
              (S - algebraMap ℚ R (t : ℚ)) := by
      dsimp only [A]
      rw [hfilt_split, Finset.prod_insert hknot, ← mul_assoc]
    have hAk1 :
        A (k + 1) =
          algebraMap ℚ R ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)) *
            (algebraMap ℚ R (-(k : ℚ) - 1)) *
            ∏ t ∈ (Finset.range (n + 1)).filter (fun t => k + 1 ≤ t),
              (S - algebraMap ℚ R (t : ℚ)) := by
      dsimp only [A]
      have hfac : ((-1 : ℚ) ^ (k + 1) * (Nat.factorial (k + 1) : ℚ)) =
          ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)) * (-(k : ℚ) - 1) := by
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac, map_mul]
    rw [hprod_fin, hAk, hAk1]
    have hdiff : S + 1 = (S - algebraMap ℚ R (k : ℚ)) - algebraMap ℚ R (-(k : ℚ) - 1) := by
      rw [map_sub, map_neg, map_one]
      ring
    rw [hdiff]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' A (n + 1)]
  have hA0 : A 0 = fallPow S (n + 1) := by
    dsimp only [A, fallPow]
    have hfilt0 : (Finset.range (n + 1)).filter (fun t => 0 ≤ t) = Finset.range (n + 1) := by
      ext t; simp
    rw [hfilt0]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, map_one, one_mul]
    refine Finset.prod_congr rfl fun t _ => by simp
  have hAn1 : A (n + 1) =
      algebraMap ℚ R ((-1 : ℚ) ^ (n + 1) * (Nat.factorial (n + 1) : ℚ)) := by
    dsimp only [A]
    have hfiltn1 : (Finset.range (n + 1)).filter (fun t => n + 1 ≤ t) = ∅ := by
      ext t; simp
    rw [hfiltn1, Finset.prod_empty, mul_one]
  rw [hA0, hAn1]

/-- **Master Pure-`X` Algebraic Identity for the Upper Bound Certificate:**
For any `d : Fin n → R` over a commutative `ℚ`-algebra `R` with even `n ≥ 2` (`(-1)^{n + 1} = -1`),
the constant-depth `Sym_n`-invariant expression built from `d_i^2 - d_i`, `γ_n(d_i, l)`,
`muWeight`, `lamWeight`, and `qPolyVal n (∑_i d_i) · ((∑_i d_i) + 1)` evaluates identically to `1`. -/
theorem master_upper_bound_identity {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn_even : Even n) (d : Fin n → R) :
    (∑ p : Fin n × Fin (n * (n + 1) + 1),
      algebraMap ℚ R (- lamWeight n p.2) *
        ((d p.1 ^ 2 - d p.1) * gammaVal n (d p.1) (p.2.1 : ℚ)) *
        (∑ s : Fin n,
          algebraMap ℚ R (muWeight n s) *
            ∏ j ∈ Finset.univ.erase p.1,
              (algebraMap ℚ R (1 - (s.1 : ℚ)) * (1 + algebraMap ℚ R (p.2.1 : ℚ) * d j) +
               algebraMap ℚ R (s.1 : ℚ) *
                 ((1 + algebraMap ℚ R (p.2.1 : ℚ) * d j) +
                  (d j ^ 2 - d j) * gammaVal n (d j) (p.2.1 : ℚ))))) +
    algebraMap ℚ R ((Nat.factorial (n + 1) : ℚ)⁻¹) *
      qPolyVal n (∑ i : Fin n, d i) * ((∑ i : Fin n, d i) + 1) = 1 := by
  let S : R := ∑ i : Fin n, d i
  let F₁ : Polynomial R := ∏ i : Fin n, truncBinomPoly (n + 1) (d i)
  let F₀ : Polynomial R := ∏ i : Fin n, (1 + Polynomial.C (d i) * Polynomial.X)
  let Fdiff : Polynomial R := F₁ - F₀
  -- 1. `Fdiff` has coefficients `0` in degrees `≥ n * (n + 1) + 1`.
  have hF₁_deg : F₁.natDegree ≤ n * (n + 1) := by
    dsimp only [F₁]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc (∑ i : Fin n, (truncBinomPoly (n + 1) (d i)).natDegree)
        ≤ ∑ _i : Fin n, (n + 1) := Finset.sum_le_sum fun i _ => by
          dsimp only [truncBinomPoly]
          refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun a ha => ?_⟩
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          have hlt := Finset.mem_range.mp ha
          have hX : ((Polynomial.X : Polynomial R) ^ a).natDegree ≤ a :=
            Polynomial.natDegree_X_pow_le a
          omega
      _ = n * (n + 1) := by simp
  have hF₀_deg : F₀.natDegree ≤ n := by
    dsimp only [F₀]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (1 + Polynomial.C (d i) * Polynomial.X).natDegree ≤ 1 := by
      intro i _
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
    calc (∑ i : Fin n, (1 + Polynomial.C (d i) * Polynomial.X).natDegree)
        ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (s := Finset.univ)
            (f := fun i : Fin n => (1 + Polynomial.C (d i) * Polynomial.X).natDegree)
            (g := fun _ => 1) h1
      _ = n := by simp
  have hFdiff_deg : ∀ k ≥ n * (n + 1) + 1, Fdiff.coeff k = 0 := by
    intro k hk
    have hnn : n ≤ n * (n + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos n)
    dsimp only [Fdiff]
    rw [Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F₁.natDegree < k),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F₀.natDegree < k),
        sub_zero]
  -- 2. `[z^{n + 1}] Fdiff = fallBinom S (n + 1)`.
  have hFdiff_coeff : Fdiff.coeff (n + 1) = fallBinom S (n + 1) := by
    dsimp only [Fdiff]
    rw [Polynomial.coeff_sub]
    have h1 : F₁.coeff (n + 1) = fallBinom S (n + 1) :=
      coeff_prod_truncBinomPoly (n + 1) Finset.univ d (le_refl (n + 1))
    have h0 : F₀.coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF₀_deg (Nat.lt_succ_self n))
    rw [h1, h0, sub_zero]
  -- 3. Evaluate `Fdiff` at each `l ∈ Fin (n * (n + 1) + 1)` via `prod_sub_prod_eq_sym_quadrature`.
  have hFdiff_eval : ∀ l : Fin (n * (n + 1) + 1),
      Fdiff.eval (algebraMap ℚ R (l.1 : ℚ)) =
        ∑ i : Fin n, ((d i ^ 2 - d i) * gammaVal n (d i) (l.1 : ℚ)) *
          ∑ s : Fin n,
            algebraMap ℚ R (muWeight n s) *
              ∏ j ∈ Finset.univ.erase i,
                (algebraMap ℚ R (1 - (s.1 : ℚ)) * (1 + algebraMap ℚ R (l.1 : ℚ) * d j) +
                 algebraMap ℚ R (s.1 : ℚ) *
                   ((1 + algebraMap ℚ R (l.1 : ℚ) * d j) +
                    (d j ^ 2 - d j) * gammaVal n (d j) (l.1 : ℚ))) := by
    intro l
    dsimp only [Fdiff, F₁, F₀]
    rw [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_prod]
    let v : Fin n → R := fun j => 1 + algebraMap ℚ R (l.1 : ℚ) * d j
    let u : Fin n → R := fun j => v j + (d j ^ 2 - d j) * gammaVal n (d j) (l.1 : ℚ)
    have hu_eq : ∀ j : Fin n, (truncBinomPoly (n + 1) (d j)).eval (algebraMap ℚ R (l.1 : ℚ)) = u j :=
      fun j => eval_truncBinomPoly_eq n (d j) (l.1 : ℚ)
    have hv_eq : ∀ j : Fin n,
        (1 + Polynomial.C (d j) * Polynomial.X).eval (algebraMap ℚ R (l.1 : ℚ)) = v j := by
      intro j
      simp only [v, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    simp_rw [hu_eq, hv_eq]
    rw [prod_sub_prod_eq_sym_quadrature u v]
    refine Finset.sum_congr rfl fun i _ => ?_
    have huv_sub : u i - v i = (d i ^ 2 - d i) * gammaVal n (d i) (l.1 : ℚ) :=
      add_sub_cancel_left _ _
    rw [huv_sub]
  -- 4. Combine Lagrange extraction with `mul_qPolyVal_eq_fallPow_sub`.
  have hsum_first :
      (∑ p : Fin n × Fin (n * (n + 1) + 1),
        algebraMap ℚ R (- lamWeight n p.2) *
          ((d p.1 ^ 2 - d p.1) * gammaVal n (d p.1) (p.2.1 : ℚ)) *
          (∑ s : Fin n,
            algebraMap ℚ R (muWeight n s) *
              ∏ j ∈ Finset.univ.erase p.1,
                (algebraMap ℚ R (1 - (s.1 : ℚ)) * (1 + algebraMap ℚ R (p.2.1 : ℚ) * d j) +
                 algebraMap ℚ R (s.1 : ℚ) *
                   ((1 + algebraMap ℚ R (p.2.1 : ℚ) * d j) +
                    (d j ^ 2 - d j) * gammaVal n (d j) (p.2.1 : ℚ))))) =
        - fallBinom S (n + 1) := by
    rw [Fintype.sum_prod_type_right]
    have hl : ∀ l : Fin (n * (n + 1) + 1),
        (∑ i : Fin n,
          algebraMap ℚ R (- lamWeight n l) *
            ((d i ^ 2 - d i) * gammaVal n (d i) (l.1 : ℚ)) *
            (∑ s : Fin n,
              algebraMap ℚ R (muWeight n s) *
                ∏ j ∈ Finset.univ.erase i,
                  (algebraMap ℚ R (1 - (s.1 : ℚ)) * (1 + algebraMap ℚ R (l.1 : ℚ) * d j) +
                   algebraMap ℚ R (s.1 : ℚ) *
                     ((1 + algebraMap ℚ R (l.1 : ℚ) * d j) +
                      (d j ^ 2 - d j) * gammaVal n (d j) (l.1 : ℚ))))) =
        - (algebraMap ℚ R (lamWeight n l) * Fdiff.eval (algebraMap ℚ R (l.1 : ℚ))) := by
      intro l
      rw [hFdiff_eval l, map_neg, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hl]
    rw [Finset.sum_neg_distrib, ← coeff_eq_sum_lamWeight Fdiff hFdiff_deg, hFdiff_coeff]
  rw [hsum_first]
  have hQ_part :
      algebraMap ℚ R ((Nat.factorial (n + 1) : ℚ)⁻¹) * qPolyVal n S * (S + 1) =
        fallBinom S (n + 1) + 1 := by
    have hmulQ : qPolyVal n S * (S + 1) = (S + 1) * qPolyVal n S := mul_comm _ _
    rw [mul_assoc, hmulQ, mul_qPolyVal_eq_fallPow_sub n S]
    rcases hn_even with ⟨m, rfl⟩
    have hpow_neg1 : (-1 : ℚ) ^ (m + m + 1) = -1 := by
      have h2m : m + m = 2 * m := by omega
      rw [h2m, pow_succ, pow_mul]
      norm_num
    rw [hpow_neg1, neg_one_mul, map_neg]
    have hfn1 : (Nat.factorial (m + m + 1) : ℚ) ≠ 0 := by positivity
    dsimp only [fallBinom]
    rw [mul_sub, mul_neg, ← map_mul, inv_mul_cancel₀ hfn1, map_one, sub_neg_eq_add]
  change - fallBinom S (n + 1) +
      algebraMap ℚ R ((Nat.factorial (n + 1) : ℚ)⁻¹) * qPolyVal n S * (S + 1) = 1
  rw [hQ_part]
  ring

/-! ## 4. Explicit `O(log n)`-depth `(Sym_n × Sym_n)`-symmetric `IPS_LIN` circuit -/

lemma dimN_ge_two (r : ℕ) : 2 ≤ dimN r := by
  dsimp only [dimN]
  rw [pow_succ]
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  omega

lemma dimN_even (r : ℕ) : Even (dimN r) := by
  refine ⟨2 ^ r, ?_⟩
  dsimp only [dimN]
  rw [pow_succ]
  ring

/-- Action of `σ ∈ Sym_n` on ordered pairs of distinct indices in `Fin n`. -/
def actDistinctPair {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : DistinctFinPair n) :
    DistinctFinPair n :=
  ⟨(σ p.1.1, σ p.1.2), σ.injective.ne p.2⟩

@[simp]
lemma actDistinctPair_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : DistinctFinPair n) :
    actDistinctPair σ.symm (actDistinctPair σ p) = p :=
  Subtype.ext (Prod.ext (σ.symm_apply_apply _) (σ.symm_apply_apply _))

@[simp]
lemma actDistinctPair_apply_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : DistinctFinPair n) :
    actDistinctPair σ (actDistinctPair σ.symm p) = p :=
  Subtype.ext (Prod.ext (σ.apply_symm_apply _) (σ.apply_symm_apply _))

lemma rename_bipActVar_uvPowSq {n : ℕ} (π : BipSymGroup n) :
    ∀ (t : ℕ) (i l : Fin n),
      MvPolynomial.rename (bipActVar π) (uvPowSq n t i l) = uvPowSq n t (π.1 i) (π.1 l)
  | 0, i, l => by
      simp only [uvPowSq, Matrix.mul_apply, uVarMat, vVarMat, map_sum, map_mul,
        MvPolynomial.rename_X, bipActVar]
      exact Equiv.sum_comp π.2 (fun j =>
        MvPolynomial.X (R := ℚ) (false, π.1 i, j) * MvPolynomial.X (true, j, π.1 l))
  | t + 1, i, l => by
      simp only [uvPowSq, Matrix.mul_apply, map_sum, map_mul, rename_bipActVar_uvPowSq π t]
      exact Equiv.sum_comp π.1 (fun j =>
        uvPowSq n t (π.1 i) j * uvPowSq n t j (π.1 l))

lemma bijTraceAxiom_equivariant (r : ℕ) (π : BipSymGroup (dimN r))
    (y : BijTraceAxiomIdx (dimN r)) :
    MvPolynomial.rename (bipActVar π) (bijTraceAxiom r y) =
      bijTraceAxiom r (bijTraceActAxiom π y) := by
  cases y with
  | trace =>
      simp only [bijTraceAxiom, bijTraceActAxiom, map_add, map_sum, map_one,
        rename_bipActVar_uvPowSq]
      congr 1
      exact Equiv.sum_comp π.1 (fun i => uvPowSq (dimN r) r i i)
  | uRow i =>
      simp only [bijTraceAxiom, bijTraceActAxiom, map_sub, map_sum, map_one,
        MvPolynomial.rename_X, bipActVar]
      congr 1
      exact Equiv.sum_comp π.2 (fun j => MvPolynomial.X (R := ℚ) (false, π.1 i, j))
  | vRow j =>
      simp only [bijTraceAxiom, bijTraceActAxiom, map_sub, map_sum, map_one,
        MvPolynomial.rename_X, bipActVar]
      congr 1
      exact Equiv.sum_comp π.1 (fun i => MvPolynomial.X (R := ℚ) (true, π.2 j, i))
  | uCol j =>
      simp only [bijTraceAxiom, bijTraceActAxiom, map_sub, map_sum, map_one,
        MvPolynomial.rename_X, bipActVar]
      congr 1
      exact Equiv.sum_comp π.1 (fun i => MvPolynomial.X (R := ℚ) (false, i, π.2 j))
  | vCol i =>
      simp only [bijTraceAxiom, bijTraceActAxiom, map_sub, map_sum, map_one,
        MvPolynomial.rename_X, bipActVar]
      congr 1
      exact Equiv.sum_comp π.2 (fun j => MvPolynomial.X (R := ℚ) (true, j, π.1 i))
  | uRowOrth i p =>
      simp [bijTraceAxiom, bijTraceActAxiom, map_mul, MvPolynomial.rename_X, bipActVar]
  | vRowOrth j p =>
      simp [bijTraceAxiom, bijTraceActAxiom, map_mul, MvPolynomial.rename_X, bipActVar]
  | uColOrth j p =>
      simp [bijTraceAxiom, bijTraceActAxiom, map_mul, MvPolynomial.rename_X, bipActVar]
  | vColOrth i p =>
      simp [bijTraceAxiom, bijTraceActAxiom, map_mul, MvPolynomial.rename_X, bipActVar]
  | uBool i j =>
      simp [bijTraceAxiom, bijTraceActAxiom, map_sub, map_pow, MvPolynomial.rename_X, bipActVar]
  | vBool j i =>
      simp [bijTraceAxiom, bijTraceActAxiom, map_sub, map_pow, MvPolynomial.rename_X, bipActVar]

/-- `P(x, y) ∈ F[X ⊎ Y]` depends only on the `X`-variables (`y`-degree `0`). -/
private def IsPureX {X Y F : Type*} [CommRing F] (P : MvPolynomial (X ⊕ Y) F) : Prop :=
  ∃ q : MvPolynomial X F, P = MvPolynomial.rename Sum.inl q

private lemma isPureX_const {X Y F : Type*} [CommRing F] (c : F) :
    IsPureX (X := X) (Y := Y) (MvPolynomial.C c) :=
  ⟨MvPolynomial.C c, (MvPolynomial.rename_C Sum.inl c).symm⟩

private lemma isPureX_var {X Y F : Type*} [CommRing F] (x : X) :
    IsPureX (Y := Y) (F := F) (MvPolynomial.X (Sum.inl x)) :=
  ⟨MvPolynomial.X x, (MvPolynomial.rename_X Sum.inl x).symm⟩

private lemma isPureX_add {X Y F : Type*} [CommRing F]
    {P Q : MvPolynomial (X ⊕ Y) F} (hP : IsPureX P) (hQ : IsPureX Q) :
    IsPureX (P + Q) := by
  rcases hP with ⟨p, rfl⟩
  rcases hQ with ⟨q, rfl⟩
  exact ⟨p + q, (map_add _ p q).symm⟩

private lemma isPureX_mul {X Y F : Type*} [CommRing F]
    {P Q : MvPolynomial (X ⊕ Y) F} (hP : IsPureX P) (hQ : IsPureX Q) :
    IsPureX (P * Q) := by
  rcases hP with ⟨p, rfl⟩
  rcases hQ with ⟨q, rfl⟩
  exact ⟨p * q, (map_mul _ p q).symm⟩

private lemma isPureX_sum {ι X Y F : Type*} [CommRing F]
    (s : Finset ι) (f : ι → MvPolynomial (X ⊕ Y) F)
    (hf : ∀ i ∈ s, IsPureX (f i)) :
    IsPureX (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPureX_const (X := X) (Y := Y) (0 : F)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isPureX_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isPureX_prod {ι X Y F : Type*} [CommRing F]
    (s : Finset ι) (f : ι → MvPolynomial (X ⊕ Y) F)
    (hf : ∀ i ∈ s, IsPureX (f i)) :
    IsPureX (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPureX_const (X := X) (Y := Y) (1 : F)
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isPureX_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isYLinear_zero {X Y F : Type*} [Fintype Y] [CommRing F] :
    IsYLinear (0 : MvPolynomial (X ⊕ Y) F) :=
  ⟨fun _ => 0, by simp⟩

private lemma isYLinear_var {X Y F : Type*} [Fintype Y] [DecidableEq Y] [CommRing F] (y₀ : Y) :
    IsYLinear (X := X) (F := F) (MvPolynomial.X (Sum.inr y₀)) := by
  refine ⟨fun y => if y = y₀ then 1 else 0, ?_⟩
  have hterm : ∀ y : Y,
      MvPolynomial.X (R := F) (Sum.inr y) *
        MvPolynomial.rename Sum.inl (if y = y₀ then (1 : MvPolynomial X F) else 0) =
      if y = y₀ then MvPolynomial.X (Sum.inr y₀) else 0 := by
    intro y
    by_cases h : y = y₀ <;> simp [h]
  simp_rw [hterm]
  simp

private lemma isYLinear_add {X Y F : Type*} [Fintype Y] [CommRing F]
    {P Q : MvPolynomial (X ⊕ Y) F} (hP : IsYLinear P) (hQ : IsYLinear Q) :
    IsYLinear (P + Q) := by
  rcases hP with ⟨gP, rfl⟩
  rcases hQ with ⟨gQ, rfl⟩
  refine ⟨fun y => gP y + gQ y, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_add, mul_add]

private lemma isYLinear_sum {ι X Y F : Type*} [Fintype Y] [CommRing F]
    (s : Finset ι) (f : ι → MvPolynomial (X ⊕ Y) F)
    (hf : ∀ i ∈ s, IsYLinear (f i)) :
    IsYLinear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isYLinear_zero (X := X) (Y := Y) (F := F)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isYLinear_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isYLinear_mul_pureX {X Y F : Type*} [Fintype Y] [CommRing F]
    {P Q : MvPolynomial (X ⊕ Y) F} (hP : IsYLinear P) (hQ : IsPureX Q) :
    IsYLinear (P * Q) := by
  rcases hP with ⟨g, rfl⟩
  rcases hQ with ⟨q, rfl⟩
  refine ⟨fun y => g y * q, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, mul_assoc]

private lemma isPureX_mul_yLinear {X Y F : Type*} [Fintype Y] [CommRing F]
    {P Q : MvPolynomial (X ⊕ Y) F} (hP : IsPureX P) (hQ : IsYLinear Q) :
    IsYLinear (P * Q) := by
  rw [mul_comm]
  exact isYLinear_mul_pureX hQ hP

private lemma evalZeroY_eq_zero_of_isYLinear {X Y F : Type*} [Fintype Y] [CommRing F]
    {P : MvPolynomial (X ⊕ Y) F} (hP : IsYLinear P) :
    evalZeroY P = 0 := by
  rcases hP with ⟨g, rfl⟩
  simp [evalZeroY]

private lemma prod_triple {α M : Type*} [DecidableEq α] [CommMonoid M]
    {a b c : α} {f : α → M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∏ x ∈ ({a, b, c} : Finset α), f x) = f a * f b * f c := by
  have ha : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  rw [Finset.prod_insert ha, Finset.prod_pair hbc, mul_assoc]

private lemma prod_quad {α M : Type*} [DecidableEq α] [CommMonoid M]
    {a b c d : α} {f : α → M}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∏ x ∈ ({a, b, c, d} : Finset α), f x) = f a * f b * f c * f d := by
  have ha : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
  rw [Finset.prod_insert ha, prod_triple hbc hbd hcd]
  simp only [mul_assoc]

/-- Interpolation grid size `N_z(r) = n(n + 1) + 1` (`n = dimN r = 2^{r + 1}`). -/
private abbrev zDim (r : ℕ) : ℕ :=
  dimN r * (dimN r + 1) + 1

private lemma zDim_pos (r : ℕ) : 0 < zDim r :=
  Nat.succ_pos _

private lemma dimN_pos (r : ℕ) : 0 < dimN r := by
  have := dimN_ge_two r; omega

/-- Candidate gate universe for the `O(log n)`-depth `(Sym_n × Sym_n)`-symmetric `y`-linear IPS
refutation of `bijTraceAxiom r` (`n = dimN r = 2^{r + 1}`), using distinct constructors for
distinct operand roles so `Finset`-represented fan-in wires never suffer unintended collisions. -/
private inductive RawGate (r : ℕ)
  | const1 : RawGate r
  | constNeg1 : RawGate r
  | constInvFact : RawGate r
  | yTrace : RawGate r
  | pOfS : RawGate r
  | sTrace : RawGate r
  | qSum : RawGate r
  | tracePart : RawGate r
  | out : RawGate r
  | constNegC2 (c : Fin (dimN r)) : RawGate r
  | const1MinusS (s : Fin (dimN r)) : RawGate r
  | constS (s : Fin (dimN r)) : RawGate r
  | constMu (s : Fin (dimN r)) : RawGate r
  | yURow (i : Fin (dimN r)) : RawGate r
  | yVRow (j : Fin (dimN r)) : RawGate r
  | bTerm1 (i : Fin (dimN r)) : RawGate r
  | bDiag (i : Fin (dimN r)) : RawGate r
  | dNeg (i : Fin (dimN r)) : RawGate r
  | dBoolPure (i : Fin (dimN r)) : RawGate r
  | constQ (k : Fin (dimN r + 1)) : RawGate r
  | constNegT (t : Fin (dimN r + 1)) : RawGate r
  | sMinusT (t : Fin (dimN r + 1)) : RawGate r
  | qTerm (k : Fin (dimN r + 1)) : RawGate r
  | constLinL (l : Fin (zDim r)) : RawGate r
  | constNegLam (l : Fin (zDim r)) : RawGate r
  | bTerm2 (p : DistinctFinPair (dimN r)) : RawGate r
  | xU (i j : Fin (dimN r)) : RawGate r
  | xV (j i : Fin (dimN r)) : RawGate r
  | uCopy (i j : Fin (dimN r)) : RawGate r
  | uSq (i j : Fin (dimN r)) : RawGate r
  | vCopy (j i : Fin (dimN r)) : RawGate r
  | dMinusC2 (i c : Fin (dimN r)) : RawGate r
  | yURowOrth (i : Fin (dimN r)) (q : DistinctFinPair (dimN r)) : RawGate r
  | yVRowOrth (j : Fin (dimN r)) (p : DistinctFinPair (dimN r)) : RawGate r
  | constGamma (a : Fin (dimN r)) (l : Fin (zDim r)) : RawGate r
  | gamma (i : Fin (dimN r)) (l : Fin (zDim r)) : RawGate r
  | vMul (i : Fin (dimN r)) (l : Fin (zDim r)) : RawGate r
  | vVal (i : Fin (dimN r)) (l : Fin (zDim r)) : RawGate r
  | uProd (i : Fin (dimN r)) (l : Fin (zDim r)) : RawGate r
  | uVal (i : Fin (dimN r)) (l : Fin (zDim r)) : RawGate r
  | intDeriv (i : Fin (dimN r)) (l : Fin (zDim r)) : RawGate r
  | zTerm (i : Fin (dimN r)) (l : Fin (zDim r)) : RawGate r
  | gammaTerm (i : Fin (dimN r)) (l : Fin (zDim r)) (a : Fin (dimN r)) : RawGate r
  | interp1 (j : Fin (dimN r)) (l : Fin (zDim r)) (s : Fin (dimN r)) : RawGate r
  | interp2 (j : Fin (dimN r)) (l : Fin (zDim r)) (s : Fin (dimN r)) : RawGate r
  | interpVal (j : Fin (dimN r)) (l : Fin (zDim r)) (s : Fin (dimN r)) : RawGate r
  | intDerivTerm (i : Fin (dimN r)) (l : Fin (zDim r)) (s : Fin (dimN r)) : RawGate r
  | rVal (t : Fin (r + 1)) (i : Fin (dimN r)) : RawGate r
  | mL (t : Fin (r + 1)) (i l : Fin (dimN r)) : RawGate r
  | mR (t : Fin (r + 1)) (i l : Fin (dimN r)) : RawGate r
  | mSq (t : Fin (r + 1)) (i l : Fin (dimN r)) : RawGate r
  | rMul (t : Fin (r + 1)) (i j : Fin (dimN r)) : RawGate r
  | mMul (t : Fin (r + 1)) (i j l : Fin (dimN r)) : RawGate r
  | oVal (t : Fin (r + 1)) (i : Fin (dimN r)) (p : DistinctFinPair (dimN r)) : RawGate r
  | oTerm1 (t : Fin (r + 1)) (i j : Fin (dimN r)) (p : DistinctFinPair (dimN r)) : RawGate r
  | oTerm2 (t : Fin (r + 1)) (i : Fin (dimN r))
      (q p : DistinctFinPair (dimN r)) : RawGate r

private noncomputable instance (r : ℕ) : DecidableEq (RawGate r) :=
  Classical.typeDecidableEq (RawGate r)

private abbrev RawGateSum (r : ℕ) : Type :=
  Fin 9 ⊕
  (Fin 10 × Fin (dimN r)) ⊕
  (Fin 4 × Fin (dimN r + 1)) ⊕
  (Fin 2 × Fin (zDim r)) ⊕
  DistinctFinPair (dimN r) ⊕
  (Fin 6 × Fin (dimN r) × Fin (dimN r)) ⊕
  (Fin 2 × Fin (dimN r) × DistinctFinPair (dimN r)) ⊕
  (Fin 8 × Fin (dimN r) × Fin (zDim r)) ⊕
  (Fin 5 × Fin (dimN r) × Fin (zDim r) × Fin (dimN r)) ⊕
  (Fin (r + 1) × Fin (dimN r)) ⊕
  (Fin 4 × Fin (r + 1) × Fin (dimN r) × Fin (dimN r)) ⊕
  (Fin (r + 1) × Fin (dimN r) × Fin (dimN r) × Fin (dimN r)) ⊕
  (Fin (r + 1) × Fin (dimN r) × DistinctFinPair (dimN r)) ⊕
  (Fin (r + 1) × Fin (dimN r) × Fin (dimN r) × DistinctFinPair (dimN r)) ⊕
  (Fin (r + 1) × Fin (dimN r) × DistinctFinPair (dimN r) × DistinctFinPair (dimN r))

private def rawGateEquiv (r : ℕ) : RawGate r ≃ RawGateSum r where
  toFun
    | .const1 => Sum.inl 0
    | .constNeg1 => Sum.inl 1
    | .constInvFact => Sum.inl 2
    | .yTrace => Sum.inl 3
    | .pOfS => Sum.inl 4
    | .sTrace => Sum.inl 5
    | .qSum => Sum.inl 6
    | .tracePart => Sum.inl 7
    | .out => Sum.inl 8
    | .constNegC2 a => Sum.inr (Sum.inl (0, a))
    | .const1MinusS a => Sum.inr (Sum.inl (1, a))
    | .constS a => Sum.inr (Sum.inl (2, a))
    | .constMu a => Sum.inr (Sum.inl (3, a))
    | .yURow a => Sum.inr (Sum.inl (4, a))
    | .yVRow a => Sum.inr (Sum.inl (5, a))
    | .bTerm1 a => Sum.inr (Sum.inl (6, a))
    | .bDiag a => Sum.inr (Sum.inl (7, a))
    | .dNeg a => Sum.inr (Sum.inl (8, a))
    | .dBoolPure a => Sum.inr (Sum.inl (9, a))
    | .constQ k => Sum.inr (Sum.inr (Sum.inl (0, k)))
    | .constNegT k => Sum.inr (Sum.inr (Sum.inl (1, k)))
    | .sMinusT k => Sum.inr (Sum.inr (Sum.inl (2, k)))
    | .qTerm k => Sum.inr (Sum.inr (Sum.inl (3, k)))
    | .constLinL l => Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, l))))
    | .constNegLam l => Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, l))))
    | .bTerm2 p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
    | .xU a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, a, b))))))
    | .xV a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, a, b))))))
    | .uCopy a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, a, b))))))
    | .uSq a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, a, b))))))
    | .vCopy a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (4, a, b))))))
    | .dMinusC2 a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (5, a, b))))))
    | .yURowOrth a p =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, a, p)))))))
    | .yVRowOrth a p =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, a, p)))))))
    | .constGamma a l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, a, l))))))))
    | .gamma a l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, a, l))))))))
    | .vMul a l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, a, l))))))))
    | .vVal a l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, a, l))))))))
    | .uProd a l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (4, a, l))))))))
    | .uVal a l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (5, a, l))))))))
    | .intDeriv a l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (6, a, l))))))))
    | .zTerm a l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (7, a, l))))))))
    | .gammaTerm a l b =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (0, a, l, b)))))))))
    | .interp1 a l b =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (1, a, l, b)))))))))
    | .interp2 a l b =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (2, a, l, b)))))))))
    | .interpVal a l b =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (3, a, l, b)))))))))
    | .intDerivTerm a l b =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (4, a, l, b)))))))))
    | .rVal t i =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (t, i))))))))))
    | .mL t i l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl (0, t, i, l)))))))))))
    | .mR t i l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl (1, t, i, l)))))))))))
    | .mSq t i l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl (2, t, i, l)))))))))))
    | .rMul t i j =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl (3, t, i, j)))))))))))
    | .mMul t i j l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inl (t, i, j, l))))))))))))
    | .oVal t i p =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, i, p)))))))))))))
    | .oTerm1 t i j p =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, i, j, p))))))))))))))
    | .oTerm2 t i q p =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, i, q, p))))))))))))))
  invFun
    | Sum.inl k =>
        match k with
        | 0 => .const1 | 1 => .constNeg1 | 2 => .constInvFact | 3 => .yTrace
        | 4 => .pOfS | 5 => .sTrace | 6 => .qSum | 7 => .tracePart | _ => .out
    | Sum.inr (Sum.inl (k, a)) =>
        match k with
        | 0 => .constNegC2 a | 1 => .const1MinusS a | 2 => .constS a | 3 => .constMu a
        | 4 => .yURow a | 5 => .yVRow a | 6 => .bTerm1 a | 7 => .bDiag a
        | 8 => .dNeg a | _ => .dBoolPure a
    | Sum.inr (Sum.inr (Sum.inl (k, a))) =>
        match k with
        | 0 => .constQ a | 1 => .constNegT a | 2 => .sMinusT a | _ => .qTerm a
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, l)))) =>
        match k with
        | 0 => .constLinL l | _ => .constNegLam l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => .bTerm2 p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, a, b)))))) =>
        match k with
        | 0 => .xU a b | 1 => .xV a b | 2 => .uCopy a b
        | 3 => .uSq a b | 4 => .vCopy a b | _ => .dMinusC2 a b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, a, p))))))) =>
        match k with
        | 0 => .yURowOrth a p | _ => .yVRowOrth a p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, a, l)))))))) =>
        match k with
        | 0 => .constGamma a l | 1 => .gamma a l | 2 => .vMul a l | 3 => .vVal a l
        | 4 => .uProd a l | 5 => .uVal a l | 6 => .intDeriv a l | _ => .zTerm a l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (k, a, l, b))))))))) =>
        match k with
        | 0 => .gammaTerm a l b | 1 => .interp1 a l b | 2 => .interp2 a l b
        | 3 => .interpVal a l b | _ => .intDerivTerm a l b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (t, i)))))))))) => .rVal t i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl (k, t, a, b))))))))))) =>
        match k with
        | 0 => .mL t a b | 1 => .mR t a b | 2 => .mSq t a b | _ => .rMul t a b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inl (t, i, j, l)))))))))))) => .mMul t i j l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, i, p))))))))))))) => .oVal t i p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, i, j, p)))))))))))))) =>
        .oTerm1 t i j p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, i, q, p)))))))))))))) =>
        .oTerm2 t i q p
  left_inv g := by cases g <;> rfl
  right_inv x := by
    rcases x with k | ⟨k, a⟩ | ⟨k, a⟩ | ⟨k, l⟩ | p | ⟨k, a, b⟩ | ⟨k, a, p⟩ | ⟨k, a, l⟩ |
      ⟨k, a, l, b⟩ | ⟨t, i⟩ | ⟨k, t, a, b⟩ | ⟨t, i, j, l⟩ | ⟨t, i, p⟩ | ⟨t, i, j, p⟩ |
      ⟨t, i, q, p⟩
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · rfl
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · rfl
    · fin_cases k <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl

private noncomputable instance (r : ℕ) : Fintype (RawGate r) := by
  classical
  exact Fintype.ofEquiv (RawGateSum r) (rawGateEquiv r).symm

private lemma card_rawGate_le (r : ℕ) :
    Fintype.card (RawGate r) ≤ 64 * (r + 2) * (dimN r) ^ 6 := by
  let n := dimN r
  have hn2 : 2 ≤ n := dimN_ge_two r
  have hn1 : 1 ≤ n := by omega
  let z := zDim r
  let P := Fintype.card (DistinctFinPair n)
  have hP : P ≤ n ^ 2 := by
    calc Fintype.card (DistinctFinPair n)
        ≤ Fintype.card (Fin n × Fin n) := Fintype.card_subtype_le _
      _ = n ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
  have hz : z ≤ 2 * n ^ 2 := by
    change n * (n + 1) + 1 ≤ 2 * n ^ 2
    nlinarith
  have hp1 : n ≤ n ^ 6 := by simpa using Nat.pow_le_pow_right hn1 (by decide : 1 ≤ 6)
  have hp2 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn1 (by decide : 2 ≤ 6)
  have hp3 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn1 (by decide : 3 ≤ 6)
  have hp4 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn1 (by decide : 4 ≤ 6)
  have hp5 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn1 (by decide : 5 ≤ 6)
  have hlow : 9 + 10 * n + 4 * (n + 1) ≤ 11 * n ^ 2 := by nlinarith
  have hnp : n * P ≤ n ^ 3 := by
    calc n * P ≤ n * n ^ 2 := Nat.mul_le_mul_left n hP
      _ = n ^ 3 := by ring
  have hnz : n * z ≤ 2 * n ^ 3 := by
    calc n * z ≤ n * (2 * n ^ 2) := Nat.mul_le_mul_left n hz
      _ = 2 * n ^ 3 := by ring
  have hn2z : n * (z * n) ≤ 2 * n ^ 4 := by
    calc n * (z * n) = (n * z) * n := by ring
      _ ≤ (2 * n ^ 3) * n := Nat.mul_le_mul_right n hnz
      _ = 2 * n ^ 4 := by ring
  have hn2p : n * (n * P) ≤ n ^ 4 := by
    calc n * (n * P) ≤ n * n ^ 3 := Nat.mul_le_mul_left n hnp
      _ = n ^ 4 := by ring
  have hnp2 : n * (P * P) ≤ n ^ 5 := by
    have hP2 : P * P ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul hP hP
    calc n * (P * P) ≤ n * (n ^ 2 * n ^ 2) := Nat.mul_le_mul_left n hP2
      _ = n ^ 5 := by ring
  rw [Fintype.card_congr (rawGateEquiv r)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  change 9 + (10 * n + (4 * (n + 1) + (2 * z + (P + (6 * (n * n) +
    (2 * (n * P) + (8 * (n * z) + (5 * (n * (z * n)) +
    ((r + 1) * n + (4 * ((r + 1) * (n * n)) + ((r + 1) * (n * (n * n)) +
    ((r + 1) * (n * P) + ((r + 1) * (n * (n * P)) + (r + 1) * (n * (P * P))))))))))))))) ≤
    64 * (r + 2) * n ^ 6
  have hnn : n * n = n ^ 2 := by ring
  have hnnn : n * (n * n) = n ^ 3 := by ring
  have hbase :
      9 + 10 * n + 4 * (n + 1) + 2 * z + P + 6 * (n * n) +
        2 * (n * P) + 8 * (n * z) + 5 * (n * (z * n)) ≤ 50 * n ^ 6 := by
    nlinarith
  have hlay_unit :
      n + 4 * (n * n) + n * (n * n) + n * P + n * (n * P) + n * (P * P) ≤ 9 * n ^ 6 := by
    nlinarith
  have hlay :
      (r + 1) * (n + 4 * (n * n) + n * (n * n) + n * P + n * (n * P) + n * (P * P)) ≤
        (r + 1) * (9 * n ^ 6) :=
    Nat.mul_le_mul_left (r + 1) hlay_unit
  nlinarith

private noncomputable def rawLabel (r : ℕ) :
    RawGate r → GateLabel (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ
  | .const1 => .const 1
  | .constNeg1 => .const (-1)
  | .constInvFact => .const ((Nat.factorial (dimN r + 1) : ℚ)⁻¹)
  | .constNegC2 c => .const (- ((c.1 + 2 : ℕ) : ℚ))
  | .const1MinusS s => .const (1 - (s.1 : ℚ))
  | .constS s => .const (s.1 : ℚ)
  | .constMu s => .const (muWeight (dimN r) s)
  | .constQ k => .const ((-1 : ℚ) ^ k.1 * (Nat.factorial k.1 : ℚ))
  | .constNegT t => .const (- (t.1 : ℚ))
  | .constLinL l => .const (l.1 : ℚ)
  | .constNegLam l => .const (- lamWeight (dimN r) l)
  | .constGamma a l =>
      .const ((l.1 : ℚ) ^ (a.1 + 2) * ((Nat.factorial (a.1 + 2) : ℚ)⁻¹))
  | .xU i j => .var (Sum.inl (false, i, j))
  | .xV j i => .var (Sum.inl (true, j, i))
  | .yTrace => .var (Sum.inr .trace)
  | .yURow i => .var (Sum.inr (.uRow i))
  | .yVRow j => .var (Sum.inr (.vRow j))
  | .yURowOrth i q => .var (Sum.inr (.uRowOrth i q))
  | .yVRowOrth j p => .var (Sum.inr (.vRowOrth j p))
  | .uCopy _ _ | .uSq _ _ | .vCopy _ _ => .mul
  | .bTerm1 _ | .bTerm2 _ | .dNeg _ => .mul
  | .bDiag _ | .dBoolPure _ | .dMinusC2 _ _ => .add
  | .gammaTerm _ _ _ | .vMul _ _ | .uProd _ _ => .mul
  | .gamma _ _ | .vVal _ _ | .uVal _ _ => .add
  | .interp1 _ _ _ | .interp2 _ _ _ | .intDerivTerm _ _ _ | .zTerm _ _ => .mul
  | .interpVal _ _ _ | .intDeriv _ _ | .pOfS => .add
  | .sTrace | .sMinusT _ | .qSum | .out => .add
  | .qTerm _ | .tracePart => .mul
  | .rVal _ _ | .mL _ _ _ | .oVal _ _ _ => .add
  | .mR _ _ _ | .mSq _ _ _ | .rMul _ _ _ | .mMul _ _ _ _ | .oTerm1 _ _ _ _ | .oTerm2 _ _ _ _ =>
      .mul

private def prevLayer {r : ℕ} (t : Fin (r + 1)) : Fin (r + 1) :=
  ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩

private def lastLayer (r : ℕ) : Fin (r + 1) :=
  ⟨r, Nat.lt_succ_self r⟩

private noncomputable def rawChildren (r : ℕ) : RawGate r → Finset (RawGate r)
  | .const1 | .constNeg1 | .constInvFact => ∅
  | .constNegC2 _ | .const1MinusS _ | .constS _ | .constMu _ => ∅
  | .constQ _ | .constNegT _ | .constLinL _ | .constNegLam _ | .constGamma _ _ => ∅
  | .xU _ _ | .xV _ _ | .yTrace | .yURow _ | .yVRow _ | .yURowOrth _ _ | .yVRowOrth _ _ => ∅
  | .uCopy i j => {.const1, .xU i j}
  | .uSq i j => {.xU i j, .uCopy i j}
  | .vCopy j i => {.const1, .xV j i}
  | .mMul t i j l =>
      if t.1 = 0 then {.xU i j, .xV j l}
      else {.mL (prevLayer t) i j, .mR (prevLayer t) j l}
  | .mL t i l =>
      Finset.univ.image (fun j : Fin (dimN r) => .mMul t i j l)
  | .mR t i l => {.const1, .mL t i l}
  | .mSq t i l => {.mL t i l, .mR t i l}
  | .rMul t i j =>
      if t.1 = 0 then {.xU i j, .yVRow j}
      else {.mL (prevLayer t) i j, .rVal (prevLayer t) j}
  | .rVal t i =>
      insert (if t.1 = 0 then .yURow i else .rVal (prevLayer t) i)
        (Finset.univ.image (fun j : Fin (dimN r) => .rMul t i j))
  | .oTerm1 t i j p =>
      if t.1 = 0 then {.uSq i j, .yVRowOrth j p}
      else {.mSq (prevLayer t) i j, .oVal (prevLayer t) j p}
  | .oTerm2 t i q p =>
      if t.1 = 0 then {.yURowOrth i q, .xV q.1.1 p.1.1, .vCopy q.1.2 p.1.2}
      else {.oVal (prevLayer t) i q, .mL (prevLayer t) q.1.1 p.1.1, .mR (prevLayer t) q.1.2 p.1.2}
  | .oVal t i p =>
      (Finset.univ.image (fun j : Fin (dimN r) => .oTerm1 t i j p)) ∪
      (Finset.univ.image (fun q : DistinctFinPair (dimN r) => .oTerm2 t i q p))
  | .bTerm1 i => {.mL (lastLayer r) i i, .rVal (lastLayer r) i}
  | .bTerm2 p => {.constNeg1, .oVal (lastLayer r) p.1.1 p}
  | .bDiag i =>
      insert (.bTerm1 i)
        (((Finset.univ : Finset (DistinctFinPair (dimN r))).filter
          (fun p => p.1.1 = i)).image .bTerm2)
  | .dNeg i => {.constNeg1, .mL (lastLayer r) i i}
  | .dBoolPure i => {.mSq (lastLayer r) i i, .dNeg i}
  | .dMinusC2 i c => {.mL (lastLayer r) i i, .constNegC2 c}
  | .gammaTerm i l a =>
      insert (.constGamma a l)
        (((Finset.univ : Finset (Fin (dimN r))).filter (fun c => c.1 < a.1)).image (.dMinusC2 i))
  | .gamma i l =>
      Finset.univ.image (fun a : Fin (dimN r) => .gammaTerm i l a)
  | .vMul i l => {.constLinL l, .mL (lastLayer r) i i}
  | .vVal i l => {.const1, .vMul i l}
  | .uProd i l => {.dBoolPure i, .gamma i l}
  | .uVal i l => {.vVal i l, .uProd i l}
  | .interp1 j l s => {.const1MinusS s, .vVal j l}
  | .interp2 j l s => {.constS s, .uVal j l}
  | .interpVal j l s => {.interp1 j l s, .interp2 j l s}
  | .intDerivTerm i l s =>
      insert (.constMu s)
        ((Finset.univ.erase i).image (fun j : Fin (dimN r) => .interpVal j l s))
  | .intDeriv i l =>
      Finset.univ.image (fun s : Fin (dimN r) => .intDerivTerm i l s)
  | .zTerm i l => {.constNegLam l, .bDiag i, .gamma i l, .intDeriv i l}
  | .pOfS =>
      (Finset.univ : Finset (Fin (dimN r) × Fin (zDim r))).image (fun p => .zTerm p.1 p.2)
  | .sTrace =>
      Finset.univ.image (fun i : Fin (dimN r) => .mL (lastLayer r) i i)
  | .sMinusT t => {.sTrace, .constNegT t}
  | .qTerm k =>
      insert (.constQ k)
        (((Finset.univ : Finset (Fin (dimN r + 1))).filter (fun t => k.1 < t.1)).image .sMinusT)
  | .qSum =>
      Finset.univ.image (fun k : Fin (dimN r + 1) => .qTerm k)
  | .tracePart => {.constInvFact, .qSum, .yTrace}
  | .out => {.pOfS, .tracePart}

private def topRank {r : ℕ} : RawGate r → ℕ
  | .const1 | .constNeg1 | .constInvFact => 0
  | .constNegC2 _ | .const1MinusS _ | .constS _ | .constMu _ => 0
  | .constQ _ | .constNegT _ | .constLinL _ | .constNegLam _ | .constGamma _ _ => 0
  | .xU _ _ | .xV _ _ | .yTrace | .yURow _ | .yVRow _ | .yURowOrth _ _ | .yVRowOrth _ _ => 0
  | .uCopy _ _ | .vCopy _ _ => 1
  | .uSq _ _ => 2
  | .mMul t _ _ _ | .rMul t _ _ | .oTerm1 t _ _ _ | .oTerm2 t _ _ _ => 6 * t.1 + 3
  | .mL t _ _ | .rVal t _ | .oVal t _ _ => 6 * t.1 + 4
  | .mR t _ _ => 6 * t.1 + 5
  | .mSq t _ _ => 6 * t.1 + 6
  | .bTerm1 _ | .bTerm2 _ | .dNeg _ | .dMinusC2 _ _ | .vMul _ _ | .sTrace => 6 * r + 7
  | .bDiag _ | .dBoolPure _ | .gammaTerm _ _ _ | .vVal _ _ | .sMinusT _ => 6 * r + 8
  | .gamma _ _ | .qTerm _ => 6 * r + 9
  | .uProd _ _ | .qSum => 6 * r + 10
  | .uVal _ _ | .tracePart => 6 * r + 11
  | .interp1 _ _ _ | .interp2 _ _ _ => 6 * r + 12
  | .interpVal _ _ _ => 6 * r + 13
  | .intDerivTerm _ _ _ => 6 * r + 14
  | .intDeriv _ _ => 6 * r + 15
  | .zTerm _ _ => 6 * r + 16
  | .pOfS => 6 * r + 17
  | .out => 6 * r + 18

private lemma topRank_lt_of_mem_rawChildren {r : ℕ} {w g : RawGate r}
    (hw : w ∈ rawChildren r g) :
    topRank w < topRank g := by
  cases g with
  | const1 | constNeg1 | constInvFact | constNegC2 _ | const1MinusS _ | constS _ | constMu _
  | constQ _ | constNegT _ | constLinL _ | constNegLam _ | constGamma _ _
  | xU _ _ | xV _ _ | yTrace | yURow _ | yVRow _ | yURowOrth _ _ | yVRowOrth _ _ =>
      simp [rawChildren] at hw
  | uCopy _ _ | uSq _ _ | vCopy _ _ =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [topRank]
  | mMul t _ _ _ | rMul t _ _ | oTerm1 t _ _ _ =>
      dsimp only [rawChildren] at hw
      split_ifs at hw with ht0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [topRank]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> (simp [topRank, prevLayer]; omega)
  | oTerm2 t _ _ _ =>
      dsimp only [rawChildren] at hw
      split_ifs at hw with ht0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simp [topRank]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> (simp [topRank, prevLayer]; omega)
  | mL t _ _ =>
      simp only [rawChildren, Finset.mem_image] at hw
      rcases hw with ⟨_, _, rfl⟩
      simp [topRank]
  | mR t _ _ | mSq t _ _ =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [topRank]
  | rVal t _ =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | ⟨_, _, rfl⟩
      · by_cases ht0 : t.1 = 0
        · simp only [ht0, ↓reduceIte, topRank]; omega
        · have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht0
          simp only [ht0, ↓reduceIte, topRank, prevLayer]
          omega
      · simp [topRank]
  | oVal t _ _ =>
      simp only [rawChildren, Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [topRank]
  | bTerm1 _ | bTerm2 _ | dNeg _ | dBoolPure _ | dMinusC2 _ _ | vMul _ _ | vVal _ _
  | uProd _ _ | uVal _ _ | interp1 _ _ _ | interp2 _ _ _ | interpVal _ _ _ | sMinusT _
  | out =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [topRank, lastLayer]
  | tracePart =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp [topRank]
  | zTerm _ _ =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [topRank]
  | bDiag _ | gammaTerm _ _ _ | intDerivTerm _ _ _ | qTerm _ =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | ⟨_, _, rfl⟩ <;> simp [topRank]
  | gamma _ _ | intDeriv _ _ | pOfS | sTrace | qSum =>
      simp only [rawChildren, Finset.mem_image] at hw
      rcases hw with ⟨_, _, rfl⟩
      simp [topRank, lastLayer]

private lemma rawChildren_nonempty_of_not_isInput {r : ℕ} (g : RawGate r)
    (h : (rawLabel r g).isInput = false) :
    (rawChildren r g).Nonempty := by
  let i0 : Fin (dimN r) := ⟨0, dimN_pos r⟩
  let l0 : Fin (zDim r) := ⟨0, zDim_pos r⟩
  let k0 : Fin (dimN r + 1) := ⟨0, Nat.succ_pos _⟩
  cases g with
  | const1 | constNeg1 | constInvFact | constNegC2 _ | const1MinusS _ | constS _ | constMu _
  | constQ _ | constNegT _ | constLinL _ | constNegLam _ | constGamma _ _
  | xU _ _ | xV _ _ | yTrace | yURow _ | yVRow _ | yURowOrth _ _ | yVRowOrth _ _ =>
      simp [rawLabel, GateLabel.isInput] at h
  | uCopy _ _ | uSq _ _ | vCopy _ _ | mR _ _ _ | mSq _ _ _
  | bTerm1 _ | bTerm2 _ | dNeg _ | dBoolPure _ | dMinusC2 _ _
  | vMul _ _ | vVal _ _ | uProd _ _ | uVal _ _
  | interp1 _ _ _ | interp2 _ _ _ | interpVal _ _ _
  | zTerm _ _ | sMinusT _ | tracePart | out =>
      simp only [rawChildren]
      exact Finset.insert_nonempty _ _
  | mMul t _ _ _ | rMul t _ _ | oTerm1 t _ _ _ | oTerm2 t _ _ _ =>
      dsimp only [rawChildren]
      split_ifs <;> exact Finset.insert_nonempty _ _
  | rVal _ _ | bDiag _ | gammaTerm _ _ _ | intDerivTerm _ _ _ | qTerm _ =>
      simp only [rawChildren]
      exact Finset.insert_nonempty _ _
  | mL t i l =>
      exact ⟨.mMul t i i0 l, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
  | oVal t i p =>
      exact ⟨.oTerm1 t i i0 p,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩)⟩
  | gamma i l =>
      exact ⟨.gammaTerm i l i0, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
  | intDeriv i l =>
      exact ⟨.intDerivTerm i l i0, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
  | pOfS =>
      exact ⟨.zTerm i0 l0, Finset.mem_image.mpr ⟨(i0, l0), Finset.mem_univ _, rfl⟩⟩
  | sTrace =>
      exact ⟨.mL (lastLayer r) i0 i0, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
  | qSum =>
      exact ⟨.qTerm k0, Finset.mem_image.mpr ⟨k0, Finset.mem_univ _, rfl⟩⟩

private lemma rawChildren_eq_empty_iff_isInput {r : ℕ} (g : RawGate r) :
    rawChildren r g = ∅ ↔ (rawLabel r g).isInput = true := by
  constructor
  · intro hemp
    by_contra hnot
    have hfalse : (rawLabel r g).isInput = false := by
      cases h : (rawLabel r g).isInput
      · rfl
      · exact absurd h hnot
    obtain ⟨w, hw⟩ := rawChildren_nonempty_of_not_isInput g hfalse
    rw [hemp] at hw
    exact Finset.notMem_empty w hw
  · intro hin
    cases g <;> simp [rawLabel, GateLabel.isInput, rawChildren] at hin ⊢

private def midPerm {r : ℕ} (π : BipSymGroup (dimN r)) (t : Fin (r + 1)) :
    Equiv.Perm (Fin (dimN r)) :=
  if t.1 = 0 then π.2 else π.1

private def bipSymInv {n : ℕ} (π : BipSymGroup n) : BipSymGroup n :=
  (π.1.symm, π.2.symm)

@[simp]
private lemma midPerm_inv_apply {r : ℕ} (π : BipSymGroup (dimN r)) (t : Fin (r + 1))
    (j : Fin (dimN r)) :
    midPerm (bipSymInv π) t (midPerm π t j) = j := by
  dsimp only [midPerm, bipSymInv]
  split_ifs <;> simp

@[simp]
private lemma midPerm_apply_inv {r : ℕ} (π : BipSymGroup (dimN r)) (t : Fin (r + 1))
    (j : Fin (dimN r)) :
    midPerm π t (midPerm (bipSymInv π) t j) = j := by
  dsimp only [midPerm, bipSymInv]
  split_ifs <;> simp

private def rawAct {r : ℕ} (π : BipSymGroup (dimN r)) : RawGate r → RawGate r
  | .const1 => .const1
  | .constNeg1 => .constNeg1
  | .constInvFact => .constInvFact
  | .yTrace => .yTrace
  | .pOfS => .pOfS
  | .sTrace => .sTrace
  | .qSum => .qSum
  | .tracePart => .tracePart
  | .out => .out
  | .constNegC2 c => .constNegC2 c
  | .const1MinusS s => .const1MinusS s
  | .constS s => .constS s
  | .constMu s => .constMu s
  | .yURow i => .yURow (π.1 i)
  | .yVRow j => .yVRow (π.2 j)
  | .bTerm1 i => .bTerm1 (π.1 i)
  | .bDiag i => .bDiag (π.1 i)
  | .dNeg i => .dNeg (π.1 i)
  | .dBoolPure i => .dBoolPure (π.1 i)
  | .constQ k => .constQ k
  | .constNegT t => .constNegT t
  | .sMinusT t => .sMinusT t
  | .qTerm k => .qTerm k
  | .constLinL l => .constLinL l
  | .constNegLam l => .constNegLam l
  | .bTerm2 p => .bTerm2 (actDistinctPair π.1 p)
  | .xU i j => .xU (π.1 i) (π.2 j)
  | .xV j i => .xV (π.2 j) (π.1 i)
  | .uCopy i j => .uCopy (π.1 i) (π.2 j)
  | .uSq i j => .uSq (π.1 i) (π.2 j)
  | .vCopy j i => .vCopy (π.2 j) (π.1 i)
  | .dMinusC2 i c => .dMinusC2 (π.1 i) c
  | .yURowOrth i q => .yURowOrth (π.1 i) (actDistinctPair π.2 q)
  | .yVRowOrth j p => .yVRowOrth (π.2 j) (actDistinctPair π.1 p)
  | .constGamma a l => .constGamma a l
  | .gamma i l => .gamma (π.1 i) l
  | .vMul i l => .vMul (π.1 i) l
  | .vVal i l => .vVal (π.1 i) l
  | .uProd i l => .uProd (π.1 i) l
  | .uVal i l => .uVal (π.1 i) l
  | .intDeriv i l => .intDeriv (π.1 i) l
  | .zTerm i l => .zTerm (π.1 i) l
  | .gammaTerm i l a => .gammaTerm (π.1 i) l a
  | .interp1 j l s => .interp1 (π.1 j) l s
  | .interp2 j l s => .interp2 (π.1 j) l s
  | .interpVal j l s => .interpVal (π.1 j) l s
  | .intDerivTerm i l s => .intDerivTerm (π.1 i) l s
  | .rVal t i => .rVal t (π.1 i)
  | .mL t i l => .mL t (π.1 i) (π.1 l)
  | .mR t i l => .mR t (π.1 i) (π.1 l)
  | .mSq t i l => .mSq t (π.1 i) (π.1 l)
  | .rMul t i j => .rMul t (π.1 i) (midPerm π t j)
  | .mMul t i j l => .mMul t (π.1 i) (midPerm π t j) (π.1 l)
  | .oVal t i p => .oVal t (π.1 i) (actDistinctPair π.1 p)
  | .oTerm1 t i j p => .oTerm1 t (π.1 i) (midPerm π t j) (actDistinctPair π.1 p)
  | .oTerm2 t i q p =>
      .oTerm2 t (π.1 i) (actDistinctPair (midPerm π t) q) (actDistinctPair π.1 p)

private lemma rawAct_inv_apply {r : ℕ} (π : BipSymGroup (dimN r)) (g : RawGate r) :
    rawAct (bipSymInv π) (rawAct π g) = g := by
  have hmidP : ∀ (t : Fin (r + 1)) (q : DistinctFinPair (dimN r)),
      actDistinctPair (midPerm (bipSymInv π) t) (actDistinctPair (midPerm π t) q) = q := by
    intro t q
    dsimp only [midPerm, bipSymInv]
    split_ifs <;> simp
  have hf1 : ∀ x, (bipSymInv π).1 (π.1 x) = x := fun x => π.1.symm_apply_apply x
  have hf2 : ∀ x, (bipSymInv π).2 (π.2 x) = x := fun x => π.2.symm_apply_apply x
  have hp1 : ∀ p, actDistinctPair (bipSymInv π).1 (actDistinctPair π.1 p) = p :=
    fun p => actDistinctPair_symm_apply π.1 p
  have hp2 : ∀ p, actDistinctPair (bipSymInv π).2 (actDistinctPair π.2 p) = p :=
    fun p => actDistinctPair_symm_apply π.2 p
  cases g <;> simp [rawAct, hf1, hf2, hp1, hp2, hmidP]

private lemma rawAct_apply_inv {r : ℕ} (π : BipSymGroup (dimN r)) (g : RawGate r) :
    rawAct π (rawAct (bipSymInv π) g) = g := by
  have hmidP : ∀ (t : Fin (r + 1)) (q : DistinctFinPair (dimN r)),
      actDistinctPair (midPerm π t) (actDistinctPair (midPerm (bipSymInv π) t) q) = q := by
    intro t q
    dsimp only [midPerm, bipSymInv]
    split_ifs <;> simp
  have hf1 : ∀ x, π.1 ((bipSymInv π).1 x) = x := fun x => π.1.apply_symm_apply x
  have hf2 : ∀ x, π.2 ((bipSymInv π).2 x) = x := fun x => π.2.apply_symm_apply x
  have hp1 : ∀ p, actDistinctPair π.1 (actDistinctPair (bipSymInv π).1 p) = p :=
    fun p => actDistinctPair_apply_symm π.1 p
  have hp2 : ∀ p, actDistinctPair π.2 (actDistinctPair (bipSymInv π).2 p) = p :=
    fun p => actDistinctPair_apply_symm π.2 p
  cases g <;> simp [rawAct, hf1, hf2, hp1, hp2, hmidP]

private lemma rawLabel_rawAct {r : ℕ} (π : BipSymGroup (dimN r)) (g : RawGate r) :
    rawLabel r (rawAct π g) =
      (rawLabel r g).mapVar (Sum.map (bipActVar π) (bijTraceActAxiom π)) := by
  cases g <;> rfl

private lemma rawChildren_rawAct_imp {r : ℕ} (π : BipSymGroup (dimN r))
    {w g : RawGate r} (hw : w ∈ rawChildren r g) :
    rawAct π w ∈ rawChildren r (rawAct π g) := by
  cases g with
  | const1 | constNeg1 | constInvFact | constNegC2 _ | const1MinusS _ | constS _ | constMu _
  | constQ _ | constNegT _ | constLinL _ | constNegLam _ | constGamma _ _
  | xU _ _ | xV _ _ | yTrace | yURow _ | yVRow _ | yURowOrth _ _ | yVRowOrth _ _ =>
      simp [rawChildren] at hw
  | uCopy _ _ | uSq _ _ | vCopy _ _ | mR _ _ _ | mSq _ _ _
  | bTerm1 _ | bTerm2 _ | dNeg _ | dBoolPure _ | dMinusC2 _ _
  | vMul _ _ | vVal _ _ | uProd _ _ | uVal _ _
  | interp1 _ _ _ | interp2 _ _ _ | interpVal _ _ _
  | sMinusT _ | out =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [rawAct, rawChildren, actDistinctPair]
  | tracePart =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp [rawAct, rawChildren]
  | zTerm _ _ =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [rawAct, rawChildren]
  | mMul t i j l | rMul t i j | oTerm1 t i j _ =>
      dsimp only [rawChildren, rawAct] at hw ⊢
      by_cases ht0 : t.1 = 0
      · have hmid : midPerm π t = π.2 := by simp [midPerm, ht0]
        simp only [ht0, ↓reduceIte, hmid, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl <;> simp
      · have hmid : midPerm π t = π.1 := by simp [midPerm, ht0]
        simp only [ht0, ↓reduceIte, hmid, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl <;> simp
  | oTerm2 t i q p =>
      dsimp only [rawChildren, rawAct] at hw ⊢
      by_cases ht0 : t.1 = 0
      · have hmid : midPerm π t = π.2 := by simp [midPerm, ht0]
        simp only [ht0, ↓reduceIte, hmid, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl | rfl <;> simp [actDistinctPair]
      · have hmid : midPerm π t = π.1 := by simp [midPerm, ht0]
        simp only [ht0, ↓reduceIte, hmid, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl | rfl <;> simp [actDistinctPair]
  | mL t i l =>
      simp only [rawChildren, rawAct, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨j, rfl⟩
      exact ⟨midPerm π t j, rfl⟩
  | rVal t i =>
      simp only [rawChildren, rawAct, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and] at hw ⊢
      rcases hw with rfl | ⟨j, rfl⟩
      · left; split_ifs <;> rfl
      · exact Or.inr ⟨midPerm π t j, rfl⟩
  | oVal t i p =>
      simp only [rawChildren, rawAct, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨j, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨midPerm π t j, rfl⟩
      · exact Or.inr ⟨actDistinctPair (midPerm π t) q, rfl⟩
  | bDiag i =>
      simp only [rawChildren, rawAct, Finset.mem_insert, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with rfl | ⟨p, hp, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨actDistinctPair π.1 p, ?_, rfl⟩
        simp [actDistinctPair, hp]
  | gammaTerm i l a =>
      simp only [rawChildren, rawAct, Finset.mem_insert, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with rfl | ⟨c, hc, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c, hc, rfl⟩
  | gamma i l =>
      simp only [rawChildren, rawAct, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  | intDerivTerm i l s =>
      simp only [rawChildren, rawAct, Finset.mem_insert, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      rcases hw with rfl | ⟨j, hj, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨π.1 j, π.1.injective.ne hj, rfl⟩
  | intDeriv i l =>
      simp only [rawChildren, rawAct, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨s, rfl⟩
      exact ⟨s, rfl⟩
  | pOfS =>
      simp only [rawChildren, rawAct, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨⟨i, l⟩, rfl⟩
      exact ⟨(π.1 i, l), rfl⟩
  | sTrace =>
      simp only [rawChildren, rawAct, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨i, rfl⟩
      exact ⟨π.1 i, rfl⟩
  | qTerm k =>
      simp only [rawChildren, rawAct, Finset.mem_insert, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with rfl | ⟨t, ht, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, ht, rfl⟩
  | qSum =>
      simp only [rawChildren, rawAct, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨k, rfl⟩
      exact ⟨k, rfl⟩

private lemma mem_rawChildren_rawAct {r : ℕ} (π : BipSymGroup (dimN r)) (w g : RawGate r) :
    rawAct π w ∈ rawChildren r (rawAct π g) ↔ w ∈ rawChildren r g := by
  constructor
  · intro h
    have h' := rawChildren_rawAct_imp (bipSymInv π) h
    simpa [rawAct_inv_apply π] using h'
  · exact rawChildren_rawAct_imp π

private def rawEdge (r : ℕ) (w g : RawGate r) : Prop :=
  w ∈ rawChildren r g

private abbrev ReachableGate (r : ℕ) : Type :=
  {g : RawGate r // Relation.ReflTransGen (rawEdge r) g .out}

private noncomputable instance (r : ℕ) : DecidableEq (ReachableGate r) :=
  Classical.typeDecidableEq (ReachableGate r)

private noncomputable instance (r : ℕ) : Fintype (ReachableGate r) := by
  classical
  exact Subtype.fintype _

private lemma topRank_lt_of_transGen {r : ℕ} {a b : RawGate r}
    (h : Relation.TransGen (rawEdge r) a b) :
    topRank a < topRank b := by
  induction h with
  | single h1 => exact topRank_lt_of_mem_rawChildren h1
  | tail _ h2 ih => exact Nat.lt_trans ih (topRank_lt_of_mem_rawChildren h2)

private lemma topRank_le_of_reflTransGen {r : ℕ} {a b : RawGate r}
    (h : Relation.ReflTransGen (rawEdge r) a b) :
    topRank a ≤ topRank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ h2 ih =>
      exact le_of_lt (Nat.lt_of_le_of_lt ih (topRank_lt_of_mem_rawChildren h2))

private noncomputable def reachWires (r : ℕ) : Finset (ReachableGate r × ReachableGate r) :=
  @Finset.filter _ (fun p : ReachableGate r × ReachableGate r => rawEdge r p.1.1 p.2.1)
    (Classical.decPred _) Finset.univ

private lemma mem_reachWires {r : ℕ} (u v : ReachableGate r) :
    (u, v) ∈ reachWires r ↔ rawEdge r u.1 v.1 := by
  unfold reachWires
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  simp

private def reachOut (r : ℕ) : ReachableGate r :=
  ⟨.out, Relation.ReflTransGen.refl⟩

/-- The pruned `O(log n)`-depth `(Sym_n × Sym_n)`-symmetric `y`-linear algebraic circuit refuting
`bijTraceAxiom r` (`n = 2^{r + 1}`). -/
private noncomputable def bijTraceCircuit (r : ℕ) :
    AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ where
  Gate := ReachableGate r
  wires := reachWires r
  label g := rawLabel r g.1
  output := reachOut r
  acyclic := by
    intro g hcyc
    have hraw : ∀ {a b : ReachableGate r},
        Relation.TransGen (fun x y => (x, y) ∈ reachWires r) a b →
        Relation.TransGen (rawEdge r) a.1 b.1 := by
      intro a b h
      induction h with
      | single h1 => exact Relation.TransGen.single ((mem_reachWires _ _).mp h1)
      | tail _ h2 ih => exact Relation.TransGen.tail ih ((mem_reachWires _ _).mp h2)
    exact Nat.lt_irrefl _ (topRank_lt_of_transGen (hraw hcyc))
  label_iff_inDeg := by
    intro g
    rw [← rawChildren_eq_empty_iff_isInput g.1, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hno w hw
      have hwR : Relation.ReflTransGen (rawEdge r) w .out :=
        Relation.ReflTransGen.head hw g.2
      exact hno ⟨w, hwR⟩ ((mem_reachWires ⟨w, hwR⟩ g).mpr hw)
    · intro hno x hx
      exact hno x.1 ((mem_reachWires x g).mp hx)
  unique_output := by
    intro g
    constructor
    · intro hno
      rcases g.2.cases_head with hEq | ⟨c, hgc, hcR⟩
      · exact Subtype.ext hEq
      · exfalso
        exact hno ⟨c, hcR⟩ ((mem_reachWires g ⟨c, hcR⟩).mpr hgc)
    · rintro rfl v hv
      have hedge : rawEdge r .out v.1 := (mem_reachWires (reachOut r) v).mp hv
      have h1 : topRank (r := r) .out < topRank v.1 := topRank_lt_of_mem_rawChildren hedge
      have h2 : topRank v.1 ≤ topRank (r := r) .out := topRank_le_of_reflTransGen v.2
      omega
  connected := by
    intro ⟨w, hw⟩
    induction hw using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a c hac hcR ih =>
        refine Relation.ReflTransGen.head (b := ⟨c, hcR⟩) ?_ ih
        exact Or.inl ((mem_reachWires ⟨a, Relation.ReflTransGen.head hac hcR⟩ ⟨c, hcR⟩).mpr hac)

private lemma bijTraceCircuit_size_le (r : ℕ) :
    (bijTraceCircuit r).size ≤ 64 * (r + 2) * (dimN r) ^ 6 := by
  classical
  unfold AlgebraicCircuit.size bijTraceCircuit
  dsimp only
  have hsub : Fintype.card (ReachableGate r) ≤ Fintype.card (RawGate r) := by
    convert Fintype.card_subtype_le
      (fun g : RawGate r => Relation.ReflTransGen (rawEdge r) g .out)
  exact le_trans hsub (card_rawGate_le r)

private lemma gateDepth_bijTraceCircuit_le (r : ℕ) (g : (bijTraceCircuit r).Gate) :
    gateDepth (bijTraceCircuit r) g ≤ topRank g.1 := by
  let C := bijTraceCircuit r
  refine C.wires_wf.induction (C := fun a => gateDepth C a ≤ topRank a.1) g fun a ih => ?_
  rw [gateDepth_eq C a, Finset.sup_le_iff]
  intro u _
  have huW : (u.1, a) ∈ C.wires := (C.mem_inChildren u.1 a).mp u.2
  have hraw : rawEdge r u.1.1 a.1 := (mem_reachWires u.1 a).mp huW
  have hlt : topRank u.1.1 < topRank a.1 := topRank_lt_of_mem_rawChildren hraw
  have hih : gateDepth C u.1 ≤ topRank u.1.1 := ih u.1 huW
  omega

private lemma bijTraceCircuit_depth_le (r : ℕ) :
    circuitDepth (bijTraceCircuit r) ≤ 12 * r + 32 := by
  unfold circuitDepth
  have hle := gateDepth_bijTraceCircuit_le r (bijTraceCircuit r).output
  have hout : ((bijTraceCircuit r).output).1 = RawGate.out := rfl
  rw [hout] at hle
  dsimp only [topRank] at hle
  omega

private lemma reachable_rawAct {r : ℕ} (π : BipSymGroup (dimN r)) {g : RawGate r}
    (hg : Relation.ReflTransGen (rawEdge r) g .out) :
    Relation.ReflTransGen (rawEdge r) (rawAct π g) .out := by
  induction hg using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a c hac _ ih =>
      exact Relation.ReflTransGen.head (rawChildren_rawAct_imp π hac) ih

private lemma bijTraceCircuit_symmetric (r : ℕ) (π : BipSymGroup (dimN r)) :
    (bijTraceCircuit r).ExtendsToAutomorphism
      (Sum.map (bipActVar π) (bijTraceActAxiom π)) := by
  let σ : Equiv.Perm (ReachableGate r) :=
    { toFun := fun g => ⟨rawAct π g.1, reachable_rawAct π g.2⟩
      invFun := fun g => ⟨rawAct (bipSymInv π) g.1, reachable_rawAct (bipSymInv π) g.2⟩
      left_inv := fun g => Subtype.ext (rawAct_inv_apply π g.1)
      right_inv := fun g => Subtype.ext (rawAct_apply_inv π g.1) }
  refine ⟨σ, ?_, ?_⟩
  · intro (x : ReachableGate r) (y : ReachableGate r)
    change (σ x, σ y) ∈ reachWires r ↔ (x, y) ∈ reachWires r
    rw [mem_reachWires (σ x) (σ y), mem_reachWires x y]
    exact mem_rawChildren_rawAct π x.1 y.1
  · intro g
    exact rawLabel_rawAct π g.1

/-! ## 5. Symbolic evaluation of `bijTraceCircuit`, `y`-linearity, and `C(x, f) = 1` -/

private noncomputable def rawEval (r : ℕ) :
    RawGate r → MvPolynomial (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ :=
  (measure (topRank (r := r))).wf.fix fun g rec =>
    match rawLabel r g with
    | .var z => MvPolynomial.X z
    | .const c => MvPolynomial.C c
    | .add => ∑ w ∈ (rawChildren r g).attach,
        rec w.1 (topRank_lt_of_mem_rawChildren w.2)
    | .mul => ∏ w ∈ (rawChildren r g).attach,
        rec w.1 (topRank_lt_of_mem_rawChildren w.2)

private lemma rawEval_eq (r : ℕ) (g : RawGate r) :
    rawEval r g =
      match rawLabel r g with
      | .var z => MvPolynomial.X z
      | .const c => MvPolynomial.C c
      | .add => ∑ w ∈ rawChildren r g, rawEval r w
      | .mul => ∏ w ∈ rawChildren r g, rawEval r w := by
  have hfix := (measure (topRank (r := r))).wf.fix_eq
    (fun g rec =>
      match rawLabel r g with
      | .var z => MvPolynomial.X z
      | .const c => MvPolynomial.C c
      | .add => ∑ w ∈ (rawChildren r g).attach,
          rec w.1 (topRank_lt_of_mem_rawChildren w.2)
      | .mul => ∏ w ∈ (rawChildren r g).attach,
          rec w.1 (topRank_lt_of_mem_rawChildren w.2)) g
  change rawEval r g = _ at hfix
  rw [hfix]
  cases rawLabel r g with
  | var z => rfl
  | const c => rfl
  | add => exact Finset.sum_attach (rawChildren r g) (rawEval r)
  | mul => exact Finset.prod_attach (rawChildren r g) (rawEval r)

private def reachToRawEmb (r : ℕ) : (bijTraceCircuit r).Gate ↪ RawGate r :=
  ⟨Subtype.val, Subtype.val_injective⟩

private lemma inChildren_map_val (r : ℕ) (g : (bijTraceCircuit r).Gate) :
    ((bijTraceCircuit r).inChildren g).map (reachToRawEmb r) = rawChildren r g.1 := by
  ext w
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_reachWires x g).mp (((bijTraceCircuit r).mem_inChildren x g).mp hx)
  · intro hw
    have hwR : Relation.ReflTransGen (rawEdge r) w .out :=
      Relation.ReflTransGen.head hw g.2
    let x : (bijTraceCircuit r).Gate := ⟨w, hwR⟩
    exact ⟨x, ((bijTraceCircuit r).mem_inChildren x g).mpr ((mem_reachWires x g).mpr hw), rfl⟩

private lemma evalGate_eq_rawEval (r : ℕ) (g : (bijTraceCircuit r).Gate) :
    (bijTraceCircuit r).evalGate g = rawEval r g.1 := by
  let C := bijTraceCircuit r
  refine C.wires_wf.induction (C := fun a => C.evalGate a = rawEval r a.1) g fun a ih => ?_
  rw [C.evalGate_eq a, rawEval_eq r a.1]
  have hlbl : C.label a = rawLabel r a.1 := rfl
  rw [hlbl]
  have hchild : ∀ x ∈ C.inChildren a, C.evalGate x = rawEval r x.1 :=
    fun x hx => ih x ((C.mem_inChildren x a).mp hx)
  cases rawLabel r a.1 with
  | var z => rfl
  | const c => rfl
  | add =>
      rw [Finset.sum_attach (C.inChildren a), ← inChildren_map_val r a, Finset.sum_map]
      exact Finset.sum_congr rfl fun x hx => hchild x hx
  | mul =>
      rw [Finset.prod_attach (C.inChildren a), ← inChildren_map_val r a, Finset.prod_map]
      exact Finset.prod_congr rfl fun x hx => hchild x hx

private lemma bijTraceCircuit_eval_eq_rawOut (r : ℕ) :
    (bijTraceCircuit r).eval = rawEval r .out :=
  evalGate_eq_rawEval r (bijTraceCircuit r).output

private def isYLinGate {r : ℕ} : RawGate r → Bool
  | .yTrace | .yURow _ | .yVRow _ | .yURowOrth _ _ | .yVRowOrth _ _ => true
  | .rMul _ _ _ | .rVal _ _ | .oTerm1 _ _ _ _ | .oTerm2 _ _ _ _ | .oVal _ _ _ => true
  | .bTerm1 _ | .bTerm2 _ | .bDiag _ => true
  | .zTerm _ _ | .pOfS | .tracePart | .out => true
  | _ => false

private lemma isYLinGate_child_false_of_false {r : ℕ} {w g : RawGate r}
    (hg : isYLinGate g = false) (hw : w ∈ rawChildren r g) :
    isYLinGate w = false := by
  cases g with
  | yTrace | yURow _ | yVRow _ | yURowOrth _ _ | yVRowOrth _ _
  | rMul _ _ _ | rVal _ _ | oTerm1 _ _ _ _ | oTerm2 _ _ _ _ | oVal _ _ _
  | bTerm1 _ | bTerm2 _ | bDiag _ | zTerm _ _ | pOfS | tracePart | out =>
      simp [isYLinGate] at hg
  | const1 | constNeg1 | constInvFact | constNegC2 _ | const1MinusS _ | constS _ | constMu _
  | constQ _ | constNegT _ | constLinL _ | constNegLam _ | constGamma _ _
  | xU _ _ | xV _ _ =>
      simp [rawChildren] at hw
  | uCopy _ _ | uSq _ _ | vCopy _ _ | mR _ _ _ | mSq _ _ _
  | dNeg _ | dBoolPure _ | dMinusC2 _ _ | vMul _ _ | vVal _ _
  | uProd _ _ | uVal _ _ | interp1 _ _ _ | interp2 _ _ _ | interpVal _ _ _ | sMinusT _ =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> rfl
  | mMul t _ _ _ =>
      dsimp only [rawChildren] at hw
      split_ifs at hw <;>
        (simp only [Finset.mem_insert, Finset.mem_singleton] at hw;
         rcases hw with rfl | rfl <;> rfl)
  | mL _ _ _ | gamma _ _ | intDeriv _ _ | sTrace | qSum =>
      simp only [rawChildren, Finset.mem_image] at hw
      rcases hw with ⟨_, _, rfl⟩
      rfl
  | gammaTerm _ _ _ | intDerivTerm _ _ _ | qTerm _ =>
      simp only [rawChildren, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | ⟨_, _, rfl⟩ <;> rfl

private lemma isYLinGate_child_true_of_yLinAdd {r : ℕ} {w g : RawGate r}
    (hg : g = .pOfS ∨ g = .out ∨ (∃ t i, g = .rVal t i) ∨
      (∃ t i p, g = .oVal t i p) ∨ (∃ i, g = .bDiag i))
    (hw : w ∈ rawChildren r g) :
    isYLinGate w = true := by
  rcases hg with rfl | rfl | ⟨t, i, rfl⟩ | ⟨t, i, p, rfl⟩ | ⟨i, rfl⟩
  · simp only [rawChildren, Finset.mem_image] at hw
    rcases hw with ⟨_, _, rfl⟩; rfl
  · simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> rfl
  · simp only [rawChildren, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | ⟨_, _, rfl⟩
    · split_ifs <;> rfl
    · rfl
  · simp only [rawChildren, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · simp only [rawChildren, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | ⟨_, _, rfl⟩ <;> rfl

private lemma rawEval_yLin_or_pureX (r : ℕ) (g : RawGate r) :
    if isYLinGate g = true then IsYLinear (rawEval r g) else IsPureX (rawEval r g) := by
  refine (measure (topRank (r := r))).wf.induction
    (C := fun a => if isYLinGate a = true then IsYLinear (rawEval r a) else IsPureX (rawEval r a))
    g fun a ih => ?_
  have hpure : ∀ w ∈ rawChildren r a, isYLinGate w = false → IsPureX (rawEval r w) := by
    intro w hw hwf
    have h := ih w (topRank_lt_of_mem_rawChildren hw)
    simpa [hwf] using h
  have hylin : ∀ w ∈ rawChildren r a, isYLinGate w = true → IsYLinear (rawEval r w) := by
    intro w hw hwt
    have h := ih w (topRank_lt_of_mem_rawChildren hw)
    simpa [hwt] using h
  cases a with
  | const1 | constNeg1 | constInvFact | constNegC2 _ | const1MinusS _ | constS _ | constMu _
  | constQ _ | constNegT _ | constLinL _ | constNegLam _ | constGamma _ _ =>
      rw [rawEval_eq]; simp only [isYLinGate, Bool.false_eq_true, ↓reduceIte, rawLabel]
      exact isPureX_const _
  | xU _ _ | xV _ _ =>
      rw [rawEval_eq]; simp only [isYLinGate, Bool.false_eq_true, ↓reduceIte, rawLabel]
      exact isPureX_var _
  | yTrace | yURow _ | yVRow _ | yURowOrth _ _ | yVRowOrth _ _ =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      exact isYLinear_var _
  | dBoolPure _ | dMinusC2 _ _ | gamma _ _ | vVal _ _ | uVal _ _ | interpVal _ _ _
  | intDeriv _ _ | sTrace | sMinusT _ | qSum | mL _ _ _ =>
      rw [rawEval_eq]; simp only [isYLinGate, Bool.false_eq_true, ↓reduceIte, rawLabel]
      exact isPureX_sum _ _ fun w hw => hpure w hw (isYLinGate_child_false_of_false rfl hw)
  | uCopy _ _ | uSq _ _ | vCopy _ _ | dNeg _ | gammaTerm _ _ _ | vMul _ _ | uProd _ _
  | interp1 _ _ _ | interp2 _ _ _ | intDerivTerm _ _ _ | qTerm _ | mR _ _ _ | mSq _ _ _
  | mMul _ _ _ _ =>
      rw [rawEval_eq]; simp only [isYLinGate, Bool.false_eq_true, ↓reduceIte, rawLabel]
      exact isPureX_prod _ _ fun w hw => hpure w hw (isYLinGate_child_false_of_false rfl hw)
  | pOfS =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      exact isYLinear_sum _ _ fun w hw =>
        hylin w hw (isYLinGate_child_true_of_yLinAdd (Or.inl rfl) hw)
  | out =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      exact isYLinear_sum _ _ fun w hw =>
        hylin w hw (isYLinGate_child_true_of_yLinAdd (Or.inr (Or.inl rfl)) hw)
  | rVal t i =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      exact isYLinear_sum _ _ fun w hw =>
        hylin w hw (isYLinGate_child_true_of_yLinAdd (Or.inr (Or.inr (Or.inl ⟨t, i, rfl⟩))) hw)
  | oVal t i p =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      exact isYLinear_sum _ _ fun w hw =>
        hylin w hw (isYLinGate_child_true_of_yLinAdd
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, p, rfl⟩)))) hw)
  | bDiag i =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      exact isYLinear_sum _ _ fun w hw =>
        hylin w hw (isYLinGate_child_true_of_yLinAdd
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))) hw)
  | bTerm1 i =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      dsimp only [rawChildren]
      rw [Finset.prod_pair (by nofun)]
      exact isPureX_mul_yLinear
        (hpure _ (by simp [rawChildren]) rfl)
        (hylin _ (by simp [rawChildren]) rfl)
  | bTerm2 p =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      dsimp only [rawChildren]
      rw [Finset.prod_pair (by nofun)]
      exact isPureX_mul_yLinear
        (hpure _ (by simp [rawChildren]) rfl)
        (hylin _ (by simp [rawChildren]) rfl)
  | rMul t i j =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      by_cases ht0 : t.1 = 0
      · have hch : rawChildren r (.rMul t i j) = {.xU i j, .yVRow j} := by
          simp [rawChildren, ht0]
        rw [hch, Finset.prod_pair (by nofun)]
        exact isPureX_mul_yLinear
          (hpure _ (by rw [hch]; simp) rfl)
          (hylin _ (by rw [hch]; simp) rfl)
      · have hch : rawChildren r (.rMul t i j) =
            {.mL (prevLayer t) i j, .rVal (prevLayer t) j} := by
          simp [rawChildren, ht0]
        rw [hch, Finset.prod_pair (by nofun)]
        exact isPureX_mul_yLinear
          (hpure _ (by rw [hch]; simp) rfl)
          (hylin _ (by rw [hch]; simp) rfl)
  | oTerm1 t i j p =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      by_cases ht0 : t.1 = 0
      · have hch : rawChildren r (.oTerm1 t i j p) = {.uSq i j, .yVRowOrth j p} := by
          simp [rawChildren, ht0]
        rw [hch, Finset.prod_pair (by nofun)]
        exact isPureX_mul_yLinear
          (hpure _ (by rw [hch]; simp) rfl)
          (hylin _ (by rw [hch]; simp) rfl)
      · have hch : rawChildren r (.oTerm1 t i j p) =
            {.mSq (prevLayer t) i j, .oVal (prevLayer t) j p} := by
          simp [rawChildren, ht0]
        rw [hch, Finset.prod_pair (by nofun)]
        exact isPureX_mul_yLinear
          (hpure _ (by rw [hch]; simp) rfl)
          (hylin _ (by rw [hch]; simp) rfl)
  | oTerm2 t i q p =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      by_cases ht0 : t.1 = 0
      · have hch : rawChildren r (.oTerm2 t i q p) =
            {.yURowOrth i q, .xV q.1.1 p.1.1, .vCopy q.1.2 p.1.2} := by
          simp [rawChildren, ht0]
        rw [hch, prod_triple (by nofun) (by nofun) (by nofun)]
        exact isYLinear_mul_pureX
          (isYLinear_mul_pureX
            (hylin _ (by rw [hch]; simp) rfl)
            (hpure _ (by rw [hch]; simp) rfl))
          (hpure _ (by rw [hch]; simp) rfl)
      · have hch : rawChildren r (.oTerm2 t i q p) =
            {.oVal (prevLayer t) i q, .mL (prevLayer t) q.1.1 p.1.1,
             .mR (prevLayer t) q.1.2 p.1.2} := by
          simp [rawChildren, ht0]
        rw [hch, prod_triple (by nofun) (by nofun) (by nofun)]
        exact isYLinear_mul_pureX
          (isYLinear_mul_pureX
            (hylin _ (by rw [hch]; simp) rfl)
            (hpure _ (by rw [hch]; simp) rfl))
          (hpure _ (by rw [hch]; simp) rfl)
  | zTerm i l =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      dsimp only [rawChildren]
      rw [prod_quad (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
      exact isYLinear_mul_pureX
        (isYLinear_mul_pureX
          (isPureX_mul_yLinear
            (hpure _ (by simp [rawChildren]) rfl)
            (hylin _ (by simp [rawChildren]) rfl))
          (hpure _ (by simp [rawChildren]) rfl))
        (hpure _ (by simp [rawChildren]) rfl)
  | tracePart =>
      rw [rawEval_eq]; simp only [isYLinGate, ↓reduceIte, rawLabel]
      dsimp only [rawChildren]
      rw [prod_triple (by nofun) (by nofun) (by nofun)]
      exact isPureX_mul_yLinear
        (isPureX_mul
          (hpure _ (by simp [rawChildren]) rfl)
          (hpure _ (by simp [rawChildren]) rfl))
        (hylin _ (by simp [rawChildren]) rfl)

private lemma bijTraceCircuit_yLinear (r : ℕ) :
    IsYLinear (bijTraceCircuit r).eval := by
  rw [bijTraceCircuit_eval_eq_rawOut]
  simpa [isYLinGate] using rawEval_yLin_or_pureX r .out

private noncomputable def axEval (r : ℕ) (g : RawGate r) :
    MvPolynomial (BipVar (dimN r)) ℚ :=
  evalAxioms (bijTraceAxiom r) (rawEval r g)

private lemma axEval_add {r : ℕ} {g : RawGate r} (h : rawLabel r g = .add) :
    axEval r g = ∑ w ∈ rawChildren r g, axEval r w := by
  unfold axEval
  rw [rawEval_eq, h, map_sum]

private lemma axEval_mul {r : ℕ} {g : RawGate r} (h : rawLabel r g = .mul) :
    axEval r g = ∏ w ∈ rawChildren r g, axEval r w := by
  unfold axEval
  rw [rawEval_eq, h, map_prod]

private lemma axEval_const {r : ℕ} {g : RawGate r} {c : ℚ} (h : rawLabel r g = .const c) :
    axEval r g = algebraMap ℚ (MvPolynomial (BipVar (dimN r)) ℚ) c := by
  unfold axEval
  rw [rawEval_eq, h]
  simp [evalAxioms]

private lemma axEval_var_inl {r : ℕ} {g : RawGate r} {x : BipVar (dimN r)}
    (h : rawLabel r g = .var (Sum.inl x)) :
    axEval r g = MvPolynomial.X x := by
  unfold axEval
  rw [rawEval_eq, h]
  simp [evalAxioms]

private lemma axEval_var_inr {r : ℕ} {g : RawGate r} {y : BijTraceAxiomIdx (dimN r)}
    (h : rawLabel r g = .var (Sum.inr y)) :
    axEval r g = bijTraceAxiom r y := by
  unfold axEval
  rw [rawEval_eq, h]
  simp [evalAxioms]

private lemma axEval_uAux (r : ℕ) (i j : Fin (dimN r)) :
    axEval r (.uCopy i j) = uVarMat (dimN r) i j ∧
    axEval r (.uSq i j) = (uVarMat (dimN r) i j) ^ 2 ∧
    axEval r (.vCopy j i) = vVarMat (dimN r) j i := by
  have h1 : axEval r (.uCopy i j) = uVarMat (dimN r) i j := by
    rw [axEval_mul rfl]
    simp only [rawChildren, Finset.prod_pair (by nofun : (RawGate.const1 : RawGate r) ≠ .xU i j),
      axEval_const (g := .const1) rfl, axEval_var_inl (g := .xU i j) rfl, map_one, one_mul,
      uVarMat]
  refine ⟨h1, ?_, ?_⟩
  · rw [axEval_mul rfl]
    simp only [rawChildren, Finset.prod_pair (by nofun : (RawGate.xU i j : RawGate r) ≠ .uCopy i j),
      axEval_var_inl (g := .xU i j) rfl, h1, sq, uVarMat]
  · rw [axEval_mul rfl]
    simp only [rawChildren, Finset.prod_pair (by nofun : (RawGate.const1 : RawGate r) ≠ .xV j i),
      axEval_const (g := .const1) rfl, axEval_var_inl (g := .xV j i) rfl, map_one, one_mul,
      vVarMat]

private lemma axEval_mLayers (r : ℕ) :
    ∀ (k : ℕ) (t : Fin (r + 1)), t.1 = k →
      ∀ i l : Fin (dimN r),
        axEval r (.mL t i l) = uvPowSq (dimN r) k i l ∧
        axEval r (.mR t i l) = uvPowSq (dimN r) k i l ∧
        axEval r (.mSq t i l) = (uvPowSq (dimN r) k i l) ^ 2
  | 0, t, ht, i, l => by
      have hmL : axEval r (.mL t i l) = uvPowSq (dimN r) 0 i l := by
        rw [axEval_add rfl]
        simp only [rawChildren]
        rw [Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
        simp only [uvPowSq, Matrix.mul_apply, uVarMat, vVarMat]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [axEval_mul rfl]
        have hch : rawChildren r (.mMul t i j l) = {.xU i j, .xV j l} := by
          simp [rawChildren, ht]
        rw [hch, Finset.prod_pair (by nofun),
            axEval_var_inl (g := .xU i j) rfl, axEval_var_inl (g := .xV j l) rfl]
      have hmR : axEval r (.mR t i l) = uvPowSq (dimN r) 0 i l := by
        rw [axEval_mul rfl]
        simp only [rawChildren,
          Finset.prod_pair (by nofun : (RawGate.const1 : RawGate r) ≠ .mL t i l),
          axEval_const (g := .const1) rfl, hmL, map_one, one_mul]
      refine ⟨hmL, hmR, ?_⟩
      rw [axEval_mul rfl]
      simp only [rawChildren,
        Finset.prod_pair (by nofun : (RawGate.mL t i l : RawGate r) ≠ .mR t i l),
        hmL, hmR, sq]
  | k + 1, t, ht, i, l => by
      have hprev : (prevLayer t).1 = k := by simp [prevLayer, ht]
      have hmL : axEval r (.mL t i l) = uvPowSq (dimN r) (k + 1) i l := by
        rw [axEval_add rfl]
        simp only [rawChildren]
        rw [Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
        simp only [uvPowSq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [axEval_mul rfl]
        have ht0 : t.1 ≠ 0 := by omega
        have hch : rawChildren r (.mMul t i j l) =
            {.mL (prevLayer t) i j, .mR (prevLayer t) j l} := by
          simp [rawChildren, ht0]
        rw [hch, Finset.prod_pair (by nofun),
            (axEval_mLayers r k (prevLayer t) hprev i j).1,
            (axEval_mLayers r k (prevLayer t) hprev j l).2.1]
      have hmR : axEval r (.mR t i l) = uvPowSq (dimN r) (k + 1) i l := by
        rw [axEval_mul rfl]
        simp only [rawChildren,
          Finset.prod_pair (by nofun : (RawGate.const1 : RawGate r) ≠ .mL t i l),
          axEval_const (g := .const1) rfl, hmL, map_one, one_mul]
      refine ⟨hmL, hmR, ?_⟩
      rw [axEval_mul rfl]
      simp only [rawChildren,
        Finset.prod_pair (by nofun : (RawGate.mL t i l : RawGate r) ≠ .mR t i l),
        hmL, hmR, sq]

private lemma axEval_rVal (r : ℕ) :
    ∀ (k : ℕ) (t : Fin (r + 1)), t.1 = k →
      ∀ i : Fin (dimN r),
        axEval r (.rVal t i) = rowSumRes (uvPowSq (dimN r) k) i
  | 0, t, ht, i => by
      rw [axEval_add rfl]
      have hch : rawChildren r (.rVal t i) =
          insert (.yURow i) (Finset.univ.image (fun j : Fin (dimN r) => .rMul t i j)) := by
        simp [rawChildren, ht]
      have hnot : (.yURow i : RawGate r) ∉
          Finset.univ.image (fun j : Fin (dimN r) => .rMul t i j) := by
        simp
      rw [hch, Finset.sum_insert hnot,
          Finset.sum_image (fun a _ b _ h => by cases h; rfl),
          axEval_var_inr (g := .yURow i) rfl]
      have hu : bijTraceAxiom r (.uRow i) = rowSumRes (uVarMat (dimN r)) i := rfl
      rw [hu, uvPowSq, rowSumRes_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [axEval_mul rfl]
      have hchM : rawChildren r (.rMul t i j) = {.xU i j, .yVRow j} := by
        simp [rawChildren, ht]
      rw [hchM, Finset.prod_pair (by nofun),
          axEval_var_inl (g := .xU i j) rfl, axEval_var_inr (g := .yVRow j) rfl]
      rfl
  | k + 1, t, ht, i => by
      have ht0 : t.1 ≠ 0 := by omega
      have hprev : (prevLayer t).1 = k := by simp [prevLayer, ht]
      rw [axEval_add rfl]
      have hch : rawChildren r (.rVal t i) =
          insert (.rVal (prevLayer t) i)
            (Finset.univ.image (fun j : Fin (dimN r) => .rMul t i j)) := by
        simp [rawChildren, ht0]
      have hnot : (.rVal (prevLayer t) i : RawGate r) ∉
          Finset.univ.image (fun j : Fin (dimN r) => .rMul t i j) := by
        simp
      rw [hch, Finset.sum_insert hnot,
          Finset.sum_image (fun a _ b _ h => by cases h; rfl),
          axEval_rVal r k (prevLayer t) hprev i, uvPowSq, rowSumRes_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [axEval_mul rfl]
      have hchM : rawChildren r (.rMul t i j) =
          {.mL (prevLayer t) i j, .rVal (prevLayer t) j} := by
        simp [rawChildren, ht0]
      rw [hchM, Finset.prod_pair (by nofun),
          (axEval_mLayers r k (prevLayer t) hprev i j).1,
          axEval_rVal r k (prevLayer t) hprev j]

private lemma axEval_oVal (r : ℕ) :
    ∀ (k : ℕ) (t : Fin (r + 1)), t.1 = k →
      ∀ (i : Fin (dimN r)) (p : DistinctFinPair (dimN r)),
        axEval r (.oVal t i p) = rowOrthRes (uvPowSq (dimN r) k) i p
  | 0, t, ht, i, p => by
      rw [axEval_add rfl]
      dsimp only [rawChildren]
      have hdisj : Disjoint
          (Finset.univ.image (fun j : Fin (dimN r) => (RawGate.oTerm1 t i j p : RawGate r)))
          (Finset.univ.image (fun q : DistinctFinPair (dimN r) => .oTerm2 t i q p)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, hEq⟩
        cases hEq
      rw [Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => by cases h; rfl),
          Finset.sum_image (fun a _ b _ h => by cases h; rfl),
          uvPowSq, rowOrthRes_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [axEval_mul rfl]
        have hch1 : rawChildren r (.oTerm1 t i j p) = {.uSq i j, .yVRowOrth j p} := by
          simp [rawChildren, ht]
        rw [hch1, Finset.prod_pair (by nofun), (axEval_uAux r i j).2.1,
            axEval_var_inr (g := .yVRowOrth j p) rfl]
        rfl
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [axEval_mul rfl]
        have hch2 : rawChildren r (.oTerm2 t i q p) =
            {.yURowOrth i q, .xV q.1.1 p.1.1, .vCopy q.1.2 p.1.2} := by
          simp [rawChildren, ht]
        rw [hch2, prod_triple (by nofun) (by nofun) (by nofun),
            axEval_var_inr (g := .yURowOrth i q) rfl,
            axEval_var_inl (g := .xV q.1.1 p.1.1) rfl,
            (axEval_uAux r p.1.2 q.1.2).2.2]
        rfl
  | k + 1, t, ht, i, p => by
      have ht0 : t.1 ≠ 0 := by omega
      have hprev : (prevLayer t).1 = k := by simp [prevLayer, ht]
      rw [axEval_add rfl]
      dsimp only [rawChildren]
      have hdisj : Disjoint
          (Finset.univ.image (fun j : Fin (dimN r) => (RawGate.oTerm1 t i j p : RawGate r)))
          (Finset.univ.image (fun q : DistinctFinPair (dimN r) => .oTerm2 t i q p)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, hEq⟩
        cases hEq
      rw [Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => by cases h; rfl),
          Finset.sum_image (fun a _ b _ h => by cases h; rfl),
          uvPowSq, rowOrthRes_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [axEval_mul rfl]
        have hch1 : rawChildren r (.oTerm1 t i j p) =
            {.mSq (prevLayer t) i j, .oVal (prevLayer t) j p} := by
          simp [rawChildren, ht0]
        rw [hch1, Finset.prod_pair (by nofun),
            (axEval_mLayers r k (prevLayer t) hprev i j).2.2,
            axEval_oVal r k (prevLayer t) hprev j p]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [axEval_mul rfl]
        have hch2 : rawChildren r (.oTerm2 t i q p) =
            {.oVal (prevLayer t) i q, .mL (prevLayer t) q.1.1 p.1.1,
             .mR (prevLayer t) q.1.2 p.1.2} := by
          simp [rawChildren, ht0]
        rw [hch2, prod_triple (by nofun) (by nofun) (by nofun),
            axEval_oVal r k (prevLayer t) hprev i q,
            (axEval_mLayers r k (prevLayer t) hprev q.1.1 p.1.1).1,
            (axEval_mLayers r k (prevLayer t) hprev q.1.2 p.1.2).2.1]

private lemma axEval_bDiag (r : ℕ) (i : Fin (dimN r)) :
    axEval r (.bDiag i) = (uvPowSq (dimN r) r i i) ^ 2 - uvPowSq (dimN r) r i i := by
  let M := uvPowSq (dimN r) r
  have hmL : ∀ a b, axEval r (.mL (lastLayer r) a b) = M a b :=
    fun a b => (axEval_mLayers r r (lastLayer r) rfl a b).1
  have hrV : axEval r (.rVal (lastLayer r) i) = rowSumRes M i :=
    axEval_rVal r r (lastLayer r) rfl i
  have hoV : ∀ a p, axEval r (.oVal (lastLayer r) a p) = rowOrthRes M a p :=
    fun a p => axEval_oVal r r (lastLayer r) rfl a p
  rw [axEval_add rfl]
  dsimp only [rawChildren]
  have hnot : (RawGate.bTerm1 i : RawGate r) ∉
      ((Finset.univ : Finset (DistinctFinPair (dimN r))).filter
        (fun p => p.1.1 = i)).image .bTerm2 := by
    simp
  rw [Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
  have hb1 : axEval r (.bTerm1 i) = M i i * rowSumRes M i := by
    rw [axEval_mul rfl]
    simp only [rawChildren,
      Finset.prod_pair (by nofun : (RawGate.mL (lastLayer r) i i : RawGate r) ≠
        .rVal (lastLayer r) i),
      hmL i i, hrV]
  have hb2 :
      (∑ p ∈ (Finset.univ : Finset (DistinctFinPair (dimN r))).filter (fun p => p.1.1 = i),
        axEval r (.bTerm2 p)) =
      - ∑ j ∈ Finset.univ.erase i, M i i * M i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => p.1.2) ?_ ?_ ?_ ?_
    · intro p hp
      have hp1 : p.1.1 = i := (Finset.mem_filter.mp hp).2
      exact Finset.mem_erase.mpr ⟨fun h => p.2 (hp1.trans h.symm), Finset.mem_univ _⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 : p₁.1.1 = i := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1.1 = i := (Finset.mem_filter.mp hp₂).2
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) hEq)
    · intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact ⟨⟨(i, j), hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      have hp1 : p.1.1 = i := (Finset.mem_filter.mp hp).2
      rw [axEval_mul rfl]
      dsimp only [rawChildren]
      rw [Finset.prod_pair (by nofun), axEval_const (g := .constNeg1) rfl, hoV p.1.1 p]
      simp [rowOrthRes, hp1]
  rw [hb1, hb2, ← sub_eq_add_neg, ← boolDiagRes_eq M i]

private lemma axEval_postGadgets (r : ℕ) :
    let n := dimN r
    let d : Fin n → MvPolynomial (BipVar n) ℚ := fun i => uvPowSq n r i i
    (∀ i : Fin n, axEval r (.dBoolPure i) = (d i) ^ 2 - d i) ∧
    (∀ (i : Fin n) (l : Fin (zDim r)),
      axEval r (.gamma i l) = gammaVal n (d i) (l.1 : ℚ)) ∧
    (∀ (i : Fin n) (l : Fin (zDim r)),
      axEval r (.vVal i l) = 1 + algebraMap ℚ _ (l.1 : ℚ) * d i) ∧
    (∀ (i : Fin n) (l : Fin (zDim r)),
      axEval r (.uVal i l) =
        (1 + algebraMap ℚ _ (l.1 : ℚ) * d i) +
          ((d i) ^ 2 - d i) * gammaVal n (d i) (l.1 : ℚ)) := by
  let n := dimN r
  let d : Fin n → MvPolynomial (BipVar n) ℚ := fun i => uvPowSq n r i i
  have hmL : ∀ i : Fin n, axEval r (.mL (lastLayer r) i i) = d i :=
    fun i => (axEval_mLayers r r (lastLayer r) rfl i i).1
  have hmSq : ∀ i : Fin n, axEval r (.mSq (lastLayer r) i i) = (d i) ^ 2 :=
    fun i => (axEval_mLayers r r (lastLayer r) rfl i i).2.2
  have hdB : ∀ i : Fin n, axEval r (.dBoolPure i) = (d i) ^ 2 - d i := by
    intro i
    rw [axEval_add rfl]
    simp only [rawChildren,
      Finset.sum_pair (by nofun : (RawGate.mSq (lastLayer r) i i : RawGate r) ≠ .dNeg i), hmSq i]
    rw [axEval_mul (g := .dNeg i) rfl]
    simp only [rawChildren,
      Finset.prod_pair (by nofun : (RawGate.constNeg1 : RawGate r) ≠ .mL (lastLayer r) i i),
      axEval_const (g := .constNeg1) rfl, hmL i, map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  have hgam : ∀ (i : Fin n) (l : Fin (zDim r)),
      axEval r (.gamma i l) = gammaVal n (d i) (l.1 : ℚ) := by
    intro i l
    rw [axEval_add rfl]
    dsimp only [rawChildren, gammaVal]
    rw [Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [axEval_mul rfl]
    dsimp only [rawChildren]
    have hnot : (RawGate.constGamma a l : RawGate r) ∉
        ((Finset.univ : Finset (Fin n)).filter (fun c => c.1 < a.1)).image (.dMinusC2 i) := by
      simp
    rw [Finset.prod_insert hnot, Finset.prod_image (fun x _ y _ h => by cases h; rfl),
        axEval_const (g := .constGamma a l) rfl]
    congr 1
    refine Finset.prod_bij (fun c _ => c.1) ?_ ?_ ?_ ?_
    · intro c hc; exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
    · intro c₁ _ c₂ _ h; exact Fin.ext h
    · intro k hk
      have hka : k < a.1 := Finset.mem_range.mp hk
      exact ⟨⟨k, Nat.lt_trans hka a.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka⟩, rfl⟩
    · intro c _
      rw [axEval_add rfl]
      simp only [rawChildren,
        Finset.sum_pair (by nofun : (RawGate.mL (lastLayer r) i i : RawGate r) ≠ .constNegC2 c),
        hmL i, axEval_const (g := .constNegC2 c) rfl, map_neg, sub_eq_add_neg]
      rfl
  have hvV : ∀ (i : Fin n) (l : Fin (zDim r)),
      axEval r (.vVal i l) = 1 + algebraMap ℚ _ (l.1 : ℚ) * d i := by
    intro i l
    rw [axEval_add rfl]
    simp only [rawChildren,
      Finset.sum_pair (by nofun : (RawGate.const1 : RawGate r) ≠ .vMul i l),
      axEval_const (g := .const1) rfl, map_one]
    rw [axEval_mul (g := .vMul i l) rfl]
    simp only [rawChildren,
      Finset.prod_pair (by nofun : (RawGate.constLinL l : RawGate r) ≠ .mL (lastLayer r) i i),
      axEval_const (g := .constLinL l) rfl, hmL i]
  refine ⟨hdB, hgam, hvV, fun i l => ?_⟩
  rw [axEval_add rfl]
  simp only [rawChildren,
    Finset.sum_pair (by nofun : (RawGate.vVal i l : RawGate r) ≠ .uProd i l), hvV i l]
  rw [axEval_mul (g := .uProd i l) rfl]
  simp only [rawChildren,
    Finset.prod_pair (by nofun : (RawGate.dBoolPure i : RawGate r) ≠ .gamma i l),
    hdB i, hgam i l]
  rfl

private lemma bijTraceCircuit_evalAxioms_eq_one (r : ℕ) :
    evalAxioms (bijTraceAxiom r) (bijTraceCircuit r).eval = 1 := by
  rw [bijTraceCircuit_eval_eq_rawOut]
  change axEval r .out = 1
  let n := dimN r
  let d : Fin n → MvPolynomial (BipVar n) ℚ := fun i => uvPowSq n r i i
  obtain ⟨_, hgam, hvV, huV⟩ := axEval_postGadgets r
  have hmL : ∀ i : Fin n, axEval r (.mL (lastLayer r) i i) = d i :=
    fun i => (axEval_mLayers r r (lastLayer r) rfl i i).1
  rw [axEval_add rfl]
  simp only [rawChildren,
    Finset.sum_pair (by nofun : (RawGate.pOfS : RawGate r) ≠ .tracePart)]
  have hpOfS :
      axEval r .pOfS =
        ∑ p : Fin n × Fin (n * (n + 1) + 1),
          algebraMap ℚ _ (- lamWeight n p.2) *
            ((d p.1 ^ 2 - d p.1) * gammaVal n (d p.1) (p.2.1 : ℚ)) *
            (∑ s : Fin n,
              algebraMap ℚ _ (muWeight n s) *
                ∏ j ∈ Finset.univ.erase p.1,
                  (algebraMap ℚ _ (1 - (s.1 : ℚ)) * (1 + algebraMap ℚ _ (p.2.1 : ℚ) * d j) +
                   algebraMap ℚ _ (s.1 : ℚ) *
                     ((1 + algebraMap ℚ _ (p.2.1 : ℚ) * d j) +
                      (d j ^ 2 - d j) * gammaVal n (d j) (p.2.1 : ℚ)))) := by
    rw [axEval_add rfl]
    dsimp only [rawChildren]
    rw [Finset.sum_image (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)]
    refine Finset.sum_congr rfl fun ⟨i, l⟩ _ => ?_
    rw [axEval_mul rfl]
    dsimp only [rawChildren]
    rw [prod_quad (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun),
        axEval_const (g := .constNegLam l) rfl, axEval_bDiag r i, hgam i l]
    have hint :
        axEval r (.intDeriv i l) =
          ∑ s : Fin n,
            algebraMap ℚ _ (muWeight n s) *
              ∏ j ∈ Finset.univ.erase i,
                (algebraMap ℚ _ (1 - (s.1 : ℚ)) * (1 + algebraMap ℚ _ (l.1 : ℚ) * d j) +
                 algebraMap ℚ _ (s.1 : ℚ) *
                   ((1 + algebraMap ℚ _ (l.1 : ℚ) * d j) +
                    (d j ^ 2 - d j) * gammaVal n (d j) (l.1 : ℚ))) := by
      rw [axEval_add rfl]
      dsimp only [rawChildren]
      rw [Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [axEval_mul rfl]
      dsimp only [rawChildren]
      have hnot : (RawGate.constMu s : RawGate r) ∉
          (Finset.univ.erase i).image (fun j : Fin n => .interpVal j l s) := by simp
      rw [Finset.prod_insert hnot, Finset.prod_image (fun a _ b _ h => by cases h; rfl),
          axEval_const (g := .constMu s) rfl]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [axEval_add rfl]
      simp only [rawChildren,
        Finset.sum_pair (by nofun : (RawGate.interp1 j l s : RawGate r) ≠ .interp2 j l s)]
      rw [axEval_mul (g := .interp1 j l s) rfl, axEval_mul (g := .interp2 j l s) rfl]
      simp only [rawChildren,
        Finset.prod_pair (by nofun : (RawGate.const1MinusS s : RawGate r) ≠ .vVal j l),
        Finset.prod_pair (by nofun : (RawGate.constS s : RawGate r) ≠ .uVal j l),
        axEval_const (g := .const1MinusS s) rfl, axEval_const (g := .constS s) rfl,
        hvV j l, huV j l]
      rfl
    rw [hint, mul_assoc (algebraMap ℚ _ (- lamWeight n l))]
  have hsTrace : axEval r .sTrace = ∑ i : Fin n, d i := by
    rw [axEval_add rfl]
    dsimp only [rawChildren]
    rw [Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
    exact Finset.sum_congr rfl fun i _ => hmL i
  have htracePart :
      axEval r .tracePart =
        algebraMap ℚ _ ((Nat.factorial (n + 1) : ℚ)⁻¹) *
          qPolyVal n (∑ i : Fin n, d i) * ((∑ i : Fin n, d i) + 1) := by
    rw [axEval_mul rfl]
    dsimp only [rawChildren]
    rw [prod_triple (by nofun) (by nofun) (by nofun),
        axEval_const (g := .constInvFact) rfl,
        axEval_var_inr (g := .yTrace) rfl]
    have hqSum : axEval r .qSum = qPolyVal n (∑ i : Fin n, d i) := by
      rw [axEval_add rfl]
      dsimp only [rawChildren, qPolyVal]
      rw [Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [axEval_mul rfl]
      dsimp only [rawChildren]
      have hnot : (RawGate.constQ k : RawGate r) ∉
          (((Finset.univ : Finset (Fin (n + 1))).filter (fun t => k.1 < t.1)).image .sMinusT) := by
        simp
      rw [Finset.prod_insert hnot, Finset.prod_image (fun a _ b _ h => by cases h; rfl),
          axEval_const (g := .constQ k) rfl]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [axEval_add rfl]
      simp only [rawChildren,
        Finset.sum_pair (by nofun : (RawGate.sTrace : RawGate r) ≠ .constNegT t),
        hsTrace, axEval_const (g := .constNegT t) rfl, map_neg, sub_eq_add_neg]
      rfl
    rw [hqSum]
    rfl
  rw [hpOfS, htracePart]
  exact master_upper_bound_identity (dimN_even r) d

/-- Complete proof of `bijTrace_log_depth_sym_ips_lin_upper_bound`. -/
theorem bijTrace_log_depth_sym_ips_lin_upper_bound_proof (r : ℕ) :
    ∃ C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ,
      IsSymLinearIPSRefutation (bijTraceAxiom r)
        (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C ∧
      circuitDepth C ≤ 12 * r + 32 ∧
      C.size ≤ 64 * (r + 2) * (dimN r) ^ 6 := by
  refine ⟨bijTraceCircuit r, ?_, bijTraceCircuit_depth_le r, bijTraceCircuit_size_le r⟩
  exact
    { equivariant := bijTraceAxiom_equivariant r
      certificate :=
        ⟨evalZeroY_eq_zero_of_isYLinear (bijTraceCircuit_yLinear r),
         bijTraceCircuit_evalAxioms_eq_one r⟩
      yLinear := bijTraceCircuit_yLinear r
      symmetric := bijTraceCircuit_symmetric r }

end TruthMines.BoundedDepthSymmetricIPS
