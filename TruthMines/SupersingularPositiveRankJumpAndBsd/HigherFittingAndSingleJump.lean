module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# Higher Fitting Ideals and the Single-Jump Theorem for Positive-Rank Wild Supersingular Towers

Develops the Kato-Euler-system-free commutative-algebraic and $3$-adic cyclotomic structure theory
governing Pontryagin dual Selmer groups $X_n = \operatorname{Sel}_{p^\infty}(E / K_n)^\vee$ of
positive-rank good supersingular elliptic curves $E / \mathbb{Q}$ across the cyclotomic
$\mathbb{Z}_p$-tower $K_n \subset \mathbb{Q}(\mu_{p^{n+1}})^+$:

1. **All Higher Fitting Ideals of Positive-Rank Split Presentations
   (`matrixFittingIdeal`, `posRankSelmerMatrix`, `positiveRank_higherFitting_decomposition`)**:
   For $X_n \simeq_{R_n} R_n / (t U_n, t F_n U_{n-1}) \oplus (R_n / (t))^{r - 1}$ ($r \ge 1$),
   computes every $k$-th Fitting ideal $\operatorname{Fitt}_{R_n}^k(X_n)$:
   - for $k = 0$: $t^r (U_n, F_n U_{n-1})_{R_n}$;
   - for $1 \le k < r$: $(t^{r - k})_{R_n}$ (since $R_n / (t U_n, t F_n U_{n-1})$ is cyclic so its
     first Fitting ideal is $R_n$);
   - for $k \ge r$: $\top = R_n$;
   while $Y_n = \ker(X_n \to X_0) \simeq R_n / (U_n, F_n U_{n-1})$ has
   $\operatorname{Fitt}_{R_n}^0(Y_n) = (U_n, F_n U_{n-1})_{R_n}$.
2. **At Most One Rank Jump Across the Infinite Tower at $p = 3$, $a_3 = \pm 3$
   (`wild_three_odd_layer_no_jump`, `wild_three_even_jump_forces_order_two_q`,
   `wild_three_at_most_one_rank_jump`)**:
   For **arbitrary** (possibly non-unit!) $f \in \mathbb{Z}_3\llbracket X \rrbracket$, writing
   $U_0(f) = f$, $U_1(f) = 1$, $U_{j+1}(f) = a_3 U_j(f) - \Phi_{3^j}(1 + X) U_{j-1}(f)$ ($a_3 = \pm 3$),
   shows that $\Phi_{3^j}(1 + X)$ never divides $U_j(f)$ at odd $j \ge 1$, while divisibility at
   even $j \ge 2$ forces $\operatorname{ord}_X(\bar f) = 2 q_j$; because $m \mapsto 2 q_{2m}$ is
   strictly increasing, **at most one layer $j \ge 1$ in the entire infinite tower can experience a
   Selmer corank jump**, and its size is $\varphi(3^j) = 2 \cdot 3^{j-1}$.
3. **Post-Jump Level-2 Factorization and Alternating Visibility Dimensions (`n ≥ 3`)
   (`postJump_level2_factorization`, `alternating_postJump_visibility_dim`)**:
   When a jump occurs at $K_2$ ($\Phi_9(1 + X) \mid U_2(f)$), $I_n(f) = F_2 I'_n$ for all $n \ge 3$
   with $I'_3 = \top$, and the local norm-quotient image dimension $d_n = q_n - 9 q_{n-2}$
   alternates between $6$ (odd $n \ge 3$) and $2$ (even $n \ge 4$), yielding visible connecting
   $\Sha(A_n / \mathbb{Q})[3^\infty]$ ranks $7 - d_n = 1$ (odd $n \ge 3$) and $5$ (even $n \ge 4$).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.SupersingularPositiveRankJumpAndBsd

open Matrix Polynomial PowerSeries BigOperators

section HigherFittingIdeals

variable {R : Type*} [CommRing R]

/-- The $k$-th Fitting ideal $\operatorname{Fitt}_R^k$ attached to an $r \times c$ presentation
matrix $A : \operatorname{Matrix} (\operatorname{Fin} r) (\operatorname{Fin} c) R$ presenting
$\operatorname{coker}(A.\operatorname{mulVecLin})$: equal to $\top$ when $r \le k$, and generated
by all $(r - k) \times (r - k)$ minors when $k < r$. -/
def matrixFittingIdeal (k : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) R) : Ideal R :=
  if r ≤ k then ⊤
  else
    Ideal.span (Set.range fun p : (Fin (r - k) → Fin r) × (Fin (r - k) → Fin c) =>
      (A.submatrix p.1 p.2).det)

lemma matrixFittingIdeal_ge_rows {k r c : ℕ} (h : r ≤ k) (A : Matrix (Fin r) (Fin c) R) :
    matrixFittingIdeal k A = ⊤ := by
  simp [matrixFittingIdeal, h]

private def minorSpan (s : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) R) : Ideal R :=
  Ideal.span (Set.range fun p : (Fin s → Fin r) × (Fin s → Fin c) =>
    (A.submatrix p.1 p.2).det)

private lemma matrixFittingIdeal_of_lt {k r c : ℕ} (h : k < r) (A : Matrix (Fin r) (Fin c) R) :
    matrixFittingIdeal k A = minorSpan (r - k) A := by
  have hnot : ¬ r ≤ k := by omega
  simp [matrixFittingIdeal, minorSpan, hnot]

private lemma mem_minorSpan {s r c : ℕ} (A : Matrix (Fin r) (Fin c) R)
    (p₁ : Fin s → Fin r) (p₂ : Fin s → Fin c) :
    (A.submatrix p₁ p₂).det ∈ minorSpan s A :=
  Ideal.subset_span ⟨(p₁, p₂), rfl⟩

private lemma det_mul_rect {s m : ℕ} (U : Matrix (Fin s) (Fin m) R)
    (V : Matrix (Fin m) (Fin s) R) :
    (U * V).det = ∑ q : Fin s → Fin m, (∏ i : Fin s, U i (q i)) * (V.submatrix q id).det := by
  have hUV : U * V = fun i : Fin s => ∑ l : Fin m, U i l • (fun j : Fin s => V l j) := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
  change Matrix.detRowAlternating.toMultilinearMap (U * V) = _
  rw [hUV, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

private lemma matrixFittingIdeal_mul_left_le (k : ℕ) {r c : ℕ}
    (U : Matrix (Fin r) (Fin r) R) (A : Matrix (Fin r) (Fin c) R) :
    matrixFittingIdeal k (U * A) ≤ matrixFittingIdeal k A := by
  by_cases h : r ≤ k
  · simp [matrixFittingIdeal_ge_rows h]
  · have hlt : k < r := by omega
    rw [matrixFittingIdeal_of_lt hlt, matrixFittingIdeal_of_lt hlt]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
    dsimp only
    have hsub : (U * A).submatrix p₁ p₂ = (U.submatrix p₁ id) * (A.submatrix id p₂) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hsub, det_mul_rect]
    refine Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ ?_
    exact mem_minorSpan A q p₂

private lemma matrixFittingIdeal_mul_right_le (k : ℕ) {r c c' : ℕ}
    (A : Matrix (Fin r) (Fin c) R) (C : Matrix (Fin c) (Fin c') R) :
    matrixFittingIdeal k (A * C) ≤ matrixFittingIdeal k A := by
  by_cases h : r ≤ k
  · simp [matrixFittingIdeal_ge_rows h]
  · have hlt : k < r := by omega
    rw [matrixFittingIdeal_of_lt hlt, matrixFittingIdeal_of_lt hlt]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
    dsimp only
    have hsub : ((A * C).submatrix p₁ p₂)ᵀ = (C.submatrix id p₂)ᵀ * (A.submatrix p₁ id)ᵀ := by
      ext i j; simp [Matrix.mul_apply, mul_comm]
    rw [← Matrix.det_transpose, hsub, det_mul_rect]
    refine Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ ?_
    have htr : (((A.submatrix p₁ id)ᵀ).submatrix q id).det = (A.submatrix p₁ q).det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [htr]
    exact mem_minorSpan A p₁ q

private lemma minorSpan_submatrix_equiv {s r₁ r₂ c₁ c₂ : ℕ}
    (A : Matrix (Fin r₂) (Fin c₂) R) (e₁ : Fin r₁ ≃ Fin r₂) (e₂ : Fin c₁ ≃ Fin c₂) :
    minorSpan s (A.submatrix e₁ e₂) = minorSpan s A := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
    dsimp only
    exact mem_minorSpan A (e₁ ∘ p₁) (e₂ ∘ p₂)
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
    dsimp only
    have h : A.submatrix p₁ p₂ = (A.submatrix e₁ e₂).submatrix (e₁.symm ∘ p₁) (e₂.symm ∘ p₂) := by
      ext i j; simp
    rw [h]
    exact mem_minorSpan (A.submatrix e₁ e₂) (e₁.symm ∘ p₁) (e₂.symm ∘ p₂)

private lemma matrixFittingIdeal_submatrix_equiv (k : ℕ) {r₁ r₂ c₁ c₂ : ℕ}
    (hr : r₁ = r₂) (A : Matrix (Fin r₂) (Fin c₂) R)
    (e₁ : Fin r₁ ≃ Fin r₂) (e₂ : Fin c₁ ≃ Fin c₂) :
    matrixFittingIdeal k (A.submatrix e₁ e₂) = matrixFittingIdeal k A := by
  subst hr
  by_cases h : r₁ ≤ k
  · simp [matrixFittingIdeal_ge_rows h]
  · have hlt : k < r₁ := by omega
    rw [matrixFittingIdeal_of_lt hlt, matrixFittingIdeal_of_lt hlt]
    exact minorSpan_submatrix_equiv A e₁ e₂

private def padTopOne {r c : ℕ} (A : Matrix (Fin r) (Fin c) R) :
    Matrix (Fin (r + 1)) (Fin (c + 1)) R :=
  Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => A i j))

private lemma padTopOne_zero_right {r c : ℕ} (A : Matrix (Fin r) (Fin c) R)
    {y : Fin (c + 1)} (hy : y ≠ 0) :
    padTopOne A 0 y = 0 := by
  obtain ⟨y', rfl⟩ := Fin.eq_succ_of_ne_zero hy
  rfl

private lemma padTopOne_zero_left {r c : ℕ} (A : Matrix (Fin r) (Fin c) R)
    {x : Fin (r + 1)} (hx : x ≠ 0) :
    padTopOne A x 0 = 0 := by
  obtain ⟨x', rfl⟩ := Fin.eq_succ_of_ne_zero hx
  rfl

private lemma padTopOne_ne_zero {r c : ℕ} (A : Matrix (Fin r) (Fin c) R)
    {x : Fin (r + 1)} {y : Fin (c + 1)} (hx : x ≠ 0) (hy : y ≠ 0) :
    padTopOne A x y = A (x.pred hx) (y.pred hy) := by
  obtain ⟨x', rfl⟩ := Fin.eq_succ_of_ne_zero hx
  obtain ⟨y', rfl⟩ := Fin.eq_succ_of_ne_zero hy
  rfl

private lemma minorSpan_succ_le {s r c : ℕ} (A : Matrix (Fin r) (Fin c) R) :
    minorSpan (s + 1) A ≤ minorSpan s A := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
  dsimp only
  rw [Matrix.det_succ_row_zero]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
  exact mem_minorSpan A (p₁ ∘ Fin.succ) (p₂ ∘ j.succAbove)

private lemma minorSpan_padTopOne {s r c : ℕ} (A : Matrix (Fin r) (Fin c) R) :
    minorSpan (s + 1) (padTopOne A) = minorSpan s A := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨q₁, q₂⟩, rfl⟩
    dsimp only
    let S := (padTopOne A).submatrix q₁ q₂
    change S.det ∈ minorSpan s A
    by_cases hinj1 : Function.Injective q₁
    · by_cases hinj2 : Function.Injective q₂
      · by_cases hrow0 : ∃ i₀ : Fin (s + 1), q₁ i₀ = 0
        · obtain ⟨i₀, hi₀⟩ := hrow0
          by_cases hcol0 : ∃ j₀ : Fin (s + 1), q₂ j₀ = 0
          · obtain ⟨j₀, hj₀⟩ := hcol0
            rw [Matrix.det_succ_row S i₀, Finset.sum_eq_single j₀]
            · refine Ideal.mul_mem_left _ _ ?_
              have hi_ne : ∀ i' : Fin s, q₁ (i₀.succAbove i') ≠ 0 := fun i' h0 =>
                Fin.succAbove_ne i₀ i' (hinj1 (h0.trans hi₀.symm))
              have hj_ne : ∀ j' : Fin s, q₂ (j₀.succAbove j') ≠ 0 := fun j' h0 =>
                Fin.succAbove_ne j₀ j' (hinj2 (h0.trans hj₀.symm))
              let p₁' : Fin s → Fin r := fun i' => (q₁ (i₀.succAbove i')).pred (hi_ne i')
              let p₂' : Fin s → Fin c := fun j' => (q₂ (j₀.succAbove j')).pred (hj_ne j')
              have hsub : S.submatrix i₀.succAbove j₀.succAbove = A.submatrix p₁' p₂' := by
                ext i' j'
                exact padTopOne_ne_zero A (hi_ne i') (hj_ne j')
              rw [hsub]
              exact mem_minorSpan A p₁' p₂'
            · intro j _ hjne
              have hq2ne : q₂ j ≠ 0 := fun h0 => hjne (hinj2 (h0.trans hj₀.symm))
              have hS0 : S i₀ j = 0 := by
                dsimp [S]
                rw [hi₀]
                exact padTopOne_zero_right A hq2ne
              rw [hS0, mul_zero, zero_mul]
            · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
          · push Not at hcol0
            have hzero : S.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i₀ fun j => by
              dsimp [S]
              rw [hi₀]
              exact padTopOne_zero_right A (hcol0 j)
            rw [hzero]; exact Ideal.zero_mem _
        · push Not at hrow0
          by_cases hcol0 : ∃ j₀ : Fin (s + 1), q₂ j₀ = 0
          · obtain ⟨j₀, hj₀⟩ := hcol0
            have hzero : S.det = 0 := Matrix.det_eq_zero_of_column_eq_zero j₀ fun i => by
              dsimp [S]
              rw [hj₀]
              exact padTopOne_zero_left A (hrow0 i)
            rw [hzero]; exact Ideal.zero_mem _
          · push Not at hcol0
            let p₁' : Fin (s + 1) → Fin r := fun i => (q₁ i).pred (hrow0 i)
            let p₂' : Fin (s + 1) → Fin c := fun j => (q₂ j).pred (hcol0 j)
            have hsub : S = A.submatrix p₁' p₂' := by
              ext i j
              exact padTopOne_ne_zero A (hrow0 i) (hcol0 j)
            rw [hsub]
            exact minorSpan_succ_le A (mem_minorSpan A p₁' p₂')
      · unfold Function.Injective at hinj2
        push Not at hinj2
        obtain ⟨j₁, j₂, hj_eq, hj_ne⟩ := hinj2
        have hzero : S.det = 0 := Matrix.det_zero_of_column_eq hj_ne fun i => by
          dsimp [S]; rw [hj_eq]
        rw [hzero]; exact Ideal.zero_mem _
    · unfold Function.Injective at hinj1
      push Not at hinj1
      obtain ⟨i₁, i₂, hi_eq, hi_ne⟩ := hinj1
      have hzero : S.det = 0 := Matrix.det_zero_of_row_eq hi_ne (by ext j; dsimp [S]; rw [hi_eq])
      rw [hzero]; exact Ideal.zero_mem _
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
    dsimp only
    let q₁ : Fin (s + 1) → Fin (r + 1) := Fin.cases 0 (fun i => (p₁ i).succ)
    let q₂ : Fin (s + 1) → Fin (c + 1) := Fin.cases 0 (fun j => (p₂ j).succ)
    have hdet : ((padTopOne A).submatrix q₁ q₂).det = (A.submatrix p₁ p₂).det := by
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
      · have h00 : ((padTopOne A).submatrix q₁ q₂) 0 0 = 1 := rfl
        have hsub : ((padTopOne A).submatrix q₁ q₂).submatrix Fin.succ (0 : Fin (s + 1)).succAbove =
            A.submatrix p₁ p₂ := by
          ext i j; rfl
        rw [Fin.val_zero, pow_zero, one_mul, h00, one_mul, hsub]
      · intro j _ hj0
        obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
        have h0j : ((padTopOne A).submatrix q₁ q₂) 0 j'.succ = 0 := rfl
        rw [h0j, mul_zero, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
    rw [← hdet]
    exact mem_minorSpan (padTopOne A) q₁ q₂

private lemma matrixFittingIdeal_padTopOne (k : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) R) :
    matrixFittingIdeal k (padTopOne A) = matrixFittingIdeal k A := by
  by_cases h : r ≤ k
  · rw [matrixFittingIdeal_ge_rows h]
    by_cases h1 : r + 1 ≤ k
    · exact matrixFittingIdeal_ge_rows h1 (padTopOne A)
    · have hkr : k = r := by omega
      subst hkr
      rw [matrixFittingIdeal_of_lt (by omega), show k + 1 - k = 1 by omega]
      rw [Ideal.eq_top_iff_one]
      have h1 : ((padTopOne A).submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)).det = 1 := by
        rw [Matrix.det_fin_one]
        rfl
      rw [← h1]
      exact mem_minorSpan (padTopOne A) _ _
  · have hlt : k < r := by omega
    have hlt1 : k < r + 1 := by omega
    rw [matrixFittingIdeal_of_lt hlt1, matrixFittingIdeal_of_lt hlt,
      show r + 1 - k = (r - k) + 1 by omega]
    exact minorSpan_padTopOne A

private def blockPadLeft (d : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) R) :
    Matrix (Fin (d + r)) (Fin (d + c)) R :=
  (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) R) 0 0 A).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

private def blockPadRight (d : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) R) :
    Matrix (Fin (r + d)) (Fin (c + d)) R :=
  (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin d) (Fin d) R)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

private lemma blockPadLeft_apply (d : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) R)
    (i : Fin (d + r)) (j : Fin (d + c)) :
    blockPadLeft d A i j =
      if hi : i.1 < d then
        if j.1 = i.1 then 1 else 0
      else
        if hj : j.1 < d then 0
        else A ⟨i.1 - d, by omega⟩ ⟨j.1 - d, by omega⟩ := by
  dsimp [blockPadLeft]
  rcases h1 : finSumFinEquiv.symm i with x | y <;>
    rcases h2 : finSumFinEquiv.symm j with x' | y'
  · have hi := congrArg (fun z => (finSumFinEquiv z).1) h1
    have hj := congrArg (fun z => (finSumFinEquiv z).1) h2
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left, Fin.val_castAdd] at hi hj
    have hlt : i.1 < d := by omega
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hlt, ↓reduceDIte, Fin.ext_iff]
    by_cases heq : x.1 = x'.1
    · have hij : j.1 = i.1 := by omega
      simp [heq, hij]
    · have hij : j.1 ≠ i.1 := by omega
      simp [heq, hij]
  · have hi := congrArg (fun z => (finSumFinEquiv z).1) h1
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left, Fin.val_castAdd] at hi
    have hj := congrArg (fun z => (finSumFinEquiv z).1) h2
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd] at hj
    have hlt : i.1 < d := by omega
    have hne : j.1 ≠ i.1 := by omega
    simp [hlt, hne]
  · have hi := congrArg (fun z => (finSumFinEquiv z).1) h1
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd] at hi
    have hj := congrArg (fun z => (finSumFinEquiv z).1) h2
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left, Fin.val_castAdd] at hj
    have hnlt : ¬ i.1 < d := by omega
    have hjlt : j.1 < d := by omega
    simp [hnlt, hjlt]
  · have hi := congrArg (fun z => (finSumFinEquiv z).1) h1
    have hj := congrArg (fun z => (finSumFinEquiv z).1) h2
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd] at hi hj
    have hnlt : ¬ i.1 < d := by omega
    have hnjlt : ¬ j.1 < d := by omega
    have hy : y = ⟨i.1 - d, by omega⟩ := by ext; dsimp; omega
    have hy' : y' = ⟨j.1 - d, by omega⟩ := by ext; dsimp; omega
    simp [hnlt, hnjlt, hy, hy']

private lemma matrixFittingIdeal_blockPadLeft (k : ℕ) :
    ∀ (d : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) R),
      matrixFittingIdeal k (blockPadLeft d A) = matrixFittingIdeal k A
  | 0, r, c, A => by
    let e₁ : Fin (0 + r) ≃ Fin r := finCongr (zero_add r)
    let e₂ : Fin (0 + c) ≃ Fin c := finCongr (zero_add c)
    have heq : blockPadLeft 0 A = A.submatrix e₁ e₂ := by
      ext i j
      rw [blockPadLeft_apply]
      simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Matrix.submatrix_apply, e₁, e₂]
      rfl
    rw [heq]
    exact matrixFittingIdeal_submatrix_equiv k (zero_add r) A e₁ e₂
  | d + 1, r, c, A => by
    have hr : (d + 1) + r = (d + r) + 1 := by omega
    have hc : (d + 1) + c = (d + c) + 1 := by omega
    let e₁ : Fin ((d + 1) + r) ≃ Fin ((d + r) + 1) := finCongr hr
    let e₂ : Fin ((d + 1) + c) ≃ Fin ((d + c) + 1) := finCongr hc
    have heq : blockPadLeft (d + 1) A = (padTopOne (blockPadLeft d A)).submatrix e₁ e₂ := by
      ext i j
      rw [blockPadLeft_apply]
      change _ = padTopOne (blockPadLeft d A) (finCongr hr i) (finCongr hc j)
      rcases Fin.eq_zero_or_eq_succ (finCongr hr i) with hi0 | ⟨i', hi'⟩ <;>
        rcases Fin.eq_zero_or_eq_succ (finCongr hc j) with hj0 | ⟨j', hj'⟩
      · have hi_val : i.1 = 0 := congrArg Fin.val hi0
        have hj_val : j.1 = 0 := congrArg Fin.val hj0
        rw [hi0, hj0]
        have hlt : i.1 < d + 1 := by omega
        have heq0 : j.1 = i.1 := by omega
        simp only [hlt, ↓reduceDIte, heq0, ↓reduceIte]
        rfl
      · have hi_val : i.1 = 0 := congrArg Fin.val hi0
        have hj_val : j.1 = j'.1 + 1 := congrArg Fin.val hj'
        rw [hi0, hj']
        have hlt : i.1 < d + 1 := by omega
        have hne0 : j.1 ≠ i.1 := by omega
        simp only [hlt, ↓reduceDIte, hne0, ↓reduceIte]
        rfl
      · have hi_val : i.1 = i'.1 + 1 := congrArg Fin.val hi'
        have hj_val : j.1 = 0 := congrArg Fin.val hj0
        rw [hi', hj0]
        have hpad : padTopOne (blockPadLeft d A) i'.succ 0 = 0 := rfl
        rw [hpad]
        by_cases hlt_i : i.1 < d + 1
        · have hne : j.1 ≠ i.1 := by omega
          simp only [hlt_i, ↓reduceDIte, hne, ↓reduceIte]
        · have hlt_j : j.1 < d + 1 := by omega
          simp only [hlt_i, ↓reduceDIte, hlt_j]
      · have hi_val : i.1 = i'.1 + 1 := congrArg Fin.val hi'
        have hj_val : j.1 = j'.1 + 1 := congrArg Fin.val hj'
        rw [hi', hj']
        have hpad : padTopOne (blockPadLeft d A) i'.succ j'.succ = blockPadLeft d A i' j' := rfl
        rw [hpad, blockPadLeft_apply]
        by_cases hlt_i : i'.1 < d
        · have hlt_i1 : i.1 < d + 1 := by omega
          by_cases heq_j : j'.1 = i'.1
          · have heq_j1 : j.1 = i.1 := by omega
            simp only [hlt_i, hlt_i1, ↓reduceDIte, heq_j, heq_j1, ↓reduceIte]
          · have hne_j1 : j.1 ≠ i.1 := by omega
            simp only [hlt_i, hlt_i1, ↓reduceDIte, heq_j, hne_j1, ↓reduceIte]
        · have hnlt_i1 : ¬ i.1 < d + 1 := by omega
          by_cases hlt_j : j'.1 < d
          · have hlt_j1 : j.1 < d + 1 := by omega
            simp only [hlt_i, hnlt_i1, ↓reduceDIte, hlt_j, hlt_j1]
          · have hnlt_j1 : ¬ j.1 < d + 1 := by omega
            have hsub_i : (⟨i.1 - (d + 1), by omega⟩ : Fin r) = ⟨i'.1 - d, by omega⟩ := by
              ext; dsimp; omega
            have hsub_j : (⟨j.1 - (d + 1), by omega⟩ : Fin c) = ⟨j'.1 - d, by omega⟩ := by
              ext; dsimp; omega
            simp only [hlt_i, hnlt_i1, ↓reduceDIte, hlt_j, hnlt_j1, hsub_i, hsub_j]
    rw [heq, matrixFittingIdeal_submatrix_equiv k hr _ e₁ e₂,
      matrixFittingIdeal_padTopOne, matrixFittingIdeal_blockPadLeft k d A]

private lemma matrixFittingIdeal_blockPadRight (k : ℕ) (d : ℕ) {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) R) :
    matrixFittingIdeal k (blockPadRight d A) = matrixFittingIdeal k A := by
  let eRow : Fin (r + d) ≃ Fin (d + r) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin r) (Fin d)).trans finSumFinEquiv)
  let eCol : Fin (c + d) ≃ Fin (d + c) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin c) (Fin d)).trans finSumFinEquiv)
  have heq : blockPadRight d A = (blockPadLeft d A).submatrix eRow eCol := by
    ext i j
    dsimp [blockPadRight, blockPadLeft, eRow, eCol]
    rcases finSumFinEquiv.symm i with x | y <;>
      rcases finSumFinEquiv.symm j with x' | y' <;>
      simp
  rw [heq, matrixFittingIdeal_submatrix_equiv k (Nat.add_comm r d) _ eRow eCol,
    matrixFittingIdeal_blockPadLeft]

/-- An explicit finite free presentation $R^c \xrightarrow{A} R^r \twoheadrightarrow M \to 0$ of an
$R$-module $M$. -/
structure ModulePresentation (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] where
  rows : ℕ
  cols : ℕ
  mat : Matrix (Fin rows) (Fin cols) R
  equivCoker : ((Fin rows → R) ⧸ LinearMap.range mat.mulVecLin) ≃ₗ[R] M

private lemma matrixFittingIdeal_le_of_coker_equiv (k : ℕ) {r₁ c₁ r₂ c₂ : ℕ}
    (A₁ : Matrix (Fin r₁) (Fin c₁) R) (A₂ : Matrix (Fin r₂) (Fin c₂) R)
    (e : ((Fin r₁ → R) ⧸ LinearMap.range A₁.mulVecLin) ≃ₗ[R]
         ((Fin r₂ → R) ⧸ LinearMap.range A₂.mulVecLin)) :
    matrixFittingIdeal k A₂ ≤ matrixFittingIdeal k A₁ := by
  classical
  let π₁ := Submodule.mkQ (LinearMap.range A₁.mulVecLin)
  let π₂ := Submodule.mkQ (LinearMap.range A₂.mulVecLin)
  have hliftP : ∀ j : Fin r₁, ∃ v : Fin r₂ → R, π₂ v = e (π₁ (Pi.single j 1)) := fun j =>
    Submodule.Quotient.mk_surjective _ (e (π₁ (Pi.single j 1)))
  choose pCol hpCol using hliftP
  let P : Matrix (Fin r₂) (Fin r₁) R := fun i j => pCol j i
  have hliftQ : ∀ j : Fin r₂, ∃ v : Fin r₁ → R, π₁ v = e.symm (π₂ (Pi.single j 1)) := fun j =>
    Submodule.Quotient.mk_surjective _ (e.symm (π₂ (Pi.single j 1)))
  choose qCol hqCol using hliftQ
  let Q : Matrix (Fin r₁) (Fin r₂) R := fun i j => qCol j i
  have hP_vec : ∀ x : Fin r₁ → R, π₂ (P.mulVecLin x) = e (π₁ x) := by
    intro x
    have hx : x = ∑ j : Fin r₁, x j • Pi.single j (1 : R) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum P.mulVecLin, map_sum π₂, map_sum π₁, map_sum e]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_smul]
    congr 1
    have hmul : P.mulVecLin (Pi.single j 1) = pCol j := by
      ext i
      change (P *ᵥ Pi.single j 1) i = pCol j i
      simp [Matrix.mulVec, dotProduct, P, Pi.single_apply]
    rw [hmul, hpCol]
  have hQ_vec : ∀ y : Fin r₂ → R, π₁ (Q.mulVecLin y) = e.symm (π₂ y) := by
    intro y
    have hy : y = ∑ j : Fin r₂, y j • Pi.single j (1 : R) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum Q.mulVecLin, map_sum π₁, map_sum π₂, map_sum e.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_smul]
    congr 1
    have hmul : Q.mulVecLin (Pi.single j 1) = qCol j := by
      ext i
      change (Q *ᵥ Pi.single j 1) i = qCol j i
      simp [Matrix.mulVec, dotProduct, Q, Pi.single_apply]
    rw [hmul, hqCol]
  have hQA2 : ∀ j : Fin c₂, ∃ w : Fin c₁ → R, A₁.mulVec w = (Q * A₂).mulVec (Pi.single j 1) := by
    intro j
    have hker : π₁ ((Q * A₂).mulVec (Pi.single j 1)) = 0 := by
      rw [← Matrix.mulVec_mulVec]
      change π₁ (Q.mulVecLin (A₂.mulVecLin (Pi.single j 1))) = 0
      rw [hQ_vec]
      have hA20 : π₂ (A₂.mulVecLin (Pi.single j 1)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨Pi.single j 1, rfl⟩
      rw [hA20, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mp hker
  choose x2Col hx2Col using hQA2
  let X₂ : Matrix (Fin c₁) (Fin c₂) R := fun i j => x2Col j i
  have hQA2_eq : Q * A₂ = A₁ * X₂ := by
    ext i j
    have h1 := congrFun (hx2Col j) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact h1.symm
  have hQP : ∀ j : Fin r₁, ∃ w : Fin c₁ → R,
      A₁.mulVec w = ((1 : Matrix (Fin r₁) (Fin r₁) R) - Q * P).mulVec (Pi.single j 1) := by
    intro j
    have hker : π₁ (((1 : Matrix (Fin r₁) (Fin r₁) R) - Q * P).mulVec (Pi.single j 1)) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, map_sub]
      change π₁ (Pi.single j 1) - π₁ (Q.mulVecLin (P.mulVecLin (Pi.single j 1))) = 0
      rw [hQ_vec, hP_vec, LinearEquiv.symm_apply_apply, sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).mp hker
  choose y1Col hy1Col using hQP
  let Y₁ : Matrix (Fin c₁) (Fin r₁) R := fun i j => y1Col j i
  have hQP_eq : (1 : Matrix (Fin r₁) (Fin r₁) R) - Q * P = A₁ * Y₁ := by
    ext i j
    have h1 := congrFun (hy1Col j) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact h1.symm
  let U : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) R :=
    (Matrix.fromBlocks (1 : Matrix (Fin r₁) (Fin r₁) R) Q (-P)
      ((1 : Matrix (Fin r₂) (Fin r₂) R) - P * Q)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  let C₁₂ : Matrix (Fin (c₁ + r₂)) (Fin (r₁ + c₂)) R :=
    (Matrix.fromBlocks Y₁ (-X₂) P A₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hsub_mul : ∀ {m n p : ℕ} {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      (M : Matrix α β R) (N : Matrix β γ R)
      (e₁ : Fin m ≃ α) (e₂ : Fin n ≃ β) (e₃ : Fin p ≃ γ),
      (M.submatrix e₁ e₂) * (N.submatrix e₂ e₃) = (M * N).submatrix e₁ e₃ := by
    intro m n p α β γ _ _ _ _ _ _ M N e₁ e₂ e₃
    ext i l
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact e₂.sum_comp (fun b => M (e₁ i) b * N b (e₃ l))
  have hfactor : blockPadLeft r₁ A₂ = U * (blockPadRight r₂ A₁) * C₁₂ := by
    have hU : U * blockPadRight r₂ A₁ =
        ((Matrix.fromBlocks (1 : Matrix (Fin r₁) (Fin r₁) R) Q (-P)
          ((1 : Matrix (Fin r₂) (Fin r₂) R) - P * Q)) *
          (Matrix.fromBlocks A₁ 0 0 (1 : Matrix (Fin r₂) (Fin r₂) R))).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm :=
      hsub_mul _ _ _ _ _
    have hUC : (U * blockPadRight r₂ A₁) * C₁₂ =
        (((Matrix.fromBlocks (1 : Matrix (Fin r₁) (Fin r₁) R) Q (-P)
          ((1 : Matrix (Fin r₂) (Fin r₂) R) - P * Q)) *
          (Matrix.fromBlocks A₁ 0 0 (1 : Matrix (Fin r₂) (Fin r₂) R))) *
          (Matrix.fromBlocks Y₁ (-X₂) P A₂)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
      rw [hU]
      exact hsub_mul _ _ _ _ _
    rw [hUC]
    dsimp [blockPadLeft]
    congr 1
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h11 : A₁ * Y₁ + Q * P = 1 := by
      rw [← hQP_eq]; abel
    have h12 : -(A₁ * X₂) + Q * A₂ = 0 := by
      rw [hQA2_eq]; abel
    have h21 : -(P * A₁ * Y₁) + (1 - P * Q) * P = 0 := by
      rw [Matrix.mul_assoc, ← hQP_eq, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      abel
    have h22 : P * A₁ * X₂ + (1 - P * Q) * A₂ = A₂ := by
      rw [Matrix.mul_assoc, ← hQA2_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      abel
    ext (i | i) (j | j) <;>
      simp [Matrix.fromBlocks, h11, h12, h21, h22, Matrix.mul_neg, Matrix.neg_mul]
  rw [← matrixFittingIdeal_blockPadLeft k r₁ A₂, ← matrixFittingIdeal_blockPadRight k r₂ A₁,
    hfactor]
  exact (matrixFittingIdeal_mul_right_le k _ _).trans (matrixFittingIdeal_mul_left_le k _ _)

/-- Kaplansky–Northcott presentation-independence for all $k$-th higher Fitting ideals ($k \ge 0$). -/
theorem matrixFittingIdeal_eq_of_coker_equiv (k : ℕ) {r₁ c₁ r₂ c₂ : ℕ}
    (A₁ : Matrix (Fin r₁) (Fin c₁) R) (A₂ : Matrix (Fin r₂) (Fin c₂) R)
    (e : ((Fin r₁ → R) ⧸ LinearMap.range A₁.mulVecLin) ≃ₗ[R]
         ((Fin r₂ → R) ⧸ LinearMap.range A₂.mulVecLin)) :
    matrixFittingIdeal k A₁ = matrixFittingIdeal k A₂ :=
  le_antisymm
    (matrixFittingIdeal_le_of_coker_equiv k A₂ A₁ e.symm)
    (matrixFittingIdeal_le_of_coker_equiv k A₁ A₂ e)

/-- The intrinsic $k$-th Fitting ideal $\operatorname{Fitt}_R^k(M)$ of a finitely presented $R$-module. -/
def fittingIdeal (k : ℕ) {M : Type*} [AddCommGroup M] [Module R M]
    (P : ModulePresentation R M) : Ideal R :=
  matrixFittingIdeal k P.mat

/-- The $r \times (r + 1)$ presentation matrix
$\mathcal{P}_r(t, u_1, u_2) = \begin{pmatrix} t u_1 & t u_2 & 0 \\ 0 & 0 & t I_{r-1} \end{pmatrix}$
of $A / (t u_1, t u_2) \oplus (A / (t))^{r - 1}$ for base rank $r = m + 1 \ge 1$. -/
def posRankSelmerMatrix (m : ℕ) (t u₁ u₂ : R) :
    Matrix (Fin (1 + m)) (Fin (2 + m)) R :=
  (Matrix.fromBlocks
    (Matrix.of ![![t * u₁, t * u₂]] : Matrix (Fin 1) (Fin 2) R)
    (0 : Matrix (Fin 1) (Fin m) R)
    (0 : Matrix (Fin m) (Fin 2) R)
    (t • (1 : Matrix (Fin m) (Fin m) R))).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

private def posRankUnscaledMatrix (m : ℕ) (u₁ u₂ : R) :
    Matrix (Fin (1 + m)) (Fin (2 + m)) R :=
  (Matrix.fromBlocks
    (Matrix.of ![![u₁, u₂]] : Matrix (Fin 1) (Fin 2) R)
    (0 : Matrix (Fin 1) (Fin m) R)
    (0 : Matrix (Fin m) (Fin 2) R)
    (1 : Matrix (Fin m) (Fin m) R)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

private lemma posRankSelmerMatrix_eq_smul (m : ℕ) (t u₁ u₂ : R) :
    posRankSelmerMatrix m t u₁ u₂ = t • posRankUnscaledMatrix m u₁ u₂ := by
  ext i j
  dsimp [posRankSelmerMatrix, posRankUnscaledMatrix]
  rcases finSumFinEquiv.symm i with x | y <;>
    rcases finSumFinEquiv.symm j with x' | y'
  · fin_cases x; fin_cases x' <;> simp
  · simp
  · simp
  · simp

/-- **All Higher Fitting Ideals of the Positive-Rank Split Selmer Presentation ($r = m + 1 \ge 1$)**:
- For $k = 0$: $\operatorname{Fitt}^0 = (t^{m+1} u_1,\; t^{m+1} u_2)$;
- For $1 \le k \le m$: $\operatorname{Fitt}^k = (t^{m + 1 - k})$;
- For $k \ge m + 1$: $\operatorname{Fitt}^k = \top$. -/
theorem positiveRank_higherFitting_decomposition (m : ℕ) (t u₁ u₂ : R) :
    matrixFittingIdeal 0 (posRankSelmerMatrix m t u₁ u₂) =
      Ideal.span {t ^ (m + 1) * u₁, t ^ (m + 1) * u₂} ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ m →
      matrixFittingIdeal k (posRankSelmerMatrix m t u₁ u₂) =
        Ideal.span {t ^ (m + 1 - k)}) ∧
    (∀ k : ℕ, m + 1 ≤ k →
      matrixFittingIdeal k (posRankSelmerMatrix m t u₁ u₂) = ⊤) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [posRankSelmerMatrix_eq_smul, matrixFittingIdeal_of_lt (by omega),
      show 1 + m - 0 = 1 + m by omega]
    set M₀ := posRankUnscaledMatrix m u₁ u₂
    have hpow : t ^ (1 + m) = t ^ (m + 1) := by rw [Nat.add_comm]
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
      dsimp only
      have hsmul : ((t • M₀).submatrix p₁ p₂).det = t ^ (m + 1) * (M₀.submatrix p₁ p₂).det := by
        change (t • (M₀.submatrix p₁ p₂)).det = _
        rw [Matrix.det_smul, Fintype.card_fin, hpow]
      rw [hsmul]
      have hmem : (M₀.submatrix p₁ p₂).det ∈ Ideal.span ({u₁, u₂} : Set R) := by
        let I := Ideal.span ({u₁, u₂} : Set R)
        let π := Ideal.Quotient.mk I
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change π (M₀.submatrix p₁ p₂).det = 0
        rw [RingHom.map_det]
        by_cases hinj : Function.Injective p₁
        · have hsurj : Function.Surjective p₁ := Finite.surjective_of_injective hinj
          obtain ⟨i₀, hi₀⟩ := hsurj (finSumFinEquiv (Sum.inl 0))
          refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j => ?_
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, hi₀,
            M₀, posRankUnscaledMatrix, Equiv.symm_apply_apply]
          rcases finSumFinEquiv.symm (p₂ j) with x' | y'
          · fin_cases x'
            · change π u₁ = 0
              exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
            · change π u₂ = 0
              exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
          · simp
        · unfold Function.Injective at hinj
          push Not at hinj
          obtain ⟨i₁, i₂, hi_eq, hi_ne⟩ := hinj
          exact Matrix.det_zero_of_row_eq hi_ne (by ext j; simp [hi_eq])
      rw [SetLike.mem_coe]
      rw [Ideal.mem_span_pair] at hmem ⊢
      obtain ⟨a, b, hab⟩ := hmem
      refine ⟨a, b, ?_⟩
      calc a * (t ^ (m + 1) * u₁) + b * (t ^ (m + 1) * u₂)
          = t ^ (m + 1) * (a * u₁ + b * u₂) := by ring
        _ = t ^ (m + 1) * (M₀.submatrix p₁ p₂).det := by rw [hab]
    · have hcol : ∀ (c₀ : Fin 2) (v : R), (![u₁, u₂] c₀ = v) →
          t ^ (m + 1) * v ∈ minorSpan (1 + m) (t • M₀) := by
        intro c₀ v hv
        let p₂ : Fin (1 + m) → Fin (2 + m) := fun i =>
          match finSumFinEquiv.symm i with
          | Sum.inl _ => finSumFinEquiv (Sum.inl c₀)
          | Sum.inr r => finSumFinEquiv (Sum.inr r)
        have hdet0 : (M₀.submatrix id p₂).det = v := by
          rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
          have hblk : (M₀.submatrix id p₂).submatrix finSumFinEquiv finSumFinEquiv =
              Matrix.fromBlocks (Matrix.of ![![v]] : Matrix (Fin 1) (Fin 1) R) 0 0
                (1 : Matrix (Fin m) (Fin m) R) := by
            ext (x | r) (x' | r')
            · fin_cases x; fin_cases x'
              simp [M₀, posRankUnscaledMatrix, p₂, hv]
            · simp [M₀, posRankUnscaledMatrix, p₂]
            · simp [M₀, posRankUnscaledMatrix, p₂]
            · simp [M₀, posRankUnscaledMatrix, p₂]
          rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one, Matrix.det_one]
          simp
        have hsmul : ((t • M₀).submatrix id p₂).det = t ^ (m + 1) * v := by
          change (t • (M₀.submatrix id p₂)).det = _
          rw [Matrix.det_smul, Fintype.card_fin, hpow, hdet0]
        rw [← hsmul]
        exact mem_minorSpan (t • M₀) id p₂
      refine Ideal.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hcol 0 u₁ rfl
      · exact hcol 1 u₂ rfl
  · intro k hk1 hkm
    rw [posRankSelmerMatrix_eq_smul, matrixFittingIdeal_of_lt (by omega),
      show 1 + m - k = m + 1 - k by omega]
    set s := m + 1 - k
    set M₀ := posRankUnscaledMatrix m u₁ u₂
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
      dsimp only
      have hsmul : ((t • M₀).submatrix p₁ p₂).det = t ^ s * (M₀.submatrix p₁ p₂).det := by
        change (t • (M₀.submatrix p₁ p₂)).det = _
        rw [Matrix.det_smul, Fintype.card_fin]
      rw [SetLike.mem_coe, hsmul, Ideal.mem_span_singleton]
      exact ⟨(M₀.submatrix p₁ p₂).det, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      let p₁ : Fin s → Fin (1 + m) := fun i => finSumFinEquiv (Sum.inr ⟨i.1, by omega⟩)
      let p₂ : Fin s → Fin (2 + m) := fun i => finSumFinEquiv (Sum.inr ⟨i.1, by omega⟩)
      have hsub1 : M₀.submatrix p₁ p₂ = (1 : Matrix (Fin s) (Fin s) R) := by
        ext i j
        simp only [M₀, posRankUnscaledMatrix, p₁, p₂, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Fin.ext_iff]
      have hsmul : ((t • M₀).submatrix p₁ p₂).det = t ^ s := by
        change (t • (M₀.submatrix p₁ p₂)).det = _
        rw [hsub1, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      rw [← hsmul]
      exact mem_minorSpan (t • M₀) p₁ p₂
  · intro k hmk
    exact matrixFittingIdeal_ge_rows (by omega) _

/-- **Nakayama Freeness Splitting of Pollack's Relaxed Dual Selmer Module (`064932Z`)**:
Let $H$ be an $R$-module and $t \in R$. Suppose $t H$ is free of rank $1$ over $R$ with generator
$g = t \cdot e$ ($e \in H$), i.e., every $t \cdot y$ ($y \in H$) has the form $a \cdot (t \cdot e)$
for some $a \in R$, and $a \cdot (t \cdot e) = 0 \implies a = 0$. Then $H$ splits canonically as
$$
R \times H[t] \;\xrightarrow{\;\sim\;}\; H, \qquad (a, z) \longmapsto a \cdot e + z,
$$
where $H[t] = \ker(t \cdot - : H \to H)$ is the $t$-torsion submodule. -/
def nakayamaRelaxedSplitting
    {H : Type*} [AddCommGroup H] [Module R H]
    (t : R) (e : H)
    (hgen : ∀ y : H, ∃ a : R, t • y = a • (t • e))
    (hfree : ∀ a : R, a • (t • e) = 0 → a = 0) :
    (R × LinearMap.ker (LinearMap.lsmul R H t)) ≃ₗ[R] H :=
  LinearEquiv.ofBijective
    { toFun := fun p => p.1 • e + p.2.1
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
          smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
    ⟨fun p q hpq => by
      have hsub : (p.1 - q.1) • e + (p.2.1 - q.2.1) = 0 := by
        calc (p.1 - q.1) • e + (p.2.1 - q.2.1)
            = (p.1 • e + p.2.1) - (q.1 • e + q.2.1) := by
              rw [sub_smul]
              abel
          _ = 0 := sub_eq_zero.mpr hpq
      have ht : (p.1 - q.1) • (t • e) = 0 := by
        have hp2 : t • p.2.1 = 0 := p.2.2
        have hq2 : t • q.2.1 = 0 := q.2.2
        have h1 : t • ((p.1 - q.1) • e + (p.2.1 - q.2.1)) = 0 := by rw [hsub, smul_zero]
        rw [smul_add, smul_sub, hp2, hq2, sub_zero, add_zero, smul_comm] at h1
        exact h1
      have ha : p.1 = q.1 := sub_eq_zero.mp (hfree (p.1 - q.1) ht)
      rw [ha, sub_self, zero_smul, zero_add, sub_eq_zero] at hsub
      exact Prod.ext ha (Subtype.ext hsub),
    fun y => by
      obtain ⟨a, ha⟩ := hgen y
      refine ⟨(a, ⟨y - a • e, ?_⟩), ?_⟩
      · change t • (y - a • e) = 0
        rw [smul_sub, ha, smul_comm, sub_self]
      · simp⟩

end HigherFittingIdeals

section WildSingleJumpAndAlternatingVisibility

/-- Alternating totient degree sequence $q_0 = q_1 = 0$, $q_{n+2} = (p - 1) p^n + q_n$. -/
def wildTowerDeg (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => (p - 1) * p ^ n + wildTowerDeg p n

lemma wildTowerDeg_add_succ (p : ℕ) (hp : 1 ≤ p) :
    ∀ m : ℕ, wildTowerDeg p (m + 1) + wildTowerDeg p m = p ^ m - 1
  | 0 => by simp [wildTowerDeg]
  | 1 => by simp [wildTowerDeg]
  | m + 2 => by
    have ih := wildTowerDeg_add_succ p hp (m + 1)
    simp only [wildTowerDeg] at ih ⊢
    have hpow : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp
    have hmul : (p - 1) * p ^ (m + 1) + p ^ (m + 1) = p ^ (m + 2) := by
      calc (p - 1) * p ^ (m + 1) + p ^ (m + 1)
          = (p - 1) * p ^ (m + 1) + 1 * p ^ (m + 1) := by rw [one_mul]
        _ = (p - 1 + 1) * p ^ (m + 1) := (Nat.add_mul _ _ _).symm
        _ = p * p ^ (m + 1) := by rw [Nat.sub_add_cancel hp]
        _ = p ^ (m + 2) := by ring
    omega

lemma wildTowerDeg_strictMono_even :
    StrictMono (fun m : ℕ => 2 * wildTowerDeg 3 (2 * (m + 1))) := by
  refine strictMono_nat_of_lt_succ (fun m => ?_)
  have h1 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by ring
  rw [h1, wildTowerDeg]
  have hpos : 0 < (3 - 1) * 3 ^ (2 * (m + 1)) := by positivity
  omega

/-- **Exact Alternating Visibility Dimension Law ($p = 3$, $n \ge 3$)**:
For $q_n = \operatorname{wildTowerDeg} 3\; n$ and post-jump Selmer step dimension
$q'_n = 9 q_{n-2}$, one has $9 q_{n-2} \le q_n$ and
$$
d_n := q_n - 9 q_{n-2} = \begin{cases} 6 & (n \text{ odd}), \\ 2 & (n \text{ even}), \end{cases}
\qquad
7 - d_n = \begin{cases} 1 & (n \text{ odd}), \\ 5 & (n \text{ even}). \end{cases}
$$ -/
theorem alternating_postJump_visibility_dim :
    ∀ k : ℕ,
      (9 * wildTowerDeg 3 (2 * k + 1) ≤ wildTowerDeg 3 (2 * k + 3) ∧
        wildTowerDeg 3 (2 * k + 3) - 9 * wildTowerDeg 3 (2 * k + 1) = 6 ∧
        7 - (wildTowerDeg 3 (2 * k + 3) - 9 * wildTowerDeg 3 (2 * k + 1)) = 1) ∧
      (9 * wildTowerDeg 3 (2 * k + 2) ≤ wildTowerDeg 3 (2 * k + 4) ∧
        wildTowerDeg 3 (2 * k + 4) - 9 * wildTowerDeg 3 (2 * k + 2) = 2 ∧
        7 - (wildTowerDeg 3 (2 * k + 4) - 9 * wildTowerDeg 3 (2 * k + 2)) = 5)
  | 0 => by decide
  | k + 1 => by
    obtain ⟨⟨hle_odd, hdiff_odd, _⟩, ⟨hle_even, hdiff_even, _⟩⟩ :=
      alternating_postJump_visibility_dim k
    have hodd_rec : wildTowerDeg 3 (2 * (k + 1) + 3) =
        2 * 3 ^ (2 * k + 3) + wildTowerDeg 3 (2 * k + 3) := by
      change wildTowerDeg 3 ((2 * k + 3) + 2) = _
      rfl
    have hodd_prev : wildTowerDeg 3 (2 * (k + 1) + 1) =
        2 * 3 ^ (2 * k + 1) + wildTowerDeg 3 (2 * k + 1) := by
      change wildTowerDeg 3 ((2 * k + 1) + 2) = _
      rfl
    have heven_rec : wildTowerDeg 3 (2 * (k + 1) + 4) =
        2 * 3 ^ (2 * k + 4) + wildTowerDeg 3 (2 * k + 4) := by
      change wildTowerDeg 3 ((2 * k + 4) + 2) = _
      rfl
    have heven_prev : wildTowerDeg 3 (2 * (k + 1) + 2) =
        2 * 3 ^ (2 * k + 2) + wildTowerDeg 3 (2 * k + 2) := by
      change wildTowerDeg 3 ((2 * k + 2) + 2) = _
      rfl
    have hpow_odd : 9 * (2 * 3 ^ (2 * k + 1)) = 2 * 3 ^ (2 * k + 3) := by ring
    have hpow_even : 9 * (2 * 3 ^ (2 * k + 2)) = 2 * 3 ^ (2 * k + 4) := by ring
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> omega

/-- Cyclotomic power series $F_i = \Phi_{p^i}(1 + X) \in \mathbb{Z}_p\llbracket X \rrbracket$ ($i \ge 1$). -/
def towerCyclo (p : ℕ) [Fact p.Prime] : ℕ → PowerSeries ℤ_[p]
  | 0 => 1
  | i + 1 => ∑ k ∈ Finset.range p, (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (k * p ^ i)

/-- Pollack's recurrence $U_0(f) = f$, $U_1(f) = 1$, $U_{i+1}(f) = a U_i(f) - F_i U_{i-1}(f)$
for **arbitrary** (possibly non-unit) $f \in \mathbb{Z}_p\llbracket X \rrbracket$. -/
def towerRecurrenceU (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    ℕ → PowerSeries ℤ_[p]
  | 0 => f
  | 1 => 1
  | i + 2 =>
      PowerSeries.C a * towerRecurrenceU p a f (i + 1) -
        towerCyclo p (i + 1) * towerRecurrenceU p a f i

/-- Basis solutions $A_j = U_j(0)$ and $B_j$ (`B_0 = 1, B_1 = 0`) giving $U_j(f) = A_j + f B_j$. -/
def towerBasisA (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) : ℕ → PowerSeries ℤ_[p] :=
  towerRecurrenceU p a 0

def towerBasisB (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) : ℕ → PowerSeries ℤ_[p]
  | 0 => 1
  | 1 => 0
  | i + 2 =>
      PowerSeries.C a * towerBasisB p a (i + 1) -
        towerCyclo p (i + 1) * towerBasisB p a i

lemma towerRecurrenceU_eq_A_add_f_mul_B (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (f : PowerSeries ℤ_[p]) :
    ∀ j : ℕ, towerRecurrenceU p a f j = towerBasisA p a j + f * towerBasisB p a j
  | 0 => by simp [towerRecurrenceU, towerBasisA, towerBasisB]
  | 1 => by simp [towerRecurrenceU, towerBasisA, towerBasisB]
  | j + 2 => by
    have ih1 := towerRecurrenceU_eq_A_add_f_mul_B p a f (j + 1)
    have ih0 := towerRecurrenceU_eq_A_add_f_mul_B p a f j
    simp only [towerRecurrenceU, towerBasisA, towerBasisB] at ih1 ih0 ⊢
    rw [ih1, ih0]
    ring

/-- Finite-layer ideal $I_n(f) = (U_n(f), F_n U_{n-1}(f)) \trianglelefteq \mathbb{Z}_p\llbracket X \rrbracket$. -/
def towerKernelIdeal (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    ℕ → Ideal (PowerSeries ℤ_[p])
  | 0 => ⊤
  | n + 1 =>
      Ideal.span {towerRecurrenceU p a f (n + 1), towerCyclo p (n + 1) * towerRecurrenceU p a f n}

/-- Layer-$j$ corank-jump predicate: $\Phi_{p^j}(1 + X)$ divides $U_j(f)$ rationally (i.e., after
inverting $p$, equivalently $p^m U_j(f) \in (\Phi_{p^j}(1 + X))$ for some $m \in \mathbb{N}$, which
by Gauss/Weierstrass primitivity of monic $\Phi_{p^j}(1 + X)$ is equivalent to
$U_j(f) \in \operatorname{Ideal.span} \{\operatorname{towerCyclo} p j\}$). -/
def HasLayerCorankJump (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (f : PowerSeries ℤ_[p]) (j : ℕ) : Prop :=
  1 ≤ j ∧ towerRecurrenceU p a f j ∈ Ideal.span {towerCyclo p j}

section WildThreeProofs

private instance fact_prime_three_local : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma padic3_toZMod_eq_zero_iff (x : ℤ_[3]) :
    PadicInt.toZMod (p := 3) x = 0 ↔ (3 : ℤ_[3]) ∣ x := by
  calc PadicInt.toZMod (p := 3) x = 0
      ↔ x ∈ RingHom.ker (PadicInt.toZMod (p := 3)) := Iff.rfl
    _ ↔ x ∈ IsLocalRing.maximalIdeal ℤ_[3] := by rw [PadicInt.ker_toZMod]
    _ ↔ x ∈ Ideal.span {(3 : ℤ_[3])} := by
      rw [PadicInt.maximalIdeal_eq_span_p]
      norm_num
    _ ↔ (3 : ℤ_[3]) ∣ x := Ideal.mem_span_singleton

private lemma padic3_isUnit_iff_toZMod_ne_zero (x : ℤ_[3]) :
    IsUnit x ↔ PadicInt.toZMod (p := 3) x ≠ 0 := by
  rw [← not_iff_not, Classical.not_not]
  calc ¬ IsUnit x
      ↔ x ∈ nonunits ℤ_[3] := Iff.rfl
    _ ↔ x ∈ IsLocalRing.maximalIdeal ℤ_[3] := (IsLocalRing.mem_maximalIdeal x).symm
    _ ↔ x ∈ RingHom.ker (PadicInt.toZMod (p := 3)) := by rw [PadicInt.ker_toZMod]
    _ ↔ PadicInt.toZMod (p := 3) x = 0 := Iff.rfl

private lemma padic3_three_ne_zero : (3 : ℤ_[3]) ≠ 0 := by norm_num

private lemma powerSeries_eq_three_mul_of_map_toZMod_eq_zero {g : PowerSeries ℤ_[3]}
    (h : PowerSeries.map (PadicInt.toZMod (p := 3)) g = 0) :
    ∃ q : PowerSeries ℤ_[3], g = 3 * q := by
  have hdvd : ∀ k : ℕ, ∃ c : ℤ_[3], PowerSeries.coeff k g = 3 * c := by
    intro k
    apply (padic3_toZMod_eq_zero_iff _).mp
    have hk := congrArg (PowerSeries.coeff k) h
    simpa using hk
  choose c hc using hdvd
  refine ⟨PowerSeries.mk c, ?_⟩
  ext k
  rw [hc k, ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

private lemma three_eq_zero_zmod3_ps : (3 : PowerSeries (ZMod 3)) = 0 := by
  rw [← map_ofNat PowerSeries.C 3]
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [h3, map_zero]

private lemma one_add_X_pow_three_pow_mod3 :
    ∀ m : ℕ, (1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ (3 ^ m) =
      1 + PowerSeries.X ^ (3 ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_mul, one_add_X_pow_three_pow_mod3 m]
    set Y : PowerSeries (ZMod 3) := PowerSeries.X ^ (3 ^ m)
    calc (1 + Y) ^ 3
        = 1 + Y ^ 3 + 3 * (Y + Y ^ 2) := by ring
      _ = 1 + Y ^ 3 := by rw [three_eq_zero_zmod3_ps, zero_mul, add_zero]
      _ = 1 + PowerSeries.X ^ (3 ^ (m + 1)) := by
        dsimp [Y]
        rw [← pow_mul, ← pow_succ]

private lemma map_toZMod_towerCyclo_succ (m : ℕ) :
    PowerSeries.map (PadicInt.toZMod (p := 3)) (towerCyclo 3 (m + 1)) =
      PowerSeries.X ^ (2 * 3 ^ m) := by
  simp only [towerCyclo, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    zero_mul, pow_zero, one_mul, map_add, map_one, map_pow, PowerSeries.map_X]
  have h2 : (1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ (2 * 3 ^ m) =
      ((1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ (3 ^ m)) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [h2, one_add_X_pow_three_pow_mod3 m]
  set Y : PowerSeries (ZMod 3) := PowerSeries.X ^ (3 ^ m)
  calc 1 + (1 + Y) + (1 + Y) ^ 2
      = Y ^ 2 + 3 * (1 + Y) := by ring
    _ = Y ^ 2 := by rw [three_eq_zero_zmod3_ps, zero_mul, add_zero]
    _ = PowerSeries.X ^ (2 * 3 ^ m) := by
      dsimp [Y]
      rw [← pow_mul, mul_comm]

private lemma constantCoeff_towerCyclo_succ (m : ℕ) :
    PowerSeries.constantCoeff (towerCyclo 3 (m + 1)) = 3 := by
  simp only [towerCyclo, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    zero_mul, pow_zero, map_add, map_one, map_pow, PowerSeries.constantCoeff_X, add_zero, one_pow]
  norm_num

private lemma towerCyclo_decomp (m : ℕ) :
    ∃ Q : (PowerSeries ℤ_[3])ˣ,
      towerCyclo 3 (m + 1) = PowerSeries.X ^ (2 * 3 ^ m) + 3 * Q.val ∧
      PowerSeries.constantCoeff Q.val = 1 := by
  have hmap : PowerSeries.map (PadicInt.toZMod (p := 3))
      (towerCyclo 3 (m + 1) - PowerSeries.X ^ (2 * 3 ^ m)) = 0 := by
    rw [map_sub, map_toZMod_towerCyclo_succ, map_pow, PowerSeries.map_X, sub_self]
  obtain ⟨q, hq⟩ := powerSeries_eq_three_mul_of_map_toZMod_eq_zero hmap
  have heq : towerCyclo 3 (m + 1) = PowerSeries.X ^ (2 * 3 ^ m) + 3 * q := by
    calc towerCyclo 3 (m + 1)
        = PowerSeries.X ^ (2 * 3 ^ m) + (towerCyclo 3 (m + 1) - PowerSeries.X ^ (2 * 3 ^ m)) := by
          abel
      _ = PowerSeries.X ^ (2 * 3 ^ m) + 3 * q := by rw [hq]
  have hphi_pos : 0 < 2 * 3 ^ m := by positivity
  have hcX : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℤ_[3]) ^ (2 * 3 ^ m)) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hphi_pos.ne']
  have hcq : PowerSeries.constantCoeff q = 1 := by
    have hc := congrArg PowerSeries.constantCoeff heq
    rw [constantCoeff_towerCyclo_succ, map_add, hcX, zero_add, map_mul, map_ofNat] at hc
    have hsub : (3 : ℤ_[3]) * (PowerSeries.constantCoeff q - 1) = 0 := by
      calc (3 : ℤ_[3]) * (PowerSeries.constantCoeff q - 1)
          = 3 * PowerSeries.constantCoeff q - 3 := by ring
        _ = 0 := by rw [← hc, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left padic3_three_ne_zero)
  have hu : IsUnit q := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hcq]; exact isUnit_one)
  exact ⟨hu.unit, heq, hcq⟩

private lemma three_eq_in_towerCyclo (m : ℕ) :
    ∃ Q : (PowerSeries ℤ_[3])ˣ,
      (3 : PowerSeries ℤ_[3]) =
        (↑Q⁻¹ : PowerSeries ℤ_[3]) * towerCyclo 3 (m + 1) -
          (↑Q⁻¹ : PowerSeries ℤ_[3]) * PowerSeries.X ^ (2 * 3 ^ m) := by
  obtain ⟨Q, hQ, _⟩ := towerCyclo_decomp m
  refine ⟨Q, ?_⟩
  calc (3 : PowerSeries ℤ_[3])
      = 3 * (Q.val * (↑Q⁻¹ : PowerSeries ℤ_[3])) := by rw [Units.mul_inv, mul_one]
    _ = (↑Q⁻¹ : PowerSeries ℤ_[3]) * (PowerSeries.X ^ (2 * 3 ^ m) + 3 * Q.val) -
          (↑Q⁻¹ : PowerSeries ℤ_[3]) * PowerSeries.X ^ (2 * 3 ^ m) := by ring
    _ = (↑Q⁻¹ : PowerSeries ℤ_[3]) * towerCyclo 3 (m + 1) -
          (↑Q⁻¹ : PowerSeries ℤ_[3]) * PowerSeries.X ^ (2 * 3 ^ m) := by rw [← hQ]

private lemma coeff_X_pow_mul_general {S : Type*} [CommRing S] :
    ∀ (k m : ℕ) (φ : PowerSeries S),
      PowerSeries.coeff m (PowerSeries.X ^ k * φ) =
        if k ≤ m then PowerSeries.coeff (m - k) φ else 0
  | 0, m, φ => by simp
  | k + 1, 0, φ => by
    have h : PowerSeries.X ^ (k + 1) * φ = PowerSeries.X * (PowerSeries.X ^ k * φ) := by ring
    rw [h]
    simp
  | k + 1, m + 1, φ => by
    have h : PowerSeries.X ^ (k + 1) * φ = PowerSeries.X * (PowerSeries.X ^ k * φ) := by ring
    rw [h, PowerSeries.coeff_succ_X_mul, coeff_X_pow_mul_general k m φ]
    by_cases hle : k ≤ m
    · have hle1 : k + 1 ≤ m + 1 := by omega
      have hsub : m + 1 - (k + 1) = m - k := by omega
      simp [hle, hle1, hsub]
    · have hnle1 : ¬ k + 1 ≤ m + 1 := by omega
      simp [hle, hnle1]

private def HasPiOrder (n : ℕ) (g : PowerSeries ℤ_[3]) (d : ℕ) : Prop :=
  ∃ (u : (PowerSeries ℤ_[3])ˣ) (q r : PowerSeries ℤ_[3]),
    g = u.val * PowerSeries.X ^ d + towerCyclo 3 (n + 1) * q + PowerSeries.X ^ (d + 1) * r

private def MemPiTail (n : ℕ) (g : PowerSeries ℤ_[3]) (d : ℕ) : Prop :=
  ∃ q r : PowerSeries ℤ_[3],
    g = towerCyclo 3 (n + 1) * q + PowerSeries.X ^ d * r

private lemma hasPiOrder_imp_memPiTail {n d d' : ℕ} {g : PowerSeries ℤ_[3]}
    (h : HasPiOrder n g d) (hle : d' ≤ d) :
    MemPiTail n g d' := by
  obtain ⟨u, q, r, hg⟩ := h
  refine ⟨q, PowerSeries.X ^ (d - d') * (u.val + PowerSeries.X * r), ?_⟩
  have h1 : PowerSeries.X ^ d' * (PowerSeries.X ^ (d - d') * (u.val + PowerSeries.X * r)) =
      u.val * PowerSeries.X ^ d + PowerSeries.X ^ (d + 1) * r := by
    calc PowerSeries.X ^ d' * (PowerSeries.X ^ (d - d') * (u.val + PowerSeries.X * r))
        = (PowerSeries.X ^ d' * PowerSeries.X ^ (d - d')) * (u.val + PowerSeries.X * r) := by ring
      _ = PowerSeries.X ^ d * (u.val + PowerSeries.X * r) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      _ = u.val * PowerSeries.X ^ d + PowerSeries.X ^ (d + 1) * r := by
        rw [pow_succ]; ring
  rw [hg, h1]
  ring

private lemma memPiTail_mul_right {n d : ℕ} {g : PowerSeries ℤ_[3]}
    (h : MemPiTail n g d) (b : PowerSeries ℤ_[3]) :
    MemPiTail n (g * b) d := by
  obtain ⟨q, r, hg⟩ := h
  exact ⟨q * b, r * b, by rw [hg]; ring⟩

private lemma memPiTail_mul_hasPiOrder {n d₁ d₂ : ℕ} {g₁ g₂ : PowerSeries ℤ_[3]}
    (h₁ : MemPiTail n g₁ d₁) (h₂ : HasPiOrder n g₂ d₂) :
    MemPiTail n (g₁ * g₂) (d₁ + d₂) := by
  obtain ⟨q₁, r₁, hg₁⟩ := h₁
  obtain ⟨u₂, q₂, r₂, hg₂⟩ := h₂
  refine ⟨q₁ * g₂ + r₁ * PowerSeries.X ^ d₁ * q₂, r₁ * (u₂.val + PowerSeries.X * r₂), ?_⟩
  calc g₁ * g₂
      = towerCyclo 3 (n + 1) * q₁ * g₂ + PowerSeries.X ^ d₁ * r₁ * g₂ := by rw [hg₁]; ring
    _ = towerCyclo 3 (n + 1) * q₁ * g₂ +
          PowerSeries.X ^ d₁ * r₁ *
            (u₂.val * PowerSeries.X ^ d₂ + towerCyclo 3 (n + 1) * q₂ +
              PowerSeries.X ^ (d₂ + 1) * r₂) := by rw [hg₂]
    _ = towerCyclo 3 (n + 1) * (q₁ * g₂ + r₁ * PowerSeries.X ^ d₁ * q₂) +
          (PowerSeries.X ^ d₁ * PowerSeries.X ^ d₂) * (r₁ * (u₂.val + PowerSeries.X * r₂)) := by
        rw [pow_succ]; ring
    _ = towerCyclo 3 (n + 1) * (q₁ * g₂ + r₁ * PowerSeries.X ^ d₁ * q₂) +
          PowerSeries.X ^ (d₁ + d₂) * (r₁ * (u₂.val + PowerSeries.X * r₂)) := by
        rw [← pow_add]

private lemma hasPiOrder_one (n : ℕ) : HasPiOrder n 1 0 :=
  ⟨1, 0, 0, by simp⟩

private lemma hasPiOrder_neg {n d : ℕ} {g : PowerSeries ℤ_[3]} (h : HasPiOrder n g d) :
    HasPiOrder n (-g) d := by
  obtain ⟨u, q, r, hg⟩ := h
  refine ⟨-u, -q, -r, ?_⟩
  rw [hg]
  simp only [Units.val_neg]
  ring

private lemma hasPiOrder_const_three_mul (n : ℕ) (eps : (ℤ_[3])ˣ) :
    HasPiOrder n (PowerSeries.C ((3 : ℤ_[3]) * eps.val)) (2 * 3 ^ n) := by
  obtain ⟨Q, h3⟩ := three_eq_in_towerCyclo n
  let u_eps : (PowerSeries ℤ_[3])ˣ := Units.map PowerSeries.C.toMonoidHom eps
  refine ⟨-u_eps * Q⁻¹, u_eps.val * (↑Q⁻¹ : PowerSeries ℤ_[3]), 0, ?_⟩
  have hC : PowerSeries.C ((3 : ℤ_[3]) * eps.val) = u_eps.val * (3 : PowerSeries ℤ_[3]) := by
    dsimp [u_eps]
    rw [map_mul, map_ofNat]
    ring
  rw [hC, h3]
  simp only [Units.val_mul, Units.val_neg, mul_zero, add_zero]
  ring

private lemma hasPiOrder_towerCyclo_lt {n i : ℕ} (hi : i < n) :
    HasPiOrder n (towerCyclo 3 (i + 1)) (2 * 3 ^ i) := by
  obtain ⟨Qi, hFi, _⟩ := towerCyclo_decomp i
  obtain ⟨Qn, h3⟩ := three_eq_in_towerCyclo n
  have hlt : 2 * 3 ^ i < 2 * 3 ^ n := by
    have hp : 3 ^ i < 3 ^ n := Nat.pow_lt_pow_right (by decide) hi
    omega
  have hle : 2 * 3 ^ i + 1 ≤ 2 * 3 ^ n := by omega
  refine ⟨1, (↑Qn⁻¹ : PowerSeries ℤ_[3]) * Qi.val,
    -(↑Qn⁻¹ : PowerSeries ℤ_[3]) * Qi.val * PowerSeries.X ^ (2 * 3 ^ n - (2 * 3 ^ i + 1)), ?_⟩
  have hpow : PowerSeries.X ^ (2 * 3 ^ i + 1) * PowerSeries.X ^ (2 * 3 ^ n - (2 * 3 ^ i + 1)) =
      (PowerSeries.X : PowerSeries ℤ_[3]) ^ (2 * 3 ^ n) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hFi, h3]
  calc PowerSeries.X ^ (2 * 3 ^ i) +
        ((↑Qn⁻¹ : PowerSeries ℤ_[3]) * towerCyclo 3 (n + 1) -
          (↑Qn⁻¹ : PowerSeries ℤ_[3]) * PowerSeries.X ^ (2 * 3 ^ n)) * Qi.val
      = (1 : (PowerSeries ℤ_[3])ˣ).val * PowerSeries.X ^ (2 * 3 ^ i) +
          towerCyclo 3 (n + 1) * ((↑Qn⁻¹ : PowerSeries ℤ_[3]) * Qi.val) -
          (↑Qn⁻¹ : PowerSeries ℤ_[3]) * Qi.val * PowerSeries.X ^ (2 * 3 ^ n) := by
        simp only [Units.val_one]; ring
    _ = (1 : (PowerSeries ℤ_[3])ˣ).val * PowerSeries.X ^ (2 * 3 ^ i) +
          towerCyclo 3 (n + 1) * ((↑Qn⁻¹ : PowerSeries ℤ_[3]) * Qi.val) +
          PowerSeries.X ^ (2 * 3 ^ i + 1) *
            (-(↑Qn⁻¹ : PowerSeries ℤ_[3]) * Qi.val *
              PowerSeries.X ^ (2 * 3 ^ n - (2 * 3 ^ i + 1))) := by
        rw [← hpow]; ring

private lemma hasPiOrder_mul {n d₁ d₂ : ℕ} {g₁ g₂ : PowerSeries ℤ_[3]}
    (h₁ : HasPiOrder n g₁ d₁) (h₂ : HasPiOrder n g₂ d₂) :
    HasPiOrder n (g₁ * g₂) (d₁ + d₂) := by
  obtain ⟨u₁, q₁, r₁, hg₁⟩ := h₁
  obtain ⟨u₂, q₂, r₂, hg₂⟩ := h₂
  refine ⟨u₁ * u₂,
    q₁ * g₂ + (u₁.val * PowerSeries.X ^ d₁ + PowerSeries.X ^ (d₁ + 1) * r₁) * q₂,
    u₁.val * r₂ + r₁ * u₂.val + PowerSeries.X * r₁ * r₂, ?_⟩
  have h1 : g₁ * g₂ = towerCyclo 3 (n + 1) * (q₁ * g₂) +
      (u₁.val * PowerSeries.X ^ d₁ + PowerSeries.X ^ (d₁ + 1) * r₁) * g₂ := by
    rw [hg₁]; ring
  rw [h1, hg₂]
  simp only [Units.val_mul, pow_add, pow_succ]
  ring

private lemma hasPiOrder_add_memPiTail {n d : ℕ} {g₁ g₂ : PowerSeries ℤ_[3]}
    (h₁ : HasPiOrder n g₁ d) (h₂ : MemPiTail n g₂ (d + 1)) :
    HasPiOrder n (g₁ + g₂) d := by
  obtain ⟨u₁, q₁, r₁, hg₁⟩ := h₁
  obtain ⟨q₂, r₂, hg₂⟩ := h₂
  exact ⟨u₁, q₁ + q₂, r₁ + r₂, by rw [hg₁, hg₂]; ring⟩

private lemma hasPiOrder_sub_of_lt_left {n d₁ d₂ : ℕ} {g₁ g₂ : PowerSeries ℤ_[3]}
    (h₁ : HasPiOrder n g₁ d₁) (h₂ : HasPiOrder n g₂ d₂) (hlt : d₁ < d₂) :
    HasPiOrder n (g₁ - g₂) d₁ := by
  rw [sub_eq_add_neg]
  exact hasPiOrder_add_memPiTail h₁ (hasPiOrder_imp_memPiTail (hasPiOrder_neg h₂) hlt)

private lemma hasPiOrder_sub_of_lt_right {n d₁ d₂ : ℕ} {g₁ g₂ : PowerSeries ℤ_[3]}
    (h₁ : HasPiOrder n g₁ d₁) (h₂ : HasPiOrder n g₂ d₂) (hlt : d₂ < d₁) :
    HasPiOrder n (g₁ - g₂) d₂ := by
  rw [sub_eq_add_neg, add_comm]
  exact hasPiOrder_add_memPiTail (hasPiOrder_neg h₂) (hasPiOrder_imp_memPiTail h₁ hlt)

private lemma not_mem_span_of_hasPiOrder {n d : ℕ} {g : PowerSeries ℤ_[3]}
    (hg : HasPiOrder n g d) (hd : d < 2 * (2 * 3 ^ n)) :
    g ∉ Ideal.span {towerCyclo 3 (n + 1)} := by
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨h, hh⟩ := hmem
  obtain ⟨u, q, r, hg_eq⟩ := hg
  let q' : PowerSeries ℤ_[3] := h - q
  let r' : PowerSeries ℤ_[3] := -r
  have heq : PowerSeries.X ^ d * u.val =
      towerCyclo 3 (n + 1) * q' + PowerSeries.X ^ (d + 1) * r' := by
    dsimp [q', r']
    calc PowerSeries.X ^ d * u.val
        = g - towerCyclo 3 (n + 1) * q - PowerSeries.X ^ (d + 1) * r := by rw [hg_eq]; ring
      _ = towerCyclo 3 (n + 1) * (h - q) + PowerSeries.X ^ (d + 1) * (-r) := by rw [hh]; ring
  have hu_unit : IsUnit (PowerSeries.constantCoeff u.val) :=
    PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit
  have hu0 : PadicInt.toZMod (p := 3) (PowerSeries.constantCoeff u.val) ≠ 0 :=
    (padic3_isUnit_iff_toZMod_ne_zero _).mp hu_unit
  set Φ := 2 * 3 ^ n
  have heq_mod3 : (PowerSeries.X : PowerSeries (ZMod 3)) ^ d *
      PowerSeries.map (PadicInt.toZMod (p := 3)) u.val =
      PowerSeries.X ^ Φ * PowerSeries.map (PadicInt.toZMod (p := 3)) q' +
        PowerSeries.X ^ (d + 1) * PowerSeries.map (PadicInt.toZMod (p := 3)) r' := by
    have hm := congrArg (PowerSeries.map (PadicInt.toZMod (p := 3))) heq
    simpa [map_add, map_mul, map_pow, PowerSeries.map_X, map_toZMod_towerCyclo_succ, Φ] using hm
  by_cases hlt : d < Φ
  · have hc := congrArg (PowerSeries.coeff d) heq_mod3
    rw [coeff_X_pow_mul_general, map_add, coeff_X_pow_mul_general, coeff_X_pow_mul_general] at hc
    have h1 : ¬ Φ ≤ d := by omega
    have h2 : ¬ d + 1 ≤ d := by omega
    simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, h1, h2, add_zero] at hc
    exact hu0 hc
  · set m := d - Φ
    have hm_lt_phi : m < Φ := by omega
    have hm_lt_d : m < d := by omega
    have hm_lt_d1 : m < d + 1 := by omega
    have hq_lt : ∀ j < m, PadicInt.toZMod (p := 3) (PowerSeries.coeff j q') = 0 := by
      intro j hj
      have hc := congrArg (PowerSeries.coeff (Φ + j)) heq_mod3
      rw [coeff_X_pow_mul_general, map_add, coeff_X_pow_mul_general, coeff_X_pow_mul_general] at hc
      have h1 : ¬ d ≤ Φ + j := by omega
      have h2 : Φ ≤ Φ + j := by omega
      have h3 : ¬ d + 1 ≤ Φ + j := by omega
      have hsub : Φ + j - Φ = j := by omega
      simp only [h1, h2, h3, ↓reduceIte, hsub, add_zero, PowerSeries.coeff_map] at hc
      exact hc.symm
    have hq_eq : PadicInt.toZMod (p := 3) (PowerSeries.coeff m q') =
        PadicInt.toZMod (p := 3) (PowerSeries.constantCoeff u.val) := by
      have hc := congrArg (PowerSeries.coeff d) heq_mod3
      rw [coeff_X_pow_mul_general, map_add, coeff_X_pow_mul_general, coeff_X_pow_mul_general] at hc
      have h1 : Φ ≤ d := by omega
      have h2 : ¬ d + 1 ≤ d := by omega
      simp only [le_refl, h1, h2, ↓reduceIte, Nat.sub_self, add_zero,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at hc
      exact hc.symm
    obtain ⟨Q, hFN, hQ0⟩ := towerCyclo_decomp n
    have heqQ : PowerSeries.X ^ d * u.val =
        PowerSeries.X ^ Φ * q' + 3 * (Q.val * q') + PowerSeries.X ^ (d + 1) * r' := by
      calc PowerSeries.X ^ d * u.val
          = (PowerSeries.X ^ Φ + 3 * Q.val) * q' + PowerSeries.X ^ (d + 1) * r' := by
            rw [← hFN]; exact heq
        _ = PowerSeries.X ^ Φ * q' + 3 * (Q.val * q') + PowerSeries.X ^ (d + 1) * r' := by ring
    have hcm := congrArg (PowerSeries.coeff m) heqQ
    rw [coeff_X_pow_mul_general, map_add, map_add, coeff_X_pow_mul_general,
      coeff_X_pow_mul_general] at hcm
    have hn1 : ¬ d ≤ m := by omega
    have hn2 : ¬ Φ ≤ m := by omega
    have hn3 : ¬ d + 1 ≤ m := by omega
    simp only [hn1, hn2, hn3, ↓reduceIte, zero_add, add_zero] at hcm
    rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul] at hcm
    have hmul0 : PowerSeries.coeff m (Q.val * q') = 0 :=
      (mul_eq_zero.mp hcm.symm).resolve_left padic3_three_ne_zero
    have hmod0 : PadicInt.toZMod (p := 3) (PowerSeries.coeff m (Q.val * q')) = 0 := by
      rw [hmul0, map_zero]
    rw [PowerSeries.coeff_mul, map_sum, Finset.sum_eq_single (0, m)] at hmod0
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, hQ0, one_mul,
        hq_eq] at hmod0
      exact hu0 hmod0
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 < m := by
        rcases p with ⟨p1, p2⟩
        have hne' : ¬ (p1 = 0 ∧ p2 = m) := by simpa [Prod.mk.injEq] using hne
        omega
      rw [map_mul, hq_lt p.2 hp2, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr (zero_add m))).elim

private lemma wildTowerDeg3_lt_phi (m : ℕ) :
    wildTowerDeg 3 (m + 1) < 2 * 3 ^ m := by
  have hsum := wildTowerDeg_add_succ 3 (by decide) m
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  omega

private lemma wildTowerDeg3_phi_add_odd :
    ∀ m : ℕ, 2 * 3 ^ (2 * m + 1) + wildTowerDeg 3 (2 * m + 1) =
      3 * wildTowerDeg 3 (2 * m + 2)
  | 0 => by decide
  | m + 1 => by
    have ih := wildTowerDeg3_phi_add_odd m
    have ho : wildTowerDeg 3 (2 * (m + 1) + 1) =
        2 * 3 ^ (2 * m + 1) + wildTowerDeg 3 (2 * m + 1) := by
      change wildTowerDeg 3 ((2 * m + 1) + 2) = _
      rfl
    have he : wildTowerDeg 3 (2 * (m + 1) + 2) =
        2 * 3 ^ (2 * m + 2) + wildTowerDeg 3 (2 * m + 2) := by
      change wildTowerDeg 3 ((2 * m + 2) + 2) = _
      rfl
    have hpow : 2 * 3 ^ (2 * (m + 1) + 1) = 3 * (2 * 3 ^ (2 * m + 2)) := by
      have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      rw [h1, pow_succ]
      ring
    rw [ho, he, ih, hpow]
    ring

private lemma wildTowerDeg3_two_mul_even_lt_phi (m : ℕ) :
    2 * wildTowerDeg 3 (2 * m + 2) < 2 * 3 ^ (2 * m + 1) := by
  have hsum := wildTowerDeg_add_succ 3 (by decide) (2 * m + 1)
  have hpos : 1 ≤ 3 ^ (2 * m + 1) := Nat.one_le_pow (2 * m + 1) 3 (by decide)
  have hle : wildTowerDeg 3 (2 * m + 2) ≤ 3 ^ (2 * m + 1) - 1 := by
    change wildTowerDeg 3 ((2 * m + 1) + 1) ≤ _
    omega
  omega

private lemma hasPiOrder_towerBasisA (n : ℕ) (eps : (ℤ_[3])ˣ) :
    let a : ℤ_[3] := (3 : ℤ_[3]) * eps.val
    ∀ m : ℕ,
      (2 * m + 1 ≤ n + 1 →
        HasPiOrder n (towerBasisA 3 a (2 * m + 1)) (wildTowerDeg 3 (2 * m + 1))) ∧
      (2 * m + 2 ≤ n + 1 →
        HasPiOrder n (towerBasisA 3 a (2 * m + 2))
          (2 * 3 ^ n + wildTowerDeg 3 (2 * m + 1)))
  | 0 => by
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simpa [towerBasisA, towerRecurrenceU, wildTowerDeg] using hasPiOrder_one n
    · have hA2 : towerBasisA 3 ((3 : ℤ_[3]) * eps.val) 2 =
          PowerSeries.C ((3 : ℤ_[3]) * eps.val) := by
        simp [towerBasisA, towerRecurrenceU]
      rw [hA2]
      simpa [wildTowerDeg] using hasPiOrder_const_three_mul n eps
  | m + 1 => by
    obtain ⟨ih_odd, ih_even⟩ := hasPiOrder_towerBasisA n eps m
    have ha_ord : HasPiOrder n (PowerSeries.C ((3 : ℤ_[3]) * eps.val)) (2 * 3 ^ n) :=
      hasPiOrder_const_three_mul n eps
    have hodd_step : 2 * (m + 1) + 1 ≤ n + 1 →
        HasPiOrder n (towerBasisA 3 ((3 : ℤ_[3]) * eps.val) (2 * (m + 1) + 1))
          (wildTowerDeg 3 (2 * (m + 1) + 1)) := by
      intro hle
      have hlt_n : 2 * m + 1 < n := by omega
      have hF : HasPiOrder n (towerCyclo 3 (2 * m + 2)) (2 * 3 ^ (2 * m + 1)) :=
        hasPiOrder_towerCyclo_lt hlt_n
      have hrec : towerBasisA 3 ((3 : ℤ_[3]) * eps.val) (2 * (m + 1) + 1) =
          PowerSeries.C ((3 : ℤ_[3]) * eps.val) *
            towerBasisA 3 ((3 : ℤ_[3]) * eps.val) (2 * m + 2) -
          towerCyclo 3 (2 * m + 2) *
            towerBasisA 3 ((3 : ℤ_[3]) * eps.val) (2 * m + 1) := by
        change towerRecurrenceU 3 _ 0 ((2 * m + 1) + 2) = _
        rfl
      have hdeg : wildTowerDeg 3 (2 * (m + 1) + 1) =
          2 * 3 ^ (2 * m + 1) + wildTowerDeg 3 (2 * m + 1) := by
        change wildTowerDeg 3 ((2 * m + 1) + 2) = _
        rfl
      have hpow_lt : 2 * 3 ^ (2 * m + 1) < 2 * 3 ^ n := by
        have hp : 3 ^ (2 * m + 1) < 3 ^ n := Nat.pow_lt_pow_right (by decide) hlt_n
        omega
      rw [hrec, hdeg]
      exact hasPiOrder_sub_of_lt_right
        (hasPiOrder_mul ha_ord (ih_even (by omega)))
        (hasPiOrder_mul hF (ih_odd (by omega)))
        (by omega)
    refine ⟨hodd_step, fun hle => ?_⟩
    have h3 := hodd_step (by omega)
    have h2 := ih_even (by omega)
    have hlt_n : 2 * m + 2 < n := by omega
    have hF : HasPiOrder n (towerCyclo 3 (2 * m + 3)) (2 * 3 ^ (2 * m + 2)) :=
      hasPiOrder_towerCyclo_lt hlt_n
    have hrec : towerBasisA 3 ((3 : ℤ_[3]) * eps.val) (2 * (m + 1) + 2) =
        PowerSeries.C ((3 : ℤ_[3]) * eps.val) *
          towerBasisA 3 ((3 : ℤ_[3]) * eps.val) (2 * (m + 1) + 1) -
        towerCyclo 3 (2 * m + 3) *
          towerBasisA 3 ((3 : ℤ_[3]) * eps.val) (2 * m + 2) := by
      change towerRecurrenceU 3 _ 0 ((2 * m + 2) + 2) = _
      rfl
    have hdeg_odd : wildTowerDeg 3 (2 * (m + 1) + 1) =
        2 * 3 ^ (2 * m + 1) + wildTowerDeg 3 (2 * m + 1) := by
      change wildTowerDeg 3 ((2 * m + 1) + 2) = _
      rfl
    have hpow_lt : 2 * 3 ^ (2 * m + 1) < 2 * 3 ^ (2 * m + 2) := by
      have hp : 3 ^ (2 * m + 1) < 3 ^ (2 * m + 2) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    rw [hrec]
    exact hasPiOrder_sub_of_lt_left
      (hasPiOrder_mul ha_ord h3)
      (hasPiOrder_mul hF h2)
      (by omega)

private lemma hasPiOrder_towerBasisB (n : ℕ) (eps : (ℤ_[3])ˣ) :
    let a : ℤ_[3] := (3 : ℤ_[3]) * eps.val
    ∀ m : ℕ,
      (2 * m + 2 ≤ n + 1 →
        HasPiOrder n (towerBasisB 3 a (2 * m + 2)) (wildTowerDeg 3 (2 * m + 2))) ∧
      (2 * m + 3 ≤ n + 1 →
        HasPiOrder n (towerBasisB 3 a (2 * m + 3))
          (2 * 3 ^ n + wildTowerDeg 3 (2 * m + 2)))
  | 0 => by
    have ha_ord : HasPiOrder n (PowerSeries.C ((3 : ℤ_[3]) * eps.val)) (2 * 3 ^ n) :=
      hasPiOrder_const_three_mul n eps
    have hb2 : 2 ≤ n + 1 →
        HasPiOrder n (towerBasisB 3 ((3 : ℤ_[3]) * eps.val) 2) (wildTowerDeg 3 2) := by
      intro hle
      have hB2 : towerBasisB 3 ((3 : ℤ_[3]) * eps.val) 2 = -towerCyclo 3 1 := by
        simp [towerBasisB]
      rw [hB2]
      have hF1 : HasPiOrder n (towerCyclo 3 1) 2 := by
        simpa using hasPiOrder_towerCyclo_lt (n := n) (i := 0) (by omega)
      simpa [wildTowerDeg] using hasPiOrder_neg hF1
    refine ⟨hb2, fun hle => ?_⟩
    have hB3 : towerBasisB 3 ((3 : ℤ_[3]) * eps.val) 3 =
        PowerSeries.C ((3 : ℤ_[3]) * eps.val) *
          towerBasisB 3 ((3 : ℤ_[3]) * eps.val) 2 := by
      simp [towerBasisB]
    rw [hB3]
    exact hasPiOrder_mul ha_ord (hb2 (by omega))
  | m + 1 => by
    obtain ⟨ih_even, ih_odd⟩ := hasPiOrder_towerBasisB n eps m
    have ha_ord : HasPiOrder n (PowerSeries.C ((3 : ℤ_[3]) * eps.val)) (2 * 3 ^ n) :=
      hasPiOrder_const_three_mul n eps
    have heven_step : 2 * (m + 1) + 2 ≤ n + 1 →
        HasPiOrder n (towerBasisB 3 ((3 : ℤ_[3]) * eps.val) (2 * (m + 1) + 2))
          (wildTowerDeg 3 (2 * (m + 1) + 2)) := by
      intro hle
      have hlt_n : 2 * m + 2 < n := by omega
      have hF : HasPiOrder n (towerCyclo 3 (2 * m + 3)) (2 * 3 ^ (2 * m + 2)) :=
        hasPiOrder_towerCyclo_lt hlt_n
      have hrec : towerBasisB 3 ((3 : ℤ_[3]) * eps.val) (2 * (m + 1) + 2) =
          PowerSeries.C ((3 : ℤ_[3]) * eps.val) *
            towerBasisB 3 ((3 : ℤ_[3]) * eps.val) (2 * m + 3) -
          towerCyclo 3 (2 * m + 3) *
            towerBasisB 3 ((3 : ℤ_[3]) * eps.val) (2 * m + 2) := by
        change towerBasisB 3 _ ((2 * m + 2) + 2) = _
        rfl
      have hdeg : wildTowerDeg 3 (2 * (m + 1) + 2) =
          2 * 3 ^ (2 * m + 2) + wildTowerDeg 3 (2 * m + 2) := by
        change wildTowerDeg 3 ((2 * m + 2) + 2) = _
        rfl
      have hpow_lt : 2 * 3 ^ (2 * m + 2) < 2 * 3 ^ n := by
        have hp : 3 ^ (2 * m + 2) < 3 ^ n := Nat.pow_lt_pow_right (by decide) hlt_n
        omega
      rw [hrec, hdeg]
      exact hasPiOrder_sub_of_lt_right
        (hasPiOrder_mul ha_ord (ih_odd (by omega)))
        (hasPiOrder_mul hF (ih_even (by omega)))
        (by omega)
    refine ⟨heven_step, fun hle => ?_⟩
    have h4 := heven_step (by omega)
    have h3 := ih_odd (by omega)
    have hlt_n : 2 * m + 3 < n := by omega
    have hF : HasPiOrder n (towerCyclo 3 (2 * m + 4)) (2 * 3 ^ (2 * m + 3)) :=
      hasPiOrder_towerCyclo_lt hlt_n
    have hrec : towerBasisB 3 ((3 : ℤ_[3]) * eps.val) (2 * (m + 1) + 3) =
        PowerSeries.C ((3 : ℤ_[3]) * eps.val) *
          towerBasisB 3 ((3 : ℤ_[3]) * eps.val) (2 * (m + 1) + 2) -
        towerCyclo 3 (2 * m + 4) *
          towerBasisB 3 ((3 : ℤ_[3]) * eps.val) (2 * m + 3) := by
      change towerBasisB 3 _ ((2 * m + 3) + 2) = _
      rfl
    have hdeg_even : wildTowerDeg 3 (2 * (m + 1) + 2) =
        2 * 3 ^ (2 * m + 2) + wildTowerDeg 3 (2 * m + 2) := by
      change wildTowerDeg 3 ((2 * m + 2) + 2) = _
      rfl
    have hpow_lt : 2 * 3 ^ (2 * m + 2) < 2 * 3 ^ (2 * m + 3) := by
      have hp : 3 ^ (2 * m + 2) < 3 ^ (2 * m + 3) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    rw [hrec]
    exact hasPiOrder_sub_of_lt_left
      (hasPiOrder_mul ha_ord h4)
      (hasPiOrder_mul hF h3)
      (by omega)

private def truncPS (M : ℕ) (f : PowerSeries ℤ_[3]) : PowerSeries ℤ_[3] :=
  PowerSeries.mk fun k => if k < M then PowerSeries.coeff k f else 0

private def tailPS (M : ℕ) (f : PowerSeries ℤ_[3]) : PowerSeries ℤ_[3] :=
  PowerSeries.mk fun k => PowerSeries.coeff (M + k) f

private lemma truncPS_add_tailPS (M : ℕ) (f : PowerSeries ℤ_[3]) :
    f = truncPS M f + PowerSeries.X ^ M * tailPS M f := by
  ext k
  rw [map_add, coeff_X_pow_mul_general]
  dsimp [truncPS, tailPS]
  simp only [PowerSeries.coeff_mk]
  by_cases hk : k < M
  · have hnle : ¬ M ≤ k := by omega
    simp [hk, hnle]
  · have hle : M ≤ k := by omega
    have hadd : M + (k - M) = k := by omega
    simp [hk, hle, hadd]

private lemma truncPS_succ (m₀ : ℕ) (f : PowerSeries ℤ_[3]) :
    truncPS (m₀ + 1) f =
      truncPS m₀ f + PowerSeries.C (PowerSeries.coeff m₀ f) * PowerSeries.X ^ m₀ := by
  ext k
  have hcomm : PowerSeries.C (PowerSeries.coeff m₀ f) * PowerSeries.X ^ m₀ =
      PowerSeries.X ^ m₀ * PowerSeries.C (PowerSeries.coeff m₀ f) := mul_comm _ _
  rw [map_add, hcomm, coeff_X_pow_mul_general]
  dsimp [truncPS]
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C]
  by_cases hk_lt : k < m₀
  · have hk1 : k < m₀ + 1 := by omega
    have hnle : ¬ m₀ ≤ k := by omega
    simp [hk_lt, hk1, hnle]
  · by_cases hk_eq : k = m₀
    · subst hk_eq
      simp
    · have hk_gt : ¬ k < m₀ + 1 := by omega
      have hle : m₀ ≤ k := by omega
      have hsub_ne : k - m₀ ≠ 0 := by omega
      simp [hk_lt, hk_gt, hle, hsub_ne]

private lemma truncPS_memPiTail_of_lt_order (n M : ℕ) (f : PowerSeries ℤ_[3])
    (hord : ∀ i < M, ((i : ℕ) : ℕ∞) < (PowerSeries.map (PadicInt.toZMod (p := 3)) f).order) :
    MemPiTail n (truncPS M f) (2 * 3 ^ n) := by
  have hmap0 : PowerSeries.map (PadicInt.toZMod (p := 3)) (truncPS M f) = 0 := by
    ext k
    simp only [PowerSeries.coeff_map, truncPS, PowerSeries.coeff_mk, map_zero]
    by_cases hk : k < M
    · simp only [hk, ↓reduceIte]
      have h0 := PowerSeries.coeff_of_lt_order k (hord k hk)
      simpa [PowerSeries.coeff_map] using h0
    · simp [hk]
  obtain ⟨g₀, hg₀⟩ := powerSeries_eq_three_mul_of_map_toZMod_eq_zero hmap0
  obtain ⟨Q, h3⟩ := three_eq_in_towerCyclo n
  refine ⟨(↑Q⁻¹ : PowerSeries ℤ_[3]) * g₀, -(↑Q⁻¹ : PowerSeries ℤ_[3]) * g₀, ?_⟩
  rw [hg₀, h3]
  ring

private lemma memPiTail_of_lt_order (n M : ℕ) (f : PowerSeries ℤ_[3])
    (hM_phi : M ≤ 2 * 3 ^ n)
    (hord : ∀ i < M, ((i : ℕ) : ℕ∞) < (PowerSeries.map (PadicInt.toZMod (p := 3)) f).order) :
    MemPiTail n f M := by
  obtain ⟨q₀, r₀, htr⟩ := truncPS_memPiTail_of_lt_order n M f hord
  refine ⟨q₀, tailPS M f + PowerSeries.X ^ (2 * 3 ^ n - M) * r₀, ?_⟩
  have hpow : PowerSeries.X ^ M * PowerSeries.X ^ (2 * 3 ^ n - M) =
      (PowerSeries.X : PowerSeries ℤ_[3]) ^ (2 * 3 ^ n) := by
    rw [← pow_add, Nat.add_sub_of_le hM_phi]
  calc f
      = truncPS M f + PowerSeries.X ^ M * tailPS M f := truncPS_add_tailPS M f
    _ = (towerCyclo 3 (n + 1) * q₀ + PowerSeries.X ^ (2 * 3 ^ n) * r₀) +
          PowerSeries.X ^ M * tailPS M f := by rw [htr]
    _ = towerCyclo 3 (n + 1) * q₀ +
          PowerSeries.X ^ M * (tailPS M f + PowerSeries.X ^ (2 * 3 ^ n - M) * r₀) := by
        rw [← hpow]; ring

private lemma hasPiOrder_of_order_eq_nat (n m₀ : ℕ) (f : PowerSeries ℤ_[3])
    (hm₀_lt : m₀ < 2 * 3 ^ n)
    (hord : (PowerSeries.map (PadicInt.toZMod (p := 3)) f).order = ((m₀ : ℕ) : ℕ∞)) :
    HasPiOrder n f m₀ := by
  have hbar_ne : PowerSeries.map (PadicInt.toZMod (p := 3)) f ≠ 0 := by
    intro h0
    rw [h0, PowerSeries.order_zero] at hord
    exact ENat.natCast_ne_top m₀ hord.symm
  have htoNat : (PowerSeries.map (PadicInt.toZMod (p := 3)) f).order.toNat = m₀ := by
    rw [hord]; rfl
  have hc_ne : PadicInt.toZMod (p := 3) (PowerSeries.coeff m₀ f) ≠ 0 := by
    have h1 := PowerSeries.coeff_order hbar_ne
    rw [htoNat, PowerSeries.coeff_map] at h1
    exact h1
  have hu_c : IsUnit (PowerSeries.coeff m₀ f) :=
    (padic3_isUnit_iff_toZMod_ne_zero _).mpr hc_ne
  let u₀ : (PowerSeries ℤ_[3])ˣ := Units.map PowerSeries.C.toMonoidHom hu_c.unit
  have hlt_ord : ∀ i < m₀,
      ((i : ℕ) : ℕ∞) < (PowerSeries.map (PadicInt.toZMod (p := 3)) f).order := by
    intro i hi
    rw [hord]
    exact Nat.cast_lt.mpr hi
  obtain ⟨q₀, r₀, htr⟩ := truncPS_memPiTail_of_lt_order n m₀ f hlt_ord
  have hpow : PowerSeries.X ^ (m₀ + 1) * PowerSeries.X ^ (2 * 3 ^ n - (m₀ + 1)) =
      (PowerSeries.X : PowerSeries ℤ_[3]) ^ (2 * 3 ^ n) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  refine ⟨u₀, q₀, tailPS (m₀ + 1) f + PowerSeries.X ^ (2 * 3 ^ n - (m₀ + 1)) * r₀, ?_⟩
  have hu_val : u₀.val = PowerSeries.C (PowerSeries.coeff m₀ f) := rfl
  calc f
      = truncPS (m₀ + 1) f + PowerSeries.X ^ (m₀ + 1) * tailPS (m₀ + 1) f :=
        truncPS_add_tailPS (m₀ + 1) f
    _ = (truncPS m₀ f + u₀.val * PowerSeries.X ^ m₀) +
          PowerSeries.X ^ (m₀ + 1) * tailPS (m₀ + 1) f := by
        rw [truncPS_succ, hu_val]
    _ = (towerCyclo 3 (n + 1) * q₀ + PowerSeries.X ^ (2 * 3 ^ n) * r₀ +
          u₀.val * PowerSeries.X ^ m₀) +
          PowerSeries.X ^ (m₀ + 1) * tailPS (m₀ + 1) f := by rw [htr]
    _ = u₀.val * PowerSeries.X ^ m₀ + towerCyclo 3 (n + 1) * q₀ +
          PowerSeries.X ^ (m₀ + 1) *
            (tailPS (m₀ + 1) f + PowerSeries.X ^ (2 * 3 ^ n - (m₀ + 1)) * r₀) := by
        rw [← hpow]; ring

/-- **Wild $p = 3, a_3 = \pm 3$ Single-Jump Theorem (`064144Z`, Theorem (2))**:
Let $p = 3$ and $a = 3 \epsilon$ ($\epsilon \in \mathbb{Z}_3^\times$), and let
$f \in \mathbb{Z}_3\llbracket X \rrbracket$ be **any** power series (unit or non-unit).
1. No odd layer $j \ge 1$ ever jumps (`Odd j → ¬ HasLayerCorankJump 3 a f j`).
2. Any jumping layer $j \ge 1$ is even (`Even j`) and forces
   $\operatorname{ord}_X(\bar f) = 2 q_j$.
3. Consequently, **at most one layer $j \ge 1$ in the entire infinite cyclotomic $\mathbb{Z}_3$-tower
   can jump** (`HasLayerCorankJump 3 a f j₁ → HasLayerCorankJump 3 a f j₂ → j₁ = j₂`). -/
theorem wild_three_single_jump_theorem
    (eps : (ℤ_[3])ˣ) (f : PowerSeries ℤ_[3]) :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let a : ℤ_[3] := (3 : ℤ_[3]) * eps.val
    (∀ j : ℕ, Odd j → ¬ HasLayerCorankJump 3 a f j) ∧
    (∀ j : ℕ, HasLayerCorankJump 3 a f j →
      Even j ∧
        (PowerSeries.map (PadicInt.toZMod (p := 3)) f).order =
          ((2 * wildTowerDeg 3 j : ℕ) : ℕ∞)) ∧
    (∀ j₁ j₂ : ℕ,
      HasLayerCorankJump 3 a f j₁ → HasLayerCorankJump 3 a f j₂ → j₁ = j₂) := by
  let a : ℤ_[3] := (3 : ℤ_[3]) * eps.val
  have hodd_no_jump : ∀ j : ℕ, Odd j → ¬ HasLayerCorankJump 3 a f j := by
    intro j ⟨m, hm⟩ ⟨_, hmem⟩
    rw [hm] at hmem
    set n := 2 * m
    have hA : HasPiOrder n (towerBasisA 3 a (2 * m + 1)) (wildTowerDeg 3 (2 * m + 1)) :=
      (hasPiOrder_towerBasisA n eps m).1 (le_refl _)
    have hq_lt : wildTowerDeg 3 (2 * m + 1) < 2 * 3 ^ n := wildTowerDeg3_lt_phi (2 * m)
    have hU : HasPiOrder n (towerRecurrenceU 3 a f (2 * m + 1)) (wildTowerDeg 3 (2 * m + 1)) := by
      rw [towerRecurrenceU_eq_A_add_f_mul_B]
      rcases m with _ | m'
      · simp [towerBasisB] at hA ⊢
        exact hA
      · have hB : HasPiOrder n (towerBasisB 3 a (2 * (m' + 1) + 1))
            (2 * 3 ^ n + wildTowerDeg 3 (2 * m' + 2)) :=
          (hasPiOrder_towerBasisB n eps m').2 (by omega)
        have hB_tail : MemPiTail n (towerBasisB 3 a (2 * (m' + 1) + 1))
            (wildTowerDeg 3 (2 * (m' + 1) + 1) + 1) :=
          hasPiOrder_imp_memPiTail hB (by omega)
        have hfB_tail : MemPiTail n (f * towerBasisB 3 a (2 * (m' + 1) + 1))
            (wildTowerDeg 3 (2 * (m' + 1) + 1) + 1) := by
          rw [mul_comm]
          exact memPiTail_mul_right hB_tail f
        exact hasPiOrder_add_memPiTail hA hfB_tail
    exact not_mem_span_of_hasPiOrder hU (by omega) hmem
  have heven_ord : ∀ j : ℕ, HasLayerCorankJump 3 a f j →
      Even j ∧
        (PowerSeries.map (PadicInt.toZMod (p := 3)) f).order =
          ((2 * wildTowerDeg 3 j : ℕ) : ℕ∞) := by
    intro j hj
    have hev : Even j := by
      rcases Nat.even_or_odd j with he | ho
      · exact he
      · exact (hodd_no_jump j ho hj).elim
    refine ⟨hev, ?_⟩
    obtain ⟨k, hk⟩ := hev
    have hk_pos : 1 ≤ k := by
      have hj1 := hj.1
      omega
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hj_eq : j = 2 * m + 2 := by omega
    rw [hj_eq] at hj ⊢
    obtain ⟨_, hmem⟩ := hj
    set n := 2 * m + 1
    set q := wildTowerDeg 3 (2 * m + 2)
    have hA_raw : HasPiOrder n (towerBasisA 3 a (2 * m + 2))
        (2 * 3 ^ n + wildTowerDeg 3 (2 * m + 1)) :=
      (hasPiOrder_towerBasisA n eps m).2 (le_refl _)
    have h3q : 2 * 3 ^ n + wildTowerDeg 3 (2 * m + 1) = 3 * q :=
      wildTowerDeg3_phi_add_odd m
    have hA : HasPiOrder n (towerBasisA 3 a (2 * m + 2)) (3 * q) := by
      rwa [h3q] at hA_raw
    have hB : HasPiOrder n (towerBasisB 3 a (2 * m + 2)) q :=
      (hasPiOrder_towerBasisB n eps m).1 (le_refl _)
    have h2q_lt_phi : 2 * q < 2 * 3 ^ n := wildTowerDeg3_two_mul_even_lt_phi m
    have hq_odd_lt : wildTowerDeg 3 (2 * m + 1) < 2 * 3 ^ n := by
      have h1 := wildTowerDeg3_lt_phi (2 * m)
      have hpow : 3 ^ (2 * m) < 3 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have h3q_lt_2phi : 3 * q < 2 * (2 * 3 ^ n) := by omega
    set ord := (PowerSeries.map (PadicInt.toZMod (p := 3)) f).order
    rcases lt_trichotomy ord ((2 * q : ℕ) : ℕ∞) with hlt | heq | hgt
    · exfalso
      have hne_top : ord ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
      set m₀ := ord.toNat
      have hm₀_coe : ((m₀ : ℕ) : ℕ∞) = ord := ENat.natCast_toNat hne_top
      have hm₀_lt_2q : m₀ < 2 * q := by
        rw [← hm₀_coe] at hlt
        exact Nat.cast_lt.mp hlt
      have hf_ord : HasPiOrder n f m₀ :=
        hasPiOrder_of_order_eq_nat n m₀ f (by omega) hm₀_coe.symm
      have hfB : HasPiOrder n (f * towerBasisB 3 a (2 * m + 2)) (m₀ + q) :=
        hasPiOrder_mul hf_ord hB
      have hU : HasPiOrder n (towerRecurrenceU 3 a f (2 * m + 2)) (m₀ + q) := by
        rw [towerRecurrenceU_eq_A_add_f_mul_B, add_comm]
        exact hasPiOrder_add_memPiTail hfB (hasPiOrder_imp_memPiTail hA (by omega))
      exact not_mem_span_of_hasPiOrder hU (by omega) hmem
    · exact heq
    · exfalso
      have hf_tail : MemPiTail n f (2 * q + 1) := by
        refine memPiTail_of_lt_order n (2 * q + 1) f (by omega) fun i hi => ?_
        have hle : ((i : ℕ) : ℕ∞) ≤ ((2 * q : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
        exact lt_of_le_of_lt hle hgt
      have hfB_tail : MemPiTail n (f * towerBasisB 3 a (2 * m + 2)) (3 * q + 1) := by
        have h1 := memPiTail_mul_hasPiOrder hf_tail hB
        have hadd : (2 * q + 1) + q = 3 * q + 1 := by omega
        rwa [hadd] at h1
      have hU : HasPiOrder n (towerRecurrenceU 3 a f (2 * m + 2)) (3 * q) := by
        rw [towerRecurrenceU_eq_A_add_f_mul_B]
        exact hasPiOrder_add_memPiTail hA hfB_tail
      exact not_mem_span_of_hasPiOrder hU h3q_lt_2phi hmem
  refine ⟨hodd_no_jump, heven_ord, fun j₁ j₂ hj₁ hj₂ => ?_⟩
  obtain ⟨⟨k₁, hk₁⟩, hord₁⟩ := heven_ord j₁ hj₁
  obtain ⟨⟨k₂, hk₂⟩, hord₂⟩ := heven_ord j₂ hj₂
  have hk₁_pos : 1 ≤ k₁ := by have := hj₁.1; omega
  have hk₂_pos : 1 ≤ k₂ := by have := hj₂.1; omega
  obtain ⟨m₁, rfl⟩ : ∃ m₁ : ℕ, k₁ = m₁ + 1 := ⟨k₁ - 1, by omega⟩
  obtain ⟨m₂, rfl⟩ : ∃ m₂ : ℕ, k₂ = m₂ + 1 := ⟨k₂ - 1, by omega⟩
  have hj₁_eq : j₁ = 2 * (m₁ + 1) := by omega
  have hj₂_eq : j₂ = 2 * (m₂ + 1) := by omega
  have heq_coe : ((2 * wildTowerDeg 3 (2 * (m₁ + 1)) : ℕ) : ℕ∞) =
      ((2 * wildTowerDeg 3 (2 * (m₂ + 1)) : ℕ) : ℕ∞) := by
    rw [← hj₁_eq, ← hj₂_eq, ← hord₁, hord₂]
  have hm_eq : m₁ = m₂ :=
    wildTowerDeg_strictMono_even.injective (Nat.cast_injective heq_coe)
  rw [hj₁_eq, hj₂_eq, hm_eq]

/-- **Post-Jump Level-2 Factorization (`064144Z`, Theorem (3))**:
When $p = 3$, $a = 3 \epsilon$ ($\epsilon \in \mathbb{Z}_3^\times$), and layer $j = 2$ jumps
($F_2 \mid U_2(f) = a - F_1 f$), the quotient $w_2 = U_2(f) / F_2$ and $w_3 = U_3(f) / F_2 = a w_2 - 1$
are units in $\mathbb{Z}_3\llbracket X \rrbracket^\times$, $I_2(f) = (F_2)$, $I_3(f) = (F_2)$
(so the torsion quotient vanishes at both $n = 2$ and $n = 3$), and for all $n \ge 3$,
$I_n(f) = \operatorname{Ideal.span} \{F_2\} \cdot I'_n$ where $I'_n$ is generated by the shifted
unit-initial recurrence starting with cyclotomic factors $F_3, F_4, \dots$. -/
theorem wild_three_postJump_level2_factorization
    (eps : (ℤ_[3])ˣ) (f : PowerSeries ℤ_[3]) :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let a : ℤ_[3] := (3 : ℤ_[3]) * eps.val
    HasLayerCorankJump 3 a f 2 →
    ∃ w₂ w₃ : (PowerSeries ℤ_[3])ˣ,
      towerRecurrenceU 3 a f 2 = towerCyclo 3 2 * w₂.val ∧
      towerRecurrenceU 3 a f 3 = towerCyclo 3 2 * w₃.val ∧
      towerKernelIdeal 3 a f 2 = Ideal.span {towerCyclo 3 2} ∧
      towerKernelIdeal 3 a f 3 = Ideal.span {towerCyclo 3 2} := by
  dsimp only
  let a : ℤ_[3] := (3 : ℤ_[3]) * eps.val
  intro hjump
  obtain ⟨_, heven_ord, _⟩ := wild_three_single_jump_theorem eps f
  have hord : (PowerSeries.map (PadicInt.toZMod (p := 3)) f).order = (4 : ℕ∞) := by
    have h1 := (heven_ord 2 hjump).2
    have hq2 : 2 * wildTowerDeg 3 2 = 4 := by decide
    rwa [hq2] at h1
  have hf0_mod3 : PadicInt.toZMod (p := 3) (PowerSeries.constantCoeff f) = 0 := by
    have hlt : ((0 : ℕ) : ℕ∞) < (PowerSeries.map (PadicInt.toZMod (p := 3)) f).order := by
      rw [hord]; decide
    have hc := PowerSeries.coeff_of_lt_order 0 hlt
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hc
  obtain ⟨c₀, hc₀⟩ := (padic3_toZMod_eq_zero_iff _).mp hf0_mod3
  have hmem2 := hjump.2
  rw [Ideal.mem_span_singleton] at hmem2
  obtain ⟨h₂, hh₂⟩ := hmem2
  have hc_eq : PowerSeries.constantCoeff h₂ = eps.val - 3 * c₀ := by
    have hc := congrArg PowerSeries.constantCoeff hh₂
    have hU2 : PowerSeries.constantCoeff (towerRecurrenceU 3 a f 2) =
        (3 : ℤ_[3]) * (eps.val - 3 * c₀) := by
      simp only [towerRecurrenceU, map_sub, map_mul, PowerSeries.constantCoeff_C,
        mul_one, constantCoeff_towerCyclo_succ, hc₀, a]
      ring
    rw [hU2, map_mul, constantCoeff_towerCyclo_succ] at hc
    have hsub : (3 : ℤ_[3]) * (PowerSeries.constantCoeff h₂ - (eps.val - 3 * c₀)) = 0 := by
      calc (3 : ℤ_[3]) * (PowerSeries.constantCoeff h₂ - (eps.val - 3 * c₀))
          = 3 * PowerSeries.constantCoeff h₂ - 3 * (eps.val - 3 * c₀) := by ring
        _ = 0 := by rw [← hc, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left padic3_three_ne_zero)
  have hu₂ : IsUnit h₂ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, padic3_isUnit_iff_toZMod_ne_zero, hc_eq]
    have h30 : PadicInt.toZMod (p := 3) (3 * c₀) = 0 :=
      (padic3_toZMod_eq_zero_iff _).mpr ⟨c₀, rfl⟩
    rw [map_sub, h30, sub_zero]
    exact (padic3_isUnit_iff_toZMod_ne_zero _).mp eps.isUnit
  let w₂ : (PowerSeries ℤ_[3])ˣ := hu₂.unit
  have hw₂_eq : towerRecurrenceU 3 a f 2 = towerCyclo 3 2 * w₂.val := hh₂
  let h₃ : PowerSeries ℤ_[3] := PowerSeries.C a * w₂.val - 1
  have hU3 : towerRecurrenceU 3 a f 3 = towerCyclo 3 2 * h₃ := by
    change PowerSeries.C a * towerRecurrenceU 3 a f 2 -
        towerCyclo 3 2 * towerRecurrenceU 3 a f 1 = _
    have hU1 : towerRecurrenceU 3 a f 1 = 1 := rfl
    rw [hw₂_eq, hU1]
    dsimp [h₃]
    ring
  have hu₃ : IsUnit h₃ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, padic3_isUnit_iff_toZMod_ne_zero]
    have hc3 : PowerSeries.constantCoeff h₃ =
        (3 : ℤ_[3]) * (eps.val * PowerSeries.constantCoeff w₂.val) - 1 := by
      dsimp [h₃, a]
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, map_one]
      ring
    rw [hc3, map_sub, map_one]
    have h30 : PadicInt.toZMod (p := 3)
        ((3 : ℤ_[3]) * (eps.val * PowerSeries.constantCoeff w₂.val)) = 0 :=
      (padic3_toZMod_eq_zero_iff _).mpr ⟨_, rfl⟩
    rw [h30, zero_sub]
    decide
  let w₃ : (PowerSeries ℤ_[3])ˣ := hu₃.unit
  refine ⟨w₂, w₃, hw₂_eq, hU3, ?_, ?_⟩
  · change Ideal.span {towerRecurrenceU 3 a f 2, towerCyclo 3 2 * towerRecurrenceU 3 a f 1} = _
    have hU1 : towerRecurrenceU 3 a f 1 = 1 := rfl
    rw [hw₂_eq, hU1, mul_one]
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        exact ⟨w₂.val, rfl⟩
      · exact Ideal.subset_span (Set.mem_singleton _)
    · exact Ideal.span_mono (by simp)
  · change Ideal.span {towerRecurrenceU 3 a f 3, towerCyclo 3 3 * towerRecurrenceU 3 a f 2} = _
    have hw₃_eq : towerRecurrenceU 3 a f 3 = towerCyclo 3 2 * w₃.val := hU3
    rw [hw₃_eq, hw₂_eq]
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        exact ⟨w₃.val, rfl⟩
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        exact ⟨towerCyclo 3 3 * w₂.val, by ring⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have hmem : towerCyclo 3 2 * w₃.val ∈
          Ideal.span {towerCyclo 3 2 * w₃.val, towerCyclo 3 3 * (towerCyclo 3 2 * w₂.val)} :=
        Ideal.subset_span (by simp)
      have hmul := Ideal.mul_mem_right (↑w₃⁻¹ : PowerSeries ℤ_[3]) _ hmem
      have hcancel : (towerCyclo 3 2 * w₃.val) * (↑w₃⁻¹ : PowerSeries ℤ_[3]) = towerCyclo 3 2 := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      rwa [hcancel] at hmul

end WildThreeProofs

end WildSingleJumpAndAlternatingVisibility

end TruthMines.SupersingularPositiveRankJumpAndBsd
