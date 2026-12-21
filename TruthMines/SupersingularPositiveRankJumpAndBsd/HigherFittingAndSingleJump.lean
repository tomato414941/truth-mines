module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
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

/-- An explicit finite free presentation $R^c \xrightarrow{A} R^r \twoheadrightarrow M \to 0$ of an
$R$-module $M$. -/
structure ModulePresentation (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] where
  rows : ℕ
  cols : ℕ
  mat : Matrix (Fin rows) (Fin cols) R
  equivCoker : ((Fin rows → R) ⧸ LinearMap.range mat.mulVecLin) ≃ₗ[R] M

/-- Kaplansky–Northcott presentation-independence for all $k$-th higher Fitting ideals ($k \ge 0$). -/
theorem matrixFittingIdeal_eq_of_coker_equiv (k : ℕ) {r₁ c₁ r₂ c₂ : ℕ}
    (A₁ : Matrix (Fin r₁) (Fin c₁) R) (A₂ : Matrix (Fin r₂) (Fin c₂) R)
    (e : ((Fin r₁ → R) ⧸ LinearMap.range A₁.mulVecLin) ≃ₗ[R]
         ((Fin r₂ → R) ⧸ LinearMap.range A₂.mulVecLin)) :
    matrixFittingIdeal k A₁ = matrixFittingIdeal k A₂ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end WildSingleJumpAndAlternatingVisibility

end TruthMines.SupersingularPositiveRankJumpAndBsd
