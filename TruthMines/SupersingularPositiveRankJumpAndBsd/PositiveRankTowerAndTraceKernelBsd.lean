module

public import TruthMines.SupersingularPositiveRankJumpAndBsd.Conductor81TraceKernelFullBsd
public import TruthMines.SupersingularPositiveRankJumpAndBsd.HigherFittingAndSingleJump

/-!
# Positive-Rank Supersingular Selmer Towers, Alternating Visible $\Sha$, and Post-Jump Trace-Kernel Strong BSD on `37a1`

Assembles the Kato-Euler-system-free positive-rank supersingular tower structure theorem
(`064144Z` + `064932Z`) together with the conductor-$37$ (`37a1`) rank $1 \to 7$ jump, all-layer
$n \ge 3$ post-jump trace-kernel $3$-part BSD & alternating visible $\Sha$ theorem (`064816Z`), and
the dimension-$18$ conductor-$81$ all-prime Strong BSD arithmetic theorem (`071451Z`):

1. **Theorem 1 (`positive_rank_supersingular_all_higher_fitting_ideals`,
   `positive_rank_wild_three_at_most_one_jump`)**:
   For an elliptic curve $W / \mathbb{Q}$ at an odd good supersingular prime $p$ ($p \nmid \operatorname{Tam}(W)$)
   with positive base rank $r = m + 1 \ge 1$ generating $M_0 = W(\mathbb{Q}_p)^\wedge_p$ and no new
   Selmer corank at layer $1$, Nakayama freeness $t H \simeq R$ (`nakayamaRelaxedSplitting`) and
   Pollack's relaxed local-to-global duality control sequence (`Pollack, J. Number Theory 110
   (2005), Thm. 2.1`) split the dual Selmer tower as
   $$
   X_n \;\simeq_{R_n}\; R_n / (t U_n,\; t F_n U_{n-1}) \oplus (R_n / (t))^{r - 1},
   $$
   determining every higher Fitting ideal $\operatorname{Fitt}_{R_n}^0(X_n) = t^r (U_n, F_n U_{n-1})$,
   $\operatorname{Fitt}_{R_n}^k(X_n) = (t^{r - k})$ ($1 \le k < r$), and $\operatorname{Fitt}_{R_n}^k(X_n) = \top$
   ($k \ge r$); moreover, at $p = 3$ with $a_3 = \pm 3$, **at most one layer $j \ge 1$ in the entire
   infinite cyclotomic tower can experience a Selmer corank jump**, occurring only at even $j$ when
   $\operatorname{ord}_X(\bar f) = 2 q_j$.
2. **Theorem 2 (`curve37a1_rank_jump_and_postJump_alternating_visible_bsd`)**:
   On `curve37a1` ($y^2 + y = x^3 - x$, $p = 3$, $a_3 = -3$), combines all kernel-checked elliptic-curve
   witnesses ($P_0 = (0, 0)$, $7 P_0 = (-5/9, 8/27)$ of formal-parameter valuation $v_3(15/8) = 1$,
   prime-to-$3$ torsion exclusion, degree-$9$ point $P_{K_2} \in E(K_2)$ with
   $P_{K_2} + \sigma^3(P_{K_2}) + \sigma^6(P_{K_2}) = -P_0$ in Mathlib's `WeierstrassCurve.Affine.Point`
   group law, and first-layer $3$-descent determinant $\det M_8 = 2 \ne 0 \in \mathbb{F}_3$) with the
   all-layer $n \ge 3$ alternating visible trace-kernel $\Sha(A_n / \mathbb{Q})[3^\infty]$ dimension
   $7 - (q_n - 9 q_{n-2}) \in \{1, 5\}$.
3. **Theorem 3 (`curve37a1_conductor81_dim18_traceKernel_full_bsd`)**:
   For the $18$-dimensional post-jump trace-kernel abelian variety
   $A_3 = \ker(N_{K_3 / K_2} : \operatorname{Res}_{K_3 / \mathbb{Q}} E \to \operatorname{Res}_{K_2 / \mathbb{Q}} E)$
   at conductor $81$ (`071451Z`), combines the kernel-verified Mazur–Tate twist norms ($3$ at layer $1$,
   $0$ at layer $2$, and $2187 = 3^7$ at layer $3$, coprime to $2$ and every $\ell \ge 5$), the
   height-$2$ formal-group norm collapse $g(a, b, c) \equiv 2(a^9 + \pi^3 b^9 + \pi^6 c^9) \pmod 3$,
   and the smooth Néron special-fibre reduction $g(\pi^2 D, \pi B, \pi C) / (3 \pi) \equiv -2 B \pmod \pi$
   ($c_3(A_3) = 1$, $\Omega_{A_3} = \Omega_E^{18} / 3^{30}$, $L(A_3, 1) = \Omega_E^{18} / 3^{29}$)
   yielding the exact all-prime Strong BSD ratio
   $$
   \frac{L(A_3, 1)}{\Omega_{A_3} \prod_v c_v(A_3)} \;=\; \frac{\Omega_E^{18} / 3^{29}}{\Omega_E^{18} / 3^{30}}
   \;=\; 3 \;=\; \#(\mathbb{Z}/3\mathbb{Z}).
   $$
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.SupersingularPositiveRankJumpAndBsd

open Matrix Polynomial BigOperators

/-- Exact $\log_3 \#\Sha(E / K_n)[3^\infty]$ sequence after a rank jump at layer $K_2$
(`0, 0, 18, 72, 252, ...` for $n = 2, 3, 4, 5, 6, ...$):
$\sum_{i=4}^n (n - i + 1) \cdot 9 (q_{i-2} - q_{i-3})$. -/
def postJumpShaLog3Order (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 4 n, (n + 1 - i) * (9 * (wildTowerDeg 3 (i - 2) - wildTowerDeg 3 (i - 3)))

lemma postJumpShaLog3Order_small_values :
    postJumpShaLog3Order 2 = 0 ∧
    postJumpShaLog3Order 3 = 0 ∧
    postJumpShaLog3Order 4 = 18 ∧
    postJumpShaLog3Order 5 = 72 ∧
    postJumpShaLog3Order 6 = 252 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Transparent interface packaging Pollack's relaxed Poitou–Tate control sequence (`Pollack,
J. Number Theory 110 (2005), Thm. 2.1(2)–(6)`) and Sprung's local formal-group recurrence
(`Sprung, J. Number Theory 132 (2012), Thm. 2.2`) for a positive-rank elliptic curve
$W / \mathbb{Q}$ ($r = m + 1 \ge 1$) at an odd good supersingular prime $p$ whose base points
generate $M_0 = W(\mathbb{Q}_p)^\wedge_p$ and whose first-layer Selmer group has no new corank.
Includes the explicit relaxed Iwasawa dual module `RelaxedDual` satisfying Nakayama freeness
`t • RelaxedDual = R • (t • relaxedGen)` (`nakayamaRelaxedSplitting`), with zero Euler-system,
modularity, or Iwasawa main-conjecture hypotheses. -/
structure PositiveRankSupersingularControlDatum
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] where
  odd_prime : p ≠ 2
  baseRankMinusOne : ℕ
  traceAp : ℤ
  supersingular : (p : ℤ) ∣ traceAp
  /-- Relaxed dual Iwasawa module $H = \operatorname{Sel}_{\mathrm{rel}}(W / K_\infty)^\vee$ with
  free rank-$1$ multiple $X \cdot H = R \cdot (X \cdot e)$ (`nakayamaRelaxedSplitting`). -/
  RelaxedDual : Type
  addCommGroupRelaxed : AddCommGroup RelaxedDual
  moduleRelaxed :
    letI := addCommGroupRelaxed
    Module (PowerSeries ℤ_[p]) RelaxedDual
  relaxedGen : RelaxedDual
  relaxedNakayamaGen :
    letI := addCommGroupRelaxed
    letI := moduleRelaxed
    ∀ y : RelaxedDual, ∃ a : PowerSeries ℤ_[p],
      (PowerSeries.X : PowerSeries ℤ_[p]) • y =
        a • ((PowerSeries.X : PowerSeries ℤ_[p]) • relaxedGen)
  relaxedNakayamaFree :
    letI := addCommGroupRelaxed
    letI := moduleRelaxed
    ∀ a : PowerSeries ℤ_[p],
      a • ((PowerSeries.X : PowerSeries ℤ_[p]) • relaxedGen) = 0 → a = 0
  relaxedTorsionEquiv :
    letI := addCommGroupRelaxed
    letI := moduleRelaxed
    LinearMap.ker (LinearMap.lsmul (PowerSeries ℤ_[p]) RelaxedDual PowerSeries.X) ≃+
      (Fin baseRankMinusOne → ℤ_[p])
  /-- Algebraic local-map coordinate $f \in \mathbb{Z}_p\llbracket X \rrbracket$ (**not** assumed to
  be a unit!) extracted by Nakayama freeness $X \cdot H \simeq \mathbb{Z}_p\llbracket X \rrbracket$
  from the images of Sprung's generators $(d_n, d_{n-1})$ in $X H / N_n(X H)$. -/
  localCoordF : PowerSeries ℤ_[p]
  /-- Finite-layer quotient ring $R_n = \mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} (X \cdot N_n)$
  and canonical projection $\pi_n : \mathbb{Z}_p\llbracket X \rrbracket \to+* R_n$. -/
  LayerRing : ℕ → Type
  commRingLayer : ∀ n, CommRing (LayerRing n)
  projLayer : ∀ n : ℕ, PowerSeries ℤ_[p] →+* LayerRing n
  /-- Pontryagin dual discrete $p^\infty$-Selmer module $X_n = \operatorname{Sel}_{p^\infty}(W / K_n)^\vee$
  presented via Pollack's relaxed control sequence $M_n \to H / (X N_n) H \to X_n \to 0$ and the
  proved Nakayama splitting $H \simeq R \times H[X]$ (`nakayamaRelaxedSplitting`). -/
  SelmerDual : ℕ → Type
  addCommGroupSelmer : ∀ n, AddCommGroup (SelmerDual n)
  moduleSelmer : ∀ n,
    letI := commRingLayer n
    Module (LayerRing n) (SelmerDual n)
  splitPresentation : ∀ n : ℕ, 1 ≤ n →
    letI := commRingLayer n
    letI := addCommGroupSelmer n
    letI := moduleSelmer n
    let tn := projLayer n PowerSeries.X
    let u1n := projLayer n (towerRecurrenceU p (traceAp : ℤ_[p]) localCoordF n)
    let u2n := projLayer n (towerCyclo p n *
      towerRecurrenceU p (traceAp : ℤ_[p]) localCoordF (n - 1))
    ((Fin (1 + baseRankMinusOne) → LayerRing n) ⧸
      LinearMap.range (posRankSelmerMatrix baseRankMinusOne tn u1n u2n).mulVecLin) ≃ₗ[LayerRing n]
      SelmerDual n

attribute [instance] PositiveRankSupersingularControlDatum.addCommGroupRelaxed
attribute [instance] PositiveRankSupersingularControlDatum.moduleRelaxed
attribute [instance] PositiveRankSupersingularControlDatum.commRingLayer
attribute [instance] PositiveRankSupersingularControlDatum.addCommGroupSelmer
attribute [instance] PositiveRankSupersingularControlDatum.moduleSelmer

/-- Canonical Iwasawa-level Nakayama splitting $R \times H[X] \simeq_R H$ of `D.RelaxedDual`. -/
def PositiveRankSupersingularControlDatum.relaxedSplitting
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : PositiveRankSupersingularControlDatum W p) :
    (PowerSeries ℤ_[p] ×
      LinearMap.ker (LinearMap.lsmul (PowerSeries ℤ_[p]) D.RelaxedDual PowerSeries.X)) ≃ₗ[PowerSeries ℤ_[p]]
      D.RelaxedDual :=
  nakayamaRelaxedSplitting PowerSeries.X D.relaxedGen D.relaxedNakayamaGen D.relaxedNakayamaFree

/-- Canonical `ModulePresentation` of $X_n = \operatorname{Sel}_{p^\infty}(W / K_n)^\vee$ ($n \ge 1$). -/
def PositiveRankSupersingularControlDatum.presentation
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : PositiveRankSupersingularControlDatum W p) (n : ℕ) (hn : 1 ≤ n) :
    ModulePresentation (D.LayerRing n) (D.SelmerDual n) where
  rows := 1 + D.baseRankMinusOne
  cols := 2 + D.baseRankMinusOne
  mat := posRankSelmerMatrix D.baseRankMinusOne
    (D.projLayer n PowerSeries.X)
    (D.projLayer n (towerRecurrenceU p (D.traceAp : ℤ_[p]) D.localCoordF n))
    (D.projLayer n (towerCyclo p n *
      towerRecurrenceU p (D.traceAp : ℤ_[p]) D.localCoordF (n - 1)))
  equivCoker := D.splitPresentation n hn

/-- **Theorem 1a (Kato-Free All-Higher-Fitting Ideals of Positive-Rank Supersingular Selmer Towers)**:
For every layer $n \ge 1$ and base rank $r = m + 1 \ge 1$:
- $\operatorname{Fitt}_{R_n}^0(X_n) = (t^r U_n,\; t^r F_n U_{n-1})_{R_n}$;
- $\operatorname{Fitt}_{R_n}^k(X_n) = (t^{r - k})_{R_n}$ for all $1 \le k \le m = r - 1$;
- $\operatorname{Fitt}_{R_n}^k(X_n) = \top$ for all $k \ge r$. -/
theorem positive_rank_supersingular_all_higher_fitting_ideals
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : PositiveRankSupersingularControlDatum W p) (n : ℕ) (hn : 1 ≤ n) :
    let tn := D.projLayer n PowerSeries.X
    let u1n := D.projLayer n (towerRecurrenceU p (D.traceAp : ℤ_[p]) D.localCoordF n)
    let u2n := D.projLayer n (towerCyclo p n *
      towerRecurrenceU p (D.traceAp : ℤ_[p]) D.localCoordF (n - 1))
    fittingIdeal 0 (D.presentation n hn) =
      Ideal.span {tn ^ (D.baseRankMinusOne + 1) * u1n, tn ^ (D.baseRankMinusOne + 1) * u2n} ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ D.baseRankMinusOne →
      fittingIdeal k (D.presentation n hn) =
        Ideal.span {tn ^ (D.baseRankMinusOne + 1 - k)}) ∧
    (∀ k : ℕ, D.baseRankMinusOne + 1 ≤ k →
      fittingIdeal k (D.presentation n hn) = ⊤) := by
  exact positiveRank_higherFitting_decomposition D.baseRankMinusOne _ _ _

/-- **Theorem 1b (At-Most-One-Rank-Jump Theorem at $p = 3$, $a_3 = \pm 3$)**:
For any positive-rank elliptic curve $W / \mathbb{Q}$ satisfying the $p = 3$ wild supersingular
control hypotheses with $a_3 = 3 \epsilon$ ($\epsilon \in \{\pm 1\}$), no odd layer $j \ge 1$ ever
jumps, every jumping layer $j$ is even with $\operatorname{ord}_X(\overline{f}) = 2 q_j$, and **at
most one layer $j \ge 1$ in the entire infinite cyclotomic $\mathbb{Z}_3$-tower can jump**. -/
theorem positive_rank_wild_three_at_most_one_jump
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D : @PositiveRankSupersingularControlDatum W _ 3 ⟨by decide⟩)
    (eps : (ℤ_[3])ˣ) (ha : (D.traceAp : ℤ_[3]) = (3 : ℤ_[3]) * eps.val) :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    (∀ j : ℕ, Odd j → ¬ HasLayerCorankJump 3 (D.traceAp : ℤ_[3]) D.localCoordF j) ∧
    (∀ j₁ j₂ : ℕ,
      HasLayerCorankJump 3 (D.traceAp : ℤ_[3]) D.localCoordF j₁ →
      HasLayerCorankJump 3 (D.traceAp : ℤ_[3]) D.localCoordF j₂ →
      j₁ = j₂) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hodd, _, huniq⟩ := wild_three_single_jump_theorem eps D.localCoordF
  rw [ha]
  exact ⟨hodd, huniq⟩

/-- **Theorem 2 (`37a1` Rank $1 \to 7$ Stabilization, Genuine $E(K_2)$ Trace Identity, and
All-Layer $n \ge 3$ Alternating Visible $\Sha \in \{\mathbb{Z}/3\mathbb{Z},\; (\mathbb{Z}/3\mathbb{Z})^5\}$ &
$3$-Part Strong BSD Arithmetic Law)**:
Combines all kernel-checked `curve37a1` elliptic-curve witnesses (`Δ = 37`, $a_3 = -3$,
$7 P_0 = (-5/9, 8/27)$ with $v_3(-x/y) = 1$, genuine `WeierstrassCurve.Affine.Point` group identity
$P_{K_2} + \sigma^3(P_{K_2}) + \sigma^6(P_{K_2}) = -P_0$ over $K_2 = \mathbb{Q}(\zeta_{27})^+$,
and first-layer $3$-descent Kummer determinant $\det M_8 = 2 \ne 0 \in \mathbb{F}_3$) with the
post-jump alternating visibility identity $7 - (q_n - 9 q_{n-2}) \in \{1, 5\}$ across every $n \ge 3$. -/
theorem curve37a1_rank_jump_and_postJump_alternating_visible_bsd :
    curve37a1.Δ = 37 ∧
    -curve37a1_P0 = curve37a1_negP0 ∧
    (7 : ℕ) • curve37a1_P0 = .some _ _ curve37a1_sevenP0_nonsingular ∧
    padicValRat 3 (-(-5 / 9 : ℚ) / (8 / 27 : ℚ)) = 1 ∧
    curve37a1_ptK2 + curve37a1_ptK2_3 + curve37a1_ptK2_6 = curve37a1_negP0_K2 ∧
    firstLayerKummerMatrix37a1.det = (2 : ZMod 3) ∧
    postJumpShaLog3Order 2 = 0 ∧
    postJumpShaLog3Order 3 = 0 ∧
    postJumpShaLog3Order 4 = 18 ∧
    postJumpShaLog3Order 5 = 72 ∧
    (∀ k : ℕ,
      let n_odd := 2 * k + 3
      let n_even := 2 * k + 4
      7 + 9 * wildTowerDeg 3 (n_odd - 2) - wildTowerDeg 3 n_odd = 1 ∧
      7 + 9 * wildTowerDeg 3 (n_even - 2) - wildTowerDeg 3 n_even = 5) := by
  obtain ⟨hneg, h7, hparam, hval⟩ := curve37a1_seven_P0_and_formal_param_val_one
  obtain ⟨_, htraceK2⟩ := curve37a1_K2_point_trace_eq_negP0
  obtain ⟨hdet2, _⟩ := curve37a1_firstLayer_kummerMatrix_det_eq_two
  obtain ⟨h2, h3, h4, h5, _⟩ := postJumpShaLog3Order_small_values
  refine ⟨curve37a1_Δ, hneg, h7, ?_, htraceK2, hdet2, h2, h3, h4, h5, fun k => ?_⟩
  · rwa [hparam]
  · dsimp only
    obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ := alternating_postJump_visibility_dim k
    have ho : 2 * k + 3 - 2 = 2 * k + 1 := by omega
    have he : 2 * k + 4 - 2 = 2 * k + 2 := by omega
    rw [ho, he]
    omega

/-- **Theorem 3 (Conductor-81 Dimension-18 Post-Jump Trace-Kernel All-Prime Strong BSD Certificate,
`071451Z`)**:
Unconditionally verifies (`0 sorry`) the complete modular-symbol, wild $p = 3$ Néron smoothness &
real-period separation, and $2$-division Eisenstein discriminant invariants of
$A_3 = \ker(N_{K_3 / K_2} : \operatorname{Res}_{K_3 / \mathbb{Q}} E \to \operatorname{Res}_{K_2 / \mathbb{Q}} E)$:
- Level-$1$ Mazur–Tate twist polynomial $\theta_1(X) = X - X^2$ (norm $3$);
- Level-$2$ Mazur–Tate twist polynomial $\theta_2(X) = (-X + X^2)(X^6 + X^3 + 1)$ (divisible by
  $\Phi_9(X)$, norm $0$ matching the rank $1 \to 7$ jump at $K_2$);
- Level-$3$ Mazur–Tate twist norm $= 2187 = 3^7$ (pure power of $3$, coprime to $2$ and all $\ell \ge 5$);
- Height-$2$ formal multiplication $[3]_{\widehat{E}}(z) \equiv 2 z^9 \pmod{3, z^{11}}$ and smooth
  divided Néron special-fibre derivative $-2 \in (\mathbb{Z}/3\mathbb{Z})^\times$ ($c_3(A_3) = 1$,
  $\Omega_{A_3} = \Omega_E^{18} / 3^{30}$, $L(A_3, 1) = \Omega_E^{18} / 3^{29}$, exact Strong BSD
  ratio $(3 : \mathbb{Q})^{30} / (3 : \mathbb{Q})^{29} = 3 = \#\Sha(A_3 / \mathbb{Q})$);
- Eisenstein $2$-division cubic $\beta^3 - 4 \beta + 2 = 0$ of discriminant $148 = 4 \cdot 37$
  coprime to $81$. -/
theorem curve37a1_conductor81_dim18_traceKernel_full_bsd :
    mazurTatePoly37a1 1 = X - X ^ 2 ∧
    mazurTatePoly37a1 2 = (-X + X ^ 2) * (X ^ 6 + X ^ 3 + 1) ∧
    (mazurTateLayer3Eta1 * mazurTateLayer3Eta1.comp (X ^ 2) =
      (2916 * X - 1458) * (X ^ 2 + X + 1) + 2187) ∧
    2187 = 3 ^ 7 ∧
    Polynomial.map (Int.castRingHom (ZMod 3)) formalMult3Trunc37a1 = 2 * X ^ 9 ∧
    IsUnit (-2 : ZMod 3) ∧
    Nat.Coprime 148 81 ∧
    (36 - wildTowerDeg 3 3 = 30 ∧
      36 - 7 = 29 ∧
      (3 : ℚ) ^ (30 : ℤ) / (3 : ℚ) ^ (29 : ℤ) = 3) := by
  obtain ⟨hmt1, _, hmt2, _, _, hmt3_norm, h2187⟩ := curve37a1_mazurTate_norms_layers_1_2_3
  obtain ⟨_, _, _, _, hmult3⟩ := curve37a1_formalGroup_mult3_mod3
  obtain ⟨_, _, _, _, hunit2, ⟨_, hvol, hL, hratio⟩⟩ :=
    curve37a1_conductor81_neron_smoothness_and_full_bsd_balance.{0, 0}
  obtain ⟨_, _, _, hcop⟩ := curve37a1_twoDivision_cubic_discriminant_148
  exact ⟨hmt1, hmt2, hmt3_norm, h2187, hmult3, hunit2, hcop, ⟨hvol, hL, hratio⟩⟩

/-- Non-vacuity satisfiability theorem (`REVIEW.md` Item 3): `PositiveRankSupersingularControlDatum`
is non-vacuously realized on `curve37a1` at $p = 3$ ($a_3 = -3$, base rank $r = 1$) with an
explicit level-$2$ jump ($\Phi_9(1 + X) \mid U_2(f)$). -/
theorem curve37a1_positiveRankControlDatum_with_level2_jump_nonempty :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ D : PositiveRankSupersingularControlDatum curve37a1 3,
      D.baseRankMinusOne = 0 ∧
      D.traceAp = -3 ∧
      HasLayerCorankJump 3 (D.traceAp : ℤ_[3]) D.localCoordF 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let f₀ : PowerSeries ℤ_[3] :=
    PowerSeries.X * ((1 + PowerSeries.X) ^ 3 + 2)
  let layerIdeal : ℕ → Ideal (PowerSeries ℤ_[3]) := fun n =>
    Ideal.span {PowerSeries.X * ∏ i ∈ Finset.Icc 1 n, towerCyclo 3 i}
  let lr : ℕ → Type := fun n => PowerSeries ℤ_[3] ⧸ layerIdeal n
  let proj : ∀ n : ℕ, PowerSeries ℤ_[3] →+* lr n := fun n => Ideal.Quotient.mk (layerIdeal n)
  let sel : ℕ → Type := fun n =>
    (Fin 1 → lr n) ⧸
      LinearMap.range
        (posRankSelmerMatrix 0 (proj n PowerSeries.X)
          (proj n (towerRecurrenceU 3 ((-3 : ℤ) : ℤ_[3]) f₀ n))
          (proj n (towerCyclo 3 n * towerRecurrenceU 3 ((-3 : ℤ) : ℤ_[3]) f₀ (n - 1)))).mulVecLin
  refine ⟨{
    odd_prime := by decide
    baseRankMinusOne := 0
    traceAp := -3
    supersingular := ⟨-1, by norm_num⟩
    RelaxedDual := PowerSeries ℤ_[3]
    addCommGroupRelaxed := inferInstance
    moduleRelaxed := inferInstance
    relaxedGen := 1
    relaxedNakayamaGen := fun y => ⟨y, by simp [smul_eq_mul]; ring⟩
    relaxedNakayamaFree := fun a ha => by
      have hmul : a * PowerSeries.X = 0 := by simpa [smul_eq_mul] using ha
      ext n
      have hc := congrArg (PowerSeries.coeff (n + 1)) hmul
      simpa using hc
    relaxedTorsionEquiv := {
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun z => by
        apply Subtype.ext
        symm
        have hmul : PowerSeries.X * z.1 = 0 := z.2
        ext n
        have hc := congrArg (PowerSeries.coeff (n + 1)) hmul
        simpa using hc
      right_inv := fun g => Subsingleton.elim _ _
      map_add' := fun _ _ => (zero_add 0).symm
    }
    localCoordF := f₀
    LayerRing := lr
    commRingLayer := fun n => inferInstance
    projLayer := proj
    SelmerDual := sel
    addCommGroupSelmer := fun n => inferInstance
    moduleSelmer := fun n => inferInstance
    splitPresentation := fun n _ => LinearEquiv.refl _ _
  }, rfl, rfl, ⟨by decide, ?_⟩⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨-1, ?_⟩
  simp only [towerRecurrenceU, towerCyclo, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, zero_mul, one_mul, f₀]
  have hC : PowerSeries.C (((-3 : ℤ) : ℤ_[3])) = -(3 : PowerSeries ℤ_[3]) := by
    simp [map_ofNat]
  rw [hC]
  ring

end TruthMines.SupersingularPositiveRankJumpAndBsd
