module

public import TruthMines.SupersingularPositiveRankJumpAndBsd.HigherFittingAndSingleJump
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

/-!
# Explicit Cyclotomic Relaxed Control Derivation and Exact $\mathbb{Q}_p$-Selmer Corank Jump Theory

Connects the algebraic higher-Fitting and wild-$p = 3$ single-jump machinery of
`HigherFittingAndSingleJump.lean` directly to an elliptic curve $W / \mathbb{Q}$ over the
**actual** cyclotomic Iwasawa finite-layer quotient rings
$$
R_n \;=\; \mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} \bigl((1 + X)^{p^n} - 1\bigr)
  \;=\; \mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} (X \cdot N_n), \qquad
  N_n = \prod_{i=1}^n \Phi_{p^i}(1 + X):
$$

1. **Derivation of the Split Presentation from Pollack's Relaxed Control Exact Sequence
   (`exists_localCoordF_of_recurrence`, `RelaxedCyclotomicControlTower.derivedSplitPresentation`)**:
   Starting from Pollack's relaxed Poitou–Tate control sequence
   $M_n \to H / (X N_n) H \to X_n \to 0$ over the concrete quotient rings `CyclotomicLayerRing p n`
   (with level-$0$ zero local map from positive-rank rational points generating $M_0$, no new Selmer
   corank at layer $1$, and Sprung's $3$-term formal-group recurrence modulo $N_n$), **constructs**
   the algebraic local coordinate $f \in \mathbb{Z}_p\llbracket X \rrbracket$ via compactness
   queue-lifting and **proves** (rather than assuming) the split $R_n$-module isomorphism
   $$
   \bigl(\operatorname{Fin} (1 + m) \to R_n\bigr) \mathbin{\!/\!}
     \operatorname{im}\bigl(\operatorname{posRankSelmerMatrix} m\, t_n\, u_{1,n}\, u_{2,n}\bigr)
   \;\simeq_{R_n}\; X_n.
   $$
2. **Exact $\mathbb{Q}_p$-Selmer Corank Jump Detection and Wild $p = 3$ Single-Corank-Jump Theorem
   (`RelaxedCyclotomicControlTower.selmerCorank_eq_sum_jumps`,
   `RelaxedCyclotomicControlTower.selmerCorank_gt_iff_hasLayerCorankJump`,
   `RelaxedCyclotomicControlTower.wild_three_at_most_one_selmerCorank_jump`)**:
   Using Mathlib's Eisenstein irreducibility of $\Phi_{p^j}(1 + X)$ and Weierstrass preparation
   (`Polynomial.IsDistinguishedAt.algEquivQuotient`), proves that for every layer $n \ge 1$, the
   actual Selmer corank $\operatorname{corank}_{\mathbb{Z}_p} \operatorname{Sel}_{p^\infty}(W / K_n)
   = \operatorname{finrank}_{\mathbb{Q}_p} \operatorname{Hom}_{\mathbb{Z}_p}(X_n, \mathbb{Q}_p)$ equals
   $$
   r \;+\; \sum_{\substack{1 \le j \le n \\ \Phi_{p^j}(1 + X) \mid U_j(f)}} (p - 1) p^{j - 1},
   $$
   so `HasLayerCorankJump` holds at layer $j$ **if and only if** the Selmer corank strictly increases
   at layer $j$ (by $\varphi(p^j) = (p - 1) p^{j-1}$). Combining with `wild_three_single_jump_theorem`
   proves that at $p = 3$ with $a_3 = \pm 3$, **`selmerCorank` increases at most once across the
   entire infinite cyclotomic tower**, and never at an odd layer.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.SupersingularPositiveRankJumpAndBsd

open Polynomial PowerSeries Matrix BigOperators
open scoped PowerSeries.WithPiTopology

section CyclotomicLayerRingsAndQueueLifting

/-- Cyclotomic norm product $N_n = \prod_{i=1}^n \Phi_{p^i}(1 + X) \in \mathbb{Z}_p\llbracket X \rrbracket$
(with $N_0 = 1$). -/
def towerNorm (p : ℕ) [Fact p.Prime] (n : ℕ) : PowerSeries ℤ_[p] :=
  ∏ i ∈ Finset.Icc 1 n, towerCyclo p i

/-- Full cyclotomic group-ring modulus $\omega_n = X \cdot N_n = (1 + X)^{p^n} - 1 \in \mathbb{Z}_p\llbracket X \rrbracket$. -/
def towerOmega (p : ℕ) [Fact p.Prime] (n : ℕ) : PowerSeries ℤ_[p] :=
  PowerSeries.X * towerNorm p n

/-- Concrete finite-layer cyclotomic ideal $(\omega_n) = (X \cdot N_n) \trianglelefteq \mathbb{Z}_p\llbracket X \rrbracket$. -/
abbrev CyclotomicLayerIdeal (p : ℕ) [Fact p.Prime] (n : ℕ) : Ideal (PowerSeries ℤ_[p]) :=
  Ideal.span {towerOmega p n}

/-- Concrete finite-layer cyclotomic Iwasawa quotient ring
$R_n = \mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} (X \cdot N_n)$. -/
abbrev CyclotomicLayerRing (p : ℕ) [Fact p.Prime] (n : ℕ) : Type :=
  PowerSeries ℤ_[p] ⧸ CyclotomicLayerIdeal p n

/-- Canonical ring projection $\pi_n : \mathbb{Z}_p\llbracket X \rrbracket \to+* R_n$. -/
def cyclotomicLayerProj (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerSeries ℤ_[p] →+* CyclotomicLayerRing p n :=
  Ideal.Quotient.mk (CyclotomicLayerIdeal p n)

lemma towerNorm_zero (p : ℕ) [Fact p.Prime] : towerNorm p 0 = 1 := by
  simp [towerNorm]

lemma towerNorm_succ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    towerNorm p (n + 1) = towerNorm p n * towerCyclo p (n + 1) := by
  unfold towerNorm
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

lemma towerNorm_one (p : ℕ) [Fact p.Prime] : towerNorm p 1 = towerCyclo p 1 := by
  rw [towerNorm_succ, towerNorm_zero, one_mul]

lemma towerOmega_zero (p : ℕ) [Fact p.Prime] : towerOmega p 0 = PowerSeries.X := by
  simp [towerOmega, towerNorm_zero]

lemma towerOmega_succ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    towerOmega p (n + 1) = towerOmega p n * towerCyclo p (n + 1) := by
  unfold towerOmega
  rw [towerNorm_succ, mul_assoc]

lemma towerOmega_eq_pow_sub_one (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, towerOmega p n = (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n) - 1
  | 0 => by simp [towerOmega_zero]
  | n + 1 => by
    rw [towerOmega_succ, towerOmega_eq_pow_sub_one p n]
    change ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n) - 1) *
      (∑ k ∈ Finset.range p, (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (k * p ^ n)) = _
    have hgeom : ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n) - 1) *
        ∑ k ∈ Finset.range p, ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n)) ^ k =
        ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n)) ^ p - 1 := by
      rw [mul_comm]
      exact geom_sum_mul ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n)) p
    have hsum : (∑ k ∈ Finset.range p, (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (k * p ^ n)) =
        ∑ k ∈ Finset.range p, ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n)) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hsum, hgeom, ← pow_mul, ← pow_succ]

lemma constantCoeff_towerCyclo_pos (p : ℕ) [Fact p.Prime] {j : ℕ} (hj : 1 ≤ j) :
    PowerSeries.constantCoeff (towerCyclo p j) = (p : ℤ_[p]) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp [towerCyclo]

lemma towerCyclo_sub_p_dvd_by_towerOmega (p : ℕ) [Fact p.Prime] (n : ℕ) :
    towerOmega p n ∣ towerCyclo p (n + 1) - PowerSeries.C (p : ℤ_[p]) := by
  rw [towerOmega_eq_pow_sub_one]
  let y : PowerSeries ℤ_[p] := (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n)
  have hy : ∀ k : ℕ, y - 1 ∣ y ^ k - 1 := fun k => by
    simpa using sub_dvd_pow_sub_pow y 1 k
  have hsum : y - 1 ∣ ∑ k ∈ Finset.range p, (y ^ k - 1) :=
    Finset.dvd_sum fun k _ => hy k
  have hrew : (∑ k ∈ Finset.range p, (y ^ k - 1)) =
      towerCyclo p (n + 1) - PowerSeries.C (p : ℤ_[p]) := by
    rw [Finset.sum_sub_distrib]
    simp only [towerCyclo, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_natCast]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [y]
    rw [← pow_mul, mul_comm]
  rwa [hrew] at hsum

/-- For every $f \in \mathbb{Z}_p\llbracket X \rrbracket$ (even non-units!) and every $n \ge 1$,
the cyclotomic norm $N_n$ automatically lies in $I_n(f) = (U_n(f), F_n U_{n-1}(f))$. -/
theorem towerNorm_mem_towerKernelIdeal (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (f : PowerSeries ℤ_[p]) :
    ∀ n : ℕ, 1 ≤ n → towerNorm p n ∈ towerKernelIdeal p a f n
  | 0, h => by omega
  | 1, _ => by
    change towerNorm p 1 ∈ Ideal.span {towerRecurrenceU p a f 1, towerCyclo p 1 * f}
    have hU1 : towerRecurrenceU p a f 1 = 1 := rfl
    rw [hU1]
    have h1 : (1 : PowerSeries ℤ_[p]) ∈ Ideal.span {(1 : PowerSeries ℤ_[p]), towerCyclo p 1 * f} :=
      Ideal.subset_span (Set.mem_insert _ _)
    simpa using Ideal.mul_mem_left _ (towerNorm p 1) h1
  | n + 2, _ => by
    have ih := towerNorm_mem_towerKernelIdeal p a f (n + 1) (by omega)
    rw [towerNorm_succ p (n + 1)]
    change towerNorm p (n + 1) * towerCyclo p (n + 2) ∈
      Ideal.span {towerRecurrenceU p a f (n + 2),
        towerCyclo p (n + 2) * towerRecurrenceU p a f (n + 1)}
    let J : Ideal (PowerSeries ℤ_[p]) :=
      Ideal.span {towerRecurrenceU p a f (n + 2),
        towerCyclo p (n + 2) * towerRecurrenceU p a f (n + 1)}
    suffices hsub : ∀ z ∈ towerKernelIdeal p a f (n + 1), z * towerCyclo p (n + 2) ∈ J from
      hsub _ ih
    intro z hz
    change z ∈ Ideal.span {towerRecurrenceU p a f (n + 1),
      towerCyclo p (n + 1) * towerRecurrenceU p a f n} at hz
    rw [Ideal.mem_span_pair] at hz
    obtain ⟨c₁, c₂, rfl⟩ := hz
    have h1 : towerCyclo p (n + 2) * towerRecurrenceU p a f (n + 1) ∈ J :=
      Ideal.subset_span (by simp)
    have h2 : towerRecurrenceU p a f (n + 2) ∈ J :=
      Ideal.subset_span (by simp)
    have hrec : towerCyclo p (n + 1) * towerRecurrenceU p a f n =
        PowerSeries.C a * towerRecurrenceU p a f (n + 1) - towerRecurrenceU p a f (n + 2) := by
      change _ = PowerSeries.C a * towerRecurrenceU p a f (n + 1) -
        (PowerSeries.C a * towerRecurrenceU p a f (n + 1) -
          towerCyclo p (n + 1) * towerRecurrenceU p a f n)
      ring
    have heq : (c₁ * towerRecurrenceU p a f (n + 1) +
          c₂ * (towerCyclo p (n + 1) * towerRecurrenceU p a f n)) * towerCyclo p (n + 2) =
        (c₁ + c₂ * PowerSeries.C a) *
          (towerCyclo p (n + 2) * towerRecurrenceU p a f (n + 1)) -
        (c₂ * towerCyclo p (n + 2)) * towerRecurrenceU p a f (n + 2) := by
      rw [hrec]; ring
    rw [heq]
    exact J.sub_mem (J.mul_mem_left _ h1) (J.mul_mem_left _ h2)

/-- General two-parameter linear recurrence $W_0(u, v) = v$, $W_1(u, v) = u$,
$W_{i+2}(u, v) = a W_{i+1}(u, v) - F_{i+1} W_i(u, v)$ in $\mathbb{Z}_p\llbracket X \rrbracket$. -/
private def twoParamRecurrenceW (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (uv : PowerSeries ℤ_[p] × PowerSeries ℤ_[p]) : ℕ → PowerSeries ℤ_[p]
  | 0 => uv.2
  | 1 => uv.1
  | i + 2 =>
      PowerSeries.C a * twoParamRecurrenceW p a uv (i + 1) -
        towerCyclo p (i + 1) * twoParamRecurrenceW p a uv i

private lemma twoParamRecurrenceW_sub (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (uv₁ uv₂ : PowerSeries ℤ_[p] × PowerSeries ℤ_[p]) :
    ∀ k : ℕ, twoParamRecurrenceW p a (uv₁ - uv₂) k =
      twoParamRecurrenceW p a uv₁ k - twoParamRecurrenceW p a uv₂ k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [twoParamRecurrenceW, twoParamRecurrenceW_sub p a uv₁ uv₂ (k + 1),
      twoParamRecurrenceW_sub p a uv₁ uv₂ k]
    ring

private lemma twoParamRecurrenceW_unit_eq (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (u : (PowerSeries ℤ_[p])ˣ) (v : PowerSeries ℤ_[p]) :
    ∀ k : ℕ, twoParamRecurrenceW p a (u.val, v) k =
      u.val * towerRecurrenceU p a ((↑u⁻¹ : PowerSeries ℤ_[p]) * v) k
  | 0 => by
    simp [twoParamRecurrenceW, towerRecurrenceU, ← mul_assoc]
  | 1 => by
    simp [twoParamRecurrenceW, towerRecurrenceU]
  | k + 2 => by
    simp only [twoParamRecurrenceW, towerRecurrenceU,
      twoParamRecurrenceW_unit_eq p a u v (k + 1),
      twoParamRecurrenceW_unit_eq p a u v k]
    ring

private lemma exists_backward_multiple (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (x y : PowerSeries ℤ_[p]),
      ∃ uv : PowerSeries ℤ_[p] × PowerSeries ℤ_[p],
        twoParamRecurrenceW p a uv (n + 1) = towerNorm p n * x ∧
        twoParamRecurrenceW p a uv n = towerNorm p n * y ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ n → towerNorm p i ∣ twoParamRecurrenceW p a uv i
  | 0, h, _, _ => by omega
  | 1, _, x, y => by
    refine ⟨(towerNorm p 1 * y, PowerSeries.C a * y - x), ?_, rfl, ?_⟩
    · simp only [twoParamRecurrenceW, towerNorm_one]
      ring
    · intro i hi1 hi2
      have : i = 1 := by omega
      subst this
      exact ⟨y, rfl⟩
  | n + 2, _, x, y => by
    obtain ⟨uv, huv2, huv1, huv_le⟩ :=
      exists_backward_multiple p a (n + 1) (by omega)
        (towerCyclo p (n + 2) * y) (PowerSeries.C a * y - x)
    refine ⟨uv, ?_, ?_, ?_⟩
    · change PowerSeries.C a * twoParamRecurrenceW p a uv (n + 2) -
        towerCyclo p (n + 2) * twoParamRecurrenceW p a uv (n + 1) = _
      rw [huv2, huv1, towerNorm_succ p (n + 1)]
      ring
    · rw [huv2, towerNorm_succ p (n + 1), mul_assoc]
    · intro i hi1 hi2
      rcases Nat.lt_or_eq_of_le hi2 with hlt | rfl
      · exact huv_le i hi1 (by omega)
      · rw [huv2, ← mul_assoc, ← towerNorm_succ p (n + 1)]
        exact dvd_mul_right _ _

private lemma exists_finite_queue_lift (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (D : ℕ → PowerSeries ℤ_[p])
    (hrec : ∀ n : ℕ, 1 ≤ n →
      towerNorm p n ∣ D (n + 1) - (PowerSeries.C a * D n - towerCyclo p n * D (n - 1))) :
    ∀ m : ℕ, ∃ uv : PowerSeries ℤ_[p] × PowerSeries ℤ_[p],
      ∀ i : ℕ, 1 ≤ i → i ≤ m + 2 → towerNorm p i ∣ twoParamRecurrenceW p a uv i - D i
  | 0 => by
    obtain ⟨q₀, hq₀⟩ := hrec 1 le_rfl
    rw [towerNorm_one] at hq₀
    refine ⟨(D 1, D 0 - q₀), ?_⟩
    intro i hi1 hi2
    have hcases : i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl
    · simp [twoParamRecurrenceW]
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      change (PowerSeries.C a * D 1 - towerCyclo p 1 * (D 0 - q₀)) - D 2 = 0
      calc (PowerSeries.C a * D 1 - towerCyclo p 1 * (D 0 - q₀)) - D 2
          = towerCyclo p 1 * q₀ - (D 2 - (PowerSeries.C a * D 1 - towerCyclo p 1 * D 0)) := by
            ring
        _ = 0 := by rw [hq₀, sub_self]
  | m + 1 => by
    obtain ⟨uv, huv⟩ := exists_finite_queue_lift p a D hrec m
    have herr : towerNorm p (m + 2) ∣
        twoParamRecurrenceW p a uv (m + 3) - D (m + 3) := by
      have h1 := huv (m + 2) (by omega) le_rfl
      have h0 := huv (m + 1) (by omega) (by omega)
      have h0' : towerNorm p (m + 2) ∣
          towerCyclo p (m + 2) * (twoParamRecurrenceW p a uv (m + 1) - D (m + 1)) := by
        rw [towerNorm_succ, mul_comm (towerNorm p (m + 1))]
        exact mul_dvd_mul_left _ h0
      have hD := hrec (m + 2) (by omega)
      have hrew : twoParamRecurrenceW p a uv (m + 3) - D (m + 3) =
          PowerSeries.C a * (twoParamRecurrenceW p a uv (m + 2) - D (m + 2)) -
            towerCyclo p (m + 2) * (twoParamRecurrenceW p a uv (m + 1) - D (m + 1)) -
            (D (m + 3) - (PowerSeries.C a * D (m + 2) - towerCyclo p (m + 2) * D (m + 1))) := by
        change (PowerSeries.C a * twoParamRecurrenceW p a uv (m + 2) -
          towerCyclo p (m + 2) * twoParamRecurrenceW p a uv (m + 1)) - D (m + 3) = _
        ring
      rw [hrew]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h1 _) h0') hD
    obtain ⟨x, hx⟩ := herr
    obtain ⟨δ, hδ_top, hδ_mid, hδ_le⟩ := exists_backward_multiple p a (m + 2) (by omega) x 0
    refine ⟨uv - δ, ?_⟩
    intro i hi1 hi2
    rw [twoParamRecurrenceW_sub]
    rcases Nat.lt_or_eq_of_le hi2 with hlt | rfl
    · have hprev := huv i hi1 (by omega)
      have hδi := hδ_le i hi1 (by omega)
      have hrew : (twoParamRecurrenceW p a uv i - twoParamRecurrenceW p a δ i) - D i =
          (twoParamRecurrenceW p a uv i - D i) - twoParamRecurrenceW p a δ i := by ring
      rw [hrew]
      exact dvd_sub hprev hδi
    · refine ⟨0, ?_⟩
      rw [mul_zero, hδ_top, ← hx]
      ring

private lemma compactSpace_powerSeries_padicInt (p : ℕ) [Fact p.Prime] :
    CompactSpace (PowerSeries ℤ_[p]) := by
  change CompactSpace ((Unit →₀ ℕ) → ℤ_[p])
  infer_instance

private lemma continuous_twoParamRecurrenceW (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    ∀ k : ℕ, Continuous (fun uv : PowerSeries ℤ_[p] × PowerSeries ℤ_[p] =>
      twoParamRecurrenceW p a uv k)
  | 0 => continuous_snd
  | 1 => continuous_fst
  | k + 2 => by
    simp only [twoParamRecurrenceW]
    exact (continuous_const.mul (continuous_twoParamRecurrenceW p a (k + 1))).sub
      (continuous_const.mul (continuous_twoParamRecurrenceW p a k))

private lemma isClosed_dvd_powerSeries (p : ℕ) [Fact p.Prime] (g : PowerSeries ℤ_[p]) :
    IsClosed {x : PowerSeries ℤ_[p] | g ∣ x} := by
  let _ := compactSpace_powerSeries_padicInt p
  have heq : {x : PowerSeries ℤ_[p] | g ∣ x} = (fun y => g * y) '' Set.univ := by
    ext x; simp [dvd_def, eq_comm]
  rw [heq]
  exact (isCompact_univ.image (continuous_const.mul continuous_id)).isClosed

/-- **Compactness Queue-Lifting & Algebraic Local-Coordinate Extraction (`064144Z`)**:
Given any sequence $D_n \in \mathbb{Z}_p\llbracket X \rrbracket$ whose first term $D_1$ is a unit
modulo $F_1 = \Phi_p(1 + X)$ and which satisfies Sprung's $3$-term recurrence
$D_{n+1} \equiv a D_n - F_n D_{n-1} \pmod{N_n}$ for all $n \ge 1$, there exists a (possibly
non-unit) series $f \in \mathbb{Z}_p\llbracket X \rrbracket$ and a unit $u \in (\mathbb{Z}_p\llbracket X \rrbracket)^\times$
such that $u \cdot U_n(f) \equiv D_n \pmod{N_n}$ for every $n \ge 1$, and hence
$$
(N_n,\; D_n,\; F_n D_{n-1}) \;=\; \bigl(U_n(f),\; F_n U_{n-1}(f)\bigr) \;=\; I_n(f)
  \qquad (\forall n \ge 1).
$$ -/
theorem exists_localCoordF_of_recurrence (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (D : ℕ → PowerSeries ℤ_[p])
    (hD1 : IsUnit (Ideal.Quotient.mk (Ideal.span {towerCyclo p 1}) (D 1)))
    (hrec : ∀ n : ℕ, 1 ≤ n →
      towerNorm p n ∣ D (n + 1) - (PowerSeries.C a * D n - towerCyclo p n * D (n - 1))) :
    ∃ (f : PowerSeries ℤ_[p]) (u : (PowerSeries ℤ_[p])ˣ),
      (∀ n : ℕ, 1 ≤ n → towerNorm p n ∣ u.val * towerRecurrenceU p a f n - D n) ∧
      (∀ n : ℕ, 1 ≤ n →
        Ideal.span {towerNorm p n, D n, towerCyclo p n * D (n - 1)} =
          towerKernelIdeal p a f n) := by
  let _ := compactSpace_powerSeries_padicInt p
  let S : ℕ → Set (PowerSeries ℤ_[p] × PowerSeries ℤ_[p]) := fun m =>
    {uv | ∀ i : ℕ, 1 ≤ i → i ≤ m + 2 → towerNorm p i ∣ twoParamRecurrenceW p a uv i - D i}
  have hS_closed : ∀ m : ℕ, IsClosed (S m) := fun m => by
    simp only [S, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact (isClosed_dvd_powerSeries p (towerNorm p i)).preimage
      ((continuous_twoParamRecurrenceW p a i).sub continuous_const)
  obtain ⟨uv, huv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun m x hx i hi1 hi2 => hx i hi1 (by omega))
    (exists_finite_queue_lift p a D hrec)
    (hS_closed 0).isCompact hS_closed
  have hall : ∀ n : ℕ, 1 ≤ n → towerNorm p n ∣ twoParamRecurrenceW p a uv n - D n := fun n hn =>
    (Set.mem_iInter.mp huv n) n hn (by omega)
  have hu_unit : IsUnit uv.1 := by
    have h1 := hall 1 le_rfl
    rw [towerNorm_one] at h1
    change towerCyclo p 1 ∣ uv.1 - D 1 at h1
    have hmk : Ideal.Quotient.mk (Ideal.span {towerCyclo p 1}) uv.1 =
        Ideal.Quotient.mk (Ideal.span {towerCyclo p 1}) (D 1) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact h1
    have hu_mod : IsUnit (Ideal.Quotient.mk (Ideal.span {towerCyclo p 1}) uv.1) := hmk ▸ hD1
    obtain ⟨w, hw⟩ := hu_mod.exists_right_inv
    obtain ⟨w_rep, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hmem : uv.1 * w_rep - 1 ∈ Ideal.span {towerCyclo p 1} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hw, sub_self]
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc := congrArg PowerSeries.constantCoeff hq
    rw [map_sub, map_mul, map_one, map_mul, constantCoeff_towerCyclo_pos p le_rfl] at hc
    by_contra hnu
    have hp_dvd : (p : ℤ_[p]) ∣ PowerSeries.constantCoeff uv.1 :=
      (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hnu)
    obtain ⟨c₀, hc₀⟩ := hp_dvd
    have hp_one : (p : ℤ_[p]) ∣ 1 := ⟨c₀ * PowerSeries.constantCoeff w_rep -
      PowerSeries.constantCoeff q, by
        calc (1 : ℤ_[p])
            = PowerSeries.constantCoeff uv.1 * PowerSeries.constantCoeff w_rep -
                (PowerSeries.constantCoeff uv.1 * PowerSeries.constantCoeff w_rep - 1) := by ring
          _ = PowerSeries.constantCoeff uv.1 * PowerSeries.constantCoeff w_rep -
                p * PowerSeries.constantCoeff q := by rw [hc]
          _ = (p * c₀) * PowerSeries.constantCoeff w_rep -
                p * PowerSeries.constantCoeff q := by rw [hc₀]
          _ = p * (c₀ * PowerSeries.constantCoeff w_rep - PowerSeries.constantCoeff q) := by ring⟩
    exact PadicInt.p_nonunit (isUnit_of_dvd_one hp_one)
  let u : (PowerSeries ℤ_[p])ˣ := hu_unit.unit
  let f : PowerSeries ℤ_[p] := (↑u⁻¹ : PowerSeries ℤ_[p]) * uv.2
  have hW_eq : ∀ k : ℕ, twoParamRecurrenceW p a uv k = u.val * towerRecurrenceU p a f k :=
    twoParamRecurrenceW_unit_eq p a u uv.2
  have hdvd_u : ∀ n : ℕ, 1 ≤ n → towerNorm p n ∣ u.val * towerRecurrenceU p a f n - D n := by
    intro n hn
    rw [← hW_eq n]
    exact hall n hn
  refine ⟨f, u, hdvd_u, fun n hn => ?_⟩
  rcases n with _ | m
  · omega
  · change Ideal.span {towerNorm p (m + 1), D (m + 1), towerCyclo p (m + 1) * D m} =
      Ideal.span {towerRecurrenceU p a f (m + 1),
        towerCyclo p (m + 1) * towerRecurrenceU p a f m}
    let I := Ideal.span {towerNorm p (m + 1), D (m + 1), towerCyclo p (m + 1) * D m}
    let J := Ideal.span {towerRecurrenceU p a f (m + 1),
      towerCyclo p (m + 1) * towerRecurrenceU p a f m}
    have hN_in_J : towerNorm p (m + 1) ∈ J := towerNorm_mem_towerKernelIdeal p a f (m + 1) (by omega)
    have hN_in_I : towerNorm p (m + 1) ∈ I := Ideal.subset_span (by simp)
    obtain ⟨q₁, hq₁⟩ := hdvd_u (m + 1) (by omega)
    have hdiff2 : towerNorm p (m + 1) ∣
        towerCyclo p (m + 1) * (u.val * towerRecurrenceU p a f m) -
          towerCyclo p (m + 1) * D m := by
      rcases m with _ | k
      · rw [towerNorm_one]
        exact ⟨u.val * towerRecurrenceU p a f 0 - D 0, by ring⟩
      · rw [towerNorm_succ, mul_comm (towerNorm p (k + 1)), ← mul_sub]
        exact mul_dvd_mul_left _ (hdvd_u (k + 1) (by omega))
    obtain ⟨q₂, hq₂⟩ := hdiff2
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hN_in_J
      · have hU_in_J : towerRecurrenceU p a f (m + 1) ∈ J := Ideal.subset_span (by simp)
        have hrew : D (m + 1) =
            u.val * towerRecurrenceU p a f (m + 1) - towerNorm p (m + 1) * q₁ := by
          calc D (m + 1)
              = u.val * towerRecurrenceU p a f (m + 1) -
                  (u.val * towerRecurrenceU p a f (m + 1) - D (m + 1)) := by ring
            _ = u.val * towerRecurrenceU p a f (m + 1) - towerNorm p (m + 1) * q₁ := by rw [hq₁]
        rw [hrew]
        exact J.sub_mem (J.mul_mem_left _ hU_in_J) (J.mul_mem_right _ hN_in_J)
      · have hF_in_J : towerCyclo p (m + 1) * towerRecurrenceU p a f m ∈ J :=
          Ideal.subset_span (by simp)
        have hrew : towerCyclo p (m + 1) * D m =
            u.val * (towerCyclo p (m + 1) * towerRecurrenceU p a f m) -
              towerNorm p (m + 1) * q₂ := by
          calc towerCyclo p (m + 1) * D m
              = u.val * (towerCyclo p (m + 1) * towerRecurrenceU p a f m) -
                  (towerCyclo p (m + 1) * (u.val * towerRecurrenceU p a f m) -
                    towerCyclo p (m + 1) * D m) := by ring
            _ = u.val * (towerCyclo p (m + 1) * towerRecurrenceU p a f m) -
                  towerNorm p (m + 1) * q₂ := by rw [hq₂]
        rw [hrew]
        exact J.sub_mem (J.mul_mem_left _ hF_in_J) (J.mul_mem_right _ hN_in_J)
    · refine Ideal.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · have hD_in_I : D (m + 1) ∈ I := Ideal.subset_span (by simp)
        have hrew : towerRecurrenceU p a f (m + 1) =
            (↑u⁻¹ : PowerSeries ℤ_[p]) * (D (m + 1) + towerNorm p (m + 1) * q₁) := by
          have h1 : D (m + 1) + towerNorm p (m + 1) * q₁ =
              u.val * towerRecurrenceU p a f (m + 1) := by
            rw [← hq₁]; ring
          rw [h1, ← mul_assoc, Units.inv_mul, one_mul]
        rw [hrew]
        exact I.mul_mem_left _ (I.add_mem hD_in_I (I.mul_mem_right _ hN_in_I))
      · have hFD_in_I : towerCyclo p (m + 1) * D m ∈ I := Ideal.subset_span (by simp)
        have hrew : towerCyclo p (m + 1) * towerRecurrenceU p a f m =
            (↑u⁻¹ : PowerSeries ℤ_[p]) *
              (towerCyclo p (m + 1) * D m + towerNorm p (m + 1) * q₂) := by
          have h1 : towerCyclo p (m + 1) * D m + towerNorm p (m + 1) * q₂ =
              u.val * (towerCyclo p (m + 1) * towerRecurrenceU p a f m) := by
            rw [← hq₂]; ring
          rw [h1, ← mul_assoc, Units.inv_mul, one_mul]
        rw [hrew]
        exact I.mul_mem_left _ (I.add_mem hFD_in_I (I.mul_mem_right _ hN_in_I))

end CyclotomicLayerRingsAndQueueLifting

section ExplicitRelaxedControlTower

/-- Frobenius trace $a_p(W) = p + 1 - (\#\widetilde{W}_{\mathrm{aff}}(\mathbb{F}_p) + 1)$ of an
integral Weierstrass equation $(a_1, a_2, a_3, a_4, a_6) \in \mathbb{Z}^5$ modulo $p$. -/
def integralWeierstrassTraceModP (a₁ a₂ a₃ a₄ a₆ : ℤ) (p : ℕ) [NeZero p] : ℤ :=
  let affPts : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun P =>
      P.2 ^ 2 + (a₁ : ZMod p) * P.1 * P.2 + (a₃ : ZMod p) * P.2 =
        P.1 ^ 3 + (a₂ : ZMod p) * P.1 ^ 2 + (a₄ : ZMod p) * P.1 + (a₆ : ZMod p)
  (p : ℤ) + 1 - ((affPts.card : ℤ) + 1)

/-- Explicit, transparent hypothesis interface packaging Pollack's relaxed Poitou–Tate control
exact sequence (`Pollack, J. Number Theory 110 (2005), Thm. 2.1(2)–(6)`) and Sprung's $3$-term
local formal-group norm recurrence (`Sprung, J. Number Theory 132 (2012), Thm. 2.2`) over the
**concrete** cyclotomic quotient rings `CyclotomicLayerRing p n` for an elliptic curve
$W / \mathbb{Q}$ at an odd good supersingular prime $p$:
- Connects directly to $W$: integral model $(a_1, a_2, a_3, a_4, a_6)$ with good reduction
  ($v_p(\Delta(W)) = 0$), Frobenius trace $a_p = p + 1 - \#\widetilde{W}(\mathbb{F}_p)$ divisible
  by $p$, and $r = m + 1$ $\mathbb{Z}$-linearly independent rational base points in $W(\mathbb{Q})$;
- Takes the genuine `CyclotomicLayerRing p n`-modules `SelmerDual n` and Pollack's relaxed control
  surjections `controlProj n : RelaxedDual →ₗ[ℤ_[p]⟦X⟧] SelmerDual n` with exact kernel
  $\omega_n H + \langle d_n, F_n d_{n-1} \rangle$, **without** assuming `localCoordF` or
  `splitPresentation` (both are derived as theorems below!). -/
structure RelaxedCyclotomicControlTower
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime] where
  odd_prime : p ≠ 2
  c₁ : ℤ
  c₂ : ℤ
  c₃ : ℤ
  c₄ : ℤ
  c₆ : ℤ
  curve_eq : W = ⟨c₁, c₂, c₃, c₄, c₆⟩
  good_reduction : padicValRat p W.Δ = 0
  supersingular : (p : ℤ) ∣ integralWeierstrassTraceModP c₁ c₂ c₃ c₄ c₆ p
  baseRankMinusOne : ℕ
  basePoints : Fin (baseRankMinusOne + 1) → W.toAffine.Point
  basePoints_independent : LinearIndependent ℤ basePoints
  /-- Relaxed dual Iwasawa module $H = \operatorname{Sel}_{\mathrm{rel}}(W / K_\infty)^\vee$ over
  $R = \mathbb{Z}_p\llbracket X \rrbracket$ with free rank-$1$ augmentation multiple
  $X \cdot H = R \cdot (X \cdot e)$. -/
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
    LinearMap.ker (LinearMap.lsmul (PowerSeries ℤ_[p]) RelaxedDual PowerSeries.X) ≃ₗ[PowerSeries ℤ_[p]]
      (Fin baseRankMinusOne → (PowerSeries ℤ_[p] ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])}))
  /-- Pontryagin dual $p^\infty$-Selmer module $X_n = \operatorname{Sel}_{p^\infty}(W / K_n)^\vee$
  over the concrete cyclotomic quotient ring `CyclotomicLayerRing p n`. -/
  SelmerDual : ℕ → Type
  addCommGroupSelmer : ∀ n, AddCommGroup (SelmerDual n)
  moduleSelmer : ∀ n,
    letI := addCommGroupSelmer n
    Module (CyclotomicLayerRing p n) (SelmerDual n)
  /-- Pollack's relaxed Poitou–Tate control surjection $H \twoheadrightarrow X_n$ ($n \ge 0$). -/
  controlProj : ∀ n : ℕ,
    letI := addCommGroupRelaxed
    letI := moduleRelaxed
    letI := addCommGroupSelmer n
    letI := moduleSelmer n
    letI : Module (PowerSeries ℤ_[p]) (SelmerDual n) :=
      Module.compHom (SelmerDual n) (cyclotomicLayerProj p n)
    RelaxedDual →ₗ[PowerSeries ℤ_[p]] SelmerDual n
  controlProj_surjective : ∀ n : ℕ, Function.Surjective (controlProj n)
  /-- Lifts $d_n \in H$ of Sprung's local formal-group norm generators under $M_n \to H / \omega_n H$. -/
  localGen : ℕ → RelaxedDual
  /-- Level-$0$ exactness ($M_0$ generated by rational points and $\Sha(W/\mathbb{Q})[p^\infty] = 0$,
  so $\operatorname{loc}_0^\vee = 0$ and $X_0 \simeq H / X H$). -/
  ker_controlProj_zero :
    letI := addCommGroupRelaxed
    letI := moduleRelaxed
    letI := addCommGroupSelmer 0
    letI := moduleSelmer 0
    letI : Module (PowerSeries ℤ_[p]) (SelmerDual 0) :=
      Module.compHom (SelmerDual 0) (cyclotomicLayerProj p 0)
    LinearMap.ker (controlProj 0) =
      LinearMap.range (LinearMap.lsmul (PowerSeries ℤ_[p]) RelaxedDual PowerSeries.X)
  /-- Level-$n$ ($n \ge 1$) Pollack relaxed Poitou–Tate exactness
  $M_n \to H / \omega_n H \to X_n \to 0$. -/
  ker_controlProj_pos : ∀ n : ℕ, 1 ≤ n →
    letI := addCommGroupRelaxed
    letI := moduleRelaxed
    letI := addCommGroupSelmer n
    letI := moduleSelmer n
    letI : Module (PowerSeries ℤ_[p]) (SelmerDual n) :=
      Module.compHom (SelmerDual n) (cyclotomicLayerProj p n)
    LinearMap.ker (controlProj n) =
      LinearMap.range (LinearMap.lsmul (PowerSeries ℤ_[p]) RelaxedDual (towerOmega p n)) ⊔
        Submodule.span (PowerSeries ℤ_[p])
          {localGen n, towerCyclo p n • localGen (n - 1)}
  /-- Compatibility with the zero local map at level $0$: $\operatorname{im}(M_n) \subseteq X \cdot H$. -/
  localGen_mem_aug :
    letI := addCommGroupRelaxed
    letI := moduleRelaxed
    ∀ n : ℕ, ∃ y : RelaxedDual, localGen n = (PowerSeries.X : PowerSeries ℤ_[p]) • y
  /-- No new Selmer corank at layer $1$ ($S_1 = S_0$): $d_1$ generates $X H / F_1(X H)$. -/
  layerOne_unit :
    letI := addCommGroupRelaxed
    letI := moduleRelaxed
    ∃ u₁ : (PowerSeries ℤ_[p])ˣ,
      localGen 1 - u₁.val • ((PowerSeries.X : PowerSeries ℤ_[p]) • relaxedGen) ∈
        LinearMap.range (LinearMap.lsmul (PowerSeries ℤ_[p]) RelaxedDual (towerOmega p 1))
  /-- Sprung's $3$-term local formal-group recurrence modulo $\omega_n H$ ($n \ge 1$). -/
  sprung_recurrence :
    letI := addCommGroupRelaxed
    letI := moduleRelaxed
    ∀ n : ℕ, 1 ≤ n →
      localGen (n + 1) -
        (PowerSeries.C ((integralWeierstrassTraceModP c₁ c₂ c₃ c₄ c₆ p : ℤ) : ℤ_[p]) • localGen n -
          towerCyclo p n • localGen (n - 1)) ∈
        LinearMap.range (LinearMap.lsmul (PowerSeries ℤ_[p]) RelaxedDual (towerOmega p n))

attribute [instance] RelaxedCyclotomicControlTower.addCommGroupRelaxed
attribute [instance] RelaxedCyclotomicControlTower.moduleRelaxed
attribute [instance] RelaxedCyclotomicControlTower.addCommGroupSelmer
attribute [instance] RelaxedCyclotomicControlTower.moduleSelmer

/-- Frobenius trace $a_p(W) \in \mathbb{Z}$ attached to `D`. -/
def RelaxedCyclotomicControlTower.traceAp
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) : ℤ :=
  integralWeierstrassTraceModP D.c₁ D.c₂ D.c₃ D.c₄ D.c₆ p

/-- Canonical Nakayama decomposition
$R \times (\operatorname{Fin} m \to R \mathbin{\!/\!} (X)) \simeq_R H$ of `D.RelaxedDual`. -/
def RelaxedCyclotomicControlTower.relaxedSplitting
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) :
    (PowerSeries ℤ_[p] ×
      (Fin D.baseRankMinusOne →
        (PowerSeries ℤ_[p] ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])}))) ≃ₗ[PowerSeries ℤ_[p]]
      D.RelaxedDual :=
  (LinearEquiv.prodCongr (LinearEquiv.refl (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]))
    D.relaxedTorsionEquiv.symm).trans
    (nakayamaRelaxedSplitting PowerSeries.X D.relaxedGen D.relaxedNakayamaGen D.relaxedNakayamaFree)

/-- Coordinate sequence $D_n \in \mathbb{Z}_p\llbracket X \rrbracket$ of `D.localGen n` in the
free rank-$1$ submodule $X \cdot H = R \cdot (X \cdot e)$: `D.localGen n = D_n • (X • e)`. -/
def RelaxedCyclotomicControlTower.localCoordSeq
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) : PowerSeries ℤ_[p] :=
  Classical.choose (D.relaxedNakayamaGen (Classical.choose (D.localGen_mem_aug n)))

lemma RelaxedCyclotomicControlTower.localGen_eq_localCoordSeq
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) :
    D.localGen n =
      D.localCoordSeq n • ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen) := by
  unfold RelaxedCyclotomicControlTower.localCoordSeq
  set y := Classical.choose (D.localGen_mem_aug n)
  have hy : D.localGen n = (PowerSeries.X : PowerSeries ℤ_[p]) • y :=
    Classical.choose_spec (D.localGen_mem_aug n)
  have ha := Classical.choose_spec (D.relaxedNakayamaGen y)
  exact hy.trans ha

lemma RelaxedCyclotomicControlTower.exists_extractedCoordF
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) :
    ∃ (f : PowerSeries ℤ_[p]) (u : (PowerSeries ℤ_[p])ˣ),
      (∀ n : ℕ, 1 ≤ n →
        towerNorm p n ∣
          u.val * towerRecurrenceU p (D.traceAp : ℤ_[p]) f n - D.localCoordSeq n) ∧
      (∀ n : ℕ, 1 ≤ n →
        Ideal.span {towerNorm p n, D.localCoordSeq n, towerCyclo p n * D.localCoordSeq (n - 1)} =
          towerKernelIdeal p (D.traceAp : ℤ_[p]) f n) := by
  apply exists_localCoordF_of_recurrence p (D.traceAp : ℤ_[p]) D.localCoordSeq
  · obtain ⟨u₁, z, hz⟩ := D.layerOne_unit
    obtain ⟨b, hb⟩ := D.relaxedNakayamaGen z
    have h1 : (towerOmega p 1) • z =
        (towerNorm p 1 * b) • ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen) := by
      calc (towerOmega p 1) • z
          = (towerNorm p 1 * PowerSeries.X) • z := by rw [towerOmega, mul_comm]
        _ = towerNorm p 1 • ((PowerSeries.X : PowerSeries ℤ_[p]) • z) := by rw [mul_smul]
        _ = towerNorm p 1 • (b • ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen)) := by rw [hb]
        _ = (towerNorm p 1 * b) • ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen) := by
            rw [← mul_smul]
    change (towerOmega p 1) • z = _ at hz
    rw [D.localGen_eq_localCoordSeq 1, h1, ← sub_smul] at hz
    have hsub : D.localCoordSeq 1 - u₁.val - towerNorm p 1 * b = 0 := by
      apply D.relaxedNakayamaFree
      rw [sub_smul, hz, sub_self]
    have hdvd : towerCyclo p 1 ∣ D.localCoordSeq 1 - u₁.val := by
      refine ⟨b, ?_⟩
      rw [← towerNorm_one]
      exact sub_eq_zero.mp hsub
    have hmk : Ideal.Quotient.mk (Ideal.span {towerCyclo p 1}) (D.localCoordSeq 1) =
        Ideal.Quotient.mk (Ideal.span {towerCyclo p 1}) u₁.val := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hdvd
    rw [hmk]
    exact u₁.isUnit.map _
  · intro n hn
    obtain ⟨z, hz⟩ := D.sprung_recurrence n hn
    obtain ⟨b, hb⟩ := D.relaxedNakayamaGen z
    have h1 : (towerOmega p n) • z =
        (towerNorm p n * b) • ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen) := by
      calc (towerOmega p n) • z
          = (towerNorm p n * PowerSeries.X) • z := by rw [towerOmega, mul_comm]
        _ = towerNorm p n • ((PowerSeries.X : PowerSeries ℤ_[p]) • z) := by rw [mul_smul]
        _ = towerNorm p n • (b • ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen)) := by rw [hb]
        _ = (towerNorm p n * b) • ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen) := by
            rw [← mul_smul]
    change (towerOmega p n) • z =
      D.localGen (n + 1) -
        (PowerSeries.C (D.traceAp : ℤ_[p]) • D.localGen n -
          towerCyclo p n • D.localGen (n - 1)) at hz
    rw [D.localGen_eq_localCoordSeq (n + 1), D.localGen_eq_localCoordSeq n,
      D.localGen_eq_localCoordSeq (n - 1), h1] at hz
    have hsmul1 : PowerSeries.C (D.traceAp : ℤ_[p]) •
        (D.localCoordSeq n • ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen)) =
        (PowerSeries.C (D.traceAp : ℤ_[p]) * D.localCoordSeq n) •
          ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen) :=
      (mul_smul _ _ _).symm
    have hsmul2 : towerCyclo p n •
        (D.localCoordSeq (n - 1) • ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen)) =
        (towerCyclo p n * D.localCoordSeq (n - 1)) •
          ((PowerSeries.X : PowerSeries ℤ_[p]) • D.relaxedGen) :=
      (mul_smul _ _ _).symm
    rw [hsmul1, hsmul2, ← sub_smul, ← sub_smul] at hz
    have hsub : (D.localCoordSeq (n + 1) -
        (PowerSeries.C (D.traceAp : ℤ_[p]) * D.localCoordSeq n -
          towerCyclo p n * D.localCoordSeq (n - 1))) - towerNorm p n * b = 0 := by
      apply D.relaxedNakayamaFree
      rw [sub_smul, hz, sub_self]
    exact ⟨b, sub_eq_zero.mp hsub⟩

/-- The canonical algebraic local coordinate $f \in \mathbb{Z}_p\llbracket X \rrbracket$ extracted
from `D` by Nakayama freeness $X \cdot H \simeq \mathbb{Z}_p\llbracket X \rrbracket$ and compactness
queue-lifting (**not** assumed to be a unit!). -/
def RelaxedCyclotomicControlTower.extractedCoordF
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) : PowerSeries ℤ_[p] :=
  Classical.choose D.exists_extractedCoordF

lemma RelaxedCyclotomicControlTower.extractedCoordF_ideal_eq
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) (hn : 1 ≤ n) :
    Ideal.span {towerNorm p n, D.localCoordSeq n, towerCyclo p n * D.localCoordSeq (n - 1)} =
      towerKernelIdeal p (D.traceAp : ℤ_[p]) D.extractedCoordF n :=
  (Classical.choose_spec (Classical.choose_spec D.exists_extractedCoordF)).2 n hn

/-- Ring homomorphism $R_n \to+* R \mathbin{\!/\!} (X)$ factoring through $(X N_n) \subseteq (X)$. -/
def layerToAugQuot (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CyclotomicLayerRing p n →+*
      (PowerSeries ℤ_[p] ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])}) :=
  Ideal.Quotient.factor (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_span_singleton.mpr ⟨towerNorm p n, rfl⟩)))

/-- The derived $(1 + m) \times (2 + m)$ presentation matrix of $X_n$ over $R_n$. -/
def RelaxedCyclotomicControlTower.selmerRelMatrix
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) :
    Matrix (Fin (1 + D.baseRankMinusOne)) (Fin (2 + D.baseRankMinusOne))
      (CyclotomicLayerRing p n) :=
  posRankSelmerMatrix D.baseRankMinusOne
    (cyclotomicLayerProj p n PowerSeries.X)
    (cyclotomicLayerProj p n
      (towerRecurrenceU p (D.traceAp : ℤ_[p]) D.extractedCoordF n))
    (cyclotomicLayerProj p n
      (towerCyclo p n * towerRecurrenceU p (D.traceAp : ℤ_[p]) D.extractedCoordF (n - 1)))

/-- **Theorem (Derived Split Presentation of $X_n = \operatorname{Sel}_{p^\infty}(W / K_n)^\vee$)**:
From Pollack's relaxed control sequence $M_n \to H / \omega_n H \to X_n \to 0$ over the concrete
cyclotomic quotient ring $R_n = \mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} (X \cdot N_n)$,
we **derive** (with zero assumed split-presentation hypothesis!) the exact $R_n$-linear isomorphism
$$
\bigl(\operatorname{Fin} (1 + m) \to R_n\bigr) \mathbin{\!/\!}
  \operatorname{im}\bigl(\operatorname{posRankSelmerMatrix} m\, t_n\, u_{1,n}\, u_{2,n}\bigr)
\;\simeq_{R_n}\; X_n.
$$ -/
def RelaxedCyclotomicControlTower.derivedSplitPresentation
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) (hn : 1 ≤ n) :
    ((Fin (1 + D.baseRankMinusOne) → CyclotomicLayerRing p n) ⧸
      LinearMap.range (D.selmerRelMatrix n).mulVecLin) ≃ₗ[CyclotomicLayerRing p n]
      D.SelmerDual n := by
  let R := PowerSeries ℤ_[p]
  let Rn := CyclotomicLayerRing p n
  let πn := cyclotomicLayerProj p n
  let m := D.baseRankMinusOne
  let tn := πn PowerSeries.X
  let u1_raw := towerRecurrenceU p (D.traceAp : ℤ_[p]) D.extractedCoordF n
  let u2_raw := towerCyclo p n * towerRecurrenceU p (D.traceAp : ℤ_[p]) D.extractedCoordF (n - 1)
  let u1n := πn u1_raw
  let u2n := πn u2_raw
  letI : Module R (D.SelmerDual n) := Module.compHom (D.SelmerDual n) πn
  -- Build the R-linear map (Fin (1 + m) → R) →ₗ[R] D.SelmerDual n
  let augMk : R →ₗ[R] (R ⧸ Ideal.span {(PowerSeries.X : R)}) :=
    Ideal.Quotient.mkₐ R (Ideal.span {(PowerSeries.X : R)}) |>.toLinearMap
  let toSplit : (Fin (1 + m) → R) →ₗ[R]
      (R × (Fin m → (R ⧸ Ideal.span {(PowerSeries.X : R)}))) :=
    { toFun := fun v =>
        (v (finSumFinEquiv (Sum.inl 0)), fun i => augMk (v (finSumFinEquiv (Sum.inr i))))
      map_add' := fun v w => by
        apply Prod.ext
        · rfl
        · ext i
          change augMk (v (finSumFinEquiv (Sum.inr i)) + w (finSumFinEquiv (Sum.inr i))) =
            augMk (v (finSumFinEquiv (Sum.inr i))) + augMk (w (finSumFinEquiv (Sum.inr i)))
          exact map_add augMk _ _
      map_smul' := fun r v => by
        apply Prod.ext
        · rfl
        · ext i
          change augMk (r • v (finSumFinEquiv (Sum.inr i))) = _
          rw [map_smul]
          rfl }
  let rawMap : (Fin (1 + m) → R) →ₗ[R] D.SelmerDual n :=
    (D.controlProj n).comp (D.relaxedSplitting.toLinearMap.comp toSplit)
  -- Factor rawMap through (Fin (1 + m) → Rn) as an Rn-linear map Θn
  have hraw_kill : ∀ (j : Fin (1 + m)) (q : R),
      rawMap (Pi.single j (towerOmega p n * q)) = 0 := by
    intro j q
    change D.controlProj n (D.relaxedSplitting
      ((Pi.single j (towerOmega p n * q) : Fin (1 + m) → R) (finSumFinEquiv (Sum.inl 0)),
        fun i => augMk ((Pi.single j (towerOmega p n * q) : Fin (1 + m) → R)
          (finSumFinEquiv (Sum.inr i))))) = 0
    rcases hsum : finSumFinEquiv.symm j with x | i
    · fin_cases x
      have hj : j = finSumFinEquiv (Sum.inl 0) := by
        rw [← finSumFinEquiv.apply_symm_apply j, hsum]; rfl
      subst hj
      have hfn : (fun i : Fin m =>
          augMk ((Pi.single (finSumFinEquiv (Sum.inl 0)) (towerOmega p n * q) :
            Fin (1 + m) → R) (finSumFinEquiv (Sum.inr i)))) = 0 := by
        ext i
        have hne : finSumFinEquiv (Sum.inr i) ≠ finSumFinEquiv (Sum.inl (0 : Fin 1)) :=
          fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        rw [Pi.single_eq_of_ne hne, map_zero, Pi.zero_apply]
      rw [Pi.single_eq_same, hfn]
      have hmem : D.relaxedSplitting (towerOmega p n * q, 0) ∈ LinearMap.ker (D.controlProj n) := by
        rw [D.ker_controlProj_pos n hn]
        apply Submodule.mem_sup_left
        refine ⟨D.relaxedSplitting (q, 0), ?_⟩
        change towerOmega p n • D.relaxedSplitting (q, 0) = _
        rw [← D.relaxedSplitting.map_smul]
        congr 1
        apply Prod.ext
        · rfl
        · ext i; simp
      exact hmem
    · have hj : j = finSumFinEquiv (Sum.inr i) := by
        rw [← finSumFinEquiv.apply_symm_apply j, hsum]
      subst hj
      have hne0 : finSumFinEquiv (Sum.inl (0 : Fin 1)) ≠ finSumFinEquiv (Sum.inr i) :=
        fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
      have hfn : (fun i' : Fin m =>
          augMk ((Pi.single (finSumFinEquiv (Sum.inr i)) (towerOmega p n * q) :
            Fin (1 + m) → R) (finSumFinEquiv (Sum.inr i')))) = 0 := by
        ext i'
        by_cases hii : i' = i
        · subst hii
          rw [Pi.single_eq_same]
          change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : R)}) (towerOmega p n * q) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact ⟨towerNorm p n * q, by rw [towerOmega]; ring⟩
        · have hne' : finSumFinEquiv (Sum.inr i' : Fin 1 ⊕ Fin m) ≠
              finSumFinEquiv (Sum.inr i : Fin 1 ⊕ Fin m) :=
            fun h => hii (Sum.inr.inj (finSumFinEquiv.injective h))
          rw [Pi.single_eq_of_ne hne', map_zero, Pi.zero_apply]
      rw [Pi.single_eq_of_ne hne0, hfn]
      change D.controlProj n (D.relaxedSplitting (0, 0)) = 0
      rw [show ((0, 0) : R × (Fin m → (R ⧸ Ideal.span {(PowerSeries.X : R)}))) = 0 from rfl,
        map_zero, map_zero]
  let Θ_fun : (Fin (1 + m) → Rn) → D.SelmerDual n := fun w =>
    D.controlProj n (D.relaxedSplitting
      (Quotient.out (w (finSumFinEquiv (Sum.inl 0))),
        fun i => layerToAugQuot p n (w (finSumFinEquiv (Sum.inr i)))))
  have hΘ_mk : ∀ v : Fin (1 + m) → R, Θ_fun (fun j => πn (v j)) = rawMap v := by
    intro v
    change D.controlProj n (D.relaxedSplitting
      (Quotient.out (πn (v (finSumFinEquiv (Sum.inl 0)))),
        fun i => layerToAugQuot p n (πn (v (finSumFinEquiv (Sum.inr i)))))) =
      D.controlProj n (D.relaxedSplitting
        (v (finSumFinEquiv (Sum.inl 0)),
          fun i => augMk (v (finSumFinEquiv (Sum.inr i)))))
    set a_out := Quotient.out (πn (v (finSumFinEquiv (Sum.inl 0))))
    have ha_mk : πn a_out = πn (v (finSumFinEquiv (Sum.inl 0))) :=
      Ideal.Quotient.mk_out _
    have hdiff : a_out - v (finSumFinEquiv (Sum.inl 0)) ∈ CyclotomicLayerIdeal p n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      change πn a_out - πn (v (finSumFinEquiv (Sum.inl 0))) = 0
      rw [ha_mk, sub_self]
    rw [CyclotomicLayerIdeal, Ideal.mem_span_singleton] at hdiff
    obtain ⟨q, hq⟩ := hdiff
    have ha_out : a_out = v (finSumFinEquiv (Sum.inl 0)) + towerOmega p n * q :=
      eq_add_of_sub_eq' hq
    have hfn_eq : (fun i : Fin m => layerToAugQuot p n (πn (v (finSumFinEquiv (Sum.inr i))))) =
        (fun i : Fin m => augMk (v (finSumFinEquiv (Sum.inr i)))) := by
      ext i; rfl
    rw [hfn_eq, ha_out]
    have hsplit_add : (v (finSumFinEquiv (Sum.inl 0)) + towerOmega p n * q,
          fun i : Fin m => augMk (v (finSumFinEquiv (Sum.inr i)))) =
        (v (finSumFinEquiv (Sum.inl 0)),
          fun i : Fin m => augMk (v (finSumFinEquiv (Sum.inr i)))) +
        (towerOmega p n * q, 0) := by
      apply Prod.ext
      · rfl
      · ext i; simp
    rw [hsplit_add, map_add, map_add]
    have hkill0 : D.controlProj n (D.relaxedSplitting (towerOmega p n * q, 0)) = 0 := by
      have hk := hraw_kill (finSumFinEquiv (Sum.inl 0)) q
      change D.controlProj n (D.relaxedSplitting
        ((Pi.single (finSumFinEquiv (Sum.inl 0)) (towerOmega p n * q) : Fin (1 + m) → R)
          (finSumFinEquiv (Sum.inl 0)),
          fun i => augMk ((Pi.single (finSumFinEquiv (Sum.inl 0)) (towerOmega p n * q) :
            Fin (1 + m) → R) (finSumFinEquiv (Sum.inr i))))) = 0 at hk
      have hfn0 : (fun i : Fin m =>
          augMk ((Pi.single (finSumFinEquiv (Sum.inl 0)) (towerOmega p n * q) :
            Fin (1 + m) → R) (finSumFinEquiv (Sum.inr i)))) = 0 := by
        ext i
        have hne : finSumFinEquiv (Sum.inr i) ≠ finSumFinEquiv (Sum.inl (0 : Fin 1)) :=
          fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        rw [Pi.single_eq_of_ne hne, map_zero, Pi.zero_apply]
      rw [Pi.single_eq_same, hfn0] at hk
      exact hk
    rw [hkill0, add_zero]
  let Θ : (Fin (1 + m) → Rn) →ₗ[Rn] D.SelmerDual n :=
    { toFun := Θ_fun
      map_add' := fun w₁ w₂ => by
        have hw₁ : w₁ = fun j => πn (Quotient.out (w₁ j)) := by
          ext j; exact (Ideal.Quotient.mk_out (w₁ j)).symm
        have hw₂ : w₂ = fun j => πn (Quotient.out (w₂ j)) := by
          ext j; exact (Ideal.Quotient.mk_out (w₂ j)).symm
        calc Θ_fun (w₁ + w₂)
            = Θ_fun ((fun j => πn (Quotient.out (w₁ j))) +
                (fun j => πn (Quotient.out (w₂ j)))) := by rw [← hw₁, ← hw₂]
          _ = Θ_fun (fun j => πn (Quotient.out (w₁ j) + Quotient.out (w₂ j))) := by
                have hfn : ((fun j => πn (Quotient.out (w₁ j))) +
                    (fun j => πn (Quotient.out (w₂ j)))) =
                    (fun j => πn (Quotient.out (w₁ j) + Quotient.out (w₂ j))) := by
                  ext j; exact (map_add πn _ _).symm
                rw [hfn]
          _ = rawMap (fun j => Quotient.out (w₁ j) + Quotient.out (w₂ j)) :=
                hΘ_mk (fun j => Quotient.out (w₁ j) + Quotient.out (w₂ j))
          _ = rawMap (fun j => Quotient.out (w₁ j)) +
                rawMap (fun j => Quotient.out (w₂ j)) := map_add rawMap _ _
          _ = Θ_fun w₁ + Θ_fun w₂ := by
                rw [← hΘ_mk (fun j => Quotient.out (w₁ j)),
                  ← hΘ_mk (fun j => Quotient.out (w₂ j)), ← hw₁, ← hw₂]
      map_smul' := fun c w => by
        let r := Quotient.out c
        have hr : πn r = c := Ideal.Quotient.mk_out c
        have hw : w = fun j => πn (Quotient.out (w j)) := by
          ext j; exact (Ideal.Quotient.mk_out (w j)).symm
        have hsmul_def : r • Θ_fun w = c • Θ_fun w := by
          change πn r • Θ_fun w = c • Θ_fun w
          rw [hr]
        calc Θ_fun (c • w)
            = Θ_fun (πn r • (fun j => πn (Quotient.out (w j)))) := by rw [hr, ← hw]
          _ = Θ_fun (fun j => πn (r * Quotient.out (w j))) := by
                have hfn : (πn r • (fun j => πn (Quotient.out (w j)))) =
                    (fun j => πn (r * Quotient.out (w j))) := by
                  ext j; exact (map_mul πn r _).symm
                rw [hfn]
          _ = rawMap (r • fun j => Quotient.out (w j)) :=
                hΘ_mk (r • fun j => Quotient.out (w j))
          _ = r • rawMap (fun j => Quotient.out (w j)) := rawMap.map_smul r _
          _ = r • Θ_fun w := by rw [← hΘ_mk (fun j => Quotient.out (w j)), ← hw]
          _ = (RingHom.id Rn) c • Θ_fun w := hsmul_def }
  -- Surjectivity of Θ
  have hΘ_surj : Function.Surjective Θ := by
    intro y
    obtain ⟨h, rfl⟩ := D.controlProj_surjective n y
    set p_pair := D.relaxedSplitting.symm h
    have hp_eq : D.relaxedSplitting p_pair = h := D.relaxedSplitting.apply_symm_apply h
    let v : Fin (1 + m) → R := fun j =>
      match finSumFinEquiv.symm j with
      | Sum.inl _ => p_pair.1
      | Sum.inr i => Quotient.out (p_pair.2 i)
    refine ⟨fun j => πn (v j), ?_⟩
    change Θ_fun (fun j => πn (v j)) = D.controlProj n h
    rw [hΘ_mk]
    change D.controlProj n (D.relaxedSplitting
      (v (finSumFinEquiv (Sum.inl 0)),
        fun i => augMk (v (finSumFinEquiv (Sum.inr i))))) = D.controlProj n h
    have hv0 : v (finSumFinEquiv (Sum.inl 0)) = p_pair.1 := by
      dsimp only [v]; rw [finSumFinEquiv.symm_apply_apply]
    have hvi : (fun i : Fin m => augMk (v (finSumFinEquiv (Sum.inr i)))) = p_pair.2 := by
      ext i
      dsimp only [v]
      rw [finSumFinEquiv.symm_apply_apply]
      exact Ideal.Quotient.mk_out (p_pair.2 i)
    rw [hv0, hvi, hp_eq]
  -- Exact kernel characterization: ker Θ = range (posRankSelmerMatrix m tn u1n u2n).mulVecLin
  have hΨ_X : ∀ a : R, D.relaxedSplitting (PowerSeries.X * a, 0) =
      a • ((PowerSeries.X : R) • D.relaxedGen) := by
    intro a
    change nakayamaRelaxedSplitting PowerSeries.X D.relaxedGen
        D.relaxedNakayamaGen D.relaxedNakayamaFree
        (PowerSeries.X * a, D.relaxedTorsionEquiv.symm 0) = _
    rw [map_zero]
    change (PowerSeries.X * a) • D.relaxedGen + (0 : D.RelaxedDual) = _
    rw [add_zero, mul_comm PowerSeries.X a, mul_smul]
  have hker_split : ∀ (a : R) (z : Fin m → (R ⧸ Ideal.span {(PowerSeries.X : R)})),
      D.relaxedSplitting (a, z) ∈ LinearMap.ker (D.controlProj n) ↔
        a ∈ Ideal.span {PowerSeries.X * u1_raw, PowerSeries.X * u2_raw} ∧ z = 0 := by
    intro a z
    rw [D.ker_controlProj_pos n hn]
    have hideal := D.extractedCoordF_ideal_eq n hn
    rcases n with _ | k
    · omega
    · change Ideal.span {towerNorm p (k + 1), D.localCoordSeq (k + 1),
        towerCyclo p (k + 1) * D.localCoordSeq k} =
        Ideal.span {u1_raw, u2_raw} at hideal
      constructor
      · intro hmem
        rw [Submodule.mem_sup] at hmem
        obtain ⟨y₁, hy₁, y₂, hy₂, hy_sum⟩ := hmem
        obtain ⟨h₀, rfl⟩ := hy₁
        set p₀ := D.relaxedSplitting.symm h₀
        have hp₀ : h₀ = D.relaxedSplitting p₀ := (D.relaxedSplitting.apply_symm_apply h₀).symm
        have hy₁_coord : D.relaxedSplitting.symm ((towerOmega p (k + 1)) • h₀) =
            (PowerSeries.X * (towerNorm p (k + 1) * p₀.1), 0) := by
          rw [hp₀, ← D.relaxedSplitting.map_smul, D.relaxedSplitting.symm_apply_apply]
          apply Prod.ext
          · change towerOmega p (k + 1) * p₀.1 = _
            rw [towerOmega]; ring
          · ext i
            change (towerOmega p (k + 1) • p₀.2) i = 0
            rw [Pi.smul_apply, towerOmega, mul_smul]
            obtain ⟨rep, hrep⟩ := Ideal.Quotient.mk_surjective (towerNorm p (k + 1) • p₀.2 i)
            rw [← hrep]
            change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : R)}) (PowerSeries.X * rep) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
            exact ⟨rep, rfl⟩
        rw [Submodule.mem_span_pair] at hy₂
        obtain ⟨c₁, c₂, rfl⟩ := hy₂
        have hlg1 : D.localGen (k + 1) =
            D.relaxedSplitting (PowerSeries.X * D.localCoordSeq (k + 1), 0) := by
          rw [D.localGen_eq_localCoordSeq (k + 1), hΨ_X]
        have hlg2 : towerCyclo p (k + 1) • D.localGen (k + 1 - 1) =
            D.relaxedSplitting (PowerSeries.X * (towerCyclo p (k + 1) * D.localCoordSeq k), 0) := by
          change towerCyclo p (k + 1) • D.localGen k = _
          rw [D.localGen_eq_localCoordSeq k, ← mul_smul, hΨ_X]
        have hy₂_coord : D.relaxedSplitting.symm
            (c₁ • D.localGen (k + 1) + c₂ • (towerCyclo p (k + 1) • D.localGen (k + 1 - 1))) =
            (PowerSeries.X * (c₁ * D.localCoordSeq (k + 1) +
              c₂ * (towerCyclo p (k + 1) * D.localCoordSeq k)), 0) := by
          rw [hlg1, hlg2, ← D.relaxedSplitting.map_smul, ← D.relaxedSplitting.map_smul,
            ← D.relaxedSplitting.map_add, D.relaxedSplitting.symm_apply_apply]
          apply Prod.ext
          · change c₁ * (PowerSeries.X * D.localCoordSeq (k + 1)) +
              c₂ * (PowerSeries.X * (towerCyclo p (k + 1) * D.localCoordSeq k)) = _
            ring
          · ext i; simp
        change towerOmega p (k + 1) • h₀ +
          (c₁ • D.localGen (k + 1) + c₂ • (towerCyclo p (k + 1) • D.localGen (k + 1 - 1))) =
          D.relaxedSplitting (a, z) at hy_sum
        have htot := congrArg D.relaxedSplitting.symm hy_sum
        rw [map_add, hy₁_coord, hy₂_coord, D.relaxedSplitting.symm_apply_apply] at htot
        have ha_eq : a = PowerSeries.X * (towerNorm p (k + 1) * p₀.1 +
            (c₁ * D.localCoordSeq (k + 1) + c₂ * (towerCyclo p (k + 1) * D.localCoordSeq k))) := by
          have h1 := congrArg Prod.fst htot.symm
          dsimp at h1
          rw [h1]; ring
        have hz_eq : z = 0 := by
          have h2 := congrArg Prod.snd htot.symm
          simpa using h2
        refine ⟨?_, hz_eq⟩
        have hin : towerNorm p (k + 1) * p₀.1 +
            (c₁ * D.localCoordSeq (k + 1) + c₂ * (towerCyclo p (k + 1) * D.localCoordSeq k)) ∈
            Ideal.span {u1_raw, u2_raw} := by
          rw [← hideal]
          refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))) ?_
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        rw [Ideal.mem_span_pair] at hin ⊢
        obtain ⟨b₁, b₂, hb⟩ := hin
        refine ⟨b₁, b₂, ?_⟩
        rw [ha_eq, ← hb]; ring
      · rintro ⟨ha_mem, rfl⟩
        rw [Ideal.mem_span_pair] at ha_mem
        obtain ⟨b₁, b₂, rfl⟩ := ha_mem
        have hb_in : b₁ * u1_raw + b₂ * u2_raw ∈
            Ideal.span {towerNorm p (k + 1), D.localCoordSeq (k + 1),
              towerCyclo p (k + 1) * D.localCoordSeq k} := by
          rw [hideal, Ideal.mem_span_pair]
          exact ⟨b₁, b₂, rfl⟩
        rw [Ideal.mem_span_insert] at hb_in
        obtain ⟨q₀, r₀, hr₀_mem, hdecomp⟩ := hb_in
        rw [Ideal.mem_span_pair] at hr₀_mem
        obtain ⟨c₁, c₂, rfl⟩ := hr₀_mem
        have ha_rew : b₁ * (PowerSeries.X * u1_raw) + b₂ * (PowerSeries.X * u2_raw) =
            towerOmega p (k + 1) * q₀ +
              c₁ * (PowerSeries.X * D.localCoordSeq (k + 1)) +
              c₂ * (PowerSeries.X * (towerCyclo p (k + 1) * D.localCoordSeq k)) := by
          calc b₁ * (PowerSeries.X * u1_raw) + b₂ * (PowerSeries.X * u2_raw)
              = PowerSeries.X * (b₁ * u1_raw + b₂ * u2_raw) := by ring
            _ = PowerSeries.X * (q₀ * towerNorm p (k + 1) +
                  (c₁ * D.localCoordSeq (k + 1) +
                    c₂ * (towerCyclo p (k + 1) * D.localCoordSeq k))) := by rw [hdecomp]
            _ = _ := by rw [towerOmega]; ring
        rw [ha_rew]
        have hsplit3 : (towerOmega p (k + 1) * q₀ +
              c₁ * (PowerSeries.X * D.localCoordSeq (k + 1)) +
              c₂ * (PowerSeries.X * (towerCyclo p (k + 1) * D.localCoordSeq k)),
            (0 : Fin m → (R ⧸ Ideal.span {(PowerSeries.X : R)}))) =
            towerOmega p (k + 1) • (q₀, 0) +
              (c₁ • (PowerSeries.X * D.localCoordSeq (k + 1), 0) +
                c₂ • (PowerSeries.X * (towerCyclo p (k + 1) * D.localCoordSeq k), 0)) := by
          apply Prod.ext
          · change _ = towerOmega p (k + 1) * q₀ +
              (c₁ * (PowerSeries.X * D.localCoordSeq (k + 1)) +
                c₂ * (PowerSeries.X * (towerCyclo p (k + 1) * D.localCoordSeq k)))
            ring
          · ext i; simp
        rw [hsplit3, map_add, map_smul, map_add, map_smul, map_smul,
          hΨ_X (D.localCoordSeq (k + 1)),
          hΨ_X (towerCyclo p (k + 1) * D.localCoordSeq k),
          ← D.localGen_eq_localCoordSeq (k + 1),
          mul_smul (towerCyclo p (k + 1)), ← D.localGen_eq_localCoordSeq k]
        refine Submodule.add_mem_sup ?_ ?_
        · exact ⟨D.relaxedSplitting (q₀, 0), rfl⟩
        · exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hker_eq : LinearMap.ker Θ =
      LinearMap.range (D.selmerRelMatrix n).mulVecLin := by
    change LinearMap.ker Θ =
      LinearMap.range (posRankSelmerMatrix m tn u1n u2n).mulVecLin
    ext w
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    change D.controlProj n (D.relaxedSplitting
      (Quotient.out (w (finSumFinEquiv (Sum.inl 0))),
        fun i => layerToAugQuot p n (w (finSumFinEquiv (Sum.inr i))))) = 0 ↔ _
    rw [← LinearMap.mem_ker, hker_split]
    constructor
    · rintro ⟨ha_mem, hz_zero⟩
      rw [Ideal.mem_span_pair] at ha_mem
      obtain ⟨b₁, b₂, hb⟩ := ha_mem
      have hi_div : ∀ i : Fin m, ∃ ci : Rn, w (finSumFinEquiv (Sum.inr i)) = tn * ci := by
        intro i
        have hi0 : layerToAugQuot p n (w (finSumFinEquiv (Sum.inr i))) = 0 :=
          congrFun hz_zero i
        obtain ⟨ri, hri⟩ := Ideal.Quotient.mk_surjective (w (finSumFinEquiv (Sum.inr i)))
        rw [← hri] at hi0 ⊢
        change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : R)}) ri = 0 at hi0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hi0
        obtain ⟨qi, rfl⟩ := hi0
        exact ⟨πn qi, map_mul πn PowerSeries.X qi⟩
      choose c_tail hc_tail using hi_div
      let colVec : Fin (2 + m) → Rn := fun k =>
        match finSumFinEquiv.symm k with
        | Sum.inl idx => if idx.val = 0 then πn b₁ else πn b₂
        | Sum.inr i => c_tail i
      refine ⟨colVec, ?_⟩
      ext j
      change (∑ k, posRankSelmerMatrix m tn u1n u2n j k * colVec k) = w j
      dsimp only [posRankSelmerMatrix, Matrix.submatrix_apply]
      rw [← finSumFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
      rcases hsum : finSumFinEquiv.symm j with x | i
      · fin_cases x
        have hj : j = finSumFinEquiv (Sum.inl 0) := by
          rw [← finSumFinEquiv.apply_symm_apply j, hsum]; rfl
        subst hj
        simp only [Fin.zero_eta, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [colVec]
        simp only [Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
        have hw0 : w (finSumFinEquiv (Sum.inl 0)) =
            πn (Quotient.out (w (finSumFinEquiv (Sum.inl 0)))) :=
          (Ideal.Quotient.mk_out _).symm
        rw [hw0, ← hb]
        dsimp only [tn, u1n, u2n]
        simp only [map_add, map_mul]
        ring
      · have hj : j = finSumFinEquiv (Sum.inr i) := by
          rw [← finSumFinEquiv.apply_symm_apply j, hsum]
        subst hj
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        dsimp only [colVec]
        simp only [Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact (hc_tail i).symm
    · rintro ⟨colVec, rfl⟩
      have hrow0 : ((posRankSelmerMatrix m tn u1n u2n).mulVecLin colVec)
            (finSumFinEquiv (Sum.inl 0)) =
          (tn * u1n) * colVec (finSumFinEquiv (Sum.inl 0)) +
            (tn * u2n) * colVec (finSumFinEquiv (Sum.inl 1)) := by
        change (∑ k, posRankSelmerMatrix m tn u1n u2n (finSumFinEquiv (Sum.inl 0)) k * colVec k) = _
        dsimp only [posRankSelmerMatrix, Matrix.submatrix_apply]
        rw [← finSumFinEquiv.sum_comp, finSumFinEquiv.symm_apply_apply]
        simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
      have hrowi : ∀ i : Fin m,
          ((posRankSelmerMatrix m tn u1n u2n).mulVecLin colVec) (finSumFinEquiv (Sum.inr i)) =
            tn * colVec (finSumFinEquiv (Sum.inr i)) := by
        intro i
        change (∑ k, posRankSelmerMatrix m tn u1n u2n (finSumFinEquiv (Sum.inr i)) k * colVec k) = _
        dsimp only [posRankSelmerMatrix, Matrix.submatrix_apply]
        rw [← finSumFinEquiv.sum_comp, finSumFinEquiv.symm_apply_apply]
        simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      let b₁ : R := Quotient.out (colVec (finSumFinEquiv (Sum.inl 0)))
      let b₂ : R := Quotient.out (colVec (finSumFinEquiv (Sum.inl 1)))
      have hb₁ : πn b₁ = colVec (finSumFinEquiv (Sum.inl 0)) := Ideal.Quotient.mk_out _
      have hb₂ : πn b₂ = colVec (finSumFinEquiv (Sum.inl 1)) := Ideal.Quotient.mk_out _
      refine ⟨?_, ?_⟩
      · have hmk_eq : πn (Quotient.out
              (((posRankSelmerMatrix m tn u1n u2n).mulVecLin colVec)
                (finSumFinEquiv (Sum.inl 0)))) =
            πn (b₁ * (PowerSeries.X * u1_raw) + b₂ * (PowerSeries.X * u2_raw)) := by
          have hout0 : πn (Quotient.out
              (((posRankSelmerMatrix m tn u1n u2n).mulVecLin colVec)
                (finSumFinEquiv (Sum.inl 0)))) =
              ((posRankSelmerMatrix m tn u1n u2n).mulVecLin colVec)
                (finSumFinEquiv (Sum.inl 0)) := Ideal.Quotient.mk_out _
          rw [hout0, hrow0, ← hb₁, ← hb₂]
          dsimp only [tn, u1n, u2n]
          simp only [map_add, map_mul]
          ring
        have hdiff : Quotient.out
              (((posRankSelmerMatrix m tn u1n u2n).mulVecLin colVec)
                (finSumFinEquiv (Sum.inl 0))) -
            (b₁ * (PowerSeries.X * u1_raw) + b₂ * (PowerSeries.X * u2_raw)) ∈
            CyclotomicLayerIdeal p n := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
          change πn _ - πn _ = 0
          exact sub_eq_zero.mpr hmk_eq
        rw [Ideal.mem_span_singleton] at hdiff
        obtain ⟨q, hq⟩ := hdiff
        have hout_eq : Quotient.out
              (((posRankSelmerMatrix m tn u1n u2n).mulVecLin colVec)
                (finSumFinEquiv (Sum.inl 0))) =
            towerOmega p n * q +
              (b₁ * (PowerSeries.X * u1_raw) + b₂ * (PowerSeries.X * u2_raw)) := by
          linear_combination hq
        rw [hout_eq]
        refine Ideal.add_mem _ ?_ ?_
        · have hN : towerNorm p n ∈ towerKernelIdeal p (D.traceAp : ℤ_[p]) D.extractedCoordF n :=
            towerNorm_mem_towerKernelIdeal p (D.traceAp : ℤ_[p]) D.extractedCoordF n hn
          rcases n with _ | k
          · omega
          · change towerNorm p (k + 1) ∈ Ideal.span {u1_raw, u2_raw} at hN
            rw [Ideal.mem_span_pair] at hN ⊢
            obtain ⟨d₁, d₂, hd⟩ := hN
            refine ⟨d₁ * q, d₂ * q, ?_⟩
            calc d₁ * q * (PowerSeries.X * u1_raw) + d₂ * q * (PowerSeries.X * u2_raw)
                = PowerSeries.X * (d₁ * u1_raw + d₂ * u2_raw) * q := by ring
              _ = towerOmega p (k + 1) * q := by rw [hd, towerOmega]
        · rw [Ideal.mem_span_pair]
          exact ⟨b₁, b₂, rfl⟩
      · ext i
        rw [hrowi i]
        obtain ⟨ci, hci⟩ := Ideal.Quotient.mk_surjective (colVec (finSumFinEquiv (Sum.inr i)))
        rw [← hci]
        change layerToAugQuot p n (πn PowerSeries.X * Ideal.Quotient.mk _ ci) = 0
        change layerToAugQuot p n (πn (PowerSeries.X * ci)) = 0
        change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : R)}) (PowerSeries.X * ci) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨ci, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans (Θ.quotKerEquivOfSurjective hΘ_surj)

end ExplicitRelaxedControlTower

section SelmerCorankJumpDetection

/-! ## Section 3. Weierstrass–Eisenstein Decomposition and Exact $\mathbb{Q}_p$-Selmer Corank Jump Detection -/

/-- Shifted prime-power cyclotomic polynomial $\Phi_{p^{i+1}}(1 + X) \in \mathbb{Z}_p[X]$. -/
def towerCycloPoly (p : ℕ) [Fact p.Prime] (i : ℕ) : Polynomial ℤ_[p] :=
  ((Polynomial.cyclotomic (p ^ (i + 1)) ℤ).comp (Polynomial.X + 1)).map (Int.castRingHom ℤ_[p])

lemma towerCycloPoly_coe_powerSeries (p : ℕ) [Fact p.Prime] (i : ℕ) :
    ((towerCycloPoly p i : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) = towerCyclo p (i + 1) := by
  have hp : p.Prime := Fact.out
  let φ : Polynomial ℤ_[p] →+* PowerSeries ℤ_[p] := Polynomial.coeToPowerSeries.ringHom
  change φ (towerCycloPoly p i) =
    ∑ k ∈ Finset.range p, (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (k * p ^ i)
  unfold towerCycloPoly
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp, Polynomial.sum_comp, Polynomial.map_sum,
    map_sum φ]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (((((Polynomial.X : Polynomial ℤ) ^ p ^ i) ^ k).comp (Polynomial.X + 1)).map
      (Int.castRingHom ℤ_[p]) : PowerSeries ℤ_[p]) = _
  simp only [Polynomial.pow_comp, Polynomial.X_comp, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_X, Polynomial.coe_one, ← pow_mul, mul_comm (p ^ i) k,
    add_comm (PowerSeries.X : PowerSeries ℤ_[p]) 1]

lemma towerCycloPoly_monic (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (towerCycloPoly p i).Monic := by
  unfold towerCycloPoly
  refine ((Polynomial.cyclotomic.monic (p ^ (i + 1)) ℤ).comp
    (Polynomial.monic_X_add_C 1) ?_).map (Int.castRingHom ℤ_[p])
  rw [Polynomial.natDegree_X_add_C]
  exact one_ne_zero

lemma towerCycloPoly_natDegree (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (towerCycloPoly p i).natDegree = (p - 1) * p ^ i := by
  have hp : p.Prime := Fact.out
  have hX1 : (Polynomial.X + 1 : Polynomial ℤ).natDegree = 1 := by
    rw [show (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 by simp,
      Polynomial.natDegree_X_add_C]
  have hmonicZ : ((Polynomial.cyclotomic (p ^ (i + 1)) ℤ).comp (Polynomial.X + 1)).Monic := by
    refine (Polynomial.cyclotomic.monic (p ^ (i + 1)) ℤ).comp (Polynomial.monic_X_add_C 1) ?_
    rw [hX1]; exact one_ne_zero
  unfold towerCycloPoly
  rw [hmonicZ.natDegree_map, Polynomial.natDegree_comp, Polynomial.natDegree_cyclotomic,
    hX1, mul_one, Nat.totient_prime_pow hp (Nat.succ_pos i), Nat.add_one_sub_one, mul_comm]

lemma towerCycloPoly_natDegree_pos (p : ℕ) [Fact p.Prime] (i : ℕ) :
    0 < (towerCycloPoly p i).natDegree := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  rw [towerCycloPoly_natDegree]
  exact Nat.mul_pos (by omega) (pow_pos hp.pos i)

lemma towerCycloPoly_isEisensteinAt (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (towerCycloPoly p i).IsEisensteinAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  have heisZ := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p i
  have hmax : IsLocalRing.maximalIdeal ℤ_[p] ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
  have hX1 : (Polynomial.X + 1 : Polynomial ℤ).natDegree = 1 := by
    rw [show (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 by simp,
      Polynomial.natDegree_X_add_C]
  refine (towerCycloPoly_monic p i).isEisensteinAt_of_mem_of_notMem hmax ?_ ?_
  · intro k hk
    have hmonicZ : ((Polynomial.cyclotomic (p ^ (i + 1)) ℤ).comp (Polynomial.X + 1)).Monic := by
      refine (Polynomial.cyclotomic.monic (p ^ (i + 1)) ℤ).comp (Polynomial.monic_X_add_C 1) ?_
      rw [hX1]; exact one_ne_zero
    have hkZ : k < ((Polynomial.cyclotomic (p ^ (i + 1)) ℤ).comp (Polynomial.X + 1)).natDegree := by
      rwa [← hmonicZ.natDegree_map (Int.castRingHom ℤ_[p])]
    have hmemZ : ((Polynomial.cyclotomic (p ^ (i + 1)) ℤ).comp (Polynomial.X + 1)).coeff k ∈
        Ideal.span {(p : ℤ)} := heisZ.mem hkZ
    rw [Ideal.mem_span_singleton] at hmemZ
    obtain ⟨m, hm⟩ := hmemZ
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    refine ⟨(m : ℤ_[p]), ?_⟩
    unfold towerCycloPoly
    rw [Polynomial.coeff_map, hm]
    simp
  · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hc0 : (towerCycloPoly p i).coeff 0 = (p : ℤ_[p]) := by
      have h0 := congrArg PowerSeries.constantCoeff (towerCycloPoly_coe_powerSeries p i)
      rw [Polynomial.constantCoeff_coe] at h0
      rw [h0]
      change PowerSeries.constantCoeff
        (∑ k ∈ Finset.range p, (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (k * p ^ i)) = _
      simp
    rw [hc0]
    intro ⟨q, hq⟩
    have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1 : (p : ℤ_[p]) * ((p : ℤ_[p]) * q - 1) = 0 := by
      calc (p : ℤ_[p]) * ((p : ℤ_[p]) * q - 1)
          = (p : ℤ_[p]) ^ 2 * q - (p : ℤ_[p]) := by ring
        _ = 0 := sub_eq_zero.mpr hq.symm
    have hunit : IsUnit (p : ℤ_[p]) :=
      IsUnit.of_mul_eq_one q (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hp_ne))
    have hmem_p : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact hmax (Ideal.eq_top_of_isUnit_mem _ hmem_p hunit)

lemma towerCycloPoly_isDistinguishedAt (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (towerCycloPoly p i).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) :=
  ⟨(towerCycloPoly_isEisensteinAt p i).isWeaklyEisensteinAt, towerCycloPoly_monic p i⟩

lemma towerCycloPoly_irreducible_zp (p : ℕ) [Fact p.Prime] (i : ℕ) :
    Irreducible (towerCycloPoly p i) :=
  (towerCycloPoly_isEisensteinAt p i).irreducible
    (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime
    (towerCycloPoly_monic p i).isPrimitive
    (towerCycloPoly_natDegree_pos p i)

lemma towerCycloPoly_irreducible_qp (p : ℕ) [Fact p.Prime] (i : ℕ) :
    Irreducible ((towerCycloPoly p i).map (algebraMap ℤ_[p] ℚ_[p])) :=
  ((towerCycloPoly_monic p i).irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).mp
    (towerCycloPoly_irreducible_zp p i)

/-- Weierstrass preparation isomorphism
$\operatorname{AdjoinRoot}(\Phi_{p^{i+1}}(1 + X)) \simeq_{\mathbb{Z}_p\text{-alg}}
 \mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} (\operatorname{towerCyclo} p (i + 1))$. -/
def towerCycloWeierstrassEquiv (p : ℕ) [Fact p.Prime] (i : ℕ) :
    AdjoinRoot (towerCycloPoly p i) ≃ₐ[ℤ_[p]]
      (PowerSeries ℤ_[p] ⧸ Ideal.span {towerCyclo p (i + 1)}) :=
  (towerCycloPoly_isDistinguishedAt p i).algEquivQuotient.trans
    (Ideal.quotientEquivAlgOfEq ℤ_[p] (by rw [towerCycloPoly_coe_powerSeries]))

/-- Clearing denominators of a single element of $\mathbb{Q}_p$ by a power of $p$. -/
private lemma exists_p_pow_mul_mem_zp (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    ∃ (k : ℕ) (z : ℤ_[p]), (p : ℚ_[p]) ^ k * x = algebraMap ℤ_[p] ℚ_[p] z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) x
  have hb0 : (b : ℤ_[p]) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hspec := PadicInt.unitCoeff_spec hb0
  let u : (ℤ_[p])ˣ := PadicInt.unitCoeff hb0
  refine ⟨(b : ℤ_[p]).valuation, a * (↑u⁻¹ : ℤ_[p]), ?_⟩
  have hb_map : algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p]) ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℤ_[p] ℚ_[p]) (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr hb0
  apply mul_right_cancel₀ hb_map
  calc ((p : ℚ_[p]) ^ (b : ℤ_[p]).valuation *
        (algebraMap ℤ_[p] ℚ_[p] a / algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p]))) *
        algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p])
      = (p : ℚ_[p]) ^ (b : ℤ_[p]).valuation *
          ((algebraMap ℤ_[p] ℚ_[p] a / algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p])) *
            algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p])) := by ring
    _ = (p : ℚ_[p]) ^ (b : ℤ_[p]).valuation * algebraMap ℤ_[p] ℚ_[p] a := by
          rw [div_mul_cancel₀ _ hb_map]
    _ = algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (b : ℤ_[p]).valuation * a) := by
          simp
    _ = algebraMap ℤ_[p] ℚ_[p] (a * (↑u⁻¹ : ℤ_[p]) * (b : ℤ_[p])) := by
          congr 1
          conv_rhs => rw [hspec]
          calc (p : ℤ_[p]) ^ (b : ℤ_[p]).valuation * a
              = a * ((↑u⁻¹ : ℤ_[p]) * (u : ℤ_[p])) * (p : ℤ_[p]) ^ (b : ℤ_[p]).valuation := by
                  rw [Units.inv_mul, mul_one, mul_comm]
            _ = a * (↑u⁻¹ : ℤ_[p]) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ (b : ℤ_[p]).valuation) := by
                  ring
    _ = algebraMap ℤ_[p] ℚ_[p] (a * (↑u⁻¹ : ℤ_[p])) * algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p]) :=
          map_mul _ _ _

/-- Clearing denominators of a polynomial in $\mathbb{Q}_p[X]$ by a power of $p$. -/
private lemma exists_p_pow_mul_poly_mem_zp (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ_[p]) :
    ∃ (k : ℕ) (P₀ : Polynomial ℤ_[p]),
      Polynomial.C ((p : ℚ_[p]) ^ k) * P = P₀.map (algebraMap ℤ_[p] ℚ_[p]) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨k₁, Q₁, hQ₁⟩ := ih₁
    obtain ⟨k₂, Q₂, hQ₂⟩ := ih₂
    refine ⟨k₁ + k₂,
      Polynomial.C ((p : ℤ_[p]) ^ k₂) * Q₁ + Polynomial.C ((p : ℤ_[p]) ^ k₁) * Q₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C]
    have hp1 : algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ k₁) = (p : ℚ_[p]) ^ k₁ := by simp
    have hp2 : algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ k₂) = (p : ℚ_[p]) ^ k₂ := by simp
    rw [hp1, hp2, ← hQ₁, ← hQ₂, pow_add, Polynomial.C_mul]
    ring
  | monomial d c =>
    obtain ⟨k, z, hz⟩ := exists_p_pow_mul_mem_zp p c
    refine ⟨k, Polynomial.monomial d z, ?_⟩
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul, hz]

/-- Every nonzero element of $\operatorname{AdjoinRoot}(\Phi_{p^{i+1}}(1 + X))$ divides $(p : \mathbb{Z}_p)^k$
for some $k \in \mathbb{N}$ (because $\Phi_{p^{i+1}}(1 + X)$ is irreducible over $\mathbb{Q}_p$). -/
lemma adjoinRoot_towerCycloPoly_exists_mul_eq_p_pow (p : ℕ) [Fact p.Prime] (i : ℕ)
    {x : AdjoinRoot (towerCycloPoly p i)} (hx : x ≠ 0) :
    ∃ (k : ℕ) (y : AdjoinRoot (towerCycloPoly p i)),
      y * x = (p : ℤ_[p]) ^ k • (1 : AdjoinRoot (towerCycloPoly p i)) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  have hndvd : ¬ (towerCycloPoly p i ∣ g) := by
    intro hdvd
    exact hx (AdjoinRoot.mk_eq_zero.mpr hdvd)
  have hmonic := towerCycloPoly_monic p i
  have hinj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hndvdQ : ¬ ((towerCycloPoly p i).map (algebraMap ℤ_[p] ℚ_[p]) ∣
      g.map (algebraMap ℤ_[p] ℚ_[p])) := by
    intro hdvdQ
    apply hndvd
    have hdiv := (Polynomial.modByMonic_add_div g (towerCycloPoly p i)).symm
    have hdivQ := congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul] at hdivQ
    have hrem_dvd : (towerCycloPoly p i).map (algebraMap ℤ_[p] ℚ_[p]) ∣
        (g %ₘ towerCycloPoly p i).map (algebraMap ℤ_[p] ℚ_[p]) := by
      have hsub : (g %ₘ towerCycloPoly p i).map (algebraMap ℤ_[p] ℚ_[p]) =
          g.map (algebraMap ℤ_[p] ℚ_[p]) -
            (towerCycloPoly p i).map (algebraMap ℤ_[p] ℚ_[p]) *
              (g /ₘ towerCycloPoly p i).map (algebraMap ℤ_[p] ℚ_[p]) :=
        eq_sub_of_add_eq hdivQ.symm
      rw [hsub]
      exact dvd_sub hdvdQ (dvd_mul_right _ _)
    by_cases hrem0 : g %ₘ towerCycloPoly p i = 0
    · rw [hrem0, zero_add] at hdiv
      exact ⟨g /ₘ towerCycloPoly p i, hdiv⟩
    · have hremQ0 : (g %ₘ towerCycloPoly p i).map (algebraMap ℤ_[p] ℚ_[p]) ≠ 0 :=
        fun h => hrem0 (Polynomial.map_injective _ hinj (by simpa using h))
      have hdeg_le := Polynomial.degree_le_of_dvd hrem_dvd hremQ0
      rw [Polynomial.degree_map_eq_of_injective hinj,
        Polynomial.degree_map_eq_of_injective hinj] at hdeg_le
      exact absurd (Polynomial.degree_modByMonic_lt g hmonic) (not_lt.mpr hdeg_le)
  have hcop : IsCoprime ((towerCycloPoly p i).map (algebraMap ℤ_[p] ℚ_[p]))
      (g.map (algebraMap ℤ_[p] ℚ_[p])) :=
    (towerCycloPoly_irreducible_qp p i).coprime_iff_not_dvd.mpr hndvdQ
  obtain ⟨uQ, vQ, huv⟩ := hcop
  obtain ⟨k₁, U₀, hU₀⟩ := exists_p_pow_mul_poly_mem_zp p uQ
  obtain ⟨k₂, V₀, hV₀⟩ := exists_p_pow_mul_poly_mem_zp p vQ
  have hpolyZ : (Polynomial.C ((p : ℤ_[p]) ^ k₂) * U₀) * towerCycloPoly p i +
      (Polynomial.C ((p : ℤ_[p]) ^ k₁) * V₀) * g =
      Polynomial.C ((p : ℤ_[p]) ^ (k₁ + k₂)) := by
    apply Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p]) hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    have hp1 : algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ k₁) = (p : ℚ_[p]) ^ k₁ := by simp
    have hp2 : algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ k₂) = (p : ℚ_[p]) ^ k₂ := by simp
    have hp12 : algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (k₁ + k₂)) =
        (p : ℚ_[p]) ^ (k₁ + k₂) := by simp
    rw [hp1, hp2, hp12, ← hU₀, ← hV₀, pow_add, Polynomial.C_mul]
    calc (Polynomial.C ((p : ℚ_[p]) ^ k₂) * (Polynomial.C ((p : ℚ_[p]) ^ k₁) * uQ)) *
            Polynomial.map (algebraMap ℤ_[p] ℚ_[p]) (towerCycloPoly p i) +
          (Polynomial.C ((p : ℚ_[p]) ^ k₁) * (Polynomial.C ((p : ℚ_[p]) ^ k₂) * vQ)) *
            Polynomial.map (algebraMap ℤ_[p] ℚ_[p]) g
        = (Polynomial.C ((p : ℚ_[p]) ^ k₁) * Polynomial.C ((p : ℚ_[p]) ^ k₂)) *
            (uQ * Polynomial.map (algebraMap ℤ_[p] ℚ_[p]) (towerCycloPoly p i) +
              vQ * Polynomial.map (algebraMap ℤ_[p] ℚ_[p]) g) := by ring
      _ = Polynomial.C ((p : ℚ_[p]) ^ k₁) * Polynomial.C ((p : ℚ_[p]) ^ k₂) := by
            rw [huv, mul_one]
  refine ⟨k₁ + k₂, AdjoinRoot.mk (towerCycloPoly p i)
    (Polynomial.C ((p : ℤ_[p]) ^ k₁) * V₀), ?_⟩
  have hmk := congrArg (AdjoinRoot.mk (towerCycloPoly p i)) hpolyZ
  rw [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add,
    map_mul, AdjoinRoot.mk_C] at hmk
  rw [hmk, Algebra.smul_def, mul_one]
  rfl

/-- Explicit $\mathbb{Z}_p$-basis equivalence
$\mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} (\operatorname{towerCyclo} p (i + 1)) \simeq_{\mathbb{Z}_p}
 \operatorname{Fin} ((p - 1) p^i) \to \mathbb{Z}_p$. -/
def towerCycloQuotBasisEquiv (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (PowerSeries ℤ_[p] ⧸ Ideal.span {towerCyclo p (i + 1)}) ≃ₗ[ℤ_[p]]
      (Fin ((p - 1) * p ^ i) → ℤ_[p]) :=
  (towerCycloWeierstrassEquiv p i).symm.toLinearEquiv.trans
    (((AdjoinRoot.powerBasis' (towerCycloPoly_monic p i)).basis.equivFun).trans
      (LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p]
        (finCongr (towerCycloPoly_natDegree p i).symm)))

/-- $\mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} (\operatorname{towerCyclo} p (i + 1))$ is an
integral domain (no nonzero zero-divisors). -/
lemma towerCycloQuot_mul_eq_zero (p : ℕ) [Fact p.Prime] (i : ℕ)
    {x y : PowerSeries ℤ_[p] ⧸ Ideal.span {towerCyclo p (i + 1)}}
    (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    let e := towerCycloWeierstrassEquiv p i
    have hx' : e.symm x ≠ 0 := fun h => hx (e.symm.injective (by simpa using h))
    obtain ⟨k, v, hv⟩ := adjoinRoot_towerCycloPoly_exists_mul_eq_p_pow p i hx'
    have hvy : (p : ℤ_[p]) ^ k • e.symm y = 0 := by
      calc (p : ℤ_[p]) ^ k • e.symm y
          = ((p : ℤ_[p]) ^ k • (1 : AdjoinRoot (towerCycloPoly p i))) * e.symm y := by
              rw [smul_mul_assoc, one_mul]
        _ = (v * e.symm x) * e.symm y := by rw [← hv]
        _ = v * e.symm (x * y) := by rw [mul_assoc, map_mul]
        _ = 0 := by rw [hxy, map_zero, mul_zero]
    let b := (AdjoinRoot.powerBasis' (towerCycloPoly_monic p i)).basis.equivFun
    have hby := congrArg b hvy
    rw [map_smul, map_zero] at hby
    have hp_ne : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hby0 : b (e.symm y) = 0 := by
      funext j
      have hj := congrFun hby j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left hp_ne
    have hy' : e.symm y = 0 := b.injective (by simpa using hby0)
    exact e.symm.injective (by simpa using hy')

/-- Cyclotomic telescoping identity $(1 + X)^{p^n} = 1 + X \cdot N_n$ in $\mathbb{Z}_p\llbracket X \rrbracket$. -/
lemma one_add_X_pow_prime_pow (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n) = 1 + towerOmega p n
  | 0 => by
    simp [towerOmega, towerNorm]
  | n + 1 => by
    have ih := one_add_X_pow_prime_pow p n
    have hgeom : (∑ k ∈ Finset.range p, ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n)) ^ k) *
        ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n) - 1) =
        ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n)) ^ p - 1 :=
      geom_sum_mul _ p
    have hcyc : towerCyclo p (n + 1) =
        ∑ k ∈ Finset.range p, ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (p ^ n)) ^ k := by
      unfold towerCyclo
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm]
    rw [← pow_mul, ← pow_succ, ← hcyc, ih, add_sub_cancel_left] at hgeom
    have homega : towerCyclo p (n + 1) * towerOmega p n = towerOmega p (n + 1) := by
      unfold towerOmega
      rw [towerNorm_succ]
      ring
    rw [homega] at hgeom
    linear_combination -hgeom

/-- Explicit $p$-Bézout congruence $N_n \mid F_{n+1} - C(p)$ in $\mathbb{Z}_p\llbracket X \rrbracket$. -/
lemma towerNorm_dvd_towerCyclo_sub_p (p : ℕ) [Fact p.Prime] (n : ℕ) :
    towerNorm p n ∣ towerCyclo p (n + 1) - PowerSeries.C (p : ℤ_[p]) := by
  have hsum_one : PowerSeries.C (p : ℤ_[p]) = ∑ _k ∈ Finset.range p, (1 : PowerSeries ℤ_[p]) := by
    simp
  have hcyc : towerCyclo p (n + 1) =
      ∑ k ∈ Finset.range p, (1 + towerOmega p n) ^ k := by
    unfold towerCyclo
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm k (p ^ n), pow_mul, one_add_X_pow_prime_pow]
  rw [hcyc, hsum_one, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  have hdvd : (1 + towerOmega p n) - 1 ∣ (1 + towerOmega p n) ^ k - 1 ^ k :=
    sub_dvd_pow_sub_pow _ _ k
  rw [add_sub_cancel_left, one_pow] at hdvd
  exact dvd_trans (by unfold towerOmega; exact dvd_mul_left _ _) hdvd

/-- $F_{n+1}$ never divides $N_n$ in $\mathbb{Z}_p\llbracket X \rrbracket$. -/
lemma not_towerCyclo_succ_dvd_towerNorm (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ (towerCyclo p (n + 1) ∣ towerNorm p n) := by
  have hp : p.Prime := Fact.out
  intro hdvd
  have hdvd_p : towerCyclo p (n + 1) ∣ PowerSeries.C (p : ℤ_[p]) := by
    obtain ⟨q, hq⟩ := towerNorm_dvd_towerCyclo_sub_p p n
    have hCp : PowerSeries.C (p : ℤ_[p]) = towerCyclo p (n + 1) - towerNorm p n * q := by
      linear_combination -hq
    rw [hCp]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left hdvd q)
  obtain ⟨u, hu⟩ := hdvd_p
  have hc0 := congrArg PowerSeries.constantCoeff hu
  have hF0 : PowerSeries.constantCoeff (towerCyclo p (n + 1)) = (p : ℤ_[p]) := by
    change PowerSeries.constantCoeff
      (∑ k ∈ Finset.range p, (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (k * p ^ n)) = _
    simp
  rw [PowerSeries.constantCoeff_C, map_mul, hF0] at hc0
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hu0 : PowerSeries.constantCoeff u = 1 := by
    have h1 : (p : ℤ_[p]) * (PowerSeries.constantCoeff u - 1) = 0 := by
      linear_combination -hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hp_ne)
  have hu_unit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (hu0 ▸ isUnit_one)
  have hF_eq : towerCyclo p (n + 1) = PowerSeries.C (p : ℤ_[p]) * ↑hu_unit.unit⁻¹ := by
    calc towerCyclo p (n + 1)
        = (towerCyclo p (n + 1) * u) * ↑hu_unit.unit⁻¹ := by
            rw [mul_assoc, hu_unit.mul_val_inv, mul_one]
      _ = PowerSeries.C (p : ℤ_[p]) * ↑hu_unit.unit⁻¹ := by rw [← hu]
  let d := (towerCycloPoly p n).natDegree
  have hcoeff := congrArg (PowerSeries.coeff d) hF_eq
  rw [← towerCycloPoly_coe_powerSeries p n, Polynomial.coeff_coe,
    (towerCycloPoly_monic p n).coeff_natDegree, PowerSeries.coeff_C_mul] at hcoeff
  have hunit_p : IsUnit (p : ℤ_[p]) :=
    IsUnit.of_mul_eq_one (PowerSeries.coeff d (↑hu_unit.unit⁻¹)) hcoeff.symm
  have hmem_p : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hmem_p hunit_p)
/-- Transport $\operatorname{Hom}_{\mathbb{Z}_p}(-, S)$ across a $\mathbb{Z}_p$-linear equivalence. -/
def homZpCongr {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [Algebra ℤ_[p] S]
    {M N : Type*} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N]
    (e : M ≃ₗ[ℤ_[p]] N) :
    (M →ₗ[ℤ_[p]] S) ≃ₗ[S] (N →ₗ[ℤ_[p]] S) where
  toFun φ := φ.comp e.symm.toLinearMap
  invFun ψ := ψ.comp e.toLinearMap
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp
  map_add' _ _ := by ext y; rfl
  map_smul' _ _ := by ext y; rfl

/-- Product splitting of $\operatorname{Hom}_{\mathbb{Z}_p}(M \times N, S)$. -/
def homZpProdEquiv {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [Algebra ℤ_[p] S]
    {M N : Type*} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N] :
    ((M × N) →ₗ[ℤ_[p]] S) ≃ₗ[S] (M →ₗ[ℤ_[p]] S) × (N →ₗ[ℤ_[p]] S) where
  toFun φ := (φ.comp (LinearMap.inl ℤ_[p] M N), φ.comp (LinearMap.inr ℤ_[p] M N))
  invFun pq := pq.1.comp (LinearMap.fst ℤ_[p] M N) + pq.2.comp (LinearMap.snd ℤ_[p] M N)
  left_inv φ := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change φ (x, 0) + φ (0, y) = φ (x, y)
    rw [← map_add]
    simp
  right_inv pq := by
    apply Prod.ext
    · apply LinearMap.ext; intro x; change pq.1 x + pq.2 0 = pq.1 x; simp
    · apply LinearMap.ext; intro y; change pq.1 0 + pq.2 y = pq.2 y; simp
  map_add' _ _ := by apply Prod.ext <;> apply LinearMap.ext <;> intro <;> rfl
  map_smul' _ _ := by apply Prod.ext <;> apply LinearMap.ext <;> intro <;> rfl

/-- Canonical equivalence $\operatorname{Hom}_{\mathbb{Z}_p}(\mathbb{Z}_p^d, S) \simeq_S S^d$. -/
def piZpHomEquiv (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [Algebra ℤ_[p] S] (d : ℕ) :
    ((Fin d → ℤ_[p]) →ₗ[ℤ_[p]] S) ≃ₗ[S] (Fin d → S) where
  toFun φ i := φ (Pi.single (M := fun _ => ℤ_[p]) i 1)
  invFun v :=
    { toFun := fun x => ∑ i : Fin d, (x i) • (v i)
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  left_inv φ := by
    apply LinearMap.ext
    intro x
    change (∑ i : Fin d, (x i) • φ (Pi.single (M := fun _ => ℤ_[p]) i 1)) = φ x
    have hx : x = ∑ i : Fin d, x i • Pi.single (M := fun _ => ℤ_[p]) i (1 : ℤ_[p]) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (φ.map_smul (x i) _).symm
  right_inv v := by
    funext i
    change (∑ j : Fin d, ((Pi.single (M := fun _ => ℤ_[p]) i (1 : ℤ_[p])) j) • v j) = v i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_add' _ _ := by funext i; rfl
  map_smul' _ _ := by funext i; rfl

/-- Concatenation equivalence $(S^a) \times (S^b) \simeq_S S^{a + b}$. -/
def finFunProdEquiv (S : Type*) [CommRing S] (a b : ℕ) :
    ((Fin a → S) × (Fin b → S)) ≃ₗ[S] (Fin (a + b) → S) where
  toFun uv k :=
    match finSumFinEquiv.symm k with
    | Sum.inl i => uv.1 i
    | Sum.inr j => uv.2 j
  invFun w := (fun i => w (finSumFinEquiv (Sum.inl i)), fun j => w (finSumFinEquiv (Sum.inr j)))
  left_inv uv := by
    apply Prod.ext
    · funext i; dsimp only; rw [finSumFinEquiv.symm_apply_apply]
    · funext j; dsimp only; rw [finSumFinEquiv.symm_apply_apply]
  right_inv w := by
    funext k
    dsimp only
    rcases h : finSumFinEquiv.symm k with i | j
    · have hk : finSumFinEquiv (Sum.inl i) = k := by
        rw [← h, finSumFinEquiv.apply_symm_apply]
      dsimp only
      rw [hk]
    · have hk : finSumFinEquiv (Sum.inr j) = k := by
        rw [← h, finSumFinEquiv.apply_symm_apply]
      dsimp only
      rw [hk]
  map_add' uv₁ uv₂ := by
    funext k
    simp only [Pi.add_apply]
    rcases h : finSumFinEquiv.symm k with i | j <;> simp
  map_smul' c uv := by
    funext k
    simp only [Pi.smul_apply, RingHom.id_apply]
    rcases h : finSumFinEquiv.symm k with i | j <;> simp

/-- Exact $\mathbb{Q}_p$-dual splitting of a short exact sequence $K \xrightarrow{\iota} E \xrightarrow{\pi} Q \to 0$
equipped with a $p$-retraction $\rho : E \to_{\mathbb{Z}_p} K$ ($\rho(\iota(z)) = p \cdot z$). -/
def homZpQpSplitOfPRetraction (p : ℕ) [Fact p.Prime]
    {K E Q : Type*} [AddCommGroup K] [Module ℤ_[p] K]
    [AddCommGroup E] [Module ℤ_[p] E] [AddCommGroup Q] [Module ℤ_[p] Q]
    (ι : K →ₗ[ℤ_[p]] E) (π : E →ₗ[ℤ_[p]] Q) (ρ : E →ₗ[ℤ_[p]] K)
    (hπ_surj : Function.Surjective π)
    (hexact : LinearMap.ker π = LinearMap.range ι)
    (hρ : ∀ z : K, ρ (ι z) = (p : ℤ_[p]) • z) :
    (E →ₗ[ℤ_[p]] ℚ_[p]) ≃ₗ[ℚ_[p]] (Q →ₗ[ℤ_[p]] ℚ_[p]) × (K →ₗ[ℤ_[p]] ℚ_[p]) := by
  have hp : p.Prime := Fact.out
  have hpQ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let remMap : (E →ₗ[ℤ_[p]] ℚ_[p]) → (E →ₗ[ℤ_[p]] ℚ_[p]) :=
    fun φ => φ - (p : ℚ_[p])⁻¹ • ((φ.comp ι).comp ρ)
  have hrem_ker : ∀ (φ : E →ₗ[ℤ_[p]] ℚ_[p]) (x : E), π x = 0 → remMap φ x = 0 := by
    intro φ x hx
    have hmem : x ∈ LinearMap.range ι := by
      rw [← hexact]; exact hx
    obtain ⟨z, rfl⟩ := hmem
    change φ (ι z) - (p : ℚ_[p])⁻¹ * φ (ι (ρ (ι z))) = 0
    rw [hρ z, map_smul, map_smul]
    change φ (ι z) - (p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) * φ (ι z)) = 0
    rw [inv_mul_cancel_left₀ hpQ, sub_self]
  let liftQ : (E →ₗ[ℤ_[p]] ℚ_[p]) → (Q →ₗ[ℤ_[p]] ℚ_[p]) := fun φ =>
    { toFun := fun q => remMap φ (Classical.choose (hπ_surj q))
      map_add' := fun q₁ q₂ => by
        set x₁ := Classical.choose (hπ_surj q₁)
        set x₂ := Classical.choose (hπ_surj q₂)
        set x₁₂ := Classical.choose (hπ_surj (q₁ + q₂))
        have h0 : π (x₁₂ - (x₁ + x₂)) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (hπ_surj (q₁ + q₂)),
            Classical.choose_spec (hπ_surj q₁), Classical.choose_spec (hπ_surj q₂), sub_self]
        have hrem0 := hrem_ker φ _ h0
        rw [map_sub, map_add] at hrem0
        exact sub_eq_zero.mp hrem0
      map_smul' := fun r q => by
        set x := Classical.choose (hπ_surj q)
        set xr := Classical.choose (hπ_surj (r • q))
        have h0 : π (xr - r • x) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec (hπ_surj (r • q)),
            Classical.choose_spec (hπ_surj q), sub_self]
        have hrem0 := hrem_ker φ _ h0
        rw [map_sub, map_smul] at hrem0
        exact sub_eq_zero.mp hrem0 }
  have hliftQ_comp : ∀ (φ : E →ₗ[ℤ_[p]] ℚ_[p]) (x : E), liftQ φ (π x) = remMap φ x := by
    intro φ x
    set x' := Classical.choose (hπ_surj (π x))
    have h0 : π (x' - x) = 0 := by
      rw [map_sub, Classical.choose_spec (hπ_surj (π x)), sub_self]
    have hrem0 := hrem_ker φ _ h0
    rw [map_sub] at hrem0
    exact sub_eq_zero.mp hrem0
  refine
    { toFun := fun φ => (liftQ φ, φ.comp ι)
      invFun := fun ψ => ψ.1.comp π + (p : ℚ_[p])⁻¹ • (ψ.2.comp ρ)
      left_inv := fun φ => by
        ext x
        change liftQ φ (π x) + (p : ℚ_[p])⁻¹ * φ (ι (ρ x)) = φ x
        rw [hliftQ_comp]
        change (φ x - (p : ℚ_[p])⁻¹ * φ (ι (ρ x))) + (p : ℚ_[p])⁻¹ * φ (ι (ρ x)) = φ x
        ring
      right_inv := fun ψ => by
        apply Prod.ext
        · have h2 : (ψ.1.comp π + (p : ℚ_[p])⁻¹ • (ψ.2.comp ρ)).comp ι = ψ.2 := by
            ext z
            have hπz : π (ι z) = 0 := by
              change ι z ∈ LinearMap.ker π
              rw [hexact]
              exact ⟨z, rfl⟩
            change ψ.1 (π (ι z)) + (p : ℚ_[p])⁻¹ * ψ.2 (ρ (ι z)) = ψ.2 z
            rw [hπz, map_zero, zero_add, hρ z, map_smul]
            change (p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) * ψ.2 z) = ψ.2 z
            exact inv_mul_cancel_left₀ hpQ _
          ext q
          obtain ⟨x, rfl⟩ := hπ_surj q
          rw [hliftQ_comp]
          change (ψ.1 (π x) + (p : ℚ_[p])⁻¹ * ψ.2 (ρ x)) -
            (p : ℚ_[p])⁻¹ * (((ψ.1.comp π + (p : ℚ_[p])⁻¹ • (ψ.2.comp ρ)).comp ι) (ρ x)) = ψ.1 (π x)
          rw [h2]
          ring
        · ext z
          have hπz : π (ι z) = 0 := by
            change ι z ∈ LinearMap.ker π
            rw [hexact]
            exact ⟨z, rfl⟩
          change ψ.1 (π (ι z)) + (p : ℚ_[p])⁻¹ * ψ.2 (ρ (ι z)) = ψ.2 z
          rw [hπz, map_zero, zero_add, hρ z, map_smul]
          change (p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) * ψ.2 z) = ψ.2 z
          exact inv_mul_cancel_left₀ hpQ _
      map_add' := fun φ₁ φ₂ => by
        apply Prod.ext
        · ext q
          obtain ⟨x, rfl⟩ := hπ_surj q
          change liftQ (φ₁ + φ₂) (π x) = liftQ φ₁ (π x) + liftQ φ₂ (π x)
          rw [hliftQ_comp, hliftQ_comp, hliftQ_comp]
          change ((φ₁ x + φ₂ x) - (p : ℚ_[p])⁻¹ * (φ₁ (ι (ρ x)) + φ₂ (ι (ρ x)))) =
            (φ₁ x - (p : ℚ_[p])⁻¹ * φ₁ (ι (ρ x))) + (φ₂ x - (p : ℚ_[p])⁻¹ * φ₂ (ι (ρ x)))
          ring
        · ext z; rfl
      map_smul' := fun c φ => by
        apply Prod.ext
        · ext q
          obtain ⟨x, rfl⟩ := hπ_surj q
          change liftQ (c • φ) (π x) = c * liftQ φ (π x)
          rw [hliftQ_comp, hliftQ_comp]
          change (c * φ x - (p : ℚ_[p])⁻¹ * (c * φ (ι (ρ x)))) =
            c * (φ x - (p : ℚ_[p])⁻¹ * φ (ι (ρ x)))
          ring
        · ext z; rfl }

/-- Notice $I_n = (U_{n+1}, U_n)$ for all $n \ge 1$, so $I_{n+1} = (U_{n+1}, F_{n+1} U_n) \le I_n$. -/
lemma towerKernelIdeal_eq_span_succ_curr (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (f : PowerSeries ℤ_[p]) (n : ℕ) (hn : 1 ≤ n) :
    towerKernelIdeal p a f n =
      Ideal.span {towerRecurrenceU p a f (n + 1), towerRecurrenceU p a f n} := by
  rcases n with _ | k
  · omega
  · change Ideal.span {towerRecurrenceU p a f (k + 1),
        towerCyclo p (k + 1) * towerRecurrenceU p a f k} =
      Ideal.span {PowerSeries.C a * towerRecurrenceU p a f (k + 1) -
        towerCyclo p (k + 1) * towerRecurrenceU p a f k,
        towerRecurrenceU p a f (k + 1)}
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Ideal.subset_span (by simp)
      · rw [SetLike.mem_coe, Ideal.mem_span_pair]
        exact ⟨-1, PowerSeries.C a, by ring⟩
    · refine Ideal.span_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [SetLike.mem_coe, Ideal.mem_span_pair]
        exact ⟨PowerSeries.C a, -1, by ring⟩
      · exact Ideal.subset_span (by simp)

lemma towerKernelIdeal_succ_le (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (f : PowerSeries ℤ_[p]) (n : ℕ) (hn : 1 ≤ n) :
    towerKernelIdeal p a f (n + 1) ≤ towerKernelIdeal p a f n := by
  rw [towerKernelIdeal_eq_span_succ_curr p a f n hn]
  change Ideal.span {towerRecurrenceU p a f (n + 1),
      towerCyclo p (n + 1) * towerRecurrenceU p a f n} ≤ _
  refine Ideal.span_le.mpr ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact Ideal.subset_span (by simp)
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

lemma towerKernelIdeal_one_eq_top (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (f : PowerSeries ℤ_[p]) :
    towerKernelIdeal p a f 1 = ⊤ := by
  change Ideal.span {towerRecurrenceU p a f 1, towerCyclo p 1 * f} = ⊤
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span (by simp [towerRecurrenceU])

lemma not_hasLayerCorankJump_one (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (f : PowerSeries ℤ_[p]) :
    ¬ HasLayerCorankJump p a f 1 := by
  have hp : p.Prime := Fact.out
  rintro ⟨_, hmem⟩
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hc := congrArg PowerSeries.constantCoeff hq
  have hU1 : towerRecurrenceU p a f 1 = 1 := rfl
  rw [hU1, map_one, map_mul] at hc
  have hF1 : PowerSeries.constantCoeff (towerCyclo p 1) = (p : ℤ_[p]) := by
    change PowerSeries.constantCoeff
      (∑ k ∈ Finset.range p, (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ (k * p ^ 0)) = _
    simp
  rw [hF1] at hc
  have hunit : IsUnit (p : ℤ_[p]) := IsUnit.of_mul_eq_one _ hc.symm
  have hmem_p : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hmem_p hunit)

open scoped Classical in
/-- Cumulative $\mathbb{Q}_p$-dimension added by jumps up to layer $n$. -/
def jumpCorankSum (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (f : PowerSeries ℤ_[p]) (n : ℕ) : ℕ :=
  ∑ j ∈ (Finset.Icc 1 n).filter (HasLayerCorankJump p a f), (p - 1) * p ^ (j - 1)

open scoped Classical in
lemma jumpCorankSum_zero (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    jumpCorankSum p a f 0 = 0 := by
  simp [jumpCorankSum]

open scoped Classical in
lemma jumpCorankSum_one (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    jumpCorankSum p a f 1 = 0 := by
  unfold jumpCorankSum
  have hnot := not_hasLayerCorankJump_one p a f
  simp [hnot]

open scoped Classical in
lemma jumpCorankSum_succ (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (f : PowerSeries ℤ_[p]) (n : ℕ) :
    jumpCorankSum p a f (n + 1) =
      jumpCorankSum p a f n +
        (if HasLayerCorankJump p a f (n + 1) then (p - 1) * p ^ n else 0) := by
  unfold jumpCorankSum
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ (Finset.Icc 1 n).filter (HasLayerCorankJump p a f) := by
    simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert hnotmem, Nat.add_sub_cancel, add_comm]
  · simp

open scoped Classical in
/-- Inductive $\mathbb{Q}_p$-dual equivalence on $\mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} I_n$:
for every $n \ge 1$, $\operatorname{Hom}_{\mathbb{Z}_p}(\mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} I_n, \mathbb{Q}_p)
\simeq_{\mathbb{Q}_p} \mathbb{Q}_p^{\operatorname{jumpCorankSum}(n)}$. -/
theorem towerKernelQuot_homQp_equiv (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    ∀ n : ℕ, 1 ≤ n →
      Nonempty
        (((PowerSeries ℤ_[p] ⧸ towerKernelIdeal p a f n) →ₗ[ℤ_[p]] ℚ_[p]) ≃ₗ[ℚ_[p]]
          (Fin (jumpCorankSum p a f n) → ℚ_[p])) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | n
    · rw [jumpCorankSum_one]
      have htop := towerKernelIdeal_one_eq_top p a f
      refine ⟨{
        toFun := fun _ => Fin.elim0
        invFun := fun _ => 0
        left_inv := fun φ => by
          apply LinearMap.ext
          intro q
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
          have h0 : Ideal.Quotient.mk (towerKernelIdeal p a f (0 + 1)) r = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem, show 0 + 1 = 1 from rfl, htop]; trivial
          change (0 : ℚ_[p]) = φ (Ideal.Quotient.mk (towerKernelIdeal p a f (0 + 1)) r)
          rw [h0, map_zero]
        right_inv := fun v => by funext i; exact Fin.elim0 i
        map_add' := fun _ _ => by funext i; exact Fin.elim0 i
        map_smul' := fun _ _ => by funext i; exact Fin.elim0 i }⟩
    · have hn : 1 ≤ n + 1 := by omega
      obtain ⟨e_prev⟩ := ih hn
      let R := PowerSeries ℤ_[p]
      let In := towerKernelIdeal p a f (n + 1)
      let In1 := towerKernelIdeal p a f (n + 2)
      let Un1 := towerRecurrenceU p a f (n + 1)
      let Un2 := towerRecurrenceU p a f (n + 2)
      let Fn2 := towerCyclo p (n + 2)
      have hIn_eq : In = Ideal.span {Un2, Un1} :=
        towerKernelIdeal_eq_span_succ_curr p a f (n + 1) hn
      have hle : In1 ≤ In := towerKernelIdeal_succ_le p a f (n + 1) hn
      let π_ring : (R ⧸ In1) →+* (R ⧸ In) := Ideal.Quotient.factor hle
      let π : (R ⧸ In1) →ₗ[ℤ_[p]] (R ⧸ In) :=
        { toFun := π_ring
          map_add' := map_add π_ring
          map_smul' := fun c x => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk In (c • r) = c • Ideal.Quotient.mk In r
            rfl }
      have hπ_surj : Function.Surjective π := by
        intro y
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk In1 r, rfl⟩
      let K := LinearMap.ker π
      let ι : K →ₗ[ℤ_[p]] (R ⧸ In1) := K.subtype
      have hexact : LinearMap.ker π = LinearMap.range ι := (Submodule.range_subtype K).symm
      obtain ⟨q_bez, hq_bez⟩ := towerNorm_dvd_towerCyclo_sub_p p (n + 1)
      let mult_elem : R := -q_bez * towerNorm p (n + 1)
      have hmult_In : ∀ r : R, mult_elem * r ∈ In := fun r => by
        dsimp only [mult_elem]
        have hN : towerNorm p (n + 1) ∈ In := towerNorm_mem_towerKernelIdeal p a f (n + 1) hn
        rw [mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hN)
      have hF_In : ∀ x : R, x ∈ In → towerCyclo p (n + 2) * x ∈ In1 := by
        intro x hx
        rw [hIn_eq, Ideal.mem_span_pair] at hx
        obtain ⟨c₁, c₂, rfl⟩ := hx
        change towerCyclo p (n + 2) * (c₁ * Un2 + c₂ * Un1) ∈ Ideal.span {Un2, Fn2 * Un1}
        rw [Ideal.mem_span_pair]
        exact ⟨towerCyclo p (n + 2) * c₁, c₂, by dsimp only [Fn2]; ring⟩
      let ρ_raw : (R ⧸ In1) →ₗ[ℤ_[p]] (R ⧸ In1) :=
        (LinearMap.lsmul (R ⧸ In1) (R ⧸ In1) (Ideal.Quotient.mk In1 mult_elem)).restrictScalars ℤ_[p]
      have hρ_mem_K : ∀ y : R ⧸ In1, ρ_raw y ∈ K := by
        intro y
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk In (mult_elem * r) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmult_In r)
      let ρ : (R ⧸ In1) →ₗ[ℤ_[p]] K := ρ_raw.codRestrict K hρ_mem_K
      have hρ_id : ∀ z : K, ρ (ι z) = (p : ℤ_[p]) • z := by
        intro ⟨y, hy⟩
        apply Subtype.ext
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hx_In : x ∈ In := Ideal.Quotient.eq_zero_iff_mem.mp hy
        have hsm : (p : ℤ_[p]) • Ideal.Quotient.mk In1 x =
            Ideal.Quotient.mk In1 (PowerSeries.C (p : ℤ_[p]) * x) := by
          rw [← Ideal.Quotient.mkₐ_eq_mk ℤ_[p] In1, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
            Algebra.smul_def]
          rfl
        change Ideal.Quotient.mk In1 mult_elem * Ideal.Quotient.mk In1 x =
          (p : ℤ_[p]) • Ideal.Quotient.mk In1 x
        rw [← map_mul, hsm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
        have hq_bez' : towerCyclo p (n + 2) - PowerSeries.C (p : ℤ_[p]) =
            towerNorm p (n + 1) * q_bez := hq_bez
        have hsub : mult_elem * x - PowerSeries.C (p : ℤ_[p]) * x =
            -(towerCyclo p (n + 2) * x) := by
          dsimp only [mult_elem]
          linear_combination x * hq_bez'
        rw [hsub]
        exact In1.neg_mem (hF_In x hx_In)
      let e_split := homZpQpSplitOfPRetraction p ι π ρ hπ_surj hexact hρ_id
      have hUn1_In : Un1 ∈ In := by
        rw [hIn_eq]
        exact Ideal.subset_span (by simp)
      let ψ : R →ₗ[ℤ_[p]] K :=
        { toFun := fun r =>
            ⟨Ideal.Quotient.mk In1 (r * Un1),
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ r hUn1_In)⟩
          map_add' := fun r₁ r₂ => by
            ext; change Ideal.Quotient.mk In1 ((r₁ + r₂) * Un1) = _; rw [add_mul, map_add]; rfl
          map_smul' := fun c r => by
            ext; change Ideal.Quotient.mk In1 ((c • r) * Un1) = _; rw [smul_mul_assoc]; rfl }
      have hψ_surj : Function.Surjective ψ := by
        intro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hx_In : x ∈ In := Ideal.Quotient.eq_zero_iff_mem.mp hy
        rw [hIn_eq, Ideal.mem_span_pair] at hx_In
        obtain ⟨c₁, c₂, rfl⟩ := hx_In
        refine ⟨c₂, ?_⟩
        ext
        change Ideal.Quotient.mk In1 (c₂ * Un1) = Ideal.Quotient.mk In1 (c₁ * Un2 + c₂ * Un1)
        rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
        have hsub : c₂ * Un1 - (c₁ * Un2 + c₂ * Un1) = -(c₁ * Un2) := by ring
        rw [hsub]
        refine In1.neg_mem (Ideal.mul_mem_left _ _ ?_)
        change Un2 ∈ Ideal.span {Un2, Fn2 * Un1}
        exact Ideal.subset_span (by simp)
      have hFn2_ker : (Ideal.span {Fn2}).restrictScalars ℤ_[p] ≤ LinearMap.ker ψ := by
        intro x hx
        change x ∈ Ideal.span {Fn2} at hx
        rw [Ideal.mem_span_singleton] at hx
        obtain ⟨q, rfl⟩ := hx
        rw [LinearMap.mem_ker]
        ext
        change Ideal.Quotient.mk In1 ((Fn2 * q) * Un1) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        change (Fn2 * q) * Un1 ∈ Ideal.span {Un2, Fn2 * Un1}
        rw [Ideal.mem_span_pair]
        exact ⟨0, q, by ring⟩
      let ψ_bar : (R ⧸ Ideal.span {Fn2}) →ₗ[ℤ_[p]] K :=
        ((Ideal.span {Fn2}).restrictScalars ℤ_[p]).liftQ ψ hFn2_ker
      have hψ_bar_surj : Function.Surjective ψ_bar := by
        intro z
        obtain ⟨r, rfl⟩ := hψ_surj z
        exact ⟨Ideal.Quotient.mk (Ideal.span {Fn2}) r, rfl⟩
      by_cases hjump : HasLayerCorankJump p a f (n + 2)
      · have hsum_pos : jumpCorankSum p a f (n + 1 + 1) =
            jumpCorankSum p a f (n + 1) + (p - 1) * p ^ (n + 1) := by
          rw [jumpCorankSum_succ]; simp only [show n + 1 + 1 = n + 2 from rfl, hjump, ↓reduceIte]
        rw [hsum_pos]
        have hFn2_dvd_Un2 : Fn2 ∣ Un2 := Ideal.mem_span_singleton.mp hjump.2
        have hFn2_not_dvd_Un1 : ¬ (Fn2 ∣ Un1) := by
          intro hdvd1
          apply not_towerCyclo_succ_dvd_towerNorm p (n + 1)
          have hN : towerNorm p (n + 1) ∈ In := towerNorm_mem_towerKernelIdeal p a f (n + 1) hn
          rw [hIn_eq, Ideal.mem_span_pair] at hN
          obtain ⟨c₁, c₂, hc⟩ := hN
          rw [← hc]
          exact dvd_add (dvd_mul_of_dvd_right hFn2_dvd_Un2 c₁) (dvd_mul_of_dvd_right hdvd1 c₂)
        have hψ_bar_inj : Function.Injective ψ_bar := by
          intro q₁ q₂ hq12
          have hq : ψ_bar (q₁ - q₂) = 0 := by rw [map_sub, hq12, sub_self]
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (q₁ - q₂)
          rw [← hr] at hq
          have hmk0 : Ideal.Quotient.mk In1 (r * Un1) = 0 := congrArg Subtype.val hq
          have hmem_In1 : r * Un1 ∈ In1 := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
          change r * Un1 ∈ Ideal.span {Un2, Fn2 * Un1} at hmem_In1
          rw [Ideal.mem_span_pair] at hmem_In1
          obtain ⟨b₁, b₂, hb⟩ := hmem_In1
          have hdvd_prod : Fn2 ∣ r * Un1 := by
            rw [← hb]
            exact dvd_add (dvd_mul_of_dvd_right hFn2_dvd_Un2 b₁)
              (dvd_mul_of_dvd_right (dvd_mul_right Fn2 Un1) b₂)
          have hprod0 : (Ideal.Quotient.mk (Ideal.span {Fn2}) r) *
              (Ideal.Quotient.mk (Ideal.span {Fn2}) Un1) = 0 := by
            rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
            exact hdvd_prod
          have hUn1_ne0 : Ideal.Quotient.mk (Ideal.span {Fn2}) Un1 ≠ 0 := by
            intro h0
            exact hFn2_not_dvd_Un1
              (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
          have hr0 := (towerCycloQuot_mul_eq_zero p (n + 1) hprod0).resolve_right hUn1_ne0
          rw [hr] at hr0
          exact sub_eq_zero.mp hr0
        let e_K : (R ⧸ Ideal.span {Fn2}) ≃ₗ[ℤ_[p]] K :=
          LinearEquiv.ofBijective ψ_bar ⟨hψ_bar_inj, hψ_bar_surj⟩
        let e_K_basis : K ≃ₗ[ℤ_[p]] (Fin ((p - 1) * p ^ (n + 1)) → ℤ_[p]) :=
          e_K.symm.trans (towerCycloQuotBasisEquiv p (n + 1))
        let e_K_dual : (K →ₗ[ℤ_[p]] ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin ((p - 1) * p ^ (n + 1)) → ℚ_[p]) :=
          (homZpCongr (S := ℚ_[p]) e_K_basis).trans (piZpHomEquiv p ℚ_[p] ((p - 1) * p ^ (n + 1)))
        exact ⟨(e_split.trans (LinearEquiv.prodCongr e_prev e_K_dual)).trans
          (finFunProdEquiv ℚ_[p] (jumpCorankSum p a f (n + 1)) ((p - 1) * p ^ (n + 1)))⟩
      · have hsum_neg : jumpCorankSum p a f (n + 1 + 1) = jumpCorankSum p a f (n + 1) := by
          rw [jumpCorankSum_succ]
          simp only [show n + 1 + 1 = n + 2 from rfl, hjump, ↓reduceIte, add_zero]
        rw [hsum_neg]
        have hFn2_not_dvd_Un2 : ¬ (Fn2 ∣ Un2) := fun hdvd =>
          hjump ⟨by omega, Ideal.mem_span_singleton.mpr hdvd⟩
        have hUn2_ne0 : Ideal.Quotient.mk (Ideal.span {Fn2}) Un2 ≠ 0 := fun h0 =>
          hFn2_not_dvd_Un2 (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
        let eW := towerCycloWeierstrassEquiv p (n + 1)
        have hx_ne : eW.symm (Ideal.Quotient.mk (Ideal.span {Fn2}) Un2) ≠ 0 :=
          fun h => hUn2_ne0 (eW.symm.injective (by simpa using h))
        obtain ⟨k_tor, v_adj, hv_adj⟩ :=
          adjoinRoot_towerCycloPoly_exists_mul_eq_p_pow p (n + 1) hx_ne
        obtain ⟨v_ps, hv_ps⟩ := Ideal.Quotient.mk_surjective (eW v_adj)
        have hpk_eq : Ideal.Quotient.mk (Ideal.span {Fn2}) (v_ps * Un2) =
            (p : ℤ_[p]) ^ k_tor • (1 : R ⧸ Ideal.span {Fn2}) := by
          rw [map_mul, hv_ps]
          have h1 := congrArg eW hv_adj
          rw [map_mul, AlgEquiv.apply_symm_apply, map_smul, map_one] at h1
          exact h1
        have hK_torsion : ∀ z : K, (p : ℤ_[p]) ^ k_tor • z = 0 := by
          intro z
          obtain ⟨q, rfl⟩ := hψ_bar_surj z
          calc (p : ℤ_[p]) ^ k_tor • ψ_bar q
              = ψ_bar (((p : ℤ_[p]) ^ k_tor • (1 : R ⧸ Ideal.span {Fn2})) * q) := by
                  rw [smul_mul_assoc, one_mul, map_smul]
            _ = ψ_bar (Ideal.Quotient.mk (Ideal.span {Fn2}) (v_ps * Un2) * q) := by
                  rw [← hpk_eq]
            _ = 0 := by
                  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
                  rw [← map_mul]
                  ext
                  change Ideal.Quotient.mk In1 ((v_ps * Un2 * r) * Un1) = 0
                  rw [Ideal.Quotient.eq_zero_iff_mem]
                  change (v_ps * Un2 * r) * Un1 ∈ Ideal.span {Un2, Fn2 * Un1}
                  rw [Ideal.mem_span_pair]
                  exact ⟨v_ps * r * Un1, 0, by ring⟩
        have hp : p.Prime := Fact.out
        have hpQ_pow : (p : ℚ_[p]) ^ k_tor ≠ 0 := pow_ne_zero k_tor (Nat.cast_ne_zero.mpr hp.ne_zero)
        let e_K_zero : (K →ₗ[ℤ_[p]] ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 0 → ℚ_[p]) :=
          { toFun := fun _ => Fin.elim0
            invFun := fun _ => 0
            left_inv := fun φ => by
              apply LinearMap.ext
              intro z
              have h0 := congrArg φ (hK_torsion z)
              rw [map_smul, map_zero] at h0
              change (p : ℚ_[p]) ^ k_tor * φ z = 0 at h0
              change (0 : ℚ_[p]) = φ z
              exact ((mul_eq_zero.mp h0).resolve_left hpQ_pow).symm
            right_inv := fun v => by funext i; exact Fin.elim0 i
            map_add' := fun _ _ => by funext i; exact Fin.elim0 i
            map_smul' := fun _ _ => by funext i; exact Fin.elim0 i }
        exact ⟨((e_split.trans (LinearEquiv.prodCongr e_prev e_K_zero)).trans
          (finFunProdEquiv ℚ_[p] (jumpCorankSum p a f (n + 1)) 0)).trans
            (LinearEquiv.funCongrLeft ℚ_[p] ℚ_[p] (finCongr (Nat.add_zero _).symm))⟩

/-- Shift-tail operator $(g - g(0)) / X$ on $\mathbb{Z}_p\llbracket X \rrbracket$. -/
def psTail {p : ℕ} [Fact p.Prime] (g : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  PowerSeries.mk fun k => PowerSeries.coeff (k + 1) g

lemma psTail_spec {p : ℕ} [Fact p.Prime] (g : PowerSeries ℤ_[p]) :
    g = PowerSeries.C (PowerSeries.constantCoeff g) + PowerSeries.X * psTail g := by
  ext n
  rcases n with _ | k
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [psTail, PowerSeries.coeff_succ_X_mul]

lemma psTail_add {p : ℕ} [Fact p.Prime] (g₁ g₂ : PowerSeries ℤ_[p]) :
    psTail (g₁ + g₂) = psTail g₁ + psTail g₂ := by
  ext k; simp [psTail]

lemma psTail_smul {p : ℕ} [Fact p.Prime] (c : ℤ_[p]) (g : PowerSeries ℤ_[p]) :
    psTail (c • g) = c • psTail g := by
  ext k; simp [psTail]

lemma psTail_C {p : ℕ} [Fact p.Prime] (c : ℤ_[p]) : psTail (PowerSeries.C c) = 0 := by
  ext k; simp [psTail]

lemma psTail_X_mul {p : ℕ} [Fact p.Prime] (h : PowerSeries ℤ_[p]) :
    psTail (PowerSeries.X * h) = h := by
  ext k; simp [psTail, PowerSeries.coeff_succ_X_mul]

/-- Canonical $\mathbb{Z}_p$-linear equivalence $\mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} (X) \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$. -/
def augQuotEquivZp (p : ℕ) [Fact p.Prime] :
    (PowerSeries ℤ_[p] ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])}) ≃ₗ[ℤ_[p]] ℤ_[p] := by
  let cc : PowerSeries ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := PowerSeries.constantCoeff
      map_add' := map_add _
      map_smul' := fun c g => by simp [smul_eq_mul] }
  have hker : (Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])}).restrictScalars ℤ_[p] ≤
      LinearMap.ker cc := by
    intro g hg
    change g ∈ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])} at hg
    rw [Ideal.mem_span_singleton] at hg
    obtain ⟨q, rfl⟩ := hg
    change PowerSeries.constantCoeff (PowerSeries.X * q) = 0
    simp
  refine
    { __ := ((Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])}).restrictScalars ℤ_[p]).liftQ
        cc hker
      invFun := fun c => Ideal.Quotient.mk _ (PowerSeries.C c)
      left_inv := fun q => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk _ (PowerSeries.C (PowerSeries.constantCoeff g)) =
          Ideal.Quotient.mk _ g
        rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
        refine ⟨-psTail g, ?_⟩
        have h := psTail_spec g
        linear_combination -h
      right_inv := fun c => by
        change PowerSeries.constantCoeff (PowerSeries.C c) = c
        simp }

/-- Canonical $\mathbb{Z}_p$-module structure on $X_n = D.\operatorname{SelmerDual}\, n$ via
$\mathbb{Z}_p \to R_n$. -/
instance RelaxedCyclotomicControlTower.moduleSelmerZp
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) :
    Module ℤ_[p] (D.SelmerDual n) :=
  Module.compHom (D.SelmerDual n) (algebraMap ℤ_[p] (CyclotomicLayerRing p n))

instance RelaxedCyclotomicControlTower.isScalarTowerSelmerZp
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) :
    IsScalarTower ℤ_[p] (CyclotomicLayerRing p n) (D.SelmerDual n) :=
  ⟨fun c r x => by
    rw [Algebra.smul_def c r]
    change (algebraMap ℤ_[p] (CyclotomicLayerRing p n) c * r) • x =
      (algebraMap ℤ_[p] (CyclotomicLayerRing p n) c) • (r • x)
    exact mul_smul _ _ _⟩

/-- The $\mathbb{Z}_p$-corank of $\operatorname{Sel}_{p^\infty}(W / K_n)$, defined faithfully on the
actual module $X_n = D.\operatorname{SelmerDual}\, n$ as
$\operatorname{finrank}_{\mathbb{Q}_p} \operatorname{Hom}_{\mathbb{Z}_p}(X_n, \mathbb{Q}_p)$. -/
def RelaxedCyclotomicControlTower.selmerCorank
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) : ℕ :=
  Module.finrank ℚ_[p] (D.SelmerDual n →ₗ[ℤ_[p]] ℚ_[p])

/-- The $\mathbb{F}_p$-dimension of the $p$-torsion Selmer group
$\operatorname{Sel}_{p^\infty}(W / K_n)[p] \simeq \operatorname{Hom}(X_n, \mathbb{F}_p)$. -/
def RelaxedCyclotomicControlTower.modPSelmerDim
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) : ℕ :=
  Module.finrank (ZMod p) (D.SelmerDual n →+ ZMod p)

/-- Explicit $\mathbb{Z}_p$-module decomposition at level $0$:
$X_0 \simeq_{\mathbb{Z}_p} \mathbb{Z}_p^{1 + m}$. -/
def RelaxedCyclotomicControlTower.selmerDualZpZeroEquiv
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) :
    D.SelmerDual 0 ≃ₗ[ℤ_[p]] (Fin (1 + D.baseRankMinusOne) → ℤ_[p]) := by
  let R := PowerSeries ℤ_[p]
  let m := D.baseRankMinusOne
  let augIdeal : Ideal R := Ideal.span {(PowerSeries.X : R)}
  letI : Module R (D.SelmerDual 0) := Module.compHom (D.SelmerDual 0) (cyclotomicLayerProj p 0)
  let φ_inv : (Fin (1 + m) → ℤ_[p]) →ₗ[ℤ_[p]] D.SelmerDual 0 :=
    { toFun := fun v =>
        D.controlProj 0 (D.relaxedSplitting
          (PowerSeries.C (v (finSumFinEquiv (Sum.inl 0))),
            fun i => (augQuotEquivZp p).symm (v (finSumFinEquiv (Sum.inr i)))))
      map_add' := fun v₁ v₂ => by
        let pair_of : (Fin (1 + m) → ℤ_[p]) → R × (Fin m → (R ⧸ augIdeal)) := fun v =>
          (PowerSeries.C (v (finSumFinEquiv (Sum.inl 0))),
            fun i => (augQuotEquivZp p).symm (v (finSumFinEquiv (Sum.inr i))))
        have hpair : pair_of (v₁ + v₂) = pair_of v₁ + pair_of v₂ := by
          apply Prod.ext
          · exact map_add PowerSeries.C _ _
          · funext i; exact map_add (augQuotEquivZp p).symm _ _
        change D.controlProj 0 (D.relaxedSplitting (pair_of (v₁ + v₂))) =
          D.controlProj 0 (D.relaxedSplitting (pair_of v₁)) +
            D.controlProj 0 (D.relaxedSplitting (pair_of v₂))
        rw [hpair, map_add, map_add]
      map_smul' := fun c v => by
        let pair_of : (Fin (1 + m) → ℤ_[p]) → R × (Fin m → (R ⧸ augIdeal)) := fun w =>
          (PowerSeries.C (w (finSumFinEquiv (Sum.inl 0))),
            fun i => (augQuotEquivZp p).symm (w (finSumFinEquiv (Sum.inr i))))
        have hpair : pair_of (c • v) = (PowerSeries.C c : R) • pair_of v := by
          apply Prod.ext
          · exact map_mul PowerSeries.C c _
          · funext i
            change Ideal.Quotient.mk augIdeal (PowerSeries.C (c * v (finSumFinEquiv (Sum.inr i)))) =
              (PowerSeries.C c : R) • Ideal.Quotient.mk augIdeal
                (PowerSeries.C (v (finSumFinEquiv (Sum.inr i))))
            rw [map_mul]
            rfl
        have hsc : cyclotomicLayerProj p 0 (PowerSeries.C c) =
            algebraMap ℤ_[p] (CyclotomicLayerRing p 0) c := rfl
        have hsmul_eq : ∀ y : D.SelmerDual 0,
            (PowerSeries.C c : R) • y = (RingHom.id ℤ_[p] c) • y := fun y =>
          congrFun (congrArg HSMul.hSMul hsc) y
        calc D.controlProj 0 (D.relaxedSplitting (pair_of (c • v)))
            = D.controlProj 0 (D.relaxedSplitting ((PowerSeries.C c : R) • pair_of v)) := by
                rw [hpair]
          _ = (PowerSeries.C c : R) • D.controlProj 0 (D.relaxedSplitting (pair_of v)) := by
                rw [D.relaxedSplitting.map_smul, (D.controlProj 0).map_smul]
          _ = (RingHom.id ℤ_[p] c) • D.controlProj 0 (D.relaxedSplitting (pair_of v)) :=
                hsmul_eq _ }
  have hφ_bij : Function.Bijective φ_inv := by
    constructor
    · intro v₁ v₂ hv12
      have hv0 : φ_inv (v₁ - v₂) = 0 := by rw [map_sub, hv12, sub_self]
      set v := v₁ - v₂
      have hker : D.relaxedSplitting
          (PowerSeries.C (v (finSumFinEquiv (Sum.inl 0))),
            fun i => (augQuotEquivZp p).symm (v (finSumFinEquiv (Sum.inr i)))) ∈
          LinearMap.ker (D.controlProj 0) := hv0
      rw [D.ker_controlProj_zero] at hker
      obtain ⟨h₀, hh₀⟩ := hker
      rw [LinearMap.lsmul_apply] at hh₀
      have hsymm := congrArg D.relaxedSplitting.symm hh₀
      rw [map_smul, D.relaxedSplitting.symm_apply_apply] at hsymm
      have hv_eq_zero : v = 0 := by
        funext j
        rcases hsum : finSumFinEquiv.symm j with x | i
        · fin_cases x
          have hj : j = finSumFinEquiv (Sum.inl 0) := by
            rw [← finSumFinEquiv.apply_symm_apply j, hsum]; rfl
          subst hj
          have h1 := congrArg Prod.fst hsymm
          change PowerSeries.X * (D.relaxedSplitting.symm h₀).1 =
            PowerSeries.C (v (finSumFinEquiv (Sum.inl 0))) at h1
          have hc := congrArg PowerSeries.constantCoeff h1.symm
          rw [PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X, zero_mul] at hc
          exact hc
        · have hj : j = finSumFinEquiv (Sum.inr i) := by
            rw [← finSumFinEquiv.apply_symm_apply j, hsum]
          subst hj
          have h2 := congrFun (congrArg Prod.snd hsymm) i
          change (PowerSeries.X : PowerSeries ℤ_[p]) • (D.relaxedSplitting.symm h₀).2 i =
            (augQuotEquivZp p).symm (v (finSumFinEquiv (Sum.inr i))) at h2
          have hX0 : (PowerSeries.X : PowerSeries ℤ_[p]) • (D.relaxedSplitting.symm h₀).2 i = 0 := by
            obtain ⟨rep, hrep⟩ := Ideal.Quotient.mk_surjective ((D.relaxedSplitting.symm h₀).2 i)
            rw [← hrep]
            change Ideal.Quotient.mk augIdeal (PowerSeries.X * rep) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
            exact ⟨rep, rfl⟩
          rw [hX0] at h2
          exact (augQuotEquivZp p).symm.injective (by simpa using h2.symm)
      exact sub_eq_zero.mp hv_eq_zero
    · intro y
      obtain ⟨h, rfl⟩ := D.controlProj_surjective 0 y
      set p_pair := D.relaxedSplitting.symm h
      have hp_eq : D.relaxedSplitting p_pair = h := D.relaxedSplitting.apply_symm_apply h
      let v : Fin (1 + m) → ℤ_[p] := fun j =>
        match finSumFinEquiv.symm j with
        | Sum.inl _ => PowerSeries.constantCoeff p_pair.1
        | Sum.inr i => augQuotEquivZp p (p_pair.2 i)
      refine ⟨v, ?_⟩
      have hv0 : v (finSumFinEquiv (Sum.inl 0)) = PowerSeries.constantCoeff p_pair.1 := by
        dsimp only [v]; rw [finSumFinEquiv.symm_apply_apply]
      have hvi : (fun i => (augQuotEquivZp p).symm (v (finSumFinEquiv (Sum.inr i)))) = p_pair.2 := by
        funext i; dsimp only [v]; rw [finSumFinEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      have hphi_v : φ_inv v = D.controlProj 0 (D.relaxedSplitting
          (PowerSeries.C (v (finSumFinEquiv (Sum.inl 0))),
            fun i => (augQuotEquivZp p).symm (v (finSumFinEquiv (Sum.inr i))))) := rfl
      rw [hphi_v, hv0, hvi, ← hp_eq]
      have hdiff : D.relaxedSplitting (p_pair.1, p_pair.2) -
          D.relaxedSplitting (PowerSeries.C (PowerSeries.constantCoeff p_pair.1), p_pair.2) ∈
          LinearMap.ker (D.controlProj 0) := by
        rw [← map_sub, D.ker_controlProj_zero]
        refine ⟨D.relaxedSplitting (psTail p_pair.1, 0), ?_⟩
        rw [LinearMap.lsmul_apply, ← D.relaxedSplitting.map_smul]
        congr 1
        apply Prod.ext
        · change PowerSeries.X * psTail p_pair.1 =
            p_pair.1 - PowerSeries.C (PowerSeries.constantCoeff p_pair.1)
          have hs := psTail_spec p_pair.1
          linear_combination -hs
        · funext i; simp
      have h0 : D.controlProj 0 (D.relaxedSplitting (p_pair.1, p_pair.2) -
          D.relaxedSplitting (PowerSeries.C (PowerSeries.constantCoeff p_pair.1), p_pair.2)) = 0 :=
        hdiff
      rw [map_sub] at h0
      exact (sub_eq_zero.mp h0).symm
  exact (LinearEquiv.ofBijective φ_inv hφ_bij).symm

/-- Explicit $\mathbb{Z}_p$-module decomposition of $X_n$ for every $n \ge 1$:
$$
X_n \;\simeq_{\mathbb{Z}_p}\; \mathbb{Z}_p^{1 + m} \;\times\;
  \bigl(\mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} \operatorname{towerKernelIdeal}\, p\, a\, f\, n\bigr).
$$ -/
def RelaxedCyclotomicControlTower.selmerDualZpPosEquiv
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) (hn : 1 ≤ n) :
    D.SelmerDual n ≃ₗ[ℤ_[p]]
      ((Fin (1 + D.baseRankMinusOne) → ℤ_[p]) ×
        (PowerSeries ℤ_[p] ⧸
          towerKernelIdeal p (D.traceAp : ℤ_[p]) D.extractedCoordF n)) := by
  let R := PowerSeries ℤ_[p]
  let Rn := CyclotomicLayerRing p n
  let πn := cyclotomicLayerProj p n
  let m := D.baseRankMinusOne
  let In := towerKernelIdeal p (D.traceAp : ℤ_[p]) D.extractedCoordF n
  let u1_raw := towerRecurrenceU p (D.traceAp : ℤ_[p]) D.extractedCoordF n
  let u2_raw := towerCyclo p n * towerRecurrenceU p (D.traceAp : ℤ_[p]) D.extractedCoordF (n - 1)
  have hIn_def : In = Ideal.span {u1_raw, u2_raw} := by
    rcases n with _ | k
    · omega
    · rfl
  have hNn_mem : towerNorm p n ∈ In :=
    towerNorm_mem_towerKernelIdeal p (D.traceAp : ℤ_[p]) D.extractedCoordF n hn
  let Q_mod := (Fin (1 + m) → Rn) ⧸ LinearMap.range (D.selmerRelMatrix n).mulVecLin
  let cc_layer : Rn →ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := fun q => PowerSeries.constantCoeff (Quotient.out q)
      map_add' := fun q₁ q₂ => by
        have hdiff : Quotient.out (q₁ + q₂) - (Quotient.out q₁ + Quotient.out q₂) ∈
            CyclotomicLayerIdeal p n := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add,
            Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, sub_self]
        rw [Ideal.mem_span_singleton] at hdiff
        obtain ⟨r, hr⟩ := hdiff
        have hc := congrArg PowerSeries.constantCoeff hr
        rw [map_sub, map_add, towerOmega, mul_assoc, map_mul,
          PowerSeries.constantCoeff_X, zero_mul, sub_eq_zero] at hc
        exact hc
      map_smul' := fun c q => by
        have hdiff : Quotient.out (c • q) - PowerSeries.C c * Quotient.out q ∈
            CyclotomicLayerIdeal p n := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
            Ideal.Quotient.mk_out, Ideal.Quotient.mk_out]
          have hsm : Ideal.Quotient.mk (CyclotomicLayerIdeal p n) (PowerSeries.C c) * q = c • q :=
            (Algebra.smul_def c q).symm
          rw [hsm, sub_self]
        rw [Ideal.mem_span_singleton] at hdiff
        obtain ⟨r, hr⟩ := hdiff
        have hc := congrArg PowerSeries.constantCoeff hr
        rw [map_sub, map_mul, PowerSeries.constantCoeff_C, towerOmega, mul_assoc, map_mul,
          PowerSeries.constantCoeff_X, zero_mul, sub_eq_zero] at hc
        exact hc }
  have hcc_mk : ∀ g : R, cc_layer (πn g) = PowerSeries.constantCoeff g := by
    intro g
    have hout : πn (Quotient.out (πn g)) = πn g := Ideal.Quotient.mk_out (πn g)
    have hdiff : Quotient.out (πn g) - g ∈ CyclotomicLayerIdeal p n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.mpr hout
    rw [Ideal.mem_span_singleton] at hdiff
    obtain ⟨r, hr⟩ := hdiff
    have hc := congrArg PowerSeries.constantCoeff hr
    rw [map_sub, towerOmega, mul_assoc, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      sub_eq_zero] at hc
    exact hc
  let tail_layer : Rn →ₗ[ℤ_[p]] (R ⧸ In) :=
    { toFun := fun q => Ideal.Quotient.mk In (psTail (Quotient.out q))
      map_add' := fun q₁ q₂ => by
        have hdiff : Quotient.out (q₁ + q₂) - (Quotient.out q₁ + Quotient.out q₂) ∈
            CyclotomicLayerIdeal p n := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add,
            Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, sub_self]
        rw [Ideal.mem_span_singleton] at hdiff
        obtain ⟨r, hr⟩ := hdiff
        have hout : Quotient.out (q₁ + q₂) =
            (Quotient.out q₁ + Quotient.out q₂) + PowerSeries.X * (towerNorm p n * r) := by
          rw [towerOmega] at hr
          linear_combination hr
        rw [hout, psTail_add, psTail_add, psTail_X_mul, map_add, map_add]
        have h0 : Ideal.Quotient.mk In (towerNorm p n * r) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ hNn_mem)
        rw [h0, add_zero]
      map_smul' := fun c q => by
        have hdiff : Quotient.out (c • q) - c • Quotient.out q ∈
            CyclotomicLayerIdeal p n := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub,
            Ideal.Quotient.mk_out]
          have hsm : Ideal.Quotient.mk (CyclotomicLayerIdeal p n) (c • Quotient.out q) = c • q := by
            have h1 : c • Quotient.out q = PowerSeries.C c * Quotient.out q :=
              Algebra.smul_def c (Quotient.out q)
            rw [h1, map_mul, Ideal.Quotient.mk_out]
            exact (Algebra.smul_def c q).symm
          rw [hsm, sub_self]
        rw [Ideal.mem_span_singleton] at hdiff
        obtain ⟨r, hr⟩ := hdiff
        have hout : Quotient.out (c • q) =
            c • Quotient.out q + PowerSeries.X * (towerNorm p n * r) := by
          rw [towerOmega] at hr
          linear_combination hr
        rw [hout, psTail_add, psTail_smul, psTail_X_mul, map_add]
        have h0 : Ideal.Quotient.mk In (towerNorm p n * r) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ hNn_mem)
        rw [h0, add_zero]
        rfl }
  have htail_mk : ∀ g : R, tail_layer (πn g) = Ideal.Quotient.mk In (psTail g) := by
    intro g
    have hout0 : πn (Quotient.out (πn g)) = πn g := Ideal.Quotient.mk_out (πn g)
    have hdiff : Quotient.out (πn g) - g ∈ CyclotomicLayerIdeal p n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.mpr hout0
    rw [Ideal.mem_span_singleton] at hdiff
    obtain ⟨r, hr⟩ := hdiff
    have hout : Quotient.out (πn g) = g + PowerSeries.X * (towerNorm p n * r) := by
      rw [towerOmega] at hr
      linear_combination hr
    change Ideal.Quotient.mk In (psTail (Quotient.out (πn g))) = _
    rw [hout, psTail_add, psTail_X_mul, map_add]
    have h0 : Ideal.Quotient.mk In (towerNorm p n * r) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ hNn_mem)
    rw [h0, add_zero]
  let Φ_raw : (Fin (1 + m) → Rn) →ₗ[ℤ_[p]] ((Fin (1 + m) → ℤ_[p]) × (R ⧸ In)) :=
    { toFun := fun w => (fun j => cc_layer (w j), tail_layer (w (finSumFinEquiv (Sum.inl 0))))
      map_add' := fun w₁ w₂ => by
        apply Prod.ext
        · funext j; exact map_add cc_layer (w₁ j) (w₂ j)
        · exact map_add tail_layer _ _
      map_smul' := fun c w => by
        apply Prod.ext
        · funext j; exact cc_layer.map_smul c (w j)
        · exact tail_layer.map_smul c _ }
  have hΦ_kill : (LinearMap.range (D.selmerRelMatrix n).mulVecLin).restrictScalars ℤ_[p] ≤
      LinearMap.ker Φ_raw := by
    rintro _ ⟨colVec, rfl⟩
    rw [LinearMap.mem_ker]
    have hrow0 : ((D.selmerRelMatrix n).mulVecLin colVec) (finSumFinEquiv (Sum.inl 0)) =
        (πn PowerSeries.X * πn u1_raw) * colVec (finSumFinEquiv (Sum.inl 0)) +
          (πn PowerSeries.X * πn u2_raw) * colVec (finSumFinEquiv (Sum.inl 1)) := by
      change (∑ k, posRankSelmerMatrix m (πn PowerSeries.X) (πn u1_raw) (πn u2_raw)
        (finSumFinEquiv (Sum.inl 0)) k * colVec k) = _
      dsimp only [posRankSelmerMatrix, Matrix.submatrix_apply]
      rw [← finSumFinEquiv.sum_comp, finSumFinEquiv.symm_apply_apply]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    have hrowi : ∀ i : Fin m,
        ((D.selmerRelMatrix n).mulVecLin colVec) (finSumFinEquiv (Sum.inr i)) =
          πn PowerSeries.X * colVec (finSumFinEquiv (Sum.inr i)) := by
      intro i
      change (∑ k, posRankSelmerMatrix m (πn PowerSeries.X) (πn u1_raw) (πn u2_raw)
        (finSumFinEquiv (Sum.inr i)) k * colVec k) = _
      dsimp only [posRankSelmerMatrix, Matrix.submatrix_apply]
      rw [← finSumFinEquiv.sum_comp, finSumFinEquiv.symm_apply_apply]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    let b₁ := Quotient.out (colVec (finSumFinEquiv (Sum.inl 0)))
    let b₂ := Quotient.out (colVec (finSumFinEquiv (Sum.inl 1)))
    have h0_mk : ((D.selmerRelMatrix n).mulVecLin colVec) (finSumFinEquiv (Sum.inl 0)) =
        πn (PowerSeries.X * (u1_raw * b₁ + u2_raw * b₂)) := by
      rw [hrow0, ← Ideal.Quotient.mk_out (colVec (finSumFinEquiv (Sum.inl 0))),
        ← Ideal.Quotient.mk_out (colVec (finSumFinEquiv (Sum.inl 1)))]
      change (πn PowerSeries.X * πn u1_raw) * πn b₁ + (πn PowerSeries.X * πn u2_raw) * πn b₂ = _
      simp only [map_add, map_mul]
      ring
    apply Prod.ext
    · funext j
      rcases hsum : finSumFinEquiv.symm j with x | i
      · fin_cases x
        have hj : j = finSumFinEquiv (Sum.inl 0) := by
          rw [← finSumFinEquiv.apply_symm_apply j, hsum]; rfl
        subst hj
        change cc_layer (((D.selmerRelMatrix n).mulVecLin colVec) (finSumFinEquiv (Sum.inl 0))) = 0
        rw [h0_mk, hcc_mk]
        simp
      · have hj : j = finSumFinEquiv (Sum.inr i) := by
          rw [← finSumFinEquiv.apply_symm_apply j, hsum]
        subst hj
        change cc_layer (((D.selmerRelMatrix n).mulVecLin colVec) (finSumFinEquiv (Sum.inr i))) = 0
        rw [hrowi i, ← Ideal.Quotient.mk_out (colVec (finSumFinEquiv (Sum.inr i)))]
        change cc_layer (πn PowerSeries.X * πn _) = 0
        rw [← map_mul, hcc_mk]
        simp
    · change tail_layer (((D.selmerRelMatrix n).mulVecLin colVec) (finSumFinEquiv (Sum.inl 0))) = 0
      rw [h0_mk, htail_mk, psTail_X_mul, Ideal.Quotient.eq_zero_iff_mem, hIn_def, Ideal.mem_span_pair]
      exact ⟨b₁, b₂, by ring⟩
  let Φ : Q_mod →ₗ[ℤ_[p]] ((Fin (1 + m) → ℤ_[p]) × (R ⧸ In)) :=
    ((LinearMap.range (D.selmerRelMatrix n).mulVecLin).restrictScalars ℤ_[p]).liftQ Φ_raw hΦ_kill
  let Ψ_inv : ((Fin (1 + m) → ℤ_[p]) × (R ⧸ In)) → Q_mod :=
    fun ⟨v, q⟩ =>
      Submodule.Quotient.mk (fun j =>
        match finSumFinEquiv.symm j with
        | Sum.inl _ => πn (PowerSeries.C (v (finSumFinEquiv (Sum.inl 0))) +
            PowerSeries.X * Quotient.out q)
        | Sum.inr i => πn (PowerSeries.C (v (finSumFinEquiv (Sum.inr i)))))
  have hright : Function.RightInverse Ψ_inv Φ := by
    rintro ⟨v, q⟩
    have hv_apply : Φ (Ψ_inv (v, q)) = Φ_raw (fun j =>
        match finSumFinEquiv.symm j with
        | Sum.inl _ => πn (PowerSeries.C (v (finSumFinEquiv (Sum.inl 0))) +
            PowerSeries.X * Quotient.out q)
        | Sum.inr i => πn (PowerSeries.C (v (finSumFinEquiv (Sum.inr i))))) := rfl
    rw [hv_apply]
    apply Prod.ext
    · funext j
      rcases hsum : finSumFinEquiv.symm j with x | i
      · fin_cases x
        have hj : j = finSumFinEquiv (Sum.inl 0) := by
          rw [← finSumFinEquiv.apply_symm_apply j, hsum]; rfl
        subst hj
        dsimp only [Φ_raw, LinearMap.coe_mk, AddHom.coe_mk]
        rw [finSumFinEquiv.symm_apply_apply, hcc_mk]
        simp
      · have hj : j = finSumFinEquiv (Sum.inr i) := by
          rw [← finSumFinEquiv.apply_symm_apply j, hsum]
        subst hj
        dsimp only [Φ_raw, LinearMap.coe_mk, AddHom.coe_mk]
        rw [finSumFinEquiv.symm_apply_apply, hcc_mk]
        simp
    · dsimp only [Φ_raw, LinearMap.coe_mk, AddHom.coe_mk]
      rw [finSumFinEquiv.symm_apply_apply, htail_mk, psTail_add, psTail_C, zero_add,
        psTail_X_mul, Ideal.Quotient.mk_out]
  have hleft : Function.LeftInverse Ψ_inv Φ := by
    intro x
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Ψ_inv (Φ_raw w) = Submodule.Quotient.mk w
    dsimp only [Ψ_inv, Φ_raw, tail_layer, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.Quotient.eq]
    let g₀ := Quotient.out (w (finSumFinEquiv (Sum.inl 0)))
    let h₀ := Quotient.out (Ideal.Quotient.mk In (psTail g₀))
    have hh₀_diff : h₀ - psTail g₀ ∈ In := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_out, sub_self]
    rw [hIn_def, Ideal.mem_span_pair] at hh₀_diff
    obtain ⟨b₁, b₂, hb⟩ := hh₀_diff
    let colVec : Fin (2 + m) → Rn := fun k =>
      match finSumFinEquiv.symm k with
      | Sum.inl idx => if idx.val = 0 then πn b₁ else πn b₂
      | Sum.inr i => -(πn (psTail (Quotient.out (w (finSumFinEquiv (Sum.inr i))))))
    refine ⟨colVec, ?_⟩
    funext j
    have hmul_def : (D.selmerRelMatrix n).mulVecLin colVec j =
        ∑ k, posRankSelmerMatrix m (πn PowerSeries.X) (πn u1_raw) (πn u2_raw) j k * colVec k := rfl
    rw [hmul_def, Pi.sub_apply]
    dsimp only [posRankSelmerMatrix, Matrix.submatrix_apply]
    rw [← finSumFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    rcases hsum : finSumFinEquiv.symm j with x | i
    · fin_cases x
      have hj : j = finSumFinEquiv (Sum.inl 0) := by
        rw [← finSumFinEquiv.apply_symm_apply j, hsum]; rfl
      subst hj
      dsimp only
      simp only [Fin.zero_eta, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [colVec]
      simp only [Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      have hw0 : w (finSumFinEquiv (Sum.inl 0)) = πn g₀ := (Ideal.Quotient.mk_out _).symm
      change πn PowerSeries.X * πn u1_raw * πn b₁ + πn PowerSeries.X * πn u2_raw * πn b₂ =
        πn (PowerSeries.C (PowerSeries.constantCoeff g₀) + PowerSeries.X * h₀) -
          w (finSumFinEquiv (Sum.inl 0))
      rw [hw0]
      have hg₀_spec := psTail_spec g₀
      have hpoly : PowerSeries.X * u1_raw * b₁ + PowerSeries.X * u2_raw * b₂ =
          (PowerSeries.C (PowerSeries.constantCoeff g₀) + PowerSeries.X * h₀) - g₀ := by
        calc PowerSeries.X * u1_raw * b₁ + PowerSeries.X * u2_raw * b₂
            = PowerSeries.X * (b₁ * u1_raw + b₂ * u2_raw) := by ring
          _ = PowerSeries.X * (h₀ - psTail g₀) := by rw [hb]
          _ = (PowerSeries.C (PowerSeries.constantCoeff g₀) + PowerSeries.X * h₀) - g₀ := by
                linear_combination hg₀_spec
      calc πn PowerSeries.X * πn u1_raw * πn b₁ + πn PowerSeries.X * πn u2_raw * πn b₂
          = πn (PowerSeries.X * u1_raw * b₁ + PowerSeries.X * u2_raw * b₂) := by
              simp only [map_add, map_mul]
        _ = πn ((PowerSeries.C (PowerSeries.constantCoeff g₀) + PowerSeries.X * h₀) - g₀) := by
              rw [hpoly]
        _ = _ := map_sub πn _ _
    · have hj : j = finSumFinEquiv (Sum.inr i) := by
        rw [← finSumFinEquiv.apply_symm_apply j, hsum]
      subst hj
      dsimp only
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      dsimp only [colVec]
      simp only [Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      let gi := Quotient.out (w (finSumFinEquiv (Sum.inr i)))
      have hwi : w (finSumFinEquiv (Sum.inr i)) = πn gi := (Ideal.Quotient.mk_out _).symm
      change πn PowerSeries.X * -πn (psTail gi) =
        πn (PowerSeries.C (PowerSeries.constantCoeff gi)) -
          w (finSumFinEquiv (Sum.inr i))
      rw [hwi]
      have hgi_spec := psTail_spec gi
      calc πn PowerSeries.X * -πn (psTail gi)
          = πn (-(PowerSeries.X * psTail gi)) := by simp only [map_neg, map_mul]; ring
        _ = πn (PowerSeries.C (PowerSeries.constantCoeff gi) - gi) := by
              congr 1; linear_combination hgi_spec
        _ = _ := map_sub πn _ _
  let e_Q : Q_mod ≃ₗ[ℤ_[p]] ((Fin (1 + m) → ℤ_[p]) × (R ⧸ In)) :=
    { __ := Φ
      invFun := Ψ_inv
      left_inv := hleft
      right_inv := hright }
  exact ((D.derivedSplitPresentation n hn).symm.restrictScalars ℤ_[p]).trans e_Q

/-- **Level-$0$ Selmer Corank**: $\operatorname{selmerCorank}(0) = r = m + 1$. -/
theorem RelaxedCyclotomicControlTower.selmerCorank_zero
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) :
    D.selmerCorank 0 = D.baseRankMinusOne + 1 := by
  unfold RelaxedCyclotomicControlTower.selmerCorank
  let e := (homZpCongr (S := ℚ_[p]) D.selmerDualZpZeroEquiv).trans
    (piZpHomEquiv p ℚ_[p] (1 + D.baseRankMinusOne))
  rw [e.finrank_eq, Module.finrank_fin_fun, add_comm]

open scoped Classical in
/-- **Exact Layer-$n$ Selmer Corank Formula across All Finite Layers $n \ge 0$**:
For every $n \in \mathbb{N}$, the $\mathbb{Z}_p$-corank of $\operatorname{Sel}_{p^\infty}(W / K_n)$
equals
$$
(D.\operatorname{baseRankMinusOne} + 1) \;+\;
  \sum_{\substack{1 \le j \le n \\ \operatorname{HasLayerCorankJump}\, p\, a_p\, f\, j}} (p - 1) p^{j - 1}.
$$ -/
theorem RelaxedCyclotomicControlTower.selmerCorank_eq_sum_jumps
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) :
    D.selmerCorank n =
      (D.baseRankMinusOne + 1) +
        ∑ j ∈ (Finset.Icc 1 n).filter
            (HasLayerCorankJump p (D.traceAp : ℤ_[p]) D.extractedCoordF),
          (p - 1) * p ^ (j - 1) := by
  rcases n with _ | k
  · rw [D.selmerCorank_zero]
    simp
  · unfold RelaxedCyclotomicControlTower.selmerCorank
    have hn : 1 ≤ k + 1 := by omega
    obtain ⟨e_ker⟩ := towerKernelQuot_homQp_equiv p (D.traceAp : ℤ_[p]) D.extractedCoordF (k + 1) hn
    let e_base := piZpHomEquiv p ℚ_[p] (1 + D.baseRankMinusOne)
    let e_tot :=
      (((homZpCongr (S := ℚ_[p]) (D.selmerDualZpPosEquiv (k + 1) hn)).trans
        homZpProdEquiv).trans
          (LinearEquiv.prodCongr e_base e_ker)).trans
        (finFunProdEquiv ℚ_[p] (1 + D.baseRankMinusOne)
          (jumpCorankSum p (D.traceAp : ℤ_[p]) D.extractedCoordF (k + 1)))
    rw [e_tot.finrank_eq, Module.finrank_fin_fun, add_comm 1 D.baseRankMinusOne]
    rfl

open scoped Classical in
/-- **Layer-by-Layer Selmer Corank Increment Formula ($j \ge 1$)**:
At layer $j \ge 1$, `D.selmerCorank j` increases over `D.selmerCorank (j - 1)` by
$\varphi(p^j) = (p - 1) p^{j - 1}$ if `HasLayerCorankJump` holds at $j$, and by $0$ otherwise. -/
theorem RelaxedCyclotomicControlTower.selmerCorank_step
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (j : ℕ) (hj : 1 ≤ j) :
    D.selmerCorank j =
      D.selmerCorank (j - 1) +
        (if HasLayerCorankJump p (D.traceAp : ℤ_[p]) D.extractedCoordF j then
          (p - 1) * p ^ (j - 1)
        else 0) := by
  rcases j with _ | n
  · omega
  · rw [Nat.add_sub_cancel, D.selmerCorank_eq_sum_jumps (n + 1), D.selmerCorank_eq_sum_jumps n]
    change (D.baseRankMinusOne + 1) + jumpCorankSum p (D.traceAp : ℤ_[p]) D.extractedCoordF (n + 1) =
      ((D.baseRankMinusOne + 1) + jumpCorankSum p (D.traceAp : ℤ_[p]) D.extractedCoordF n) + _
    rw [jumpCorankSum_succ]
    omega

/-- **Exact Equivalence: Power-Series Divisibility `HasLayerCorankJump` $\iff$ Strict Selmer Corank Increase**:
For every layer $j \ge 1$, `HasLayerCorankJump` holds at layer $j$ **if and only if** the actual
Selmer corank `D.selmerCorank` strictly increases from layer $j - 1$ to layer $j$. -/
theorem RelaxedCyclotomicControlTower.selmerCorank_gt_iff_hasLayerCorankJump
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (j : ℕ) (hj : 1 ≤ j) :
    D.selmerCorank (j - 1) < D.selmerCorank j ↔
      HasLayerCorankJump p (D.traceAp : ℤ_[p]) D.extractedCoordF j := by
  open scoped Classical in
  rw [D.selmerCorank_step j hj]
  have hp : p.Prime := Fact.out
  have hpos : 0 < (p - 1) * p ^ (j - 1) :=
    Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => Nat.lt_add_of_pos_right hpos⟩
  · exact ⟨fun hlt => absurd hlt (by simp), fun hh => absurd hh h⟩

end SelmerCorankJumpDetection

section DerivedHigherFittingAndWildThreeTowerTheorems

/-! ## Section 4. Derived Higher Fitting Ideals over $R_n$, Wild $p = 3$ Single Selmer-Corank Jump, and Post-Jump Mod-$3$ Selmer Quotient Dimensions -/

/-- Canonical finite presentation of $X_n = D.\operatorname{SelmerDual}\, n$ over the concrete
cyclotomic quotient ring $R_n = \operatorname{CyclotomicLayerRing}\, p\, n$ ($n \ge 1$),
derived directly from Pollack's relaxed control sequence without assuming a split presentation. -/
def RelaxedCyclotomicControlTower.derivedPresentation
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) (hn : 1 ≤ n) :
    ModulePresentation (CyclotomicLayerRing p n) (D.SelmerDual n) where
  rows := 1 + D.baseRankMinusOne
  cols := 2 + D.baseRankMinusOne
  mat := D.selmerRelMatrix n
  equivCoker := D.derivedSplitPresentation n hn

/-- **Derived All-Order Higher Fitting Ideal Theorem over $R_n = \mathbb{Z}_p\llbracket X \rrbracket \mathbin{\!/\!} (X N_n)$**:
From Pollack's relaxed control exact sequence for $W$ over $K_n$, every $k$-th Fitting ideal
($k \ge 0$) of $X_n = \operatorname{Sel}_{p^\infty}(W / K_n)^\vee$ over `CyclotomicLayerRing p n`
is determined unconditionally without Kato's Euler system and without assuming a split presentation. -/
theorem RelaxedCyclotomicControlTower.derivedHigherFitting_decomposition
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (D : RelaxedCyclotomicControlTower W p) (n : ℕ) (hn : 1 ≤ n) :
    let tn := cyclotomicLayerProj p n PowerSeries.X
    let u1n := cyclotomicLayerProj p n
      (towerRecurrenceU p (D.traceAp : ℤ_[p]) D.extractedCoordF n)
    let u2n := cyclotomicLayerProj p n
      (towerCyclo p n * towerRecurrenceU p (D.traceAp : ℤ_[p]) D.extractedCoordF (n - 1))
    fittingIdeal 0 (D.derivedPresentation n hn) =
      Ideal.span {tn ^ (D.baseRankMinusOne + 1) * u1n, tn ^ (D.baseRankMinusOne + 1) * u2n} ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ D.baseRankMinusOne →
      fittingIdeal k (D.derivedPresentation n hn) =
        Ideal.span {tn ^ (D.baseRankMinusOne + 1 - k)}) ∧
    (∀ k : ℕ, D.baseRankMinusOne + 1 ≤ k →
      fittingIdeal k (D.derivedPresentation n hn) = ⊤) :=
  positiveRank_higherFitting_decomposition D.baseRankMinusOne _ _ _

/-- **Wild $p = 3$ ($a_3(W) = \pm 3$) Single Selmer-Corank Jump Theorem on $X_n = \operatorname{Sel}_{3^\infty}(W / K_n)^\vee$**:
1. Odd layers never increase the Selmer corank: `D.selmerCorank (2 * k + 1) = D.selmerCorank (2 * k)` for all $k \ge 0$.
2. Across the **entire infinite cyclotomic tower** $\{K_n\}_{n \ge 0}$, **at most one layer $j \ge 1$**
   satisfies `D.selmerCorank (j - 1) < D.selmerCorank j`, and any such layer is even with
   $\operatorname{ord}_X(\overline{f}) = 2 q_j$.
3. If the unique jump occurs at layer $2 k$ ($k \ge 1$), then for **every** $n \ge 2 k$, the
   Selmer corank stabilizes permanently at `(D.baseRankMinusOne + 1) + 2 * 3 ^ (2 * k - 1)`. -/
theorem RelaxedCyclotomicControlTower.wild_three_selmerCorank_single_jump
    {W : WeierstrassCurve ℚ} [W.IsElliptic] :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∀ (D : RelaxedCyclotomicControlTower W 3),
      (D.traceAp = 3 ∨ D.traceAp = -3) →
      (∀ k : ℕ, D.selmerCorank (2 * k + 1) = D.selmerCorank (2 * k)) ∧
      (∀ j : ℕ, 1 ≤ j → D.selmerCorank (j - 1) < D.selmerCorank j →
        Even j ∧
          (PowerSeries.map (PadicInt.toZMod (p := 3)) D.extractedCoordF).order =
            ((2 * wildTowerDeg 3 j : ℕ) : ℕ∞)) ∧
      (∀ j₁ j₂ : ℕ, 1 ≤ j₁ → 1 ≤ j₂ →
        D.selmerCorank (j₁ - 1) < D.selmerCorank j₁ →
        D.selmerCorank (j₂ - 1) < D.selmerCorank j₂ → j₁ = j₂) ∧
      (∀ j n : ℕ, 1 ≤ j → j ≤ n → D.selmerCorank (j - 1) < D.selmerCorank j →
        D.selmerCorank n = (D.baseRankMinusOne + 1) + 2 * 3 ^ (j - 1)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro D htrace
  open scoped Classical in
  have heps : ∃ eps : (ℤ_[3])ˣ, (D.traceAp : ℤ_[3]) = (3 : ℤ_[3]) * eps.val := by
    rcases htrace with h3 | hm3
    · refine ⟨1, ?_⟩
      rw [h3]; norm_num
    · refine ⟨-1, ?_⟩
      rw [hm3]; push_cast; ring
  obtain ⟨eps, heps_eq⟩ := heps
  obtain ⟨hno_odd, heven_ord, huniq⟩ := wild_three_single_jump_theorem eps D.extractedCoordF
  rw [← heps_eq] at hno_odd heven_ord huniq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hstep := D.selmerCorank_step (2 * k + 1) (by omega)
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hnot := hno_odd (2 * k + 1) hodd
    simp only [Nat.add_sub_cancel, hnot, ↓reduceIte, add_zero] at hstep
    exact hstep
  · intro j hj hlt
    exact heven_ord j ((D.selmerCorank_gt_iff_hasLayerCorankJump j hj).mp hlt)
  · intro j₁ j₂ hj₁ hj₂ hlt₁ hlt₂
    exact huniq j₁ j₂
      ((D.selmerCorank_gt_iff_hasLayerCorankJump j₁ hj₁).mp hlt₁)
      ((D.selmerCorank_gt_iff_hasLayerCorankJump j₂ hj₂).mp hlt₂)
  · intro j n hj hjn hlt
    have hj_jump : HasLayerCorankJump 3 (D.traceAp : ℤ_[3]) D.extractedCoordF j :=
      (D.selmerCorank_gt_iff_hasLayerCorankJump j hj).mp hlt
    rw [D.selmerCorank_eq_sum_jumps n]
    have hfilt : (Finset.Icc 1 n).filter
        (HasLayerCorankJump 3 (D.traceAp : ℤ_[3]) D.extractedCoordF) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hi_jump⟩
        exact huniq i j hi_jump hj_jump
      · rintro rfl
        exact ⟨⟨hj, hjn⟩, hj_jump⟩
    rw [hfilt, Finset.sum_singleton]

end DerivedHigherFittingAndWildThreeTowerTheorems

end TruthMines.SupersingularPositiveRankJumpAndBsd
