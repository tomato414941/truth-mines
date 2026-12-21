module

public import TruthMines.CFILinearSymmetricIPS.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs

/-!
# Bounded-Depth Symmetric Ideal Proof System (`sym-IPS_LIN` and `sym-IPS_LIN'`)

Definitions of circuit depth on `AlgebraicCircuit`, the non-Boolean axiom linear symmetric Ideal
Proof System `Γ-sym-IPS_LIN'` (extending `Γ-sym-IPS_LIN` by requiring individual degree at most `1`
only in each non-Boolean axiom placeholder while allowing arbitrary non-linear dependence on input
variables and Boolean axiom placeholders, with no multilinearity or semantic degree restriction),
its strictly broader primary-placeholder projection `IsSymProjectedPrimaryRefutation`, and the
`(Sym_n × Sym_n)`-invariant bipartite bijection-trace polynomial equation system `bijTraceAxiom r`
(`n = 2^{r + 1}`, `k = 2^r`) over `ℚ`, following:

* Anuj Dawar, Erich Grädel, Leon Kullmann, and Benedikt Pago,
  *Symmetric Proofs in the Ideal Proof System*, MFCS 2025, LIPIcs vol. 345,
  pp. 40:1–40:18 (full version `arXiv:2504.16820`), Definitions 1, 3, and 4.
* Anuj Dawar, Prateek Dwivedi, Benedikt Pago, and Tim Seppelt,
  *Depth Hierarchies for Symmetric Algebraic Circuits*, `arXiv:2611.23541` (November 2026),
  Section 1.3.
* Michael A. Forbes, Amir Shpilka, Iddo Tzameret, and Avi Wigderson,
  *Proof Complexity Lower Bounds from Algebraic Circuit Complexity*, Theory of Computing
  17(10):1–88, 2021; Amik Raj Behera, Nutan Limaye, Varun Ramanathan, and Srikanth Srinivasan,
  *New Bounds for the Ideal Proof System in Positive Characteristic*, `arXiv:2506.16397`,
  Definition 1.1 (`IPS_LIN'`).
-/

@[expose] public section

namespace TruthMines.BoundedDepthSymmetricIPS

open TruthMines.CFILinearSymmetricIPS

/-! ## 1. Circuit depth on `AlgebraicCircuit` -/

/-- Depth of a gate `g` in an `AlgebraicCircuit C`: longest directed wire path from an input
gate (`0` at input/constant gates, `1 + max_{u ∈ inChildren g} gateDepth u` at internal gates). -/
noncomputable def gateDepth {Z F : Type*} (C : AlgebraicCircuit Z F) : C.Gate → ℕ :=
  C.wires_wf.fix fun g rec =>
    (C.inChildren g).attach.sup fun u =>
      rec u.1 ((C.mem_inChildren u.1 g).mp u.2) + 1

/-- Unfolding equation for `gateDepth` at any gate `g`. -/
theorem gateDepth_eq {Z F : Type*} (C : AlgebraicCircuit Z F) (g : C.Gate) :
    gateDepth C g =
      (C.inChildren g).attach.sup fun u => gateDepth C u.1 + 1 :=
  C.wires_wf.fix_eq _ g

lemma gateDepth_lt_of_wire {Z F : Type*} (C : AlgebraicCircuit Z F)
    {u g : C.Gate} (h : (u, g) ∈ C.wires) :
    gateDepth C u < gateDepth C g := by
  have hmem : u ∈ C.inChildren g := (C.mem_inChildren u g).mpr h
  rw [gateDepth_eq C g]
  have hle : gateDepth C u + 1 ≤
      (C.inChildren g).attach.sup (fun w => gateDepth C w.1 + 1) :=
    Finset.le_sup (f := fun w : {x // x ∈ C.inChildren g} => gateDepth C w.1 + 1)
      (Finset.mem_attach _ ⟨u, hmem⟩)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle

/-- The depth of an `AlgebraicCircuit C` is the longest directed wire path ending at `C.output`. -/
noncomputable def circuitDepth {Z F : Type*} (C : AlgebraicCircuit Z F) : ℕ :=
  gateDepth C C.output

/-! ## 2. `Γ-sym-IPS_LIN'` and projected primary-placeholder linearity -/

/-- `P(x, y) ∈ F[X ⊎ Y]` satisfies the `IPS_LIN'` placeholder-degree condition with respect to
Boolean-axiom indicator `isBoolAxiom : Y → Bool` (Forbes–Shpilka–Tzameret–Wigderson 2021;
Behera–Limaye–Ramanathan–Srinivasan 2025, Definition 1.1) if `P(x, 0) = 0` and `P` has individual
degree at most `1` in every non-Boolean axiom placeholder `y` (`isBoolAxiom y = false`), while
allowing arbitrary degree in `X` and in all Boolean axiom placeholders (`isBoolAxiom y = true`). -/
def IsIPSLIN1 {X Y F : Type*} [CommRing F]
    (isBoolAxiom : Y → Bool) (P : MvPolynomial (X ⊕ Y) F) : Prop :=
  evalZeroY P = 0 ∧ ∀ y : Y, isBoolAxiom y = false → P.degreeOf (Sum.inr y) ≤ 1

private lemma degreeOf_inr_rename_inl {X Y F : Type*} [CommRing F]
    (y : Y) (q : MvPolynomial X F) :
    (MvPolynomial.rename (Sum.inl : X → X ⊕ Y) q).degreeOf (Sum.inr y) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a =>
      rw [MvPolynomial.rename_C, MvPolynomial.degreeOf_C]
  | add p₁ p₂ h₁ h₂ =>
      have hle := MvPolynomial.degreeOf_add_le (Sum.inr y)
        (MvPolynomial.rename Sum.inl p₁) (MvPolynomial.rename Sum.inl p₂)
      rw [map_add]
      omega
  | mul_X p x hp =>
      rw [map_mul, MvPolynomial.rename_X,
          MvPolynomial.degreeOf_mul_X_of_ne _ (by nofun), hp]

/-- Every `y`-linear polynomial (`IPS_LIN`) satisfies `IsIPSLIN1` for any Boolean-axiom split. -/
lemma isIPSLIN1_of_isYLinear {X Y F : Type*} [Fintype Y] [CommRing F]
    (isBoolAxiom : Y → Bool) {P : MvPolynomial (X ⊕ Y) F} (hP : IsYLinear P) :
    IsIPSLIN1 isBoolAxiom P := by
  classical
  rcases hP with ⟨g, rfl⟩
  refine ⟨by simp [evalZeroY], fun y _ => ?_⟩
  refine le_trans (MvPolynomial.degreeOf_sum_le (Sum.inr y) Finset.univ _) ?_
  rw [Finset.sup_le_iff]
  intro y' _
  rw [mul_comm]
  by_cases hy : y = y'
  · subst hy
    have hle := MvPolynomial.degreeOf_mul_X_self (Sum.inr y) (MvPolynomial.rename Sum.inl (g y))
    rw [degreeOf_inr_rename_inl] at hle
    exact hle
  · have hne : (Sum.inr y : X ⊕ Y) ≠ Sum.inr y' := fun h => hy (Sum.inr.inj h)
    rw [MvPolynomial.degreeOf_mul_X_of_ne _ hne, degreeOf_inr_rename_inl]
    exact Nat.zero_le 1

/-- `C` is a `Γ`-symmetric `IPS_LIN'` refutation of `axioms : Y → F[X]` with respect to
Boolean-axiom indicator `isBoolAxiom : Y → Bool` (individual degree at most `1` in every
non-Boolean axiom placeholder, with arbitrary non-linear dependence on `X` and Boolean axiom
placeholders, and no multilinearity or semantic degree restriction). -/
structure IsSymIPSLIN1Refutation {X Y F Γ : Type*} [CommRing F]
    (axioms : Y → MvPolynomial X F) (isBoolAxiom : Y → Bool)
    (actX : Γ → X → X) (actY : Γ → Y → Y)
    (C : AlgebraicCircuit (X ⊕ Y) F) : Prop where
  equivariant : ∀ (π : Γ) (y : Y),
    MvPolynomial.rename (actX π) (axioms y) = axioms (actY π y)
  certificate : IsIPSCertificate axioms C.eval
  ipsLin1 : IsIPSLIN1 isBoolAxiom C.eval
  symmetric : ∀ π : Γ, C.ExtendsToAutomorphism (Sum.map (actX π) (actY π))

/-- Every `Γ`-symmetric `y`-linear IPS refutation (`Γ-sym-IPS_LIN`) is a `Γ`-symmetric
`IPS_LIN'` refutation (`Γ-sym-IPS_LIN'`). -/
lemma IsSymLinearIPSRefutation.toIPSLIN1 {X Y F Γ : Type*}
    [Fintype Y] [CommRing F]
    {axioms : Y → MvPolynomial X F} {isBoolAxiom : Y → Bool}
    {actX : Γ → X → X} {actY : Γ → Y → Y}
    {C : AlgebraicCircuit (X ⊕ Y) F}
    (hC : IsSymLinearIPSRefutation axioms actX actY C) :
    IsSymIPSLIN1Refutation axioms isBoolAxiom actX actY C where
  equivariant := hC.equivariant
  certificate := hC.certificate
  ipsLin1 := isIPSLIN1_of_isYLinear isBoolAxiom hC.yLinear
  symmetric := hC.symmetric

/-- Projection `P(x; y) ↦ P(x; y₀, 0)` keeping placeholder `y₀` as `Sum.inr ()` and setting
all other placeholders `y ≠ y₀` to `0`. -/
noncomputable def restrictToPrimaryPlaceholder {X Y F : Type*} [DecidableEq Y] [CommRing F]
    (y₀ : Y) : MvPolynomial (X ⊕ Y) F →ₐ[F] MvPolynomial (X ⊕ Unit) F :=
  MvPolynomial.aeval (Sum.elim
    (fun x => MvPolynomial.X (Sum.inl x))
    (fun y => if y = y₀ then MvPolynomial.X (Sum.inr ()) else 0))

/-- Projected primary-placeholder linearity at `y₀ ∈ Y`: after setting all auxiliary placeholders
`y ≠ y₀` to `0`, the projected polynomial `P(x; y₀, 0)` is homogeneous of degree `1` in `y₀`.
This condition is strictly broader than `IsIPSLIN1` (it permits arbitrary products involving
auxiliary non-Boolean placeholders `y ≠ y₀` that vanish at `y = 0`), and serves as the target
class for our cycle-indistinguishability lower bound. -/
def IsProjectedPrimaryLinear {X Y F : Type*} [DecidableEq Y] [CommRing F]
    (y₀ : Y) (P : MvPolynomial (X ⊕ Y) F) : Prop :=
  ∃ g : MvPolynomial X F,
    restrictToPrimaryPlaceholder y₀ P =
      MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl g

/-- Every `IPS_LIN'` polynomial `P` satisfies `IsProjectedPrimaryLinear y₀ P` at any non-Boolean
placeholder `y₀` (`isBoolAxiom y₀ = false`). -/
lemma isProjectedPrimaryLinear_of_isIPSLIN1 {X Y F : Type*} [DecidableEq Y] [CommRing F]
    {isBoolAxiom : Y → Bool} {y₀ : Y} {P : MvPolynomial (X ⊕ Y) F}
    (hP : IsIPSLIN1 isBoolAxiom P) (hy₀ : isBoolAxiom y₀ = false) :
    IsProjectedPrimaryLinear y₀ P := by
  classical
  let projX : ((X ⊕ Y) →₀ ℕ) → (X →₀ ℕ) :=
    fun m => m.comapDomain Sum.inl Sum.inl_injective.injOn
  have hmap_inl : ∀ (m : (X ⊕ Y) →₀ ℕ) (x : X),
      ((projX m).mapDomain (Sum.inl : X → X ⊕ Y)) (Sum.inl x) = m (Sum.inl x) := by
    intro m x
    rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    simp [projX]
  have hmap_inr : ∀ (m : (X ⊕ Y) →₀ ℕ) (y : Y),
      ((projX m).mapDomain (Sum.inl : X → X ⊕ Y)) (Sum.inr y) = 0 := by
    intro m y
    refine Finsupp.mapDomain_of_notMem_range (projX m) (Sum.inr y) ?_
    rintro ⟨x, hx⟩
    cases hx
  have hren_id : ∀ q : MvPolynomial X F,
      (restrictToPrimaryPlaceholder (Y := Y) (F := F) y₀) (MvPolynomial.rename Sum.inl q) =
        MvPolynomial.rename Sum.inl q := by
    intro q
    change ((restrictToPrimaryPlaceholder y₀).comp (MvPolynomial.rename Sum.inl)) q =
      (MvPolynomial.rename Sum.inl) q
    congr 1
    refine MvPolynomial.algHom_ext fun x => ?_
    simp [restrictToPrimaryPlaceholder]
  let S₁ : Finset ((X ⊕ Y) →₀ ℕ) :=
    P.support.filter fun m => (∀ y : Y, y ≠ y₀ → m (Sum.inr y) = 0) ∧ m (Sum.inr y₀) = 1
  let S₀ : Finset ((X ⊕ Y) →₀ ℕ) :=
    P.support.filter fun m => (∀ y : Y, y ≠ y₀ → m (Sum.inr y) = 0) ∧ m (Sum.inr y₀) = 0
  let g₁ : MvPolynomial X F :=
    ∑ m ∈ S₁, MvPolynomial.monomial (projX m) (P.coeff m)
  let g₀ : MvPolynomial X F :=
    ∑ m ∈ S₀, MvPolynomial.monomial (projX m) (P.coeff m)
  have hdeg_le : ∀ m ∈ P.support, m (Sum.inr y₀) ≤ 1 :=
    MvPolynomial.degreeOf_le_iff.mp (hP.2 y₀ hy₀)
  have hterm : ∀ m ∈ P.support,
      (restrictToPrimaryPlaceholder y₀) (MvPolynomial.monomial m (P.coeff m)) =
        (if m ∈ S₀ then
          MvPolynomial.rename Sum.inl (MvPolynomial.monomial (projX m) (P.coeff m))
         else 0) +
        (if m ∈ S₁ then
          MvPolynomial.X (Sum.inr ()) *
            MvPolynomial.rename Sum.inl (MvPolynomial.monomial (projX m) (P.coeff m))
         else 0) := by
    intro m hm
    by_cases hall : ∀ y : Y, y ≠ y₀ → m (Sum.inr y) = 0
    · have hm_le : m (Sum.inr y₀) ≤ 1 := hdeg_le m hm
      rcases (by omega : m (Sum.inr y₀) = 0 ∨ m (Sum.inr y₀) = 1) with hm0 | hm1
      · have hmem0 : m ∈ S₀ := Finset.mem_filter.mpr ⟨hm, hall, hm0⟩
        have hnot1 : m ∉ S₁ := by simp [S₁, hm0]
        have hm_eq : (projX m).mapDomain Sum.inl = m := by
          ext z
          cases z with
          | inl x => exact hmap_inl m x
          | inr y =>
              rw [hmap_inr m y]
              by_cases hy : y = y₀
              · subst hy; exact hm0.symm
              · exact (hall y hy).symm
        have hmon : MvPolynomial.monomial m (P.coeff m) =
            MvPolynomial.rename Sum.inl
              (MvPolynomial.monomial (projX m) (P.coeff m)) := by
          rw [MvPolynomial.rename_monomial, hm_eq]
        rw [hmon, hren_id]
        simp only [hmem0, hnot1, ↓reduceIte, add_zero]
      · have hmem1 : m ∈ S₁ := Finset.mem_filter.mpr ⟨hm, hall, hm1⟩
        have hnot0 : m ∉ S₀ := by simp [S₀, hm1]
        have hm_eq :
            Finsupp.single (Sum.inr y₀) 1 + (projX m).mapDomain Sum.inl = m := by
          ext z
          cases z with
          | inl x => simp [hmap_inl m x]
          | inr y =>
              simp only [Finsupp.add_apply, hmap_inr m y, add_zero]
              by_cases hy : y = y₀
              · subst hy; simp [hm1]
              · have hne : (Sum.inr y : X ⊕ Y) ≠ Sum.inr y₀ := fun h => hy (Sum.inr.inj h)
                rw [Finsupp.single_eq_of_ne hne, hall y hy]
        have hmon : MvPolynomial.monomial m (P.coeff m) =
            MvPolynomial.X (Sum.inr y₀) *
              MvPolynomial.rename Sum.inl
                (MvPolynomial.monomial (projX m) (P.coeff m)) := by
          rw [MvPolynomial.rename_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
              hm_eq, one_mul]
        have hXy₀ :
            (restrictToPrimaryPlaceholder (X := X) (F := F) y₀) (MvPolynomial.X (Sum.inr y₀)) =
              MvPolynomial.X (Sum.inr ()) := by
          simp [restrictToPrimaryPlaceholder]
        rw [hmon, map_mul, hXy₀, hren_id]
        simp only [hnot0, hmem1, ↓reduceIte, zero_add]
    · push Not at hall
      rcases hall with ⟨y, hyne, hmy⟩
      have hnot0 : m ∉ S₀ := fun h => hmy ((Finset.mem_filter.mp h).2.1 y hyne)
      have hnot1 : m ∉ S₁ := fun h => hmy ((Finset.mem_filter.mp h).2.1 y hyne)
      let k := m (Sum.inr y)
      have hle_m : Finsupp.single (Sum.inr y) k ≤ m := by
        intro z
        by_cases hz : z = Sum.inr y
        · subst hz; simp [k]
        · rw [Finsupp.single_eq_of_ne hz]; exact Nat.zero_le _
      let m' := m - Finsupp.single (Sum.inr y) k
      have hm_split : Finsupp.single (Sum.inr y) k + m' = m :=
        add_tsub_cancel_of_le hle_m
      have hmon : MvPolynomial.monomial m (P.coeff m) =
          (MvPolynomial.X (Sum.inr y)) ^ k *
            MvPolynomial.monomial m' (P.coeff m) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, hm_split, one_mul]
      have hXy :
          (restrictToPrimaryPlaceholder (X := X) (F := F) y₀) (MvPolynomial.X (Sum.inr y)) = 0 := by
        simp [restrictToPrimaryPlaceholder, hyne]
      rw [hmon, map_mul, map_pow, hXy, zero_pow hmy, zero_mul]
      simp only [hnot0, hnot1, ↓reduceIte, add_zero]
  have hdecomp :
      restrictToPrimaryPlaceholder y₀ P =
        MvPolynomial.rename Sum.inl g₀ +
          MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl g₁ := by
    have hS0 : P.support.filter (fun m => m ∈ S₀) = S₀ := by
      ext m; simp [S₀]
    have hS1 : P.support.filter (fun m => m ∈ S₁) = S₁ := by
      ext m; simp [S₁]
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter, hS0]
      dsimp only [g₀]
      rw [map_sum]
    · rw [← Finset.sum_filter, hS1]
      dsimp only [g₁]
      rw [map_sum, Finset.mul_sum]
  let evalUnitZero : MvPolynomial (X ⊕ Unit) F →ₐ[F] MvPolynomial X F :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => 0))
  have hcomp_zero :
      evalUnitZero.comp (restrictToPrimaryPlaceholder y₀) = evalZeroY := by
    refine MvPolynomial.algHom_ext fun z => ?_
    cases z with
    | inl x => simp [evalUnitZero, restrictToPrimaryPlaceholder, evalZeroY]
    | inr y =>
        by_cases hy : y = y₀ <;>
          simp [hy, evalUnitZero, restrictToPrimaryPlaceholder, evalZeroY]
  have hcomp_inl :
      evalUnitZero.comp (MvPolynomial.rename (Sum.inl : X → X ⊕ Unit)) =
        AlgHom.id F (MvPolynomial X F) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp [evalUnitZero]
  have hg₀_zero : g₀ = 0 := by
    have h0 : evalUnitZero (restrictToPrimaryPlaceholder y₀ P) = evalZeroY P :=
      AlgHom.congr_fun hcomp_zero P
    rw [hP.1] at h0
    rw [hdecomp, map_add, map_mul] at h0
    have hX0 : evalUnitZero (MvPolynomial.X (Sum.inr ())) = 0 := by simp [evalUnitZero]
    have hg0_eval : evalUnitZero (MvPolynomial.rename Sum.inl g₀) = g₀ :=
      AlgHom.congr_fun hcomp_inl g₀
    rw [hX0, hg0_eval, zero_mul, add_zero] at h0
    exact h0
  refine ⟨g₁, ?_⟩
  rw [hdecomp, hg₀_zero, map_zero, zero_add]

/-- `C` is a `Γ`-symmetric refutation of `axioms : Y → F[X]` satisfying projected
primary-placeholder linearity at a `Γ`-fixed placeholder `y₀ ∈ Y` (a strictly broader class than
`IsSymIPSLIN1Refutation`, allowing arbitrary products of auxiliary placeholders `y ≠ y₀`). -/
structure IsSymProjectedPrimaryRefutation {X Y F Γ : Type*} [DecidableEq Y] [CommRing F]
    (axioms : Y → MvPolynomial X F) (y₀ : Y)
    (actX : Γ → X → X) (actY : Γ → Y → Y)
    (C : AlgebraicCircuit (X ⊕ Y) F) : Prop where
  equivariant : ∀ (π : Γ) (y : Y),
    MvPolynomial.rename (actX π) (axioms y) = axioms (actY π y)
  fixed_primary : ∀ π : Γ, actY π y₀ = y₀
  certificate : IsIPSCertificate axioms C.eval
  projectedLinear : IsProjectedPrimaryLinear y₀ C.eval
  symmetric : ∀ π : Γ, C.ExtendsToAutomorphism (Sum.map (actX π) (actY π))

/-- Every `Γ`-symmetric `IPS_LIN'` refutation with a `Γ`-fixed non-Boolean primary axiom `y₀`
is a `Γ`-symmetric projected-primary-linear refutation. -/
lemma IsSymIPSLIN1Refutation.toProjectedPrimary {X Y F Γ : Type*}
    [DecidableEq Y] [CommRing F]
    {axioms : Y → MvPolynomial X F} {isBoolAxiom : Y → Bool} {y₀ : Y}
    {actX : Γ → X → X} {actY : Γ → Y → Y}
    {C : AlgebraicCircuit (X ⊕ Y) F}
    (hC : IsSymIPSLIN1Refutation axioms isBoolAxiom actX actY C)
    (hfix : ∀ π : Γ, actY π y₀ = y₀)
    (hy₀ : isBoolAxiom y₀ = false) :
    IsSymProjectedPrimaryRefutation axioms y₀ actX actY C where
  equivariant := hC.equivariant
  fixed_primary := hfix
  certificate := hC.certificate
  projectedLinear := isProjectedPrimaryLinear_of_isIPSLIN1 hC.ipsLin1 hy₀
  symmetric := hC.symmetric

/-! ## 3. The `(Sym_n × Sym_n)`-invariant bipartite bijection-trace system `bijTraceAxiom r` -/

/-- Bipartite matrix variables `(U, V)` of dimension `n × n`:
* `(false, i, j)` represents `U_{i, j}`,
* `(true, j, i)` represents `V_{j, i}`. -/
abbrev BipVar (n : ℕ) : Type :=
  Bool × Fin n × Fin n

/-- The bipartite matrix symmetry group `Γ_n = Sym_n × Sym_n`. -/
abbrev BipSymGroup (n : ℕ) : Type :=
  Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

/-- Action of `(σ, τ) ∈ Sym_n × Sym_n` on `(U, V)` via `U ↦ P_σ U P_τ^T` and
`V ↦ P_τ V P_σ^T`. -/
def bipActVar {n : ℕ} (π : BipSymGroup n) : BipVar n → BipVar n
  | (false, i, j) => (false, π.1 i, π.2 j)
  | (true, j, i) => (true, π.2 j, π.1 i)

/-- Ordered pairs of distinct indices in `Fin n`. -/
abbrev DistinctFinPair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≠ p.2}

/-- Axiom index set for the `n × n` bipartite bijection-trace polynomial system:
* `.trace`: the degree-`2 k` trace equation `Tr((U V)^k) + 1 = 0`,
* `.uRow i`, `.vRow j`, `.uCol j`, `.vCol i`: row and column sum-to-`1` bijection equations,
* `.uRowOrth`, `.vRowOrth`, `.uColOrth`, `.vColOrth`: pairwise orthogonality equations,
* `.uBool i j`, `.vBool j i`: Boolean axioms `x^2 - x = 0`. -/
inductive BijTraceAxiomIdx (n : ℕ)
  | trace : BijTraceAxiomIdx n
  | uRow (i : Fin n) : BijTraceAxiomIdx n
  | vRow (j : Fin n) : BijTraceAxiomIdx n
  | uCol (j : Fin n) : BijTraceAxiomIdx n
  | vCol (i : Fin n) : BijTraceAxiomIdx n
  | uRowOrth (i : Fin n) (p : DistinctFinPair n) : BijTraceAxiomIdx n
  | vRowOrth (j : Fin n) (p : DistinctFinPair n) : BijTraceAxiomIdx n
  | uColOrth (j : Fin n) (p : DistinctFinPair n) : BijTraceAxiomIdx n
  | vColOrth (i : Fin n) (p : DistinctFinPair n) : BijTraceAxiomIdx n
  | uBool (i j : Fin n) : BijTraceAxiomIdx n
  | vBool (j i : Fin n) : BijTraceAxiomIdx n
  deriving DecidableEq

/-- Indicator distinguishing the Boolean axioms (`x^2 - x = 0`) of `BijTraceAxiomIdx n`
from the problem axioms (`.trace` and the row/column bijection and orthogonality axioms), as in
`IPS_LIN'` (Forbes–Shpilka–Tzameret–Wigderson 2021; Behera–Limaye–Ramanathan–Srinivasan 2025,
Definition 1.1). -/
def BijTraceAxiomIdx.isBool {n : ℕ} : BijTraceAxiomIdx n → Bool
  | .uBool _ _ => true
  | .vBool _ _ => true
  | _ => false

abbrev BijTraceIdxSum (n : ℕ) : Type :=
  Unit ⊕
  (Fin 4 × Fin n) ⊕
  (Fin 4 × Fin n × DistinctFinPair n) ⊕
  (Fin 2 × Fin n × Fin n)

def bijTraceIdxEquiv (n : ℕ) : BijTraceAxiomIdx n ≃ BijTraceIdxSum n where
  toFun
    | .trace => Sum.inl ()
    | .uRow i => Sum.inr (Sum.inl (0, i))
    | .vRow j => Sum.inr (Sum.inl (1, j))
    | .uCol j => Sum.inr (Sum.inl (2, j))
    | .vCol i => Sum.inr (Sum.inl (3, i))
    | .uRowOrth i p => Sum.inr (Sum.inr (Sum.inl (0, i, p)))
    | .vRowOrth j p => Sum.inr (Sum.inr (Sum.inl (1, j, p)))
    | .uColOrth j p => Sum.inr (Sum.inr (Sum.inl (2, j, p)))
    | .vColOrth i p => Sum.inr (Sum.inr (Sum.inl (3, i, p)))
    | .uBool i j => Sum.inr (Sum.inr (Sum.inr (0, i, j)))
    | .vBool j i => Sum.inr (Sum.inr (Sum.inr (1, j, i)))
  invFun
    | Sum.inl () => .trace
    | Sum.inr (Sum.inl (0, i)) => .uRow i
    | Sum.inr (Sum.inl (1, j)) => .vRow j
    | Sum.inr (Sum.inl (2, j)) => .uCol j
    | Sum.inr (Sum.inl (3, i)) => .vCol i
    | Sum.inr (Sum.inr (Sum.inl (0, i, p))) => .uRowOrth i p
    | Sum.inr (Sum.inr (Sum.inl (1, j, p))) => .vRowOrth j p
    | Sum.inr (Sum.inr (Sum.inl (2, j, p))) => .uColOrth j p
    | Sum.inr (Sum.inr (Sum.inl (3, i, p))) => .vColOrth i p
    | Sum.inr (Sum.inr (Sum.inr (0, i, j))) => .uBool i j
    | Sum.inr (Sum.inr (Sum.inr (1, j, i))) => .vBool j i
  left_inv y := by cases y <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨t, a⟩ | ⟨t, a, p⟩ | ⟨t, a, b⟩
    · rfl
    · fin_cases t <;> rfl
    · fin_cases t <;> rfl
    · fin_cases t <;> rfl

instance (n : ℕ) : Fintype (BijTraceAxiomIdx n) :=
  Fintype.ofEquiv (BijTraceIdxSum n) (bijTraceIdxEquiv n).symm

/-- Lifted action of `(σ, τ) ∈ Sym_n × Sym_n` on `BijTraceAxiomIdx n`. -/
def bijTraceActAxiom {n : ℕ} (π : BipSymGroup n) :
    BijTraceAxiomIdx n → BijTraceAxiomIdx n
  | .trace => .trace
  | .uRow i => .uRow (π.1 i)
  | .vRow j => .vRow (π.2 j)
  | .uCol j => .uCol (π.2 j)
  | .vCol i => .vCol (π.1 i)
  | .uRowOrth i p => .uRowOrth (π.1 i) ⟨(π.2 p.1.1, π.2 p.1.2), π.2.injective.ne p.2⟩
  | .vRowOrth j p => .vRowOrth (π.2 j) ⟨(π.1 p.1.1, π.1 p.1.2), π.1.injective.ne p.2⟩
  | .uColOrth j p => .uColOrth (π.2 j) ⟨(π.1 p.1.1, π.1 p.1.2), π.1.injective.ne p.2⟩
  | .vColOrth i p => .vColOrth (π.1 i) ⟨(π.2 p.1.1, π.2 p.1.2), π.2.injective.ne p.2⟩
  | .uBool i j => .uBool (π.1 i) (π.2 j)
  | .vBool j i => .vBool (π.2 j) (π.1 i)

/-- Symbolic variable matrix `U = (U_{i, j})_{i, j ∈ Fin n}` over `ℚ[BipVar n]`. -/
noncomputable def uVarMat (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (BipVar n) ℚ) :=
  fun i j => MvPolynomial.X (false, i, j)

/-- Symbolic variable matrix `V = (V_{j, i})_{j, i ∈ Fin n}` over `ℚ[BipVar n]`. -/
noncomputable def vVarMat (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (BipVar n) ℚ) :=
  fun j i => MvPolynomial.X (true, j, i)

/-- Iterated matrix squaring `uvPowSq n t = (U V)^{2^t}` over `ℚ[BipVar n]`. -/
noncomputable def uvPowSq (n : ℕ) : ℕ → Matrix (Fin n) (Fin n) (MvPolynomial (BipVar n) ℚ)
  | 0 => uVarMat n * vVarMat n
  | t + 1 => uvPowSq n t * uvPowSq n t

/-- Dimension `n(r) := 2^{r + 1}` of the `r`-th bipartite bijection-trace instance. -/
abbrev dimN (r : ℕ) : ℕ := 2 ^ (r + 1)

/-- The `(Sym_{n} × Sym_{n})`-invariant bipartite bijection-trace polynomial equation system
`bijTraceAxiom r` (`n = 2^{r + 1}`, `k = 2^r`) over `ℚ`:
* `Tr((U V)^{2^r}) + 1 = 0` (polynomial degree `2 · 2^r = n`), together with
* the functional bijection and Boolean axioms constraining `U, V ∈ {0, 1}^{n × n}` to be
  permutation matrices. -/
noncomputable def bijTraceAxiom (r : ℕ) :
    BijTraceAxiomIdx (dimN r) → MvPolynomial (BipVar (dimN r)) ℚ
  | .trace =>
      (∑ i : Fin (dimN r), uvPowSq (dimN r) r i i) + 1
  | .uRow i =>
      (∑ j : Fin (dimN r), MvPolynomial.X (false, i, j)) - 1
  | .vRow j =>
      (∑ i : Fin (dimN r), MvPolynomial.X (true, j, i)) - 1
  | .uCol j =>
      (∑ i : Fin (dimN r), MvPolynomial.X (false, i, j)) - 1
  | .vCol i =>
      (∑ j : Fin (dimN r), MvPolynomial.X (true, j, i)) - 1
  | .uRowOrth i p =>
      MvPolynomial.X (false, i, p.1.1) * MvPolynomial.X (false, i, p.1.2)
  | .vRowOrth j p =>
      MvPolynomial.X (true, j, p.1.1) * MvPolynomial.X (true, j, p.1.2)
  | .uColOrth j p =>
      MvPolynomial.X (false, p.1.1, j) * MvPolynomial.X (false, p.1.2, j)
  | .vColOrth i p =>
      MvPolynomial.X (true, p.1.1, i) * MvPolynomial.X (true, p.1.2, i)
  | .uBool i j =>
      (MvPolynomial.X (false, i, j)) ^ 2 - MvPolynomial.X (false, i, j)
  | .vBool j i =>
      (MvPolynomial.X (true, j, i)) ^ 2 - MvPolynomial.X (true, j, i)

end TruthMines.BoundedDepthSymmetricIPS
