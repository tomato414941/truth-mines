module

public import TruthMines.CFILinearSymmetricIPS.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs

/-!
# Bounded-Depth Symmetric Ideal Proof System (`sym-IPS_LIN` and `sym-IPS_LIN'`)

Definitions of circuit depth on `AlgebraicCircuit`, the primary-placeholder linear symmetric
Ideal Proof System `Γ-sym-IPS_LIN'` (extending `Γ-sym-IPS_LIN` by allowing arbitrary
non-linear dependence on auxiliary and Boolean axiom placeholders, with no multilinearity or
semantic degree restriction), and the `(Sym_n × Sym_n)`-invariant bipartite bijection-trace
polynomial equation system `bijTraceAxiom r` (`n = 2^{r + 1}`, `k = 2^r`) over `ℚ`, following:

* Anuj Dawar, Erich Grädel, Leon Kullmann, and Benedikt Pago,
  *Symmetric Proofs in the Ideal Proof System*, MFCS 2025, LIPIcs vol. 345,
  pp. 40:1–40:18 (full version `arXiv:2504.16820`), Definitions 1, 3, and 4.
* Anuj Dawar, Prateek Dwivedi, Benedikt Pago, and Tim Seppelt,
  *Depth Hierarchies for Symmetric Algebraic Circuits*, `arXiv:2611.23541` (November 2026),
  Section 1.3.
* Michael A. Forbes, Amir Shpilka, Iddo Tzameret, and Avi Wigderson,
  *Proof Complexity Lower Bounds from Algebraic Circuit Complexity*, Theory of Computing
  17(10):1–88, 2021 (`IPS_LIN` and `IPS_LIN'`).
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

lemma gateDepth_le_circuitDepth {Z F : Type*} (C : AlgebraicCircuit Z F) (g : C.Gate) :
    gateDepth C g ≤ circuitDepth C := by
  let revWire : C.Gate → C.Gate → Prop := fun a b => (b, a) ∈ C.wires
  let revTrans := Relation.TransGen revWire
  have htrans : IsTrans C.Gate revTrans := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have hirrefl : Std.Irrefl revTrans := by
    refine ⟨fun a ha => C.acyclic a ?_⟩
    have hflip : ∀ {x y : C.Gate}, revTrans x y →
        Relation.TransGen (fun u v => (u, v) ∈ C.wires) y x := by
      intro x y hxy
      induction hxy with
      | single h1 => exact Relation.TransGen.single h1
      | tail _ h2 ih => exact Relation.TransGen.head h2 ih
    exact hflip ha
  have hwf : WellFounded revTrans := Finite.wellFounded_of_trans_of_irrefl revTrans
  have hsub : WellFounded revWire :=
    Subrelation.wf (fun {_ _} h => Relation.TransGen.single h) hwf
  refine hsub.induction (C := fun a => gateDepth C a ≤ circuitDepth C) g fun a ih => ?_
  by_cases ha : a = C.output
  · subst ha; exact le_refl _
  · have hnot : ∃ v : C.Gate, (a, v) ∈ C.wires := by
      by_contra hno
      exact ha ((C.unique_output a).mp fun v hv => hno ⟨v, hv⟩)
    rcases hnot with ⟨v, hav⟩
    exact le_of_lt (Nat.lt_of_lt_of_le (gateDepth_lt_of_wire C hav) (ih v hav))

/-! ## 2. Primary-placeholder linear symmetric IPS (`Γ-sym-IPS_LIN'`) -/

/-- Projection `P(x; y) ↦ P(x; y₀, 0)` keeping placeholder `y₀` as `Sum.inr ()` and setting
all other placeholders `y ≠ y₀` to `0`. -/
noncomputable def restrictToPrimaryPlaceholder {X Y F : Type*} [DecidableEq Y] [CommRing F]
    (y₀ : Y) : MvPolynomial (X ⊕ Y) F →ₐ[F] MvPolynomial (X ⊕ Unit) F :=
  MvPolynomial.aeval (Sum.elim
    (fun x => MvPolynomial.X (Sum.inl x))
    (fun y => if y = y₀ then MvPolynomial.X (Sum.inr ()) else 0))

/-- `P(x, y) ∈ F[X ⊎ Y]` has individual degree at most `1` in the primary placeholder `y₀`
after setting auxiliary placeholders `y ≠ y₀` to `0`, and vanishes at `y = 0`
(`IPS_LIN'`, Forbes–Shpilka–Tzameret–Wigderson 2021; Behera–Limaye–Ramanathan–Srinivasan 2025,
Definition 1.1). Unlike `IsYLinear`, `P` may have arbitrary degree in all `y ≠ y₀`. -/
def IsPrimaryLinear {X Y F : Type*} [DecidableEq Y] [CommRing F]
    (y₀ : Y) (P : MvPolynomial (X ⊕ Y) F) : Prop :=
  ∃ g : MvPolynomial X F,
    restrictToPrimaryPlaceholder y₀ P =
      MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl g

/-- Every `y`-linear polynomial (`IPS_LIN`) is primary-linear (`IPS_LIN'`) in any `y₀ ∈ Y`. -/
lemma isPrimaryLinear_of_isYLinear {X Y F : Type*} [Fintype Y] [DecidableEq Y] [CommRing F]
    (y₀ : Y) {P : MvPolynomial (X ⊕ Y) F} (hP : IsYLinear P) :
    IsPrimaryLinear y₀ P := by
  rcases hP with ⟨g, rfl⟩
  refine ⟨g y₀, ?_⟩
  rw [map_sum]
  have hterm : ∀ y : Y,
      (restrictToPrimaryPlaceholder y₀)
        (MvPolynomial.X (Sum.inr y) * MvPolynomial.rename Sum.inl (g y)) =
      if y = y₀ then MvPolynomial.X (Sum.inr ()) * MvPolynomial.rename Sum.inl (g y₀) else 0 := by
    intro y
    rw [map_mul]
    have hX : (restrictToPrimaryPlaceholder (X := X) (F := F) y₀) (MvPolynomial.X (Sum.inr y)) =
        if y = y₀ then MvPolynomial.X (Sum.inr ()) else 0 := by
      simp [restrictToPrimaryPlaceholder]
    have hG : (restrictToPrimaryPlaceholder (Y := Y) (F := F) y₀)
        (MvPolynomial.rename Sum.inl (g y)) = MvPolynomial.rename Sum.inl (g y) := by
      change (restrictToPrimaryPlaceholder y₀).comp (MvPolynomial.rename Sum.inl) (g y) =
        (MvPolynomial.rename Sum.inl) (g y)
      congr 1
      ext x
      simp [restrictToPrimaryPlaceholder]
    rw [hX, hG]
    by_cases hy : y = y₀ <;> simp [hy]
  simp_rw [hterm]
  simp

/-- `C` is a `Γ`-symmetric `IPS_LIN'` refutation of `axioms : Y → F[X]` with respect to a
`Γ`-fixed primary placeholder `y₀ ∈ Y` (allowing arbitrary non-linear dependence on `X` and
on all auxiliary placeholders `y ≠ y₀`, with no multilinearity or degree restriction). -/
structure IsSymIPSLIN1Refutation {X Y F Γ : Type*} [DecidableEq Y] [CommRing F]
    (axioms : Y → MvPolynomial X F) (y₀ : Y)
    (actX : Γ → X → X) (actY : Γ → Y → Y)
    (C : AlgebraicCircuit (X ⊕ Y) F) : Prop where
  equivariant : ∀ (π : Γ) (y : Y),
    MvPolynomial.rename (actX π) (axioms y) = axioms (actY π y)
  fixed_primary : ∀ π : Γ, actY π y₀ = y₀
  certificate : IsIPSCertificate axioms C.eval
  primaryLinear : IsPrimaryLinear y₀ C.eval
  symmetric : ∀ π : Γ, C.ExtendsToAutomorphism (Sum.map (actX π) (actY π))

/-- Every `Γ`-symmetric `y`-linear IPS refutation (`Γ-sym-IPS_LIN`) with a `Γ`-fixed primary
axiom `y₀` is a `Γ`-symmetric `IPS_LIN'` refutation (`Γ-sym-IPS_LIN'`). -/
lemma IsSymLinearIPSRefutation.toIPSLIN1 {X Y F Γ : Type*}
    [Fintype Y] [DecidableEq Y] [CommRing F]
    {axioms : Y → MvPolynomial X F} {y₀ : Y}
    {actX : Γ → X → X} {actY : Γ → Y → Y}
    {C : AlgebraicCircuit (X ⊕ Y) F}
    (hC : IsSymLinearIPSRefutation axioms actX actY C)
    (hfix : ∀ π : Γ, actY π y₀ = y₀) :
    IsSymIPSLIN1Refutation axioms y₀ actX actY C where
  equivariant := hC.equivariant
  fixed_primary := hfix
  certificate := hC.certificate
  primaryLinear := isPrimaryLinear_of_isYLinear y₀ hC.yLinear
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
