module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Ring.GrindInstances
public import Init.Grind.Ring.CommSolver
public import TruthMines.Core.Complexity.ArithmeticCircuit.LayerScheduling

/-!
# Brent's parallel evaluation of a supplied arithmetic expression

We use Lean's ring-expression syntax, the existing division-free gate DAG and its
formal polynomial semantics, and a tick/processor assignment to all its gates.
Only addition and multiplication take an arithmetic step. An atom is supplied
independently of the compiled program; equal occurrences may have the same name.

The final proposition below is the target, not a claim that it has been proved.
See R. P. Brent, *The Parallel Evaluation of General Arithmetic Expressions*,
J. ACM 21 (1974), 201–206, §5, Theorem 2.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent

abbrev Expr := Lean.Grind.CommRing.Expr

/-- Syntactic input names, regardless of cancellation in a particular ring.
This is a property of the expression, not of its normalized polynomial. -/
def atomNames : Expr → Finset ℕ
  | .var i => {i}
  | .neg e | .pow e _ => atomNames e
  | .add a b | .sub a b | .mul a b => atomNames a ∪ atomNames b
  | .num _ | .natCast _ | .intCast _ => ∅

/-- Every gate and the output can request only these input locations. -/
abbrev Atom (e : Expr) := {i : ℕ // i ∈ atomNames e}

/-- The addition/multiplication fragment of the standard expression type,
indexed by its number of atom occurrences and its formal polynomial. -/
inductive Expression (K : Type*) [CommRing K] : Expr → ℕ → MvPolynomial ℕ K → Prop
  | atom (i : ℕ) : Expression K (.var i) 1 (MvPolynomial.X i)
  | add {a b n m f g} : Expression K a n f → Expression K b m g →
      Expression K (.add a b) (n + m) (f + g)
  | mul {a b n m f g} : Expression K a n f → Expression K b m g →
      Expression K (.mul a b) (n + m) (f * g)

variable {K : Type*} [CommRing K] {e : Expr} {n : ℕ} {f : MvPolynomial ℕ K}

/-- The polynomial index is the standard expression evaluator on every supplied
context. It does not encode a choice of input values into the circuit. -/
theorem Expression.eval_denote (h : Expression K e n f)
    (ctx : Lean.Grind.CommRing.Context K) :
    MvPolynomial.eval (fun i => ctx.get i) f = e.denote ctx := by
  induction h with
  | atom i => simp [Lean.Grind.CommRing.Expr.denote, Lean.Grind.CommRing.Var.denote]
  | add a b ha hb =>
    change _ = _ + _
    rw [map_add, ha, hb]
    rfl
  | mul a b ha hb =>
    change _ = _ * _
    rw [map_mul, ha, hb]
    rfl

/-- Every expression in the source fragment has at least one syntactic atom. -/
theorem Expression.hasAtom (h : Expression K e n f) : (atomNames e).Nonempty := by
  induction h with
  | atom => simp [atomNames]
  | add l r ih _ => exact ih.mono Finset.subset_union_left
  | mul l r ih _ => exact ih.mono Finset.subset_union_left

/-- A renaming that fixes the syntactic inputs fixes the expression's formal
polynomial, even in characteristics where its polynomial support is smaller. -/
theorem Expression.rename_fixed (h : Expression K e n f) (ρ : ℕ → ℕ)
    (fixes : ∀ i ∈ atomNames e, ρ i = i) : MvPolynomial.rename ρ f = f := by
  induction h with
  | atom i => rw [MvPolynomial.rename_X, fixes i (by simp [atomNames])]
  | add l r hl hr =>
    rw [map_add, hl (fun i hi => fixes i (Finset.mem_union_left _ hi)),
      hr (fun i hi => fixes i (Finset.mem_union_right _ hi))]
  | mul l r hl hr =>
    rw [map_mul, hl (fun i hi => fixes i (Finset.mem_union_left _ hi)),
      hr (fun i hi => fixes i (Finset.mem_union_right _ hi))]

/-- Primary atoms and earlier gate outputs are the only wires needed by the
original arithmetic model. In particular no ring-specific precomputed scalar
is a free source of information. -/
def atomOrGate {V : Type*} {k : ℕ} : WireRef K V k → Prop
  | .inl _ => True
  | .inr (.inl _) => False
  | .inr (.inr _) => True

/-- No scalar appears as either input of any submitted gate. Auxiliary affine
coefficient 0 or 1 will be represented as a tag and eliminated, not added as gates. -/
def atomicGates {V : Type*} : {k : ℕ} → CircuitDag K V k → Prop
  | 0, .nil => True
  | _ + 1, .snoc d _ l r => atomicGates d ∧ atomOrGate l ∧ atomOrGate r

/-- Precise positive parallel evaluation target. The same shared arithmetic DAG is
chosen before the processor count or any values are supplied. Every internal gate
is counted; it must be scheduled on one of the actual processors. No subtraction,
division, or tests on the data are available. -/
def FiniteProcessorEvaluation (K : Type*) [CommRing K] : Prop :=
  ∀ (e : Expr) (n : ℕ) (f : MvPolynomial ℕ K), Expression K e n f →
    ∃ c : ArithmeticCircuit K (Atom e),
      MvPolynomial.rename Subtype.val c.eval = f ∧ c.dag.AddMulOnly ∧ atomicGates c.dag ∧ atomOrGate c.output ∧
      c.size ≤ 2 * (n - 1) ∧
        ∀ p : ℕ, 0 < p → ∃ t : ℕ, Nonempty (c.dag.ProcessorSchedule p t) ∧
          (t : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) / (p : ℝ)

omit [CommRing K] in
/-- The finite-processor part needs no additional hypothesis about a processor
scheduler. A *single* shared circuit with the two required bounds supplies all
processor counts by the actual layer batching theorem. The construction of such
a circuit for every expression is the remaining part of Brent's result. -/
theorem finite_of_shared_layers {V : Type*} (c : ArithmeticCircuit K V)
    (hsize : c.size ≤ 2 * (n - 1)) (levels : Fin c.size → ℕ) (t : ℕ)
    (hwire : c.dag.RespectsWires levels) (hlayers : ∀ i, levels i < t)
    (hdepth : (t : ℝ) ≤ 4 * Real.logb 2 (n : ℝ)) (p : ℕ) (hp : 0 < p) :
    ∃ u : ℕ, Nonempty (c.dag.ProcessorSchedule p u) ∧
      (u : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) / (p : ℝ) := by
  obtain ⟨u, schedule, hu⟩ := c.dag.finiteProcessorSchedule levels hwire t hlayers p hp
  refine ⟨u, schedule, ?_⟩
  have hn : u * p ≤ 2 * (n - 1) + t * p :=
    hu.trans (Nat.add_le_add hsize (Nat.mul_le_mul_left _ (Nat.sub_le p 1)))
  have hreal : (u : ℝ) * p ≤ 2 * ((n - 1 : ℕ) : ℝ) + (t : ℝ) * p := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  calc
    (u : ℝ) ≤ (2 * ((n - 1 : ℕ) : ℝ) + (t : ℝ) * p) / p := (le_div_iff₀ hp').2 hreal
    _ = 2 * ((n - 1 : ℕ) : ℝ) / p + t := by rw [add_div, mul_div_cancel_right₀ _ hp'.ne']
    _ = (t : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) / p := add_comm _ _
    _ ≤ _ := add_le_add_left hdepth _

end TruthMines.Core.Complexity.DivisionFree.Brent
