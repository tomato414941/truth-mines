module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRham
public import TruthMines.Core.Geometry.Hodge.ChernWeil.WedgeLeibniz
import Mathlib.Tactic.Abel

/-!
# The de Rham cup product

The true exterior wedge respects closed and exact forms by the
graded Leibniz rule, so it defines a product on smooth de Rham
cohomology. Its degree transports, associativity and graded
commutativity all come from the same geometric wedge.
-/

namespace TruthMines.Core.Geometry.Hodge

open TorusHodgeRiemann
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

private def wedgeFixedLeft {k l : ℕ} (a : SmoothForm E M k) :
    SmoothForm E M l →ₗ[ℝ] SmoothForm E M (k + l) where
  toFun b := a.wedge b
  map_add' b c := by
    apply SmoothForm.ext
    funext x
    exact wedgeCovector_add_right (a.field x) (b.field x) (c.field x)
  map_smul' r b := by
    apply SmoothForm.ext
    funext x
    exact wedgeCovector_smul_right r (a.field x) (b.field x)

private def wedgeFixedRight {k l : ℕ} (b : SmoothForm E M l) :
    SmoothForm E M k →ₗ[ℝ] SmoothForm E M (k + l) where
  toFun a := a.wedge b
  map_add' a c := by
    apply SmoothForm.ext
    funext x
    exact wedgeCovector_add_left (a.field x) (c.field x) (b.field x)
  map_smul' r a := by
    apply SmoothForm.ext
    funext x
    exact wedgeCovector_smul_left r (a.field x) (b.field x)

@[simp] private theorem wedge_zero {k l : ℕ} (a : SmoothForm E M k) :
    a.wedge (0 : SmoothForm E M l) = 0 := (wedgeFixedLeft a).map_zero

@[simp] private theorem zero_wedge {k l : ℕ} (b : SmoothForm E M l) :
    (0 : SmoothForm E M k).wedge b = 0 := (wedgeFixedRight b).map_zero

omit [FiniteDimensional ℝ E] in
private theorem cast_smoothForm_zero {k l : ℕ} (h : k = l) :
    cast (congrArg (SmoothForm E M) h) (0 : SmoothForm E M k) = 0 := by
  cases h
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Closed (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (k : ℕ) :=
  ↥(closedForms (E := E) (M := M) k)

local instance (k : ℕ) : AddCommGroup (Closed E M k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M k)
    (closedForms (E := E) (M := M) k)

omit [FiniteDimensional ℝ E] in
private theorem derivative_closed {k : ℕ} (a : Closed E M k) :
    a.val.exteriorDerivative = 0 :=
  LinearMap.mem_ker.mp a.property

/-- The wedge of two closed forms is closed. -/
public def closedWedge {k l : ℕ} (a : ↥(closedForms (E := E) (M := M) k))
    (b : ↥(closedForms (E := E) (M := M) l)) : ↥(closedForms (E := E) (M := M) (k + l)) :=
  ⟨a.val.wedge b.val, LinearMap.mem_ker.mpr (by
    change (a.val.wedge b.val).exteriorDerivative = 0
    rw [SmoothForm.exteriorDerivative_wedge, derivative_closed a, derivative_closed b,
      zero_wedge, wedge_zero, cast_smoothForm_zero (Nat.add_right_comm k 1 l),
      cast_smoothForm_zero (Nat.add_assoc k l 1).symm, smul_zero, add_zero])⟩

private theorem closedWedge_sub_left {k l : ℕ} (a a' : Closed E M k) (b : Closed E M l) :
    closedWedge (a - a') b = closedWedge a b - closedWedge a' b := by
  apply Subtype.ext
  let F := wedgeFixedRight (k := k) b.val
  change F (a.val - a'.val) = F a.val - F a'.val
  exact _root_.map_sub F a.val a'.val

private theorem closedWedge_sub_right {k l : ℕ} (a : Closed E M k) (b b' : Closed E M l) :
    closedWedge a (b - b') = closedWedge a b - closedWedge a b' := by
  apply Subtype.ext
  let F := wedgeFixedLeft (l := l) a.val
  change F (b.val - b'.val) = F b.val - F b'.val
  exact _root_.map_sub F b.val b'.val

omit [FiniteDimensional ℝ E] in
private theorem cast_closedForm_val {k l : ℕ} (h : k = l) (a : Closed E M k) :
    ((cast (congrArg (Closed E M) h) a) : Closed E M l).val =
      cast (congrArg (SmoothForm E M) h) a.val := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] in
private theorem cast_mem_exactForms {k l : ℕ} (h : k = l) (a : Closed E M k) :
    cast (congrArg (Closed E M) h) a ∈ exactForms (E := E) (M := M) l ↔
      a ∈ exactForms (E := E) (M := M) k := by
  cases h
  rfl

private theorem closedWedge_exact_left {k l : ℕ} (a : Closed E M k) (b : Closed E M l)
    (ha : a ∈ exactForms (E := E) (M := M) k) :
    closedWedge a b ∈ exactForms (E := E) (M := M) (k + l) := by
  cases k with
  | zero =>
    have ha0 : a = 0 := by simpa only [exactForms, Submodule.mem_bot] using ha
    rw [ha0, show closedWedge (0 : Closed E M 0) b = 0 by
      apply Subtype.ext
      exact zero_wedge b.val]
    exact (exactForms _).zero_mem
  | succ k =>
    obtain ⟨u, hu⟩ := ha
    have heq : u.exteriorDerivative = a.val := congrArg Subtype.val hu
    let q : (k + 1) + l = (k + l) + 1 := Nat.add_right_comm k 1 l
    have hd : (u.wedge b.val).exteriorDerivative =
        cast (congrArg (SmoothForm E M) q) (a.val.wedge b.val) := by
      rw [SmoothForm.exteriorDerivative_wedge, derivative_closed b, heq, wedge_zero,
        cast_smoothForm_zero (Nat.add_assoc k l 1).symm, smul_zero, add_zero]
    apply (cast_mem_exactForms q (closedWedge a b)).mp
    refine ⟨u.wedge b.val, ?_⟩
    apply Subtype.ext
    rw [cast_closedForm_val q]
    exact hd

private theorem closedWedge_swap {k l : ℕ} (a : Closed E M k) (b : Closed E M l) :
    cast (congrArg (Closed E M) (Nat.add_comm l k)) (closedWedge b a) =
      ((-1 : ℝ) ^ (k * l)) • closedWedge a b := by
  apply Subtype.ext
  rw [cast_closedForm_val (Nat.add_comm l k)]
  exact SmoothForm.wedge_swap a.val b.val

private theorem closedWedge_exact_right {k l : ℕ} (a : Closed E M k) (b : Closed E M l)
    (hb : b ∈ exactForms (E := E) (M := M) l) :
    closedWedge a b ∈ exactForms (E := E) (M := M) (k + l) := by
  let q : k + l = l + k := Nat.add_comm k l
  apply (cast_mem_exactForms q (closedWedge a b)).mp
  rw [closedWedge_swap b a]
  exact (exactForms (l + k)).smul_mem _ (closedWedge_exact_left b a hb)

/-- The exterior cup product on the actual quotient by exact forms. -/
public def deRhamCup {k l : ℕ} (a : SmoothDeRhamCohomology (E := E) (M := M) k)
    (b : SmoothDeRhamCohomology (E := E) (M := M) l) :
    SmoothDeRhamCohomology (E := E) (M := M) (k + l) :=
  Quotient.liftOn₂ a b (fun x y => deRhamClass (closedWedge x y)) (by
    intro x y x' y' hx hy
    have hx' := (deRhamClass_eq_iff x x').mp (Quotient.sound hx)
    have hy' := (deRhamClass_eq_iff y y').mp (Quotient.sound hy)
    apply (deRhamClass_eq_iff _ _).mpr
    rw [show closedWedge x y - closedWedge x' y' =
          closedWedge (x - x') y + closedWedge x' (y - y') by
      rw [closedWedge_sub_left, closedWedge_sub_right]
      abel]
    exact (exactForms (k + l)).add_mem (closedWedge_exact_left _ _ hx')
      (closedWedge_exact_right _ _ hy'))

/-- Cup multiplication is represented by the genuine exterior wedge. -/
public theorem deRhamCup_class {k l : ℕ} (a : ↥(closedForms (E := E) (M := M) k))
    (b : ↥(closedForms (E := E) (M := M) l)) :
    deRhamCup (deRhamClass a) (deRhamClass b) = deRhamClass (closedWedge a b) := by
  simp [deRhamCup, deRhamClass, Submodule.Quotient.mk]

omit [FiniteDimensional ℝ E] in
private theorem cast_deRhamClass {k l : ℕ} (h : k = l) (a : Closed E M k) :
    cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) h) (deRhamClass a) =
      deRhamClass (cast (congrArg (Closed E M) h) a) := by
  cases h
  rfl

private theorem closedWedge_assoc {k l m : ℕ} (a : Closed E M k) (b : Closed E M l)
    (c : Closed E M m) :
    cast (congrArg (Closed E M) (Nat.add_assoc k l m)) (closedWedge (closedWedge a b) c) =
      closedWedge a (closedWedge b c) := by
  apply Subtype.ext
  rw [cast_closedForm_val (Nat.add_assoc k l m)]
  exact SmoothForm.wedge_assoc a.val b.val c.val

/-- Cup multiplication is associative with the canonical reindexing of degrees. -/
public theorem deRhamCup_assoc {k l m : ℕ}
    (a : SmoothDeRhamCohomology (E := E) (M := M) k)
    (b : SmoothDeRhamCohomology (E := E) (M := M) l)
    (c : SmoothDeRhamCohomology (E := E) (M := M) m) :
    cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.add_assoc k l m))
      (deRhamCup (deRhamCup a b) c) = deRhamCup a (deRhamCup b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  change cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.add_assoc k l m))
    (deRhamCup (deRhamCup (deRhamClass x) (deRhamClass y)) (deRhamClass z)) =
      deRhamCup (deRhamClass x) (deRhamCup (deRhamClass y) (deRhamClass z))
  simp only [deRhamCup_class, cast_deRhamClass (Nat.add_assoc k l m), closedWedge_assoc]


/-- Graded commutativity of the genuine de Rham cup product. -/
public theorem deRhamCup_swap {k l : ℕ}
    (a : SmoothDeRhamCohomology (E := E) (M := M) k)
    (b : SmoothDeRhamCohomology (E := E) (M := M) l) :
    cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.add_comm l k))
      (deRhamCup b a) = ((-1 : ℝ) ^ (k * l)) • deRhamCup a b := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  change cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.add_comm l k))
    (deRhamCup (deRhamClass y) (deRhamClass x)) =
      ((-1 : ℝ) ^ (k * l)) • deRhamCup (deRhamClass x) (deRhamClass y)
  rw [deRhamCup_class, deRhamCup_class, cast_deRhamClass (Nat.add_comm l k), closedWedge_swap]
  exact Submodule.Quotient.mk_smul (p := exactForms (E := E) (M := M) (k + l))
    ((-1 : ℝ) ^ (k * l)) (closedWedge x y)

end

end TruthMines.Core.Geometry.Hodge
