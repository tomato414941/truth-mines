module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Registers

/-!
# Certified realization of fixed arithmetic templates

The local stencils (two coordinate outputs or four matrix entries) use the
existing addition/multiplication fragment of Lean's ring expressions. Every
variable reads a supplied earlier wire, even when that wire computes a large
sibling expression. These reads incur no copy of the earlier gate array.
Compiling a stencil tags neutral coefficients, appends actual binary gates,
and proves their exact number and legal latest clock.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

variable {K V : Type*} [CommRing K] {m : ℕ} {d : CircuitDag K V m}

structure Statistics where
  kind : Kind
  work : ℕ
  deriving DecidableEq, Repr

def Statistics.join (b : Bool) (l r : Statistics) : Statistics :=
  ⟨outputKind b l.kind r.kind, l.work+r.work+price b l.kind r.kind⟩

/-- The other syntax constructors are never reached for the existing certified
addition/multiplication fragment `Brent.Expression`. -/
def statistics (k : ℕ → Kind) : Expr → Statistics
  | .var i => ⟨k i,0⟩
  | .add l r => (statistics k l).join false (statistics k r)
  | .mul l r => (statistics k l).join true (statistics k r)
  | _ => ⟨.general,0⟩

/-- Deadline allowing unequal availability times for different input registers. -/
def deadline (t : ℕ → ℕ) : Expr → ℕ
  | .var i => t i
  | .add l r | .mul l r => max (deadline t l) (deadline t r) + 1
  | _ => 0

/-- All five assertions refer to the very same prefix-preserving gate extension. -/
structure Witness (d : CircuitDag K V m) (f : MvPolynomial V K) (k : Kind) (w t : ℕ) where
  step : GateStep d
  value : step.out.value = f
  kind : step.out.kind = k
  cost : step.ext.size = m+w
  ready : step.out.time ≤ t
  span : horizon step.ext.dag ≤ max (horizon d) t

variable {f g : MvPolynomial V K} {k j : Kind} {w s t u : ℕ}

noncomputable def Witness.join (b : Bool) (P : Witness d f k w t)
    (Q : Witness P.step.ext.dag g j s u) :
    Witness d ((binaryOp b).applyPoly f g) (outputKind b k j)
      (w+s+price b k j) (max t u + 1) := by
  let x := P.step.out.keep Q.step.ext
  let y := Q.step.out
  let Z := combine b x y
  let E := (P.step.ext.follow Q.step.ext).follow Z.ext
  have hxv : x.value = f := (Reg.keep_value _ _).trans P.value
  have hxk : x.kind = k := P.kind
  have hxt : x.time ≤ t := (Reg.keep_time _ _).le.trans P.ready
  have hyv : y.value = g := Q.value
  have hyk : y.kind = j := Q.kind
  have hyt : y.time ≤ u := Q.ready
  obtain ⟨hzt, hzh⟩ := combine_clock b x y
  have hbnd : max x.time y.time + 1 ≤ max t u + 1 := Nat.succ_le_succ (max_le_max hxt hyt)
  refine ⟨⟨E,Z.out⟩, ?_, ?_, ?_, hzt.trans hbnd, ?_⟩
  · exact (combine_value b x y).trans (congrArg₂ (binaryOp b).applyPoly hxv hyv)
  · simpa [hxk, hyk] using combine_kind b x y
  · change (combine b x y).ext.size = _
    rw [combine_size, hxk, hyk, Q.cost, P.cost]
    omega
  · change horizon (combine b x y).ext.dag ≤ _
    have hp : horizon P.step.ext.dag ≤ max (horizon d) (max t u + 1) :=
      P.span.trans (max_le_max_left _ (by omega))
    have hq : horizon Q.step.ext.dag ≤ max (horizon d) (max t u + 1) :=
      Q.span.trans (max_le hp (by omega))
    exact hzh.trans (max_le hq (hbnd.trans (le_max_right _ _)))

/-- A fixed scalar-free stencil compiled on arbitrary *supplied* actual registers,
including fixed zero/one registers. The polynomial denotation, exact constant-folded
gate count and deadline follow together by induction on the existing expression. -/
theorem realize_template {e : Expr} {n : ℕ} {h : MvPolynomial ℕ K}
    (tree : Expression K e n h) (v : ℕ → MvPolynomial V K) (ks : ℕ → Kind) (ts : ℕ → ℕ) :
    ∀ {m : ℕ} (d : CircuitDag K V m) (env : ℕ → Reg d),
      (∀ j, (env j).value = v j) → (∀ j, (env j).kind = ks j) → (∀ j, (env j).time ≤ ts j) →
      Nonempty (Witness d (MvPolynomial.bind₁ v h) (statistics ks e).kind
        (statistics ks e).work (deadline ts e)) := by
  induction tree with
  | atom i =>
    intro m d env hv hk ht
    refine ⟨⟨GateStep.existing (env i), ?_, hk i, rfl, ht i, le_max_left _ _⟩⟩
    change (env i).value = MvPolynomial.bind₁ v (MvPolynomial.X i)
    simpa using hv i
  | add l r ihl ihr | mul l r ihl ihr =>
    intro m d env hv hk ht
    obtain ⟨P⟩ := ihl d env hv hk ht
    obtain ⟨Q⟩ := ihr P.step.ext.dag (fun j => (env j).keep P.step.ext)
      (fun j => (Reg.keep_value _ _).trans (hv j)) hk
      (fun j => (Reg.keep_time _ _).le.trans (ht j))
    first
    | exact ⟨by simpa [statistics, Statistics.join, deadline, binaryOp, GateOp.applyPoly] using (Witness.join false P Q)⟩
    | exact ⟨by simpa [statistics, Statistics.join, deadline, binaryOp, GateOp.applyPoly] using (Witness.join true P Q)⟩

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
