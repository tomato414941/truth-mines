module

public import TruthMines.MajorityLayer.Mixed

/-!
# The modulus-six gate with two-input ANDs

A literal, a constant or a parity test can be used on either input of
an AND. The wire multiplicities are natural numbers. The gate sends its
actual residue modulo six through any output table to the next layer.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

variable {V : Type} [AddCommGroup V] [Module Bit V] {s : ℕ}

structure SixGate (V : Type) [AddCommGroup V] (s : ℕ) where
  left : Fin s → V → Bit
  right : Fin s → V → Bit
  left_affine : ∀ i, BinaryAffine (left i)
  right_affine : ∀ i, BinaryAffine (right i)
  wires : Fin s → ℕ
  output : ZMod 6 → ZMod 3

namespace SixGate

def count (g : SixGate V s) (x : V) : ℕ :=
  ∑ i, g.wires i * (if g.left i x = 1 ∧ g.right i x = 1 then 1 else 0)

def eval (g : SixGate V s) (x : V) : ZMod 3 :=
  g.output (g.count x)

private lemma tensor_product {u v : V → Bit} (hu : BinaryAffine u) (hv : BinaryAffine v)
    (c : Bit) : Quadratic (fun x => c * (u x * v x)) := by
  let U := hu.linearPart
  let W := hv.linearPart
  refine ⟨c • (U.smulRight W + W.smulRight U), ?_⟩
  intro x y
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
    smul_eq_mul, U, W, BinaryAffine.linearPart, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hu x y,hv x y]
  grind

private lemma binary (g : SixGate V s) : Quadratic (fun x => (g.count x : Bit)) := by
  have h (i : Fin s) := tensor_product (g.left_affine i) (g.right_affine i) (g.wires i : Bit)
  unfold Quadratic at h
  choose B hB using h
  have hc (x : V) : (g.count x : Bit) =
      ∑ i, (g.wires i : Bit) * (g.left i x * g.right i x) := by
    rw [count,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases bit_cases (g.left i x) with h₁ | h₁ <;>
      rcases bit_cases (g.right i x) with h₂ | h₂ <;> simp [h₁,h₂]
  refine ⟨∑ i, B i,fun x y => ?_⟩
  simp only [hc,LinearMap.sum_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hB i x y

omit [Module Bit V] in
private lemma ternary (g : SixGate V s) : FlatSum s (fun x => (g.count x : ZMod 3)) := by
  classical
  refine ⟨fun i x => g.left i x = 1 ∧ g.right i x = 1,fun i => g.wires i,?_,?_⟩
  · intro i x y z hx hy hz
    rw [(g.left_affine i).triple,(g.right_affine i).triple,hx.1,hy.1,hz.1,hx.2,hy.2,hz.2,
      CharTwo.add_self_eq_zero,zero_add]
    exact ⟨rfl,rfl⟩
  · intro x
    simp only [count,Nat.cast_sum,Nat.cast_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : g.left i x = 1 ∧ g.right i x = 1 <;> simp [mask,h]

private lemma crt (a : ℕ) :
    (a : ZMod 6) = ((3 * (a : Bit).val + 4 * (a : ZMod 3).val : ℕ) : ZMod 6) := by
  apply ZMod.val_injective
  simp only [ZMod.val_natCast]
  omega

theorem mixed (g : SixGate V s) : Mixed s g.eval := by
  refine ⟨fun x => g.count x,fun x => g.count x,
    fun a b => g.output ((3*a.val + 4*b.val : ℕ) : ZMod 6),g.binary,g.ternary,?_⟩
  intro x
  exact congrArg g.output (crt _)

end SixGate

end TruthMines.MajorityLayer
