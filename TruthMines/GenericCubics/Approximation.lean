module

public import TruthMines.GenericCubics.Near
public import TruthMines.SevenQuadratics.Rational

/-! Reduced rational approximation with a denominator adapted to the shrunken scale. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix
open SevenQuadratics (reduced_approx)

variable {L X M T q r U H B : ℕ}

def residual (k : ZMod L) (q r : ℕ) := (q:ℤ)*k.val - r*(L:ℤ)

structure Approx (k : ZMod L) (M X U q r : ℕ) : Prop where
  pos : 0 < q
  den : q*U ≤ X^2
  num : r ≤ q
  cop : r.Coprime q
  close : (residual k q r).natAbs ≤ 8192*M*X*U

lemma Period.mpos (p : Period X (M*X^2) L) : 0 < M := Nat.pos_of_mul_pos_right p.t

lemma approximate [NeZero L] (p : Period X (M*X^2) L)
    (hu : 0 < U) (hu' : U ≤ X) (k : ZMod L) : ∃ q r, Approx k M X U q r := by
  let R := X^2/U
  have hx := p.x
  have hr : 0 < R := Nat.div_pos (hu'.trans (Nat.le_self_pow (by decide) X)) hu
  have hr' : X^2 ≤ 2*R*U := by
    have := Nat.div_add_mod (X^2) U
    have := Nat.mod_lt (X^2) hu
    have := Nat.le_mul_of_pos_right U hr
    rw [mul_assoc,mul_comm R]
    change X^2 ≤ 2*(U*(X^2/U))
    unfold R at *
    omega
  obtain ⟨q,r,hq,hq',hrq,hc,hd⟩ :=
    reduced_approx p.l hr (Nat.mul_lt_mul_of_pos_right k.val_lt hr)
  refine ⟨q,r,hq,(Nat.mul_le_mul_right _ hq').trans (Nat.div_mul_le_self _ _),hrq,hc,?_⟩
  have he : (residual k q r).natAbs * R ≤ L := by
    have hh : |residual k q r * R| ≤ (L:ℤ) := by
      rw [show residual k q r * R = (q:ℤ)*(↑(k.val * R):ℤ) - r*((L:ℤ)*R) by
        unfold residual; push_cast; ring]
      exact hd
    rw [← Int.natCast_natAbs,Int.natAbs_mul,Int.natAbs_natCast] at hh
    exact_mod_cast hh
  apply le_of_mul_le_mul_right _ hr
  apply he.trans
  rw [p.eq]
  exact (le_of_eq (by ring : 4096*(M*X^2)*X = 4096*M*X*X^2)).trans
    ((Nat.mul_le_mul_left _ hr').trans (le_of_eq (by ring)))

lemma Approx.error_bound {k : ZMod L} (a : Approx k M X U q r) (hx : 0 < X)
    {e : ℕ} (he : X*e ≤ 8*T*U) : q*e ≤ 8*T*X := by
  apply le_of_mul_le_mul_left _ hx
  calc
    _ = q * (X*e) := by ring
    _ ≤ q * (8*T*U) := Nat.mul_le_mul_left _ he
    _ = 8*T * (q*U) := by ring
    _ ≤ 8*T * X^2 := Nat.mul_le_mul_left _ a.den
    _ = _ := by ring

lemma Approx.value_bound {k : ZMod L} (a : Approx k M X U q r)
    (hB : (8*B+1)*H*U^2 ≤ X^2) {v : ℕ} (hv : v ≤ B*H*(2*U)) :
    (residual k q r).natAbs * v ≤ 2048 * (M*X^2) * X := by
  have hb : 8*B*H*U^2 ≤ X^2 := (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.le_succ (8*B)))).trans hB
  apply (Nat.mul_le_mul a.close hv).trans
  calc
    _ = 2048*M*X * (8*B*H*U^2) := by ring
    _ ≤ 2048*M*X * X^2 := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

end TruthMines.GenericCubics
