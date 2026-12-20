module

public import TruthMines.GenericCubics.Approximation
public import TruthMines.GenericCubics.ModCount

/-! An approximate relation in a shrunken box splits into a congruence and an exact size constraint. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
  {L X M q r U H B : ℕ} {k : ZMod L}

lemma Approx.combine (a : Approx k M X U q r) (p : Period X (M*X^2) L)
    (v z : ℤ)
    (he : q * ((k.val:ℤ)*v - L*z).natAbs ≤ 8*(M*X^2)*X)
    (hv : (residual k q r).natAbs * v.natAbs ≤ 2048*(M*X^2)*X) :
    q ∣ v.natAbs ∧ (residual k q r).natAbs * v.natAbs = q * ((k.val:ℤ)*v - L*z).natAbs := by
  let e := (k.val:ℤ)*v - L*z
  have hh : (L:ℤ) * ((r:ℤ)*v - q*z) = q*e - residual k q r * v := by
    unfold residual e
    ring
  have hlt : L * ((r:ℤ)*v - q*z).natAbs < L := by
    rw [← Int.natAbs_natCast L,← Int.natAbs_mul,hh,Int.natAbs_natCast,sub_eq_add_neg]
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
    apply lt_of_le_of_lt (Nat.add_le_add he hv)
    rw [p.eq]
    have := Nat.mul_pos p.t p.x
    linarith
  have hzero : (r:ℤ)*v - q*z = 0 := by
    by_contra hn
    exact hlt.not_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn))
  constructor
  · have hd : (q:ℤ) ∣ (r:ℤ)*v := ⟨z,sub_eq_zero.mp hzero⟩
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
    exact a.cop.symm.dvd_of_dvd_mul_left hd
  rw [hzero,mul_zero,eq_comm,sub_eq_zero] at hh
  rw [← Int.natAbs_mul,← hh,Int.natAbs_mul,Int.natAbs_natCast]

lemma Approx.split (a : Approx k M X U q r) (p : Period X (M*X^2) L)
    (hB : (8*B+1)*H*U^2 ≤ X^2)
    {A : Matrix α β ℤ} {x : Vec β} (hx : x ∈ shrunk k A X (M*X^2) U)
    (hv : height (A *ᵥ x) ≤ B*H*height x) :
    Kills A q x ∧ (residual k q r).natAbs * height (A *ᵥ x) ≤ q * 8 * M * X * U := by
  obtain ⟨hx',z,hz⟩ := mem_filter.mp hx
  have hx'' := mem_cube.mp hx'
  have he (i) := a.combine p ((A *ᵥ x) i) (z i)
    ((Nat.mul_le_mul_left q (coord (errorVec k A x z) i)).trans (a.error_bound p.x hz))
    (a.value_bound hB ((coord (A *ᵥ x) i).trans (hv.trans (Nat.mul_le_mul_left _ hx''))))
  refine ⟨fun i ↦ (he i).1,?_⟩
  rw [← height_nat]
  apply height_le
  intro i
  rw [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast,(he i).2]
  apply le_of_mul_le_mul_left _ p.x
  calc
    _ ≤ X * (q * height (errorVec k A x z)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q (coord (errorVec k A x z) i))
    _ = q * (X * height (errorVec k A x z)) := by ring
    _ ≤ q * (8*(M*X^2)*U) := Nat.mul_le_mul_left _ hz
    _ = _ := by ring

lemma Approx.small_output {s : ℕ} (a : Approx k M X (s^10) q r)
    (p : Period X (M*X^2) L) (hs : 0 < s) (hq : q ≤ s^11)
    (hd : 8*M*s^30 ≤ (residual k q r).natAbs) (hB : (8*B+1)*X*(s^10)^2 ≤ X^2)
    {A : Matrix α β ℤ} {x : Vec β} (hx : x ∈ shrunk k A X (M*X^2) (s^10))
    (hv : height (A *ᵥ x) ≤ B*X*height x) :
    s^9 * height (A *ᵥ x) ≤ X := by
  have hm := p.mpos
  apply le_of_mul_le_mul_left _ (show 0 < 8*M*s^21 by positivity)
  calc
    _ = (8*M*s^30) * height (A *ᵥ x) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hd
    _ ≤ q*8*M*X*s^10 := (a.split p hB hx hv).2
    _ ≤ s^11*8*M*X*s^10 := by gcongr
    _ = _ := by ring

end TruthMines.GenericCubics
