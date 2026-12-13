module

public import TruthMines.RegulatorFields.Envelope
public import TruthMines.RegulatorFields.Signs
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Series
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Ring

/-!
# Distinct local signs from square roots of primes

For q congruent to 1 modulo 4p the two roots of q have different
distances from 1. This argument also works for p = 2. Hence every
element of the decomposition group fixes both roots. Two primes with
the same sign would have a product which was a square in ℚ.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Envelope

open IntermediateField
open scoped Classical

variable {p q r : ℕ} [Fact p.Prime] {E : IntermediateField ℚ ℂ_[p]}

private lemma distances {x : ℂ_[p]} (hx : x^2 = q) (hq : q ≡ 1 [MOD 4*p]) :
    ‖-x - 1‖ ≠ ‖x - 1‖ := by
  intro he
  have hh : ‖x + 1‖ = ‖x - 1‖ := by
    rwa [show -x - 1 = -(x+1) by ring,norm_neg] at he
  have hi : ‖(2 : ℂ_[p])‖ ≤ ‖x - 1‖ := by
    have h := IsUltrametricDist.norm_add_le_max (x+1) (-(x-1))
    rwa [show x+1 + -(x-1) = (2 : ℂ_[p]) by ring, norm_neg, hh,max_self] at h
  have hq' : 1 ≤ q := by
    by_contra! h
    have ht := (Nat.modEq_iff_dvd' (Nat.le_of_lt h)).mp hq
    rw [show q = 0 by omega, Nat.sub_zero,Nat.dvd_one] at ht
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hq').mp hq.symm
  have hm : x^2 - 1 = (2 : ℂ_[p])^2 * (p*k : ℂ_[p]) := by
    rw [hx,← Nat.cast_one,← Nat.cast_sub hq',hk,Nat.cast_mul,Nat.cast_mul]
    ring
  have hlo : ‖(2 : ℂ_[p])‖^2 ≤ ‖x^2-1‖ := by
    rw [show x^2-1 = (x+1)*(x-1) by ring, norm_mul,hh,sq]
    exact mul_self_le_mul_self (norm_nonneg _) hi
  rw [hm,norm_mul,norm_pow,norm_mul] at hlo
  have hp := PadicComplex.LogTheory.norm_p_lt_one p ℂ_[p]
  have hk' : ‖(p : ℂ_[p])‖ * ‖(k : ℂ_[p])‖ < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt hp
  exact hlo.not_gt (mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr (by norm_num)) _) hk')

lemma root_sign {x : E} (hx : x^2 = q) (hq : q ≡ 1 [MOD 4*p]) :
    ∃ a : signs (decomp E), ∀ g, g x = ((a.val g : ℤ) : E) * x := by
  have hs (g : E ≃ₐ[ℚ] E) : g x = x ∨ g x = -x := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hx,map_natCast]
  let f (g : E ≃ₐ[ℚ] E) : ℤˣ := if g x = x then 1 else -1
  have he (g) : g x = ((f g : ℤ) : E) * x := by
    by_cases h : g x = x
    · simp [f,h]
    · simp only [f,ite_eq_right h]
      simpa using (hs g).resolve_left h
  have hn : x ≠ 0 := by
    intro hz
    have hm : (x : ℂ_[p])^2 = q := by have hc := congrArg E.val hx; rw [map_pow,map_natCast] at hc; exact hc
    exact distances hm hq (by simp [hz])
  let a : (E ≃ₐ[ℚ] E) →* ℤˣ :=
    { toFun := f
      map_one' := ite_eq_left rfl
      map_mul' := by
        intro g k
        apply Units.ext
        apply Int.cast_injective (α := E)
        apply mul_right_cancel₀ hn
        rw [← he, AlgEquiv.mul_apply,he k,map_mul,map_intCast,he g,Units.val_mul,Int.cast_mul]
        ring }
  refine ⟨⟨a,fun g hg => ?_⟩,he⟩
  apply ite_eq_left
  refine (hs g).resolve_right fun hm => ?_
  have hq' : (x : ℂ_[p])^2 = q := by have hc := congrArg E.val hx; rw [map_pow,map_natCast] at hc; exact hc
  have hh : ‖(g (x - 1) : ℂ_[p])‖ = ‖((x - 1 : E) : ℂ_[p])‖ := hg _
  exact distances hq' hq (by rw [map_sub,map_one,hm] at hh; exact hh)

private lemma same_prime (hq : q.Prime) (hr : r.Prime) (h : IsSquare ((q*r : ℕ) : ℚ)) :
    q = r := by
  obtain ⟨k,hk⟩ := Rat.isSquare_natCast_iff.mp h
  have hd : q ∣ k * k := hk ▸ dvd_mul_right q r
  have hm := (hq.dvd_mul.mp hd).elim id id
  have hh : q*q ∣ q*r := by rw [hk]; exact Nat.mul_dvd_mul hm hm
  exact (Nat.prime_dvd_prime_iff_eq hq hr).mp (Nat.dvd_of_mul_dvd_mul_left hq.pos hh)

lemma eq_of_sign [NumberField E] [Normal ℚ E] {x y : E} (hq : q.Prime) (hr : r.Prime)
    (hx : x^2 = q) (hy : y^2 = r) (a : signs (decomp E))
    (ha : ∀ g, g x = ((a.val g : ℤ) : E) * x)
    (hb : ∀ g, g y = ((a.val g : ℤ) : E) * y) : q = r := by
  have : IsGalois ℚ E := .mk
  have he : x*y ∈ Set.range (algebraMap ℚ E) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    rw [map_mul,ha,hb,mul_mul_mul_comm,← Int.cast_mul,← Units.val_mul,
      Int.units_mul_self,Units.val_one,Int.cast_one,one_mul]
  obtain ⟨c,hc⟩ := he
  apply same_prime hq hr
  refine ⟨c, (algebraMap ℚ E).injective ?_⟩
  rw [map_natCast,map_mul,hc,← sq,mul_pow,hx,hy,Nat.cast_mul]

end TruthMines.RegulatorFields.Envelope
