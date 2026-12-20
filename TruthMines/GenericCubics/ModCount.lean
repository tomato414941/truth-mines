module

public import TruthMines.GenericCubics.Kernel
public import TruthMines.GenericCubics.SubgroupBox

/-! Congruence bounds for arbitrary nonzero shifts, with the loss measured by their content. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

variable {α β : Type} [Fintype β] [DecidableEq β] {q U C b g : ℕ}

def Kills (A : Matrix α β ℤ) (q : ℕ) (u : Vec β) : Prop :=
  ∀ i, q ∣ ((A *ᵥ u) i).natAbs

lemma primitive_count (hq : 0 < q) (hU : 0 < U) (hc : 0 < C) (hg : 0 < g) (hβ : b+18 = Fintype.card β)
    (A : Matrix α β ℤ) (hk : ∀ r : ℕ, ∀ [NeZero r], #(ker r A) ≤ C^18 * r^b)
    (t : Finset (Vec β)) (hu : ∀ x ∈ t, height x ≤ 2*U)
    (ht : ∀ x ∈ t, Kills ((g:ℤ) • A) q x) :
    #t * q^18 ≤ 8^Fintype.card β * C^18 * U^b * (max q (U*g))^18 := by
  let d := q.gcd g
  let r := q/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left g hq
  have hq' : r*d = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q g)
  have hr : 0 < r := Nat.pos_of_ne_zero (fun he ↦ by rw [he,zero_mul] at hq'; omega)
  let : NeZero r := ⟨hr.ne'⟩
  have he : r.Coprime (g/d) := Nat.coprime_div_gcd_div_gcd hd
  have hh (x) (hx : x ∈ t) : reduce r x ∈ ker r A := by
    rw [reduce_mem_ker]
    intro i
    apply he.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hd
    have hh := ht x hx i
    rw [smul_mulVec,Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at hh
    rwa [mul_comm d r,hq',← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right q g)]
  have hw := (ker_closed r A).volume hU hc hβ (hk r) t
    (fun x hx y hy ↦ (ker_closed r A).sub _ (hh x hx) _ (hh y hy)) hu
  have hb : max r U * d ≤ max q (U*g) := by
    rw [← max_mul_mul_right,hq']
    exact max_le_max le_rfl (Nat.mul_le_mul_left _
      (Nat.le_of_dvd hg (Nat.gcd_dvd_right _ _)))
  calc
    _ = #t * r^18 * d^18 := by rw [mul_assoc,← mul_pow,hq']
    _ ≤ _ := Nat.mul_le_mul_right _ hw
    _ = 8^Fintype.card β * C^18 * U^b * (max r U*d)^18 := by rw [mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)

lemma Form.mixed_smul (Q : Form) (g : ℤ) (h : Vec I) :
    Q.mixed (g • h) = g • Q.mixed h := by
  ext i j
  simp only [mixed,of_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

variable {Q : Form} {h : Vec I}

lemma Full.mod_direct (hQ : Full Q C) (hq : 0 < q) (hU : 0 < U)
    (hh : h ≠ 0) (t : Finset (Vec J)) (hu : ∀ x ∈ t, height x ≤ 2*U)
    (ht : ∀ x ∈ t, Kills (Q.mixed h) q x) :
    #t * q^18 ≤ 8^18 * C^18 * (max q (U*content h))^18 := by
  obtain ⟨y,hy,he⟩ := primitive hh
  have hm : Q.mixed h = (content h : ℤ) • Q.mixed y := by rw [← Form.mixed_smul,← he]
  simp_rw [hm] at ht
  simpa only [J,Fintype.card_fin,pow_zero,mul_one] using
    primitive_count (b := 0) hq hU hQ.pos (content_pos hh) (by decide)
      (Q.mixed y) (fun r _ ↦ by simpa using hQ.ker_direct y hy r) t hu ht

lemma Full.mod_transpose (hQ : Full Q C) (hq : 0 < q) (hU : 0 < U)
    (hh : h ≠ 0) (t : Finset (Vec W)) (hu : ∀ x ∈ t, height x ≤ 2*U)
    (ht : ∀ x ∈ t, Kills (Q.mixed h)ᵀ q x) :
    #t * q^18 ≤ 8^28 * C^18 * U^10 * (max q (U*content h))^18 := by
  obtain ⟨y,hy,he⟩ := primitive hh
  have hm : (Q.mixed h)ᵀ = (content h : ℤ) • (Q.mixed y)ᵀ := by
    rw [← transpose_smul,← Form.mixed_smul,← he]
  simp_rw [hm] at ht
  exact primitive_count (b := 10) hq hU hQ.pos (content_pos hh) (by decide)
    (Q.mixed y)ᵀ (fun r _ ↦ hQ.ker_transpose y hy r) t hu ht

end TruthMines.GenericCubics
