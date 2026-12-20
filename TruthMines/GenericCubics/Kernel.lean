module

public import TruthMines.GenericCubics.Orthogonal
public import TruthMines.GenericCubics.Certificates

/-! Exact duality for the sizes of modular kernels and its application to the mixed derivative. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix ZMod
open SevenQuadratics (count_nat_mul)

variable {α β : Type} {q : ℕ}

def modMat (q : ℕ) (A : Matrix α β ℤ) := A.map (Int.castRingHom (ZMod q))

lemma modMat_mul [Fintype β] (q : ℕ) (A : Matrix α β ℤ) (x : Vec β) :
    modMat q A *ᵥ reduce q x = reduce q (A *ᵥ x) :=
  funext fun i ↦ ((Int.castRingHom (ZMod q)).map_mulVec A x i).symm

lemma reduce_zero (q : ℕ) (x : Vec α) : reduce q x = 0 ↔ ∀ i, q ∣ (x i).natAbs := by
  simp only [funext_iff,reduce,Pi.zero_apply,intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]

def ker [Fintype β] [DecidableEq β] (q : ℕ) [NeZero q] (A : Matrix α β ℤ) : Finset (ModVec β q) :=
  {x : ModVec β q | modMat q A *ᵥ x = 0}

variable [NeZero q] [Fintype β] [DecidableEq β]

@[simp] lemma mem_ker {A : Matrix α β ℤ} {x : ModVec β q} :
    x ∈ ker q A ↔ modMat q A *ᵥ x = 0 := by simp [ker]

lemma ker_closed (q : ℕ) [NeZero q] (A : Matrix α β ℤ) : Closed (ker q A) where
  zero := by simp
  add := by
    intro x hx y hy
    simp only [mem_ker] at *
    rw [mulVec_add,hx,hy,zero_add]
  sub := by
    intro x hx y hy
    simp only [mem_ker] at *
    rw [mulVec_sub,hx,hy,sub_self]

lemma reduce_mem_ker (q : ℕ) [NeZero q] (A : Matrix α β ℤ) (x : Vec β) :
    reduce q x ∈ ker q A ↔ ∀ i, q ∣ ((A *ᵥ x) i).natAbs := by
  rw [mem_ker,modMat_mul,reduce_zero]

variable [Fintype α] [DecidableEq α]

lemma ker_weight (q : ℕ) [NeZero q] (A : Matrix α β ℤ) :
    ∑ x : ModVec β q, ∑ y : ModVec α q, stdAddChar (y ⬝ᵥ modMat q A *ᵥ x) =
    (#(ker q A) : ℂ) * (q:ℂ)^Fintype.card α := by
  simp_rw [vector_ortho]
  rw [← sum_filter]
  rw [sum_const,nsmul_eq_mul]
  congr 3
  ext
  simp

lemma ker_dual (q : ℕ) [NeZero q] (A : Matrix α β ℤ) :
    #(ker q Aᵀ) * q^Fintype.card β = #(ker q A) * q^Fintype.card α := by
  have he : (#(ker q Aᵀ) : ℂ) * (q:ℂ)^Fintype.card β =
      (#(ker q A) : ℂ) * (q:ℂ)^Fintype.card α := by
    rw [← ker_weight,← ker_weight,sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [show modMat q Aᵀ = (modMat q A)ᵀ from rfl, mulVec_transpose,
      dotProduct_comm x,dotProduct_mulVec]
  exact_mod_cast he

lemma Full.ker_direct {Q : Form} {C : ℕ} (hQ : Full Q C) (h : Vec I)
    (hp : content h = 1) (q : ℕ) [NeZero q] : #(ker q (Q.mixed h)) ≤ C^18 := by
  let s : Finset (ZMod q) := {x : ZMod q | C*x = 0}
  have hs : #s ≤ C := count_nat_mul hQ.pos (fun x hx y hy ↦
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have he : ker q (Q.mixed h) ⊆ Fintype.piFinset (fun _ : J ↦ s) := by
    intro x hx
    let u : Vec J := fun i ↦ (x i).val
    have hu : GenericCubics.reduce q u = x := by ext i; simp [GenericCubics.reduce,u]
    rw [← hu] at hx
    have hh := hQ.reduce h hp u q ((reduce_mem_ker _ _ _).mp hx)
    apply Fintype.mem_piFinset.mpr
    intro j
    have hd : ((↑(C * (x j).val) : ℤ) : ZMod q) = 0 := by
      rw [intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd_natCast]
      simpa only [u,Int.natAbs_natCast] using hh j
    exact mem_filter.mpr ⟨mem_univ _,by simpa using hd⟩
  apply (card_le_card he).trans
  simpa [Fintype.card_piFinset,J] using Nat.pow_le_pow_left hs 18

lemma Full.ker_transpose {Q : Form} {C : ℕ} (hQ : Full Q C) (h : Vec I)
    (hp : content h = 1) (q : ℕ) [NeZero q] :
    #(ker q (Q.mixed h)ᵀ) ≤ C^18 * q^10 := by
  apply le_of_mul_le_mul_right _ (pow_pos (NeZero.pos q) (Fintype.card J))
  rw [ker_dual,mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (hQ.ker_direct h hp q)

end TruthMines.GenericCubics
