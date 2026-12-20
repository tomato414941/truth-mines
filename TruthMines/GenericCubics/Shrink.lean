module

public import TruthMines.GenericCubics.Lift

/-! Subtract and divide in the smaller of the two modular images. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix
open SevenQuadratics (count count_inj)

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
  {X T L r U : ℕ} {k : ZMod L} {A : Matrix α β ℤ}

lemma shrink_difference (hr : 0 < r) (hu : X ≤ r*U)
    {x y u : Vec β} {b c v : Vec α}
    (hx : height x ≤ X) (hy : height y ≤ X)
    (hb : height (errorVec k A x b) ≤ 4*T)
    (hc : height (errorVec k A y c) ≤ 4*T)
    (he : x-y = (r:ℤ) • u) (hf : b-c = (r:ℤ) • v) :
    u ∈ shrunk k A X T U := by
  apply mem_filter.mpr
  constructor
  · rw [mem_cube]
    apply le_of_mul_le_mul_left _ hr
    rw [← height_nat,← he,mul_left_comm,two_mul]
    exact (height_sub _ _).trans (Nat.add_le_add (hx.trans hu) (hy.trans hu))
  refine ⟨v,?_⟩
  have hh : errorVec k A x b - errorVec k A y c = (r:ℤ) • errorVec k A u v := by
    unfold errorVec
    rw [sub_sub_sub_comm,← smul_sub,← smul_sub,← mulVec_sub,he,hf,mulVec_smul,
      smul_comm _ (r:ℤ),smul_comm (L:ℤ) (r:ℤ),smul_sub]
  have hs := (height_sub _ _).trans (Nat.add_le_add hb hc)
  rw [hh,height_nat] at hs
  calc
    _ ≤ r*U*height (errorVec k A u v) := Nat.mul_le_mul_right _ hu
    _ = r*height (errorVec k A u v)*U := by ring
    _ ≤ (4*T+4*T)*U := Nat.mul_le_mul_right _ hs
    _ = _ := by ring

lemma shrink_fiber (hr : 0 < r) (hu : X ≤ r*U)
    (z : Vec β → Vec α) (hz : ∀ x ∈ near k A X T, height (errorVec k A x (z x)) ≤ 4*T)
    (s : Finset (Vec β)) (hs : s ⊆ near k A X T)
    (hj : ∀ x ∈ s, ∀ y ∈ s, joint r x (z x) = joint r y (z y)) :
    #s ≤ #(shrunk k A X T U) := by
  by_cases hn : s.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨y,hy⟩ := hn
  have hd (x) (hx : x ∈ s) : ∃ u, x-y = (r:ℤ) • u :=
    reduce_eq (funext fun i ↦ congrFun (hj _ hx _ hy) (.inl i))
  choose! f hf using hd
  apply count_inj f
  · intro x hx
    obtain ⟨v,hv⟩ := reduce_eq (u := z x) (v := z y) (q := r)
      (funext fun i ↦ congrFun (hj _ hx _ hy) (.inr i))
    exact shrink_difference hr hu (mem_cube.mp (mem_filter.mp (hs hx)).1)
      (mem_cube.mp (mem_filter.mp (hs hy)).1) (hz _ (hs hx)) (hz _ (hs hy)) (hf _ hx) hv
  intro x hx w hw he
  exact sub_left_inj.mp (by rw [hf _ hx,hf _ hw,he])

def Contracts (k : ZMod L) (A : Matrix α β ℤ) (X T U : ℕ) :=
  #(near k A X T) * U^Fintype.card β ≤ #(shrunk k A X T U) * (2*X)^Fintype.card β

lemma shrink_image (hr : 0 < r) (hu : X ≤ r*U) (hv : r*U ≤ 2*X)
    (z : Vec β → Vec α) (hz : ∀ x ∈ near k A X T, height (errorVec k A x (z x)) ≤ 4*T)
    (he : #((near k A X T).image (fun x ↦ joint r x (z x))) ≤ r^Fintype.card β) :
    Contracts k A X T U := by
  have hh : #(near k A X T) ≤ #(shrunk k A X T U) * r^Fintype.card β := by
    apply le_trans _ (Nat.mul_le_mul_left _ he)
    apply count (fun x ↦ joint r x (z x)) (fun x hx ↦ mem_image_of_mem _ hx)
    exact fun _ _ s hs hj ↦ shrink_fiber hr hu z hz s hs
      fun x hx y hy ↦ (hj x hx).trans (hj y hy).symm
  unfold Contracts
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)

lemma shrink_either [DecidableEq α] [NeZero L] (p : Period X T L)
    (ha : Fintype.card α ≤ 28) (hb : Fintype.card β ≤ 28)
    (hU : 0 < U) (hu : U ≤ X) (k : ZMod L) (A : Matrix α β ℤ) :
    Contracts k A X T U ∨ Contracts k Aᵀ X T U := by
  let r := X/U + 1
  have hr : 0 < r := Nat.succ_pos _
  let : NeZero r := ⟨hr.ne'⟩
  have hl : X ≤ r*U := by
    unfold r
    rw [add_mul,one_mul,mul_comm (X/U)]
    have := Nat.div_add_mod X U
    have := Nat.mod_lt X hU
    omega
  have hv : r*U ≤ 2*X := by
    unfold r
    rw [add_mul,one_mul,mul_comm (X/U)]
    have := Nat.div_add_mod X U
    omega
  choose! z hz using fun x (hx : x ∈ near k A X T) ↦ near_lift hx
  choose! b hb' using fun w (hw : w ∈ near k Aᵀ X T) ↦ near_lift hw
  exact (lift_sizes p ha hb k A r z b hz hb').imp (shrink_image hr hl hv z hz)
    (shrink_image hr hl hv b hb')

end TruthMines.GenericCubics
