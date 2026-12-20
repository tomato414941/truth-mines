module

public import TruthMines.GenericCubics.Height
public import TruthMines.SevenQuadratics.Spacing
public import TruthMines.SevenQuadratics.Counting

/-! Project a finite additive subgroup onto one coordinate and bound a lifted progression. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (residue_count count_inj)

abbrev ModVec (α : Type) (q : ℕ) := α → ZMod q
def reduce {α : Type} (q : ℕ) (u : Vec α) : ModVec α q := fun i ↦ u i

variable {α : Type} {q U : ℕ} {K : Finset (ModVec α q)}

structure Closed (K : Finset (ModVec α q)) : Prop where
  zero : 0 ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, x+y ∈ K
  sub : ∀ x ∈ K, ∀ y ∈ K, x-y ∈ K

def proj (i : α) (K : Finset (ModVec α q)) := K.image fun z ↦ z i
def cut (i : α) (K : Finset (ModVec α q)) := K.filter fun z ↦ z i = 0

lemma Closed.restrict (hK : Closed K) (i : α) : Closed (cut i K) where
  zero := mem_filter.mpr ⟨hK.zero,rfl⟩
  add x hx y hy := by
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨hy,h'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hK.add x hx y hy,by simp [h,h']⟩
  sub x hx y hy := by
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨hy,h'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hK.sub x hx y hy,by simp [h,h']⟩

lemma Closed.proj_bound (hK : Closed K) (i : α) : #(cut i K) * #(proj i K) ≤ #K := by
  have he (z) (hz : z ∈ proj i K) : ∃ a ∈ K, a i = z := mem_image.mp hz
  choose! f hf hfi using he
  rw [← card_product]
  apply count_inj fun z ↦ z.1 + f z.2
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact hK.add _ (mem_filter.mp hx).1 _ (hf _ hy)
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_product.mp hx
  obtain ⟨hy,hy'⟩ := mem_product.mp hy
  have h := congrFun he i
  simp only [Pi.add_apply,(mem_filter.mp hx).2,(mem_filter.mp hy).2,zero_add,
    hfi _ hx',hfi _ hy'] at h
  rw [h] at he
  exact Prod.ext (add_right_cancel he) h

lemma Closed.annihilate (hK : Closed K) (i : α) (v) (hv : v ∈ K) :
    (#(proj i K) : ZMod q) * v i = 0 := by
  have h : ∑ a ∈ proj i K, (a + v i) = ∑ a ∈ proj i K, a := by
    refine sum_nbij' (· + v i) (· - v i) ?_ ?_ (by simp) (by simp) (by simp)
    · intro a ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨u+v,hK.add _ hu _ hv,rfl⟩
    · intro a ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨u-v,hK.sub _ hu _ hv,rfl⟩
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,add_eq_left] using h

lemma Closed.choices (hK : Closed K) (i : α) (t : Finset (Vec α))
    (ht : ∀ x ∈ t, ∀ y ∈ t, reduce q x - reduce q y ∈ K)
    (hu : ∀ x ∈ t, (x i).natAbs ≤ 2*U) :
    q * #(t.image fun x ↦ x i) ≤ q + 4*U * #(proj i K) := by
  let m := #(proj i K)
  have hm : 0 < m := card_pos.mpr ⟨_,mem_image_of_mem (fun z ↦ z i) hK.zero⟩
  let s := t.image fun x ↦ x i
  let f := fun a : ℤ ↦ (m:ℤ)*a
  have hi : Set.InjOn f s := fun _ _ _ _ he ↦ mul_left_cancel₀ (by positivity : (m:ℤ) ≠ 0) he
  have hc : ∀ x ∈ s.image f, ∀ y ∈ s.image f, (x : ZMod q) = y := by
    intro x hx y hy
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ha'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hb'
    have hh := hK.annihilate i _ (ht _ ha _ hb)
    simpa only [f,Int.cast_mul,Int.cast_natCast,Pi.sub_apply,reduce,mul_sub,sub_eq_zero] using hh
  have hr := residue_count (j := 1) (D := 4*U*m) hc (by
    intro x hx y hy
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ha'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hb'
    have := hu a ha
    have := hu b hb
    have hh : a i - b i ≤ (↑(4*U) : ℤ) := by omega
    unfold f
    rw [Nat.cast_one,one_mul,← mul_sub,Nat.cast_mul,mul_comm (↑(4*U) : ℤ)]
    exact mul_le_mul_of_nonneg_left hh (by positivity))
  rwa [mul_one,card_image_of_injOn hi] at hr

end TruthMines.GenericCubics
