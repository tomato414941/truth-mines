module

public import TruthMines.RegulatorFields.SignSubgroups
import Mathlib.Data.Fintype.EquivFin

/-!
# An integral labelling of a sequence of triples

In a sign group choose distinct v₀,…,vₙ in a coset of a small subgroup
B. The products of adjacent v's lie back in B. Translating by y moves
the sequence and its adjacent products into two new cosets. These
disjoint sets admit an integral labelling with prescribed increments.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Signs

open scoped Classical

variable {G : Type} [Group G] {D : Subgroup G} {u : signs D} {n : ℕ}

def edge (v : Fin (n+1) → signs D) (y : signs D) (i : Fin n) :=
  v i.castSucc * (y * v i.succ)

structure Labels (u : signs D) (n : ℕ) where
  v : Fin (n+1) → signs D
  y : signs D
  f : signs D → ℤ
  one : f 1 = n + 2
  target : f u = 1
  offset : f y = 0
  left : ∀ i, f (v i) = -(i.val : ℤ)
  right : ∀ i, f (y * v i) = i.val
  step : ∀ i, f (edge v y i) = -1
  translate : ∀ i, f (u * edge v y i) = 0

theorem labels [Fintype (signs D)] (hu : u ≠ 1)
    (h : 2 ^ (n + 2) < Fintype.card (signs D)) : Nonempty (Labels u n) := by
  rw [pow_succ',pow_succ' 2 n] at h
  obtain ⟨B,hb,hc⟩ := Block.build hu n (by omega)
  obtain ⟨C,z,hl,hz,hz',_,hh⟩ := B.grow (by omega)
  obtain ⟨y,hy,hyu⟩ := C.fresh (by omega)
  let b (i : Fin (n+1)) := (B.S.equivFin.symm (Fin.castLE hb i)).val
  have bi : Function.Injective b := fun _ _ he =>
    Fin.ext (congrArg (fun j : Fin B.S.card => j.val) (B.S.equivFin.symm.injective (Subtype.ext he)))
  have bm (i) : b i ∈ B.S := (B.S.equivFin.symm (Fin.castLE hb i)).property
  let v (i) := z * b i
  have vi : Function.Injective v := fun _ _ he => bi (mul_left_cancel he)
  have nv (i) : v i ∉ B.S := B.outside hz' (bm i)
  have cv (i) : v i ∈ C.S := C.mul hz (hl (bm i))
  have vm (i : Fin n) : v i.castSucc * v i.succ ∈ B.S := by
    unfold v
    rw [mul_mul_mul_comm,square,one_mul]
    exact B.mul (bm _) (bm _)
  have vt (i : Fin n) : v i.castSucc * v i.succ ≠ 1 := by
    rw [ne_eq,mul_eq_one]
    exact vi.ne (by simp [Fin.ne_of_val_ne])
  let idx := Function.extend v (fun i => (i.val : ℤ)) (fun _ => 0)
  have hi (i) : idx (v i) = (i.val : ℤ) := vi.extend_apply _ _ _
  let f (a : signs D) : ℤ :=
    if a ∈ C.S then (if a = 1 then n + 2 else -idx a)
    else if a = u then 1
    else if y*a ∈ C.S then (if y*a = 1 then 0 else if y*a ∈ B.S then -1 else idx (y*a))
    else 0
  have hey {a} (ha : a ∈ C.S) :
      f (y*a) = if a = 1 then 0 else if a ∈ B.S then -1 else idx a := by
    have hu' : y * a ≠ u := fun h => hyu (by simpa only [← h,mul_twice] using ha)
    simp only [f,ite_eq_right (C.outside hy ha),ite_eq_right hu',mul_twice,ite_eq_left ha]
  refine ⟨⟨v,y,f,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp [f,C.unit]
  · simp [f,C.avoid]
  · simpa only [mul_one,ite_true] using hey C.unit
  · intro i
    have hn : v i ≠ 1 := fun he => nv i (he.symm ▸ B.unit)
    simp [f,cv i,hn,hi]
  · intro i
    have hn : v i ≠ 1 := fun he => nv i (he.symm ▸ B.unit)
    rw [hey (cv i),ite_eq_right hn,ite_eq_right (nv i),hi]
  · intro i
    rw [edge,mul_left_comm,hey (hl (vm i)),ite_eq_right (vt i),ite_eq_left (vm i)]
  · intro i
    let a := v i.castSucc * v i.succ
    have ca : a ∈ C.S := hl (vm i)
    have h₁ : u * edge v y i ∉ C.S := by
      rw [edge,mul_left_comm (v i.castSucc),← mul_assoc,mul_comm u]
      exact C.outside hyu ca
    have h₂ : u * edge v y i ≠ u := by
      rw [edge,mul_left_comm (v i.castSucc)]
      intro he
      have eq : y*a = 1 := mul_left_cancel (he.trans (mul_one u).symm)
      exact C.outside hy ca (eq.symm ▸ C.unit)
    have h₃ : y * (u * edge v y i) ∉ C.S := by
      rw [edge,mul_left_comm (v i.castSucc),mul_left_comm y u,mul_twice]
      exact C.outside C.avoid ca
    simp [f,h₁,h₂,h₃]

end TruthMines.RegulatorFields.Signs
