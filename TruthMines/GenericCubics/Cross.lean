module

public import TruthMines.GenericCubics.Phase
public import TruthMines.GenericCubics.Majorant

/-! Evaluate the inner product on a second shift using all coordinates of the mixed derivative. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix ZMod
open scoped ComplexConjugate

variable {L X T : ℕ} [NeZero L]

def corr (Q : Form) (k : ZMod L) (X T : ℕ) (h : Vec I) (x : ModVec I L) :=
  ∑ y : ModVec J L, (smooth X T y:ℂ) * diffPhase Q k h x y

def cross (Q : Form) (k : ZMod L) (X T : ℕ) (h : Vec I) (u : ModVec J L) :=
  ∑ x : ModVec I L, ∑ y : ModVec J L, (major T x:ℂ) *
    ((smooth X T (y+u):ℂ) * diffPhase Q k h x (y+u) *
      conj ((smooth X T y:ℂ) * diffPhase Q k h x y))

lemma second_difference (Q : Form) (k : ZMod L) (X T : ℕ) (h : Vec I) :
    ((∑ x : ModVec I L, major T x * ‖corr Q k X T h x‖^2 : ℝ):ℂ) =
    ∑ u, cross Q k X T h u := by
  simp only [corr,cross,Complex.ofReal_sum,Complex.ofReal_mul,SevenQuadratics.expand_sq,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  symm
  exact Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun _ ↦ rfl)

def fstCoeff (T : ℕ) (v : ModVec W L) :=
  ∑ x : ModVec I L, (major T x:ℂ) * stdAddChar (x ⬝ᵥ (fun i ↦ v (.inl i)))

def sndCoeff (X T : ℕ) (u : ModVec J L) (v : ModVec W L) :=
  ∑ y : ModVec J L, ((smooth X T (y+u):ℂ) * (smooth X T y:ℂ)) *
    stdAddChar (y ⬝ᵥ (fun j ↦ v (.inr j)))

lemma cross_factor (Q : Form) (k : ZMod L) (X T : ℕ) (h : Vec I) (u : ModVec J L) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ cross Q k X T h u =
      c * fstCoeff T (signal k (Q.mixed h) u) * sndCoeff X T u (signal k (Q.mixed h) u) := by
  obtain ⟨c,hc,he⟩ := mixed_phase Q k h u
  refine ⟨c,hc,?_⟩
  let v := signal k (Q.mixed h) u
  have hh (x : ModVec I L) (y : ModVec J L) :
      diffPhase Q k h x (y+u) * conj (diffPhase Q k h x y) =
      c * (stdAddChar (x ⬝ᵥ (fun i ↦ v (.inl i))) * stdAddChar (y ⬝ᵥ (fun j ↦ v (.inr j)))) := by
    rw [he,dotProduct,Fintype.sum_sum_type,AddChar.map_add_eq_mul]
    rfl
  rw [cross,fstCoeff,sndCoeff]
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [map_mul (starRingEnd ℂ),Complex.conj_ofReal]
  linear_combination (major T x:ℂ) * (smooth X T (y+u):ℂ) * (smooth X T y:ℂ) * hh x y

omit [NeZero L] in
lemma short_join {v : ModVec W L}
    (hi : Short T (fun i ↦ v (.inl i))) (hj : Short (T+T) (fun j ↦ v (.inr j))) :
    Short (2*T) v := by
  obtain ⟨x,hx,he⟩ := hi
  obtain ⟨y,hy,hf⟩ := hj
  refine ⟨joinVec x y,height_le ?_,?_⟩
  · intro i
    cases i with
    | inl i => exact (coord x i).trans (by omega)
    | inr j => exact (coord y j).trans (by omega)
  funext i
  cases i with
  | inl i => exact congrFun he i
  | inr j => exact congrFun hf j

end TruthMines.GenericCubics
