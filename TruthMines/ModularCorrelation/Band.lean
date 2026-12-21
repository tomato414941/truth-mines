module

public import TruthMines.ModularCorrelation.Independent
public import TruthMines.ModularCorrelation.Reflection
public import TruthMines.ModularCorrelation.Middle
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting the inner family by reflection and binomial estimates
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

/-- At least the top b+1 levels in the truncated cube survive in aggregate. -/
lemma band_bound (L a b : ℕ) :
    ∑ j ∈ Icc (a-b) a, L.choose j ≤ (family L a b).card := by
  classical
  let V := univ.filter (fun A : Finset (Fin L) => A.card ≤ a)
  let F := V.filter (fun A => Fair univ A b)
  let B := V.filter (fun A => ¬ Fair univ A b)
  let H := V.filter (fun A => a-b ≤ A.card)
  let T := V.filter (fun A => ¬ a-b ≤ A.card)
  have he : F = family L a b := by ext; simp [F,V,mem_family]
  have h1 : F.card + B.card = V.card := card_filter_add_card_filter_not _
  have h2 : H.card + T.card = V.card := card_filter_add_card_filter_not _
  have hle : B.card ≤ T.card := by
    let f (A : Finset (Fin L)) := if h : ¬ Fair univ A b then flipPart A (firstCut A b h) else A
    apply card_le_card_of_injOn f
    · intro A hA
      obtain ⟨hva,hfa⟩ := mem_filter.mp hA
      have hs := (mem_filter.mp hva).2
      have hf := flipPart_card hfa
      change f A ∈ T
      simp only [T,V,mem_filter,mem_univ,true_and,f,dite_eq_left hfa]
      omega
    · intro A hA Z hZ hh
      have ha := (mem_filter.mp hA).2
      have hz := (mem_filter.mp hZ).2
      exact flipPart_injective ha hz (by simpa only [f,dite_eq_left ha,dite_eq_left hz] using hh)
  have hh : H.card = ∑ j ∈ Icc (a-b) a, L.choose j := by
    have hmap : Set.MapsTo card (↑H : Set (Finset (Fin L))) ↑(Icc (a-b) a) := by
      intro A hA
      obtain ⟨hva,hlo⟩ := mem_filter.mp hA
      exact mem_Icc.mpr ⟨hlo,(mem_filter.mp hva).2⟩
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_congr rfl
    intro j hj
    have hmem := mem_Icc.mp hj
    have heq : H.filter (fun A => A.card = j) = univ.powersetCard j := by
      ext A
      simp [H,V]
      omega
    rw [heq,card_powersetCard,card_univ,Fintype.card_fin]
  rw [← hh, ← he]
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hle H.card).trans_eq (h2.trans h1.symm))

def cap (m D : ℕ) := (16*m*D)^2 - 4*m*D

lemma cap_bounds {m D : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ D) :
    2 * cap m D + m*(6*D+1+1) ≤ width m D ∧ 4*D ≤ cap m D ∧
    cap m D + 4*m*D = (16*m*D)^2 := by
  have h1 := Nat.mul_le_mul_right D hm
  have h2 := Nat.mul_le_mul_left m hd
  have hs := Nat.le_self_pow (show 2 ≠ 0 by decide) (16*m*D)
  unfold cap width
  rw [show m*(6*D+1+1) = 6*(m*D) + 2*m by ring]
  simp only [Nat.mul_assoc]
  rw [Nat.mul_assoc] at hs
  omega

/-- There are at least a 1/(32m) fraction of inner monomials. -/
lemma inner_count {m D : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ D) :
    2^(width m D) ≤ 32 * m * (family (width m D) (cap m D - (2*D+1)) (2*D-1)).card := by
  obtain ⟨_,hM,he⟩ := cap_bounds hm hd
  have h1 := Nat.mul_le_mul_right D hm
  have hv : 1 ≤ 16*m*D := by nlinarith
  let a := cap m D - (2*D+1)
  let b := 2*D-1
  have hb : (Icc (a-b) a).card = 2*D := by
    rw [Nat.card_Icc]
    unfold a b
    omega
  have hbnd (k : ℕ) (hk : k ∈ Icc (a-b) a) :
      2^(width m D) ≤ 4*(16*m*D)*(width m D).choose k := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    unfold a b at hl
    unfold a at hu
    have hclose : 4*(6*m*D)^2 ≤ (16*m*D)^2 := by
      rw [show 4*(6*m*D)^2 = (12*m*D)^2 by ring]
      exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (m*D)]) _
    apply near_middle hv _ _ hclose
    · omega
    · simp only [Nat.mul_assoc] at he ⊢
      omega
  have h := sum_le_sum hbnd
  rw [sum_const,hb,smul_eq_mul, ← mul_sum] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D by omega)
  refine h.trans ?_
  calc
    _ ≤ 4*(16*m*D)*(family (width m D) a b).card :=
      Nat.mul_le_mul_left _ (band_bound _ _ _)
    _ = 2*D*(32*m*(family (width m D) a b).card) := by ring

end TruthMines.ModularCorrelation
