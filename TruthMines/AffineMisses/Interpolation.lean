module

public import TruthMines.AffineMisses.Moments
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation on the missed pairs
-/

@[expose] public section

namespace AffineMisses

open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime]


abbrev Index (r : ℕ) := Σ i : Fin r, Fin (i.val+1)

lemma count_index (r : ℕ) : 2 * Fintype.card (Index r) = r * (r+1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1), sum_add_distrib, sum_const,
    card_range, smul_eq_mul, mul_one, mul_add, mul_comm 2 (∑ i ∈ range r, i),
    sum_range_id_mul_two]
  cases r <;> simp; ring

def mon (i j : ℕ) (z : Pair p) := z.1 ^ (i-j) * z.2 ^ j

variable {r : ℕ} (A B : Finset (ZMod p))

/-- The basis is grouped by total degree i, then by the exponent j of v. -/
def values (r : ℕ) : (Index r → ZMod p) →ₗ[ZMod p] (↥(misses A B) → ZMod p) where
  toFun c z := ∑ i : Fin r, ∑ j : Fin (i.val+1), c ⟨i,j⟩ * mon i j z.val
  map_add' c e := by ext; simp [add_mul,sum_add_distrib]
  map_smul' c e := by ext; simp [mul_sum,mul_assoc]

private def piece (c : Index r → ZMod p) (d : Fin r) : (ZMod p)[X] :=
  ∑ j : Fin (d.val+1), C (c ⟨d,j⟩) * X ^ j.val

private lemma piece_degree (c : Index r → ZMod p) (d : Fin r) :
    (piece c d).natDegree ≤ d.val := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

private lemma piece_coeff (c : Index r → ZMod p) (d : Fin r) (j : Fin (d.val+1)) :
    (piece c d).coeff j.val = c ⟨d,j⟩ := by
  simp [piece, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj]

private lemma shift_moment {i j a b : ℕ} (hj : j ≤ i)
    (hi : A.card * B.card + 1 + i + a + b ≤ 2*(p-1)) :
    ∑ z ∈ misses A B, weight A B z * (z.1^a*z.2^b) * mon i j z =
      if A.card * B.card + 1 + i + a + b = 2*(p-1)
      then (rootsPoly A ^ B.card * X ^ j * X ^ b).coeff (p-1) else 0 := by
  have he := moment A B (a + (i-j)) (j+b) (by omega)
  rw [show A.card * B.card + 1 + (a + (i-j)) + (j+b) =
    A.card * B.card + 1 + i + a + b by omega, pow_add, ← mul_assoc] at he
  apply Eq.trans _ he
  exact sum_congr rfl fun z _ => by unfold mon; ring

/-- Pair a relation with all complementary monomials. Lower degree terms
disappear and the remaining coefficients are precisely the middle band. -/
private lemma top_vanish (c : Index r → ZMod p) (d : Fin r) (hc : values A B r c = 0)
    (hmax : ∀ i : Fin r, d < i → ∀ j, c ⟨i,j⟩ = 0)
    {a b : ℕ} (hs : A.card * B.card + 1 + d.val + a + b = 2*(p-1)) :
    (rootsPoly A ^ B.card * piece c d * X ^ b).coeff (p-1) = 0 := by
  let W (z : Pair p) := weight A B z * (z.1^a * z.2^b)
  have he : ∑ z ∈ misses A B, W z *
      (∑ i : Fin r, ∑ j : Fin (i.val+1), c ⟨i,j⟩ * mon i j z) = 0 := by
    refine sum_eq_zero fun z hz => ?_
    have h := congrFun hc ⟨z,hz⟩
    exact mul_eq_zero_of_right _ h
  simp_rw [mul_sum] at he
  rw [sum_comm] at he
  have hterm (i : Fin r) :
      ∑ z ∈ misses A B, ∑ j : Fin (i.val+1), W z * (c ⟨i,j⟩ * mon i j z) =
      ∑ j : Fin (i.val+1), c ⟨i,j⟩ *
        ∑ z ∈ misses A B, W z * mon i j z := by
    rw [sum_comm]
    simp_rw [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [hterm] at he
  rw [sum_eq_single_of_mem d (mem_univ _) (by
    intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    rcases lt_or_gt_of_ne hi with h|h
    · have hlt : i.val < d.val := h
      unfold W
      rw [shift_moment _ _ (by omega : j.val ≤ i.val) (by omega),
        ite_eq_right (by omega),mul_zero]
    · rw [hmax _ h, zero_mul])] at he
  apply Eq.trans _ he
  unfold piece
  rw [mul_sum, sum_mul, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  unfold W
  rw [shift_moment _ _ (by omega : j.val ≤ d.val) hs.le, ite_eq_left hs,
    mul_left_comm (rootsPoly A ^ B.card) (C _), mul_assoc (C _), coeff_C_mul]

theorem values_injective (ha : 2 ≤ A.card) (hb : B.Nonempty)
    (hr : A.card * (B.card+1) + 2*r ≤ 2*p) :
    Function.Injective (values A B r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  by_contra hn
  have hne : (univ.filter fun i : Index r => c i ≠ 0).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨⟨d,j⟩,hd,hmax⟩ := exists_max_image _ (fun i : Index r => i.1) hne
  have hq : piece c d ≠ 0 := fun h =>
    (mem_filter.mp hd).2 (by rw [← piece_coeff c d j, h, coeff_zero])
  have hs : A.card * (B.card+1) + 2*d.val + 2 ≤ 2*p := by omega
  obtain ⟨i,hi,hi',he⟩ := middle (card_pos.mpr hb) ha hs hq (piece_degree c d)
  let b := p-1-i
  let a := 2*(p-1) - (A.card * B.card + 1 + d.val + b)
  have hu : A.card * B.card + 1 + d.val + a + b = 2*(p-1) := by
    unfold a b
    omega
  have hv := top_vanish A B c d hc (fun l hl m => by
    by_contra h
    exact hl.not_ge (hmax ⟨l,m⟩ (mem_filter.mpr ⟨mem_univ _,h⟩))) hu
  rw [coeff_mul_X_pow', ite_eq_left (show b ≤ p-1 by unfold b; omega),
    show p-1-b = i by unfold b; omega] at hv
  exact he hv

end

end AffineMisses
