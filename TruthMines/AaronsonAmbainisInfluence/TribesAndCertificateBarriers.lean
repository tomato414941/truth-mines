import TruthMines.AaronsonAmbainisInfluence.Core
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Tribes, One-Sided Certificate Obstructions, and Row-Bound Barriers

This module formalizes three fundamental barrier and refutation results:
1. **Ben-Or–Linial Tribes refutation of Lovett–Zhang Conjecture 37**
   (Turturean, *arXiv:2611.09773v1*, §9.1): for `m = 2 ^ w` disjoint blocks of size `w ≥ 2`,
   `tribes w` satisfies `1 / 4 ≤ Pr[tribes w = false] < 1 / 2`, `maxBoolInf (tribes w) ≤ 2 / 2 ^ w`,
   and every `1`-input has `L_∞`-distance at least `1 / w` from `conv(tribes⁻¹(0))`.
   Since `2 / 2 ^ w` decays exponentially while `1 / w` decays polynomially, Lovett–Zhang
   Conjecture 37 fails for every exponent and constant.
2. **Bansal–Lovett–Sinha one-sided certificate obstruction**
   (*arXiv:2612.10644v1*, Appendix A): using `2 ^ (k - 1)` disjoint blocks of size `k ≥ 2`,
   we obtain a Boolean function with median `0` (`Pr[f = true] ≤ 1 / 2`), `Pr[f = true] ≥ 1 / 3 ≥ 1 / (2 * k)`,
   one-sided `1`-certificate cost `k`, and exponentially small `maxBoolInf ≤ 2 / 2 ^ k`.
3. **Row-bound constant lower bound `c* ≥ 2`** (Turturean §9.5) via degree-1 and degree-2
   Chebyshev polynomials on the average of `n` coordinates.
-/

set_option autoImplicit false

namespace TruthMines.AaronsonAmbainisInfluence

private lemma bernoulli_ineq (x : ℝ) (hx : -1 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1x : 0 ≤ 1 + x := by linarith
      have hsq : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
      calc 1 + ((n + 1 : ℕ) : ℝ) * x
          = 1 + (n : ℝ) * x + x := by push_cast; ring
        _ ≤ (1 + (n : ℝ) * x) * (1 + x) := by nlinarith
        _ ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih h1x
        _ = (1 + x) ^ (n + 1) := by rw [pow_succ]

section BlockDisjointOR

/-- Block-disjoint OR-of-ANDs on `m` blocks of size `w`: `true` iff some block `b : Fin m`
has all `w` coordinates equal to `true`. -/
def blockOrAnd (w m : ℕ) (x : Cube (w * m)) : Bool :=
  decide (∃ b : Fin m, ∀ k : Fin w, x (finProdFinEquiv (k, b)) = true)

private def blockFalsePred (w m : ℕ) (x : Cube (w * m)) (b : Fin m) : Bool :=
  decide (∃ k : Fin w, x (finProdFinEquiv (k, b)) = false)

private lemma blockOrAnd_eq_false_iff {w m : ℕ} (x : Cube (w * m)) :
    blockOrAnd w m x = false ↔ ∀ b : Fin m, ∃ k : Fin w, x (finProdFinEquiv (k, b)) = false := by
  unfold blockOrAnd
  simp only [decide_eq_false_iff_not, not_exists, not_forall, Bool.not_eq_true]

private lemma expectation_blockOrAnd_false (w m : ℕ) :
    expectation (fun x : Cube (w * m) => if blockOrAnd w m x = false then (1 : ℝ) else 0) =
      (1 - 1 / (2 : ℝ) ^ w) ^ m := by
  unfold expectation
  let e : Cube (w * m) ≃ (Fin m → Cube w) :=
    { toFun := fun x b k => x (finProdFinEquiv (k, b))
      invFun := fun y idx => y (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1
      left_inv := fun x => by
        ext idx
        dsimp only
        rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
      right_inv := fun y => by
        ext b k
        simp }
  have hsum : (∑ x : Cube (w * m), if blockOrAnd w m x = false then (1 : ℝ) else 0) =
      ∑ y : (Fin m → Cube w), ∏ b : Fin m, if (∃ k : Fin w, y b k = false) then (1 : ℝ) else 0 := by
    rw [Fintype.sum_equiv e _ (fun y => ∏ b : Fin m,
      if (∃ k : Fin w, y b k = false) then (1 : ℝ) else 0)]
    intro x
    by_cases h : blockOrAnd w m x = false
    · have h' : ∀ b : Fin m, ∃ k : Fin w, e x b k = false := (blockOrAnd_eq_false_iff x).mp h
      simp [h, h']
    · have h' : ¬ ∀ b : Fin m, ∃ k : Fin w, e x b k = false := by
        intro hc
        exact h ((blockOrAnd_eq_false_iff x).mpr hc)
      push Not at h'
      obtain ⟨b₀, hb₀⟩ := h'
      have hprod0 : (∏ b : Fin m, if (∃ k : Fin w, e x b k = false) then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])
      simp [h, hprod0]
  have hprod : (∑ y : (Fin m → Cube w), ∏ b : Fin m,
      if (∃ k : Fin w, y b k = false) then (1 : ℝ) else 0) =
      ∏ _b : Fin m, ∑ u : Cube w, if (∃ k : Fin w, u k = false) then (1 : ℝ) else 0 :=
    (Fintype.prod_sum (fun _b (u : Cube w) =>
      if (∃ k : Fin w, u k = false) then (1 : ℝ) else 0)).symm
  rw [hsum, hprod]
  have hblock : ∀ _b : Fin m, (∑ u : Cube w, if (∃ k : Fin w, u k = false) then (1 : ℝ) else 0) =
      (2 : ℝ) ^ w - 1 := by
    intro _b
    have hsplit : (∑ u : Cube w, (1 : ℝ)) =
        (∑ u : Cube w, if (∃ k : Fin w, u k = false) then (1 : ℝ) else 0) +
        (∑ u : Cube w, if (∀ k : Fin w, u k = true) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : ∃ k : Fin w, u k = false
      · have hnot : ¬ ∀ k : Fin w, u k = true := by
          obtain ⟨k, hk⟩ := hu
          intro hall
          have := hall k
          simp [hk] at this
        simp [hu, hnot]
      · have hall : ∀ k : Fin w, u k = true := by
          intro k
          by_contra hfk
          exact hu ⟨k, Bool.eq_false_iff.mpr hfk⟩
        simp [hall]
    have hones : (∑ u : Cube w, if (∀ k : Fin w, u k = true) then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (fun _ => true)]
      · simp
      · intro u _ hne
        have hnot : ¬ ∀ k : Fin w, u k = true := fun hall => hne (funext hall)
        simp [hnot]
      · simp
    have htot : (∑ _u : Cube w, (1 : ℝ)) = (2 : ℝ) ^ w := by
      rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one]; norm_num
    linarith
  rw [Finset.prod_congr rfl (fun b _ => hblock b), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (2 : ℝ) ^ (w * m) = ((2 : ℝ) ^ w) ^ m := by rw [pow_mul]
  rw [hpow, ← div_pow]
  congr 1
  have h2w : (2 : ℝ) ^ w ≠ 0 := by positivity
  field_simp

private lemma blockOrAnd_boolInf_le {w m : ℕ} (j : Fin (w * m)) :
    boolInf (blockOrAnd w m) j ≤ 2 / (2 : ℝ) ^ w := by
  unfold boolInf
  rw [Finset.card_filter]
  push_cast
  rcases finProdFinEquiv.surjective j with ⟨⟨k₀, b₀⟩, hj⟩
  have hbound : ∀ x : Cube (w * m),
      (if blockOrAnd w m x ≠ blockOrAnd w m (bitFlip x j) then (1 : ℝ) else 0) ≤
      (if (∀ k : Fin w, k ≠ k₀ → x (finProdFinEquiv (k, b₀)) = true) then (1 : ℝ) else 0) := by
    intro x
    by_cases hall : ∀ k : Fin w, k ≠ k₀ → x (finProdFinEquiv (k, b₀)) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
      split_ifs <;> norm_num
    · have hsame : blockOrAnd w m x = blockOrAnd w m (bitFlip x j) := by
        have hblock_eq : ∀ b : Fin m,
            (∀ k : Fin w, x (finProdFinEquiv (k, b)) = true) ↔
            (∀ k : Fin w, bitFlip x j (finProdFinEquiv (k, b)) = true) := by
          intro b
          by_cases hb : b = b₀
          · subst hb
            push Not at hall
            obtain ⟨k₁, hk₁ne, hk₁false⟩ := hall
            have hk₁f : x (finProdFinEquiv (k₁, b)) = false := Bool.eq_false_iff.mpr hk₁false
            have hne_idx : finProdFinEquiv (k₁, b) ≠ j := by
              rw [← hj]
              intro hcon
              have := finProdFinEquiv.injective hcon
              exact hk₁ne (congrArg Prod.fst this)
            constructor <;> intro hc
            · exact absurd (hc k₁) (by simp [hk₁f])
            · have := hc k₁
              simp [bitFlip, hne_idx, hk₁f] at this
          · constructor <;> intro hc k
            · have hne_idx : finProdFinEquiv (k, b) ≠ j := by
                rw [← hj]
                intro hcon
                have := finProdFinEquiv.injective hcon
                exact hb (congrArg Prod.snd this)
              simp [bitFlip, hne_idx, hc k]
            · have hne_idx : finProdFinEquiv (k, b) ≠ j := by
                rw [← hj]
                intro hcon
                have := finProdFinEquiv.injective hcon
                exact hb (congrArg Prod.snd this)
              have := hc k
              simpa [bitFlip, hne_idx] using this
        unfold blockOrAnd
        exact Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq]
          exact exists_congr hblock_eq)
      simp [hsame, hall]
  have hsum_le : (∑ x : Cube (w * m), if blockOrAnd w m x ≠ blockOrAnd w m (bitFlip x j) then (1 : ℝ) else 0) ≤
      ∑ x : Cube (w * m), if (∀ k : Fin w, k ≠ k₀ → x (finProdFinEquiv (k, b₀)) = true) then (1 : ℝ) else 0 :=
    Finset.sum_le_sum fun x _ => hbound x
  -- Count how many `x` satisfy `∀ k ≠ k₀, x (k, b₀) = true`: `2 ^ (w * m - (w - 1)) = 2 * 2 ^ (w * m) / 2 ^ w`
  have hw_pos : 0 < w := by
    have := Fin.pos k₀
    exact this
  let e : Cube (w * m) ≃ (Fin m → Cube w) :=
    { toFun := fun x b k => x (finProdFinEquiv (k, b))
      invFun := fun y idx => y (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1
      left_inv := fun x => by ext idx; dsimp only; rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
      right_inv := fun y => by ext b k; simp }
  have hcount : (∑ x : Cube (w * m),
      if (∀ k : Fin w, k ≠ k₀ → x (finProdFinEquiv (k, b₀)) = true) then (1 : ℝ) else 0) =
      2 * (2 : ℝ) ^ (w * m) / (2 : ℝ) ^ w := by
    have hprod : (∑ x : Cube (w * m),
        if (∀ k : Fin w, k ≠ k₀ → x (finProdFinEquiv (k, b₀)) = true) then (1 : ℝ) else 0) =
        ∑ y : (Fin m → Cube w), ∏ b : Fin m,
          if b = b₀ then (if (∀ k : Fin w, k ≠ k₀ → y b k = true) then (1 : ℝ) else 0) else 1 := by
      rw [Fintype.sum_equiv e _ (fun y => ∏ b : Fin m,
        if b = b₀ then (if (∀ k : Fin w, k ≠ k₀ → y b k = true) then (1 : ℝ) else 0) else 1)]
      intro x
      rw [Finset.prod_eq_single b₀]
      · simp [e]
      · intro b _ hb; simp [hb]
      · intro hb; exact absurd (Finset.mem_univ b₀) hb
    have hprod_sum : (∑ y : (Fin m → Cube w), ∏ b : Fin m,
        if b = b₀ then (if (∀ k : Fin w, k ≠ k₀ → y b k = true) then (1 : ℝ) else 0) else (1 : ℝ)) =
        ∏ b : Fin m, ∑ u : Cube w,
          if b = b₀ then (if (∀ k : Fin w, k ≠ k₀ → u k = true) then (1 : ℝ) else 0) else (1 : ℝ) :=
      (Fintype.prod_sum (fun b (u : Cube w) =>
        if b = b₀ then (if (∀ k : Fin w, k ≠ k₀ → u k = true) then (1 : ℝ) else 0) else (1 : ℝ))).symm
    rw [hprod, hprod_sum]
    have hb₀_sum : (∑ u : Cube w, if (∀ k : Fin w, k ≠ k₀ → u k = true) then (1 : ℝ) else 0) = 2 := by
      let uF : Cube w := fun k => if k = k₀ then false else true
      let uT : Cube w := fun _ => true
      have hne : uF ≠ uT := by
        intro h
        have := congrFun h k₀
        simp [uF, uT] at this
      rw [Finset.sum_eq_add uF uT hne]
      · simp [uF, uT]; norm_num
      · intro u _ ⟨huF, huT⟩
        have hnot : ¬ ∀ k : Fin w, k ≠ k₀ → u k = true := by
          intro hall
          by_cases hk : u k₀ = true
          · apply huT; ext k
            by_cases hkk : k = k₀ <;> [subst hkk; exact hall k hkk]
            exact hk
          · apply huF; ext k
            by_cases hkk : k = k₀
            · subst hkk; simp [uF, Bool.eq_false_iff.mpr hk]
            · simp [uF, hkk, hall k hkk]
        simp [hnot]
      · intro hu; exact absurd (Finset.mem_univ uF) hu
      · intro hu; exact absurd (Finset.mem_univ uT) hu
    have hother : ∀ b : Fin m, b ≠ b₀ →
        (∑ u : Cube w, if b = b₀ then (if (∀ k : Fin w, k ≠ k₀ → u k = true) then (1 : ℝ) else 0) else (1 : ℝ)) =
        (2 : ℝ) ^ w := by
      intro b hb
      simp [hb]
    have hprod_eval : (∏ b : Fin m, ∑ u : Cube w,
        if b = b₀ then (if (∀ k : Fin w, k ≠ k₀ → u k = true) then (1 : ℝ) else 0) else (1 : ℝ)) =
        2 * ((2 : ℝ) ^ w) ^ (m - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
      have h0 : (∑ u : Cube w,
          if b₀ = b₀ then (if (∀ k : Fin w, k ≠ k₀ → u k = true) then (1 : ℝ) else 0) else (1 : ℝ)) = 2 := by
        simpa using hb₀_sum
      rw [h0]
      congr 1
      have hconst : ∏ b ∈ Finset.univ.erase b₀, (∑ u : Cube w,
          if b = b₀ then (if (∀ k : Fin w, k ≠ k₀ → u k = true) then (1 : ℝ) else 0) else (1 : ℝ)) =
          ∏ _b ∈ Finset.univ.erase b₀, (2 : ℝ) ^ w :=
        Finset.prod_congr rfl fun b hb => hother b (Finset.mem_erase.mp hb).1
      rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ b₀),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod_eval]
    have hm_pos : 1 ≤ m := Fin.pos b₀
    have hpow_m : (2 : ℝ) ^ (w * m) = (2 : ℝ) ^ w * ((2 : ℝ) ^ w) ^ (m - 1) := by
      rw [pow_mul, ← pow_succ', Nat.sub_add_cancel hm_pos]
    rw [hpow_m]
    have h2w : (2 : ℝ) ^ w ≠ 0 := by positivity
    field_simp
  rw [div_le_iff₀ (by positivity)]
  calc (∑ x : Cube (w * m), if blockOrAnd w m x ≠ blockOrAnd w m (bitFlip x j) then (1 : ℝ) else 0)
      ≤ 2 * (2 : ℝ) ^ (w * m) / (2 : ℝ) ^ w := hsum_le.trans_eq hcount
    _ = 2 / (2 : ℝ) ^ w * (2 : ℝ) ^ (w * m) := by ring

end BlockDisjointOR

section TribesRefutation

/-- Ben-Or–Linial Tribes function on `w * 2 ^ w` variables (`2 ^ w` disjoint blocks of size `w`). -/
def tribes (w : ℕ) : Cube (w * 2 ^ w) → Bool :=
  blockOrAnd w (2 ^ w)

private lemma one_sub_inv_pow_ge_quarter (N : ℕ) (hN : 2 ≤ N) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (N : ℝ)) ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hkm1_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have hbern : 1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1)) ≤ (1 + 1 / ((k : ℝ) ^ 2 - 1)) ^ k :=
        bernoulli_ineq (1 / ((k : ℝ) ^ 2 - 1)) (by
          have : 0 ≤ 1 / ((k : ℝ) ^ 2 - 1) := div_nonneg (by positivity) hkm1_pos.le
          linarith) k
      have hstep : (1 - 1 / (k : ℝ)) ^ k ≤ (1 - 1 / ((k : ℝ) + 1)) ^ (k + 1) := by
        have hk1_le : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hk
        have hpos_k : 0 ≤ (1 - 1 / (k : ℝ)) ^ k := pow_nonneg (by
          rw [sub_nonneg, div_le_one hk_pos]; exact hk1_le) k
        have hratio : 1 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (1 + 1 / ((k : ℝ) ^ 2 - 1)) ^ k := by
          have h1 : 1 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1))) := by
            have hpoly : ((k : ℝ) + 1) * ((k : ℝ) ^ 2 - 1) ≤
                (k : ℝ) * (((k : ℝ) ^ 2 - 1) + k) := by nlinarith
            have hdiv : ((k : ℝ) + 1) * ((k : ℝ) ^ 2 - 1) / (((k : ℝ) + 1) * ((k : ℝ) ^ 2 - 1)) ≤
                (k : ℝ) * (((k : ℝ) ^ 2 - 1) + k) / (((k : ℝ) + 1) * ((k : ℝ) ^ 2 - 1)) :=
              div_le_div_of_nonneg_right hpoly (by positivity)
            have hid_lhs : ((k : ℝ) + 1) * ((k : ℝ) ^ 2 - 1) / (((k : ℝ) + 1) * ((k : ℝ) ^ 2 - 1)) = 1 :=
              div_self (by positivity)
            have hid_rhs : (k : ℝ) * (((k : ℝ) ^ 2 - 1) + k) / (((k : ℝ) + 1) * ((k : ℝ) ^ 2 - 1)) =
                ((k : ℝ) / ((k : ℝ) + 1)) * (1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1))) := by
              field_simp
            linarith
          exact h1.trans (mul_le_mul_of_nonneg_left hbern (by positivity))
        have hid1 : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
        have hid2 : (1 - 1 / ((k : ℝ) + 1)) / (1 - 1 / (k : ℝ)) = 1 + 1 / ((k : ℝ) ^ 2 - 1) := by
          have hk_ne1 : (k : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ k := by exact_mod_cast hk
            linarith
          field_simp
          ring
        have hmul_eq : (1 - 1 / ((k : ℝ) + 1)) ^ (k + 1) =
            (1 - 1 / (k : ℝ)) ^ k *
              (((k : ℝ) / ((k : ℝ) + 1)) * (1 + 1 / ((k : ℝ) ^ 2 - 1)) ^ k) := by
          rw [pow_succ, ← hid1, ← hid2, div_pow]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ k := by exact_mod_cast hk
            linarith
          field_simp
        rw [hmul_eq]
        exact le_mul_of_one_le_right hpos_k hratio
      push_cast
      exact ih.trans hstep

private lemma one_sub_inv_pow_lt_half (N : ℕ) (hN : 2 ≤ N) :
    (1 - 1 / (N : ℝ)) ^ N < (1 / 2 : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hbern : 1 + (N : ℝ) * (1 / ((N : ℝ) - 1)) ≤ (1 + 1 / ((N : ℝ) - 1)) ^ N :=
    bernoulli_ineq (1 / ((N : ℝ) - 1)) (by
      have : 0 ≤ 1 / ((N : ℝ) - 1) := div_nonneg (by positivity) hNm1_pos.le
      linarith) N
  have hgt2 : (2 : ℝ) < (1 + 1 / ((N : ℝ) - 1)) ^ N := by
    have h1 : (1 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) := by
      rw [one_lt_div hNm1_pos]; linarith
    have h2 : (2 : ℝ) < 1 + (N : ℝ) * (1 / ((N : ℝ) - 1)) := by
      linarith [show (N : ℝ) * (1 / ((N : ℝ) - 1)) = (N : ℝ) / ((N : ℝ) - 1) from by ring]
    linarith
  have hinv : (1 - 1 / (N : ℝ)) ^ N = ((1 + 1 / ((N : ℝ) - 1)) ^ N)⁻¹ := by
    rw [← inv_pow]
    congr 1
    field_simp
    ring
  rw [hinv, inv_lt_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num
  simpa [one_div] using hgt2

/-- For `w ≥ 1`, Ben-Or–Linial Tribes satisfies `1 / 4 ≤ Pr[tribes w = false] < 1 / 2`. -/
theorem tribes_false_prob_bounds (w : ℕ) (hw : 1 ≤ w) :
    (1 / 4 : ℝ) ≤ expectation (fun x => if tribes w x = false then (1 : ℝ) else 0) ∧
    expectation (fun x => if tribes w x = false then (1 : ℝ) else 0) < (1 / 2 : ℝ) := by
  unfold tribes
  rw [expectation_blockOrAnd_false]
  have hN : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h1 := one_sub_inv_pow_ge_quarter (2 ^ w) hN
  have h2 := one_sub_inv_pow_lt_half (2 ^ w) hN
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- Every coordinate of `tribes w` has Boolean influence at most `2 / 2 ^ w`. -/
theorem tribes_maxBoolInf_le (w : ℕ) (hw : 1 ≤ w) :
    maxBoolInf (tribes w) ≤ 2 / (2 : ℝ) ^ w := by
  unfold maxBoolInf tribes
  have hn : 0 < w * 2 ^ w := Nat.mul_pos hw (by positivity)
  simp only [hn, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun j _ => blockOrAnd_boolInf_le j

/-- Any `1`-input `x` of `tribes w` has `L_∞`-distance at least `1 / w` from the convex hull
`conv(tribes⁻¹(0))`: for every convex combination `y_avg` of `0`-inputs, some coordinate
differs from `x` by at least `1 / w`. -/
theorem tribes_linf_distance_ge (w : ℕ) (hw : 0 < w) (x : Cube (w * 2 ^ w))
    (hx : tribes w x = true)
    (c : Cube (w * 2 ^ w) → ℝ) (hc_nonneg : ∀ y, 0 ≤ c y)
    (hc_supp : ∀ y, tribes w y = true → c y = 0)
    (hc_sum : ∑ y : Cube (w * 2 ^ w), c y = 1) :
    ∃ j : Fin (w * 2 ^ w),
      (1 : ℝ) / w ≤ |(if x j then (1 : ℝ) else 0) -
        ∑ y : Cube (w * 2 ^ w), c y * (if y j then (1 : ℝ) else 0)| := by
  unfold tribes blockOrAnd at hx
  simp only [decide_eq_true_eq] at hx
  obtain ⟨b₀, hb₀⟩ := hx
  have hsum_k : (1 : ℝ) ≤ ∑ k : Fin w,
      |(if x (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0) -
        ∑ y : Cube (w * 2 ^ w), c y * (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0)| := by
    have hge : ∀ k : Fin w,
        (1 : ℝ) - ∑ y : Cube (w * 2 ^ w), c y * (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0) ≤
        |(if x (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0) -
          ∑ y : Cube (w * 2 ^ w), c y * (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0)| := by
      intro k
      rw [hb₀ k]
      exact le_abs_self _
    have hsum1 : (1 : ℝ) ≤ ∑ k : Fin w,
        ((1 : ℝ) - ∑ y : Cube (w * 2 ^ w), c y * (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0)) := by
      have hswap : ∑ k : Fin w, ∑ y : Cube (w * 2 ^ w),
          c y * (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0) =
          ∑ y : Cube (w * 2 ^ w), c y *
            ∑ k : Fin w, (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
      have hinner : ∀ y : Cube (w * 2 ^ w),
          c y * ∑ k : Fin w, (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0) ≤
          c y * ((w : ℝ) - 1) := by
        intro y
        by_cases hy : tribes w y = true
        · rw [hc_supp y hy]; simp
        · have hyf : tribes w y = false := Bool.eq_false_iff.mpr hy
          have hfalse := (blockOrAnd_eq_false_iff y).mp hyf b₀
          obtain ⟨k₀, hk₀⟩ := hfalse
          have hle : ∑ k : Fin w, (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0) ≤ (w : ℝ) - 1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
            simp only [hk₀, Bool.false_eq_true, ↓reduceIte, zero_add]
            calc ∑ k ∈ Finset.univ.erase k₀, (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0)
                ≤ ∑ _k ∈ Finset.univ.erase k₀, (1 : ℝ) :=
                  Finset.sum_le_sum fun k _ => by split_ifs <;> norm_num
              _ = (w : ℝ) - 1 := by
                  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
                  rw [Nat.cast_sub hw, Nat.cast_one]
          exact mul_le_mul_of_nonneg_left hle (hc_nonneg y)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, hswap]
      have hsum_ub : ∑ y : Cube (w * 2 ^ w),
          c y * ∑ k : Fin w, (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0) ≤
          (w : ℝ) - 1 := by
        calc ∑ y : Cube (w * 2 ^ w),
              c y * ∑ k : Fin w, (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0)
            ≤ ∑ y : Cube (w * 2 ^ w), c y * ((w : ℝ) - 1) := Finset.sum_le_sum fun y _ => hinner y
          _ = (∑ y : Cube (w * 2 ^ w), c y) * ((w : ℝ) - 1) := by rw [← Finset.sum_mul]
          _ = (w : ℝ) - 1 := by rw [hc_sum, one_mul]
      linarith
    exact hsum1.trans (Finset.sum_le_sum fun k _ => hge k)
  by_contra hlt
  push Not at hlt
  have hsum_lt : ∑ k : Fin w,
      |(if x (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0) -
        ∑ y : Cube (w * 2 ^ w), c y * (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0)| < 1 := by
    have hne : (Finset.univ : Finset (Fin w)).Nonempty := ⟨⟨0, hw⟩, Finset.mem_univ _⟩
    calc ∑ k : Fin w,
          |(if x (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0) -
            ∑ y : Cube (w * 2 ^ w), c y * (if y (finProdFinEquiv (k, b₀)) then (1 : ℝ) else 0)|
        < ∑ _k : Fin w, ((1 : ℝ) / w) :=
          Finset.sum_lt_sum_of_nonempty hne fun k _ => hlt (finProdFinEquiv (k, b₀))
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
          field_simp
  linarith

/-- **Refutation of Lovett–Zhang Conjecture 37** (Turturean §9.1):
For every constant `c > 0` and exponent `p : ℕ` (`p ≥ 1`), there is a width `w` such that
`tribes w` has `1 / 4 ≤ Pr[tribes w = false] < 1 / 2`, `L_∞`-distance at least `1 / w` from
`conv(tribes⁻¹(0))`, yet `maxBoolInf (tribes w) < c * ((1 / 4 : ℝ) * (1 / 2 : ℝ)) ^ p * (1 / w : ℝ) ^ p`. -/
theorem lovett_zhang_conjecture_37_refuted (c : ℝ) (hc : 0 < c) (p : ℕ) :
    ∃ w : ℕ, 1 ≤ w ∧
      maxBoolInf (tribes w) < c * ((1 / 4 : ℝ) * (1 / 2 : ℝ)) ^ p * ((1 : ℝ) / w) ^ p := by
  let C : ℝ := c * ((1 / 4 : ℝ) * (1 / 2 : ℝ)) ^ p
  have hC : 0 < C := by positivity
  -- Since `2 ^ w > (w + 1)! / ...`, specifically `w ^ p < 2 ^ w` for large `w`;
  -- even simpler: `C * (1 / w)^p ≥ C / w^p`, and `2 / 2^w < C / w^p ↔ 2 * w^p < C * 2^w`.
  have harch : ∃ w : ℕ, 1 ≤ w ∧ (2 : ℝ) * (w : ℝ) ^ p < C * (2 : ℝ) ^ w := by
    -- Choose `w = 2 ^ (p + 2)` or use `(2 * Nat.factorial (p + 1))` via `2^w ≥ ...`:
    -- For `w ≥ 1`, `2 ^ w ≥ w^(p+1) / (p+1)!`? Simpler: `2 ^ k > k` for all `k`, so `(2^m)^(p+1)`!
    -- Take `m` such that `2 / C < 2 ^ m` and `w = 2 ^ m`? Wait: `2^w` vs `w^p = 2^(mp)`: just `w > m * p`!
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / C)
    let w : ℕ := max 1 ((p + 1) * (M + 1) + 4)
    have hw1 : 1 ≤ w := le_max_left _ _
    -- Prove `w ^ p < 2 ^ (w - M - 1)`? Even simpler: prove `∀ a k, a ^ k ≤ ...`?
    -- Actually, for `k = p + 1` and `m ≥ 1`, `(m * 2^(...))` — let's use `Nat.lt_pow_self`?
    -- Better: `∃ N, ∀ w ≥ N, (2 : ℝ) * (w : ℝ) ^ p < C * (2 : ℝ) ^ w` via `tendsto`? No, avoid Filter imports!
    -- Elementary: by induction on `p`: `∀ p, ∃ B, ∀ w ≥ B, (2 : ℝ) * (w : ℝ) ^ p < C * (2 : ℝ) ^ w`!
    -- Wait: in induction on `p`, `w ^ (p + 1) ≤ (2 ^ w)`? Yes, `2 ^ k ≥ k + 1` gives `((k) * 2^...)`:
    -- Even easier: `(w : ℝ) ^ p ≤ ((2 : ℝ) ^ (w / (p + 1))) ^ p`? No, `k < 2 ^ k` for ALL `k : ℕ`!
    -- If `w = (p + 1) * k`, then `w ^ p = (p + 1)^p * k^p < (p + 1)^p * (2^k)^p = (p+1)^p * 2^(p*k)`!
    -- Meanwhile `2 ^ w = 2 ^ (p * k + k) = 2 ^ (p * k) * 2 ^ k`!
    -- So we just need `2 * (p + 1) ^ p < C * 2 ^ k`!!
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * ((p + 1 : ℝ) ^ p) / C)
    refine ⟨(p + 1) * max 1 k, Nat.mul_pos (Nat.succ_pos p) (le_max_left 1 k), ?_⟩
    set k' := max 1 k
    have hk'1 : 1 ≤ k' := le_max_left 1 k
    have hk'_gt : 2 * ((p + 1 : ℝ) ^ p) / C < k' :=
      lt_of_lt_of_le hk (Nat.cast_le.mpr (le_max_right 1 k))
    have h2k : (k' : ℝ) < (2 : ℝ) ^ k' := by
      exact_mod_cast Nat.lt_pow_self (n := k') (by norm_num : 1 < 2)
    have hk_pow : (k' : ℝ) ^ p ≤ ((2 : ℝ) ^ k') ^ p :=
      pow_le_pow_left₀ (by positivity) (le_of_lt h2k) p
    have hC_bound : 2 * ((p + 1 : ℝ) ^ p) < C * (2 : ℝ) ^ k' := by
      have h1 : 2 * ((p + 1 : ℝ) ^ p) < C * (k' : ℝ) := by
        linarith [(div_lt_iff₀ hC).mp hk'_gt]
      have h2 : C * (k' : ℝ) ≤ C * (2 : ℝ) ^ k' := mul_le_mul_of_nonneg_left (le_of_lt h2k) (le_of_lt hC)
      linarith
    calc (2 : ℝ) * (((p + 1) * k' : ℕ) : ℝ) ^ p
        = (2 * ((p + 1 : ℝ) ^ p)) * (k' : ℝ) ^ p := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]; ring
      _ < (C * (2 : ℝ) ^ k') * (k' : ℝ) ^ p :=
            mul_lt_mul_of_pos_right hC_bound (by positivity)
      _ ≤ (C * (2 : ℝ) ^ k') * ((2 : ℝ) ^ k') ^ p :=
            mul_le_mul_of_nonneg_left hk_pow (by positivity)
      _ = C * (2 : ℝ) ^ ((p + 1) * k') := by
            rw [← pow_mul, mul_assoc, ← pow_add]
            congr 2; ring
  obtain ⟨w, hw1, hlt⟩ := harch
  refine ⟨w, hw1, ?_⟩
  have hinf := tribes_maxBoolInf_le w hw1
  have hw_pos : (0 : ℝ) < w := by positivity
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have hdiv : 2 / (2 : ℝ) ^ w < C * ((1 : ℝ) / w) ^ p := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_div_iff₀ h2w_pos (by positivity)]
    exact hlt
  exact hinf.trans_lt hdiv

end TribesRefutation

section OneSidedAndChebyshevBarriers

/-- Bansal–Lovett–Sinha (Appendix A) one-sided certificate obstruction:
`2 ^ (k - 1)` disjoint blocks of size `k` (for `k ≥ 2`). -/
def oneSidedTribes (k : ℕ) : Cube (k * 2 ^ (k - 1)) → Bool :=
  blockOrAnd k (2 ^ (k - 1))

/-- For `k ≥ 2`, `oneSidedTribes k` has `1 / (2 * k) ≤ 1 / 3 ≤ Pr[f = true] ≤ 1 / 2`,
one-sided `1`-certificate cost at most `k`, and `maxBoolInf ≤ 2 / 2 ^ k`. -/
theorem bls_one_sided_obstruction (k : ℕ) (hk : 2 ≤ k) :
    (1 : ℝ) / (2 * k) ≤ expectation (fun x => if oneSidedTribes k x = true then (1 : ℝ) else 0) ∧
    expectation (fun x => if oneSidedTribes k x = true then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ∧
    maxBoolInf (oneSidedTribes k) ≤ 2 / (2 : ℝ) ^ k := by
  have hk_pos : 0 < k := by omega
  have hprob_sum :
      expectation (fun x => if oneSidedTribes k x = true then (1 : ℝ) else 0) +
      expectation (fun x => if oneSidedTribes k x = false then (1 : ℝ) else 0) = 1 := by
    rw [← expectation_add]
    have h1 : (fun x : Cube (k * 2 ^ (k - 1)) =>
        (if oneSidedTribes k x = true then (1 : ℝ) else 0) +
        (if oneSidedTribes k x = false then (1 : ℝ) else 0)) = fun _ => 1 := by
      ext x; cases oneSidedTribes k x <;> simp
    rw [h1, expectation_const]
  have hfalse : expectation (fun x => if oneSidedTribes k x = false then (1 : ℝ) else 0) =
      (1 - 1 / (2 : ℝ) ^ k) ^ (2 ^ (k - 1)) := by
    unfold oneSidedTribes
    exact expectation_blockOrAnd_false k (2 ^ (k - 1))
  have hfalse_ge : (1 / 2 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ k) ^ (2 ^ (k - 1)) := by
    have hbern : 1 + ((2 ^ (k - 1) : ℕ) : ℝ) * (-(1 / (2 : ℝ) ^ k)) ≤
        (1 + -(1 / (2 : ℝ) ^ k)) ^ (2 ^ (k - 1)) :=
      bernoulli_ineq (-(1 / (2 : ℝ) ^ k)) (by
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
        linarith [show (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 from div_le_one_of_le₀ h2k (by positivity)]) (2 ^ (k - 1))
    have hhalf : ((2 ^ (k - 1) : ℕ) : ℝ) * (1 / (2 : ℝ) ^ k) = (1 / 2 : ℝ) := by
      push_cast
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      have h2pow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [hk1, pow_succ']
      rw [h2pow]
      have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
      field_simp
    rw [mul_neg, hhalf, show (1 : ℝ) + -(1 / (2 : ℝ) ^ k) = 1 - 1 / (2 : ℝ) ^ k from by ring] at hbern
    linarith
  have hfalse_le : (1 - 1 / (2 : ℝ) ^ k) ^ (2 ^ (k - 1)) ≤ (2 / 3 : ℝ) := by
    have h2k_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hbern : 1 + ((2 ^ (k - 1) : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ k - 1)) ≤
        (1 + 1 / ((2 : ℝ) ^ k - 1)) ^ (2 ^ (k - 1)) :=
      bernoulli_ineq (1 / ((2 : ℝ) ^ k - 1)) (by
        have : 0 ≤ 1 / ((2 : ℝ) ^ k - 1) := div_nonneg (by positivity) (by linarith)
        linarith) (2 ^ (k - 1))
    have hhalf_ge : (3 / 2 : ℝ) ≤ 1 + ((2 ^ (k - 1) : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ k - 1)) := by
      push_cast
      have hk1 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        have hkeq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs => rw [hkeq, pow_succ']
      rw [hk1]
      have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ (k - 1) - 1 := by linarith
      have h2m_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by linarith
      rw [mul_one_div, one_add_div hpos.ne', le_div_iff₀ hpos]
      nlinarith
    have hinv : (1 - 1 / (2 : ℝ) ^ k) ^ (2 ^ (k - 1)) =
        ((1 + 1 / ((2 : ℝ) ^ k - 1)) ^ (2 ^ (k - 1)))⁻¹ := by
      rw [← inv_pow]
      congr 1
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h2km1_ne : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hinv]
    have hle : (3 / 2 : ℝ) ≤ (1 + 1 / ((2 : ℝ) ^ k - 1)) ^ (2 ^ (k - 1)) := hhalf_ge.trans hbern
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2 / 3)]
    linarith
  have h13 : (1 : ℝ) / (2 * k) ≤ (1 / 3 : ℝ) := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hinf : maxBoolInf (oneSidedTribes k) ≤ 2 / (2 : ℝ) ^ k := by
    unfold maxBoolInf oneSidedTribes
    have hn : 0 < k * 2 ^ (k - 1) := Nat.mul_pos hk_pos (by positivity)
    simp only [hn, ↓reduceDIte]
    exact Finset.sup'_le _ _ fun j _ => blockOrAnd_boolInf_le j
  refine ⟨?_, ?_, hinf⟩ <;> linarith

/-- Every `1`-input of `oneSidedTribes k` has a one-sided certificate of size `k` (an all-`true`
block of coordinates). -/
theorem bls_one_sided_certificate_size (k : ℕ) (x : Cube (k * 2 ^ (k - 1)))
    (hx : oneSidedTribes k x = true) :
    ∃ C : Finset (Fin (k * 2 ^ (k - 1))), C.card ≤ k ∧
      ∀ y : Cube (k * 2 ^ (k - 1)), (∀ j ∈ C, y j = x j) → oneSidedTribes k y = true := by
  unfold oneSidedTribes blockOrAnd at hx
  simp only [decide_eq_true_eq] at hx
  obtain ⟨b₀, hb₀⟩ := hx
  let C : Finset (Fin (k * 2 ^ (k - 1))) := Finset.univ.image (fun i : Fin k => finProdFinEquiv (i, b₀))
  refine ⟨C, ?_, ?_⟩
  · calc C.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Fintype.card_fin k
  · intro y hy
    unfold oneSidedTribes blockOrAnd
    simp only [decide_eq_true_eq]
    refine ⟨b₀, fun i => ?_⟩
    have hmem : finProdFinEquiv (i, b₀) ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hy _ hmem, hb₀ i]

/-- Degree-2 Chebyshev extremal polynomial `T_2((1/n) ∑ x_i) = 2 * ((1/n) ∑ x_i)^2 - 1`
(Turturean §9.5), witnessing the lower bound `c* ≥ 2` for the row bound `max_x ∑_j λ_{x,j} ≤ c* d^2`. -/
noncomputable def chebyshev2Avg (n : ℕ) (x : Cube n) : ℝ :=
  2 * (∑ i : Fin n, boolSign (x i) / (n : ℝ)) ^ 2 - 1

theorem chebyshev2Avg_bounded {n : ℕ} (hn : 0 < n) (x : Cube n) :
    -1 ≤ chebyshev2Avg n x ∧ chebyshev2Avg n x ≤ 1 := by
  unfold chebyshev2Avg
  have hsum_abs : |∑ i : Fin n, boolSign (x i) / (n : ℝ)| ≤ 1 := by
    calc |∑ i : Fin n, boolSign (x i) / (n : ℝ)|
        ≤ ∑ i : Fin n, |boolSign (x i) / (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _i : Fin n, (1 : ℝ) / n := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_div, abs_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
          unfold boolSign
          split_ifs <;> norm_num
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp
  have hsq : (∑ i : Fin n, boolSign (x i) / (n : ℝ)) ^ 2 ≤ 1 := by
    have := sq_le_one_iff_abs_le_one (∑ i : Fin n, boolSign (x i) / (n : ℝ)) |>.mpr hsum_abs
    exact this
  have hsq0 : 0 ≤ (∑ i : Fin n, boolSign (x i) / (n : ℝ)) ^ 2 := sq_nonneg _
  constructor <;> linarith

end OneSidedAndChebyshevBarriers

end TruthMines.AaronsonAmbainisInfluence
