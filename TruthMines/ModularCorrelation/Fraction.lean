module

public import TruthMines.ModularCorrelation.Counting
public import TruthMines.ModularCorrelation.Band

/-!
# From the count of inner monomials to a bound for retained rows
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

open scoped Classical

variable {L M b D m k : ℕ} {E K : Type} [Field K] [Fintype E] [NeZero m]

lemma label_count (B : Module.Basis (Label L M b m E) K (Word L → K)) :
    Fintype.card (Label L M b m E) = 2^L := by
  rw [← Module.finrank_eq_card_basis B, Module.finrank_pi, Fintype.card_finset, Fintype.card_fin]

lemma low_count (hm : 2 ≤ m) (hd : 1 ≤ D) (E : Type) [Fintype E] :
    2^(width m D) ≤ 32 * Fintype.card
      {i : Label (width m D) (cap m D) (6*D+1) m E // ¬ high D (gap i)} := by
  let A := family (width m D) (cap m D - (2*D+1)) (2*D-1)
  let T := Label (width m D) (cap m D) (6*D+1) m E
  have hr (x : ↥A) := room_inner (cap_bounds hm hd).2.1 hd x.property
  let f : ZMod m × ↥A → {i : T // ¬ high D (gap i)} := fun z =>
    ⟨Sum.inl (⟨z.2.val,(hr z.2).1⟩,z.1),Nat.not_le.mpr (hr z.2).2⟩
  have hf : Function.Injective f := by
    rintro ⟨t,x⟩ ⟨u,y⟩ he
    have h := Sum.inl.inj (congrArg Subtype.val he)
    have hxy := congrArg (fun z => z.1.val) h
    exact Prod.ext (congrArg Prod.snd h) (Subtype.ext hxy)
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe,ZMod.card] at h
  refine (inner_count hm hd).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

lemma high_count (hm : 2 ≤ m) (hd : 1 ≤ D)
    (B : Module.Basis (Label (width m D) (cap m D) (6*D+1) m E) K (Word (width m D) → K)) :
    (Fintype.card {i : Label (width m D) (cap m D) (6*D+1) m E // high D (gap i)} : ℝ) ≤
      2^(width m D) * (31/32 : ℝ) := by
  let T := Label (width m D) (cap m D) (6*D+1) m E
  have he := label_count B
  have h := low_count hm hd E
  rw [Fintype.card_subtype_compl,he] at h
  have hc := Fintype.card_subtype_le (fun i : T => high D (gap i))
  let H := Fintype.card {i : T // high D (gap i)}
  change 2^(width m D) ≤ 32 * (2^(width m D) - H) at h
  change H ≤ Fintype.card T at hc
  change Fintype.card T = 2^(width m D) at he
  have h1 : 32 * H ≤ 31 * 2^(width m D) := by omega
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num),mul_comm, mul_comm (2 ^ _ : ℝ)]
  exact_mod_cast h1

lemma count_bound (hm : 2 ≤ m) (hd : 1 ≤ D) (k : ℕ)
    (B : Module.Basis (Label (width m D) (cap m D) (6*D+1) m E) K (Word (width m D) → K)) :
    (m : ℝ) * Fintype.card {a : Rows k (width m D) (cap m D) (6*D+1) m E // Keep D a} ≤
      2^(k*width m D) * (1 + (m-1 : ℝ) * (31/32)^k) := by
  let T := Label (width m D) (cap m D) (6*D+1) m E
  let H := Fintype.card {i : T // high D (gap i)}
  have hm1 : 1 ≤ m := by omega
  have hm2 : (0 : ℝ) ≤ m-1 := sub_nonneg.mpr (by exact_mod_cast hm1)
  have h := kept_count D k (width m D) (cap m D) (6*D+1) m E
  rw [label_count B] at h
  calc
    _ ≤ ((2:ℝ)^(width m D))^k + (m-1:ℝ) * (H:ℝ)^k := by
      rw [show (m:ℝ)-1 = ↑(m-1) by rw [Nat.cast_sub hm1,Nat.cast_one]]
      exact_mod_cast h
    _ ≤ ((2:ℝ)^(width m D))^k + (m-1:ℝ) * ((2:ℝ)^(width m D) * (31/32))^k :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (high_count hm hd B) k) hm2) _
    _ = _ := by
      rw [mul_pow,Nat.mul_comm k,pow_mul]
      ring


end TruthMines.ModularCorrelation
