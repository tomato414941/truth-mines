module

public import TruthMines.MixedCut.Averages

/-!
# The Boolean cube in coordinates adapted to an XOR shift
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators ComplexConjugate Classical

variable {n k l : ℕ}

abbrev Split (k l n : ℕ) := (Fin k ⊕ Fin l) ≃ Fin n

def join (e : Split k l n) (A : Point k) (B : Point l) : Point n :=
  univ.filter fun i => Sum.elim (fun j => j ∈ A) (fun j => j ∈ B) (e.symm i)

@[simp] theorem left_join (e : Split k l n) (A : Point k) (B : Point l) (j : Fin k) :
    e (.inl j) ∈ join e A B ↔ j ∈ A := by simp [join]

@[simp] theorem right_join (e : Split k l n) (A : Point k) (B : Point l) (j : Fin l) :
    e (.inr j) ∈ join e A B ↔ j ∈ B := by simp [join]

theorem join_size (e : Split k l n) (A : Point k) (B : Point l) :
    (join e A B).card = A.card + B.card := by
  let f := fun i => if i ∈ join e A B then (1:ℕ) else 0
  have h : (join e A B).card = ∑ i, f i := by simp [f]
  rw [h, ← Equiv.sum_comp e f, Fintype.sum_sum_type]
  simp [f]

theorem join_mean (e : Split k l n) (f : Point n → ℂ) :
    (𝔼 x, f x) = 𝔼 B, 𝔼 A, f (join e A B) := by
  have hn : k+l = n := by simpa using Fintype.card_congr e
  have hbij : Function.Bijective (fun z : Point l × Point k => join e z.2 z.1) := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨B,A⟩ ⟨B',A'⟩ hh
      change join e A B = join e A' B' at hh
      apply Prod.ext
      · change B = B'
        ext i
        rw [← right_join e A B i, hh, right_join]
      · change A = A'
        ext i
        rw [← left_join e A B i, hh, left_join]
    · rw [Fintype.card_prod, card_point, card_point, card_point, ← pow_add, add_comm, hn]
  symm
  rw [← expect_product' univ univ (fun B A => f (join e A B)), univ_product_univ]
  exact Fintype.expect_bijective _ hbij _ _ fun _ => rfl

/-- Conditional on the shift, the inside bits are complemented and
the outside bits are retained. -/
theorem split_shift (y : Point n) :
    ∃ e : Split y.card (n-y.card) n,
      ∀ A B, symmDiff (join e A B) y = join e Aᶜ B := by
  let L : Fin y.card ≃ {i // i ∈ y} := (Fintype.equivFinOfCardEq (Fintype.card_coe y)).symm
  let R : Fin (n-y.card) ≃ {i // i ∉ y} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl (fun i => i ∈ y), Fintype.card_coe, Fintype.card_fin])).symm
  let e := (Equiv.sumCongr L R).trans (Equiv.sumCompl (fun i => i ∈ y))
  refine ⟨e, ?_⟩
  intro A B
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  cases i with
  | inl i =>
    have hy : e (.inl i) ∈ y := (L i).2
    simp [mem_symmDiff, hy]
  | inr i =>
    have hy : e (.inr i) ∉ y := (R i).2
    simp [mem_symmDiff, hy]

theorem shift_square (f : Point n → ℂ) :
    ‖𝔼 x, f x‖^2 ≤ 𝔼 y : Point n, ‖𝔼 x, f x * conj (f (symmDiff x y))‖ := by
  have hs : (𝔼 x, f x) * conj (𝔼 x, f x) =
      𝔼 y : Point n, 𝔼 x, f x * conj (f (symmDiff x y)) := by
    rw [conj_mean, Fintype.expect_mul_expect, expect_comm _ _ (fun y x =>
      f x * conj (f (symmDiff x y)))]
    apply expect_congr rfl
    intro x _
    symm
    exact Fintype.expect_bijective (symmDiff x)
      (Function.Involutive.bijective (symmDiff_symmDiff_cancel_left x)) _ _ fun _ => rfl
  apply le_trans _ (mean_norm _)
  rw [← hs, norm_mul, Complex.norm_conj, sq]


end TruthMines.MixedCut
