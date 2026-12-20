module

public import TruthMines.GenericCubics.Majorant
public import TruthMines.GenericCubics.Gram

/-! Fourier comparison of the two orientations at the original scale. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix ZMod
open SevenQuadratics (char_sub count_inj norm_ofReal_of_nonneg)
open scoped ComplexConjugate

variable {α β : Type} [Fintype α] [Fintype β] {L T X : ℕ}

lemma signal_dot (k : ZMod L) (A : Matrix α β ℤ) (x : ModVec α L) (y : ModVec β L) :
    signal k A y ⬝ᵥ x = y ⬝ᵥ signal k Aᵀ x := by
  rw [signal,signal,smul_dotProduct,dotProduct_smul,
    show modMat L Aᵀ = (modMat L A)ᵀ from rfl,mulVec_transpose,
    dotProduct_comm _ x,dotProduct_mulVec,dotProduct_comm y]

variable [DecidableEq α] [DecidableEq β] [NeZero L]

lemma transpose_row (p : Period X T L) (k : ZMod L) (A : Matrix α β ℤ)
    {t : Vec α} (ht : t ∈ block α X) :
    ∑ s ∈ block α X, ‖∑ y : ModVec β L,
      (major T y:ℂ) * (stdAddChar (signal k A y ⬝ᵥ reduce L t) *
        conj (stdAddChar (signal k A y ⬝ᵥ reduce L s)))‖ ≤
    (#(near k Aᵀ X T):ℝ) * (mass β * (X:ℝ)^Fintype.card β) := by
  let f (s : Vec α) := signal k Aᵀ (reduce L (t-s))
  let a := (block α X).filter fun s ↦ Short T (f s)
  have he : #a ≤ #(near k Aᵀ X T) := by
    apply count_inj fun s ↦ t-s
    · intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_cube.mpr (block_sub ht hs),he.mono (by omega)⟩
    exact fun _ _ _ _ h ↦ sub_right_inj.mp h
  simp only [← char_sub,← dotProduct_sub,← reduce_sub]
  simp_rw [signal_dot]
  calc
    _ = ∑ s ∈ a, ‖∑ y, (major T y:ℂ) * stdAddChar (y ⬝ᵥ f s)‖ := by
      symm
      refine sum_subset (show a ⊆ block α X from filter_subset _ _) ?_
      intro s hs hn
      have hh : ¬Short T (f s) := fun h ↦ hn (mem_filter.mpr ⟨hs,h⟩)
      change ‖∑ y, (major T y:ℂ) * stdAddChar (y ⬝ᵥ f s)‖ = 0
      rw [(major_limited T).vanish hh,norm_zero]
    _ ≤ ∑ _s ∈ a, (mass β * (X:ℝ)^Fintype.card β) := by
      apply sum_le_sum
      intro s _
      rw [← major_mass (α := β) p]
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun y _ ↦ by
        rw [norm_mul,AddChar.norm_apply,mul_one,norm_ofReal_of_nonneg (major_nn _ _)]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast he)
        (mul_nonneg (mass_pos β).le (by positivity))

lemma transpose_lower (p : Period X T L) (ha : Fintype.card α ≤ 28)
    (hb : Fintype.card β ≤ 28) (k : ZMod L) (A : Matrix α β ℤ) :
    (#(near k A X T):ℝ) * ((X:ℝ)^Fintype.card α/2)^2 ≤
    ∑ y : ModVec β L, major T y * ‖kernel X (signal k A y)‖^2 := by
  have hi : Set.InjOn (reduce (α := β) L) ↑(near k A X T) :=
    fun _ hu _ hv ↦ reduce_inj p.long.1 (mem_cube.mp (mem_filter.mp hu).1)
      (mem_cube.mp (mem_filter.mp hv).1)
  have hh := compare_sq (near k A X T) (fun _ ↦ ((X:ℂ)^Fintype.card α/2)) _ hi
    (major T) (major_nn T) (fun y ↦ kernel X (signal k A y)) (by
      intro x hx
      obtain ⟨hx',he⟩ := mem_filter.mp hx
      have hp := major_ge p hb (y := reduce L x) ⟨x,mem_cube.mp hx',rfl⟩
      rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_ofNat]
      exact (pow_le_pow_left₀ (by positivity) (kernel_lower ha (by rw [p.eq]; nlinarith) he)
        2).trans (le_mul_of_one_le_left (sq_nonneg _) hp))
  simpa only [sum_const,nsmul_eq_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_ofNat] using hh

lemma transpose_bound (p : Period X T L) (ha : Fintype.card α ≤ 28)
    (hb : Fintype.card β ≤ 28) (k : ZMod L) (A : Matrix α β ℤ) :
    (#(near k A X T):ℝ) * (X:ℝ)^Fintype.card α ≤
    4 * mass β * #(near k Aᵀ X T) * (X:ℝ)^Fintype.card β := by
  have h := (transpose_lower p ha hb k A).trans
    (weighted_gram (block α X) univ (major T)
      (fun t y ↦ stdAddChar (signal k A y ⬝ᵥ reduce L t)) (major_nn T))
  have hs := h.trans (sum_le_sum (fun _ ht ↦ transpose_row p k A ht))
  rw [sum_const,nsmul_eq_mul,card_block,Nat.cast_pow] at hs
  have hx := p.x
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (X:ℝ)^Fintype.card α by positivity)
  linarith

end TruthMines.GenericCubics
