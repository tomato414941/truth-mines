module

public import TruthMines.GenericCubics.Projection

/-! Successive projections count a subgroup coset in an integer box, including boxes shorter than the modulus. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (count)

variable {α : Type} {q U : ℕ} [NeZero q] {K : Finset (ModVec α q)}

lemma max_fiber {β γ : Type} [DecidableEq γ] (t : Finset β) (ht : t.Nonempty) (f : β → γ) :
    ∃ a : γ, #t ≤ #{x ∈ t | f x = a} * #(t.image f) := by
  obtain ⟨a,_,h⟩ := exists_max_image (t.image f) (fun a ↦ #{x ∈ t | f x = a}) (ht.image f)
  exact ⟨a,count f (fun x hx ↦ mem_image_of_mem f hx) fun b hb s hs he ↦
    (card_le_card (show s ⊆ t.filter (fun x ↦ f x = b) from
      fun x hx ↦ mem_filter.mpr ⟨hs hx,he _ hx⟩)).trans (h b hb)⟩

/-- Only coordinates contributing more than two choices need a volume factor.
Track their number without fixing a coordinate ordering. -/
lemma Closed.box (hK : Closed K) (s : Finset α) (t : Finset (Vec α))
    (ht : ∀ x ∈ t, ∀ y ∈ t, reduce q x - reduce q y ∈ K)
    (hu : ∀ x ∈ t, ∀ i ∈ s, (x i).natAbs ≤ 2*U)
    (hinj : ∀ x ∈ t, ∀ y ∈ t, (∀ i ∈ s, x i = y i) → x = y) :
    ∃ k ≤ #s, #t ≤ 8^#s * U^k ∧ #t * q^k ≤ 8^#s * U^k * #K := by
  induction s using Finset.induction_on generalizing t K with
  | empty =>
    have hh : #t ≤ 1 := card_le_one.mpr fun x hx y hy ↦ hinj _ hx _ hy (by simp)
    have hk : 1 ≤ #K := card_pos.mpr ⟨_,hK.zero⟩
    exact ⟨0,by simp [hh,hh.trans hk]⟩
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ]
    by_cases h : t.Nonempty
    swap
    · exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp h]⟩
    obtain ⟨a,ha⟩ := max_fiber t h (fun x ↦ x i)
    let t' := t.filter (fun x ↦ x i = a)
    let d := #(t.image fun x ↦ x i)
    have hd : #t ≤ #t' * d := ha
    have hh := hK.choices i t ht (fun x hx ↦ hu x hx _ (mem_insert_self _ _))
    have hm : #(proj i K) ≤ q := by simpa [ZMod.card] using card_le_univ (proj i K)
    obtain ⟨k,hk,h1,h2⟩ := ih (hK.restrict i) t'
      (by
        intro x hx y hy
        obtain ⟨h0,hx'⟩ := mem_filter.mp hx
        obtain ⟨h3,hy'⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨ht _ h0 _ h3,by simp only [Pi.sub_apply,reduce,hx',hy',sub_self]⟩)
      (fun x hx j hj ↦ hu _ (mem_filter.mp hx).1 _ (mem_insert_of_mem hj))
      (by
        intro x hx y hy he
        apply hinj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        exact he j hj)
    by_cases hsmall : d ≤ 2
    · refine ⟨k,by omega,?_,?_⟩
      · calc
          _ ≤ 8^#s * U^k * 8 := hd.trans (Nat.mul_le_mul h1 (by omega))
          _ = _ := by ring
      · have hb := card_le_card (show cut i K ⊆ K from filter_subset _ _)
        calc
          _ ≤ #t' * q^k * d := (Nat.mul_le_mul_right _ hd).trans (le_of_eq (by ring))
          _ ≤ 8^#s * U^k * #K * 8 := Nat.mul_le_mul (h2.trans (Nat.mul_le_mul_left _ hb)) (by omega)
          _ = _ := by ring
    have hbig : q*d ≤ 8*U * #(proj i K) := by
      have hh' : q*d ≤ q + 4*U * #(proj i K) := hh
      have hq := Nat.mul_le_mul_left q (show 2 ≤ d by omega)
      linarith
    have hd' : d ≤ 8*U := by
      apply le_of_mul_le_mul_left _ (NeZero.pos q)
      rw [mul_comm q (8*U)]
      exact hbig.trans (Nat.mul_le_mul_left _ hm)
    refine ⟨k+1,by omega,?_,?_⟩
    · exact hd.trans ((Nat.mul_le_mul h1 hd').trans (le_of_eq (by ring)))
    · calc
        _ ≤ #t' * q^k * (q*d) := (Nat.mul_le_mul_right _ hd).trans (le_of_eq (by ring))
        _ ≤ _ := Nat.mul_le_mul h2 hbig
        _ = 8^#s * 8 * U^(k+1) * (#(cut i K) * #(proj i K)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (hK.proj_bound i)

lemma volume_bound {k n b C N : ℕ} (hU : 0 < U) (hC : 0 < C) (hn : b+18 = n)
    (hk : k ≤ n) (h1 : N ≤ 8^n * U^k)
    (h2 : N*q^k ≤ 8^n * U^k * (C^18 * q^b)) :
    N*q^18 ≤ 8^n * C^18 * U^b * (max q U)^18 := by
  by_cases hb : k ≤ b
  · have hh : N ≤ 8^n * C^18 * U^b := h1.trans (Nat.mul_le_mul
      (Nat.le_mul_of_pos_right _ (pow_pos hC _)) (Nat.pow_le_pow_right hU hb))
    exact Nat.mul_le_mul hh (Nat.pow_le_pow_left (le_max_left _ _) _)
  let r := k-b
  have he : b+r = k := by unfold r; omega
  have hr : r ≤ 18 := by omega
  have hh : N*q^r ≤ 8^n * C^18 * U^b * U^r := by
    apply le_of_mul_le_mul_left _ (pow_pos (NeZero.pos q) b)
    rw [← he,pow_add,pow_add] at h2
    exact (le_of_eq (by ring : q^b * (N*q^r) = N*(q^b*q^r))).trans
      (h2.trans (le_of_eq (by ring)))
  calc
    _ = N*q^r*q^(18-r) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hr]
    _ ≤ 8^n * C^18 * U^b * U^r * (max q U)^(18-r) :=
      Nat.mul_le_mul hh (Nat.pow_le_pow_left (le_max_left _ _) _)
    _ ≤ 8^n * C^18 * U^b * (max q U)^r * (max q U)^(18-r) := by gcongr; exact le_max_right _ _
    _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hr]

lemma Closed.volume [Fintype α] {b C : ℕ} (hK : Closed K) (hU : 0 < U) (hC : 0 < C)
    (hn : b+18 = Fintype.card α) (hsize : #K ≤ C^18 * q^b) (t : Finset (Vec α))
    (ht : ∀ x ∈ t, ∀ y ∈ t, reduce q x - reduce q y ∈ K)
    (hu : ∀ x ∈ t, height x ≤ 2*U) :
    #t*q^18 ≤ 8^Fintype.card α * C^18 * U^b * (max q U)^18 := by
  obtain ⟨k,hk,h1,h2⟩ := hK.box univ t ht
    (fun x hx i _ ↦ (coord _ i).trans (hu _ hx))
    (fun _ _ _ _ he ↦ funext fun i ↦ he _ (mem_univ i))
  rw [card_univ] at hk h1 h2
  exact volume_bound hU hC hn hk h1 (h2.trans (Nat.mul_le_mul_left _ hsize))

end TruthMines.GenericCubics
