module

public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# One-sided cancellative families

For finite set families, unique decoding from the difference with each fixed
erasure set is preserved by appropriate coordinate slices. The weighted
enumerator splits along the same coordinate. The slices themselves are the
standard Mathlib member and nonmember subfamilies.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.Combinatorics.CancellativeFamily

open Finset
open scoped Classical

variable {I : Type*} [DecidableEq I]

/-- Every member of G can be erased from members of F without ambiguity. -/
def Decodes (F G : Finset (Finset I)) : Prop :=
  ∀ a ∈ F, ∀ a' ∈ F, ∀ b ∈ G, a \ b = a' \ b → a = a'

/-- The multivariate weight of a finite family. -/
def weight (F : Finset (Finset I)) (x : I → ℝ) := ∑ a ∈ F, ∏ i ∈ a, x i

omit [DecidableEq I] in
theorem weight_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (F : Finset (Finset I)) :
    0 ≤ weight F x :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun i _ ↦ hx i

variable {i : I} {F G : Finset (Finset I)}

theorem slices_subset_powerset {s : Finset I} (h : F ⊆ (insert i s).powerset) :
    nonMemberSubfamily i F ⊆ s.powerset ∧ memberSubfamily i F ⊆ s.powerset := by
  constructor
  · intro a ha
    obtain ⟨ha,hn⟩ := mem_nonMemberSubfamily.mp ha
    refine mem_powerset.mpr fun j hj ↦ ?_
    exact (mem_insert.mp ((mem_powerset.mp (h ha)) hj)).resolve_left (by rintro rfl; contradiction)
  intro a ha
  obtain ⟨ha,hn⟩ := mem_memberSubfamily.mp ha
  refine mem_powerset.mpr fun j hj ↦ ?_
  have he := mem_insert.mp ((mem_powerset.mp (h ha)) (mem_insert_of_mem hj))
  exact he.resolve_left (by rintro rfl; contradiction)

theorem weight_split (i : I) (F : Finset (Finset I)) (x : I → ℝ) :
    weight F x = weight (nonMemberSubfamily i F) x + x i * weight (memberSubfamily i F) x := by
  unfold weight nonMemberSubfamily memberSubfamily
  rw [sum_image,mul_sum,add_comm]
  · have he (a : Finset I) (ha : a ∈ F.filter (fun a ↦ i ∈ a)) :
        x i * ∏ j ∈ a.erase i, x j = ∏ j ∈ a, x j := by
      exact (mul_comm ..).trans (prod_erase_mul _ _ (mem_filter.mp ha).2)
    rw [sum_congr rfl he]
    exact (sum_filter_add_sum_filter_not F (fun a ↦ i ∈ a) _).symm
  intro a ha b hb he
  dsimp only at he
  exact (erase_injOn' i) (mem_filter.mp ha).2 (mem_filter.mp hb).2 he

theorem Decodes.nonMember (h : Decodes F G) (i : I) :
    Decodes (nonMemberSubfamily i F) (nonMemberSubfamily i G) :=
  fun a ha b hb c hc ↦ h a (mem_nonMemberSubfamily.mp ha).1
    b (mem_nonMemberSubfamily.mp hb).1 c (mem_nonMemberSubfamily.mp hc).1

theorem Decodes.member_nonMember (h : Decodes F G) (i : I) :
    Decodes (memberSubfamily i F) (nonMemberSubfamily i G) := by
  intro a ha b hb c hc he
  obtain ⟨ha,hia⟩ := mem_memberSubfamily.mp ha
  obtain ⟨hb,hib⟩ := mem_memberSubfamily.mp hb
  obtain ⟨hc,hic⟩ := mem_nonMemberSubfamily.mp hc
  have hh := h _ ha _ hb _ hc (by
    ext j
    by_cases hj : j = i
    · simp [hj,hic]
    simpa [hj] using Finset.ext_iff.mp he j)
  simpa [hia,hib] using congrArg (fun s : Finset I ↦ s.erase i) hh

theorem Decodes.union_member (h : Decodes F G) (i : I) :
    Decodes (nonMemberSubfamily i F ∪ memberSubfamily i F) (memberSubfamily i G) := by
  intro a ha b hb c hc he
  rw [union_comm, memberSubfamily_union_nonMemberSubfamily] at ha hb
  obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
  obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
  have hh := h _ ha' _ hb' _ (mem_memberSubfamily.mp hc).1 (by
    ext j
    by_cases hj : j = i
    · simp [hj]
    simpa [hj] using Finset.ext_iff.mp he j)
  rw [hh]

theorem Decodes.disjoint_slices (h : Decodes F G) (hg : (memberSubfamily i G).Nonempty) :
    Disjoint (nonMemberSubfamily i F) (memberSubfamily i F) := by
  obtain ⟨b,hb⟩ := hg
  rw [disjoint_left]
  intro a ha ha'
  have he := h a (mem_nonMemberSubfamily.mp ha).1 _ (mem_memberSubfamily.mp ha').1
    _ (mem_memberSubfamily.mp hb).1 (by
      ext j
      by_cases hj : j = i <;> simp [hj])
  exact (mem_nonMemberSubfamily.mp ha).2 (he.symm ▸ mem_insert_self ..)

end TruthMines.Core.Combinatorics.CancellativeFamily
