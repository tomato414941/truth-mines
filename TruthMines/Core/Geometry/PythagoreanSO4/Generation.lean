module

public import TruthMines.Core.Geometry.PythagoreanSO4.Plane
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Givens generation of the real four-dimensional special orthogonal group

Successive plane rotations eliminate the entries below the diagonal in
three columns of a special orthogonal matrix. Orthogonality makes the
first three diagonal entries equal to one, and determinant one fixes
the last sign. This is the classical Givens factorization, applied to
the actual native special orthogonal group.

See G. H. Golub and C. F. Van Loan, *Matrix Computations*,
the Givens QR factorization.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TruthMines.Core.Geometry.PythagoreanSO4

/-- Euclidean radius of the two entries to be combined. -/
def givensRadius (a b : ℝ) : ℝ := Real.sqrt (a^2+b^2)

/-- Cosine of the real Givens operation taking `(a,b)` to the
nonnegative first coordinate, using the identity for a zero pair. -/
def givensCos (a b : ℝ) : ℝ :=
  if givensRadius a b = 0 then 1 else a / givensRadius a b

/-- Sine of the same Givens operation. -/
def givensSin (a b : ℝ) : ℝ :=
  if givensRadius a b = 0 then 0 else -b / givensRadius a b

theorem givensRadius_sq (a b : ℝ) :
    givensRadius a b ^ 2 = a^2+b^2 := by
  unfold givensRadius
  exact Real.sq_sqrt (by positivity)

private theorem givens_pair_zero {a b : ℝ} (h : givensRadius a b = 0) :
    a = 0 ∧ b = 0 := by
  have hh := givensRadius_sq a b
  rw [h] at hh
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem givensCos_sq_add_givensSin_sq (a b : ℝ) :
    givensCos a b ^ 2 + givensSin a b ^ 2 = 1 := by
  by_cases h : givensRadius a b = 0
  · simp [givensCos, givensSin, h]
  · simp [givensCos, givensSin, h]
    field_simp [h]
    nlinarith [givensRadius_sq a b]

theorem givens_second_zero (a b : ℝ) :
    givensSin a b * a + givensCos a b * b = 0 := by
  by_cases h : givensRadius a b = 0
  · obtain ⟨rfl, rfl⟩ := givens_pair_zero h
    simp [givensCos, givensSin]
  · simp [givensCos, givensSin, h]
    field_simp [h]
    ring

theorem givens_first_nonneg (a b : ℝ) :
    0 ≤ givensCos a b * a - givensSin a b * b := by
  by_cases h : givensRadius a b = 0
  · obtain ⟨rfl, rfl⟩ := givens_pair_zero h
    simp [givensCos, givensSin]
  · simp only [givensCos, givensSin, ite_eq_right h]
    have he : a / givensRadius a b * a - (-b / givensRadius a b) * b =
        (a^2+b^2) / givensRadius a b := by ring
    rw [he]
    exact div_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- Perform the Givens operation on rows `i,j`, eliminating the
row-`j` entry in column `k`. -/
def eliminateEntry (M : Matrix (Fin 4) (Fin 4) ℝ) (i j k : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  planeRotation i j (givensCos (M i k) (M j k)) (givensSin (M i k) (M j k)) * M

theorem eliminateEntry_mem_SO (M : Matrix (Fin 4) (Fin 4) ℝ) {i j : Fin 4}
    (h : i ≠ j) (k : Fin 4) (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    eliminateEntry M i j k ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  Submonoid.mul_mem _ (planeRotation_mem_SO h
    (givensCos_sq_add_givensSin_sq (M i k) (M j k))) hM

theorem eliminateEntry_second_zero (M : Matrix (Fin 4) (Fin 4) ℝ) {i j : Fin 4}
    (h : i ≠ j) (k : Fin 4) : eliminateEntry M i j k j k = 0 := by
  rw [eliminateEntry, planeRotation_mul_apply h]
  simpa [h.symm] using givens_second_zero (M i k) (M j k)

theorem eliminateEntry_first_nonneg (M : Matrix (Fin 4) (Fin 4) ℝ) {i j : Fin 4}
    (h : i ≠ j) (k : Fin 4) : 0 ≤ eliminateEntry M i j k i k := by
  rw [eliminateEntry, planeRotation_mul_apply h]
  simpa using givens_first_nonneg (M i k) (M j k)

theorem eliminateEntry_other_row (M : Matrix (Fin 4) (Fin 4) ℝ) {i j : Fin 4}
    (h : i ≠ j) (k : Fin 4) {r : Fin 4} (hri : r ≠ i) (hrj : r ≠ j) (c : Fin 4) :
    eliminateEntry M i j k r c = M r c := by
  rw [eliminateEntry, planeRotation_mul_apply h]
  simp [hri, hrj]

/-- The first `k` columns of the actual matrix are the corresponding
coordinate basis vectors. -/
def FixedInitialColumns (M : Matrix (Fin 4) (Fin 4) ℝ) (k : ℕ) : Prop :=
  ∀ d : Fin 4, d.val < k → ∀ r : Fin 4, M r d = if r = d then 1 else 0

theorem eliminateEntry_fixedInitialColumns (M : Matrix (Fin 4) (Fin 4) ℝ)
    {i j : Fin 4} (hij : i ≠ j) (c : Fin 4) {k : ℕ}
    (hi : k ≤ i.val) (hj : k ≤ j.val) (hM : FixedInitialColumns M k) :
    FixedInitialColumns (eliminateEntry M i j c) k := by
  intro d hd r
  have hid : i ≠ d := by intro e; subst d; omega
  have hjd : j ≠ d := by intro e; subst d; omega
  rw [eliminateEntry, planeRotation_mul_apply hij]
  by_cases hr : r = i
  · subst r
    simp [hid, hjd, hM d hd i, hM d hd j]
  · by_cases hrj : r = j
    · subst r
      simp [hij.symm, hid, hjd, hM d hd i, hM d hd j]
    · simp [hr, hrj, hM d hd r]

/-- Orthogonality is the true column inner-product identity. -/
theorem SO4_column_inner (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i j : Fin 4) :
    ∑ r, M r i * M r j = if i = j then 1 else 0 := by
  have hO : Mᵀ * M = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A:=M)).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun A ↦ A i j) hO

private theorem fixedInitialColumns_off (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {k : Fin 4}
    (hF : FixedInitialColumns M k.val) {r : Fin 4} (hr : r.val < k.val) :
    M r k = 0 := by
  have hrk : r ≠ k := by intro e; subst r; omega
  have hc := SO4_column_inner M hM r k
  have hs : (∑ i, M i r * M i k) = M r k := by
    calc
      (∑ i, M i r * M i k) = ∑ i : Fin 4, if i = r then M r k else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases e : i = r
        · subst i
          simp [hF r hr r]
        · simp [hF r hr i, e]
      _ = M r k := by simp
  rwa [hs, ite_eq_right hrk] at hc

private theorem finish_column (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {k : Fin 4}
    (hF : FixedInitialColumns M k.val) (hdiag : 0 ≤ M k k)
    (hBelow : ∀ r : Fin 4, k.val < r.val → M r k = 0) :
    FixedInitialColumns M (k.val+1) := by
  have ho : ∀ r : Fin 4, r ≠ k → M r k = 0 := by
    intro r hne
    by_cases hr : r.val < k.val
    · exact fixedInitialColumns_off M hM hF hr
    · have hgt : k.val < r.val := by omega
      exact hBelow r hgt
  have hs : (∑ r, M r k * M r k) = M k k * M k k := by
    calc
      (∑ r, M r k * M r k) = ∑ r : Fin 4,
          if r = k then M k k * M k k else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases e : r = k
        · subst r; simp
        · simp [ho r e, e]
      _ = _ := by simp
  have hc := SO4_column_inner M hM k k
  rw [hs, ite_eq_left rfl] at hc
  have hk : M k k = 1 := by nlinarith
  intro d hd r
  by_cases hlt : d.val < k.val
  · exact hF d hlt r
  · have e : d = k := by omega
    subst d
    by_cases he : r = k
    · subst r; simp [hk]
    · simp [ho r he, he]

private theorem last_column_identity (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hF : FixedInitialColumns M 3) : M = 1 := by
  have ho : ∀ r : Fin 4, r ≠ 3 → M r 3 = 0 := by
    intro r hr
    exact fixedInitialColumns_off M hM hF (by omega)
  have he : M = Matrix.diagonal (fun i : Fin 4 ↦ if i = 3 then M 3 3 else 1) := by
    ext r k
    by_cases hk : k = 3
    · subst k
      by_cases hr : r = 3
      · subst r; simp
      · simp [hr, ho r hr]
    · have hlt : k.val < 3 := by omega
      by_cases hr : r = k
      · subst r; simp [hF k hlt k, hk]
      · simp [hF k hlt r, hr]
  have hd := (Matrix.mem_specialOrthogonalGroup_iff.mp hM).2
  rw [he, Matrix.det_diagonal] at hd
  norm_num [Fin.prod_univ_succ] at hd
  simpa [hd] using he

private theorem mem_of_eliminateEntry_mem
    (S : Submonoid (Matrix (Fin 4) (Fin 4) ℝ))
    (hS : ∀ (i j : Fin 4), i ≠ j → ∀ c s : ℝ,
      c^2+s^2 = 1 → planeRotation i j c s ∈ S)
    (M : Matrix (Fin 4) (Fin 4) ℝ) {i j : Fin 4} (hij : i ≠ j) (k : Fin 4)
    (hE : eliminateEntry M i j k ∈ S) : M ∈ S := by
  let c := givensCos (M i k) (M j k)
  let s := givensSin (M i k) (M j k)
  have hcs : c^2+s^2=1 := givensCos_sq_add_givensSin_sq _ _
  have hInv := hS i j hij c (-s) (by nlinarith)
  have hh := S.mul_mem hInv hE
  change planeRotation i j c (-s) * (planeRotation i j c s * M) ∈ S at hh
  rwa [← mul_assoc, planeRotation_mul_inverse hij hcs, one_mul] at hh

/-- Givens rotations generate the actual four-dimensional special
orthogonal group. In particular any submonoid of real matrices
containing every plane rotation contains every element of SO(4). -/
theorem SO4_le_of_planeRotations
    (S : Submonoid (Matrix (Fin 4) (Fin 4) ℝ))
    (hS : ∀ (i j : Fin 4), i ≠ j → ∀ c s : ℝ,
      c^2+s^2 = 1 → planeRotation i j c s ∈ S)
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) : M ∈ S := by
  let M1 := eliminateEntry M 0 1 0
  let M2 := eliminateEntry M1 0 2 0
  let M3 := eliminateEntry M2 0 3 0
  let M4 := eliminateEntry M3 1 2 1
  let M5 := eliminateEntry M4 1 3 1
  let M6 := eliminateEntry M5 2 3 2
  have h1 : M1 ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    eliminateEntry_mem_SO M (by decide) 0 hM
  have h2 : M2 ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    eliminateEntry_mem_SO M1 (by decide) 0 h1
  have h3 : M3 ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    eliminateEntry_mem_SO M2 (by decide) 0 h2
  have h4 : M4 ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    eliminateEntry_mem_SO M3 (by decide) 1 h3
  have h5 : M5 ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    eliminateEntry_mem_SO M4 (by decide) 1 h4
  have h6 : M6 ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    eliminateEntry_mem_SO M5 (by decide) 2 h5
  have hf0 : FixedInitialColumns M3 0 := by intro d hd; omega
  have hBelow0 : ∀ r : Fin 4, (0 : ℕ) < r.val → M3 r 0 = 0 := by
    intro r hr
    have e : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases e with rfl | rfl | rfl
    · change eliminateEntry M2 0 3 0 1 0 = 0
      rw [eliminateEntry_other_row M2 (by decide) 0 (by decide) (by decide)]
      change eliminateEntry M1 0 2 0 1 0 = 0
      rw [eliminateEntry_other_row M1 (by decide) 0 (by decide) (by decide)]
      exact eliminateEntry_second_zero M (by decide) 0
    · change eliminateEntry M2 0 3 0 2 0 = 0
      rw [eliminateEntry_other_row M2 (by decide) 0 (by decide) (by decide)]
      exact eliminateEntry_second_zero M1 (by decide) 0
    · exact eliminateEntry_second_zero M2 (by decide) 0
  have hf1 : FixedInitialColumns M3 1 :=
    finish_column M3 h3 (k:=0) hf0
      (eliminateEntry_first_nonneg M2 (by decide) 0) hBelow0
  have hf1M4 : FixedInitialColumns M4 1 :=
    eliminateEntry_fixedInitialColumns M3 (by decide) 1 (by decide) (by decide) hf1
  have hf1M5 : FixedInitialColumns M5 1 :=
    eliminateEntry_fixedInitialColumns M4 (by decide) 1 (by decide) (by decide) hf1M4
  have hBelow1 : ∀ r : Fin 4, (1 : ℕ) < r.val → M5 r 1 = 0 := by
    intro r hr
    have e : r = 2 ∨ r = 3 := by omega
    rcases e with rfl | rfl
    · change eliminateEntry M4 1 3 1 2 1 = 0
      rw [eliminateEntry_other_row M4 (by decide) 1 (by decide) (by decide)]
      exact eliminateEntry_second_zero M3 (by decide) 1
    · exact eliminateEntry_second_zero M4 (by decide) 1
  have hf2 : FixedInitialColumns M5 2 :=
    finish_column M5 h5 (k:=1) hf1M5
      (eliminateEntry_first_nonneg M4 (by decide) 1) hBelow1
  have hf2M6 : FixedInitialColumns M6 2 :=
    eliminateEntry_fixedInitialColumns M5 (by decide) 2 (by decide) (by decide) hf2
  have hBelow2 : ∀ r : Fin 4, (2 : ℕ) < r.val → M6 r 2 = 0 := by
    intro r hr
    have e : r = 3 := by omega
    subst r
    exact eliminateEntry_second_zero M5 (by decide) 2
  have hf3 : FixedInitialColumns M6 3 :=
    finish_column M6 h6 (k:=2) hf2M6
      (eliminateEntry_first_nonneg M5 (by decide) 2) hBelow2
  have hLast : M6 = 1 := last_column_identity M6 h6 hf3
  have hm6 : M6 ∈ S := by rw [hLast]; exact S.one_mem
  have hm5 : M5 ∈ S := mem_of_eliminateEntry_mem S hS M5 (by decide) 2 hm6
  have hm4 : M4 ∈ S := mem_of_eliminateEntry_mem S hS M4 (by decide) 1 hm5
  have hm3 : M3 ∈ S := mem_of_eliminateEntry_mem S hS M3 (by decide) 1 hm4
  have hm2 : M2 ∈ S := mem_of_eliminateEntry_mem S hS M2 (by decide) 0 hm3
  have hm1 : M1 ∈ S := mem_of_eliminateEntry_mem S hS M1 (by decide) 0 hm2
  exact mem_of_eliminateEntry_mem S hS M (by decide) 0 hm1

end TruthMines.Core.Geometry.PythagoreanSO4

end
