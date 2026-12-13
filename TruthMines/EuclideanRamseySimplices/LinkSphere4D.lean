module

public import TruthMines.EuclideanRamseySimplices.SpectralDual
public import TruthMines.EuclideanRamseySimplices.LinkSphere4DChecker

public import TruthMines.Core.TrigHornerSoundness
import TruthMines.EuclideanRamseySimplices.LinkSphere4DCert1
import TruthMines.EuclideanRamseySimplices.LinkSphere4DCert2
import TruthMines.EuclideanRamseySimplices.LinkSphere4DCertInj
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 120-Vertex 4D Regular 600-Cell on `S³` (`IsSphericalCliqueFreeCode 2 120 cell600Sphere4D 20`)

Embeds the 120 unit-quaternion vertices of the regular 600-cell over `ℤ[√5] / 4` on `S³ ⊂ ℝ⁴`
and proves that every unit-chord-avoiding subset has cardinality at most `20` (`γ = 20 / 120 = 1/6`),
yielding the world-record upper bound `α(ℝ⁴, 3) ≤ 2641 / 10000 = 0.2641`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EuclideanRamseySimplices

noncomputable section

open TruthMines.KernelFixedPoint
open TruthMines.Core.EuclideanPeriodization

/-! ## Section 1: Real Embedding of `ℤ[√5] / 4` Coordinates and Quaternion Isometries -/

def q5RawReal (x : Q5Coord) : ℝ :=
  x.1.toReal + x.2.toReal * Real.sqrt 5

def q5VecToSpace (v : Q5Vec4) : Space 4 :=
  WithLp.toLp 2
    ![q5RawReal v.1 / 4, q5RawReal v.2.1 / 4, q5RawReal v.2.2.1 / 4, q5RawReal v.2.2.2 / 4]

/-- The 120 unit-quaternion vertices of the regular 4D 600-cell on `S³ ⊂ ℝ⁴`. -/
def cell600Sphere4D (i : Fin 120) : Space 4 :=
  q5VecToSpace (cell600Get i.1)

def quatMul4D (p q : Space 4) : Space 4 :=
  WithLp.toLp 2
    ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
      p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
      p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
      p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

def space4Cyc (v : Space 4) : Space 4 :=
  WithLp.toLp 2 ![v 0, v 2, v 3, v 1]

def space4Neg1 (v : Space 4) : Space 4 :=
  WithLp.toLp 2 ![v 0, -v 1, v 2, v 3]

private theorem sq_sqrt5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem q5Eq_sound {x y : Q5Coord} (h : q5Eq x y = true) :
    q5RawReal x = q5RawReal y := by
  unfold q5Eq at h
  rw [Bool.and_eq_true] at h
  unfold q5RawReal
  rw [sEq_sound h.1, sEq_sound h.2]

private theorem q5VecEq_sound {u v : Q5Vec4} (h : q5VecEq u v = true) :
    q5VecToSpace u = q5VecToSpace v := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  unfold q5VecEq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  ext k
  fin_cases k
  · dsimp [q5VecToSpace]; rw [q5Eq_sound h0]
  · dsimp [q5VecToSpace]; rw [q5Eq_sound h1]
  · dsimp [q5VecToSpace]; rw [q5Eq_sound h2]
  · dsimp [q5VecToSpace]; rw [q5Eq_sound h3]

private theorem q5Add_rawReal (x y : Q5Coord) :
    q5RawReal (q5Add x y) = q5RawReal x + q5RawReal y := by
  unfold q5Add q5RawReal
  rw [sAdd_toReal, sAdd_toReal]
  ring

private theorem q5Sub_rawReal (x y : Q5Coord) :
    q5RawReal (q5Sub x y) = q5RawReal x - q5RawReal y := by
  unfold q5Sub q5RawReal
  rw [sSub_toReal, sSub_toReal]
  ring

private theorem q5Neg_rawReal (x : Q5Coord) :
    q5RawReal (q5Neg x) = -q5RawReal x := by
  unfold q5Neg q5RawReal
  rw [sNeg_toReal, sNeg_toReal]
  ring

private theorem q5RawMul_rawReal (x y : Q5Coord) :
    q5RawReal (q5RawMul x y) = q5RawReal x * q5RawReal y := by
  unfold q5RawMul q5RawReal
  rw [sAdd_toReal, sMul_toReal, sMulNat_toReal, sMul_toReal, sAdd_toReal, sMul_toReal, sMul_toReal]
  push_cast
  linear_combination -(x.2.toReal * y.2.toReal) * sq_sqrt5

private theorem q5Dot16_rawReal (u v : Q5Vec4) :
    q5RawReal (q5Dot16 u v) =
      16 * ((q5VecToSpace u) 0 * (q5VecToSpace v) 0 + (q5VecToSpace u) 1 * (q5VecToSpace v) 1 +
            (q5VecToSpace u) 2 * (q5VecToSpace v) 2 + (q5VecToSpace u) 3 * (q5VecToSpace v) 3) := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  unfold q5Dot16
  simp only [q5Add_rawReal, q5RawMul_rawReal, q5VecToSpace]
  dsimp
  ring

private theorem q5Scale4_eq_quatMul (p q w : Q5Vec4)
    (h : q5VecEq (q5Scale4 w) (q5QuatMul4 p q) = true) :
    q5VecToSpace w = quatMul4D (q5VecToSpace p) (q5VecToSpace q) := by
  have hsp := q5VecEq_sound h
  rcases p with ⟨w1, x1, y1, z1⟩
  rcases q with ⟨w2, x2, y2, z2⟩
  rcases w with ⟨a0, a1, a2, a3⟩
  ext k
  have hk := congr_arg (fun z : Space 4 => z k) hsp
  fin_cases k <;> {
    dsimp [q5VecToSpace, q5Scale4, q5QuatMul4, quatMul4D] at hk ⊢
    simp only [q5Sub_rawReal, q5Add_rawReal, q5RawMul_rawReal] at hk
    dsimp [q5RawReal] at hk ⊢
    simp only [sMulNat_toReal] at hk
    push_cast at hk
    linarith
  }

private theorem q5VecToSpace_cyc (v : Q5Vec4) :
    q5VecToSpace (q5Cyc v) = space4Cyc (q5VecToSpace v) := by
  rcases v with ⟨v0, v1, v2, v3⟩
  ext k; fin_cases k <;> rfl

private theorem q5VecToSpace_neg1 (v : Q5Vec4) :
    q5VecToSpace (q5Neg1 v) = space4Neg1 (q5VecToSpace v) := by
  rcases v with ⟨v0, v1, v2, v3⟩
  ext k
  fin_cases k
  · rfl
  · dsimp [q5VecToSpace, q5Neg1, space4Neg1]; rw [q5Neg_rawReal]; ring
  · rfl
  · rfl

private theorem space4_norm_sq (u : Space 4) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private theorem space4_dist_sq (u v : Space 4) :
    (dist u v) ^ 2 =
      (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 + (u 3 - v 3) ^ 2 := by
  rw [dist_eq_norm, space4_norm_sq]
  simp

private theorem dist_quatMul4D {q : Space 4} (hq : ‖q‖ = 1) (x y : Space 4) :
    dist (quatMul4D q x) (quatMul4D q y) = dist x y := by
  have hq2 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by
    rw [← space4_norm_sq, hq]; ring
  have hsq : (dist (quatMul4D q x) (quatMul4D q y)) ^ 2 = (dist x y) ^ 2 := by
    rw [space4_dist_sq, space4_dist_sq]
    dsimp [quatMul4D]
    linear_combination
      ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) * hq2
  have h1 : 0 ≤ dist (quatMul4D q x) (quatMul4D q y) := dist_nonneg
  have h2 : 0 ≤ dist x y := dist_nonneg
  nlinarith [sq_nonneg (dist (quatMul4D q x) (quatMul4D q y) - dist x y)]

private theorem dist_space4Cyc (x y : Space 4) :
    dist (space4Cyc x) (space4Cyc y) = dist x y := by
  have hsq : (dist (space4Cyc x) (space4Cyc y)) ^ 2 = (dist x y) ^ 2 := by
    rw [space4_dist_sq, space4_dist_sq]; dsimp [space4Cyc]; ring
  nlinarith [@dist_nonneg _ _ (space4Cyc x) (space4Cyc y), @dist_nonneg _ _ x y]

private theorem dist_space4Neg1 (x y : Space 4) :
    dist (space4Neg1 x) (space4Neg1 y) = dist x y := by
  have hsq : (dist (space4Neg1 x) (space4Neg1 y)) ^ 2 = (dist x y) ^ 2 := by
    rw [space4_dist_sq, space4_dist_sq]; dsimp [space4Neg1]; ring
  nlinarith [@dist_nonneg _ _ (space4Neg1 x) (space4Neg1 y), @dist_nonneg _ _ x y]

/-! ## Section 2: List Verifier Bridge Lemmas -/

private theorem listLenNat_eq {α : Type} : ∀ (xs : List α) (acc : Nat),
    listLenNat xs acc = xs.length + acc
  | [], acc => by simp [listLenNat]
  | _ :: xs, acc => by
    simp only [listLenNat, nat_add_def, listLenNat_eq xs (acc + 1), List.length_cons]
    omega

private theorem listNthNat_eq {α : Type} : ∀ (xs : List α) (cur target : Nat),
    cur ≤ target → listNthNat xs cur target = xs[target - cur]?
  | [], _, _, _ => by simp [listNthNat]
  | x :: xs, cur, target, hle => by
    unfold listNthNat
    by_cases hct : cur = target
    · subst hct; simp
    · have hbeq : Nat.beq cur target = false := by
        rw [nat_beq_def, beq_eq_false_iff_ne]; exact hct
      have hlt : cur + 1 ≤ target := by omega
      have hsub : target - cur = (target - (cur + 1)) + 1 := by omega
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, nat_add_def, listNthNat_eq xs (cur + 1) target hlt,
        hsub, List.getElem?_cons_succ]

private theorem allList_iff {α : Type} (p : α → Bool) :
    ∀ xs : List α, allList p xs = true ↔ ∀ x ∈ xs, p x = true
  | [] => by simp [allList]
  | x :: xs => by
    simp only [allList, Bool.and_eq_true, allList_iff p xs, List.mem_cons, forall_eq_or_imp]

private theorem anyList_iff {α : Type} (p : α → Bool) :
    ∀ xs : List α, anyList p xs = true ↔ ∃ x ∈ xs, p x = true
  | [] => by simp [anyList]
  | x :: xs => by
    simp only [anyList, Bool.or_eq_true, anyList_iff p xs, List.mem_cons, exists_eq_or_imp]

private theorem mem_filterList {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (x : α), x ∈ filterList p xs ↔ x ∈ xs ∧ p x = true
  | [], _ => by simp [filterList]
  | y :: ys, x => by
    unfold filterList
    by_cases hpy : p y = true
    · simp only [hpy, ↓reduceIte, List.mem_cons, mem_filterList p ys]
      constructor
      · rintro (rfl | ⟨hx, hpx⟩)
        · exact ⟨Or.inl rfl, hpy⟩
        · exact ⟨Or.inr hx, hpx⟩
      · rintro ⟨rfl | hx, hpx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hpx⟩
    · simp only [hpy, Bool.false_eq_true, ↓reduceIte, mem_filterList p ys, List.mem_cons]
      constructor
      · rintro ⟨hx, hpx⟩; exact ⟨Or.inr hx, hpx⟩
      · rintro ⟨rfl | hx, hpx⟩
        · simp [hpy] at hpx
        · exact ⟨hx, hpx⟩

private theorem natMemList_iff (x : Nat) :
    ∀ xs : List Nat, natMemList x xs = true ↔ x ∈ xs
  | [] => by simp [natMemList]
  | y :: ys => by
    simp only [natMemList, Bool.or_eq_true, nat_beq_def, beq_iff_eq, natMemList_iff x ys,
      List.mem_cons]

private theorem mem_rangeFrom :
    ∀ (cur n x : Nat), x ∈ rangeFrom cur n ↔ cur ≤ x ∧ x < cur + n
  | _, 0, _ => by simp [rangeFrom]
  | cur, n + 1, x => by
    simp only [rangeFrom, nat_add_def, List.mem_cons, mem_rangeFrom (cur + 1) n x]
    omega

private theorem quarter_lookup_eq {α : Type} (q0 q1 q2 q3 : List α)
    (h0 : q0.length = 30) (h1 : q1.length = 30) (h2 : q2.length = 30) (_h3 : q3.length = 30)
    (i : Nat) (hi : i < 120) :
    (if Nat.blt i 60 then
       if Nat.blt i 30 then listNthNat q0 0 i else listNthNat q1 30 i
     else
       if Nat.blt i 90 then listNthNat q2 60 i else listNthNat q3 90 i) =
    (q0 ++ q1 ++ q2 ++ q3)[i]? := by
  by_cases h60 : i < 60
  · have hb60 : Nat.blt i 60 = true := Nat.blt_eq.mpr h60
    by_cases h30 : i < 30
    · have hb30 : Nat.blt i 30 = true := Nat.blt_eq.mpr h30
      simp only [hb60, hb30, ↓reduceIte, listNthNat_eq q0 0 i (Nat.zero_le i), Nat.sub_zero,
        List.append_assoc]
      rw [List.getElem?_append_left (by omega)]
    · have hb30 : Nat.blt i 30 = false := Bool.eq_false_iff.mpr (fun h => h30 (Nat.blt_eq.mp h))
      simp only [hb60, hb30, ↓reduceIte, Bool.false_eq_true, listNthNat_eq q1 30 i (by omega),
        List.append_assoc]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), h0]
  · have hb60 : Nat.blt i 60 = false := Bool.eq_false_iff.mpr (fun h => h60 (Nat.blt_eq.mp h))
    by_cases h90 : i < 90
    · have hb90 : Nat.blt i 90 = true := Nat.blt_eq.mpr h90
      simp only [hb60, hb90, ↓reduceIte, Bool.false_eq_true, listNthNat_eq q2 60 i (by omega),
        List.append_assoc]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega), h0, h1]
      have hidx : i - 60 = i - 30 - 30 := by omega
      rw [hidx]
    · have hb90 : Nat.blt i 90 = false := Bool.eq_false_iff.mpr (fun h => h90 (Nat.blt_eq.mp h))
      simp only [hb60, hb90, ↓reduceIte, Bool.false_eq_true, listNthNat_eq q3 90 i (by omega),
        List.append_assoc]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), h0, h1, h2]
      have hidx : i - 90 = i - 30 - 30 - 30 := by omega
      rw [hidx]

/-! ## Section 3: Unit Norms, Unit-Chord Adjacency, and Symmetry Group Soundness -/

private theorem cell600_lengths_and_aux :
    cell600Q0.length = 30 ∧ cell600Q1.length = 30 ∧ cell600Q2.length = 30 ∧ cell600Q3.length = 30 ∧
    adj600Q0.length = 30 ∧ adj600Q1.length = 30 ∧ adj600Q2.length = 30 ∧ adj600Q3.length = 30 ∧
    q5VecEq (cell600Get 0) ((sOfNat 4, sZero), (sZero, sZero), (sZero, sZero), (sZero, sZero)) = true ∧
    checkNormsAndAdjAux cell600List adjLists600 = true := by
  have h := cell600_norms_and_adj_valid
  unfold checkNormsAndAdj600 at h
  simp only [Bool.and_eq_true, nat_beq_def, beq_iff_eq, listLenNat_eq, Nat.add_zero] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem cell600List_length : cell600List.length = 120 := by
  have ⟨h1, h2, h3, h4, _⟩ := cell600_lengths_and_aux
  unfold cell600List
  simp [h1, h2, h3, h4]

private theorem adjLists600_length : adjLists600.length = 120 := by
  have ⟨_, _, _, _, h5, h6, h7, h8, _⟩ := cell600_lengths_and_aux
  unfold adjLists600
  simp [h5, h6, h7, h8]

private theorem cell600List_getElem (i : Nat) (hi : i < 120) :
    cell600List[i]'(by rw [cell600List_length]; exact hi) = cell600Get i := by
  have ⟨h1, h2, h3, h4, _⟩ := cell600_lengths_and_aux
  have hq := quarter_lookup_eq cell600Q0 cell600Q1 cell600Q2 cell600Q3 h1 h2 h3 h4 i hi
  have hlt : i < cell600List.length := by rw [cell600List_length]; exact hi
  have hget : (cell600Q0 ++ cell600Q1 ++ cell600Q2 ++ cell600Q3)[i]? =
      some (cell600List[i]'hlt) := List.getElem?_eq_getElem hlt
  unfold cell600Get
  dsimp only
  rw [hq, hget]

private theorem fastAdj600_eq_adjLists (i : Nat) (hi : i < 120) (j : Nat) :
    fastAdj600 i j = natMemList j (adjLists600[i]'(by rw [adjLists600_length]; exact hi)) := by
  have ⟨_, _, _, _, h5, h6, h7, h8, _⟩ := cell600_lengths_and_aux
  have hq := quarter_lookup_eq adj600Q0 adj600Q1 adj600Q2 adj600Q3 h5 h6 h7 h8 i hi
  have hlt : i < adjLists600.length := by rw [adjLists600_length]; exact hi
  have hget : (adj600Q0 ++ adj600Q1 ++ adj600Q2 ++ adj600Q3)[i]? =
      some (adjLists600[i]'hlt) := List.getElem?_eq_getElem hlt
  unfold fastAdj600
  dsimp only
  rw [hq, hget]

private theorem checkAdjRow_at :
    ∀ (vi : Q5Vec4) (nbrs : List Nat) (cur : Nat) (vs : List Q5Vec4),
      checkAdjRow vi nbrs cur vs = true →
      ∀ (k : Nat) (hk : k < vs.length),
        natMemList (cur + k) nbrs = true →
        q5Eq (q5Dot16 vi (vs[k]'hk)) (sOfNat 8, sZero) = true
  | _, _, _, [], _, k, hk, _ => by simp at hk
  | vi, nbrs, cur, vj :: rest, h, 0, _, hmem => by
    unfold checkAdjRow at h
    rw [Bool.and_eq_true, bool_beq_def, beq_iff_eq] at h
    rw [Nat.add_zero] at hmem
    simpa [hmem] using h.1.symm
  | vi, nbrs, cur, _ :: rest, h, k + 1, hk, hmem => by
    unfold checkAdjRow at h
    rw [Bool.and_eq_true, nat_add_def] at h
    have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
    have ih := checkAdjRow_at vi nbrs (cur + 1) rest h.2 k hk'
    rw [show cur + (k + 1) = (cur + 1) + k by omega] at hmem
    exact ih hmem

private theorem checkNormsAndAdjAux_at :
    ∀ (vs : List Q5Vec4) (ns : List (List Nat)),
      checkNormsAndAdjAux vs ns = true →
      ∀ (k : Nat) (hk : k < vs.length) (hkn : k < ns.length),
        q5Eq (q5Dot16 (vs[k]'hk) (vs[k]'hk)) (sOfNat 16, sZero) = true ∧
        checkAdjRow (vs[k]'hk) (ns[k]'hkn) 0 cell600List = true
  | [], _, _, k, hk, _ => by simp at hk
  | _ :: _, [], h, _, _, _ => by simp [checkNormsAndAdjAux] at h
  | _ :: _, _ :: _, h, 0, _, _ => by
    unfold checkNormsAndAdjAux at h
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2⟩
  | _ :: vRest, _ :: nRest, h, k + 1, hk, hkn => by
    unfold checkNormsAndAdjAux at h
    simp only [Bool.and_eq_true] at h
    exact checkNormsAndAdjAux_at vRest nRest h.2 k
      (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hkn)

theorem norm_cell600Sphere4D (i : Fin 120) : ‖cell600Sphere4D i‖ = 1 := by
  have ⟨_, _, _, _, _, _, _, _, _, haux⟩ := cell600_lengths_and_aux
  have hvi := cell600List_getElem i.1 i.2
  have hn := (checkNormsAndAdjAux_at cell600List adjLists600 haux i.1
    (by rw [cell600List_length]; exact i.2) (by rw [adjLists600_length]; exact i.2)).1
  rw [hvi] at hn
  have hraw := q5Eq_sound hn
  rw [q5Dot16_rawReal] at hraw
  have hrhs : q5RawReal (sOfNat 16, sZero) = 16 := by
    unfold q5RawReal; simp
  rw [hrhs] at hraw
  have hnsq : ‖cell600Sphere4D i‖ ^ 2 = 1 := by
    rw [space4_norm_sq]
    unfold cell600Sphere4D
    linarith
  nlinarith [norm_nonneg (cell600Sphere4D i)]

private theorem dist_eq_one_of_fastAdj600 {i j : Fin 120}
    (hadj : fastAdj600 i.1 j.1 = true) :
    dist (cell600Sphere4D i) (cell600Sphere4D j) = 1 := by
  have ⟨_, _, _, _, _, _, _, _, _, haux⟩ := cell600_lengths_and_aux
  have hlenV : i.1 < cell600List.length := by rw [cell600List_length]; exact i.2
  have hlenJ : j.1 < cell600List.length := by rw [cell600List_length]; exact j.2
  have hlenN : i.1 < adjLists600.length := by rw [adjLists600_length]; exact i.2
  have hvi := cell600List_getElem i.1 i.2
  have hvj := cell600List_getElem j.1 j.2
  have ⟨_, hrow⟩ := checkNormsAndAdjAux_at cell600List adjLists600 haux i.1 hlenV hlenN
  rw [hvi] at hrow
  rw [fastAdj600_eq_adjLists i.1 i.2 j.1] at hadj
  have hdot := checkAdjRow_at (cell600Get i.1) (adjLists600[i.1]'hlenN) 0 cell600List hrow j.1 hlenJ
    (by rw [Nat.zero_add]; exact hadj)
  rw [hvj] at hdot
  have hraw := q5Eq_sound hdot
  rw [q5Dot16_rawReal] at hraw
  have hrhs : q5RawReal (sOfNat 8, sZero) = 8 := by
    unfold q5RawReal; simp
  rw [hrhs] at hraw
  have hni : (cell600Sphere4D i) 0 ^ 2 + (cell600Sphere4D i) 1 ^ 2 +
      (cell600Sphere4D i) 2 ^ 2 + (cell600Sphere4D i) 3 ^ 2 = 1 := by
    rw [← space4_norm_sq, norm_cell600Sphere4D i]; ring
  have hnj : (cell600Sphere4D j) 0 ^ 2 + (cell600Sphere4D j) 1 ^ 2 +
      (cell600Sphere4D j) 2 ^ 2 + (cell600Sphere4D j) 3 ^ 2 = 1 := by
    rw [← space4_norm_sq, norm_cell600Sphere4D j]; ring
  have hdsq : (dist (cell600Sphere4D i) (cell600Sphere4D j)) ^ 2 = 1 := by
    rw [space4_dist_sq]
    unfold cell600Sphere4D at hni hnj ⊢
    linarith
  nlinarith [@dist_nonneg _ _ (cell600Sphere4D i) (cell600Sphere4D j)]

/-! ## Section 4: Generator Permutations, Words, and Clique-Cover Tree Soundness -/

private structure IsIsoPerm600 (perm : List Nat) : Prop where
  lt120 : ∀ x < 120, applyPermNat perm x < 120
  inj : ∀ x < 120, ∀ y < 120, applyPermNat perm x = applyPermNat perm y → x = y
  dist_eq : ∀ (i j : Fin 120),
    dist (cell600Sphere4D ⟨applyPermNat perm i.1, lt120 i.1 i.2⟩)
         (cell600Sphere4D ⟨applyPermNat perm j.1, lt120 j.1 j.2⟩) =
      dist (cell600Sphere4D i) (cell600Sphere4D j)

private theorem permOrder_lt_and_inj {perm : List Nat} {ord : Nat} (hord : 1 ≤ ord)
    (h : checkPermOrder perm ord = true) :
    (∀ x < 120, applyPermNat perm x < 120) ∧
    (∀ x < 120, ∀ y < 120, applyPermNat perm x = applyPermNat perm y → x = y) := by
  unfold checkPermOrder at h
  rw [allList_iff] at h
  have hpoint : ∀ x < 120, applyPermNat perm x < 120 ∧ iterPermNat perm ord x = x := by
    intro x hx
    have hm : x ∈ rangeFrom 0 120 := by rw [mem_rangeFrom]; omega
    have hx' := h x hm
    simp only [Bool.and_eq_true, Nat.blt_eq, nat_beq_def, beq_iff_eq] at hx'
    exact hx'
  refine ⟨fun x hx => (hpoint x hx).1, fun x hx y hy hxy => ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : ord ≠ 0) with ⟨m, rfl⟩
  have h1 : iterPermNat perm (m + 1) x = iterPermNat perm m (applyPermNat perm x) := rfl
  have h2 : iterPermNat perm (m + 1) y = iterPermNat perm m (applyPermNat perm y) := rfl
  calc x = iterPermNat perm (m + 1) x := (hpoint x hx).2.symm
    _ = iterPermNat perm m (applyPermNat perm x) := h1
    _ = iterPermNat perm m (applyPermNat perm y) := by rw [hxy]
    _ = iterPermNat perm (m + 1) y := h2.symm
    _ = y := (hpoint y hy).2

private theorem checkLeftMulPerm_at :
    ∀ (qg : Q5Vec4) (vs : List Q5Vec4) (ps : List Nat),
      checkLeftMulPerm qg vs ps = true →
      ∀ (k : Nat) (hk : k < vs.length) (hkp : k < ps.length),
        q5VecEq (q5Scale4 (cell600Get (ps[k]'hkp))) (q5QuatMul4 qg (vs[k]'hk)) = true
  | _, [], [], _, k, hk, _ => by simp at hk
  | _, [], _ :: _, h, _, _, _ => by simp [checkLeftMulPerm] at h
  | _, _ :: _, [], h, _, _, _ => by simp [checkLeftMulPerm] at h
  | _, _ :: _, _ :: _, h, 0, _, _ => by
    unfold checkLeftMulPerm at h
    simp only [Bool.and_eq_true] at h
    exact h.1.2
  | qg, _ :: vRest, _ :: iRest, h, k + 1, hk, hkp => by
    unfold checkLeftMulPerm at h
    simp only [Bool.and_eq_true] at h
    exact checkLeftMulPerm_at qg vRest iRest h.2 k
      (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hkp)

private theorem checkMapPerm_at :
    ∀ (f : Q5Vec4 → Q5Vec4) (vs : List Q5Vec4) (ps : List Nat),
      checkMapPerm f vs ps = true →
      ∀ (k : Nat) (hk : k < vs.length) (hkp : k < ps.length),
        q5VecEq (cell600Get (ps[k]'hkp)) (f (vs[k]'hk)) = true
  | _, [], [], _, k, hk, _ => by simp at hk
  | _, [], _ :: _, h, _, _, _ => by simp [checkMapPerm] at h
  | _, _ :: _, [], h, _, _, _ => by simp [checkMapPerm] at h
  | _, _ :: _, _ :: _, h, 0, _, _ => by
    unfold checkMapPerm at h
    simp only [Bool.and_eq_true] at h
    exact h.1.2
  | f, _ :: vRest, _ :: iRest, h, k + 1, hk, hkp => by
    unfold checkMapPerm at h
    simp only [Bool.and_eq_true] at h
    exact checkMapPerm_at f vRest iRest h.2 k
      (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hkp)

private theorem applyPermNat_eq_getElem (perm : List Nat) (hlen : perm.length = 120)
    (x : Nat) (hx : x < 120) :
    applyPermNat perm x = perm[x]'(by rw [hlen]; exact hx) := by
  unfold applyPermNat
  rw [listNthNat_eq perm 0 x (Nat.zero_le x)]
  simp only [Nat.sub_zero]
  rw [List.getElem?_eq_getElem (by rw [hlen]; exact hx)]

private theorem leftMul_perm_step (g : Nat) (hg : g < 120) (perm : List Nat)
    (hlen : perm.length = 120) (hm : checkLeftMulPerm (cell600Get g) cell600List perm = true)
    (i : Fin 120) :
    q5VecToSpace (cell600Get (applyPermNat perm i.1)) =
      quatMul4D (cell600Sphere4D ⟨g, hg⟩) (cell600Sphere4D i) := by
  have hiV : i.1 < cell600List.length := by rw [cell600List_length]; exact i.2
  have hiP : i.1 < perm.length := by rw [hlen]; exact i.2
  have h1 := checkLeftMulPerm_at (cell600Get g) cell600List perm hm i.1 hiV hiP
  rw [cell600List_getElem i.1 i.2, ← applyPermNat_eq_getElem perm hlen i.1 i.2] at h1
  exact q5Scale4_eq_quatMul _ _ _ h1

private theorem map_perm_step (f : Q5Vec4 → Q5Vec4) (perm : List Nat)
    (hlen : perm.length = 120) (hm : checkMapPerm f cell600List perm = true)
    (i : Fin 120) :
    q5VecToSpace (cell600Get (applyPermNat perm i.1)) =
      q5VecToSpace (f (cell600Get i.1)) := by
  have hiV : i.1 < cell600List.length := by rw [cell600List_length]; exact i.2
  have hiP : i.1 < perm.length := by rw [hlen]; exact i.2
  have h1 := checkMapPerm_at f cell600List perm hm i.1 hiV hiP
  rw [cell600List_getElem i.1 i.2, ← applyPermNat_eq_getElem perm hlen i.1 i.2] at h1
  exact q5VecEq_sound h1

private theorem isIsoPerm_permLeftA_and_B :
    IsIsoPerm600 permLeftA ∧ IsIsoPerm600 permLeftB ∧
    wordsToZero600.length = 120 ∧ checkWordsToZeroAux 0 wordsToZero600 = true := by
  have hord := cell600_perm_orders_valid
  unfold checkAllPermOrders600 at hord
  simp only [Bool.and_eq_true] at hord
  rcases hord with ⟨⟨⟨hoA, hoB⟩, _⟩, _⟩
  have ⟨hltA, hinjA⟩ := permOrder_lt_and_inj (by omega) hoA
  have ⟨hltB, hinjB⟩ := permOrder_lt_and_inj (by omega) hoB
  have htr := cell600_left_trans_valid
  unfold checkLeftTrans600 at htr
  simp only [Bool.and_eq_true, nat_beq_def, beq_iff_eq, listLenNat_eq, Nat.add_zero] at htr
  rcases htr with ⟨⟨⟨⟨⟨hlenA, hlenB⟩, hlenW⟩, hmA⟩, hmB⟩, hw0⟩
  have hIsoA : IsIsoPerm600 permLeftA := by
    refine ⟨hltA, hinjA, fun i j => ?_⟩
    change dist (q5VecToSpace (cell600Get (applyPermNat permLeftA i.1)))
                (q5VecToSpace (cell600Get (applyPermNat permLeftA j.1))) = _
    rw [leftMul_perm_step 8 (by omega) permLeftA hlenA hmA i,
        leftMul_perm_step 8 (by omega) permLeftA hlenA hmA j]
    exact dist_quatMul4D (norm_cell600Sphere4D ⟨8, by omega⟩) _ _
  have hIsoB : IsIsoPerm600 permLeftB := by
    refine ⟨hltB, hinjB, fun i j => ?_⟩
    change dist (q5VecToSpace (cell600Get (applyPermNat permLeftB i.1)))
                (q5VecToSpace (cell600Get (applyPermNat permLeftB j.1))) = _
    rw [leftMul_perm_step 30 (by omega) permLeftB hlenB hmB i,
        leftMul_perm_step 30 (by omega) permLeftB hlenB hmB j]
    exact dist_quatMul4D (norm_cell600Sphere4D ⟨30, by omega⟩) _ _
  exact ⟨hIsoA, hIsoB, hlenW, hw0⟩

private theorem isIsoPerm_stabGens :
    IsIsoPerm600 permStabCyc ∧ IsIsoPerm600 permStabNeg1 := by
  have hord := cell600_perm_orders_valid
  unfold checkAllPermOrders600 at hord
  simp only [Bool.and_eq_true] at hord
  rcases hord with ⟨⟨_, hoC⟩, hoN⟩
  have ⟨hltC, hinjC⟩ := permOrder_lt_and_inj (by omega) hoC
  have ⟨hltN, hinjN⟩ := permOrder_lt_and_inj (by omega) hoN
  have hst := cell600_stab_gens_valid
  unfold checkStabGens600 at hst
  simp only [Bool.and_eq_true, nat_beq_def, beq_iff_eq, listLenNat_eq, Nat.add_zero] at hst
  rcases hst with ⟨⟨⟨⟨⟨hlenC, hlenN⟩, _⟩, _⟩, hmC⟩, hmN⟩
  have hIsoC : IsIsoPerm600 permStabCyc := by
    refine ⟨hltC, hinjC, fun i j => ?_⟩
    change dist (q5VecToSpace (cell600Get (applyPermNat permStabCyc i.1)))
                (q5VecToSpace (cell600Get (applyPermNat permStabCyc j.1))) = _
    rw [map_perm_step q5Cyc permStabCyc hlenC hmC i,
        map_perm_step q5Cyc permStabCyc hlenC hmC j,
        q5VecToSpace_cyc, q5VecToSpace_cyc]
    exact dist_space4Cyc (cell600Sphere4D i) (cell600Sphere4D j)
  have hIsoN : IsIsoPerm600 permStabNeg1 := by
    refine ⟨hltN, hinjN, fun i j => ?_⟩
    change dist (q5VecToSpace (cell600Get (applyPermNat permStabNeg1 i.1)))
                (q5VecToSpace (cell600Get (applyPermNat permStabNeg1 j.1))) = _
    rw [map_perm_step q5Neg1 permStabNeg1 hlenN hmN i,
        map_perm_step q5Neg1 permStabNeg1 hlenN hmN j,
        q5VecToSpace_neg1, q5VecToSpace_neg1]
    exact dist_space4Neg1 (cell600Sphere4D i) (cell600Sphere4D j)
  exact ⟨hIsoC, hIsoN⟩

private def applyWordFin {p0 p1 : List Nat} (h0 : IsIsoPerm600 p0) (h1 : IsIsoPerm600 p1) :
    List Bool → Fin 120 → Fin 120
  | [], i => i
  | false :: ws, i => applyWordFin h0 h1 ws ⟨applyPermNat p0 i.1, h0.lt120 i.1 i.2⟩
  | true :: ws, i => applyWordFin h0 h1 ws ⟨applyPermNat p1 i.1, h1.lt120 i.1 i.2⟩

private theorem applyWordFin_val {p0 p1 : List Nat} (h0 : IsIsoPerm600 p0) (h1 : IsIsoPerm600 p1) :
    ∀ (w : List Bool) (i : Fin 120), (applyWordFin h0 h1 w i).1 = applyWordNat p0 p1 w i.1
  | [], _ => rfl
  | false :: ws, i => applyWordFin_val h0 h1 ws ⟨applyPermNat p0 i.1, h0.lt120 i.1 i.2⟩
  | true :: ws, i => applyWordFin_val h0 h1 ws ⟨applyPermNat p1 i.1, h1.lt120 i.1 i.2⟩

private theorem applyWordFin_inj {p0 p1 : List Nat} (h0 : IsIsoPerm600 p0) (h1 : IsIsoPerm600 p1) :
    ∀ w : List Bool, Function.Injective (applyWordFin h0 h1 w)
  | [] => fun _ _ h => h
  | false :: ws => fun i j h => by
    have hij := applyWordFin_inj h0 h1 ws h
    exact Fin.ext (h0.inj i.1 i.2 j.1 j.2 (congr_arg Fin.val hij))
  | true :: ws => fun i j h => by
    have hij := applyWordFin_inj h0 h1 ws h
    exact Fin.ext (h1.inj i.1 i.2 j.1 j.2 (congr_arg Fin.val hij))

private theorem applyWordFin_dist {p0 p1 : List Nat} (h0 : IsIsoPerm600 p0) (h1 : IsIsoPerm600 p1) :
    ∀ (w : List Bool) (i j : Fin 120),
      dist (cell600Sphere4D (applyWordFin h0 h1 w i))
           (cell600Sphere4D (applyWordFin h0 h1 w j)) =
        dist (cell600Sphere4D i) (cell600Sphere4D j)
  | [], _, _ => rfl
  | false :: ws, i, j =>
    (applyWordFin_dist h0 h1 ws _ _).trans (h0.dist_eq i j)
  | true :: ws, i, j =>
    (applyWordFin_dist h0 h1 ws _ _).trans (h1.dist_eq i j)

/-! ## Section 5: Unit-Chord-Free Subsets, Clique Covers, and Orbit Branching -/

private def IsEdgeFree600 (S : Finset (Fin 120)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, dist (cell600Sphere4D u) (cell600Sphere4D v) ≠ 1

private theorem isEdgeFree600_image {p0 p1 : List Nat}
    (h0 : IsIsoPerm600 p0) (h1 : IsIsoPerm600 p1) (w : List Bool)
    {S : Finset (Fin 120)} (hS : IsEdgeFree600 S) :
    IsEdgeFree600 (S.image (applyWordFin h0 h1 w)) := by
  intro u hu v hv
  rcases Finset.mem_image.mp hu with ⟨u0, hu0, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
  rw [applyWordFin_dist h0 h1 w u0 v0]
  exact hS u0 hu0 v0 hv0

private theorem card_filter_clique_le_one {S : Finset (Fin 120)} (hS : IsEdgeFree600 S) :
    ∀ c : List Nat, isClique600 c = true →
      (S.filter (fun x : Fin 120 => natMemList x.1 c = true)).card ≤ 1
  | [], _ => by simp [natMemList]
  | u :: us, hc => by
    unfold isClique600 at hc
    rw [Bool.and_eq_true, allList_iff] at hc
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, natMemList_iff, List.mem_cons] at ha hb
    rcases ha with ⟨haS, ha0 | ha_tl⟩ <;> rcases hb with ⟨hbS, hb0 | hb_tl⟩
    · exact Fin.ext (ha0.trans hb0.symm)
    · have hadj : fastAdj600 a.1 b.1 = true := by rw [ha0]; exact hc.1 b.1 hb_tl
      exact False.elim (hS a haS b hbS (dist_eq_one_of_fastAdj600 hadj))
    · have hadj : fastAdj600 b.1 a.1 = true := by rw [hb0]; exact hc.1 a.1 ha_tl
      exact False.elim (hS b hbS a haS (dist_eq_one_of_fastAdj600 hadj))
    · have ih := card_filter_clique_le_one hS us hc.2
      exact Finset.card_le_one.mp ih a (by simp [haS, natMemList_iff, ha_tl])
        b (by simp [hbS, natMemList_iff, hb_tl])

private def coverUnion (S : Finset (Fin 120)) : List (List Nat) → Finset (Fin 120)
  | [] => ∅
  | c :: cs => S.filter (fun x : Fin 120 => natMemList x.1 c = true) ∪ coverUnion S cs

private theorem card_coverUnion_le {S : Finset (Fin 120)} (hS : IsEdgeFree600 S) :
    ∀ cs : List (List Nat), allList isClique600 cs = true → (coverUnion S cs).card ≤ cs.length
  | [], _ => by simp [coverUnion]
  | c :: cs, h => by
    unfold allList at h
    rw [Bool.and_eq_true] at h
    unfold coverUnion
    calc (S.filter (fun x : Fin 120 => natMemList x.1 c = true) ∪ coverUnion S cs).card
      _ ≤ (S.filter (fun x : Fin 120 => natMemList x.1 c = true)).card + (coverUnion S cs).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + cs.length := add_le_add (card_filter_clique_le_one hS c h.1) (card_coverUnion_le hS cs h.2)
      _ = (c :: cs).length := by simp; omega

private theorem mem_coverUnion {S : Finset (Fin 120)} {x : Fin 120} (hx : x ∈ S) :
    ∀ cs : List (List Nat), anyList (fun c => natMemList x.1 c) cs = true → x ∈ coverUnion S cs
  | [], h => by simp [anyList] at h
  | c :: cs, h => by
    unfold anyList at h
    rw [Bool.or_eq_true] at h
    unfold coverUnion
    rw [Finset.mem_union]
    rcases h with hc | hcs
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hc⟩)
    · exact Or.inr (mem_coverUnion hx cs hcs)

private theorem card_le_of_checkLeafCover {active : List Nat} {cap : Nat}
    {cliques : List (List Nat)} (hchk : checkLeafCover active cap cliques = true)
    {S : Finset (Fin 120)} (hS : IsEdgeFree600 S) (hact : ∀ x ∈ S, x.1 ∈ active) :
    S.card ≤ cap := by
  unfold checkLeafCover at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq, listLenNat_eq, Nat.add_zero] at hchk
  rcases hchk with ⟨⟨hlen, hclq⟩, hcov⟩
  rw [allList_iff] at hcov
  have hsub : S ⊆ coverUnion S cliques := fun x hx => mem_coverUnion hx cliques (hcov x.1 (hact x hx))
  exact (Finset.card_le_card hsub).trans ((card_coverUnion_le hS cliques hclq).trans hlen)

private theorem card_le_of_checkCCTree :
    ∀ (tr : CliqueCoverTree) (active : List Nat) (cap : Nat),
      checkCCTree active cap tr = true →
      ∀ {S : Finset (Fin 120)}, IsEdgeFree600 S → (∀ x ∈ S, x.1 ∈ active) → S.card ≤ cap
  | .leaf cliques, active, cap, hchk, S, hS, hact =>
    card_le_of_checkLeafCover hchk hS hact
  | .branch _ _ _, _, 0, hchk, _, _, _ => by simp [checkCCTree] at hchk
  | .branch v tIn tOut, active, cap + 1, hchk, S, hS, hact => by
    unfold checkCCTree at hchk
    rw [Bool.and_eq_true, nat_add_def] at hchk
    by_cases hv : ∃ x ∈ S, x.1 = v
    · rcases hv with ⟨x0, hx0, rfl⟩
      have hS' : IsEdgeFree600 (S.erase x0) := fun a ha b hb =>
        hS a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      have hact' : ∀ x ∈ S.erase x0,
          x.1 ∈ filterList (fun u => !(Nat.beq u x0.1) && !(fastAdj600 x0.1 u)) active := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
        rw [mem_filterList]
        refine ⟨hact x hxS, ?_⟩
        rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
        have h1 : Nat.beq x.1 x0.1 = false := by
          rw [nat_beq_def, beq_eq_false_iff_ne]; exact fun h => hne (Fin.ext h)
        have h2 : fastAdj600 x0.1 x.1 = false := by
          by_contra htrue
          rw [Bool.not_eq_false] at htrue
          exact hS x0 hx0 x hxS (dist_eq_one_of_fastAdj600 htrue)
        exact ⟨h1, h2⟩
      have hle := card_le_of_checkCCTree tIn _ cap hchk.1 hS' hact'
      have hcard : S.card = (S.erase x0).card + 1 := (Finset.card_erase_add_one hx0).symm
      omega
    · have hact' : ∀ x ∈ S, x.1 ∈ filterList (fun u => !(Nat.beq u v)) active := by
        intro x hx
        rw [mem_filterList]
        refine ⟨hact x hx, ?_⟩
        rw [Bool.not_eq_true', nat_beq_def, beq_eq_false_iff_ne]
        exact fun h => hv ⟨x, hx, h⟩
      exact card_le_of_checkCCTree tOut _ (cap + 1) hchk.2 hS hact'

private theorem checkOrbWords_mem {active : List Nat} {rep : Nat} :
    ∀ (orb : List Nat) (ows : List (Nat × List Bool)),
      checkOrbWords active rep orb ows = true →
      ∀ u ∈ orb, ∃ w : List Bool,
        applyWordNat permStabCyc permStabNeg1 w u = rep ∧
        ∀ x ∈ active, applyWordNat permStabCyc permStabNeg1 w x ∈ active
  | [], [], _, u, hu => by simp at hu
  | [], _ :: _, h, _, _ => by simp [checkOrbWords] at h
  | _ :: _, [], h, _, _ => by simp [checkOrbWords] at h
  | v :: vs, (v', w) :: ws, h, u, hu => by
    unfold checkOrbWords at h
    simp only [Bool.and_eq_true, nat_beq_def, beq_iff_eq, allList_iff, natMemList_iff] at h
    rcases h with ⟨⟨⟨hvv, hrep⟩, hinv⟩, htl⟩
    rw [List.mem_cons] at hu
    rcases hu with rfl | hu_tl
    · subst hvv; exact ⟨w, hrep, hinv⟩
    · exact checkOrbWords_mem vs ws htl u hu_tl

private theorem card_le_of_orbit_step {active orb : List Nat} {rep : Nat} (hrep : rep < 120)
    {ows : List (Nat × List Bool)} {tr : CliqueCoverTree}
    (how : checkOrbWords active rep orb ows = true)
    (htr : checkCCTree (filterList (fun x => !(Nat.beq x rep) && !(fastAdj600 rep x)) active) 18 tr = true)
    {S : Finset (Fin 120)} (hS : IsEdgeFree600 S) (hact : ∀ x ∈ S, x.1 ∈ active)
    (hnext : ∀ {S' : Finset (Fin 120)}, IsEdgeFree600 S' →
      (∀ x ∈ S', x.1 ∈ filterList (fun x => !(natMemList x orb)) active) → S'.card ≤ 19) :
    S.card ≤ 19 := by
  by_cases horb : ∃ x ∈ S, x.1 ∈ orb
  · rcases horb with ⟨u, huS, huOrb⟩
    rcases checkOrbWords_mem orb ows how u.1 huOrb with ⟨w, hwRep, hwInv⟩
    have ⟨hIsoC, hIsoN⟩ := isIsoPerm_stabGens
    let σ : Fin 120 → Fin 120 := applyWordFin hIsoC hIsoN w
    have hσ_inj : Function.Injective σ := applyWordFin_inj hIsoC hIsoN w
    let T : Finset (Fin 120) := S.image σ
    have hT_free : IsEdgeFree600 T := isEdgeFree600_image hIsoC hIsoN w hS
    have hT_card : T.card = S.card := Finset.card_image_of_injective S hσ_inj
    let rFin : Fin 120 := ⟨rep, hrep⟩
    have hr_eq : σ u = rFin := Fin.ext ((applyWordFin_val hIsoC hIsoN w u).trans hwRep)
    have hr_mem : rFin ∈ T := hr_eq ▸ Finset.mem_image_of_mem σ huS
    have hT_act : ∀ y ∈ T, y.1 ∈ active := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
      rw [applyWordFin_val hIsoC hIsoN w x]
      exact hwInv x.1 (hact x hxS)
    have hTe_free : IsEdgeFree600 (T.erase rFin) := fun a ha b hb =>
      hT_free a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hTe_act : ∀ y ∈ T.erase rFin,
        y.1 ∈ filterList (fun x => !(Nat.beq x rep) && !(fastAdj600 rep x)) active := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hne, hyT⟩
      rw [mem_filterList]
      refine ⟨hT_act y hyT, ?_⟩
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      have h1 : Nat.beq y.1 rep = false := by
        rw [nat_beq_def, beq_eq_false_iff_ne]; exact fun h => hne (Fin.ext h)
      have h2 : fastAdj600 rep y.1 = false := by
        by_contra htrue
        rw [Bool.not_eq_false] at htrue
        exact hT_free rFin hr_mem y hyT (dist_eq_one_of_fastAdj600 (i := rFin) (j := y) htrue)
      exact ⟨h1, h2⟩
    have hle18 := card_le_of_checkCCTree tr _ 18 htr hTe_free hTe_act
    have hcard : T.card = (T.erase rFin).card + 1 := (Finset.card_erase_add_one hr_mem).symm
    omega
  · refine hnext hS (fun x hxS => ?_)
    rw [mem_filterList]
    refine ⟨hact x hxS, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hm
    exact horb ⟨x, hxS, (natMemList_iff x.1 orb).mp hm⟩

private theorem checkWordsToZeroAux_at :
    ∀ (cur : Nat) (ws : List (List Bool)),
      checkWordsToZeroAux cur ws = true →
      ∀ (k : Nat) (hk : k < ws.length),
        applyWordNat permLeftA permLeftB (ws[k]'hk) (cur + k) = 0
  | _, [], _, k, hk => by simp at hk
  | cur, _ :: _, h, 0, _ => by
    unfold checkWordsToZeroAux at h
    simp only [Bool.and_eq_true, nat_beq_def, beq_iff_eq] at h
    rw [Nat.add_zero]; exact h.1
  | cur, _ :: ws, h, k + 1, hk => by
    unfold checkWordsToZeroAux at h
    simp only [Bool.and_eq_true, nat_add_def] at h
    have ih := checkWordsToZeroAux_at (cur + 1) ws h.2 k (Nat.lt_of_succ_lt_succ hk)
    rwa [show cur + (k + 1) = (cur + 1) + k by omega]

/-- **120-Vertex 4D Regular 600-Cell Theorem**: `cell600Sphere4D` is a unit-sphere `2`-clique-free
bounded code on `S³ ⊂ ℝ⁴` with independence cap `A = 20` (`γ = 1 / 6`). -/
theorem isSphericalCliqueFreeCode_cell600Sphere4D :
    IsSphericalCliqueFreeCode 2 120 cell600Sphere4D 20 := by
  refine ⟨norm_cell600Sphere4D, fun S hS => ?_⟩
  have hFree : IsEdgeFree600 S := by
    intro u hu v hv hd
    refine hS ![u, v] (fun a => by fin_cases a <;> assumption) ?_
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hd
    · simpa [dist_comm] using hd
    · exact absurd rfl hab
  by_cases hemp : S = ∅
  · subst hemp; simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨g, hgS⟩
    have ⟨hIsoA, hIsoB, hlenW, hw0⟩ := isIsoPerm_permLeftA_and_B
    have hgW : g.1 < wordsToZero600.length := by rw [hlenW]; exact g.2
    let wg : List Bool := wordsToZero600[g.1]'hgW
    let τ : Fin 120 → Fin 120 := applyWordFin hIsoA hIsoB wg
    have hτ_inj : Function.Injective τ := applyWordFin_inj hIsoA hIsoB wg
    let S0 : Finset (Fin 120) := S.image τ
    have hS0_free : IsEdgeFree600 S0 := isEdgeFree600_image hIsoA hIsoB wg hFree
    have hS0_card : S0.card = S.card := Finset.card_image_of_injective S hτ_inj
    have hτg : τ g = (0 : Fin 120) := by
      ext
      change (applyWordFin hIsoA hIsoB wg g).1 = 0
      rw [applyWordFin_val hIsoA hIsoB wg g]
      simpa using checkWordsToZeroAux_at 0 wordsToZero600 hw0 g.1 hgW
    have h0_mem : (0 : Fin 120) ∈ S0 := hτg ▸ Finset.mem_image_of_mem τ hgS
    let S' : Finset (Fin 120) := S0.erase 0
    have hS'_free : IsEdgeFree600 S' := fun a ha b hb =>
      hS0_free a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hS'_act0 : ∀ x ∈ S', x.1 ∈ activeAfter0 := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hne, hx0⟩
      unfold activeAfter0
      rw [mem_filterList, mem_rangeFrom]
      refine ⟨⟨Nat.zero_le x.1, x.2⟩, ?_⟩
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      have h1 : Nat.beq x.1 0 = false := by
        rw [nat_beq_def, beq_eq_false_iff_ne]; exact fun h => hne (Fin.ext h)
      have h2 : fastAdj600 0 x.1 = false := by
        by_contra htrue
        rw [Bool.not_eq_false] at htrue
        exact hS0_free 0 h0_mem x hx0 (dist_eq_one_of_fastAdj600 (i := 0) (j := x) htrue)
      exact ⟨h1, h2⟩
    have hle19 : S'.card ≤ 19 := by
      refine card_le_of_orbit_step (by omega) cell600_orb0_words_valid cell600_orb0_tree_valid
        hS'_free hS'_act0 (fun hF1 hA1 => ?_)
      refine card_le_of_orbit_step (by omega) cell600_orb1_words_valid cell600_orb1_tree_valid
        hF1 hA1 (fun hF2 hA2 => ?_)
      refine card_le_of_orbit_step (by omega) cell600_orb2_words_valid cell600_orb2_tree_valid
        hF2 hA2 (fun hF3 hA3 => ?_)
      exact card_le_of_checkLeafCover cell600_rem_valid hF3 hA3
    have hcard0 : S0.card = S'.card + 1 := (Finset.card_erase_add_one h0_mem).symm
    omega

end

end TruthMines.EuclideanRamseySimplices

end
