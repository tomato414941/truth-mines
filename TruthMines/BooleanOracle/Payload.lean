-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Diagonal

/-!
# Coding finite prefixes by bit lists

Give every structured address a distinct natural index by ordinary binary
packing and a fixed number of applications of the natural pairing function.
A payload supplies its indexed bit, with false as the default. The capacity
check occurs first, so even an arbitrary list has no stray marks outside the
allocated locations.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
open Finset Switch
noncomputable section

def digit (b : Bool) : ℕ := if b then 1 else 0

def binary : {n : ℕ} → Cube (Fin n) → ℕ
  | 0, _ => 0
  | _+1, x => digit (x 0) + 2 * binary (fun j ↦ x j.succ)

lemma digit_inj : Function.Injective digit := by
  intro b c
  cases b <;> cases c <;> simp [digit]

lemma binary_inj {n : ℕ} : Function.Injective (@binary n) := by
  induction n with
  | zero =>
    intro x y _
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    intro x y he
    rw [binary,binary] at he
    have hh : digit (x 0) = digit (y 0) ∧
        binary (fun j : Fin n ↦ x j.succ) = binary (fun j : Fin n ↦ y j.succ) := by
      cases h1 : x 0 <;> cases h2 : y 0 <;> simp [h1,h2,digit] at he ⊢ <;> omega
    have ht := ih hh.2
    funext j
    exact Fin.cases (digit_inj hh.1) (fun l ↦ congrFun ht l) j

lemma binary_lt {n : ℕ} (x : Cube (Fin n)) : binary x < 2^n := by
  induction n with
  | zero => simp [binary]
  | succ n ih =>
    rw [binary,pow_succ]
    have hh := ih (fun i ↦ x i.succ)
    have hl : digit (x 0) ≤ 1 := by cases h : x 0 <;> simp [digit]
    omega

def roomNumber : Room → ℕ
  | .inl ⟨n,i⟩ => Nat.pair 0 (Nat.pair n (Nat.pair (digit i.1) (binary i.2)))
  | .inr (z,q) => Nat.pair 1 (Nat.pair z.1 (Nat.pair (digit q) (binary z.2)))

def number (p : Point) := Nat.pair (roomNumber p.1) p.2

lemma pair_eq {a b c d : ℕ} (h : Nat.pair a b = Nat.pair c d) : a = c ∧ b = d := by
  simpa using congrArg Nat.unpair h

lemma roomNumber_inj : Function.Injective roomNumber := by
  rintro (⟨n,i⟩|⟨⟨s,z⟩,q⟩) (⟨m,j⟩|⟨⟨t,y⟩,p⟩) he <;> simp only [roomNumber] at he
  · obtain ⟨rfl,h⟩ := pair_eq (pair_eq he).2
    obtain ⟨h1,h2⟩ := pair_eq h
    rw [show i = j from Prod.ext (digit_inj h1) (binary_inj h2)]
  · exact False.elim (Nat.zero_ne_one (pair_eq he).1)
  · exact False.elim (Nat.zero_ne_one (pair_eq he).1.symm)
  · obtain ⟨rfl,h⟩ := pair_eq (pair_eq he).2
    obtain ⟨h1,h2⟩ := pair_eq h
    rw [digit_inj h1,binary_inj h2]

lemma number_inj : Function.Injective number := fun _ _ h ↦
  Prod.ext (roomNumber_inj (pair_eq h).1) (pair_eq h).2

def table (l : List Bool) : Table := fun p ↦
  if p.2 < capacity p.1 then l.getD (number p) false else false

def rooms (t : ℕ) : Finset Room :=
  ((range (t+1)).sigma fun n ↦ (univ : Finset (Row n))).disjSum (keys t ×ˢ univ)

lemma room_mem {t : ℕ} {b : Room} (h : height b ≤ t) : b ∈ rooms t := by
  rcases b with ⟨n,i⟩|⟨z,q⟩
  · simp only [height] at h
    simp [rooms]
    omega
  · have hz : z.1 ≤ t := (pad_gt _).le.trans h
    simp [rooms,mem_keys,hz]

open Classical in
def positions (t : ℕ) : Finset Point :=
  ((rooms t).sigma fun b ↦ range (capacity b)).image fun a ↦ (a.1,a.2)

lemma position_mem {p : Point} {t : ℕ} (hp : height p.1 ≤ t) (hx : p.2 < capacity p.1) :
    p ∈ positions t := by
  classical
  unfold positions
  exact mem_image.mpr ⟨(⟨p.1,p.2⟩ : Σ _ : Room, ℕ),mem_sigma.mpr ⟨room_mem hp,mem_range.mpr hx⟩,rfl⟩

theorem finite_payload {P : Library} {A : Table} {t : ℕ} (ha : Prefix P t A) :
    ∃ l : List Bool, Agree t A (table l) := by
  classical
  let m := (positions t).sup number + 1
  let f (i : Fin m) := decide (∃ p, number p = i.val ∧ A p = true)
  refine ⟨List.ofFn f,fun p hp ↦ ?_⟩
  by_cases he : p.2 < capacity p.1
  · have hi : number p < m := Nat.lt_succ_of_le (le_sup (f := number) (position_mem hp he))
    rw [table,ite_eq_left he,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    simp only [hi,dite_true,Option.getD_some]
    apply Bool.eq_iff_iff.mpr
    simp only [f,decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨p,rfl,h⟩,fun ⟨q,hq,h⟩ ↦ number_inj hq ▸ h⟩
  · rw [table,ite_eq_right he]
    cases hh : A p
    · rfl
    · exact False.elim (he ((ha.clean p.1 hp).1 p.2 hh))

end
end TruthMines.BooleanOracle.Oracle
