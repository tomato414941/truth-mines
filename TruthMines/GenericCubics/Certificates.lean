module

public import TruthMines.GenericCubics.Height

/-! Quantitative and divisibility consequences of the rational spanning condition. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

variable {Q : Form} {d : ℕ} {F : Vec I → Vec J → ℤ}

/-- The same positive constant controls size and clears denominators. -/
def Control (Q : Form) (d : ℕ) (F : Vec I → Vec J → ℤ) (C : ℕ) :=
  ∀ (h : Vec I) (u : Vec J),
    (F h u).natAbs ≤ C * height h ^ d * height (Q.mixed h *ᵥ u) ∧
    ∀ q : ℕ, (∀ k, q ∣ ((Q.mixed h *ᵥ u) k).natAbs) → q ∣ C * (F h u).natAbs

lemma Control.extend {C D : ℕ} (hc : Control Q d F C) (hd : 0 < D) (he : C ∣ D) :
    Control Q d F D := by
  intro h u
  refine ⟨(hc h u).1.trans ?_,fun q hq ↦ ((hc h u).2 q hq).trans (mul_dvd_mul_right he _)⟩
  gcongr
  exact Nat.le_of_dvd hd he

lemma abs_dvd_add {q C : ℕ} {a b : ℤ} (ha : q ∣ C*a.natAbs) (hb : q ∣ C*b.natAbs) :
    q ∣ C*(a+b).natAbs := by
  have aux (x : ℤ) : q ∣ C*x.natAbs ↔ (q:ℤ) ∣ C*x := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  rw [aux,mul_add]
  exact dvd_add ((aux a).mp ha) ((aux b).mp hb)

lemma Generated.bound (hF : Generated Q d F) : ∃ C : ℕ, 0 < C ∧ Control Q d F C := by
  induction hF with
  | base k =>
    refine ⟨1,by decide,fun h u ↦ ?_⟩
    simpa using And.intro (coord (Q.mixed h *ᵥ u) k)
      (show ∀ q : ℕ, (∀ i, q ∣ ((Q.mixed h *ᵥ u) i).natAbs) →
        q ∣ ((Q.mixed h *ᵥ u) k).natAbs from fun _ h ↦ h _)
  | zero d => exact ⟨1,by decide,fun _ _ ↦ by simp⟩
  | add hF hG ihF ihG =>
    obtain ⟨a,ha,fa⟩ := ihF
    obtain ⟨b,hb,fb⟩ := ihG
    let C := 2*(a*b)
    have hc : 0 < C := by unfold C; positivity
    have da := fa.extend hc (dvd_mul_of_dvd_right (dvd_mul_right a b) 2)
    have db := fb.extend hc (dvd_mul_of_dvd_right (dvd_mul_left b a) 2)
    refine ⟨C,hc,fun h u ↦ ⟨(Int.natAbs_add_le _ _).trans ?_,fun q hq ↦
      abs_dvd_add ((da h u).2 q hq) ((db h u).2 q hq)⟩⟩
    have he : a + b ≤ C := by
      have h1 := Nat.le_mul_of_pos_right a hb
      have h2 := Nat.le_mul_of_pos_left b ha
      unfold C; omega
    apply (Nat.add_le_add (fa h u).1 (fb h u).1).trans
    rw [← add_mul,← add_mul]
    gcongr
  | scale a hF ih =>
    obtain ⟨b,hb,fb⟩ := ih
    refine ⟨(a.natAbs+1)*b,by positivity,fun h u ↦ ?_⟩
    rw [Int.natAbs_mul]
    constructor
    · simp only [mul_assoc]
      exact Nat.mul_le_mul (Nat.le_succ _) (by simpa only [mul_assoc] using (fb h u).1)
    intro q hq
    rw [mul_assoc,mul_left_comm b]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((fb h u).2 q hq) _) _
  | @cancel d F a ha hF ih =>
    obtain ⟨b,hb,fb⟩ := ih
    have ha' := Int.natAbs_pos.mpr ha
    refine ⟨b*a.natAbs,by positivity,fun h u ↦ ?_⟩
    have hh := fb h u
    rw [Int.natAbs_mul] at hh
    refine ⟨(Nat.le_mul_of_pos_left _ ha').trans (hh.1.trans ?_),fun q hq ↦ ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ha'))
    · rw [mul_assoc]; exact hh.2 q hq
  | step i hF ih =>
    obtain ⟨b,hb,fb⟩ := ih
    refine ⟨b,hb,fun h u ↦ ?_⟩
    rw [Int.natAbs_mul,pow_succ]
    constructor
    · apply (Nat.mul_le_mul (coord h i) (fb h u).1).trans
      exact le_of_eq (by ring)
    · intro q hq
      rw [mul_left_comm b]
      exact dvd_mul_of_dvd_right ((fb h u).2 q hq) _

structure Full (Q : Form) (C : ℕ) : Prop where
  pos : 0 < C
  lower : ∀ (h : Vec I) (u : Vec J), height h * height u ≤ C * height (Q.mixed h *ᵥ u)
  reduce : ∀ (h : Vec I), content h = 1 → ∀ (u : Vec J) (q : ℕ),
    (∀ k, q ∣ ((Q.mixed h *ᵥ u) k).natAbs) → ∀ j, q ∣ C * (u j).natAbs

lemma Form.Generic.full (hQ : Q.Generic) : ∃ C, Full Q C := by
  have gen (p : I × J) :
      ∃ C, 0 < C ∧ Control Q 17 (fun h u ↦ h p.1 ^ 18 * u p.2) C := by
    simpa only [List.map_replicate,List.prod_replicate] using
      (hQ (List.replicate 18 p.1) (by simp) p.2).bound
  choose c hc hgen using gen
  let C := ∏ p, c p
  have hC : 0 < C := prod_pos fun p _ ↦ hc p
  have ctrl (i : I) (j : J) : Control Q 17 (fun h u ↦ h i ^ 18 * u j) C :=
    (hgen (i,j)).extend hC (dvd_prod_of_mem _ (mem_univ _))
  refine ⟨C,hC,?_,?_⟩
  · intro h u
    by_cases hz : height h = 0
    · simp [hz]
    obtain ⟨i,hi⟩ := max_coord h
    obtain ⟨j,hj⟩ := max_coord u
    have hh := (ctrl i j h u).1
    rw [Int.natAbs_mul,Int.natAbs_pow,← hi,← hj] at hh
    apply le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero hz) 17)
    rw [← mul_assoc,← pow_succ]
    exact hh.trans (le_of_eq (by ring))
  · intro h hp u q hq j
    have hone : (univ.gcd fun i ↦ (h i).natAbs ^ 18) = 1 := by
      by_contra hn
      obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd hn
      apply hp'.not_dvd_one
      rw [← hp]
      exact Finset.dvd_gcd fun i hi ↦ hp'.dvd_of_dvd_pow
        (hd.trans (gcd_dvd (f := fun i ↦ (h i).natAbs ^ 18) hi))
    have hh : q ∣ univ.gcd (fun i ↦ (h i).natAbs ^ 18 * (C * (u j).natAbs)) := by
      apply Finset.dvd_gcd
      intro i _
      have hv := (ctrl i j h u).2 q hq
      rwa [Int.natAbs_mul,Int.natAbs_pow,mul_left_comm C] at hv
    simpa only [Finset.gcd_mul_right,hone,one_mul,normalize_eq] using hh

end TruthMines.GenericCubics
