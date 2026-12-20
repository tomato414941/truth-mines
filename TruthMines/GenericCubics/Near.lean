module

public import TruthMines.GenericCubics.Kernel
public import TruthMines.GenericCubics.Operator

/-! Approximate congruences in the original and shrunken boxes. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

structure Period (X T L : ℕ) : Prop where
  x : 0 < X
  t : 0 < T
  eq : L = 4096*T*X

variable {α β : Type} {L X T U : ℕ}

lemma Period.l (p : Period X T L) : 0 < L := by
  have := p.x
  have := p.t
  rw [p.eq]
  positivity

lemma Period.long (p : Period X T L) : 2*X < L ∧ 2*T < L := by
  have hx := p.x
  have ht := p.t
  have := Nat.le_mul_of_pos_left X ht
  have := Nat.le_mul_of_pos_right T hx
  rw [p.eq]
  constructor <;> nlinarith

lemma reduce_add (q : ℕ) (u v : Vec α) :
    reduce q (u+v) = reduce q u + reduce q v := by ext; simp [reduce]

lemma reduce_sub (q : ℕ) (u v : Vec α) :
    reduce q (u-v) = reduce q u - reduce q v := by ext; simp [reduce]

lemma reduce_eq {u v : Vec α} {q : ℕ} (he : reduce q u = reduce q v) :
    ∃ z : Vec α, u-v = (q:ℤ) • z := by
  have hd (i) : (q:ℤ) ∣ (u-v) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact congrFun (show reduce q (u-v) = 0 by rw [reduce_sub,he,sub_self]) i
  choose z hz using hd
  exact ⟨z,funext hz⟩

lemma reduce_dot [Fintype α] (q : ℕ) (u v : Vec α) :
    reduce q u ⬝ᵥ reduce q v = (↑(u ⬝ᵥ v) : ZMod q) := by
  simp [reduce,dotProduct]

lemma height_nat [Fintype α] (m : ℕ) (u : Vec α) :
    height ((m:ℤ) • u) = m * height u := by
  by_cases hn : Nonempty α
  · obtain ⟨i,hi⟩ := max_coord u
    apply le_antisymm (by simpa only [Int.natAbs_natCast] using height_smul (m:ℤ) u)
    have hh := coord ((m:ℤ) • u) i
    rwa [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast,← hi] at hh
  have hz : u = 0 := funext fun i ↦ False.elim (hn ⟨i⟩)
  rw [hz,smul_zero,height_zero.mpr rfl,mul_zero]

lemma reduce_inj [Fintype α] {R : ℕ} (hr : 2*R < L)
    {u v : Vec α} (hu : height u ≤ R) (hv : height v ≤ R)
    (he : reduce L u = reduce L v) : u = v := by
  obtain ⟨z,hz⟩ := reduce_eq he
  have h := (height_sub u v).trans (Nat.add_le_add hu hv)
  rw [hz,height_nat] at h
  have hx : height z = 0 := by
    by_contra! hne
    have := Nat.le_mul_of_pos_right L (Nat.pos_of_ne_zero hne)
    omega
  rw [height_zero.mp hx,smul_zero] at hz
  exact sub_eq_zero.mp hz

variable [Fintype β]

def Short (R : ℕ) (v : ModVec β L) := ∃ x : Vec β, height x ≤ R ∧ reduce L x = v

lemma Short.mono {v : ModVec β L} {R S : ℕ} (hv : Short R v) (he : R ≤ S) : Short S v := by
  obtain ⟨x,hx,rfl⟩ := hv
  exact ⟨x,hx.trans he,rfl⟩

lemma Short.sub {u v : ModVec β L} {R S : ℕ} (hu : Short R u) (hv : Short S v) :
    Short (R+S) (u-v) := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  exact ⟨x-y,(height_sub _ _).trans (Nat.add_le_add hx hy),reduce_sub _ _ _⟩

def signal (k : ZMod L) (A : Matrix α β ℤ) (x : ModVec β L) :=
  k • (modMat L A *ᵥ x)

lemma signal_sub (k : ZMod L) (A : Matrix α β ℤ) (x y : ModVec β L) :
    signal k A (x-y) = signal k A x - signal k A y := by rw [signal,mulVec_sub,smul_sub]; rfl

variable [NeZero L]

def errorVec (k : ZMod L) (A : Matrix α β ℤ) (x : Vec β) (z : Vec α) : Vec α :=
  (k.val:ℤ) • (A *ᵥ x) - (L:ℤ) • z

lemma signal_reduce (k : ZMod L) (A : Matrix α β ℤ) (x : Vec β) :
    signal k A (reduce L x) = reduce L ((k.val:ℤ) • (A *ᵥ x)) := by
  rw [signal,modMat_mul]
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,reduce,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]

variable [Fintype α] [DecidableEq β]

def near (k : ZMod L) (A : Matrix α β ℤ) (X T : ℕ) :=
  (cube X).filter fun x ↦ Short (4*T) (signal k A (reduce L x))

def shrunk (k : ZMod L) (A : Matrix α β ℤ) (X T U : ℕ) :=
  (cube (2*U)).filter fun x ↦ ∃ z, X * height (errorVec k A x z) ≤ 8*T*U

lemma near_lift {k : ZMod L} {A : Matrix α β ℤ} {x : Vec β} (hx : x ∈ near k A X T) :
    ∃ z, height (errorVec k A x z) ≤ 4*T := by
  obtain ⟨v,hv,he⟩ := (mem_filter.mp hx).2
  rw [signal_reduce] at he
  obtain ⟨z,hz⟩ := reduce_eq he.symm
  exact ⟨z,by rw [errorVec,← hz,sub_sub_cancel]; exact hv⟩

end TruthMines.GenericCubics
