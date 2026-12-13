module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import TruthMines.Core.AbelianCharacterFourier

/-!
# Commutative Abelian Group Ring and Frobenius / Witt Linearization

Reusable pure-kernel commutative group ring `AbelianGroupRing G R` (function space `G → R`
under group convolution) for any finite additive abelian group `G` and commutative ring `R`,
together with:
* `single`, `indicatorElem`, `augmentation`, `invol`, `mapRingHom`, `pushforwardRingHom`,
  `toConvMatrixRingHom`, and `fourierRingHom` (`RingHom` into Fourier evaluations),
* Characteristic-`p` Frobenius endomorphism `pow_prime_charP` and difference-set correlation
  `sum_single_mul_invol_fn`,
* Integral `p`-adic Frobenius / Witt linearization (`frobenius_pow_step`, `frobenius_pow_iter`)
  for any finite `AddCommGroup G` and odd prime `p ≥ 3`:
  `(1 + p * d)^{p^r} = 1 + p^{r+1} * d_r` with `d_r ≡ d (mod p)` coefficientwise,
* Exponent-`p` base Witt layer (`exists_base_witt_layer`): whenever `∀ g : G, p • g = 0` and
  `augmentation a ≡ 1 [ZMOD p]`, `a ^ p = 1 + p * d₀`.
-/

@[expose] public section

namespace TruthMines.Core

open scoped BigOperators
open Finset

/-- Commutative group ring `R[G]` realized as functions `G → R` under group convolution. -/
structure AbelianGroupRing (G R : Type*) where
  fn : G → R

namespace AbelianGroupRing

section BasicOps

variable {G R : Type*}

@[ext]
theorem ext {a b : AbelianGroupRing G R} (h : ∀ g : G, a.fn g = b.fn g) : a = b := by
  cases a; cases b; simp only [mk.injEq]; funext g; exact h g

instance [Zero R] : Zero (AbelianGroupRing G R) := ⟨⟨fun _ => 0⟩⟩
instance [Zero G] [DecidableEq G] [Zero R] [One R] : One (AbelianGroupRing G R) := ⟨⟨groupConvOne⟩⟩
instance [Add R] : Add (AbelianGroupRing G R) := ⟨fun a b => ⟨fun g => a.fn g + b.fn g⟩⟩
instance [Neg R] : Neg (AbelianGroupRing G R) := ⟨fun a => ⟨fun g => -a.fn g⟩⟩
instance [Sub R] : Sub (AbelianGroupRing G R) := ⟨fun a b => ⟨fun g => a.fn g - b.fn g⟩⟩
instance [AddCommGroup G] [Fintype G] [CommRing R] : Mul (AbelianGroupRing G R) :=
  ⟨fun a b => ⟨groupConv a.fn b.fn⟩⟩
instance [Mul R] : SMul R (AbelianGroupRing G R) := ⟨fun r a => ⟨fun g => r * a.fn g⟩⟩

@[simp] theorem zero_fn [Zero R] (g : G) : (0 : AbelianGroupRing G R).fn g = 0 := rfl
@[simp] theorem one_fn [Zero G] [DecidableEq G] [Zero R] [One R] (g : G) :
    (1 : AbelianGroupRing G R).fn g = if g = 0 then 1 else 0 := rfl
@[simp] theorem add_fn [Add R] (a b : AbelianGroupRing G R) (g : G) :
    (a + b).fn g = a.fn g + b.fn g := rfl
@[simp] theorem neg_fn [Neg R] (a : AbelianGroupRing G R) (g : G) :
    (-a).fn g = -a.fn g := rfl
@[simp] theorem sub_fn [Sub R] (a b : AbelianGroupRing G R) (g : G) :
    (a - b).fn g = a.fn g - b.fn g := rfl
@[simp] theorem mul_fn [AddCommGroup G] [Fintype G] [CommRing R]
    (a b : AbelianGroupRing G R) (g : G) :
    (a * b).fn g = groupConv a.fn b.fn g := rfl
@[simp] theorem smul_fn [Mul R] (r : R) (a : AbelianGroupRing G R) (g : G) :
    (r • a).fn g = r * a.fn g := rfl

end BasicOps

section RingStructure

variable {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing R]

private theorem groupConv_one_left (v : G → R) : groupConv (groupConvOne (G := G) (R := R)) v = v := by
  funext t
  unfold groupConv groupConvOne
  simp

private theorem groupConv_one_right (v : G → R) : groupConv v (groupConvOne (G := G) (R := R)) = v := by
  rw [groupConv_comm, groupConv_one_left]

omit [DecidableEq G] in
private theorem groupConv_assoc (u v w : G → R) :
    groupConv (groupConv u v) w = groupConv u (groupConv v w) := by
  funext t
  unfold groupConv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight x)
    (fun s => u x * v (s - x) * w (t - s))
    (fun y => u x * (v y * w (t - x - y))) ?_
  intro s
  simp only [Equiv.subRight_apply]
  have hs : t - s = t - x - (s - x) := by abel
  rw [hs, mul_assoc]

instance : CommRing (AbelianGroupRing G R) where
  add_assoc a b c := by ext g; simp [add_assoc]
  zero_add a := by ext g; simp
  add_zero a := by ext g; simp
  nsmul := nsmulRec
  sub_eq_add_neg a b := by ext g; simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext g; simp
  add_comm a b := by ext g; simp [add_comm]
  left_distrib a b c := by
    ext t
    simp only [mul_fn, add_fn, groupConv, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext t
    simp only [mul_fn, add_fn, groupConv, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext t; simp [groupConv]
  mul_zero a := by ext t; simp [groupConv]
  mul_assoc a b c := by
    ext t
    change groupConv (groupConv a.fn b.fn) c.fn t = groupConv a.fn (groupConv b.fn c.fn) t
    rw [groupConv_assoc]
  one_mul a := by
    ext t
    change groupConv (groupConvOne (G := G) (R := R)) a.fn t = a.fn t
    rw [groupConv_one_left]
  mul_one a := by
    ext t
    change groupConv a.fn (groupConvOne (G := G) (R := R)) t = a.fn t
    rw [groupConv_one_right]
  mul_comm a b := by
    ext t
    change groupConv a.fn b.fn t = groupConv b.fn a.fn t
    rw [groupConv_comm]

/-- Coefficient extraction `a ↦ a.fn g` as an additive group homomorphism. -/
def coeffAddHom (g : G) : AbelianGroupRing G R →+ R where
  toFun a := a.fn g
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem sum_fn {ι : Type*} (s : Finset ι) (f : ι → AbelianGroupRing G R) (g : G) :
    (∑ i ∈ s, f i).fn g = ∑ i ∈ s, (f i).fn g :=
  map_sum (coeffAddHom g) f s

@[simp]
theorem natCast_fn (n : ℕ) (g : G) :
    ((n : AbelianGroupRing G R).fn g) = if g = 0 then (n : R) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_fn, ih, one_fn]
    split_ifs <;> simp

@[simp]
theorem intCast_fn (z : ℤ) (g : G) :
    ((z : AbelianGroupRing G R).fn g) = if g = 0 then (z : R) else 0 := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.cast_negSucc, neg_fn, natCast_fn]
    split_ifs <;> simp

/-- Point-mass element `r · [g]` in `AbelianGroupRing G R`. -/
def single (g : G) (r : R) : AbelianGroupRing G R :=
  ⟨fun x => if x = g then r else 0⟩

omit [AddCommGroup G] [Fintype G] in
@[simp]
theorem single_fn (g x : G) (r : R) :
    (single g r).fn x = if x = g then r else 0 := rfl

omit [Fintype G] in
@[simp]
theorem single_zero (r : R) : single (0 : G) r = r • (1 : AbelianGroupRing G R) := by
  ext x; simp

omit [AddCommGroup G] [Fintype G] in
@[simp]
theorem single_zero_right (g : G) : single g (0 : R) = 0 := by
  ext x; simp

theorem single_mul_single (g₁ g₂ : G) (r₁ r₂ : R) :
    single g₁ r₁ * single g₂ r₂ = single (g₁ + g₂) (r₁ * r₂) := by
  ext t
  simp only [mul_fn, groupConv, single_fn]
  rw [Finset.sum_eq_single g₁]
  · by_cases h : t = g₁ + g₂
    · subst h; simp
    · have h' : t - g₁ ≠ g₂ := by
        intro heq
        exact h (eq_add_of_sub_eq' heq)
      simp [h, h']
  · intro x _ hxg
    simp [hxg]
  · intro hmem
    exact absurd (Finset.mem_univ g₁) hmem

theorem single_pow (g : G) (r : R) :
    ∀ n : ℕ, single g r ^ n = single (n • g) (r ^ n)
  | 0 => by ext x; simp
  | n + 1 => by
    rw [pow_succ, single_pow g r n, single_mul_single, succ_nsmul, pow_succ]

theorem sum_single_eq (a : AbelianGroupRing G R) :
    a = ∑ g : G, single g (a.fn g) := by
  ext x
  rw [sum_fn]
  simp

/-- Indicator element `∑ x ∈ D, [x]` of a finite subset `D : Finset G`. -/
def indicatorElem (D : Finset G) : AbelianGroupRing G R :=
  ⟨fun g => if g ∈ D then 1 else 0⟩

omit [AddCommGroup G] [Fintype G] in
@[simp]
theorem indicatorElem_fn (D : Finset G) (g : G) :
    (indicatorElem (R := R) D).fn g = if g ∈ D then 1 else 0 := rfl

theorem indicatorElem_eq_sum_single (D : Finset G) :
    (indicatorElem (R := R) D) = ∑ x ∈ D, single x (1 : R) := by
  ext g
  rw [sum_fn]
  simp

/-- Augmentation ring homomorphism `a ↦ ∑ g : G, a.fn g`. -/
def augmentation : AbelianGroupRing G R →+* R where
  toFun a := ∑ g : G, a.fn g
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_fn, groupConv]
    rw [Finset.sum_comm]
    have hterm : ∀ x : G, (∑ t : G, a.fn x * b.fn (t - x)) = a.fn x * ∑ y : G, b.fn y := by
      intro x
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight x) (fun t => b.fn (t - x)) b.fn (fun _ => rfl)
    simp_rw [hterm, ← Finset.sum_mul]
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

@[simp]
theorem augmentation_apply (a : AbelianGroupRing G R) :
    augmentation a = ∑ g : G, a.fn g := rfl

/-- Group involution `a ↦ (g ↦ a.fn (-g))`. -/
def invol : AbelianGroupRing G R →+* AbelianGroupRing G R where
  toFun a := ⟨fun g => a.fn (-g)⟩
  map_one' := by ext g; simp
  map_mul' a b := by
    ext t
    simp only [mul_fn, groupConv]
    refine Fintype.sum_equiv (Equiv.neg G)
      (fun x => a.fn x * b.fn (-t - x))
      (fun y => a.fn (-y) * b.fn (-(t - y))) ?_
    intro x
    simp only [Equiv.neg_apply]
    have hx : -t - x = -(t - -x) := by abel
    rw [hx, neg_neg]
  map_zero' := by ext g; simp
  map_add' a b := by ext g; simp

@[simp]
theorem invol_fn (a : AbelianGroupRing G R) (g : G) :
    (invol a).fn g = a.fn (-g) := rfl

/-- Coefficientwise `RingHom` lift `R[G] →+* S[G]`. -/
def mapRingHom {S : Type*} [CommRing S] (f : R →+* S) :
    AbelianGroupRing G R →+* AbelianGroupRing G S where
  toFun a := ⟨fun g => f (a.fn g)⟩
  map_one' := by
    ext g
    simp only [one_fn]
    split_ifs <;> simp
  map_mul' a b := by
    ext t
    simp only [mul_fn, groupConv, map_sum, map_mul]
  map_zero' := by ext g; simp
  map_add' a b := by ext g; simp

@[simp]
theorem mapRingHom_fn {S : Type*} [CommRing S] (f : R →+* S)
    (a : AbelianGroupRing G R) (g : G) :
    (mapRingHom f a).fn g = f (a.fn g) := rfl

/-- Group-homomorphism pushforward `R[G] →+* R[H]`. -/
def pushforwardRingHom {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (f : G →+ H) :
    AbelianGroupRing G R →+* AbelianGroupRing H R where
  toFun a := ⟨fun h => ∑ g ∈ Finset.univ.filter (fun g : G => f g = h), a.fn g⟩
  map_one' := by
    ext h
    simp only [one_fn]
    by_cases hh : h = 0
    · subst hh
      rw [Finset.sum_eq_single 0]
      · simp
      · intro g _ hg0; simp [hg0]
      · intro hmem; exfalso; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, map_zero f⟩)
    · rw [Finset.sum_eq_zero]
      · simp [hh]
      · intro g hg
        have hfg : f g = h := (Finset.mem_filter.mp hg).2
        have hg0 : g ≠ 0 := by intro h0; subst h0; simp at hfg; exact hh hfg.symm
        simp [hg0]
  map_mul' a b := by
    ext h
    simp only [mul_fn, groupConv]
    have hlhs :
        (∑ g ∈ Finset.univ.filter (fun g : G => f g = h), ∑ x : G, a.fn x * b.fn (g - x)) =
          ∑ x : G, ∑ y ∈ Finset.univ.filter (fun y : G => f x + f y = h), a.fn x * b.fn y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_bij (fun g _ => g - x) ?_ ?_ ?_ ?_
      · intro g hg
        have hfg : f g = h := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← map_add, add_sub_cancel, hfg]
      · intro g₁ _ g₂ _ heq; exact sub_left_injective heq
      · intro y hy
        have hfy : f x + f y = h := (Finset.mem_filter.mp hy).2
        refine ⟨x + y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, hfy]⟩, ?_⟩
        simp
      · intro g _; rfl
    have hrhs :
        (∑ hx : H,
            (∑ x ∈ Finset.univ.filter (fun x : G => f x = hx), a.fn x) *
              (∑ y ∈ Finset.univ.filter (fun y : G => f y = h - hx), b.fn y)) =
          ∑ x : G, ∑ y ∈ Finset.univ.filter (fun y : G => f x + f y = h), a.fn x * b.fn y := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_fiberwise Finset.univ f
        (fun x => ∑ y ∈ Finset.univ.filter (fun y : G => f x + f y = h), a.fn x * b.fn y)]
      refine Finset.sum_congr rfl fun hx _ => ?_
      refine Finset.sum_congr rfl fun x hx_mem => ?_
      have hfx : f x = hx := (Finset.mem_filter.mp hx_mem).2
      refine Finset.sum_congr ?_ fun y _ => rfl
      ext y
      simp [hfx, eq_sub_iff_add_eq']
    rw [hlhs, hrhs]
  map_zero' := by ext h; simp
  map_add' a b := by ext h; simp [Finset.sum_add_distrib]

/-- Convolution-matrix representation `R[G] →+* Matrix G G R`. -/
def toConvMatrixRingHom : AbelianGroupRing G R →+* Matrix G G R where
  toFun a := groupConvMatrix a.fn
  map_one' := by
    ext g h
    simp [groupConvMatrix, sub_eq_zero, Matrix.one_apply]
  map_mul' a b := by
    change groupConvMatrix (groupConv a.fn b.fn) = groupConvMatrix a.fn * groupConvMatrix b.fn
    exact (groupConvMatrix_mul a.fn b.fn).symm
  map_zero' := by ext g h; simp [groupConvMatrix]
  map_add' a b := by ext g h; simp [groupConvMatrix]

/-- Fourier evaluation at character `ψ : G` as a ring homomorphism `R[G] →+* R`. -/
def fourierRingHom (P : OrthogonalCharacterPairing G R) (ψ : G) :
    AbelianGroupRing G R →+* R where
  toFun a := P.fourierEval a.fn ψ
  map_one' := P.fourierEval_one ψ
  map_mul' a b := P.fourierEval_conv a.fn b.fn ψ
  map_zero' := by simp [OrthogonalCharacterPairing.fourierEval]
  map_add' a b := P.fourierEval_add a.fn b.fn ψ

end RingStructure

/-! ## Characteristic-`p` Frobenius and Difference-Set Correlation -/

section CharPFrobenius

variable {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing R]

/-- Correlation count `((∑ x ∈ D, [f x]) * (∑ y ∈ D, [-y])).fn t = #{x ∈ D | f x - t ∈ D}`. -/
theorem sum_single_mul_sum_single_neg_fn (D : Finset G) (f : G → G) (t : G) :
    ((∑ x ∈ D, single (f x) (1 : R)) * (∑ y ∈ D, single (-y) (1 : R))).fn t =
      ((D.filter fun x => f x - t ∈ D).card : R) := by
  have swap (x y : G) : (t = f x + -y) ↔ f x - t = y := by
    rw [eq_comm, ← sub_eq_add_neg, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm t]
  have hprod :
      (∑ x ∈ D, single (f x) (1 : R)) * (∑ y ∈ D, single (-y) (1 : R)) =
        ∑ x ∈ D, ∑ y ∈ D, single (f x + -y) (1 : R) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [single_mul_single, one_mul]
  rw [hprod, sum_fn]
  simp_rw [sum_fn, single_fn, swap]
  have hrow : ∀ x : G, (∑ y ∈ D, if f x - t = y then (1 : R) else 0) =
      if f x - t ∈ D then 1 else 0 := fun x =>
    Finset.sum_ite_eq D (f x - t) (fun _ => (1 : R))
  simp_rw [hrow]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- Characteristic-`p` Frobenius power on any `AbelianGroupRing G R` with `[CharP R p]`:
`(∑ x ∈ D, single x (1 : R)) ^ p = ∑ x ∈ D, single (p • x) (1 : R)`. -/
theorem sum_single_pow_charP {p : ℕ} [Fact p.Prime] [CharP R p] (D : Finset G) :
    (∑ x ∈ D, single x (1 : R)) ^ p = ∑ x ∈ D, single (p • x) (1 : R) := by
  have : CharP (AbelianGroupRing G R) p :=
    ⟨fun m => by
      constructor
      · intro hm
        have h0 := congrArg (fun a : AbelianGroupRing G R => a.fn 0) hm
        simp only [natCast_fn, ↓reduceIte, zero_fn] at h0
        exact (CharP.cast_eq_zero_iff R p m).mp h0
      · intro hdvd
        ext g
        simp only [natCast_fn, zero_fn]
        split_ifs
        · exact (CharP.cast_eq_zero_iff R p m).mpr hdvd
        · rfl⟩
  rw [sum_pow_char p]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [single_pow, one_pow]

end CharPFrobenius

/-! ## Integral `p`-Adic Frobenius / Witt Linearization over Any Finite `AddCommGroup G` -/

section IntegralWittLinearization

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **One-Step `p`-Adic Frobenius Linearization** in `ℤ[G]` for any finite abelian group `G`
and any odd prime `p ≥ 3`: for `m ≥ 1` and `d : AbelianGroupRing G ℤ`,
`(1 + p^m * d)^p = 1 + p^{m+1} * d'` with `d' ≡ d (mod p)` coefficientwise. -/
theorem frobenius_pow_step {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) (d : AbelianGroupRing G ℤ) :
    ∃ d' : AbelianGroupRing G ℤ,
      (1 + (p : AbelianGroupRing G ℤ) ^ m * d) ^ p =
        1 + (p : AbelianGroupRing G ℤ) ^ (m + 1) * d' ∧
      ∀ g : G, (d'.fn g : ZMod p) = (d.fn g : ZMod p) := by
  let R := AbelianGroupRing G ℤ
  let rem : R := ∑ k ∈ Finset.Ico 2 p,
    ((Nat.choose p k / p : ℕ) : R) * (p : R) ^ (k * m - (m + 1)) * d ^ k
  let d' : R := d + (p : R) * rem + (p : R) ^ (p * m - (m + 1)) * d ^ p
  refine ⟨d', ?_, ?_⟩
  · have hbinom : (1 + (p : R) ^ m * d) ^ p =
        ∑ k ∈ Finset.range (p + 1), (p.choose k : R) * ((p : R) ^ m * d) ^ k := by
      rw [add_comm (1 : R), add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, mul_comm]
    have hsplit : (∑ k ∈ Finset.range (p + 1), (p.choose k : R) * ((p : R) ^ m * d) ^ k) =
        1 + (p : R) ^ (m + 1) * d +
          (∑ k ∈ Finset.Ico 2 p, (p.choose k : R) * ((p : R) ^ m * d) ^ k) +
          ((p : R) ^ m * d) ^ p := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
      have h1_split : (∑ k ∈ Finset.range p,
          (p.choose k : R) * ((p : R) ^ m * d) ^ k) =
          1 + (p : R) ^ (m + 1) * d +
            ∑ k ∈ Finset.Ico 2 p, (p.choose k : R) * ((p : R) ^ m * d) ^ k := by
        have hpm1 : p = (p - 1) + 1 := by omega
        have hpm2 : p - 1 = (p - 2) + 1 := by omega
        conv_lhs => rw [hpm1, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero]
        conv_lhs =>
          lhs
          rw [hpm2, Finset.sum_range_succ']
        simp only [zero_add, Nat.choose_one_right, pow_one]
        have hring1 : ((p - 2 + 1 + 1 : ℕ) : R) * (((p - 2 + 1 + 1 : ℕ) : R) ^ m * d) =
            (p : R) ^ (m + 1) * d := by
          rw [← hpm2, ← hpm1, pow_succ']; ring
        have hcastp : (p - 2 + 1 + 1 : ℕ) = p := by omega
        have hico : (∑ x ∈ Finset.range (p - 2),
            (p.choose (x + 1 + 1) : R) * ((p : R) ^ m * d) ^ (x + 1 + 1)) =
            ∑ k ∈ Finset.Ico 2 p, (p.choose k : R) * ((p : R) ^ m * d) ^ k := by
          refine Finset.sum_bij (fun k _ => k + 2) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_range] at hk
            rw [Finset.mem_Ico]
            omega
          · intro a _ b _ h; omega
          · intro k hk
            rw [Finset.mem_Ico] at hk
            exact ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k _
            rfl
        simp_rw [hcastp]
        rw [hico]
        have hring2 : (p : R) * ((p : R) ^ m * d) = (p : R) ^ (m + 1) * d := by
          rw [pow_succ']; ring
        rw [hring2]
        ring
      rw [h1_split]
    have hrem : (∑ k ∈ Finset.Ico 2 p, (p.choose k : R) * ((p : R) ^ m * d) ^ k) =
        (p : R) ^ (m + 2) * rem := by
      dsimp only [rem]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) (by omega)
      have hchoose : (p.choose k : R) = (p : R) * ((p.choose k / p : ℕ) : R) := by
        have hnat : p.choose k = p * (p.choose k / p) := (Nat.mul_div_cancel' hdvd).symm
        conv_lhs => rw [hnat]
        rw [Nat.cast_mul]
      have hkm : m + 1 ≤ k * m := by nlinarith [hk.1]
      have hexp : (m + 2) + (k * m - (m + 1)) = 1 + k * m := by omega
      rw [hchoose, mul_pow, ← pow_mul, mul_comm m k]
      calc
        (p : R) * ((p.choose k / p : ℕ) : R) * ((p : R) ^ (k * m) * d ^ k)
            = ((p.choose k / p : ℕ) : R) * ((p : R) ^ (1 + k * m)) * d ^ k := by
              rw [pow_add, pow_one]; ring
        _ = ((p.choose k / p : ℕ) : R) * ((p : R) ^ (m + 2) * (p : R) ^ (k * m - (m + 1))) * d ^ k := by
              rw [← pow_add, hexp]
        _ = (p : R) ^ (m + 2) * (((p.choose k / p : ℕ) : R) * (p : R) ^ (k * m - (m + 1)) * d ^ k) := by
              ring
    have htop : ((p : R) ^ m * d) ^ p =
        (p : R) ^ (m + 1) * ((p : R) ^ (p * m - (m + 1)) * d ^ p) := by
      have hpm : m + 2 ≤ p * m := by nlinarith [hp3, hm]
      have hexp : (m + 1) + (p * m - (m + 1)) = p * m := by omega
      rw [mul_pow, ← pow_mul, mul_comm m p]
      calc
        (p : R) ^ (p * m) * d ^ p
            = ((p : R) ^ (m + 1) * (p : R) ^ (p * m - (m + 1))) * d ^ p := by
              rw [← pow_add, hexp]
        _ = (p : R) ^ (m + 1) * ((p : R) ^ (p * m - (m + 1)) * d ^ p) := by ring
    rw [hbinom, hsplit, hrem, htop]
    dsimp only [d']
    rw [pow_succ (p : R) (m + 1)]
    ring
  · intro g
    have hpm : m + 2 ≤ p * m := by nlinarith [hp3, hm]
    have hmul_p (a : R) : ((p : R) * a).fn g = (p : ℤ) * a.fn g := by
      dsimp only [R]
      simp [mul_fn, groupConv, natCast_fn]
    have htop_z : ((p : R) ^ (p * m - (m + 1)) * d ^ p).fn g =
        (p : ℤ) * (((p : R) ^ (p * m - (m + 1) - 1) * d ^ p).fn g) := by
      have hexp1 : p * m - (m + 1) = 1 + (p * m - (m + 1) - 1) := by omega
      conv_lhs => rw [hexp1, pow_add, pow_one, mul_assoc]
      exact hmul_p _
    have hrem_z : ((p : R) * rem).fn g = (p : ℤ) * rem.fn g := hmul_p rem
    dsimp only [d', R]
    simp only [add_fn]
    rw [hrem_z, htop_z]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

/-- **Iterated `p`-Adic Frobenius Linearization** in `ℤ[G]` for any finite abelian group `G`
and any odd prime `p ≥ 3`: for every `r : ℕ`,
`(1 + p * d)^{p^r} = 1 + p^{r + 1} * d_r` with `d_r ≡ d (mod p)` coefficientwise. -/
theorem frobenius_pow_iter {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (r : ℕ) (d : AbelianGroupRing G ℤ) :
    ∃ d_r : AbelianGroupRing G ℤ,
      (1 + (p : AbelianGroupRing G ℤ) * d) ^ (p ^ r) =
        1 + (p : AbelianGroupRing G ℤ) ^ (r + 1) * d_r ∧
      ∀ g : G, (d_r.fn g : ZMod p) = (d.fn g : ZMod p) := by
  induction r with
  | zero =>
    refine ⟨d, ?_, fun _ => rfl⟩
    simp
  | succ r ih =>
    obtain ⟨d_r, hr_pow, hr_mod⟩ := ih
    obtain ⟨d_next, hnext_pow, hnext_mod⟩ :=
      frobenius_pow_step hp hp3 (m := r + 1) (Nat.succ_pos r) d_r
    refine ⟨d_next, ?_, fun g => (hnext_mod g).trans (hr_mod g)⟩
    rw [pow_succ, pow_mul, hr_pow]
    exact hnext_pow

/-- On any finite abelian group `G` of exponent `p` (`∀ g : G, p • g = 0`), any `a : ℤ[G]` with
`augmentation a ≡ 1 (mod p)` satisfies `a ^ p = 1 + p * d₀` for some `d₀ : ℤ[G]`. -/
theorem exists_base_witt_layer {p : ℕ} [Fact p.Prime]
    (hexp : ∀ g : G, p • g = 0)
    (a : AbelianGroupRing G ℤ)
    (haug : ((AbelianGroupRing.augmentation a : ℤ) : ZMod p) = 1) :
    ∃ d₀ : AbelianGroupRing G ℤ,
      a ^ p = 1 + (p : AbelianGroupRing G ℤ) * d₀ := by
  let aBar : AbelianGroupRing G (ZMod p) := mapRingHom (Int.castRingHom (ZMod p)) a
  have haBar_eq : aBar = ∑ g : G, single g (aBar.fn g) := sum_single_eq aBar
  have hpow_mod : aBar ^ p = 1 := by
    have : CharP (AbelianGroupRing G (ZMod p)) p :=
      ⟨fun m => by
        constructor
        · intro hm
          have h0 := congrArg (fun x : AbelianGroupRing G (ZMod p) => x.fn 0) hm
          simp only [natCast_fn, ↓reduceIte, zero_fn] at h0
          exact (CharP.cast_eq_zero_iff (ZMod p) p m).mp h0
        · intro hdvd
          ext g
          simp only [natCast_fn, zero_fn]
          split_ifs
          · exact (CharP.cast_eq_zero_iff (ZMod p) p m).mpr hdvd
          · rfl⟩
    conv_lhs => rw [haBar_eq]
    rw [sum_pow_char p]
    have hterm : ∀ g : G, single g (aBar.fn g) ^ p = single (0 : G) (aBar.fn g) := by
      intro g
      rw [single_pow, hexp g, ZMod.pow_card]
    simp_rw [hterm]
    ext x
    rw [sum_fn]
    simp only [single_fn, one_fn]
    by_cases hx : x = 0
    · subst hx
      simp only [↓reduceIte]
      simp only [augmentation_apply, Int.cast_sum] at haug
      simpa [aBar] using haug
    · simp [hx]
  have hdvd : ∀ g : G, (p : ℤ) ∣ (a ^ p - 1).fn g := by
    intro g
    have hhom : mapRingHom (Int.castRingHom (ZMod p)) (a ^ p - 1) = aBar ^ p - 1 := by
      simp [aBar, map_sub, map_pow, map_one]
    have hmap : (((a ^ p - 1).fn g : ℤ) : ZMod p) = (aBar ^ p - 1).fn g := by
      have h := congrArg (fun x : AbelianGroupRing G (ZMod p) => x.fn g) hhom
      rwa [mapRingHom_fn] at h
    rw [hpow_mod, sub_self, zero_fn] at hmap
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmap
  refine ⟨⟨fun g => (a ^ p - 1).fn g / (p : ℤ)⟩, ?_⟩
  ext g
  simp only [add_fn, one_fn]
  have hp_mul (x : AbelianGroupRing G ℤ) : ((p : AbelianGroupRing G ℤ) * x).fn g = (p : ℤ) * x.fn g := by
    simp only [mul_fn, groupConv, natCast_fn, ite_mul, zero_mul]
    simp
  rw [hp_mul]
  have hdiv := Int.mul_ediv_cancel' (hdvd g)
  simp only [sub_fn, one_fn] at hdiv ⊢
  linarith

end IntegralWittLinearization

end AbelianGroupRing

end TruthMines.Core
