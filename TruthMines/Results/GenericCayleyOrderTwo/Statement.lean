module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators

/-!
# Full Sylow-two correspondence for arbitrary generic binary Cayley graphs

The doubled 2-primary critical groups of connected generic rank-(d+1)
binary Cayley multigraphs are precisely the 2-primary critical groups of
connected nongeneric rank-d binary Cayley multigraphs. The converse
realizations can be chosen connected, primitive and loopless.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo

open scoped Classical BigOperators Matrix

abbrev Vertex (r : ℕ) := Fin r → ZMod 2

/-- The actual weighted Cayley multigraph Laplacian; loops cancel. -/
def laplacian (R : Type*) [CommRing R] {r : ℕ} (w : Vertex r → ℕ) :
    Matrix (Vertex r) (Vertex r) R :=
  fun x y => (if x=y then ∑ v, (w v : R) else 0) - (w (x+y) : R)

/-- Nonzero sum of generators, with multiplicity, over the binary group. -/
def generatorSum {r : ℕ} (w : Vertex r → ℕ) : Vertex r :=
  ∑ v, (w v : ZMod 2) • v

def generic {r : ℕ} (w : Vertex r → ℕ) : Prop := generatorSum w ≠ 0

def connected {r : ℕ} (w : Vertex r → ℕ) : Prop :=
  Submodule.span (ZMod 2) {v : Vertex r | w v ≠ 0} = ⊤

def primitive {r : ℕ} (w : Vertex r → ℕ) : Prop :=
  ∀ d : ℕ, (∀ v, d ∣ w v) → d=1

abbrev MatrixCokernel {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (L : Matrix ι ι R) := (ι → R) ⧸ L.mulVecLin.toAddMonoidHom.range

/-- Weighted directions projected under a split of the generator sum. -/
def projectedWeights {d : ℕ} (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (w : Vertex (d+1) → ℕ) (y : Vertex d) : ℕ :=
  w (e.symm (0,y)) + w (e.symm (1,y))

/-- Coefficients of the actual convolution operator of a Laplacian. -/
def laplacianCoeff (R : Type*) [CommRing R] {d : ℕ} (q : Vertex d → ℕ) (y : Vertex d) : R :=
  (if y=0 then ∑ z, (q z : R) else 0) - (q y : R)

def convolution {R : Type*} [CommRing R] {d : ℕ}
    (a b : Vertex d → R) (y : Vertex d) : R :=
  ∑ v, a v * b (y+v)

/-- Degree of an integral or modular divisor. -/
def degree (R : Type*) [CommRing R] (d : ℕ) : (Vertex d → R) →+ R where
  toFun x := ∑ v, x v
  map_zero' := by simp
  map_add' := fun x y => by simp [Finset.sum_add_distrib]

abbrev DegreeZero (R : Type*) [CommRing R] (d : ℕ) := (degree R d).ker

theorem laplacian_column_sum (R : Type*) [CommRing R] {d : ℕ}
    (w : Vertex d → ℕ) (z : Vertex d) : ∑ y, laplacian R w y z = 0 := by
  have hsum : ∑ y : Vertex d, (w (y+z) : R) = ∑ y : Vertex d, (w y : R) :=
    Fintype.sum_equiv (Equiv.addRight z) _ _ (by intro y; rfl)
  simp [laplacian,Finset.sum_sub_distrib,hsum]

/-- The actual Laplacian maps divisors into the degree-zero subgroup. -/
def lapIntoDegreeZero (R : Type*) [CommRing R] {d : ℕ} (w : Vertex d → ℕ) :
    (Vertex d → R) →+ DegreeZero R d where
  toFun x := ⟨laplacian R w *ᵥ x, by
    change (∑ y : Vertex d, ∑ z : Vertex d, laplacian R w y z*x z)=0
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,laplacian_column_sum]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' := fun x y => by apply Subtype.ext; simp [Matrix.mulVec_add]

/-- Degree-zero divisors modulo the image of the genuine Laplacian.
Over the integers, this is the ordinary critical (sandpile) group. -/
abbrev CriticalCokernel (R : Type*) [CommRing R] {d : ℕ} (w : Vertex d → ℕ) :=
  DegreeZero R d ⧸ (lapIntoDegreeZero R w).range

abbrev CriticalGroup {d : ℕ} (w : Vertex d → ℕ) := CriticalCokernel ℤ w

/-- The entire 2-primary torsion subgroup, not a fixed-precision reduction. -/
def TwoPrimary (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ∃ n : ℕ, 2^n • x=0}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m,?_⟩
    rw [nsmul_add,pow_add]
    have hx : (2^n * 2^m) • x=0 := by
      rw [mul_nsmul,hn,nsmul_zero]
    have hy : (2^n * 2^m) • y=0 := by
      rw [Nat.mul_comm,mul_nsmul,hm,nsmul_zero]
    rw [hx,hy,add_zero]
  neg_mem' := by
    rintro x ⟨n,hn⟩
    refine ⟨n,?_⟩
    have h := (nsmulAddMonoidHom (2^n) : A →+ A).map_neg x
    change ((2^n : ℕ) • (-x) : A) = -((2^n : ℕ) • x) at h
    rw [hn,neg_zero] at h
    exact h

/-- The image of doubling on the 2-primary subgroup. -/
def TwicePrimary (A : Type*) [AddCommGroup A] : AddSubgroup (TwoPrimary A) :=
  (nsmulAddMonoidHom 2 : TwoPrimary A →+ TwoPrimary A).range

/-- The forward and reverse full 2-primary correspondences. The smaller
graph is allowed to be a corrected quotient of the larger one; in the
mixed-generator case it need not be the ordinary folded graph. -/
def Claim.full_generic_primary_correspondence : Prop :=
  ∀ d : ℕ,
    (∀ w : Vertex (d+1) → ℕ, generic w → connected w →
      ∃ q : Vertex d → ℕ, ¬generic q ∧ connected q ∧ q 0=0 ∧
        Nonempty (TwicePrimary (CriticalGroup w) ≃+ TwoPrimary (CriticalGroup q))) ∧
    (∀ q : Vertex d → ℕ, ¬generic q → connected q →
      ∃ w : Vertex (d+1) → ℕ, generic w ∧ connected w ∧ primitive w ∧ w 0=0 ∧
        Nonempty (TwicePrimary (CriticalGroup w) ≃+ TwoPrimary (CriticalGroup q)))

end TruthMines.Results.GenericCayleyOrderTwo
