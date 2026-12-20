module

public import TruthMines.MarcusDeOliveiraOrderFour.Affine
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # All thirteen gap generators on the same cyclic six-space

Use the diagonal and the three forward off-diagonal entries of a three-by-three
matrix. The six weak indicators become negative squares on this space. The
calculation is linked entrywise to the original complex vertex pencil.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour

abbrev IntValues := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ

def intCastValues (g : IntValues) : Values := fun i j k l => (g i j k l : ℂ)

private def intSigned (g : IntValues) : ℤ :=
  g 0 1 2 3 + g 0 1 3 2 + g 1 0 2 3 + g 1 0 3 2
   - g 2 3 0 1 - g 2 3 1 0 - g 3 2 0 1 - g 3 2 1 0

private def intPairing (g : IntValues) : ℤ :=
  2 * g 0 1 2 3 - 2 * g 0 1 3 2 + g 0 2 1 3 - g 0 2 3 1
   - g 0 3 1 2 + g 0 3 2 1 - 2 * g 1 0 2 3 + 2 * g 1 0 3 2
   - g 1 2 0 3 + g 1 2 3 0 + g 1 3 0 2 - g 1 3 2 0
   - g 2 0 1 3 + g 2 0 3 1 + g 2 1 0 3 - g 2 1 3 0
   + 2 * g 2 3 0 1 - 2 * g 2 3 1 0 + g 3 0 1 2 - g 3 0 2 1
   - g 3 1 0 2 + g 3 1 2 0 - 2 * g 3 2 0 1 + 2 * g 3 2 1 0

private theorem intSigned_spec (g : IntValues) :
    signedEntry (intCastValues g) = (intSigned g : ℂ) := by
  simp [signedEntry,intSigned,intCastValues]

private theorem intPairing_spec (g : IntValues) :
    pairingEntry (intCastValues g) = (intPairing g : ℂ) := by
  simp [pairingEntry,intPairing,intCastValues]

private def intReindex (g : IntValues) (i j : Fin 3) : IntValues := fun a b c d =>
  let p := ![a,b,c,d]
  let q := fun k => cycleMark i (p (cycleMark (inverseCycle j) k))
  g (q 0) (q 1) (q 2) (q 3)

private def intOrientation (i k : Fin 3) : ℤ := ![![0,1,-1],![-1,0,1],![1,-1,0]] i k

private theorem intOrientation_spec (i k : Fin 3) :
    orientation i k = (intOrientation i k : ℂ) := by
  fin_cases i <;> fin_cases k <;> norm_num [orientation,intOrientation]

private def intPencil (g : IntValues) (u v : Grid) : ℤ :=
  if u.1 = v.1 then
    if u.2 = v.2 then 2 * intPairing (intReindex g u.1 u.2) else 0
  else if u.2 = v.2 then 0
  else 3 * intOrientation u.1 v.1 * intOrientation u.2 v.2 *
    intSigned (intReindex g (remainingAxis u.1 v.1) (remainingAxis u.2 v.2))

private theorem intPencil_spec (g : IntValues) (u v : Grid) :
    vertexPencil (intCastValues g) u v = (intPencil g u v : ℂ) := by
  have hre (i j : Fin 3) : reindexValues (intCastValues g) i j =
      intCastValues (intReindex g i j) := rfl
  simp only [vertexPencil,Matrix.of_apply,intPencil,hre,intSigned_spec,
    intPairing_spec,intOrientation_spec]
  split_ifs <;> push_cast <;> rfl

def hit (v ref : Fin 4) : ℤ := if v=ref then 1 else 0

def pairHit (i j a b : Fin 4) : ℤ :=
  if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then 1 else 0

/-- Incidence order: fixed singletons, principal axes, and the two weak
orientations opposite each axis. These are the indicators of Gaps.md. -/
def cyclicIncidenceVector (a b c d : Fin 4) : Fin 13 → ℤ :=
  ![hit a 0,hit b 1,hit c 2,hit d 3,pairHit a b 0 1,pairHit a c 0 2,
    pairHit b c 1 2,pairHit a c 0 3,pairHit a c 1 2,pairHit b c 2 3,
    pairHit b c 0 1,pairHit a b 0 2,pairHit a b 1 3]

/-- Six times the bad facet (index zero) or six times one actual incidence.
Only values on permutation words enter the pencil. -/
def cyclicIntGenerator (k : Fin 14) : IntValues := fun a b c d =>
  let h:=cyclicIncidenceVector a b c d
  Fin.cases ((∑ j, h j)-1) (fun j => 6*h j) k

/-- The six matrix locations, in the order x₁,x₂,x₃,u₁,u₂,u₃. -/
def cyclicMatrixIndex : Fin 6 → Grid := ![(0,0),(1,1),(2,2),(1,2),(2,0),(0,1)]

/-- Direct quadratic polynomial on the six coordinates. At each of the six
weak indices it is a negative square with no restrictions on the variables. -/
def cyclicGeneratorForm {R : Type*} [CommRing R] (k : Fin 14) (v : Fin 6 → R) : R :=
  let x:=v 0; let y:=v 1; let z:=v 2
  let u:=v 3; let t:=v 4; let w:=v 5
  let sing (i j l : R) := (x+y+z)^2+(i+j+l)^2-
    ((x+i)^2+(y+j)^2+(z+l)^2)
  ![2*(y*z+z*x+x*y)-(u^2+t^2+w^2),sing u t w,sing u (-t) (-w),
    sing (-u) t (-w),sing (-u) (-t) w,2*((y+z)^2-u^2),
    2*((z+x)^2-t^2),2*((x+y)^2-w^2),-2*(x+u)^2,-2*(x-u)^2,
    -2*(y+t)^2,-2*(y-t)^2,-2*(z+w)^2,-2*(z-w)^2] k

def cycBasis (i j : Fin 6) : ℤ := if i=j then 1 else 0

def cyclicPol (k : Fin 14) (i j : Fin 6) : ℤ :=
  cyclicGeneratorForm k (cycBasis i+cycBasis j) -
    cyclicGeneratorForm k (cycBasis i) - cyclicGeneratorForm k (cycBasis j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 700000 in
private theorem cyclic_int_entries : ∀ (k : Fin 14) (i j : Fin 6),
    intPencil (cyclicIntGenerator k) (cyclicMatrixIndex i) (cyclicMatrixIndex j) =
      18*cyclicPol k i j := by decide

/-- The actual, scaled complex-valued generator whose Fourier pencil is used. -/
def cyclicGapGenerator (k : Fin 14) : Values := intCastValues (cyclicIntGenerator k)

theorem cyclic_generator_pencil_entry (k : Fin 14) (i j : Fin 6) :
    vertexPencil (cyclicGapGenerator k) (cyclicMatrixIndex i) (cyclicMatrixIndex j) =
      (18*cyclicPol k i j : ℤ) := by
  rw [cyclicGapGenerator,intPencil_spec,cyclic_int_entries]


set_option maxHeartbeats 1800000 in
/-- Quadratic evaluation, with no discretization of the six real variables.
The factor 36 accounts for the integral scaling of the generators and pencil. -/
theorem cyclic_generator_quadratic (k : Fin 14) (x : Fin 6 → ℝ) :
    (∑ i, ∑ j, x i*x j*(vertexPencil (cyclicGapGenerator k)
      (cyclicMatrixIndex i) (cyclicMatrixIndex j)).re) = 36*cyclicGeneratorForm k x := by
  simp_rw [cyclic_generator_pencil_entry]
  fin_cases k <;>
    norm_num [Fin.sum_univ_succ,cyclicPol,cycBasis,cyclicGeneratorForm,Pi.add_apply] <;> ring

end TruthMines.MarcusDeOliveiraOrderFour
