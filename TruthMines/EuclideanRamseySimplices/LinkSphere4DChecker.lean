module

public import TruthMines.Core.KernelFixedPoint

/-!
# Zero-Mathlib Pure-Kernel Definitions & Checker for the 120-Vertex 4D 600-Cell (`α = 20`)

Pure `SInt` / `Nat` / `Bool` / `List` representation of the 120 unit-quaternion vertices of the
regular 600-cell over `ℤ[√5] / 4`, two-generator `2I` quaternion left-multiplication words,
two-generator 24-element signed-cyclic stabilizer words, and witnessed clique-cover decision-tree
verifiers.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EuclideanRamseySimplices

open TruthMines.KernelFixedPoint

abbrev Q5Coord := SInt × SInt
abbrev Q5Vec4 := Q5Coord × Q5Coord × Q5Coord × Q5Coord

@[inline] def q5Eq (x y : Q5Coord) : Bool := sEq x.1 y.1 && sEq x.2 y.2

@[inline] def q5VecEq (u v : Q5Vec4) : Bool :=
  let (u0, u1, u2, u3) := u
  let (v0, v1, v2, v3) := v
  q5Eq u0 v0 && q5Eq u1 v1 && q5Eq u2 v2 && q5Eq u3 v3

@[inline] def q5Add (x y : Q5Coord) : Q5Coord := (sAdd x.1 y.1, sAdd x.2 y.2)
@[inline] def q5Sub (x y : Q5Coord) : Q5Coord := (sSub x.1 y.1, sSub x.2 y.2)
@[inline] def q5Neg (x : Q5Coord) : Q5Coord := (sNeg x.1, sNeg x.2)

@[inline] def q5RawMul (x y : Q5Coord) : Q5Coord :=
  (sAdd (sMul x.1 y.1) (sMulNat (sMul x.2 y.2) 5),
   sAdd (sMul x.1 y.2) (sMul x.2 y.1))

def q5Dot16 (u v : Q5Vec4) : Q5Coord :=
  let (u0, u1, u2, u3) := u
  let (v0, v1, v2, v3) := v
  q5Add (q5Add (q5RawMul u0 v0) (q5RawMul u1 v1))
        (q5Add (q5RawMul u2 v2) (q5RawMul u3 v3))

def q5QuatMul4 (p q : Q5Vec4) : Q5Vec4 :=
  let (w1, x1, y1, z1) := p
  let (w2, x2, y2, z2) := q
  (q5Sub (q5Sub (q5Sub (q5RawMul w1 w2) (q5RawMul x1 x2)) (q5RawMul y1 y2)) (q5RawMul z1 z2),
   q5Add (q5Add (q5RawMul w1 x2) (q5RawMul x1 w2)) (q5Sub (q5RawMul y1 z2) (q5RawMul z1 y2)),
   q5Add (q5Sub (q5RawMul w1 y2) (q5RawMul x1 z2)) (q5Add (q5RawMul y1 w2) (q5RawMul z1 x2)),
   q5Add (q5Add (q5RawMul w1 z2) (q5RawMul x1 y2)) (q5Sub (q5RawMul z1 w2) (q5RawMul y1 x2)))

def q5Scale4 (v : Q5Vec4) : Q5Vec4 :=
  let (v0, v1, v2, v3) := v
  ((sMulNat v0.1 4, sMulNat v0.2 4),
   (sMulNat v1.1 4, sMulNat v1.2 4),
   (sMulNat v2.1 4, sMulNat v2.2 4),
   (sMulNat v3.1 4, sMulNat v3.2 4))

def q5Cyc (v : Q5Vec4) : Q5Vec4 :=
  let (v0, v1, v2, v3) := v
  (v0, v2, v3, v1)

def q5Neg1 (v : Q5Vec4) : Q5Vec4 :=
  let (v0, v1, v2, v3) := v
  (v0, q5Neg v1, v2, v3)

def cell600Zero : Q5Vec4 := ((sZero, sZero), (sZero, sZero), (sZero, sZero), (sZero, sZero))

def cell600Q0 : List Q5Vec4 := [
  ((sOfNat 4, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sNegNat 4, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sOfNat 4, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sNegNat 4, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 4, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0), (sNegNat 4, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 4, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 0, sOfNat 0), (sNegNat 4, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sOfNat 1, sOfNat 1), (sNegNat 1, sOfNat 1), (sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sOfNat 1, sOfNat 1), (sOfNat 1, sNegNat 1), (sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sOfNat 1, sOfNat 1), (sNegNat 1, sOfNat 1), (sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sOfNat 1, sOfNat 1), (sOfNat 1, sNegNat 1), (sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sNegNat 1, sNegNat 1), (sNegNat 1, sOfNat 1), (sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sNegNat 1, sNegNat 1), (sOfNat 1, sNegNat 1), (sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0))
]

def cell600Q1 : List Q5Vec4 := [
  ((sNegNat 1, sNegNat 1), (sNegNat 1, sOfNat 1), (sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sNegNat 1, sNegNat 1), (sOfNat 1, sNegNat 1), (sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0)),
  ((sOfNat 1, sOfNat 1), (sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1)),
  ((sOfNat 1, sOfNat 1), (sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1)),
  ((sOfNat 1, sOfNat 1), (sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1)),
  ((sOfNat 1, sOfNat 1), (sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1)),
  ((sNegNat 1, sNegNat 1), (sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1)),
  ((sNegNat 1, sNegNat 1), (sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1)),
  ((sNegNat 1, sNegNat 1), (sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1)),
  ((sNegNat 1, sNegNat 1), (sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1)),
  ((sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1), (sOfNat 2, sOfNat 0)),
  ((sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1), (sOfNat 2, sOfNat 0)),
  ((sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1), (sNegNat 2, sOfNat 0)),
  ((sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1), (sNegNat 2, sOfNat 0)),
  ((sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1), (sOfNat 2, sOfNat 0)),
  ((sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1), (sOfNat 2, sOfNat 0)),
  ((sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1), (sNegNat 2, sOfNat 0)),
  ((sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1), (sNegNat 2, sOfNat 0)),
  ((sNegNat 1, sOfNat 1), (sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sOfNat 1, sNegNat 1), (sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sNegNat 1, sOfNat 1), (sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sOfNat 1, sNegNat 1), (sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sNegNat 1, sOfNat 1), (sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sOfNat 1, sNegNat 1), (sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0)),
  ((sNegNat 1, sOfNat 1), (sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sOfNat 1, sNegNat 1), (sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0)),
  ((sNegNat 1, sOfNat 1), (sOfNat 2, sOfNat 0), (sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0)),
  ((sOfNat 1, sNegNat 1), (sOfNat 2, sOfNat 0), (sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0)),
  ((sNegNat 1, sOfNat 1), (sNegNat 2, sOfNat 0), (sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0)),
  ((sOfNat 1, sNegNat 1), (sNegNat 2, sOfNat 0), (sOfNat 1, sOfNat 1), (sOfNat 0, sOfNat 0))
]

def cell600Q2 : List Q5Vec4 := [
  ((sNegNat 1, sOfNat 1), (sOfNat 2, sOfNat 0), (sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0)),
  ((sOfNat 1, sNegNat 1), (sOfNat 2, sOfNat 0), (sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0)),
  ((sNegNat 1, sOfNat 1), (sNegNat 2, sOfNat 0), (sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0)),
  ((sOfNat 1, sNegNat 1), (sNegNat 2, sOfNat 0), (sNegNat 1, sNegNat 1), (sOfNat 0, sOfNat 0)),
  ((sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 1, sOfNat 1)),
  ((sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 1, sOfNat 1)),
  ((sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 1, sOfNat 1)),
  ((sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 1, sOfNat 1)),
  ((sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 1, sNegNat 1)),
  ((sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 1, sNegNat 1)),
  ((sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 1, sNegNat 1)),
  ((sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 1, sNegNat 1)),
  ((sOfNat 2, sOfNat 0), (sOfNat 1, sOfNat 1), (sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sOfNat 1, sOfNat 1), (sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sOfNat 1, sOfNat 1), (sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sOfNat 1, sOfNat 1), (sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sNegNat 1, sNegNat 1), (sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sNegNat 1, sNegNat 1), (sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sNegNat 1, sNegNat 1), (sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0)),
  ((sNegNat 2, sOfNat 0), (sNegNat 1, sNegNat 1), (sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0)),
  ((sOfNat 2, sOfNat 0), (sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1)),
  ((sOfNat 2, sOfNat 0), (sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1)),
  ((sNegNat 2, sOfNat 0), (sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1)),
  ((sNegNat 2, sOfNat 0), (sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1)),
  ((sOfNat 2, sOfNat 0), (sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1)),
  ((sOfNat 2, sOfNat 0), (sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1)),
  ((sNegNat 2, sOfNat 0), (sNegNat 1, sOfNat 1), (sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1)),
  ((sNegNat 2, sOfNat 0), (sOfNat 1, sNegNat 1), (sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1)),
  ((sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1), (sNegNat 1, sOfNat 1)),
  ((sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1), (sOfNat 1, sNegNat 1))
]

def cell600Q3 : List Q5Vec4 := [
  ((sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1), (sNegNat 1, sOfNat 1)),
  ((sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1), (sOfNat 1, sNegNat 1)),
  ((sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1), (sNegNat 1, sOfNat 1)),
  ((sOfNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1), (sOfNat 1, sNegNat 1)),
  ((sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1), (sNegNat 1, sOfNat 1)),
  ((sNegNat 2, sOfNat 0), (sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1), (sOfNat 1, sNegNat 1)),
  ((sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1), (sOfNat 2, sOfNat 0), (sNegNat 1, sOfNat 1)),
  ((sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1), (sOfNat 2, sOfNat 0), (sOfNat 1, sNegNat 1)),
  ((sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1), (sNegNat 2, sOfNat 0), (sNegNat 1, sOfNat 1)),
  ((sOfNat 0, sOfNat 0), (sOfNat 1, sOfNat 1), (sNegNat 2, sOfNat 0), (sOfNat 1, sNegNat 1)),
  ((sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1), (sOfNat 2, sOfNat 0), (sNegNat 1, sOfNat 1)),
  ((sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1), (sOfNat 2, sOfNat 0), (sOfNat 1, sNegNat 1)),
  ((sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1), (sNegNat 2, sOfNat 0), (sNegNat 1, sOfNat 1)),
  ((sOfNat 0, sOfNat 0), (sNegNat 1, sNegNat 1), (sNegNat 2, sOfNat 0), (sOfNat 1, sNegNat 1)),
  ((sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1), (sOfNat 1, sOfNat 1), (sOfNat 2, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1), (sOfNat 1, sOfNat 1), (sOfNat 2, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1), (sOfNat 1, sOfNat 1), (sNegNat 2, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1), (sOfNat 1, sOfNat 1), (sNegNat 2, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1), (sNegNat 1, sNegNat 1), (sOfNat 2, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1), (sNegNat 1, sNegNat 1), (sOfNat 2, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sNegNat 1, sOfNat 1), (sNegNat 1, sNegNat 1), (sNegNat 2, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sOfNat 1, sNegNat 1), (sNegNat 1, sNegNat 1), (sNegNat 2, sOfNat 0)),
  ((sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 1, sOfNat 1), (sOfNat 1, sOfNat 1)),
  ((sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 1, sNegNat 1), (sOfNat 1, sOfNat 1)),
  ((sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 1, sOfNat 1), (sOfNat 1, sOfNat 1)),
  ((sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 1, sNegNat 1), (sOfNat 1, sOfNat 1)),
  ((sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0), (sNegNat 1, sOfNat 1), (sNegNat 1, sNegNat 1)),
  ((sOfNat 0, sOfNat 0), (sOfNat 2, sOfNat 0), (sOfNat 1, sNegNat 1), (sNegNat 1, sNegNat 1)),
  ((sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0), (sNegNat 1, sOfNat 1), (sNegNat 1, sNegNat 1)),
  ((sOfNat 0, sOfNat 0), (sNegNat 2, sOfNat 0), (sOfNat 1, sNegNat 1), (sNegNat 1, sNegNat 1))
]

def cell600List : List Q5Vec4 := cell600Q0 ++ cell600Q1 ++ cell600Q2 ++ cell600Q3

def cell600Get (i : Nat) : Q5Vec4 :=
  let opt :=
    if Nat.blt i 60 then
      if Nat.blt i 30 then listNthNat cell600Q0 0 i else listNthNat cell600Q1 30 i
    else
      if Nat.blt i 90 then listNthNat cell600Q2 60 i else listNthNat cell600Q3 90 i
  match opt with
  | some v => v
  | none => cell600Zero

def adj600Q0 : List (List Nat) := [
  [8, 9, 10, 11, 12, 13, 14, 15, 72, 73, 76, 77, 80, 81, 84, 85, 88, 89, 92, 93],
  [16, 17, 18, 19, 20, 21, 22, 23, 74, 75, 78, 79, 82, 83, 86, 87, 90, 91, 94, 95],
  [8, 9, 10, 11, 16, 17, 18, 19, 32, 33, 36, 37, 56, 57, 60, 61, 112, 113, 116, 117],
  [12, 13, 14, 15, 20, 21, 22, 23, 34, 35, 38, 39, 58, 59, 62, 63, 114, 115, 118, 119],
  [8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 64, 65, 68, 69, 96, 97, 100, 101],
  [10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31, 66, 67, 70, 71, 98, 99, 102, 103],
  [8, 10, 12, 14, 16, 18, 20, 22, 40, 41, 44, 45, 48, 49, 52, 53, 104, 105, 108, 109],
  [9, 11, 13, 15, 17, 19, 21, 23, 42, 43, 46, 47, 50, 51, 54, 55, 106, 107, 110, 111],
  [0, 2, 4, 6, 9, 10, 12, 16, 25, 33, 41, 49, 57, 65, 73, 81, 89, 97, 105, 113],
  [0, 2, 4, 7, 8, 11, 13, 17, 25, 32, 43, 51, 57, 69, 73, 85, 88, 96, 107, 117],
  [0, 2, 5, 6, 8, 11, 14, 18, 27, 33, 40, 49, 61, 67, 72, 81, 93, 99, 109, 112],
  [0, 2, 5, 7, 9, 10, 15, 19, 27, 32, 42, 51, 61, 71, 72, 85, 92, 98, 111, 116],
  [0, 3, 4, 6, 8, 13, 14, 20, 24, 35, 41, 53, 59, 65, 77, 80, 89, 101, 104, 115],
  [0, 3, 4, 7, 9, 12, 15, 21, 24, 34, 43, 55, 59, 69, 77, 84, 88, 100, 106, 119],
  [0, 3, 5, 6, 10, 12, 15, 22, 26, 35, 40, 53, 63, 67, 76, 80, 93, 103, 108, 114],
  [0, 3, 5, 7, 11, 13, 14, 23, 26, 34, 42, 55, 63, 71, 76, 84, 92, 102, 110, 118],
  [1, 2, 4, 6, 8, 17, 18, 20, 29, 37, 45, 48, 56, 64, 75, 83, 91, 97, 105, 113],
  [1, 2, 4, 7, 9, 16, 19, 21, 29, 36, 47, 50, 56, 68, 75, 87, 90, 96, 107, 117],
  [1, 2, 5, 6, 10, 16, 19, 22, 31, 37, 44, 48, 60, 66, 74, 83, 95, 99, 109, 112],
  [1, 2, 5, 7, 11, 17, 18, 23, 31, 36, 46, 50, 60, 70, 74, 87, 94, 98, 111, 116],
  [1, 3, 4, 6, 12, 16, 21, 22, 28, 39, 45, 52, 58, 64, 79, 82, 91, 101, 104, 115],
  [1, 3, 4, 7, 13, 17, 20, 23, 28, 38, 47, 54, 58, 68, 79, 86, 90, 100, 106, 119],
  [1, 3, 5, 6, 14, 18, 20, 23, 30, 39, 44, 52, 62, 66, 78, 82, 95, 103, 108, 114],
  [1, 3, 5, 7, 15, 19, 21, 22, 30, 38, 46, 54, 62, 70, 78, 86, 94, 102, 110, 118],
  [4, 12, 13, 26, 34, 35, 41, 43, 48, 50, 58, 64, 68, 73, 80, 84, 96, 97, 104, 106],
  [4, 8, 9, 27, 32, 33, 41, 43, 52, 54, 56, 64, 68, 77, 81, 85, 100, 101, 105, 107],
  [5, 14, 15, 24, 34, 35, 40, 42, 48, 50, 62, 66, 70, 72, 80, 84, 98, 99, 108, 110],
  [5, 10, 11, 25, 32, 33, 40, 42, 52, 54, 60, 66, 70, 76, 81, 85, 102, 103, 109, 111],
  [4, 20, 21, 30, 38, 39, 45, 47, 49, 51, 59, 65, 69, 75, 82, 86, 96, 97, 104, 106],
  [4, 16, 17, 31, 36, 37, 45, 47, 53, 55, 57, 65, 69, 79, 83, 87, 100, 101, 105, 107]
]

def adj600Q1 : List (List Nat) := [
  [5, 22, 23, 28, 38, 39, 44, 46, 49, 51, 63, 67, 71, 74, 82, 86, 98, 99, 108, 110],
  [5, 18, 19, 29, 36, 37, 44, 46, 53, 55, 61, 67, 71, 78, 83, 87, 102, 103, 109, 111],
  [2, 9, 11, 25, 27, 34, 42, 43, 50, 56, 60, 64, 66, 81, 88, 92, 96, 98, 112, 113],
  [2, 8, 10, 25, 27, 35, 40, 41, 48, 56, 60, 68, 70, 85, 89, 93, 97, 99, 116, 117],
  [3, 13, 15, 24, 26, 32, 42, 43, 54, 58, 62, 64, 66, 80, 88, 92, 100, 102, 114, 115],
  [3, 12, 14, 24, 26, 33, 40, 41, 52, 58, 62, 68, 70, 84, 89, 93, 101, 103, 118, 119],
  [2, 17, 19, 29, 31, 38, 46, 47, 51, 57, 61, 65, 67, 83, 90, 94, 96, 98, 112, 113],
  [2, 16, 18, 29, 31, 39, 44, 45, 49, 57, 61, 69, 71, 87, 91, 95, 97, 99, 116, 117],
  [3, 21, 23, 28, 30, 36, 46, 47, 55, 59, 63, 65, 67, 82, 90, 94, 100, 102, 114, 115],
  [3, 20, 22, 28, 30, 37, 44, 45, 53, 59, 63, 69, 71, 86, 91, 95, 101, 103, 118, 119],
  [6, 10, 14, 26, 27, 33, 35, 42, 48, 52, 56, 58, 66, 72, 76, 89, 104, 105, 112, 114],
  [6, 8, 12, 24, 25, 33, 35, 43, 48, 52, 60, 62, 64, 73, 77, 93, 108, 109, 113, 115],
  [7, 11, 15, 26, 27, 32, 34, 40, 50, 54, 56, 58, 70, 72, 76, 88, 106, 107, 116, 118],
  [7, 9, 13, 24, 25, 32, 34, 41, 50, 54, 60, 62, 68, 73, 77, 92, 110, 111, 117, 119],
  [6, 18, 22, 30, 31, 37, 39, 46, 49, 53, 57, 59, 67, 74, 78, 91, 104, 105, 112, 114],
  [6, 16, 20, 28, 29, 37, 39, 47, 49, 53, 61, 63, 65, 75, 79, 95, 108, 109, 113, 115],
  [7, 19, 23, 30, 31, 36, 38, 44, 51, 55, 57, 59, 71, 74, 78, 90, 106, 107, 116, 118],
  [7, 17, 21, 28, 29, 36, 38, 45, 51, 55, 61, 63, 69, 75, 79, 94, 110, 111, 117, 119],
  [6, 16, 18, 24, 26, 33, 40, 41, 50, 56, 60, 64, 66, 74, 75, 82, 97, 99, 104, 108],
  [6, 8, 10, 28, 30, 37, 44, 45, 51, 57, 61, 65, 67, 72, 73, 80, 97, 99, 104, 108],
  [7, 17, 19, 24, 26, 32, 42, 43, 48, 56, 60, 68, 70, 74, 75, 86, 96, 98, 106, 110],
  [7, 9, 11, 28, 30, 36, 46, 47, 49, 57, 61, 69, 71, 72, 73, 84, 96, 98, 106, 110],
  [6, 20, 22, 25, 27, 35, 40, 41, 54, 58, 62, 64, 66, 78, 79, 83, 101, 103, 105, 109],
  [6, 12, 14, 29, 31, 39, 44, 45, 55, 59, 63, 65, 67, 76, 77, 81, 101, 103, 105, 109],
  [7, 21, 23, 25, 27, 34, 42, 43, 52, 58, 62, 68, 70, 78, 79, 87, 100, 102, 107, 111],
  [7, 13, 15, 29, 31, 38, 46, 47, 53, 59, 63, 69, 71, 76, 77, 85, 100, 102, 107, 111],
  [2, 16, 17, 25, 32, 33, 40, 42, 48, 50, 58, 64, 68, 74, 90, 91, 105, 107, 112, 116],
  [2, 8, 9, 29, 36, 37, 44, 46, 49, 51, 59, 65, 69, 72, 88, 89, 105, 107, 112, 116],
  [3, 20, 21, 24, 34, 35, 40, 42, 52, 54, 56, 64, 68, 78, 90, 91, 104, 106, 114, 118],
  [3, 12, 13, 28, 38, 39, 44, 46, 53, 55, 57, 65, 69, 76, 88, 89, 104, 106, 114, 118]
]

def adj600Q2 : List (List Nat) := [
  [2, 18, 19, 27, 32, 33, 41, 43, 48, 50, 62, 66, 70, 75, 94, 95, 109, 111, 113, 117],
  [2, 10, 11, 31, 36, 37, 45, 47, 49, 51, 63, 67, 71, 73, 92, 93, 109, 111, 113, 117],
  [3, 22, 23, 26, 34, 35, 41, 43, 52, 54, 60, 66, 70, 79, 94, 95, 108, 110, 115, 119],
  [3, 14, 15, 30, 38, 39, 45, 47, 53, 55, 61, 67, 71, 77, 92, 93, 108, 110, 115, 119],
  [4, 16, 20, 24, 25, 32, 34, 41, 48, 52, 56, 58, 66, 82, 83, 90, 96, 100, 113, 115],
  [4, 8, 12, 28, 29, 36, 38, 45, 49, 53, 57, 59, 67, 80, 81, 88, 96, 100, 113, 115],
  [5, 18, 22, 26, 27, 32, 34, 40, 48, 52, 60, 62, 64, 82, 83, 94, 98, 102, 112, 114],
  [5, 10, 14, 30, 31, 36, 38, 44, 49, 53, 61, 63, 65, 80, 81, 92, 98, 102, 112, 114],
  [4, 17, 21, 24, 25, 33, 35, 43, 50, 54, 56, 58, 70, 86, 87, 91, 97, 101, 117, 119],
  [4, 9, 13, 28, 29, 37, 39, 47, 51, 55, 57, 59, 71, 84, 85, 89, 97, 101, 117, 119],
  [5, 19, 23, 26, 27, 33, 35, 42, 50, 54, 60, 62, 68, 86, 87, 95, 99, 103, 116, 118],
  [5, 11, 15, 30, 31, 37, 39, 46, 51, 55, 61, 63, 69, 84, 85, 93, 99, 103, 116, 118],
  [0, 10, 11, 26, 40, 42, 49, 51, 57, 74, 80, 84, 88, 89, 98, 99, 104, 106, 112, 116],
  [0, 8, 9, 24, 41, 43, 49, 51, 61, 75, 80, 84, 92, 93, 96, 97, 108, 110, 113, 117],
  [1, 18, 19, 30, 44, 46, 48, 50, 56, 72, 82, 86, 90, 91, 98, 99, 104, 106, 112, 116],
  [1, 16, 17, 28, 45, 47, 48, 50, 60, 73, 82, 86, 94, 95, 96, 97, 108, 110, 113, 117],
  [0, 14, 15, 27, 40, 42, 53, 55, 59, 78, 81, 85, 88, 89, 102, 103, 105, 107, 114, 118],
  [0, 12, 13, 25, 41, 43, 53, 55, 63, 79, 81, 85, 92, 93, 100, 101, 109, 111, 115, 119],
  [1, 22, 23, 31, 44, 46, 52, 54, 58, 76, 83, 87, 90, 91, 102, 103, 105, 107, 114, 118],
  [1, 20, 21, 29, 45, 47, 52, 54, 62, 77, 83, 87, 94, 95, 100, 101, 109, 111, 115, 119],
  [0, 12, 14, 24, 26, 34, 49, 65, 67, 72, 73, 82, 88, 92, 96, 98, 104, 108, 114, 115],
  [0, 8, 10, 25, 27, 32, 53, 65, 67, 76, 77, 83, 88, 92, 100, 102, 105, 109, 112, 113],
  [1, 20, 22, 28, 30, 38, 48, 64, 66, 74, 75, 80, 90, 94, 96, 98, 104, 108, 114, 115],
  [1, 16, 18, 29, 31, 36, 52, 64, 66, 78, 79, 81, 90, 94, 100, 102, 105, 109, 112, 113],
  [0, 13, 15, 24, 26, 35, 51, 69, 71, 72, 73, 86, 89, 93, 97, 99, 106, 110, 118, 119],
  [0, 9, 11, 25, 27, 33, 55, 69, 71, 76, 77, 87, 89, 93, 101, 103, 107, 111, 116, 117],
  [1, 21, 23, 28, 30, 39, 50, 68, 70, 74, 75, 84, 91, 95, 97, 99, 106, 110, 118, 119],
  [1, 17, 19, 29, 31, 37, 54, 68, 70, 78, 79, 85, 91, 95, 101, 103, 107, 111, 116, 117],
  [0, 9, 13, 32, 34, 42, 57, 59, 65, 72, 76, 80, 81, 90, 96, 100, 106, 107, 112, 114],
  [0, 8, 12, 33, 35, 40, 57, 59, 69, 72, 76, 84, 85, 91, 97, 101, 104, 105, 116, 118]
]

def adj600Q3 : List (List Nat) := [
  [1, 17, 21, 36, 38, 46, 56, 58, 64, 74, 78, 82, 83, 88, 96, 100, 106, 107, 112, 114],
  [1, 16, 20, 37, 39, 44, 56, 58, 68, 74, 78, 86, 87, 89, 97, 101, 104, 105, 116, 118],
  [0, 11, 15, 32, 34, 43, 61, 63, 67, 73, 77, 80, 81, 94, 98, 102, 110, 111, 113, 115],
  [0, 10, 14, 33, 35, 41, 61, 63, 71, 73, 77, 84, 85, 95, 99, 103, 108, 109, 117, 119],
  [1, 19, 23, 36, 38, 47, 60, 62, 66, 75, 79, 82, 83, 92, 98, 102, 110, 111, 113, 115],
  [1, 18, 22, 37, 39, 45, 60, 62, 70, 75, 79, 86, 87, 93, 99, 103, 108, 109, 117, 119],
  [4, 9, 17, 24, 28, 32, 36, 50, 51, 64, 65, 73, 75, 80, 82, 88, 90, 98, 106, 113],
  [4, 8, 16, 24, 28, 33, 37, 48, 49, 68, 69, 73, 75, 84, 86, 89, 91, 99, 104, 117],
  [5, 11, 19, 26, 30, 32, 36, 50, 51, 66, 67, 72, 74, 80, 82, 92, 94, 96, 110, 112],
  [5, 10, 18, 26, 30, 33, 37, 48, 49, 70, 71, 72, 74, 84, 86, 93, 95, 97, 108, 116],
  [4, 13, 21, 25, 29, 34, 38, 54, 55, 64, 65, 77, 79, 81, 83, 88, 90, 102, 107, 115],
  [4, 12, 20, 25, 29, 35, 39, 52, 53, 68, 69, 77, 79, 85, 87, 89, 91, 103, 105, 119],
  [5, 15, 23, 27, 31, 34, 38, 54, 55, 66, 67, 76, 78, 81, 83, 92, 94, 100, 111, 114],
  [5, 14, 22, 27, 31, 35, 39, 52, 53, 70, 71, 76, 78, 85, 87, 93, 95, 101, 109, 118],
  [6, 12, 20, 24, 28, 40, 44, 48, 49, 58, 59, 72, 74, 80, 82, 89, 91, 97, 106, 114],
  [6, 8, 16, 25, 29, 40, 44, 52, 53, 56, 57, 76, 78, 81, 83, 89, 91, 101, 107, 112],
  [7, 13, 21, 24, 28, 42, 46, 50, 51, 58, 59, 72, 74, 84, 86, 88, 90, 96, 104, 118],
  [7, 9, 17, 25, 29, 42, 46, 54, 55, 56, 57, 76, 78, 85, 87, 88, 90, 100, 105, 116],
  [6, 14, 22, 26, 30, 41, 45, 48, 49, 62, 63, 73, 75, 80, 82, 93, 95, 99, 110, 115],
  [6, 10, 18, 27, 31, 41, 45, 52, 53, 60, 61, 77, 79, 81, 83, 93, 95, 103, 111, 113],
  [7, 15, 23, 26, 30, 43, 47, 50, 51, 62, 63, 73, 75, 84, 86, 92, 94, 98, 108, 119],
  [7, 11, 19, 27, 31, 43, 47, 54, 55, 60, 61, 77, 79, 85, 87, 92, 94, 102, 109, 117],
  [2, 10, 18, 32, 36, 40, 44, 56, 57, 66, 67, 72, 74, 81, 83, 88, 90, 98, 105, 114],
  [2, 8, 16, 32, 36, 41, 45, 60, 61, 64, 65, 73, 75, 81, 83, 92, 94, 96, 109, 115],
  [3, 14, 22, 34, 38, 40, 44, 58, 59, 66, 67, 76, 78, 80, 82, 88, 90, 102, 104, 112],
  [3, 12, 20, 34, 38, 41, 45, 62, 63, 64, 65, 77, 79, 80, 82, 92, 94, 100, 108, 113],
  [2, 11, 19, 33, 37, 42, 46, 56, 57, 70, 71, 72, 74, 85, 87, 89, 91, 99, 107, 118],
  [2, 9, 17, 33, 37, 43, 47, 60, 61, 68, 69, 73, 75, 85, 87, 93, 95, 97, 111, 119],
  [3, 15, 23, 35, 39, 42, 46, 58, 59, 70, 71, 76, 78, 84, 86, 89, 91, 103, 106, 116],
  [3, 13, 21, 35, 39, 43, 47, 62, 63, 68, 69, 77, 79, 84, 86, 93, 95, 101, 110, 117]
]

def adjLists600 : List (List Nat) := adj600Q0 ++ adj600Q1 ++ adj600Q2 ++ adj600Q3

@[inline] def natMemList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || natMemList x ys

def fastAdj600 (i j : Nat) : Bool :=
  let opt :=
    if Nat.blt i 60 then
      if Nat.blt i 30 then listNthNat adj600Q0 0 i else listNthNat adj600Q1 30 i
    else
      if Nat.blt i 90 then listNthNat adj600Q2 60 i else listNthNat adj600Q3 90 i
  match opt with
  | some nbrs => natMemList j nbrs
  | none => false

def checkAdjRow (vi : Q5Vec4) (nbrs : List Nat) : Nat → List Q5Vec4 → Bool
  | _, [] => true
  | j, vj :: rest =>
    Bool.beq (natMemList j nbrs) (q5Eq (q5Dot16 vi vj) (sOfNat 8, sZero)) &&
    checkAdjRow vi nbrs (Nat.add j 1) rest

def checkNormsAndAdjAux : List Q5Vec4 → List (List Nat) → Bool
  | [], [] => true
  | vi :: vRest, nbrs :: nRest =>
    q5Eq (q5Dot16 vi vi) (sOfNat 16, sZero) &&
    checkAdjRow vi nbrs 0 cell600List &&
    checkNormsAndAdjAux vRest nRest
  | _, _ => false

def checkNormsAndAdj600 : Bool :=
  Nat.beq (listLenNat cell600Q0 0) 30 &&
  Nat.beq (listLenNat cell600Q1 0) 30 &&
  Nat.beq (listLenNat cell600Q2 0) 30 &&
  Nat.beq (listLenNat cell600Q3 0) 30 &&
  Nat.beq (listLenNat adj600Q0 0) 30 &&
  Nat.beq (listLenNat adj600Q1 0) 30 &&
  Nat.beq (listLenNat adj600Q2 0) 30 &&
  Nat.beq (listLenNat adj600Q3 0) 30 &&
  q5VecEq (cell600Get 0) ((sOfNat 4, sZero), (sZero, sZero), (sZero, sZero), (sZero, sZero)) &&
  checkNormsAndAdjAux cell600List adjLists600

def permLeftA : List Nat := [8, 23, 17, 14, 20, 11, 18, 13, 16, 4, 2, 9, 6, 12, 10, 0, 1, 21, 19, 7, 22, 3, 5, 15, 104, 64, 72, 32, 39, 79, 71, 111, 96, 56, 80, 40, 47, 87, 63, 103, 112, 48, 88, 24, 31, 95, 55, 119, 74, 37, 106, 69, 66, 109, 34, 77, 90, 29, 114, 53, 50, 117, 26, 93, 82, 45, 98, 61, 58, 101, 42, 85, 57, 97, 46, 86, 81, 41, 102, 62, 49, 113, 30, 94, 89, 25, 118, 54, 65, 105, 38, 78, 73, 33, 110, 70, 28, 91, 51, 116, 115, 52, 92, 27, 44, 83, 59, 100, 99, 60, 84, 43, 36, 75, 67, 108, 107, 68, 76, 35]
def permLeftB : List Nat := [30, 25, 53, 50, 92, 91, 119, 112, 63, 67, 39, 44, 110, 98, 86, 74, 77, 81, 101, 105, 43, 32, 68, 56, 94, 61, 1, 37, 34, 0, 58, 89, 31, 45, 19, 75, 76, 12, 42, 24, 95, 47, 18, 36, 35, 13, 40, 88, 79, 3, 83, 114, 117, 84, 2, 72, 109, 14, 60, 26, 29, 59, 17, 106, 111, 15, 87, 118, 113, 80, 16, 104, 22, 38, 52, 100, 99, 51, 33, 9, 23, 71, 54, 85, 82, 49, 64, 8, 5, 108, 27, 41, 46, 28, 107, 4, 102, 115, 78, 20, 11, 73, 116, 97, 62, 93, 66, 10, 21, 69, 90, 57, 103, 55, 70, 7, 6, 65, 48, 96]

def checkLeftMulPerm (qg : Q5Vec4) : List Q5Vec4 → List Nat → Bool
  | [], [] => true
  | vx :: vRest, idx :: iRest =>
    Nat.blt idx 120 &&
    q5VecEq (q5Scale4 (cell600Get idx)) (q5QuatMul4 qg vx) &&
    checkLeftMulPerm qg vRest iRest
  | _, _ => false

def applyPermNat (perm : List Nat) (x : Nat) : Nat :=
  match listNthNat perm 0 x with
  | some y => y
  | none => 0

def applyWordNat (p0 p1 : List Nat) : List Bool → Nat → Nat
  | [], x => x
  | false :: ws, x => applyWordNat p0 p1 ws (applyPermNat p0 x)
  | true :: ws, x => applyWordNat p0 p1 ws (applyPermNat p1 x)

def wordsToZero600 : List (List Bool) := [
  [],
  [false, false, false],
  [true, false, false, true, true],
  [false, true, true, true, true, false, true],
  [true, true, false, true, false, false, true],
  [true, true, true, true, false, true, false],
  [false, true, false, true, true, true, false],
  [true, false, false, true, false, true, false],
  [false, false, false, false, false],
  [true, false, false, true, true, false],
  [false, true, false, false, true, true],
  [true, false, false, true, false, true],
  [true, true, false, true, false, false, true, false],
  [true, false, false, true, true, false, false],
  [true, true, true, true, false, true],
  [false],
  [false, false, false, false],
  [true, false, true, true, false, false, true],
  [true, false, true, true, true, false],
  [true, true, true, true, false, true, false, false],
  [false, true, false, true, true, true],
  [true, true, false, true, false, true],
  [true, false, true, true, true],
  [false, false],
  [false, true, false, true, false, false, false],
  [true, false, true, true, false],
  [true, false, false, false],
  [false, true, false, true, false, true],
  [true, false, true, false, false],
  [true],
  [true, true, true, true],
  [false, true, false, true],
  [true, false, true, false, true],
  [false, true, false, true, true],
  [false, true, false, false],
  [true, false, true, true, true, false, true],
  [false, true, false, true, false],
  [false, true, false, false, false, false, false],
  [true, false, false, true, false],
  [true, false, true, false, true, false, false, false],
  [true, false, true, false, false, false, false],
  [true, true, false, true, false],
  [false, false, true, false],
  [true, false, true, false, true, false],
  [false, false, true, false, true],
  [false, false, true, false, false, false, false],
  [false, true, false, false, true],
  [true, false, true, false],
  [false, true, true, true, true, false],
  [false, false, true, false, false, false, false, false],
  [false, false, true, true, false, false, false],
  [false, true, true, false, false],
  [true, true, true, false],
  [false, false, true, true],
  [false, false, true, false, false],
  [true, false, false, true],
  [true, false, true, true],
  [false, true],
  [true, true, true],
  [true, true, false, false, false],
  [true, true],
  [false, true, true, false],
  [false, true, false, false, false],
  [true, false, true, true, false, false, false],
  [true, true, false, true],
  [true, false],
  [true, true, false, false, false, false, false],
  [false, false, true, true, false],
  [false, true, true, true],
  [true, true, false, false],
  [true, false, false, false, false],
  [true, true, false, true, false, false, false],
  [false, false, true],
  [true, true, false, false, true, false],
  [true, true, true, true, false],
  [false, true, true, true, false, true],
  [false, false, true, true, false, false, true],
  [true, false, true, true, false, false],
  [true, false, true, false, true, true],
  [false, false, true, false, false, false],
  [true, false, false],
  [false, true, true, false, false, true],
  [false, true, true, true, true],
  [true, false, true, false, true, true, false],
  [true, false, true, true, true, true],
  [false, true, false, true, true, false],
  [true, true, true, false, true],
  [true, false, false, false, false, false],
  [false, true, false],
  [false, true, true, true, false, true, false, false],
  [false, true, false, false, true, false],
  [true, true, true, false, true, false],
  [true, false, true, false, false, true],
  [true, true, false, true, false, false],
  [false, true, false, true, false, false, true, false],
  [false, true, false, false, false, false],
  [false, true, false, true, false, false],
  [false, true, true, true, false, true, false],
  [false, false, true, true, false, false],
  [true, false, true, false, true, true, true],
  [true, true, false, false, true, false, true],
  [false, true, true, true, false],
  [false, true, false, true, false, false, true],
  [false, false, true, false, true, false, true],
  [true, false, true, false, false, false],
  [true, true, true, false, true, false, false],
  [false, true, true, false, false, false],
  [true, false, true, false, false, true, true],
  [true, true, true, false, true, false, true],
  [false, true, true],
  [true, false, true, false, false, true, false],
  [true, false, true],
  [false, false, true, false, true, false],
  [true, true, false, false, true],
  [true, true, false, false, false, false],
  [true, true, false, false, true, false, true, false],
  [true, false, true, false, true, true, true, false],
  [true, true, false],
  [true, false, true, true, true, true, false],
  [true, false, true, false, true, false, false]
]

def checkWordsToZeroAux : Nat → List (List Bool) → Bool
  | _, [] => true
  | x, w :: ws =>
    Nat.beq (applyWordNat permLeftA permLeftB w x) 0 &&
    checkWordsToZeroAux (Nat.add x 1) ws

def checkLeftTrans600 : Bool :=
  Nat.beq (listLenNat permLeftA 0) 120 &&
  Nat.beq (listLenNat permLeftB 0) 120 &&
  Nat.beq (listLenNat wordsToZero600 0) 120 &&
  checkLeftMulPerm (cell600Get 8) cell600List permLeftA &&
  checkLeftMulPerm (cell600Get 30) cell600List permLeftB &&
  checkWordsToZeroAux 0 wordsToZero600

def permStabCyc : List Nat := [0, 1, 6, 7, 2, 3, 4, 5, 8, 10, 12, 14, 9, 11, 13, 15, 16, 18, 20, 22, 17, 19, 21, 23, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 24, 25, 26, 27, 28, 29, 30, 31, 64, 65, 66, 67, 68, 69, 70, 71, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 72, 73, 74, 75, 76, 77, 78, 79, 112, 113, 114, 115, 116, 117, 118, 119, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111]
def permStabNeg1 : List Nat := [0, 1, 3, 2, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 20, 21, 22, 23, 16, 17, 18, 19, 25, 24, 27, 26, 29, 28, 31, 30, 34, 35, 32, 33, 38, 39, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 52, 53, 54, 55, 48, 49, 50, 51, 58, 59, 56, 57, 62, 63, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 76, 77, 78, 79, 72, 73, 74, 75, 81, 80, 83, 82, 85, 84, 87, 86, 88, 89, 90, 91, 92, 93, 94, 95, 100, 101, 102, 103, 96, 97, 98, 99, 105, 104, 107, 106, 109, 108, 111, 110, 114, 115, 112, 113, 118, 119, 116, 117]

def checkMapPerm (f : Q5Vec4 → Q5Vec4) : List Q5Vec4 → List Nat → Bool
  | [], [] => true
  | vx :: vRest, idx :: iRest =>
    Nat.blt idx 120 &&
    q5VecEq (cell600Get idx) (f vx) &&
    checkMapPerm f vRest iRest
  | _, _ => false

def checkStabGens600 : Bool :=
  Nat.beq (listLenNat permStabCyc 0) 120 &&
  Nat.beq (listLenNat permStabNeg1 0) 120 &&
  Nat.beq (applyPermNat permStabCyc 0) 0 &&
  Nat.beq (applyPermNat permStabNeg1 0) 0 &&
  checkMapPerm q5Cyc cell600List permStabCyc &&
  checkMapPerm q5Neg1 cell600List permStabNeg1

inductive CliqueCoverTree where
  | leaf (cliques : List (List Nat))
  | branch (v : Nat) (tIn tOut : CliqueCoverTree)

def allList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allList p xs

def anyList {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || anyList p xs

def filterList {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: filterList p xs else filterList p xs

def isClique600 : List Nat → Bool
  | [] => true
  | u :: us => allList (fun w => fastAdj600 u w) us && isClique600 us

def checkLeafCover (active : List Nat) (cap : Nat) (cliques : List (List Nat)) : Bool :=
  Nat.ble (listLenNat cliques 0) cap &&
  allList isClique600 cliques &&
  allList (fun u => anyList (fun c => natMemList u c) cliques) active

def checkCCTree (active : List Nat) : Nat → CliqueCoverTree → Bool
  | cap, .leaf cliques => checkLeafCover active cap cliques
  | 0, .branch _ _ _ => false
  | cap + 1, .branch v tIn tOut =>
    checkCCTree (filterList (fun u => !(Nat.beq u v) && !(fastAdj600 v u)) active) cap tIn &&
    checkCCTree (filterList (fun u => !(Nat.beq u v)) active) (Nat.add cap 1) tOut

def rangeFrom : Nat → Nat → List Nat
  | _, 0 => []
  | cur, n + 1 => cur :: rangeFrom (Nat.add cur 1) n

def activeAfter0 : List Nat :=
  filterList (fun u => !(Nat.beq u 0) && !(fastAdj600 0 u)) (rangeFrom 0 120)

def orb600_0 : List Nat := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119]
def orb600_1 : List Nat := [24, 25, 26, 27, 32, 33, 34, 35, 40, 41, 42, 43]
def orb600_2 : List Nat := [28, 29, 30, 31, 36, 37, 38, 39, 44, 45, 46, 47]

def orbWords600_0 : List (Nat × List Bool) := [
  (96, []),
  (97, [false, false, true, false]),
  (98, [false, true, false, false]),
  (99, [false, true, false, true, false]),
  (100, [true]),
  (101, [false, false, true, false, true]),
  (102, [false, true, false, false, true]),
  (103, [false, true, false, true, false, true]),
  (104, [false]),
  (105, [true, false]),
  (106, [false, false, true, false, false]),
  (107, [false, false, true, false, true, false]),
  (108, [false, true]),
  (109, [true, false, true]),
  (110, [false, false, true, false, false, true]),
  (111, [false, false, true, false, true, false, true]),
  (112, [false, false]),
  (113, [false, true, false]),
  (114, [true, false, false]),
  (115, [true, false, true, false]),
  (116, [false, false, true]),
  (117, [false, true, false, true]),
  (118, [true, false, false, true]),
  (119, [true, false, true, false, true])
]
def orbWords600_1 : List (Nat × List Bool) := [
  (24, []),
  (25, [true]),
  (26, [false, true, false, false]),
  (27, [false, true, false, false, true]),
  (32, [false, false]),
  (33, [false, false, true]),
  (34, [true, false, false]),
  (35, [true, false, false, true]),
  (40, [false]),
  (41, [false, true]),
  (42, [false, false, true, false, false]),
  (43, [false, false, true, false, false, true])
]
def orbWords600_2 : List (Nat × List Bool) := [
  (28, []),
  (29, [true]),
  (30, [false, true, false, false]),
  (31, [false, true, false, false, true]),
  (36, [false, false]),
  (37, [false, false, true]),
  (38, [true, false, false]),
  (39, [true, false, false, true]),
  (44, [false]),
  (45, [false, true]),
  (46, [false, false, true, false, false]),
  (47, [false, false, true, false, false, true])
]

def checkOrbWords (active : List Nat) (rep : Nat) :
    List Nat → List (Nat × List Bool) → Bool
  | [], [] => true
  | u :: us, (u', w) :: ws =>
    Nat.beq u u' &&
    Nat.beq (applyWordNat permStabCyc permStabNeg1 w u) rep &&
    allList (fun x => natMemList (applyWordNat permStabCyc permStabNeg1 w x) active) active &&
    checkOrbWords active rep us ws
  | _, _ => false

def activeAfterOrb0 : List Nat := filterList (fun x => !(natMemList x orb600_0)) activeAfter0
def activeAfterOrb1 : List Nat := filterList (fun x => !(natMemList x orb600_1)) activeAfterOrb0
def activeAfterOrb2 : List Nat := filterList (fun x => !(natMemList x orb600_2)) activeAfterOrb1

def activeOrb0Rep : List Nat :=
  filterList (fun x => !(Nat.beq x 96) && !(fastAdj600 96 x)) activeAfter0

end TruthMines.EuclideanRamseySimplices

end
