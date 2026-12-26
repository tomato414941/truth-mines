module

public import TruthMines.Results.ProjectiveChordalCompression.CubicalBoundary
import Mathlib.Tactic

/-! Summation over one-dimensional intervals and product grids, with the
two boundary hemispheres related by central reflection. The cubical identities
are evaluated on an arbitrary cochain (there is no orientability assumption). -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

/-- Sum over the edges starting at a,a+1,...,a+n−1, in characteristic two. -/
def run : ℕ → ℤ → (ℤ → Bit) → Bit
  | 0, _, _ => 0
  | n+1, a, f => run n a f + f (a+n)

theorem run_congr (n : ℕ) (a : ℤ) {f g : ℤ → Bit}
    (h : ∀ i, a ≤ i → i < a+n → f i = g i) : run n a f = run n a g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Nat.cast_succ] at *
    rw [ih (fun i hi hj => h i hi (by omega)), h _ (by omega) (by omega)]

theorem run_add (n : ℕ) (a : ℤ) (f g : ℤ → Bit) :
    run n a (fun i => f i + g i) = run n a f + run n a g := by
  induction n with
  | zero => simp [run]
  | succ n ih => simp only [run, ih]; abel

@[simp] theorem run_zero (n : ℕ) (a : ℤ) : run n a (fun _ => 0) = 0 := by
  induction n <;> simp [run, *]

theorem run_left (n : ℕ) (a : ℤ) (f : ℤ → Bit) :
    run (n+1) a f = f a + run n (a+1) f := by
  induction n generalizing a with
  | zero => simp [run]
  | succ n ih =>
    rw [run, ih]
    simp only [run, Nat.cast_succ]
    have h : a + (n+1:ℤ) = (a+1)+n := by omega
    rw [h]
    abel

theorem run_split (m n : ℕ) (a : ℤ) (f : ℤ → Bit) :
    run (m+n) a f = run m a f + run n (a+m) f := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    change run (m+n) a f + f (a + ((m+n:ℕ):ℤ)) =
      run m a f + (run n (a+m) f + f ((a+m)+n))
    rw [ih, Nat.cast_add, ← add_assoc a (m:ℤ) n, add_assoc]

theorem run_reflect (n : ℕ) (a : ℤ) (f : ℤ → Bit) :
    run n a (fun i => f (-i-1)) = run n (-a-n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih, run_left]
    simp only [Nat.cast_succ]
    have h₁ : -(a+n)-1=-a-(n+1:ℤ) := by omega
    have h₂ : -a-(n+1:ℤ)+1=-a-n := by omega
    rw [h₁,h₂,add_comm]

theorem run_telescopes (n : ℕ) (a : ℤ) (f : ℤ → Bit) :
    run n a (fun i => f i + f (i+1)) = f a + f (a+n) := by
  induction n with
  | zero => simp [run,ZModModule.add_self]
  | succ n ih =>
    simp only [run, ih, Nat.cast_succ]
    rw [← add_assoc a (n:ℤ) 1]
    calc
      _ = f a + (f (a+n) + f (a+n)) + f (a+n+1) := by abel
      _ = _ := by rw [ZModModule.add_self, add_zero]

/-- Integral of a cochain over the full d-dimensional grid box [−L,L]^d. -/
def grid (L : ℕ) : ℕ → BoxForm → Bit
  | 0, f => f []
  | d+1, f => run (L+L) (-(L:ℤ)) (fun i => grid L d (fun c => f (.edge i :: c)))

theorem grid_add (L d : ℕ) (f g : BoxForm) :
    grid L d (fun c => f c + g c) = grid L d f + grid L d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    simp only [grid,ih,run_add]

@[simp] theorem grid_zero (L d : ℕ) : grid L d (fun _ => 0) = 0 := by
  induction d <;> simp [grid, *]

theorem grid_neg (L d : ℕ) (f : BoxForm) :
    grid L d (fun c => f (c.map Axis.neg)) = grid L d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    simp only [grid, List.map_cons, Axis.neg]
    have h (i:ℤ) : grid L d (fun c => f (.edge (-i-1) :: c.map Axis.neg)) =
        grid L d (fun c => f (.edge (-i-1) :: c)) :=
      ih (fun c => f (.edge (-i-1) :: c))
    simp only [h]
    rw [run_reflect (L+L) (-(L:ℤ)) (fun i => grid L d (fun c => f (.edge i :: c)))]
    congr 1
    push_cast
    omega

private theorem boundary_add_fun (f g : BoxForm) :
    boundary (fun c => f c + g c) = fun c => boundary f c + boundary g c :=
  funext (boundary_add f g)

private theorem boundary_squared_fun (f : BoxForm) :
    boundary (boundary f) = fun _ => 0 := funext (boundary_boundary f)

/-- Positive boundary hemisphere: top cap plus positive half of side walls. -/
def hemi (L d : ℕ) (f : BoxForm) : Bit :=
  grid L d (fun c => f (.vertex L :: c)) +
  run L 0 (fun i => grid L d (boundary (fun c => f (.edge i :: c))))

theorem hemi_add (L d : ℕ) (f g : BoxForm) :
    hemi L d (fun t => f t + g t) = hemi L d f + hemi L d g := by
  simp only [hemi,boundary_add_fun,grid_add,run_add]
  abel

/-- The boundary of a hemisphere is precisely its equator at coordinate zero. -/
theorem hemi_boundary (L d : ℕ) (f : BoxForm) :
    hemi L d (boundary f) = grid L d (boundary (fun c => f (.vertex 0 :: c))) := by
  simp only [hemi, boundary_vertex, boundary_edge, boundary_add_fun, boundary_squared_fun,
    add_zero, grid_add]
  rw [run_telescopes L 0 (fun i => grid L d (boundary (fun c => f (.vertex i :: c))))]
  simp only [zero_add]
  calc
    _ = grid L d (boundary (fun c => f (.vertex 0 :: c))) +
        (grid L d (boundary (fun c => f (.vertex L :: c))) +
         grid L d (boundary (fun c => f (.vertex L :: c)))) := by abel
    _ = _ := by rw [ZModModule.add_self,add_zero]

private theorem neg_side (L d : ℕ) (f : BoxForm) :
    grid L d (boundary (fun c => f (c.map Axis.neg))) = grid L d (boundary f) := by
  have e : boundary (fun c => f (c.map Axis.neg)) = fun c => boundary f (c.map Axis.neg) :=
    funext (fun c => (boundary_neg f c).symm)
  rw [e, grid_neg]

/-- Both reflected halves of the cubical sphere are the boundary of the
whole box. The common equator has codimension one and is not counted twice. -/
theorem hemi_reflection (L d : ℕ) (f : BoxForm) :
    hemi L d f + hemi L d (fun c => f (c.map Axis.neg)) = grid L (d+1) (boundary f) := by
  let cap : ℤ → Bit := fun i => grid L d (fun c => f (.vertex i :: c))
  let wall : ℤ → Bit := fun i => grid L d (boundary (fun c => f (.edge i :: c)))
  have hn : hemi L d (fun c => f (c.map Axis.neg)) =
      cap (-(L:ℤ)) + run L (-(L:ℤ)) wall := by
    unfold hemi
    change grid L d (fun c => f (.vertex (-(L:ℤ)) :: c.map Axis.neg)) +
      run L 0 (fun i => grid L d (boundary (fun c => f (.edge (-i-1) :: c.map Axis.neg)))) = _
    rw [grid_neg L d (fun c => f (.vertex (-(L:ℤ)) :: c))]
    have e (i : ℤ) :
        grid L d (boundary (fun c => f (.edge (-i-1) :: c.map Axis.neg))) = wall (-i-1) :=
      neg_side L d (fun c => f (.edge (-i-1) :: c))
    simp only [e,run_reflect, neg_zero,zero_sub]
    rfl
  have hf : grid L (d+1) (boundary f) = (cap (-(L:ℤ)) + cap L) +
      (run L (-(L:ℤ)) wall + run L 0 wall) := by
    change run (L+L) (-(L:ℤ)) (fun i => grid L d (fun c => boundary f (.edge i :: c))) = _
    simp only [boundary_edge,grid_add]
    change run (L+L) (-(L:ℤ)) (fun i => cap i + cap (i+1) + wall i) = _
    rw [run_add,run_telescopes,run_split L L (-(L:ℤ)) wall]
    simp
  rw [hn,hf]
  change (cap L + run L 0 wall) + _ = _
  abel

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
