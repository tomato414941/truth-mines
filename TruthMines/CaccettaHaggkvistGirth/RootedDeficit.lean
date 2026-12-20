import TruthMines.CaccettaHaggkvistGirth.DigraphGirth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Fin.Basic

/-!
# The rooted four-cycle-free deficit problem

The target is stated, not assumed: no theorem in this file asserts the
universal inequality. Its equality construction and layer bookkeeping are
separate from the unfinished proof of the bound.
-/

set_option autoImplicit false

namespace TruthMines.CaccettaHaggkvistGirth
namespace Digraph

variable {V : Type*}

/-- Distinct vertices with no arc in either direction. -/
def nonAdjacentPair (D : Digraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x

/-- The whole vertex set contains no independent triple. -/
def noIndependentThree (D : Digraph V) : Prop :=
  ∀ x y z : V, D.nonAdjacentPair x y → D.nonAdjacentPair x z → ¬ D.nonAdjacentPair y z

/-- The independence-two case of the shortest-cycle bound: vertices at
positions 0, 2 and 4 in a shortest cycle of length greater than five would
be independent. This is the standard starting point for the packing argument. -/
theorem hasCycleAtMost_five_of_noIndependentThree {D : Digraph V} (hind : D.noIndependentThree)
    (hex : ∃ c, D.IsCycle c) : D.HasCycleAtMost 5 := by
  classical
  have hexn : ∃ n : ℕ, ∃ c, D.IsCycle c ∧ c.length = n := by
    obtain ⟨c, hc⟩ := hex
    exact ⟨c.length, c, hc, rfl⟩
  let N := Nat.find hexn
  obtain ⟨c, hc, hlen⟩ : ∃ c, D.IsCycle c ∧ c.length = N := Nat.find_spec hexn
  by_contra hno
  have hlong : 5 < N := Nat.lt_of_not_ge (fun h => hno ⟨c, hc, hlen.trans_le h⟩)
  have short {u : V} {l : List V} (hw : D.IsWalk u u l) (hne : l ≠ [])
      (hlt : l.length < N) : False := by
    obtain ⟨k, hk, hkl⟩ := exists_isCycle_le_of_closedWalk rfl hne hw
    have hmin : N ≤ k.length := Nat.find_min' hexn ⟨k, hk, rfl⟩
    omega
  rcases c with _ | ⟨u, c⟩
  · simp at hlen; omega
  rcases c with _ | ⟨v, c⟩
  · simp at hlen; omega
  rcases c with _ | ⟨w, c⟩
  · simp at hlen; omega
  rcases c with _ | ⟨x, c⟩
  · simp at hlen; omega
  rcases c with _ | ⟨y, t⟩
  · simp at hlen; omega
  simp only [List.length_cons] at hlen
  obtain ⟨hnd, huv, hvw, hwx, hxy, htail⟩ := hc
  have hndu := (List.nodup_cons.mp hnd).1
  have hndw := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1
  have huw : D.nonAdjacentPair u w := by
    refine ⟨fun h => hndu (by simp [h]), ?_, ?_⟩
    · intro h
      exact short (l := w :: x :: y :: (t ++ [u])) ⟨h, hwx, hxy, htail⟩ (by simp)
        (by simp; omega)
    · intro h
      exact short (l := [v, w, u]) ⟨huv, hvw, h, rfl⟩ (by simp) (by simp; omega)
  have huy : D.nonAdjacentPair u y := by
    refine ⟨fun h => hndu (by simp [h]), ?_, ?_⟩
    · intro h
      exact short (l := y :: (t ++ [u])) ⟨h, htail⟩ (by simp) (by simp; omega)
    · intro h
      exact short (l := [v, w, x, y, u]) ⟨huv, hvw, hwx, hxy, h, rfl⟩ (by simp)
        (by simp; omega)
  apply hind u w y huw huy
  refine ⟨fun h => hndw (by simp [h]), ?_, ?_⟩
  · intro h
    exact short (l := v :: w :: y :: (t ++ [u])) ⟨huv, hvw, h, htail⟩ (by simp)
      (by simp; omega)
  · intro h
    exact short (l := [x, y, w]) ⟨hwx, hxy, h, rfl⟩ (by simp) (by simp; omega)

/-- The underlying independence number is at most three. -/
def noIndependentFour (D : Digraph V) : Prop :=
  ∀ x y z t : V,
    D.nonAdjacentPair x y → D.nonAdjacentPair x z → D.nonAdjacentPair x t →
    D.nonAdjacentPair y z → D.nonAdjacentPair y t → ¬ D.nonAdjacentPair z t

/-- The specified vertex family contains no independent triple. -/
def noIndependentThreeOn (D : Digraph V) (P : V → Prop) : Prop :=
  ∀ x y z : V, P x → P y → P z →
    D.nonAdjacentPair x y → D.nonAdjacentPair x z → ¬ D.nonAdjacentPair y z

/-- The out-neighborhood of the specified root contains no independent triple. -/
def noIndependentThreeOut (D : Digraph V) (a : V) : Prop :=
  D.noIndependentThreeOn (D.Adj a)

private theorem no_four_return {D : Digraph V} (hfree : ¬ D.HasCycleAtMost 4)
    {u v w z : V} (huv : D.Adj u v) (hvw : D.Adj v w) (hwz : D.Adj w z) :
    ¬ D.Adj z u := by
  intro hzu
  have hw : D.IsWalk u u [v, w, z, u] := ⟨huv, hvw, hwz, hzu, rfl⟩
  obtain ⟨c, hc, hlen⟩ := exists_isCycle_le_of_closedWalk (n := 4) rfl (by simp) hw
  exact hfree ⟨c, hc, hlen⟩

/-- An induced pentagon has a neutral pair at every cyclic separation two:
the two forbidden directions close walks of lengths three and four. -/
private theorem neutral_skip_on_five {D : Digraph V} {u v c e t : V}
    (hfree : ¬ D.HasCycleAtMost 4) (huv : D.Adj u v) (hvc : D.Adj v c)
    (hce : D.Adj c e) (het : D.Adj e t) (htu : D.Adj t u) :
    D.nonAdjacentPair u c := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  exact ⟨fun h => h3.not_adj_symm huv (h.symm ▸ hvc), no_four_return hfree hce het htu,
    h3.not_triangle huv hvc⟩

private theorem nonAdjacentPair.flip {D : Digraph V} {u v : V} (h : D.nonAdjacentPair u v) :
    D.nonAdjacentPair v u := ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem forced_input_of_common_neutral {D : Digraph V} {P : V → Prop} {x i j : V}
    (hind : D.noIndependentThreeOn P) (hax : P x) (hai : P i) (haj : P j)
    (hxj : D.nonAdjacentPair x j) (hij : D.nonAdjacentPair i j)
    (hxi : x ≠ i) (hno : ¬ D.Adj x i) : D.Adj i x := by
  by_contra h
  exact hind x i j hax hai haj ⟨hxi, hno, h⟩ hxj hij

/-- The packet step used after the pentagon exchange. At a vertex x outside
the five anchors with sole cycle input f₀, the two following anchors are
forced outputs. Only the displayed fragment of the induced pentagon is used. -/
theorem two_outputs_of_single_pentagon_input {D : Digraph V} {a x : V} (f : Fin 5 → V)
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOut a)
    (hax : D.Adj a x) (hf : ∀ i, D.Adj a (f i)) (hsep : ∀ i, x ≠ f i)
    (hsole : ∀ i, i ≠ 0 → ¬ D.Adj (f i) x) (hux : D.Adj (f 0) x)
    (h34 : D.Adj (f 3) (f 4)) (h40 : D.Adj (f 4) (f 0))
    (h13 : D.nonAdjacentPair (f 1) (f 3)) (h24 : D.nonAdjacentPair (f 2) (f 4)) :
    D.Adj x (f 1) ∧ D.Adj x (f 2) := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have hx3 : D.nonAdjacentPair x (f 3) :=
    ⟨hsep 3, fun h => no_four_return hfree hux h h34 h40, hsole 3 (by decide)⟩
  have hx4 : D.nonAdjacentPair x (f 4) :=
    ⟨hsep 4, fun h => h3.not_triangle hux h h40, hsole 4 (by decide)⟩
  constructor
  · by_contra hx
    exact hind x (f 1) (f 3) hax (hf 1) (hf 3)
      ⟨hsep 1, hx, hsole 1 (by decide)⟩ hx3 h13
  · by_contra hx
    exact hind x (f 2) (f 4) hax (hf 2) (hf 4)
      ⟨hsep 2, hx, hsole 2 (by decide)⟩ hx4 h24

/-- Exchange step for the capped cycle-input potential. Write the old
pentagon as u → v → c → e → t → u and replace u by x. If x reaches a *new*
target y not reached by u, then two untouched anchors already reach y.
Consequently this target cannot increase the potential capped at two. -/
theorem two_old_inputs_for_exchange {D : Digraph V} {P : V → Prop} {u c e t x y : V}
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn P)
    (hau : P u) (hac : P c) (hae : P e) (hay : P y)
    (huc : D.nonAdjacentPair u c) (hue : D.nonAdjacentPair u e)
    (hce : D.Adj c e) (het : D.Adj e t) (htx : D.Adj t x)
    (hux : D.Adj u x) (hxy : D.Adj x y) (huy : ¬ D.Adj u y)
    (hxc : ¬ D.Adj x c) (hxe : ¬ D.Adj x e) : D.Adj c y ∧ D.Adj e y := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have huy' : D.nonAdjacentPair u y :=
    ⟨fun h => h3.not_adj_symm hux (h.symm ▸ hxy), huy, h3.not_triangle hux hxy⟩
  have hey : D.Adj e y := by
    by_contra he
    apply hind u e y hau hae hay hue huy'
    exact ⟨fun h => hxe (h.symm ▸ hxy), he, no_four_return hfree het htx hxy⟩
  refine ⟨?_, hey⟩
  by_contra hc
  apply hind u c y hau hac hay huc huy'
  exact ⟨fun h => hxc (h.symm ▸ hxy), hc, h3.not_triangle hce hey⟩

variable [Fintype V]

/-- The number of inputs a target receives from the five displayed vertices,
capped at two. Their order is the cyclic order, starting at the replaced vertex. -/
def cappedFiveInputs (D : Digraph V) [DecidableRel D.Adj] (u v c e t y : V) : ℕ :=
  min 2 ((if D.Adj u y then 1 else 0) + (if D.Adj v y then 1 else 0) +
    (if D.Adj c y then 1 else 0) + (if D.Adj e y then 1 else 0) +
    (if D.Adj t y then 1 else 0))

/-- Replacing u by x in the directed pentagon u,v,c,e,t strictly decreases
the total capped-input potential. The two old arcs t→u→v are replaced by
t→x→v, and u→x is the second old input responsible for the strict drop. -/
theorem pentagon_exchange_decreases_on {D : Digraph V} [DecidableRel D.Adj]
    (S : Finset V) {u v c e t x : V} (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ S))
    (hau : u ∈ S) (hac : c ∈ S) (hae : e ∈ S) (hax : x ∈ S)
    (huv : D.Adj u v) (hvc : D.Adj v c) (hce : D.Adj c e)
    (het : D.Adj e t) (htu : D.Adj t u) (htx : D.Adj t x)
    (hux : D.Adj u x) (hxv : D.Adj x v) :
    (∑ y ∈ S, D.cappedFiveInputs x v c e t y) <
    ∑ y ∈ S, D.cappedFiveInputs u v c e t y := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have huc : D.nonAdjacentPair u c :=
    ⟨fun h => h3.not_adj_symm huv (h.symm ▸ hvc), no_four_return hfree hce het htu,
      h3.not_triangle huv hvc⟩
  have hue : D.nonAdjacentPair u e :=
    ⟨fun h => h3.not_adj_symm htu (h.symm ▸ het), h3.not_triangle het htu,
      no_four_return hfree huv hvc hce⟩
  have hxc : ¬ D.Adj x c := no_four_return hfree hce het htx
  have hxe : ¬ D.Adj x e := h3.not_triangle het htx
  apply Finset.sum_lt_sum
  · intro y hy
    by_cases h₀ : D.Adj u y
    · by_cases h₁ : D.Adj x y
      · simp only [cappedFiveInputs, ite_eq_left h₀, ite_eq_left h₁, le_refl]
      · simp only [cappedFiveInputs, ite_eq_left h₀, ite_eq_right h₁]
        omega
    · by_cases h₁ : D.Adj x y
      · obtain ⟨hcy, hey⟩ := two_old_inputs_for_exchange hfree hind hau hac hae
          hy huc hue hce het htx hux h₁ h₀ hxc hxe
        simp only [cappedFiveInputs, ite_eq_right h₀, ite_eq_left h₁, ite_eq_left hcy, ite_eq_left hey]
        omega
      · simp only [cappedFiveInputs, ite_eq_right h₀, ite_eq_right h₁, le_refl]
  · refine ⟨x, hax, ?_⟩
    have hvx := h3.not_adj_symm hxv
    have hcx := h3.not_triangle hxv hvc
    have hex := no_four_return hfree hxv hvc hce
    simp [cappedFiveInputs, D.loopless, hux, htx, hvx, hcx, hex]

/-- The exchange inequality on the root's out-neighborhood. -/
theorem pentagon_exchange_decreases {D : Digraph V} [DecidableRel D.Adj]
    {a u v c e t x : V} (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOut a)
    (hau : D.Adj a u) (hac : D.Adj a c) (hae : D.Adj a e) (hax : D.Adj a x)
    (huv : D.Adj u v) (hvc : D.Adj v c) (hce : D.Adj c e)
    (het : D.Adj e t) (htu : D.Adj t u) (htx : D.Adj t x)
    (hux : D.Adj u x) (hxv : D.Adj x v) :
    (∑ y ∈ D.outNeighbors a, D.cappedFiveInputs x v c e t y) <
    ∑ y ∈ D.outNeighbors a, D.cappedFiveInputs u v c e t y := by
  have hS : D.noIndependentThreeOn (· ∈ D.outNeighbors a) := by
    simpa only [noIndependentThreeOn, noIndependentThreeOut, mem_outNeighbors] using hind
  exact pentagon_exchange_decreases_on (D.outNeighbors a) hfree hS
    (mem_outNeighbors.mpr hau) (mem_outNeighbors.mpr hac) (mem_outNeighbors.mpr hae)
    (mem_outNeighbors.mpr hax) huv hvc hce het htu htx hux hxv

/-- If a nonsender b reaches a sender z in one step, rotate the pentagon
so that z sends to its zeroth vertex. The old third and fourth vertices
must both reach z, giving a strict exchange. In particular this edge
cannot occur for a pentagon of minimum capped potential. -/
theorem nonsender_step_forces_exchange_on {D : Digraph V}
    (S : Finset V) {b z : V} (f : Fin 5 → V) (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThreeOn (· ∈ S)) (hab : b ∈ S) (haz : z ∈ S)
    (hf : ∀ i, f i ∈ S) (h01 : D.Adj (f 0) (f 1)) (h12 : D.Adj (f 1) (f 2))
    (h23 : D.Adj (f 2) (f 3)) (h34 : D.Adj (f 3) (f 4)) (h40 : D.Adj (f 4) (f 0))
    (hns : ∀ i, ¬ D.Adj b (f i)) (hbz : D.Adj b z) (hz0 : D.Adj z (f 0)) :
    D.Adj (f 3) z ∧ D.Adj (f 4) z := by
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have sepB (i j : Fin 5) (hij : D.Adj (f i) (f j)) : b ≠ f i := by
    intro h
    exact hns j (h.symm ▸ hij)
  have sepZ (i : Fin 5) : z ≠ f i := fun h => hns i (h ▸ hbz)
  have h20 := (neutral_skip_on_five hfree h01 h12 h23 h34 h40).flip
  have h30 := neutral_skip_on_five hfree h34 h40 h01 h12 h23
  have h41 := neutral_skip_on_five hfree h40 h01 h12 h23 h34
  have h31 := (neutral_skip_on_five hfree h12 h23 h34 h40 h01).flip
  have hb0 : D.nonAdjacentPair b (f 0) :=
    ⟨sepB 0 1 h01, hns 0, h3.not_triangle hbz hz0⟩
  have hb1 : D.nonAdjacentPair b (f 1) :=
    ⟨sepB 1 2 h12, hns 1, no_four_return hfree hbz hz0 h01⟩
  have h2b := forced_input_of_common_neutral hind hab (hf 2) (hf 0) hb0 h20 (sepB 2 3 h23) (hns 2)
  have h3b := forced_input_of_common_neutral hind hab (hf 3) (hf 0) hb0 h30 (sepB 3 4 h34) (hns 3)
  have h4b := forced_input_of_common_neutral hind hab (hf 4) (hf 1) hb1 h41 (sepB 4 0 h40) (hns 4)
  have hz1 : D.nonAdjacentPair z (f 1) :=
    ⟨sepZ 1, no_four_return hfree h12 h2b hbz, h3.not_triangle hz0 h01⟩
  have h3z := forced_input_of_common_neutral hind haz (hf 3) (hf 1) hz1 h31 (sepZ 3)
    (h3.not_triangle h3b hbz)
  have h4z := forced_input_of_common_neutral hind haz (hf 4) (hf 1) hz1 h41 (sepZ 4)
    (h3.not_triangle h4b hbz)
  exact ⟨h3z, h4z⟩

variable [DecidableEq V]

/-- Existence of a finite walk (the empty walk is permitted). -/
def walkReaches (D : Digraph V) (u v : V) : Prop := ∃ l, D.IsWalk u v l

/-- Every nonempty finite digraph has a nonempty forward-closed set of
vertices which all reach one another. Minimize the size of a reachability set. -/
theorem exists_terminal_reachable_set [Nonempty V] (D : Digraph V) :
    ∃ T : Finset V, T.Nonempty ∧ (∀ x ∈ T, ∀ y, D.Adj x y → y ∈ T) ∧
      ∀ x ∈ T, ∀ y ∈ T, D.walkReaches x y := by
  classical
  let R (x : V) : Finset V := Finset.univ.filter (D.walkReaches x)
  have hR (x y : V) : y ∈ R x ↔ D.walkReaches x y := by simp [R]
  have htran {x y z : V} (hxy : D.walkReaches x y) (hyz : D.walkReaches y z) :
      D.walkReaches x z := by
    obtain ⟨l, hl⟩ := hxy
    obtain ⟨k, hk⟩ := hyz
    exact ⟨_, hl.append hk⟩
  let w : V := Classical.choice ‹Nonempty V›
  have hex : ∃ n : ℕ, ∃ x, (R x).card = n := ⟨_, w, rfl⟩
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hmin (x : V) : (R u).card ≤ (R x).card := hu.trans_le (Nat.find_min' hex ⟨x, rfl⟩)
  refine ⟨R u, ⟨u, (hR u u).2 ⟨[], rfl⟩⟩, ?_, ?_⟩
  · intro x hx y hxy
    exact (hR u y).2 (htran ((hR u x).1 hx) ⟨[y], hxy, rfl⟩)
  · intro x hx y hy
    have hsub : R x ⊆ R u := fun z hz => (hR u z).2 (htran ((hR u x).1 hx) ((hR x z).1 hz))
    have heq : R x = R u := Finset.eq_of_subset_of_card_le hsub (hmin x)
    exact (hR x y).1 (heq.symm ▸ hy)

/-- A directed five-cycle in a specified vertex set. Distinctness of its
five anchors follows from the absence of closed walks of length at most four. -/
structure PentagonIn (D : Digraph V) (T : Finset V) where
  f : Fin 5 → V
  mem : ∀ i, f i ∈ T
  edge : ∀ i, D.Adj (f i) (f (i + 1))

private theorem five_indices (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

private def fiveValues (u v c e t : V) (i : Fin 5) : V :=
  match i.val with
  | 0 => u | 1 => v | 2 => c | 3 => e | _ => t

/-- A terminal set of a sinkless digraph of independence at most two and
girth at least five always contains a pentagon. -/
theorem nonempty_pentagonIn_of_closed {D : Digraph V} {T : Finset V} (hne : T.Nonempty)
    (hclose : ∀ x ∈ T, ∀ y, D.Adj x y → y ∈ T)
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThree)
    (hout : ∀ x, ∃ y, D.Adj x y) : Nonempty (D.PentagonIn T) := by
  classical
  let H := D.induce (· ∈ T)
  obtain ⟨u₀, hu₀⟩ := hne
  letI : Nonempty {u // u ∈ T} := ⟨⟨u₀, hu₀⟩⟩
  have hpos (x : {u // u ∈ T}) : 0 < H.outDegree x := by
    obtain ⟨y, hxy⟩ := hout x.val
    exact Finset.card_pos.mpr ⟨⟨y, hclose _ x.property _ hxy⟩, mem_outNeighbors.mpr hxy⟩
  have hHind : H.noIndependentThree := by
    have lift {x y : {u // u ∈ T}} (h : H.nonAdjacentPair x y) : D.nonAdjacentPair x.val y.val :=
      ⟨fun he => h.1 (Subtype.ext he), h.2⟩
    intro x y z hxy hxz hyz
    exact hind _ _ _ (lift hxy) (lift hxz) (lift hyz)
  obtain ⟨c, hc, _⟩ := exists_isCycle_of_forall_outDegree_pos H hpos
  obtain ⟨l, hl, hle⟩ := hasCycleAtMost_five_of_noIndependentThree hHind ⟨c, hc⟩
  have hlen : l.length = 5 := by
    by_contra h
    exact hfree (hasCycleAtMost_of_induce (P := (· ∈ T)) ⟨l, hl, by omega⟩)
  rcases l with _ | ⟨u, l⟩
  · simp at hlen
  rcases l with _ | ⟨v, l⟩
  · simp at hlen
  rcases l with _ | ⟨c, l⟩
  · simp at hlen
  rcases l with _ | ⟨e, l⟩
  · simp at hlen
  rcases l with _ | ⟨t, l⟩
  · simp at hlen
  rcases l with _ | ⟨b, l⟩
  · refine ⟨⟨fiveValues u.val v.val c.val e.val t.val, ?_, ?_⟩⟩
    · intro i
      rcases five_indices i with rfl | rfl | rfl | rfl | rfl
      exacts [u.property, v.property, c.property, e.property, t.property]
    · intro i
      rcases five_indices i with rfl | rfl | rfl | rfl | rfl
      exacts [hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1]
  · simp at hlen

namespace PentagonIn

variable {D : Digraph V} {T : Finset V}

/-- Cyclic rotation does not change the pentagon. -/
def rotate (F : D.PentagonIn T) (k : Fin 5) : D.PentagonIn T where
  f i := F.f (k + i)
  mem i := F.mem _
  edge i := by simpa only [add_assoc] using F.edge (k + i)

/-- Count the five (uncapped) inputs received by a target. -/
def inputs [DecidableRel D.Adj] (F : D.PentagonIn T) (y : V) : ℕ :=
  (if D.Adj (F.f 0) y then 1 else 0) + (if D.Adj (F.f 1) y then 1 else 0) +
    (if D.Adj (F.f 2) y then 1 else 0) + (if D.Adj (F.f 3) y then 1 else 0) +
    (if D.Adj (F.f 4) y then 1 else 0)

/-- The capped exchange potential, summed on the indicated set. -/
def potential [DecidableRel D.Adj] (F : D.PentagonIn T) (S : Finset V) : ℕ :=
  ∑ y ∈ S, min 2 (F.inputs y)

@[simp] theorem inputs_rotate [DecidableRel D.Adj] (F : D.PentagonIn T) (k : Fin 5) (y : V) :
    (F.rotate k).inputs y = F.inputs y := by
  let e (i : Fin 5) : ℕ := if D.Adj (F.f i) y then 1 else 0
  rcases five_indices k with rfl | rfl | rfl | rfl | rfl
  · rfl
  · change e 1 + e 2 + e 3 + e 4 + e 0 = e 0 + e 1 + e 2 + e 3 + e 4
    omega
  · change e 2 + e 3 + e 4 + e 0 + e 1 = e 0 + e 1 + e 2 + e 3 + e 4
    omega
  · change e 3 + e 4 + e 0 + e 1 + e 2 = e 0 + e 1 + e 2 + e 3 + e 4
    omega
  · change e 4 + e 0 + e 1 + e 2 + e 3 = e 0 + e 1 + e 2 + e 3 + e 4
    omega

@[simp] theorem potential_rotate [DecidableRel D.Adj] (F : D.PentagonIn T) (k : Fin 5)
    (S : Finset V) : (F.rotate k).potential S = F.potential S := by simp [potential]

/-- A minimum is taken among all pentagons in the same terminal set. -/
def minimizes [DecidableRel D.Adj] (F : D.PentagonIn T) : Prop :=
  ∀ K : D.PentagonIn T, F.potential T ≤ K.potential T

private theorem exists_minimizer [DecidableRel D.Adj] (h : Nonempty (D.PentagonIn T)) :
    ∃ F : D.PentagonIn T, F.minimizes := by
  classical
  obtain ⟨G⟩ := h
  have hex : ∃ n : ℕ, ∃ F : D.PentagonIn T, F.potential T = n := ⟨_, G, rfl⟩
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  exact ⟨F, fun K => hF.trans_le (Nat.find_min' hex ⟨K, rfl⟩)⟩

private theorem minimizes_rotate [DecidableRel D.Adj] {F : D.PentagonIn T}
    (h : F.minimizes) (k : Fin 5) : (F.rotate k).minimizes := by
  intro K
  simpa only [potential_rotate] using h K

private theorem no_double_inputs_at_sender [DecidableRel D.Adj] {F : D.PentagonIn T}
    (hmin : F.minimizes) (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ T))
    {z : V} (hz : z ∈ T) (hz0 : D.Adj z (F.f 0)) :
    ¬ (D.Adj (F.f 3) z ∧ D.Adj (F.f 4) z) := by
  rintro ⟨h3z, h4z⟩
  let K : D.PentagonIn T := {
    f := fiveValues z (F.f 0) (F.f 1) (F.f 2) (F.f 3)
    mem := by
      intro i
      rcases five_indices i with rfl | rfl | rfl | rfl | rfl
      exacts [hz, F.mem 0, F.mem 1, F.mem 2, F.mem 3]
    edge := by
      intro i
      rcases five_indices i with rfl | rfl | rfl | rfl | rfl
      exacts [hz0, F.edge 0, F.edge 1, F.edge 2, h3z] }
  have less : K.potential T < (F.rotate 4).potential T :=
    pentagon_exchange_decreases_on T hfree hind (F.mem 4) (F.mem 1) (F.mem 2) hz
      (F.edge 4) (F.edge 0) (F.edge 1) (F.edge 2) (F.edge 3) h3z h4z hz0
  rw [potential_rotate] at less
  exact (Nat.not_lt_of_ge (hmin K)) less

/-- A sender has an outgoing arc to some anchor. -/
def sends (F : D.PentagonIn T) (x : V) : Prop := ∃ i, D.Adj x (F.f i)

private theorem sends_of_step [DecidableRel D.Adj] {F : D.PentagonIn T}
    (hmin : F.minimizes) (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ T))
    {b z : V} (hb : b ∈ T) (hz : z ∈ T) (hbz : D.Adj b z) (hs : F.sends z) : F.sends b := by
  by_contra hns
  obtain ⟨k, hk⟩ := hs
  let G := F.rotate k
  have h0 : D.Adj z (G.f 0) := by simpa [G, rotate] using hk
  have hnot (i : Fin 5) : ¬ D.Adj b (G.f i) := fun hi => hns ⟨k + i, hi⟩
  have forced := nonsender_step_forces_exchange_on T G.f hfree hind hb hz G.mem
    (G.edge 0) (G.edge 1) (G.edge 2) (G.edge 3) (G.edge 4) hnot hbz h0
  exact no_double_inputs_at_sender (minimizes_rotate hmin k) hfree hind hz h0 forced

private theorem inputs_le_one_of_sends [DecidableRel D.Adj] {F : D.PentagonIn T}
    (hmin : F.minimizes) (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ T))
    {x : V} (hx : x ∈ T) (hs : F.sends x) : F.inputs x ≤ 1 := by
  obtain ⟨k, hk⟩ := hs
  let G := F.rotate k
  have h0 : D.Adj x (G.f 0) := by simpa [G, rotate] using hk
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have hnot0 : ¬ D.Adj (G.f 0) x := h3.not_adj_symm h0
  have hnot1 : ¬ D.Adj (G.f 1) x := h3.not_triangle h0 (G.edge 0)
  have hnot2 : ¬ D.Adj (G.f 2) x := no_four_return hfree h0 (G.edge 0) (G.edge 1)
  have hn := no_double_inputs_at_sender (minimizes_rotate hmin k) hfree hind hx h0
  have hu : G.inputs x ≤ 1 := by
    by_cases h3x : D.Adj (G.f 3) x
    · have h4x : ¬ D.Adj (G.f 4) x := fun h => hn ⟨h3x, h⟩
      simp [inputs, hnot0, hnot1, hnot2, h3x, h4x]
    · by_cases h4x : D.Adj (G.f 4) x <;> simp [inputs, hnot0, hnot1, hnot2, h3x, h4x]
  simpa only [G, inputs_rotate] using hu

/-- The numerical input condition implies literal pairwise disjointness of
the five full out-neighborhoods, not merely separate incidences inside T. -/
theorem disjoint_outRows [DecidableRel D.Adj] (F : D.PentagonIn T)
    (hp : ∀ y, F.inputs y ≤ 1) {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (D.outNeighbors (F.f i)) (D.outNeighbors (F.f j)) := by
  rw [Finset.disjoint_left]
  intro y hiy hjy
  have hi := mem_outNeighbors.mp hiy
  have hj := mem_outNeighbors.mp hjy
  have hn := hp y
  rcases five_indices i with rfl | rfl | rfl | rfl | rfl <;>
    rcases five_indices j with rfl | rfl | rfl | rfl | rfl <;>
    first | exact hij rfl | (simp [inputs, hi, hj] at hn <;> omega)

end PentagonIn

/-- **Five-cycle packing.** In every nonempty finite sinkless digraph with
independence number at most two and no cycle of length at most four, there is
a directed five-cycle whose five out-neighborhoods are pairwise disjoint:
every vertex of the entire digraph receives at most one input from its anchors. -/
theorem exists_packed_pentagon [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThree)
    (hout : ∀ x, ∃ y, D.Adj x y) :
    ∃ (T : Finset V) (F : D.PentagonIn T), ∀ y, F.inputs y ≤ 1 := by
  classical
  obtain ⟨T, hT, hclose, hreach⟩ := exists_terminal_reachable_set D
  have hindT : D.noIndependentThreeOn (· ∈ T) := fun x y z _ _ _ => hind x y z
  obtain ⟨F, hmin⟩ := PentagonIn.exists_minimizer (nonempty_pentagonIn_of_closed hT hclose hfree hind hout)
  refine ⟨T, F, ?_⟩
  intro y
  by_cases hy : y ∈ T
  · have back {l : List V} {x : V} (hx : x ∈ T) (hw : D.IsWalk x (F.f 0) l) : F.sends x := by
      induction l generalizing x with
      | nil =>
        change x = F.f 0 at hw
        subst x
        exact ⟨1, F.edge 0⟩
      | cons z l ih =>
        exact PentagonIn.sends_of_step hmin hfree hindT hx (hclose _ hx _ hw.1) hw.1
          (ih (hclose _ hx _ hw.1) hw.2)
    obtain ⟨l, hl⟩ := hreach y hy (F.f 0) (F.mem 0)
    exact PentagonIn.inputs_le_one_of_sends hmin hfree hindT hy (back hy hl)
  · have hno (i : Fin 5) : ¬ D.Adj (F.f i) y := fun hi => hy (hclose _ (F.mem i) _ hi)
    simp [PentagonIn.inputs, hno]

/-- Explicit simple-cycle and disjoint-row formulation of the packing theorem. -/
theorem exists_disjoint_five_cycle [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThree)
    (hout : ∀ x, ∃ y, D.Adj x y) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ i, D.Adj (f i) (f (i + 1))) ∧
      ∀ i j, i ≠ j → Disjoint (D.outNeighbors (f i)) (D.outNeighbors (f j)) := by
  obtain ⟨T, F, hp⟩ := exists_packed_pentagon D hfree hind hout
  refine ⟨F.f, ?_, F.edge, fun _ _ hij => F.disjoint_outRows hp hij⟩
  intro i j he
  by_contra hij
  have hi := mem_outNeighbors.mpr (F.edge i)
  have hj : F.f (i + 1) ∈ D.outNeighbors (F.f j) := by rw [← he]; exact hi
  exact Finset.disjoint_left.mp (F.disjoint_outRows hp hij) hi hj

/-- Restrict packing to any specified induced subdigraph. Rows are returned
as intersections in the original vertex type, so the result can be applied
at more than one layer without transporting vertex weights across subtypes. -/
theorem exists_disjoint_five_cycle_on (D : Digraph V) [DecidableRel D.Adj] (S : Finset V)
    (hne : S.Nonempty) (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOn (· ∈ S))
    (hout : ∀ x ∈ S, ∃ y ∈ S, D.Adj x y) :
    ∃ f : Fin 5 → V, (∀ i, f i ∈ S) ∧ Function.Injective f ∧
      (∀ i, D.Adj (f i) (f (i + 1))) ∧
      ∀ i j, i ≠ j → Disjoint (D.outNeighbors (f i) ∩ S) (D.outNeighbors (f j) ∩ S) := by
  classical
  let H := D.induce (· ∈ S)
  obtain ⟨u, hu⟩ := hne
  letI : Nonempty {v // v ∈ S} := ⟨⟨u, hu⟩⟩
  have hi : H.noIndependentThree := by
    have lift {x y : {v // v ∈ S}} (h : H.nonAdjacentPair x y) : D.nonAdjacentPair x.val y.val :=
      ⟨fun he => h.1 (Subtype.ext he), h.2⟩
    intro x y z hxy hxz hyz
    exact hind _ _ _ x.property y.property z.property (lift hxy) (lift hxz) (lift hyz)
  have ho (x : {v // v ∈ S}) : ∃ y, H.Adj x y := by
    obtain ⟨y, hy, hxy⟩ := hout x.val x.property
    exact ⟨⟨y, hy⟩, hxy⟩
  have hH : ¬ H.HasCycleAtMost 4 := fun h => hfree (hasCycleAtMost_of_induce h)
  obtain ⟨f, hf, he, hd⟩ := exists_disjoint_five_cycle H hH hi ho
  refine ⟨fun i => (f i).val, fun i => (f i).property, Subtype.val_injective.comp hf, he, ?_⟩
  intro i j hij
  rw [Finset.disjoint_left]
  intro y hyi hyj
  obtain ⟨hiy, hy⟩ := Finset.mem_inter.mp hyi
  let y' : {v // v ∈ S} := ⟨y, hy⟩
  have haiD : D.Adj (f i).val y := mem_outNeighbors.mp hiy
  have hajD : D.Adj (f j).val y := mem_outNeighbors.mp (Finset.mem_inter.mp hyj).1
  have hai : y' ∈ H.outNeighbors (f i) := mem_outNeighbors.mpr haiD
  have haj : y' ∈ H.outNeighbors (f j) := mem_outNeighbors.mpr hajD
  exact Finset.disjoint_left.mp (hd i j hij) hai haj

/-- Vertices at directed distance exactly two from the root. -/
def strictSecondOut (D : Digraph V) [DecidableRel D.Adj] (a : V) : Finset V :=
  ((D.outNeighbors a).biUnion D.outNeighbors) \ insert a (D.outNeighbors a)

@[simp] theorem mem_strictSecondOut {D : Digraph V} [DecidableRel D.Adj] {a z : V} :
    z ∈ D.strictSecondOut a ↔ (∃ u, D.Adj a u ∧ D.Adj u z) ∧ z ≠ a ∧ ¬ D.Adj a z := by
  simp [strictSecondOut, not_or]

/-- Natural multiplicity of a finite set of vertices. Taking every weight to
be one recovers ordinary vertex counts. -/
def mass (w : V → ℕ) (s : Finset V) : ℕ := ∑ v ∈ s, w v

/-- **Sharp weighted order bound at independence two.** If no directed cycle
of length at most four exists and each out-row has weight at least d, the
total weight is at least 5d. Unit weights give the vertex-order bound.
Uniform weight on the directed pentagon shows the factor five is sharp. -/
theorem five_mul_min_row_mass_le [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThree) (w : V → ℕ) {d : ℕ}
    (hmin : ∀ x, d ≤ mass w (D.outNeighbors x)) : 5 * d ≤ mass w Finset.univ := by
  classical
  by_cases hd : d = 0
  · simp [hd]
  have hout (x : V) : ∃ y, D.Adj x y := by
    by_contra h
    have he : D.outNeighbors x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun y hy => h ⟨y, mem_outNeighbors.mp hy⟩)
    have hw := hmin x
    simp [mass, he] at hw
    exact hd hw
  obtain ⟨T, F, hp⟩ := exists_packed_pentagon D hfree hind hout
  let rows (i : Fin 5) := D.outNeighbors (F.f i)
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5))) rows :=
    fun _ _ _ _ hij => F.disjoint_outRows hp hij
  calc
    5 * d = ∑ _i : Fin 5, d := by simp
    _ ≤ ∑ i : Fin 5, mass w (rows i) := Finset.sum_le_sum (fun i _ => hmin (F.f i))
    _ = mass w (Finset.univ.biUnion rows) := (Finset.sum_biUnion (f := w) hpair).symm
    _ ≤ mass w Finset.univ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- A neighbor's out-neighborhood splits between the first two strict layers
when the root edge does not lie in a digon. -/
theorem outNeighbors_subset_two_layers {D : Digraph V} [DecidableRel D.Adj] {a x : V}
    (hax : D.Adj a x) (hxa : ¬ D.Adj x a) :
    D.outNeighbors x ⊆ D.outNeighbors a ∪ D.strictSecondOut a := by
  intro y hy
  have hxy : D.Adj x y := mem_outNeighbors.mp hy
  by_cases hay : D.Adj a y
  · exact Finset.mem_union_left _ (mem_outNeighbors.mpr hay)
  · have hya : y ≠ a := fun h => hxa (h ▸ hxy)
    exact Finset.mem_union_right _ (mem_strictSecondOut.mpr ⟨⟨x, hax, hxy⟩, hya, hay⟩)

/-- A deficit in the strict second layer forces the same amount of first-layer
output at *every* first-layer vertex. No independence restriction is needed. -/
theorem deficit_le_internal_mass {D : Digraph V} [DecidableRel D.Adj]
    (w : V → ℕ) {a x : V} {d s : ℕ} (hax : D.Adj a x) (hxa : ¬ D.Adj x a)
    (hmin : d ≤ mass w (D.outNeighbors x)) (hdef : mass w (D.strictSecondOut a) + s ≤ d) :
    s ≤ mass w (D.outNeighbors x ∩ D.outNeighbors a) := by
  let T := D.outNeighbors x ∩ D.outNeighbors a
  let A := D.strictSecondOut a
  have hsub : D.outNeighbors x ⊆ T ∪ A := by
    intro y hy
    rcases Finset.mem_union.mp (outNeighbors_subset_two_layers hax hxa hy) with hy' | hy'
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hy'⟩)
    · exact Finset.mem_union_right _ hy'
  have hmono : mass w (D.outNeighbors x) ≤ mass w (T ∪ A) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hdis : Disjoint T A := by
    rw [Finset.disjoint_left]
    intro y hy hya
    exact (mem_strictSecondOut.mp hya).2.2 (mem_outNeighbors.mp (Finset.mem_inter.mp hy).2)
  have hsplit : mass w (T ∪ A) = mass w T + mass w A := Finset.sum_union hdis
  change mass w A + s ≤ d at hdef
  change s ≤ mass w T
  omega

/-- Pairwise disjoint first-layer portions of any family of out-rows
collect the deficit independently. The clean five-cycle in the proof plan
specializes this to five times the deficit. -/
theorem packet_count_mul_deficit_le {ι : Type*} [Fintype ι] {D : Digraph V}
    [DecidableRel D.Adj] (w : V → ℕ) {a : V} {d s : ℕ} (x : ι → V)
    (ha : ∀ i, D.Adj a (x i)) (hna : ∀ i, ¬ D.Adj (x i) a)
    (hmin : ∀ i, d ≤ mass w (D.outNeighbors (x i)))
    (hdef : mass w (D.strictSecondOut a) + s ≤ d)
    (hd : ∀ i j, i ≠ j → Disjoint (D.outNeighbors (x i) ∩ D.outNeighbors a)
      (D.outNeighbors (x j) ∩ D.outNeighbors a)) :
    Fintype.card ι * s ≤ mass w (D.outNeighbors a) := by
  let rows := fun i => D.outNeighbors (x i) ∩ D.outNeighbors a
  have hlow (i : ι) : s ≤ mass w (rows i) :=
    deficit_le_internal_mass w (ha i) (hna i) (hmin i) hdef
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) rows :=
    fun i _ j _ hij => hd i j hij
  have hsub : Finset.univ.biUnion rows ⊆ D.outNeighbors a := by
    intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_inter.mp hi).2
  calc
    Fintype.card ι * s = ∑ _i : ι, s := by simp
    _ ≤ ∑ i : ι, mass w (rows i) := Finset.sum_le_sum (fun i _ => hlow i)
    _ = mass w (Finset.univ.biUnion rows) := (Finset.sum_biUnion (f := w) hpair).symm
    _ ≤ mass w (D.outNeighbors a) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- At any prescribed root with independence-two out-neighborhood,
the first-layer weight q absorbs five times a strict-second-layer deficit
relative to the global minimum outgoing weight. No global independence
restriction or minimum-root assumption is needed. -/
theorem five_mul_deficit_le_outweight {D : Digraph V} [DecidableRel D.Adj]
    (w : V → ℕ) {a : V} {d s : ℕ} (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThreeOut a) (hmin : ∀ v, d ≤ mass w (D.outNeighbors v))
    (hdef : mass w (D.strictSecondOut a) + s ≤ d) :
    5 * s ≤ mass w (D.outNeighbors a) := by
  classical
  by_cases hs : s = 0
  · simp [hs]
  have h3 : D.Is3Free := fun h => hfree (h.mono (by decide))
  have hne : (D.outNeighbors a).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hw := hmin a
    simp [mass, he] at hw
    omega
  have hindS : D.noIndependentThreeOn (· ∈ D.outNeighbors a) := by
    simpa only [noIndependentThreeOn, noIndependentThreeOut, mem_outNeighbors] using hind
  have hout (x : V) (hx : x ∈ D.outNeighbors a) : ∃ y ∈ D.outNeighbors a, D.Adj x y := by
    by_contra h
    have he : D.outNeighbors x ∩ D.outNeighbors a = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (by
        intro y hy
        obtain ⟨hxy, hay⟩ := Finset.mem_inter.mp hy
        exact h ⟨y, hay, mem_outNeighbors.mp hxy⟩)
    have ha := mem_outNeighbors.mp hx
    have hi := deficit_le_internal_mass w ha (h3.not_adj_symm ha) (hmin x) hdef
    simp [mass, he] at hi
    exact hs hi
  obtain ⟨f, hf, _, _, hd⟩ := exists_disjoint_five_cycle_on D (D.outNeighbors a) hne hfree hindS hout
  have ha (i : Fin 5) := mem_outNeighbors.mp (hf i)
  have h := packet_count_mul_deficit_le w f ha
    (fun i => h3.not_adj_symm (ha i)) (fun i => hmin (f i)) hdef hd
  simpa only [Fintype.card_fin] using h

/-- **Sharp two-layer inequality.** If the first layer at a prescribed root
has mass q and its strict second layer has mass A, then q+5A≥5d. At a
minimum root q=d this reads A≥4d/5. -/
theorem prescribed_root_two_layer_mass {D : Digraph V} [DecidableRel D.Adj]
    (w : V → ℕ) {a : V} {d : ℕ} (hfree : ¬ D.HasCycleAtMost 4)
    (hind : D.noIndependentThreeOut a) (hmin : ∀ v, d ≤ mass w (D.outNeighbors v)) :
    5 * d ≤ mass w (D.outNeighbors a) + 5 * mass w (D.strictSecondOut a) := by
  by_cases hlow : mass w (D.strictSecondOut a) < d
  · have h := five_mul_deficit_le_outweight w (s := d - mass w (D.strictSecondOut a))
      hfree hind hmin (by omega)
    omega
  · omega

end Digraph

/-- **Unproved draft target.** A four-cycle-free digraph of independence number
at most three, with a minimum-outweight root of local independence number at
most two and a positive strict-second-layer deficit s, has total weight at
least 4d + (16/5)s. Natural weights include the unweighted case. -/
def RootedFourCycleDeficitBound : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (w : V → ℕ) (a : V) (d s : ℕ),
    (∀ v, 0 < w v) → ¬ D.HasCycleAtMost 4 → D.noIndependentFour →
    D.noIndependentThreeOut a →
    (∀ v, d ≤ Digraph.mass w (D.outNeighbors v)) →
    Digraph.mass w (D.outNeighbors a) = d →
    Digraph.mass w (D.strictSecondOut a) + s = d → 0 < s →
    20 * d + 16 * s ≤ 5 * Digraph.mass w Finset.univ

end TruthMines.CaccettaHaggkvistGirth
