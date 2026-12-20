import TruthMines.CaccettaHaggkvistGirth.DigraphGirth
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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

/-- The underlying independence number is at most three. -/
def noIndependentFour (D : Digraph V) : Prop :=
  ∀ x y z t : V,
    D.nonAdjacentPair x y → D.nonAdjacentPair x z → D.nonAdjacentPair x t →
    D.nonAdjacentPair y z → D.nonAdjacentPair y t → ¬ D.nonAdjacentPair z t

/-- The out-neighborhood of the specified root contains no independent triple. -/
def noIndependentThreeOut (D : Digraph V) (a : V) : Prop :=
  ∀ x y z : V, D.Adj a x → D.Adj a y → D.Adj a z →
    D.nonAdjacentPair x y → D.nonAdjacentPair x z → ¬ D.nonAdjacentPair y z

private theorem no_four_return {D : Digraph V} (hfree : ¬ D.HasCycleAtMost 4)
    {u v w z : V} (huv : D.Adj u v) (hvw : D.Adj v w) (hwz : D.Adj w z) :
    ¬ D.Adj z u := by
  intro hzu
  have hw : D.IsWalk u u [v, w, z, u] := ⟨huv, hvw, hwz, hzu, rfl⟩
  obtain ⟨c, hc, hlen⟩ := exists_isCycle_le_of_closedWalk (n := 4) rfl (by simp) hw
  exact hfree ⟨c, hc, hlen⟩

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
theorem two_old_inputs_for_exchange {D : Digraph V} {a u c e t x y : V}
    (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOut a)
    (hau : D.Adj a u) (hac : D.Adj a c) (hae : D.Adj a e) (hay : D.Adj a y)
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
theorem pentagon_exchange_decreases {D : Digraph V} [DecidableRel D.Adj]
    {a u v c e t x : V} (hfree : ¬ D.HasCycleAtMost 4) (hind : D.noIndependentThreeOut a)
    (hau : D.Adj a u) (hac : D.Adj a c) (hae : D.Adj a e) (hax : D.Adj a x)
    (huv : D.Adj u v) (hvc : D.Adj v c) (hce : D.Adj c e)
    (het : D.Adj e t) (htu : D.Adj t u) (htx : D.Adj t x)
    (hux : D.Adj u x) (hxv : D.Adj x v) :
    (∑ y ∈ D.outNeighbors a, D.cappedFiveInputs x v c e t y) <
    ∑ y ∈ D.outNeighbors a, D.cappedFiveInputs u v c e t y := by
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
          (mem_outNeighbors.mp hy) huc hue hce het htx hux h₁ h₀ hxc hxe
        simp only [cappedFiveInputs, ite_eq_right h₀, ite_eq_left h₁, ite_eq_left hcy, ite_eq_left hey]
        omega
      · simp only [cappedFiveInputs, ite_eq_right h₀, ite_eq_right h₁, le_refl]
  · refine ⟨x, mem_outNeighbors.mpr hax, ?_⟩
    have hvx := h3.not_adj_symm hxv
    have hcx := h3.not_triangle hxv hvc
    have hex := no_four_return hfree hxv hvc hce
    simp [cappedFiveInputs, D.loopless, hux, htx, hvx, hcx, hex]


variable [DecidableEq V]

/-- Vertices at directed distance exactly two from the root. -/
def strictSecondOut (D : Digraph V) [DecidableRel D.Adj] (a : V) : Finset V :=
  ((D.outNeighbors a).biUnion D.outNeighbors) \ insert a (D.outNeighbors a)

@[simp] theorem mem_strictSecondOut {D : Digraph V} [DecidableRel D.Adj] {a z : V} :
    z ∈ D.strictSecondOut a ↔ (∃ u, D.Adj a u ∧ D.Adj u z) ∧ z ≠ a ∧ ¬ D.Adj a z := by
  simp [strictSecondOut, not_or]

/-- Natural multiplicity of a finite set of vertices. Taking every weight to
be one recovers ordinary vertex counts. -/
def mass (w : V → ℕ) (s : Finset V) : ℕ := ∑ v ∈ s, w v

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
