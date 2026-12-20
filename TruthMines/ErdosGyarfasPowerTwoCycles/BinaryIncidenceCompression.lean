import TruthMines.ErdosGyarfasPowerTwoCycles.BinaryBoundaryLabels
import TruthMines.ErdosGyarfasPowerTwoCycles.PairingCompression

/-! Binary incidence responses produce the small pairing graphs. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open scoped BigOperators

/-- The row-by-column binary matrix given by a finite set of neighbours at
every row. Its value counts the selected neighbours modulo two. -/
def incidenceRows {A B : Type*} (N : B → Finset A) :
    (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2) where
  toFun s y := ∑ x ∈ N y, s x
  map_add' s t := by ext y; simp [Finset.sum_add_distrib]
  map_smul' r t := by ext y; simp [Finset.mul_sum]

/-- The number of rows incident with a potential branch vertex. -/
def incidenceValence {A B : Type*} [Fintype B] [DecidableEq A]
    (N : B → Finset A) (x : A) : ℕ :=
  (Finset.univ.filter fun y => x ∈ N y).card

private theorem bit_eq_indicator (x : ZMod 2) : x = if x = 1 then 1 else 0 := by
  have h : ∀ x : ZMod 2, x = if x = 1 then 1 else 0 := by decide
  exact h x

/-- For a nonempty support smaller than half the order of the ambient minimum
counterexample (either directly or by counting selected incidences), a binary
incidence map cannot have a response of weight at most
one with no degree defects, or a zero response with one degree-two exception.
All rows must have valence at most three. -/
private theorem counterexample_no_binary_incidence_response_of_order {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hnoG : ¬ HasPowerOfTwoCycle G)
    {A B : Finset V} (hout : ∀ y ∈ B, y ∉ A)
    (N : ↥B → Finset ↥A) (hN : ∀ y, (N y).card ≤ 3)
    (hadj : ∀ y x, x ∈ N y → G.Adj x.1 y.1)
    (s : ↥A → ZMod 2) (hne : s ≠ 0)
    (hsize : 2 * (Finset.univ.filter fun x => s x = 1).card < n ∨ 4 * B.card + 2 < 3 * n)
    (hresp :
      ((∀ x, s x = 1 → 3 ≤ incidenceValence N x) ∧
        ∀ a b, incidenceRows N s a ≠ 0 → incidenceRows N s b ≠ 0 → a = b) ∨
      ((∀ b, incidenceRows N s b = 0) ∧
        ∃ x, s x = 1 ∧ 2 ≤ incidenceValence N x ∧
          ∀ z ≠ x, s z = 1 → 3 ≤ incidenceValence N z)) : False := by
  classical
  let U : Finset ↥A := Finset.univ.filter fun x => s x = 1
  let S := U.map (Function.Embedding.subtype fun x => x ∈ A)
  have hSle : S ⊆ A := by
    intro v hv
    obtain ⟨x, _, h⟩ := Finset.mem_map.mp hv
    exact h ▸ x.2
  let e (x : ↥S) : ↥A := ⟨x.1, hSle x.2⟩
  have hS (x : ↥S) : s (e x) = 1 := by
    obtain ⟨y, hy, h⟩ := Finset.mem_map.mp x.2
    have he : y = e x := Subtype.ext h
    exact he ▸ (Finset.mem_filter.mp hy).2
  have hneS : S.Nonempty := by
    by_contra h
    apply hne
    funext x
    change s x = 0
    rw [bit_eq_indicator (s x)]
    apply ite_eq_right
    intro hx
    exact h ⟨x.1, Finset.mem_map.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩⟩
  have hsizeS (hcount : 3 * S.card ≤ 2 * B.card + 1) : 2 * S.card < n := by
    rcases hsize with h | h
    · simpa only [S, U, Finset.card_map] using h
    · omega
  let P (y : ↥B) : Finset ↥S := Finset.univ.filter fun x => e x ∈ N y
  have hrows (y : ↥B) : (P y).card = ((N y).filter fun x => s x = 1).card := by
    refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun u : ↥A => u.1) h)) (fun x hx => ?_)
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, hS x⟩
    · obtain ⟨hxy, hxx⟩ := Finset.mem_filter.mp hx
      have hxs : x.1 ∈ S := Finset.mem_map.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxx⟩, rfl⟩
      refine ⟨⟨x.1, hxs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
      exact hxy
  have hP (y : ↥B) : (P y).card ≤ 3 := by
    rw [hrows]
    exact (Finset.card_filter_le _ _).trans (hN y)
  have hpoly (y : ↥B) : ((P y).card : ZMod 2) = incidenceRows N s y := by
    rw [hrows, ← Finset.sum_boole (R := ZMod 2)]
    change (∑ x ∈ N y, if s x = 1 then (1 : ZMod 2) else 0) = ∑ x ∈ N y, s x
    exact Finset.sum_congr rfl fun x _ => (bit_eq_indicator (s x)).symm
  have hval (x : ↥S) :
      (Finset.univ.filter fun y : ↥B => x ∈ P y).card = incidenceValence N (e x) := by
    congr 1
    ext y
    simp [P]
  have hAdj (y : ↥B) (x : ↥S) (hx : x ∈ P y) : G.Adj x.1 y.1 :=
    hadj y (e x) (Finset.mem_filter.mp hx).2
  have hEven (y : ↥B) : Even (P y).card ↔ incidenceRows N s y = 0 := by
    rw [← ZMod.natCast_eq_zero_iff_even, hpoly]
  have hsum : (∑ y : ↥B, (P y).card) = ∑ x : ↥S, incidenceValence N (e x) := by
    calc
      _ = ∑ y : ↥B, ∑ x : ↥S, if x ∈ P y then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.card_filter, Finset.filter_univ_mem]
      _ = ∑ x : ↥S, ∑ y : ↥B, if x ∈ P y then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by simp_rw [← Finset.card_filter, hval]
  have hCount (k : ℕ) (err : ↥S → ℕ) (he : ∑ x, err x ≤ k)
      (hdeg : ∀ x, 3 ≤ incidenceValence N (e x) + err x) :
      3 * S.card ≤ (∑ y : ↥B, (P y).card) + k := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset ↥S)) (fun x _ => hdeg x)
    rw [Finset.sum_add_distrib, ← hsum] at hh
    have he' : (∑ _x : ↥S, (3 : ℕ)) = 3 * S.card := by simp [Nat.mul_comm]
    rw [he'] at hh
    omega
  have hUpper (k : ℕ) (h : (Finset.univ.filter fun y : ↥B => ¬ Even (P y).card).card ≤ k) :
      (∑ y : ↥B, (P y).card) ≤ 2 * B.card + k := by
    have hh : (∑ y : ↥B, (P y).card) ≤
        ∑ y : ↥B, ((2 : ℕ) + if ¬ Even (P y).card then 1 else 0) := by
      apply Finset.sum_le_sum
      intro y _
      have hcap := hP y
      by_cases hy : Even (P y).card
      · obtain ⟨r, hr⟩ := hy
        have hy' : Even (P y).card := ⟨r, hr⟩
        rw [ite_eq_right (not_not_intro hy')]
        omega
      · rw [ite_eq_left hy]
        omega
    rw [Finset.sum_add_distrib, ← Finset.card_filter] at hh
    have h2 : (∑ _y : ↥B, (2 : ℕ)) = 2 * B.card := by simp [Nat.mul_comm]
    rw [h2] at hh
    omega
  rcases hresp with ⟨hdeg, hodd⟩ | ⟨hzero, x, hx, hxdeg, hdeg⟩
  · have hone : (Finset.univ.filter fun y : ↥B => ¬ Even (P y).card).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact hodd a b (fun h => (Finset.mem_filter.mp ha).2 ((hEven a).mpr h))
        (fun h => (Finset.mem_filter.mp hb).2 ((hEven b).mpr h))
    have hcount := hCount 0 (fun _ => 0) (by simp) (fun z => by simpa using hdeg (e z) (hS z))
    have hupper := hUpper 1 hone
    refine no_small_even_incidence_selection hG hnoG
      (fun y hy hyS => hout y hy (hSle hyS)) (hsizeS (by omega)) hneS P hP hAdj (fun z => ?_) ?_
    · rw [hval]
      exact hdeg _ (hS z)
    · intro a b ha hb
      apply hodd a b
      · exact fun h => ha (ZMod.natCast_eq_zero_iff_even.mp ((hpoly a).trans h))
      · exact fun h => hb (ZMod.natCast_eq_zero_iff_even.mp ((hpoly b).trans h))
  · have hxS : x.1 ∈ S := Finset.mem_map.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩
    let z : ↥S := ⟨x.1, hxS⟩
    have hz : e z = x := Subtype.ext rfl
    have hErr : (∑ v : ↥S, if v = z then (1 : ℕ) else 0) ≤ 1 := by simp
    have hcount := hCount 1 (fun v => if v = z then 1 else 0) hErr (fun v => by
      by_cases he : v = z
      · rw [he, hz, ite_eq_left rfl]
        omega
      · have hn : e v ≠ x := fun hv => he (Subtype.ext (congrArg (fun w : ↥A => w.1) (hv.trans hz.symm)))
        simp [he, hdeg (e v) hn (hS v)])
    have hnone : (Finset.univ.filter fun y : ↥B => ¬ Even (P y).card).card = 0 := by
      simp [hEven, hzero]
    have hupper := hUpper 0 hnone.le
    refine no_pairing_centres_with_one_defect hG hnoG
      (fun y hy hyS => hout y hy (hSle hyS)) (hsizeS (by omega)) P (fun y => ?_) hAdj z ?_ ?_
    · have hy : Even (P y).card := ZMod.natCast_eq_zero_iff_even.mp ((hpoly y).trans (hzero y))
      obtain ⟨k, hk⟩ := hy
      have hp := hP y
      omega
    · rw [hval, hz]
      exact hxdeg
    · intro v hv
      rw [hval]
      refine hdeg _ (fun h => ?_) (hS v)
      exact hv (Subtype.ext (congrArg (fun w : ↥A => w.1) h))


/-- The entire branch set satisfies the strict half-order bound as a
sufficient condition for the actual selected support to satisfy it. -/
theorem counterexample_no_binary_incidence_response {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hnoG : ¬ HasPowerOfTwoCycle G)
    {A B : Finset V} (hout : ∀ y ∈ B, y ∉ A) (hsize : 2 * A.card < n)
    (N : ↥B → Finset ↥A) (hN : ∀ y, (N y).card ≤ 3)
    (hadj : ∀ y x, x ∈ N y → G.Adj x.1 y.1)
    (s : ↥A → ZMod 2) (hne : s ≠ 0)
    (hresp :
      ((∀ x, s x = 1 → 3 ≤ incidenceValence N x) ∧
        ∀ a b, incidenceRows N s a ≠ 0 → incidenceRows N s b ≠ 0 → a = b) ∨
      ((∀ b, incidenceRows N s b = 0) ∧
        ∃ x, s x = 1 ∧ 2 ≤ incidenceValence N x ∧
          ∀ z ≠ x, s z = 1 → 3 ≤ incidenceValence N z)) : False := by
  classical
  exact counterexample_no_binary_incidence_response_of_order hG hnoG hout
    N hN hadj s hne
    (Or.inl ((Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)).trans_lt (by simpa using hsize))) hresp

/-- In a minimum counterexample with a small set of branches, all of
valence at least three, the binary incidence matrix is injective and its
image excludes every row unit vector. -/
theorem counterexample_incidence_injective_and_omits_units_of_order {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hnoG : ¬ HasPowerOfTwoCycle G)
    {A B : Finset V} (hout : ∀ y ∈ B, y ∉ A) (hsize : 2 * A.card < n ∨ 4 * B.card + 2 < 3 * n)
    (N : ↥B → Finset ↥A) (hN : ∀ y, (N y).card ≤ 3)
    (hadj : ∀ y x, x ∈ N y → G.Adj x.1 y.1)
    (hmin : ∀ x, 3 ≤ incidenceValence N x) :
    Function.Injective (incidenceRows N) ∧ ∀ y, Pi.single y 1 ∉ LinearMap.range (incidenceRows N) := by
  classical
  have hSize (s : ↥A → ZMod 2) :
      2 * (Finset.univ.filter fun x => s x = 1).card < n ∨ 4 * B.card + 2 < 3 * n := by
    refine hsize.imp_left (fun h => ?_)
    exact (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)).trans_lt (by simpa using h)
  constructor
  · intro s t he
    by_contra hne
    have hz : incidenceRows N (s - t) = 0 := by rw [map_sub, he, sub_self]
    refine counterexample_no_binary_incidence_response_of_order hG hnoG hout N hN hadj _
      (sub_ne_zero.mpr hne) (hSize _) (Or.inl ⟨fun x _ => hmin x, fun a b ha _ => ?_⟩)
    exact (ha (congrFun hz a)).elim
  · intro q hq
    obtain ⟨s, hs⟩ := hq
    have hne : s ≠ 0 := by
      intro he
      have hc := congrFun hs q
      simp [he] at hc
    refine counterexample_no_binary_incidence_response_of_order hG hnoG hout N hN hadj s hne (hSize s)
      (Or.inl ⟨fun x _ => hmin x, fun a b ha hb => ?_⟩)
    have hq' (y : ↥B) (hy : incidenceRows N s y ≠ 0) : y = q := by
      by_contra h
      apply hy
      rw [hs]
      simp [h]
    exact (hq' a ha).trans (hq' b hb).symm

/-- In the strict half-order case the sufficient size bound is immediate. -/
theorem counterexample_incidence_injective_and_omits_units {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hnoG : ¬ HasPowerOfTwoCycle G)
    {A B : Finset V} (hout : ∀ y ∈ B, y ∉ A) (hsize : 2 * A.card < n)
    (N : ↥B → Finset ↥A) (hN : ∀ y, (N y).card ≤ 3)
    (hadj : ∀ y x, x ∈ N y → G.Adj x.1 y.1)
    (hmin : ∀ x, 3 ≤ incidenceValence N x) :
    Function.Injective (incidenceRows N) ∧ ∀ y, Pi.single y 1 ∉ LinearMap.range (incidenceRows N) :=
  counterexample_incidence_injective_and_omits_units_of_order hG hnoG hout (Or.inl hsize)
    N hN hadj hmin

/-- A column of `incidenceRows` is the sum of the units at its incident rows. -/
theorem incidenceRows_of_single {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (N : B → Finset A) (x : A) :
    incidenceRows N (Pi.single x 1) =
      ∑ y ∈ Finset.univ.filter (fun y => x ∈ N y), Pi.single y (1 : ZMod 2) := by
  classical
  funext y
  simp [incidenceRows, Pi.single_apply, Finset.sum_apply]


/-- Keep the columns indexed by an embedding. -/
noncomputable def restrictIncidence {A X B : Type*} (e : A ↪ X) (P : B → Finset X) :
    B → Finset A :=
  fun y => (P y).preimage e e.injective.injOn

/-- If the retained columns have valence at least three, an omitted column
of valence at least two cannot lie in their span: it would give a kernel
support with just one possible deficient branch. -/
theorem counterexample_omitted_column_notMem_range {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hnoG : ¬ HasPowerOfTwoCycle G)
    {X B : Finset V} (hout : ∀ y ∈ B, y ∉ X)
    (P : ↥B → Finset ↥X) (hP : ∀ y, (P y).card ≤ 3)
    (hadj : ∀ y x, x ∈ P y → G.Adj x.1 y.1)
    {A : Type*} [Fintype A] (e : A ↪ ↥X) (hmin : ∀ a, 3 ≤ incidenceValence P (e a))
    (p : ↥X) (hp : p ∉ Set.range e) (hdeg : 2 ≤ incidenceValence P p)
    (hsize : 2 * (Fintype.card A + 1) < n ∨ 4 * B.card + 2 < 3 * n) :
    (∑ y ∈ Finset.univ.filter (fun y => p ∈ P y), Pi.single y (1 : ZMod 2)) ∉
      LinearMap.range (incidenceRows (restrictIncidence e P)) := by
  classical
  intro h
  obtain ⟨s, hs⟩ := h
  let t : ↥X → ZMod 2 := Function.extend e s 0
  let u : ↥X → ZMod 2 := t + Pi.single p 1
  have hte (a : A) : t (e a) = s a := e.injective.extend_apply s 0 a
  have htn (x : ↥X) (hx : x ∉ Set.range e) : t x = 0 :=
    Function.extend_apply' (f := (e : A → ↥X)) s (fun _ => 0) x hx
  have hu : u p = 1 := by simp [u, htn p hp]
  have hune : u ≠ 0 := by intro h; simp [h] at hu
  have hres : incidenceRows P t = incidenceRows (restrictIncidence e P) s := by
    funext y
    symm
    change (∑ a ∈ (P y).preimage e e.injective.injOn, s a) = ∑ x ∈ P y, t x
    simpa only [hte] using Finset.sum_preimage e (P y) e.injective.injOn t (fun x _ hx => htn x hx)
  have hSupport : (Finset.univ.filter fun x => u x = 1) ⊆ insert p (Finset.univ.map e) := by
    intro x hx
    by_cases he : x = p
    · simp [he]
    · apply Finset.mem_insert_of_mem
      by_contra hnot
      have hxe : x ∉ Set.range e := by
        rintro ⟨a, rfl⟩
        exact hnot (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      have hi := (Finset.mem_filter.mp hx).2
      simp [u, htn x hxe, he] at hi
  have hBound : (insert p (Finset.univ.map e)).card ≤ Fintype.card A + 1 :=
    (Finset.card_insert_le _ _).trans (by simp)
  refine counterexample_no_binary_incidence_response_of_order hG hnoG hout P hP hadj u hune
    (hsize.imp_left (fun h =>
      (Nat.mul_le_mul_left _ ((Finset.card_le_card hSupport).trans hBound)).trans_lt h))
    (Or.inr ⟨?_, p, hu, hdeg, ?_⟩)
  · intro y
    have hh : incidenceRows P u = 0 := by
      rw [show u = t + Pi.single p 1 from rfl, map_add, hres, hs, ← incidenceRows_of_single]
      exact funext fun i => CharTwo.add_self_eq_zero _
    exact congrFun hh y
  · intro x hxp hx
    by_cases hxe : x ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hxe
      exact hmin a
    · have hz : u x = 0 := by simp [u, htn x hxe, hxp]
      exact False.elim (by simp [hz] at hx)


/-- The three-colour structure on a shore with two more rows than cubic
columns. The hypotheses use finite sets of vertices of the ambient graph
rather than requiring the shore subgraph to be induced. -/
theorem counterexample_has_three_colour_shore_labels {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hnoG : ¬ HasPowerOfTwoCycle G)
    {A X B : Finset V} (hAX : A ⊆ X) (hout : ∀ y ∈ B, y ∉ X)
    (hsize : 2 * A.card < n ∨ 4 * B.card + 2 < 3 * n)
    (hsizeOmit : ∀ x : ↥X, x.1 ∉ A → (2 * (A.card + 1) < n ∨ 4 * B.card + 2 < 3 * n))
    (hcodim : B.card = A.card + 2)
    (P : ↥B → Finset ↥X) (hP : ∀ y, (P y).card ≤ 3)
    (hadj : ∀ y x, x ∈ P y → G.Adj x.1 y.1)
    (hreg : ∀ x : ↥X, x.1 ∈ A → incidenceValence P x = 3)
    (hdef : ∀ x : ↥X, x.1 ∉ A → incidenceValence P x = 2) :
    ∃ c : ↥B → Fin 3,
      (∀ x : ↥X, x.1 ∈ A → ∀ i, ∃! y, x ∈ P y ∧ c y = i) ∧
      (∀ x : ↥X, x.1 ∉ A → Set.InjOn c {y | x ∈ P y}) := by
  classical
  let e : ↥A ↪ ↥X := ⟨fun x => ⟨x.1, hAX x.2⟩, fun _ _ h => Subtype.ext (congrArg (fun u : ↥X => u.1) h)⟩
  let N := restrictIncidence e P
  let D := {x : ↥X // x.1 ∉ A}
  let U (a : ↥A) : Finset ↥B := Finset.univ.filter fun y => a ∈ N y
  let Q (x : D) : Finset ↥B := Finset.univ.filter fun y => x.1 ∈ P y
  have hm (a : ↥A) (y : ↥B) : a ∈ N y ↔ e a ∈ P y := Finset.mem_preimage
  have hU (a : ↥A) : (U a).card = 3 := by
    change (Finset.univ.filter fun y => a ∈ N y).card = 3
    simp_rw [hm]
    exact hreg (e a) a.2
  have hQ (x : D) : (Q x).card = 2 := hdef x.1 x.2
  have hmin (a : ↥A) : 3 ≤ incidenceValence N a := (hU a).ge
  have hN (y : ↥B) : (N y).card ≤ 3 := by
    have hle : ((N y).map e) ⊆ P y := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact (hm a y).mp ha
    have hh : (N y).card ≤ (P y).card := by
      simpa only [Finset.card_map] using Finset.card_le_card hle
    exact hh.trans (hP y)
  obtain ⟨hinj, hunit⟩ := counterexample_incidence_injective_and_omits_units_of_order hG hnoG
    (fun y hy hyA => hout y hy (hAX hyA))
    hsize N hN
    (fun y a ha => hadj y (e a) ((hm a y).mp ha)) hmin
  have hcol (a : ↥A) :
      (∑ b ∈ U a, Pi.single b (1 : ZMod 2)) ∈ LinearMap.range (incidenceRows N) :=
    ⟨Pi.single a 1, incidenceRows_of_single N a⟩
  have hcut (x : D) :
      (∑ b ∈ Q x, Pi.single b (1 : ZMod 2)) ∉ LinearMap.range (incidenceRows N) :=
    counterexample_omitted_column_notMem_range hG hnoG hout P hP hadj e
      (fun a => (hreg (e a) a.2).ge) x.1 (fun ⟨a, ha⟩ => x.2 (ha ▸ a.2))
      (hQ x).ge (by simpa only [Fintype.card_coe] using hsizeOmit x.1 x.2)
  obtain ⟨c, hregc, hdefc⟩ := exists_three_color_boundary_labels (incidenceRows N) U Q hinj
    (by simpa only [Fintype.card_coe] using hcodim) hU hcol hQ hcut hunit
  refine ⟨c, ?_, ?_⟩
  · intro x hx i
    have he : e ⟨x.1, hx⟩ = x := Subtype.ext rfl
    simpa only [U, Finset.mem_filter, Finset.mem_univ, true_and, hm, he] using hregc ⟨x.1, hx⟩ i
  · intro x hx
    simpa [Q] using hdefc ⟨x, hx⟩

end TruthMines.ErdosGyarfasPowerTwoCycles
