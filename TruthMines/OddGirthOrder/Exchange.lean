module

public import TruthMines.OddGirthOrder.Cycles

/-!
# Changing a minimum bipartizing set

Inside a small region, use the local bipartition. At its outer layer we
need to delete at most half of the previously colored vertices, by
choosing the better of the two flips. We also need to perform several
such changes simultaneously.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.OddGirthOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} {b : V → Bool}

structure Minimum (G : SimpleGraph V) (S : Finset V) (b : V → Bool) : Prop where
  valid : ∀ ⦃x y⦄, G.Adj x y → x ∉ S → y ∉ S → b x ≠ b y
  least : ∀ T, Bipartizing G T → S.card ≤ T.card

theorem exists_minimum (G : SimpleGraph V) : ∃ S b, Minimum G S b := by
  let L := univ.filter (Bipartizing G)
  have hn : L.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, funWitness⟩⟩
  obtain ⟨S, hS, h⟩ := L.exists_min_image card hn
  obtain ⟨b, hb⟩ := (mem_filter.mp hS).2
  exact ⟨S, b, hb, fun T hT ↦ h T (mem_filter.mpr ⟨mem_univ _, hT⟩)⟩
where
  funWitness : Bipartizing G (univ : Finset V) :=
    ⟨fun _ ↦ false, by intro x y _ hx; exact (hx (mem_univ _)).elim⟩

/-- All vertices in I can be brought back by deleting D, while using
the original coloring outside I. -/
def Exchange (G : SimpleGraph V) (S : Finset V) (b : V → Bool) (I D : Finset V) : Prop :=
  ∃ f : V → Bool, ∀ ⦃x y⦄, G.Adj x y → x ∈ I →
    (y ∈ I → f x ≠ f y) ∧ (y ∉ I → y ∉ S → y ∉ D → f x ≠ b y)

omit [Fintype V] in
private theorem half_disagreement (c b : V → Bool) (L : Finset V) :
    ∃ f : V → Bool, (∀ ⦃x y⦄, c x ≠ c y → f x ≠ f y) ∧
      2 * (L.filter (fun x ↦ f x ≠ b x)).card ≤ L.card := by
  have hh := L.card_filter_add_card_filter_not (fun x ↦ c x ≠ b x)
  by_cases h : 2 * (L.filter (fun x ↦ c x ≠ b x)).card ≤ L.card
  · exact ⟨c, fun _ _ he ↦ he, h⟩
  · refine ⟨fun x ↦ !(c x), fun x y he ↦ by simpa using he, ?_⟩
    have eq : L.filter (fun x ↦ (!c x) ≠ b x) =
        L.filter (fun x ↦ ¬(c x ≠ b x)) := by ext x; simp
    rw [eq]
    omega

omit [Fintype V] in
theorem exists_exchange (hG : G.Connected) (hg : LongOddWalks G k)
    (S : Finset V) (b : V → Bool) (I U : Finset V) (x : V)
    (hi : I ⊆ U) (hu : ∀ y ∈ U, G.dist x y ≤ k)
    (hn : ∀ ⦃y z⦄, G.Adj y z → y ∈ I → z ∈ U) :
    ∃ D, D ⊆ (U \ I) \ S ∧ 2 * D.card ≤ ((U \ I) \ S).card ∧ Exchange G S b I D := by
  let c (y : V) := decide (G.dist x y % 2 = 0)
  have hc {y z : V} (e : G.Adj y z) (hy : y ∈ U) (hz : z ∈ U) : c y ≠ c z := by
    refine parity_ne (hG x y) (hG x z) e fun p hp ho ↦ ?_
    have := hg x p ho
    have h1 := hu y hy
    have h2 := hu z hz
    omega
  obtain ⟨f, hf, he⟩ := half_disagreement c b ((U \ I) \ S)
  refine ⟨_, filter_subset _ _, he, f, ?_⟩
  intro y z e hy
  have hz := hn e hy
  have hne := hf (hc e (hi hy) hz)
  refine ⟨fun _ ↦ hne, fun hzi hzs hzd ↦ ?_⟩
  have eq : f z = b z := by
    by_contra h
    exact hzd (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz, hzi⟩, hzs⟩, h⟩)
  rwa [← eq]

theorem Minimum.simultaneous (hs : Minimum G S b) {α : Type*} (I D : α → Finset V)
    (hex : ∀ i, Exchange G S b (I i) (D i))
    (hsep : ∀ ⦃i j x y⦄, x ∈ I i → y ∈ I j → (x = y ∨ G.Adj x y) → i = j) :
    ∃ T, Bipartizing G T ∧
      ∀ x ∈ T, (x ∈ S ∧ ∀ i, x ∉ I i) ∨ ∃ i, x ∈ D i := by
  choose f hf using hex
  let T := univ.filter fun x ↦ (x ∈ S ∧ ∀ i, x ∉ I i) ∨ ∃ i, x ∈ D i
  let c (x : V) := if h : ∃ i, x ∈ I i then f h.choose x else b x
  have cin {i : α} {x : V} (hx : x ∈ I i) : c x = f i x := by
    have h : ∃ j, x ∈ I j := ⟨i, hx⟩
    rw [show c x = _ from dite_eq_left h, hsep h.choose_spec hx (.inl rfl)]
  have cout {x : V} (hx : ¬∃ i, x ∈ I i) (ht : x ∉ T) : c x = b x ∧ x ∉ S :=
    ⟨dite_eq_right hx, fun h ↦ ht (mem_filter.mpr ⟨mem_univ _, .inl ⟨h, not_exists.mp hx⟩⟩)⟩
  have local_edge {x y : V} (e : G.Adj x y) (hx : ∃ i, x ∈ I i) (hy : y ∉ T) :
      c x ≠ c y := by
    obtain ⟨i, hi⟩ := hx
    rw [cin hi]
    by_cases h : ∃ j, y ∈ I j
    · obtain ⟨j, hj⟩ := h
      obtain rfl := hsep hi hj (.inr e)
      rw [cin hj]
      exact (hf _ e hi).1 hj
    · rw [(cout h hy).1]
      exact (hf _ e hi).2 (fun hh ↦ h ⟨_, hh⟩) (cout h hy).2
        (fun hd ↦ hy (mem_filter.mpr ⟨mem_univ _, .inr ⟨_, hd⟩⟩))
  refine ⟨T, ⟨c, ?_⟩, fun _ ht ↦ (mem_filter.mp ht).2⟩
  intro x y e hx hy
  by_cases ax : ∃ i, x ∈ I i
  · exact local_edge e ax hy
  by_cases ay : ∃ i, y ∈ I i
  · exact (local_edge e.symm ay hx).symm
  rw [(cout ax hx).1, (cout ay hy).1]
  exact hs.valid e (cout ax hx).2 (cout ay hy).2

theorem Minimum.exchange_cost (hs : Minimum G S b) {I D : Finset V}
    (hex : Exchange G S b I D) : (S ∩ I).card ≤ D.card := by
  obtain ⟨T, ht, h⟩ := hs.simultaneous (fun _ : Unit ↦ I) (fun _ ↦ D) (fun _ ↦ hex)
    (fun _ _ _ _ _ _ _ ↦ rfl)
  have hin : T ⊆ (S \ I) ∪ D := by
    intro x hx
    rcases h x hx with ⟨hx', hh⟩ | ⟨_, hh⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx', hh ()⟩)
    · exact mem_union_right _ hh
  have hle := (hs.least T ht).trans ((card_le_card hin).trans (card_union_le _ _))
  have := card_sdiff_add_card_inter S I
  omega

end TruthMines.OddGirthOrder
