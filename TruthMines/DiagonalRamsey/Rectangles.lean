module

public import TruthMines.DiagonalRamsey.TwinProjection

/-!
# Rectangular sets of common neighbours

Record the common neighbours of a growing red clique both in a
current subset and in the original host. A product column tests these
two requirements with a single weight. The test allows arbitrary
deletions from the rectangle.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology


namespace Rect

variable {ι : Type}

/-- Ordinary vertices index the rows and blue columns. The red columns
are indexed by ordered pairs. -/
abbrev Vertex (ι : Type) := ι ⊕ ι × ι

def points (S : Finset ι) : Finset (Vertex ι) := S.map .inl

def box (S W : Finset ι) : Finset (Vertex ι) := (S ×ˢ W).map .inr

/-- A red pivot must see **both** entries of a pair in red. -/
def graph (G : SimpleGraph ι) : SimpleGraph (Vertex ι) where
  Adj
    | .inl i, .inl j => G.Adj i j
    | .inl i, .inr (j, k) | .inr (j, k), .inl i => G.Adj i j ∧ G.Adj i k
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (i | ⟨i,j⟩) (k | ⟨k,l⟩) h
    · exact G.adj_symm h
    all_goals exact h
  loopless := by
    constructor
    rintro (i | ⟨i,j⟩) h
    · exact G.loopless.irrefl i h
    exact h

variable {G : SimpleGraph ι} {X S W T : Finset ι} {A B : Finset (Vertex ι)} {i : ι}

@[simp] theorem points_card (S : Finset ι) : (points S).card = S.card := card_map _

@[simp] theorem box_card (S W : Finset ι) : (box S W).card = S.card * W.card := by
  rw [box, card_map, card_product]

@[simp] theorem mem_points : Sum.inl i ∈ points S ↔ i ∈ S := by
  simp [points]

theorem points_cases {v : Vertex ι} (h : v ∈ points S) : ∃ i ∈ S, Sum.inl i = v :=
  mem_map.mp h

@[simp] theorem mem_box {v : ι × ι} : Sum.inr v ∈ box S W ↔ v.1 ∈ S ∧ v.2 ∈ W := by
  simp [box]

theorem red (G : SimpleGraph ι) (S : Finset ι) (i : ι) :
    nb (graph G) (points S) (.inl i) = points (nb G S i) := by
  ext v
  cases v with
  | inl v => simp [graph]
  | inr v => simp [points]

theorem blue (G : SimpleGraph ι) (S : Finset ι) (i : ι) :
    nb (graph G)ᶜ (points S) (.inl i) = points (nb Gᶜ S i) := by
  ext v
  cases v with
  | inl v => simp [graph, SimpleGraph.compl_adj]
  | inr v => simp [points]

theorem product (G : SimpleGraph ι) (S W : Finset ι) (i : ι) :
    nb (graph G) (box S W) (.inl i) = box (nb G S i) (nb G W i) := by
  ext v
  rcases v with v | ⟨v,w⟩
  · simp [box]
  simp [graph, and_assoc, and_left_comm]

theorem red_degree {r p : ℝ} (hr : 0 ≤ r)
    (h : Degrees G X S p) (e : Degrees G X W r) :
    Degrees (graph G) (points X) (box S W) (p * r) := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := points_cases hv
  rw [product, box_card, box_card, Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm]
  exact mul_le_mul (h i hi) (e i hi) (by positivity) (by positivity)

theorem blue_degree {q : ℝ} (h : Degrees Gᶜ X S q) :
    Degrees (graph G)ᶜ (points X) (points S) q := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := points_cases hv
  rw [blue, points_card, points_card]
  exact h i hi

private theorem nb_mono {α : Type} {S T : Finset α} (G : SimpleGraph α) (v : α) (h : S ⊆ T) :
    nb G S v ⊆ nb G T v :=
  fun _ hi ↦ mem_nb.mpr ⟨h (mem_nb.mp hi).1, (mem_nb.mp hi).2⟩

variable [DecidableEq ι]

/-- At every stage the surviving pairs lie in a rectangle. Its two sides
both lose one unit of red clique order on a red step. Their original
orders differ by a fixed offset e. -/
def State (G : SimpleGraph ι) (k m N e : ℕ) (X Y Z : Finset (Vertex ι)) (i j : ℕ) : Prop :=
  ∃ R S W T : Finset ι, X = points R ∧ Y ⊆ box S W ∧ Z ⊆ points T ∧
    Arena G R S T i j m k ∧ Avoid G (R ∪ W) (i + e) ∧ Avoid Gᶜ W N

theorem stable (G : SimpleGraph ι) (k m N e : ℕ) :
    Stable (graph G) (State G k m N e) where
  pos := by
    rintro _ _ _ _ _ ⟨_,_,_,_,_,_,_,g,_⟩
    exact ⟨g.red.pos, g.blue.pos⟩
  shrink := by
    rintro _ _ _ _ _ _ _ ⟨R,S,W,T,hx,hy,hz,h⟩ ha hb
    exact ⟨R,S,W,T,hx,ha.trans hy,hb.trans hz,h⟩
  left := by
    rintro _ Y _ i _ v ⟨R,S,W,T,rfl,hy,hz,g,h₁,h₂⟩ hv
    obtain ⟨x,hx,rfl⟩ := points_cases hv
    rw [red]
    refine ⟨_,_,nb G W x,_,rfl,?_,hz,g.left hx,?_,h₂.mono nb_sub⟩
    · exact (nb_mono _ _ hy).trans (product G S W x).subset
    rw [← nb_union]
    rw [Nat.add_right_comm] at h₁
    exact h₁.step (mem_union_left _ hx)
  right := by
    rintro _ _ Z _ _ v ⟨R,S,W,T,rfl,hy,hz,g,h₁,h₂⟩ hv
    obtain ⟨x,hx,rfl⟩ := points_cases hv
    rw [blue]
    exact ⟨_,_,_,_,rfl,hy,(nb_mono _ _ hz).trans (blue G T x).subset,
      g.right hx,h₁.mono (union_subset_union nb_sub Subset.rfl),h₂⟩

/-- The full rectangle at the start has one side equal to the current
vertex set and the other equal to the host. -/
theorem initial {k m N : ℕ} (h : k ≤ N) (hx : X ⊆ S) (hs : S ⊆ W)
    (hk : Avoid G S k) (hm : Avoid Gᶜ S m) (hr : Avoid G W N) (hb : Avoid Gᶜ W N) :
    State G k m N (N - k) (points X) (box S W) (points S) k m := by
  refine ⟨X,S,W,S,rfl,Subset.rfl,Subset.rfl,
    ⟨hk.mono (union_subset hx Subset.rfl), hm.mono (union_subset hx Subset.rfl), hm, hk⟩, ?_, hb⟩
  rw [Nat.add_sub_of_le h]
  exact hr.mono (union_subset (hx.trans hs) Subset.rfl)

/-- Multiply the terminal bounds for the two coordinates. Deletion need
not preserve the product structure, since containment suffices. -/
theorem terminal {n : ℕ} {F : SimpleGraph (Fin n)} {a c b d f g C : ℝ}
    (k m N e : ℕ) (h₁ : Plane F C a c) (h₂ : Plane F C f g) (h₃ : Plane Fᶜ C b d) :
    Terminal (State F k m N e)
      (a + f) (c * m + f * e + g * N + 2 * C) b (d * k + C) := by
  rintro X Y Z i j ⟨R,S,W,T,_,hy,hz,h,hr,hb⟩
  have ha := h₁ S i m (h.red.mono subset_union_right) h.onY
  have hf := h₂ W (i + e) N (hr.mono subset_union_right) hb
  have ht := h₃ T j k (h.blue.mono subset_union_right) (by simpa using h.onZ)
  constructor
  · have hh := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hy)
    rw [box_card, Nat.cast_mul] at hh
    refine hh.trans ((mul_le_mul ha hf (by positivity) (exp_pos _).le).trans_eq ?_)
    rw [← exp_add, Nat.cast_add]
    congr 1
    ring
  have hh := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hz)
  rw [points_card] at hh
  rw [← add_assoc]
  exact hh.trans ht

end Rect

end TruthMines.DiagonalRamsey.Twin
