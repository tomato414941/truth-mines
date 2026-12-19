import TruthMines.FourColor.Main

/-!
# Equivalence of the two critical coloring problems

Holroyd and Liggett, *Finitely dependent coloring*, open problem (i).
The inverse to `contract` starts with a uniform four-color state. At a
three-color symbol i, take a fair step along one of the two edges outside
matching i in the one-factorization of K₄. Two successive distinct symbols
give exactly one path to each endpoint, which shortens dependence by one.
-/

namespace TruthMines.FourColor
noncomputable section

/-- Each matching pairs 0 with i+1, and pairs the two remaining vertices.
Use the four-cycle complementary to that matching. -/
def allowed (a b : Color) (i : Tri) : ℕ :=
  if a ≠ b ∧ decide (a = 0 ∨ a = i.succ) ≠ decide (b = 0 ∨ b = i.succ) then 1 else 0

/-- Average a function of three-color words over all steps giving the
specified four-color path. Each permitted step has weight 1/2. -/
def pathWeight : Color → List Color → (List Tri → ℝ) → ℝ
  | _, [], f => f []
  | a, b :: w, f => (∑ i : Tri, (allowed a b i : ℝ) *
      pathWeight b w (fun v => f (i :: v))) / 2

def expand (q : List Tri → ℝ) : List Color → ℝ
  | [] => 1
  | a :: w => pathWeight a w q / 4

variable {q : List Tri → ℝ} {p : List Color → ℝ}

theorem TwoDependent.expand_law (h : TwoDependent q) : OneDependent (expand q) := by
  sorry

theorem TwoDependent.contract_expand (h : TwoDependent q) : contract (expand q) = q := by
  sorry

theorem OneDependent.expand_contract (h : OneDependent p) : expand (contract p) = p :=
  contract_injective h.contract_law.expand_law h h.contract_law.contract_expand

/-- A bijection of the full stationary cylinder-law spaces. -/
def coloringEquiv : {p // OneDependent p} ≃ {q // TwoDependent q} where
  toFun p := ⟨contract p.val, p.property.contract_law⟩
  invFun q := ⟨expand q.val, q.property.expand_law⟩
  left_inv p := Subtype.ext p.property.expand_contract
  right_inv q := Subtype.ext q.property.contract_expand

/-- The two uniqueness questions in Holroyd–Liggett (i) are equivalent. -/
theorem uniqueness_iff :
    (∀ p r, OneDependent p → OneDependent r → p = r) ↔
    (∀ q s, TwoDependent q → TwoDependent s → q = s) := by
  constructor
  · intro hu q s hq hs
    simpa only [hq.contract_expand, hs.contract_expand] using
      congrArg contract (hu _ _ hq.expand_law hs.expand_law)
  · intro hu p r hp hr
    exact uniqueness_of_three hu hp hr

end
end TruthMines.FourColor
