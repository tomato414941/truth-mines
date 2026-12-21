module

public import TruthMines.MajorityLayer.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pricing a linear relation

The first two parties see linear images of the summation index. Split off
the joint kernel, then the two separate kernels and a common parameter.
The third party can use the entire summation index.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype

variable {K A B C D P Q : Type} [Field K]
  [AddCommGroup D] [Module Bit D] [AddCommGroup P] [Module Bit P]
  [AddCommGroup Q] [Module Bit Q]

private theorem separate_inj (f : D →ₗ[Bit] P) (I L J : Submodule Bit D)
    (hd : Disjoint I L) (hj : IsCompl (I ⊔ L) J) (hl : f.ker = L) :
    Function.Injective (fun z : I × J => f (z.1.val + z.2.val)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  change f (i.val + j.val) = f (i'.val + j'.val) at h
  have hv : (i.val - i'.val) + (j.val - j'.val) ∈ L := by
    rw [← hl, LinearMap.mem_ker, sub_add_sub_comm, map_sub, h, sub_self]
  have hi := I.sub_mem i.property i'.property
  have he : j.val - j'.val = 0 :=
    Submodule.disjoint_def.mp hj.disjoint _
      (((I ⊔ L).add_mem_iff_right (show i.val - i'.val ∈ I ⊔ L from (show I ≤ I ⊔ L from le_sup_left) hi)).mp
        ((show L ≤ I ⊔ L from le_sup_right) hv)) (J.sub_mem j.property j'.property)
  rw [he, add_zero] at hv
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hd _ hi hv)))
    (Subtype.ext (sub_eq_zero.mp he))

private theorem split_bijective (I L J : Submodule Bit D)
    (hd : Disjoint I L) (hj : IsCompl (I ⊔ L) J) :
    Function.Bijective (fun z : I × L × J => z.1.val + z.2.1.val + z.2.2.val) := by
  constructor
  · rintro ⟨i,l,j⟩ ⟨i',l',j'⟩ he
    let s (x : I) (y : L) : ↥(I ⊔ L) :=
      ⟨x.val + y.val, Submodule.mem_sup.mpr ⟨_, x.property, _, y.property, rfl⟩⟩
    have hp : (s i l, j) = (s i' l', j') :=
      (Submodule.prodEquivOfIsCompl _ _ hj).injective he
    have h : i.val + l.val = i'.val + l'.val :=
      congrArg Subtype.val (congrArg Prod.fst hp)
    have hi : i.val - i'.val = 0 := by
      apply Submodule.disjoint_def.mp hd _ (I.sub_mem i.property i'.property)
      have h' : i.val - i'.val = l'.val - l.val := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm l'.val, h]
      rw [h']
      exact L.sub_mem l'.property l.property
    have ei : i = i' := Subtype.ext (sub_eq_zero.mp hi)
    rw [ei] at h
    have ej : j = j' := congrArg Prod.snd hp
    exact Prod.ext ei (Prod.ext (Subtype.ext (add_left_cancel h)) ej)
  · intro x
    obtain ⟨⟨p,j⟩,rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hj).surjective x
    obtain ⟨i,hi,l,hl,he⟩ := Submodule.mem_sup.mp p.property
    exact ⟨(⟨i,hi⟩,⟨l,hl⟩,j), show i + l + j.val = p.val + j.val from congrArg (· + j.val) he⟩

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype P] [Fintype Q]
  {T : Triangle K} {R : Rectangle K}

private theorem split_cost {i l j p q d : ℕ}
    (hi : i * j ≤ p) (hl : l * j ≤ q) (he : i * (l * j) = d) :
    ((i : ℝ) * l) ^ 145 * (j : ℝ) ^ 289 ≤ ((p : ℝ) * q) ^ 144 * d := by
  have h₁ : (i : ℝ) * j ≤ p := by exact_mod_cast hi
  have h₂ : (l : ℝ) * j ≤ q := by exact_mod_cast hl
  rw [← he, Nat.cast_mul, Nat.cast_mul]
  calc
    _ = (((i : ℝ) * j) * (l * (j : ℝ))) ^ 144 * (i * (l * (j : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul h₁ h₂ (by positivity) (by positivity)) _)
      (by positivity)

private theorem price_disjoint (h : PlanarLaws T R)
    (f : D →ₗ[Bit] P) (g : D →ₗ[Bit] Q) (hd : Disjoint g.ker f.ker)
    (x : P → A → K) (y : Q → B → K) (z : D → C → K) :
    T (fun a b c => ∑ u, x (f u) a * y (g u) b * z u c) ≤
      ((card P : ℝ) * card Q) ^ 144 * card D := by
  classical
  obtain ⟨J,hj⟩ := (g.ker ⊔ f.ker).exists_isCompl
  let e : (g.ker × f.ker × J) ≃ D :=
    Equiv.ofBijective _ (split_bijective _ _ _ hd hj)
  let X (i : g.ker) (j : J) := x (f (i.val + j.val))
  let Y (l : f.ker) (j : J) := y (g (l.val + j.val))
  let Z (i : g.ker) (l : f.ker) (j : J) := z (i.val + l.val + j.val)
  have hnet : (fun a b c => ∑ u, x (f u) a * y (g u) b * z u c) = triangleNet X Y Z := by
    funext a b c
    rw [← e.sum_comp (fun u => x (f u) a * y (g u) b * z u c)]
    simp only [Fintype.sum_prod_type, triangleNet]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => ?_
    have hl : f l.val = 0 := l.property
    have hi : g i.val = 0 := i.property
    have he : e (i,l,j) = i.val + l.val + j.val := rfl
    simp only [he, X, Y, Z, map_add, hl, hi, add_zero, zero_add]
  rw [hnet]
  refine (h.triangle_le X Y Z).trans (split_cost ?_ ?_ ?_)
  · simpa only [card_prod] using card_le_of_injective _ (separate_inj f _ _ _ hd hj rfl)
  · have hj' : IsCompl (f.ker ⊔ g.ker) J := by rwa [sup_comm]
    simpa only [card_prod] using card_le_of_injective _ (separate_inj g _ _ _ hd.symm hj' rfl)
  · simpa only [card_prod] using card_congr e

theorem linear_price (h : PlanarLaws T R)
    (f : D →ₗ[Bit] P) (g : D →ₗ[Bit] Q)
    (x : P → A → K) (y : Q → B → K) (z : D → C → K) :
    T (fun a b c => ∑ u, x (f u) a * y (g u) b * z u c) ≤
      ((card P : ℝ) * card Q) ^ 144 * card D := by
  classical
  let N := g.ker ⊓ f.ker
  obtain ⟨M,hm⟩ := N.exists_isCompl
  have hd : Disjoint (g.domRestrict M).ker (f.domRestrict M).ker := by
    rw [Submodule.disjoint_def]
    intro u hu hv
    exact Subtype.ext (Submodule.disjoint_def.mp hm.disjoint u.val ⟨hu, hv⟩ u.property)
  let e := (Submodule.prodEquivOfIsCompl M N hm.symm).toEquiv
  let Z (m : M) (c : C) := ∑ n : N, z (m.val + n.val) c
  have he : (fun a b c => ∑ u, x (f u) a * y (g u) b * z u c) =
      (fun a b c => ∑ m : M, x (f m.val) a * y (g m.val) b * Z m c) := by
    funext a b c
    rw [← e.sum_comp (fun u => x (f u) a * y (g u) b * z u c), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold Z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hf : f n.val = 0 := n.property.2
    have hg : g n.val = 0 := n.property.1
    simp only [show e (m,n) = m.val + n.val from rfl, map_add, hf, hg, add_zero]
  rw [he]
  refine (price_disjoint h _ _ hd x y Z).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_of_injective _ M.subtype_injective))
    (by positivity)

end TruthMines.MajorityLayer
