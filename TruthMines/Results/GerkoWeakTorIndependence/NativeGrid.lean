module

public import TruthMines.Results.GerkoWeakTorIndependence.GridCycles
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.ComplexShapeSigns

@[expose] public noncomputable section

namespace TruthMines.Results.GerkoWeakTorIndependence

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex
open scoped TensorProduct BigOperators

abbrev W := HomologicalComplex.tensorObj P.complex Q.complex
abbrev V := tripleTensor R P Q C
abbrev TC := (tensoringRight (ModuleCat R)).obj C
abbrev Lr := (λ_ unitR)
abbrev Lc := (λ_ C)

def injR (n : ℕ) (p : Fin (n+1)) : unitR ⟶ W.X n :=
  Lr.inv ≫ HomologicalComplex.ιTensorObj P.complex Q.complex
    p.val (n-p.val) n (by omega)

def projR (n : ℕ) (p : Fin (n+1)) : W.X n ⟶ unitR :=
  HomologicalComplex.mapBifunctorDesc (K₁ := P.complex) (K₂ := Q.complex)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.down ℕ)
    (fun i _ _ => if i=p.val then Lr.hom else 0)

@[reassoc (attr := simp)] theorem summand_proj (n : ℕ) (p : Fin (n+1)) (i j : ℕ)
    (h : i+j=n) :
    HomologicalComplex.ιTensorObj P.complex Q.complex i j n h ≫ projR n p =
      if i=p.val then Lr.hom else 0 := by
  exact HomologicalComplex.ι_mapBifunctorDesc _ i j h

@[simp] theorem inj_proj (n : ℕ) (p q : Fin (n+1)) :
    injR n p ≫ projR n q = if p=q then 𝟙 unitR else 0 := by
  simp only [injR,Category.assoc,summand_proj]
  by_cases h : p=q
  · subst q
    simp
  · have h' : p.val≠q.val := fun e => h (Fin.ext e)
    simp [h,h']

theorem injR_hom_ext (n : ℕ) {M : ModuleCat R} {f g : W.X n ⟶ M}
    (h : ∀ p, injR n p ≫ f = injR n p ≫ g) : f=g := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i+j=n at hij
  let p : Fin (n+1) := ⟨i,by omega⟩
  have hj : n-i=j := by omega
  subst j
  have he := congrArg (fun k => Lr.hom ≫ k) (h p)
  simpa only [injR,Category.assoc,Iso.hom_inv_id_assoc] using he

theorem sum_proj_inj (n : ℕ) :
    ∑ p : Fin (n+1), projR n p ≫ injR n p = 𝟙 (W.X n) := by
  apply injR_hom_ext
  intro p
  rw [Preadditive.comp_sum]
  simp only [← Category.assoc,inj_proj]
  simp [apply_ite,Finset.sum_ite_eq',Finset.mem_univ]

def injC (n : ℕ) (p : Fin (n+1)) : C ⟶ V.X n :=
  Lc.inv ≫ TC.map (injR n p)

def projC (n : ℕ) (p : Fin (n+1)) : V.X n ⟶ C :=
  TC.map (projR n p) ≫ Lc.hom

@[simp] theorem injC_projC (n : ℕ) (p q : Fin (n+1)) :
    injC n p ≫ projC n q = if p=q then 𝟙 C else 0 := by
  simp only [injC,projC,Category.assoc]
  rw [← Functor.map_comp_assoc,inj_proj]
  split <;> simp

theorem sum_projC_injC (n : ℕ) :
    ∑ p : Fin (n+1), projC n p ≫ injC n p = 𝟙 (V.X n) := by
  simp only [projC,injC,Category.assoc,Iso.hom_inv_id_assoc,← Functor.map_comp]
  rw [← Functor.map_sum,sum_proj_inj,Functor.map_id]
  rfl

def coords (n : ℕ) (v : V.X n) : Fin (n+1) → S :=
  fun p => projC n p v

def fromCoords (n : ℕ) (v : Fin (n+1) → S) : V.X n :=
  ∑ p, injC n p (v p)

theorem from_coords (n : ℕ) (v : V.X n) : fromCoords n (coords n v)=v := by
  have h := congrArg (fun (f : V.X n ⟶ V.X n) => f v) (sum_projC_injC n)
  simpa [fromCoords,coords] using h

@[simp] theorem coords_from (n : ℕ) (v : Fin (n+1) → S) :
    coords n (fromCoords n v)=v := by
  funext p
  simp only [coords,fromCoords,map_sum]
  have h (q : Fin (n+1)) : projC n p (injC n q (v q)) =
      if q=p then v q else 0 := by
    have hh := congrArg (fun (f : C ⟶ C) => f (v q)) (injC_projC n q p)
    simpa [ModuleCat.comp_apply,apply_ite] using hh
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_pos rfl]

theorem coords_injective (n : ℕ) : Function.Injective (coords n) := by
  intro a b e
  rw [← from_coords n a,← from_coords n b,e]

theorem two_zero_R : (2:R)=0 := by
  ext <;> decide

theorem neg_mod_eq (M : ModuleCat R) (a : M) : -a=a := by
  apply neg_eq_iff_add_eq_zero.2
  change a+a=0
  rw [← two_smul R a,two_zero_R,zero_smul]

theorem neg_hom_eq {M N : ModuleCat R} (f : M ⟶ N) : -f=f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change -(f a)=f a
  exact neg_mod_eq N _

theorem sign_smul_eq {M N : ModuleCat R} (e : ℤˣ) (f : M ⟶ N) :
    e • f = f := by
  rcases Int.units_eq_one_or e with h | h
  · rw [h,one_smul]
  · rw [h]
    change (-1 : ℤ) • f = f
    simpa only [neg_one_zsmul] using neg_hom_eq f

theorem tensor_mul_left (r : R) :
    ((curriedTensor (ModuleCat R)).map (mulActionHom unitR r)).app unitR ≫ Lr.hom =
      Lr.hom ≫ mulActionHom unitR r := by
  ext1
  apply TensorProduct.ext'
  intro a b
  simp [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.whiskerRight_apply,ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    mulActionHom_apply,smul_eq_mul,mul_assoc]

theorem tensor_mul_right (r : R) :
    ((curriedTensor (ModuleCat R)).obj unitR).map (mulActionHom unitR r) ≫ Lr.hom =
      Lr.hom ≫ mulActionHom unitR r := by
  ext1
  apply TensorProduct.ext'
  intro a b
  simp [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.whiskerLeft_apply,ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    mulActionHom_apply,smul_eq_mul,mul_assoc,mul_left_comm]

theorem tensor_right_act (r : R) :
    TC.map (mulActionHom unitR r) ≫ Lc.hom =
      Lc.hom ≫ mulActionHom C r := by
  ext1
  apply TensorProduct.ext'
  intro a b
  simp [TC,ModuleCat.comp_apply,ModuleCat.MonoidalCategory.whiskerRight_apply,ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    mulActionHom_apply,smul_eq_mul,mul_smul]

/-- The differential in each coordinate of the native tensor totalization.
The sign reduction here uses the actual characteristic two of R. -/
theorem d_projR (n : ℕ) (p : Fin (n+1)) :
    W.d (n+1) n ≫ projR n p =
      projR (n+1) p.succ ≫ mulActionHom unitR x +
      projR (n+1) p.castSucc ≫ mulActionHom unitR y := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i+j=n+1 at hij
  simp only [mapBifunctor.d_eq,Preadditive.add_comp,Preadditive.comp_add,
    ← Category.assoc,mapBifunctor.ι_D₁,mapBifunctor.ι_D₂]
  -- Horizontal contribution comes from i=p+1, vertical from i=p.
  have h₁ :
      mapBifunctor.d₁ P.complex Q.complex (curriedTensor (ModuleCat R)) (.down ℕ) i j n ≫
          projR n p =
        HomologicalComplex.ιTensorObj P.complex Q.complex i j (n+1) hij ≫
          projR (n+1) p.succ ≫ mulActionHom unitR x := by
    cases i with
    | zero =>
      rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)]
      have hh : 0 ≠ p.succ.val := by simp
      simp [summand_proj,hh]
    | succ i =>
      rw [mapBifunctor.d₁_eq _ _ _ _ (by rfl) j n (by change i+j=n; omega)]
      change _ • (((curriedTensor (ModuleCat R)).map
        ((perComplex x x_sq).d (i+1) i)).app unitR ≫
        HomologicalComplex.ιTensorObj P.complex Q.complex i j n (by omega)) ≫
          projR n p = _
      simp only [sign_smul_eq,perComplex_d,Category.assoc,summand_proj]
      by_cases h : i=p.val
      · have hh : i+1=p.succ.val := by simp [h]
        simp [h,hh,tensor_mul_left]
      · have hh : i+1≠p.succ.val := by simp [Fin.val_succ,h]
        simp [h,hh]
  have h₂ :
      mapBifunctor.d₂ P.complex Q.complex (curriedTensor (ModuleCat R)) (.down ℕ) i j n ≫
          projR n p =
        HomologicalComplex.ιTensorObj P.complex Q.complex i j (n+1) hij ≫
          projR (n+1) p.castSucc ≫ mulActionHom unitR y := by
    cases j with
    | zero =>
      have hh : i≠p.val := by omega
      rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)]
      simp [summand_proj,hh]
    | succ j =>
      rw [mapBifunctor.d₂_eq _ _ _ _ i (by rfl) n (by change i+j=n; omega)]
      change _ • (((curriedTensor (ModuleCat R)).obj unitR).map
        ((perComplex y y_sq).d (j+1) j) ≫
        HomologicalComplex.ιTensorObj P.complex Q.complex i j n (by omega)) ≫
          projR n p = _
      simp only [sign_smul_eq,perComplex_d,Category.assoc,summand_proj]
      by_cases h : i=p.val
      · simp [h,tensor_mul_right]
      · simp [h]
  simpa only [Category.assoc,Preadditive.add_comp,Preadditive.comp_add] using congrArg₂ (·+·) h₁ h₂

theorem d_projC (n : ℕ) (p : Fin (n+1)) :
    V.d (n+1) n ≫ projC n p =
      projC (n+1) p.succ ≫ mulActionHom C x +
      projC (n+1) p.castSucc ≫ mulActionHom C y := by
  change TC.map (W.d (n+1) n) ≫ TC.map (projR n p) ≫ Lc.hom = _
  rw [← Functor.map_comp_assoc,d_projR,Functor.map_add,Preadditive.add_comp]
  simp only [Functor.map_comp,Category.assoc,tensor_right_act,projC]

theorem native_grid_diff (n : ℕ) (v : V.X (n+1)) :
    coords n (V.d (n+1) n v) = gridDiff (coords (n+1) v) := by
  funext p
  have h := congrArg (fun (f : V.X (n+1) ⟶ C) => f v) (d_projC n p)
  simpa [coords,gridDiff,ModuleCat.comp_apply,mulActionHom_apply] using h

theorem V_exact (n : ℕ) : V.ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
  intro v hv
  have hz : gridDiff (coords (n+1) v)=0 := by rw [← native_grid_diff n v,hv]; ext; simp [coords]
  obtain ⟨w,hw⟩ := grid_exact n (coords (n+1) v) hz
  refine ⟨fromCoords (n+2) w,coords_injective (n+1) ?_⟩
  rw [native_grid_diff,coords_from,hw]

end TruthMines.Results.GerkoWeakTorIndependence
