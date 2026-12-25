module
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Equivalence

/-! # Transport of descent along cartesian comparison functors

The categorical descent construction of the Stacks Project, Section 8.3
(tag 02ZC), is functorial under a strong transformation of the underlying
contravariant pseudofunctors. Fiberwise fully faithful components identify
the source descent category with the full subcategory of target data whose
individual objects lie in the respective essential images. For fiberwise
equivalences, this preserves and reflects effective descent. We use
Mathlib's native spanwise descent data, including all further pullbacks.
-/

@[expose] public section

open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
noncomputable section
universe u v u' v' t
namespace TruthMines.Core.CategoryTheory.DescentTransport
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C]
variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v',u'}}
variable (η : Pseudofunctor.StrongTrans F G)

abbrev fiber (X : C) : F.obj (.mk (op X)) ⥤ G.obj (.mk (op X)) :=
  (η.app (.mk (op X))).toFunctor

abbrev natIsoOn {X Y : C} (p : Y ⟶ X) :
    (F.map p.op.toLoc).toFunctor ⋙ fiber η Y ≅
      fiber η X ⋙ (G.map p.op.toLoc).toFunctor :=
  Cat.Hom.toNatIso (η.naturality p.op.toLoc)

variable {A B P : C} {M : F.obj (.mk (op A))} {N : F.obj (.mk (op B))}
variable (p : P ⟶ A) (q : P ⟶ B)

/-- Transport a span arrow by the fiber component functors and their
coherent pullback natural isomorphisms. -/
def transportSpan
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N) :
    (G.map p.op.toLoc).toFunctor.obj ((fiber η A).obj M) ⟶
      (G.map q.op.toLoc).toFunctor.obj ((fiber η B).obj N) :=
  (natIsoOn η p).inv.app M ≫ (fiber η P).map m ≫ (natIsoOn η q).hom.app N

theorem transportSpan_id :
    transportSpan η p p (𝟙 ((F.map p.op.toLoc).toFunctor.obj M)) = 𝟙 _ := by
  simp [transportSpan]

theorem transportSpan_comp {Y : C} {L : F.obj (.mk (op Y))}
    (r : P ⟶ Y)
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N)
    (n : (F.map q.op.toLoc).toFunctor.obj N ⟶ (F.map r.op.toLoc).toFunctor.obj L) :
    transportSpan η p q m ≫ transportSpan η q r n =
      transportSpan η p r (m ≫ n) := by
  simp [transportSpan]

theorem transportSpan_precomp {M' : F.obj (.mk (op A))} (h : M' ⟶ M)
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N) :
    transportSpan η p q ((F.map p.op.toLoc).toFunctor.map h ≫ m) =
      (G.map p.op.toLoc).toFunctor.map ((fiber η A).map h) ≫ transportSpan η p q m := by
  simp only [transportSpan, Functor.map_comp, Category.assoc]
  change (natIsoOn η p).inv.app M' ≫
    ((F.map p.op.toLoc).toFunctor ⋙ fiber η P).map h ≫ _ =
      ((fiber η A) ⋙ (G.map p.op.toLoc).toFunctor).map h ≫ _
  rw [← (natIsoOn η p).inv.naturality_assoc]

theorem transportSpan_postcomp {N' : F.obj (.mk (op B))} (h : N ⟶ N')
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N) :
    transportSpan η p q (m ≫ (F.map q.op.toLoc).toFunctor.map h) =
      transportSpan η p q m ≫ (G.map q.op.toLoc).toFunctor.map ((fiber η B).map h) := by
  simp only [transportSpan, Functor.map_comp, Category.assoc]
  change _ ≫ _ ≫ ((F.map q.op.toLoc).toFunctor ⋙ fiber η P).map h ≫
    (natIsoOn η q).hom.app N' = _ ≫ _ ≫ (natIsoOn η q).hom.app N ≫
      ((fiber η B) ⋙ (G.map q.op.toLoc).toFunctor).map h
  rw [(natIsoOn η q).hom.naturality]

theorem transportSpan_injective [(fiber η P).Faithful] :
    Function.Injective (transportSpan η p q (M := M) (N := N)) := by
  intro m n h
  apply (fiber η P).map_injective
  exact (cancel_mono ((natIsoOn η q).hom.app N)).1
    ((cancel_epi ((natIsoOn η p).inv.app M)).1 (by simpa [transportSpan] using h))

/-- Naturality with respect to a further span pullback. -/
theorem strongCompHom {Z : C} (g : Z ⟶ P) :
    (Cat.Hom.toNatIso (G.mapComp p.op.toLoc g.op.toLoc)).hom.app ((fiber η A).obj M) ≫
      (G.map g.op.toLoc).toFunctor.map ((natIsoOn η p).inv.app M) =
    (natIsoOn η (g ≫ p)).inv.app M ≫
      (fiber η Z).map ((Cat.Hom.toNatIso (F.mapComp p.op.toLoc g.op.toLoc)).hom.app M) ≫
      (natIsoOn η g).hom.app ((F.map p.op.toLoc).toFunctor.obj M) := by
  have h := η.naturality_comp_inv_app p.op.toLoc g.op.toLoc M
  change (natIsoOn η (g ≫ p)).inv.app M = _ at h
  rw [h]
  simp only [natIsoOn, fiber, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
    Category.assoc]
  erw [← Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app, _root_.CategoryTheory.Functor.map_id,
    Category.id_comp, Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id]

theorem strongCompInv {Z : C} (g : Z ⟶ P) :
    (G.map g.op.toLoc).toFunctor.map ((natIsoOn η p).hom.app M) ≫
      (Cat.Hom.toNatIso (G.mapComp p.op.toLoc g.op.toLoc)).inv.app ((fiber η A).obj M) =
    (natIsoOn η g).inv.app ((F.map p.op.toLoc).toFunctor.obj M) ≫
      (fiber η Z).map ((Cat.Hom.toNatIso (F.mapComp p.op.toLoc g.op.toLoc)).inv.app M) ≫
      (natIsoOn η (g ≫ p)).hom.app M := by
  have h := η.naturality_comp_hom_app p.op.toLoc g.op.toLoc M
  change (natIsoOn η (g ≫ p)).hom.app M = _ at h
  rw [h]
  simp only [natIsoOn, fiber, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
  erw [← Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app, _root_.CategoryTheory.Functor.map_id,
    Category.id_comp, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]

end TruthMines.Core.CategoryTheory.DescentTransport

namespace TruthMines.Core.CategoryTheory.DescentTransport
open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C]
variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v',u'}} (η : Pseudofunctor.StrongTrans F G)

variable {A B P : C} {M : F.obj (.mk (op A))} {N : F.obj (.mk (op B))}
variable (p : P ⟶ A) (q : P ⟶ B)

theorem transportSpan_pull
    (m : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N)
    {Z : C} (g : Z ⟶ P) (p' : Z ⟶ A) (q' : Z ⟶ B)
    (hp : g ≫ p = p') (hq : g ≫ q = q') :
    transportSpan η p' q' (pullHom m g p' q' hp hq) =
      pullHom (transportSpan η p q m) g p' q' hp hq := by
  subst p'; subst q'
  unfold pullHom transportSpan
  simp only [Functor.map_comp, Category.assoc]
  have hpF : F.mapComp' p.op.toLoc g.op.toLoc (g ≫ p).op.toLoc rfl =
      F.mapComp p.op.toLoc g.op.toLoc := F.mapComp'_eq_mapComp _ _
  have hqF : F.mapComp' q.op.toLoc g.op.toLoc (g ≫ q).op.toLoc rfl =
      F.mapComp q.op.toLoc g.op.toLoc := F.mapComp'_eq_mapComp _ _
  have hpG : G.mapComp' p.op.toLoc g.op.toLoc (g ≫ p).op.toLoc rfl =
      G.mapComp p.op.toLoc g.op.toLoc := G.mapComp'_eq_mapComp _ _
  have hqG : G.mapComp' q.op.toLoc g.op.toLoc (g ≫ q).op.toLoc rfl =
      G.mapComp q.op.toLoc g.op.toLoc := G.mapComp'_eq_mapComp _ _
  erw [hpF, hqF, hpG, hqG]
  erw [reassoc_of% strongCompHom η p (M := M) g, strongCompInv η q (M := N) g]
  change _ ≫ _ ≫ _ ≫ _ =
    _ ≫ _ ≫ (natIsoOn η g).hom.app ((F.map p.op.toLoc).toFunctor.obj M) ≫
      ((fiber η P) ⋙ (G.map g.op.toLoc).toFunctor).map m ≫
      (natIsoOn η g).inv.app ((F.map q.op.toLoc).toFunctor.obj N) ≫ _ ≫ _
  rw [← (natIsoOn η g).hom.naturality_assoc]
  simp only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
  erw [Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
  rfl

end TruthMines.Core.CategoryTheory.DescentTransport

namespace TruthMines.Core.CategoryTheory.DescentTransport
open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C]
variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v',u'}} (η : Pseudofunctor.StrongTrans F G)
variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- Map the native ordinary descent data along a strong transformation. -/
def transportDescentObj (D : F.DescentData f) : G.DescentData f where
  obj i := (fiber η (X i)).obj (D.obj i)
  hom Y r i j p q hp hq := transportSpan η p q (D.hom r p q hp hq)
  pullHom_hom Y' Y g r r' hr i j p q hp hq p' q' hp' hq' := by
    rw [← transportSpan_pull η p q _ g p' q' hp' hq', D.pullHom_hom g r r' hr p q hp hq p' q' hp' hq']
  hom_self Y r i p hp := by rw [D.hom_self r p hp, transportSpan_id]
  hom_comp Y r i j k p q s hp hq hs := by rw [transportSpan_comp, D.hom_comp]

/-- Strong transformations act functorially on genuine spanwise descent data. -/
def transportDescent : F.DescentData f ⥤ G.DescentData f where
  obj D := transportDescentObj η D
  map φ :=
    { hom i := (fiber η (X i)).map (φ.hom i)
      comm Y r i j p q hp hq := by
        change _ ≫ transportSpan η p q _ = transportSpan η p q _ ≫ _
        rw [← transportSpan_precomp, ← transportSpan_postcomp, φ.comm r p q hp hq] }
  map_id := by intros; ext i; exact (fiber η (X i)).map_id _
  map_comp := by intros; ext i; exact (fiber η (X i)).map_comp _ _

instance [∀ (Y : C), (fiber η Y).Faithful] : (transportDescent η (f := f)).Faithful where
  map_injective h := by
    ext i
    apply (fiber η (X i)).map_injective
    exact congrArg (fun φ => φ.hom i) h

instance [∀ (Y : C), (fiber η Y).Full] [∀ (Y : C), (fiber η Y).Faithful] :
    (transportDescent η (f := f)).Full where
  map_surjective {D D'} φ := by
    refine ⟨{ hom i := (fiber η (X i)).preimage (φ.hom i)
              comm Y r i j p q hp hq := by
                apply (transportSpan_injective η p q)
                rw [transportSpan_precomp, transportSpan_postcomp]
                simp only [Functor.map_preimage]
                exact φ.comm r p q hp hq }, ?_⟩
    ext i
    exact (fiber η (X i)).map_preimage _

end TruthMines.Core.CategoryTheory.DescentTransport

namespace TruthMines.Core.CategoryTheory.DescentTransport
open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C]
variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v',u'}} (η : Pseudofunctor.StrongTrans F G)
variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

variable {A B P : C} {M : F.obj (.mk (op A))} {N : F.obj (.mk (op B))}
variable (p : P ⟶ A) (q : P ⟶ B)

/-- Fully faithful fiber components give every transported span arrow a
unique preimage. -/
def preimageSpan [(fiber η P).Full]
    (m : (G.map p.op.toLoc).toFunctor.obj ((fiber η A).obj M) ⟶
      (G.map q.op.toLoc).toFunctor.obj ((fiber η B).obj N)) :
    (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj N :=
  (fiber η P).preimage ((natIsoOn η p).hom.app M ≫ m ≫ (natIsoOn η q).inv.app N)

theorem transportSpan_preimage [(fiber η P).Full]
    (m : (G.map p.op.toLoc).toFunctor.obj ((fiber η A).obj M) ⟶
      (G.map q.op.toLoc).toFunctor.obj ((fiber η B).obj N)) :
    transportSpan η p q (preimageSpan η p q m) = m := by
  simp [transportSpan, preimageSpan]

theorem pullHom_conjugate {A' : G.obj (.mk (op A))} {B' : G.obj (.mk (op B))}
    {M' : G.obj (.mk (op A))} {N' : G.obj (.mk (op B))}
    (a : M' ⟶ A') (b : B' ⟶ N')
    (m : (G.map p.op.toLoc).toFunctor.obj A' ⟶ (G.map q.op.toLoc).toFunctor.obj B')
    {Z : C} (g : Z ⟶ P) (p' : Z ⟶ A) (q' : Z ⟶ B)
    (hp : g ≫ p = p') (hq : g ≫ q = q') :
    pullHom ((G.map p.op.toLoc).toFunctor.map a ≫ m ≫ (G.map q.op.toLoc).toFunctor.map b)
        g p' q' hp hq =
      (G.map p'.op.toLoc).toFunctor.map a ≫ (pullHom m g p' q' hp hq) ≫
        (G.map q'.op.toLoc).toFunctor.map b := by
  unfold pullHom
  simp only [Functor.map_comp, Category.assoc]
  erw [← (Cat.Hom.toNatIso (G.mapComp' p.op.toLoc g.op.toLoc p'.op.toLoc
      (by subst p'; rfl))).hom.naturality_assoc,
    (Cat.Hom.toNatIso (G.mapComp' q.op.toLoc g.op.toLoc q'.op.toLoc
      (by subst q'; rfl))).inv.naturality]
  rfl

variable [∀ Y : C, (fiber η Y).Full] [∀ Y : C, (fiber η Y).Faithful]
variable (D : G.DescentData f)
variable (obj : ∀ i, F.obj (.mk (op (X i))))
variable (e : ∀ i, (fiber η (X i)).obj (obj i) ≅ D.obj i)

/-- A descent datum in the target whose objects belong to the essential
images of the fiber components lifts, including all span compatibility. -/
def liftDescentObj : F.DescentData f where
  obj := obj
  hom Y r i j p q hp hq := preimageSpan η p q
    ((G.map p.op.toLoc).toFunctor.map (e i).hom ≫ D.hom r p q hp hq ≫
      (G.map q.op.toLoc).toFunctor.map (e j).inv)
  pullHom_hom Y' Y g r r' hr i j p q hp hq p' q' hp' hq' := by
    apply transportSpan_injective η p' q'
    rw [transportSpan_pull, transportSpan_preimage, transportSpan_preimage,
      pullHom_conjugate, D.pullHom_hom g r r' hr p q hp hq p' q' hp' hq']
  hom_self Y r i p hp := by
    apply transportSpan_injective η p p
    rw [transportSpan_preimage, transportSpan_id, D.hom_self r p hp]
    simp
  hom_comp Y r i j k p q s hp hq hs := by
    apply transportSpan_injective η p s
    rw [← transportSpan_comp, transportSpan_preimage, transportSpan_preimage,
      transportSpan_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_map_assoc,
      D.hom_comp_assoc]

/-- The lift is naturally isomorphic, objectwise by the prescribed
isomorphisms, to the original target descent datum. -/
def transportLiftIso : (transportDescent η).obj (liftDescentObj η D obj e) ≅ D :=
  Pseudofunctor.DescentData.isoMk e (by
    intro Y r i j p q hp hq
    change _ = transportSpan η p q (preimageSpan η p q _) ≫ _
    rw [transportSpan_preimage]
    simp)

end TruthMines.Core.CategoryTheory.DescentTransport

namespace TruthMines.Core.CategoryTheory.DescentTransport
open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C]
variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v',u'}} (η : Pseudofunctor.StrongTrans F G)
variable {A P Z : C} (p : P ⟶ A) (g : Z ⟶ P) (r : Z ⟶ A) (h : g ≫ p = r)
variable (M : F.obj (.mk (op A)))

theorem strongCompHom' :
    (Cat.Hom.toNatIso (G.mapComp' p.op.toLoc g.op.toLoc r.op.toLoc (by subst r; rfl))).hom.app
        ((fiber η A).obj M) ≫
      (G.map g.op.toLoc).toFunctor.map ((natIsoOn η p).inv.app M) =
    (natIsoOn η r).inv.app M ≫
      (fiber η Z).map ((Cat.Hom.toNatIso (F.mapComp' p.op.toLoc g.op.toLoc r.op.toLoc
        (by subst r; rfl))).hom.app M) ≫
      (natIsoOn η g).hom.app ((F.map p.op.toLoc).toFunctor.obj M) := by
  subst r
  have hF : F.mapComp' p.op.toLoc g.op.toLoc (g ≫ p).op.toLoc rfl =
      F.mapComp p.op.toLoc g.op.toLoc := F.mapComp'_eq_mapComp _ _
  have hG : G.mapComp' p.op.toLoc g.op.toLoc (g ≫ p).op.toLoc rfl =
      G.mapComp p.op.toLoc g.op.toLoc := G.mapComp'_eq_mapComp _ _
  erw [hF, hG]
  exact strongCompHom η p g

theorem strongCompInv' :
    (G.map g.op.toLoc).toFunctor.map ((natIsoOn η p).hom.app M) ≫
      (Cat.Hom.toNatIso (G.mapComp' p.op.toLoc g.op.toLoc r.op.toLoc (by subst r; rfl))).inv.app
        ((fiber η A).obj M) =
    (natIsoOn η g).inv.app ((F.map p.op.toLoc).toFunctor.obj M) ≫
      (fiber η Z).map ((Cat.Hom.toNatIso (F.mapComp' p.op.toLoc g.op.toLoc r.op.toLoc
        (by subst r; rfl))).inv.app M) ≫
      (natIsoOn η r).hom.app M := by
  subst r
  have hF : F.mapComp' p.op.toLoc g.op.toLoc (g ≫ p).op.toLoc rfl =
      F.mapComp p.op.toLoc g.op.toLoc := F.mapComp'_eq_mapComp _ _
  have hG : G.mapComp' p.op.toLoc g.op.toLoc (g ≫ p).op.toLoc rfl =
      G.mapComp p.op.toLoc g.op.toLoc := G.mapComp'_eq_mapComp _ _
  erw [hF, hG]
  exact strongCompInv η p g

variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

/-- Transport commutes with the canonical descent comparison functor. -/
def transportComparisonIso :
    F.toDescentData f ⋙ transportDescent η ≅ fiber η S ⋙ G.toDescentData f :=
  NatIso.ofComponents (fun M ↦ Pseudofunctor.DescentData.isoMk
    (fun i ↦ (natIsoOn η (f i)).app M) (by
      intro Y r i j p q hp hq
      change _ ≫ (_ ≫ _) = transportSpan η p q (_ ≫ _) ≫ _
      rw [← Category.assoc]
      erw [strongCompInv' η (f i) p r hp M]
      rw [← cancel_mono ((G.map q.op.toLoc).toFunctor.map ((natIsoOn η (f j)).inv.app M))]
      simp only [transportSpan, Category.assoc, Functor.map_comp]
      erw [strongCompHom' η (f j) q r hq M]
      simp only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
      erw [Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
      simp only [← Functor.map_comp]
      erw [Cat.Hom.hom_inv_id_toNatTrans_app]
      erw [_root_.CategoryTheory.Functor.map_id, Category.comp_id]
      rfl)) (by
    intro M N a
    ext i
    exact (natIsoOn η (f i)).hom.naturality a)

end TruthMines.Core.CategoryTheory.DescentTransport

namespace TruthMines.Core.CategoryTheory.DescentTransport
open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C]
variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v',u'}} (η : Pseudofunctor.StrongTrans F G)
variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)
variable [∀ Y : C, (fiber η Y).Full] [∀ Y : C, (fiber η Y).Faithful]

/-- The genuine full subcategory of descent data with each local object
in the essential image of the corresponding component. -/
def descentImage : ObjectProperty (G.DescentData f) := fun D ↦
  ∀ i, ∃ M : F.obj (.mk (op (X i))), Nonempty ((fiber η (X i)).obj M ≅ D.obj i)

/-- Transport into the full subcategory of the local essential images. -/
def transportToImage : F.DescentData f ⥤ (descentImage η f).FullSubcategory :=
  (descentImage η f).lift (transportDescent η) (fun D i ↦ ⟨D.obj i, ⟨Iso.refl _⟩⟩)

instance : (transportToImage η f).Full where
  map_surjective u := by
    obtain ⟨v, hv⟩ := (transportDescent η).map_surjective u.hom
    exact ⟨v, ObjectProperty.hom_ext (descentImage η f) hv⟩

instance : (transportToImage η f).Faithful where
  map_injective h := (transportDescent η).map_injective
    (congrArg (fun u ↦ u.hom) h)

instance : (transportToImage η f).EssSurj where
  mem_essImage D := by
    choose M e using D.property
    let e' := fun i ↦ (e i).some
    exact ⟨liftDescentObj η D.obj M e',
      ⟨ObjectProperty.isoMk (descentImage η f) (transportLiftIso η D.obj M e')⟩⟩

instance : (transportToImage η f).IsEquivalence where

/-- Fiberwise fully faithful strong transformations give an equivalence
with all target descent data whose local objects belong to the fiberwise
essential images. -/
def descentImageEquivalence : F.DescentData f ≌ (descentImage η f).FullSubcategory :=
  (transportToImage η f).asEquivalence

/-- The equivalence agrees with canonical pullback descent, including
its actual comparison natural isomorphism. -/
def descentImageComparisonIso :
    F.toDescentData f ⋙ (descentImageEquivalence η f).functor ⋙ (descentImage η f).ι ≅
      fiber η S ⋙ G.toDescentData f := transportComparisonIso η f

end TruthMines.Core.CategoryTheory.DescentTransport

namespace TruthMines.Core.CategoryTheory.DescentTransport
open CategoryTheory Bicategory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C]
variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v',u'}} (η : Pseudofunctor.StrongTrans F G)
variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)
variable [hη : ∀ Y : C, (fiber η Y).IsEquivalence]

instance : (transportDescent η (f := f)).EssSurj where
  mem_essImage D := by
    let M := fun i ↦ (fiber η (X i)).objPreimage (D.obj i)
    let e := fun i ↦ (fiber η (X i)).objObjPreimageIso (D.obj i)
    exact ⟨liftDescentObj η D M e, ⟨transportLiftIso η D M e⟩⟩

instance : (transportDescent η (f := f)).IsEquivalence where

/-- Equivalent categorical fibrations have equivalent genuine descent
categories for every family of morphisms. -/
def descentEquivalence : F.DescentData f ≌ G.DescentData f :=
  (transportDescent η).asEquivalence

include η hη in
/-- Effectivity of descent is invariant under a fiberwise equivalence,
including the actual canonical comparisons. -/
theorem effectiveDescent_iff :
    (F.toDescentData f).IsEquivalence ↔ (G.toDescentData f).IsEquivalence := by
  constructor
  · intro h
    let : (F.toDescentData f).IsEquivalence := h
    let : (fiber η S ⋙ G.toDescentData f).IsEquivalence :=
      Functor.isEquivalence_of_iso (transportComparisonIso η f)
    exact Functor.isEquivalence_of_comp_left (fiber η S) (G.toDescentData f)
  · intro h
    let : (G.toDescentData f).IsEquivalence := h
    let : (F.toDescentData f ⋙ transportDescent η).IsEquivalence :=
      Functor.isEquivalence_of_iso (transportComparisonIso η f).symm
    exact Functor.isEquivalence_of_comp_right (F.toDescentData f) (transportDescent η)

end TruthMines.Core.CategoryTheory.DescentTransport
