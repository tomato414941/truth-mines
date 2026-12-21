module

public import TruthMines.EDSUnitRigidity.RankBase
public import TruthMines.EDSFixedAlphabet.Blocks.GreenQuotient
public import Mathlib.Data.Fintype.Pi

/-! The rectangular incidence relation between minimum nonconstant images and kernels. -/

@[expose] public section

namespace TruthMines.EDSUnitRigidity

open TruthMines.EDSFixedAlphabet

universe u

variable {Q : Type u} [Fintype Q] [DecidableEq Q]

theorem rank_eq_right_iff_injOn (f g : Function.End Q) :
    mapRank (f*g) = mapRank g ↔ Set.InjOn f (im g : Set Q) := by
  change (im (f*g)).card = (im g).card ↔ _
  rw [im_mul]
  exact Finset.card_image_iff

theorem image_pow_of_rank_square {f : Function.End Q}
    (h : mapRank (f*f) = mapRank f) {k : ℕ} (hk : 0 < k) :
    im (f^k) = im f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',im_mul,ih (Nat.succ_pos _),← im_mul]
    exact same_image_of_rank_eq_left h

theorem matching_idempotent {M : Submonoid (Function.End Q)}
    {G : Subgroup (Equiv.Perm Q)} {r : ℕ}
    (hM : Inside G M) (hG : Primitive G) (hr : MinNonconstantRank M r)
    {p q : M} (hp : mapRank p.val = r) (hq : mapRank q.val = r)
    (hTrans : mapRank (p.val*q.val) = r) :
    ∃ e : M, e*e=e ∧ im e.val = im q.val ∧
      ∀ x y, e.val x = e.val y ↔ p.val x = p.val y := by
  classical
  obtain ⟨s,hs,hsi,hsk⟩ := cross_minimum_rank hM hG hr hp hq
  have hi : Set.InjOn p.val (im q.val : Set Q) :=
    (rank_eq_right_iff_injOn p.val q.val).mp (hTrans.trans hq.symm)
  have hsi' : Set.InjOn s.val (im s.val : Set Q) := by
    intro x hx y hy hxy
    exact hi (hsi ▸ hx) (hsi ▸ hy) ((hsk x y).mp hxy)
  have hsq := (rank_eq_right_iff_injOn s.val s.val).mpr hsi'
  let : Finite (Function.End Q) := inferInstanceAs (Finite (Q → Q))
  let : Finite ↥M := Finite.of_injective (fun x : M => x.val) Subtype.val_injective
  obtain ⟨k,hk,he⟩ := TruthMines.EDS.GreenQuotient.idempotent_power s
  have heI : im ((s^k).val) = im s.val := image_pow_of_rank_square hsq hk
  have heK : ∀ x y, (s^k).val x = (s^k).val y ↔ s.val x = s.val y := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    intro x y
    have hval : (s^k).val = (s^m).val * s.val := by simp [hm,pow_succ]
    rw [hval]
    apply same_kernel_of_rank_eq_right
    change (im ((s^m).val*s.val)).card = (im s.val).card
    rw [← hval,heI]
  exact ⟨s^k,he,heI.trans hsi,fun x y => (heK x y).trans (hsk x y)⟩

abbrev Idems (M : Type*) [Monoid M] := ↥(Submonoid.closure {e : M | e*e=e})

private theorem green_refl {S : Type*} [Monoid S] (s : S) :
    GreenJ s s := ⟨⟨1,1,by simp⟩,⟨1,1,by simp⟩⟩

private theorem green_trans {S : Type*} [Monoid S] {s t u : S}
    (h : GreenJ s t) (k : GreenJ t u) : GreenJ s u := by
  obtain ⟨⟨a,b,hab⟩,⟨c,d,hcd⟩⟩ := h
  obtain ⟨⟨e,f,hef⟩,⟨g,i,hgi⟩⟩ := k
  constructor
  · refine ⟨e*a,b*f,?_⟩
    calc
      (e*a)*s*(b*f) = e*(a*s*b)*f := by simp [mul_assoc]
      _ = u := by rw [hab,hef]
  · refine ⟨c*g,i*d,?_⟩
    calc
      (c*g)*u*(i*d) = c*(g*u*i)*d := by simp [mul_assoc]
      _ = s := by rw [hgi,hcd]

private theorem idem_fixes_image {M : Submonoid (Function.End Q)}
    {a : Idems M} (he : a*a=a) {x : Q} (hx : x ∈ im a.val.val) :
    a.val.val x = x := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
  exact congrArg (fun z : Idems M => z.val.val p) he

private theorem green_of_same_image {M : Submonoid (Function.End Q)}
    {a b : Idems M} (ha : a*a=a) (hb : b*b=b)
    (hI : im a.val.val = im b.val.val) : GreenJ a b := by
  have h1 : a*b=b := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    apply idem_fixes_image ha
    exact hI.symm ▸ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have h2 : b*a=a := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    apply idem_fixes_image hb
    exact hI ▸ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  exact ⟨⟨1,b,by simpa using h1⟩,⟨1,a,by simpa using h2⟩⟩

omit [Fintype Q] [DecidableEq Q] in
private theorem green_of_same_kernel {M : Submonoid (Function.End Q)}
    {a b : Idems M} (ha : a*a=a) (hb : b*b=b)
    (hK : ∀ x y, a.val.val x = a.val.val y ↔ b.val.val x = b.val.val y) :
    GreenJ a b := by
  have h1 : b*a=b := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (hK _ _).mp (congrArg (fun z : Idems M => z.val.val x) ha)
  have h2 : a*b=a := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (hK _ _).mpr (congrArg (fun z : Idems M => z.val.val x) hb)
  exact ⟨⟨b,1,by simpa using h1⟩,⟨a,1,by simpa using h2⟩⟩

private theorem green_rank_eq {M : Submonoid (Function.End Q)}
    {a b : Idems M} (h : GreenJ a b) : mapRank a.val.val = mapRank b.val.val := by
  have compare {x y : Idems M} (l r : Idems M) (he : l*x*r=y) :
      mapRank y.val.val ≤ mapRank x.val.val := by
    have h := congrArg (fun z : Idems M => z.val.val) he
    change (l.val.val*x.val.val)*r.val.val = y.val.val at h
    rw [← h]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  obtain ⟨⟨l,r,hlr⟩,⟨l',r',hlr'⟩⟩ := h
  exact le_antisymm (compare l' r' hlr') (compare l r hlr)

theorem rectangular_transversals {M : Submonoid (Function.End Q)}
    {G : Subgroup (Equiv.Perm Q)} {r : ℕ}
    (hEDS : IsEDS M)
    (hM : Inside G M) (hG : Primitive G) (hr : MinNonconstantRank M r)
    {f g p q : M}
    (hf : mapRank f.val = r) (hg : mapRank g.val = r)
    (hp : mapRank p.val = r) (hq : mapRank q.val = r)
    (hfp : mapRank (p.val*f.val) = r)
    (hfq : mapRank (q.val*f.val) = r)
    (hgq : mapRank (q.val*g.val) = r) :
    mapRank (p.val*g.val) = r := by
  obtain ⟨em,hei,heI,heK⟩ := matching_idempotent hM hG hr hp hf hfp
  obtain ⟨am,hai,haI,haK⟩ := matching_idempotent hM hG hr hq hf hfq
  obtain ⟨bm,hbi,hbI,hbK⟩ := matching_idempotent hM hG hr hq hg hgq
  let e : Idems M := ⟨em,Submonoid.subset_closure hei⟩
  let a : Idems M := ⟨am,Submonoid.subset_closure hai⟩
  let b : Idems M := ⟨bm,Submonoid.subset_closure hbi⟩
  have he : e*e=e := Subtype.ext hei
  have ha : a*a=a := Subtype.ext hai
  have hb : b*b=b := Subtype.ext hbi
  have ea : GreenJ e a := green_of_same_image he ha (heI.trans haI.symm)
  have ab : GreenJ a b := green_of_same_kernel ha hb (fun x y => (haK x y).trans (hbK x y).symm)
  have eb := green_trans ea ab
  have prod : GreenJ e (e*b) := hEDS e e b (green_refl e) eb (by rw [he]; exact green_refl e)
  have hprod := green_rank_eq prod
  have hrankb : mapRank b.val.val = r := congrArg Finset.card hbI |>.trans hg
  have hranke : mapRank e.val.val = r := congrArg Finset.card heI |>.trans hf
  have htransb : mapRank (e.val.val*b.val.val) = mapRank b.val.val :=
    hprod.symm.trans (hranke.trans hrankb.symm)
  have hinj := (rank_eq_right_iff_injOn e.val.val b.val.val).mp htransb
  have hinjp : Set.InjOn p.val (im g.val : Set Q) := by
    intro x hx y hy hxy
    exact hinj (hbI.symm ▸ hx) (hbI.symm ▸ hy) ((heK x y).mpr hxy)
  exact ((rank_eq_right_iff_injOn p.val g.val).mpr hinjp).trans hg

end TruthMines.EDSUnitRigidity
