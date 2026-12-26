module

public import TruthMines.Results.ProjectiveChordalCompression.GridSupport
public import TruthMines.Results.ProjectiveChordalCompression.LabelDimension
import Mathlib.Tactic

/-! The finite cubical Tucker obstruction, with an explicit flag of boundary
hemispheres. Local signed labels need only be antipodal on the boundary. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

theorem liftCube_pivot_congr {α : Type*} (p q : Box → α) (n : ℕ) (f : Form α) (c : Box)
    (h : ∀ b, SubBox b c → p b = q b) : liftCube p n f c = liftCube q n f c := by
  induction n generalizing f c with
  | zero => simp only [liftCube,h c (subBox_refl c)]
  | succ n ih =>
    simp only [liftCube,h c (subBox_refl c)]
    apply boundary_congr_on
    intro b hb
    exact ih _ b (fun a ha => h a (subBox_trans ha hb))

def Coherent {m : ℕ} (p : Box → Label m) (c : Box) : Prop :=
  ∀ b, SubBox b c → ∀ e, SubBox e c → flip (p b) ≠ p e

private theorem labels_compatible {m : ℕ} {p : Box → Label m} {c : Box}
    (h : Coherent p c) (s : List (Label m)) (hs : ∀ z ∈ s, ∃ b, SubBox b c ∧ p b = z) :
    compatible s := by
  intro z hz hf
  obtain ⟨b,hb,rfl⟩ := hs z hz
  obtain ⟨e,he,he'⟩ := hs _ hf
  exact h b hb e he he'.symm

private theorem local_step {m : ℕ} (p : Box → Label m) (d : ℕ) (c : Box)
    (h : Coherent p c) (hn : ∀ b, SubBox b c → p (b.map Axis.neg) = flip (p b)) :
    liftCube p d (flag (d+1)) c + liftCube p d (flag (d+1)) (c.map Axis.neg) =
      liftCube p d (faces (flag d)) c := by
  rw [liftCube_neg, liftCube_pivot_congr (fun b => p (b.map Axis.neg)) (fun b => flip (p b)) d _ c hn,
    liftCube_map p flip, ← liftCube_add]
  apply carrier_congr
  intro s _ hs
  exact flag_identity d s (labels_compatible h s hs)

def RimLabels (m L : ℕ) (p : Box → Label m) : Prop :=
  (∀ c, c.length ≤ m+1 → Rim L c → Coherent p c) ∧
  (∀ c, c.length ≤ m+1 → Rim L c → ∀ b, SubBox b c → p (b.map Axis.neg) = flip (p b)) ∧
  ∀ b, p (.vertex 0 :: b) = p b

private theorem hemisphere_parity (m L : ℕ) (p : Box → Label m) (h : RimLabels m L p) :
    ∀ d, d ≤ m → hemi L d (liftCube p d (flag (d+1))) +
      hemi L d (fun c => liftCube p d (flag (d+1)) (c.map Axis.neg)) = 1 := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [← hemi_add]
    calc
      _ = hemi L 0 (liftCube p 0 (faces (flag 0))) := by
        apply hemi_congr
        intro c hc hr
        exact local_step p 0 c (h.1 c (by omega) hr) (h.2.1 c (by omega) hr)
      _ = 1 := by simp [hemi,grid,liftCube,flag,faces,boundary]
  | succ d ih =>
    intro hd
    rw [← hemi_add]
    calc
      _ = hemi L (d+1) (liftCube p (d+1) (faces (flag (d+1)))) := by
        apply hemi_congr
        intro c hc hr
        exact local_step p (d+1) c (h.1 c (by omega) hr) (h.2.1 c (by omega) hr)
      _ = hemi L (d+1) (boundary (liftCube p d (flag (d+1)))) := by
        congr 1
        funext c
        exact liftCube_faces p d _ c
      _ = grid L (d+1) (boundary (liftCube p d (flag (d+1)))) := by
        rw [hemi_boundary]
        congr 1
        have e : (fun c => liftCube p d (flag (d+1)) (.vertex 0 :: c)) =
            liftCube p d (flag (d+1)) := by
          funext c
          rw [liftCube_vertex]
          exact liftCube_pivot_congr _ _ _ _ c (fun b _ => h.2.2 b)
        rw [e]
      _ = 1 := by rw [← hemi_reflection]; exact ih (by omega)

/-- There is no coherent antipodal labelling of the vertices of all the
small boundary boxes of an (m+1)-cube by m opposite pairs of labels. -/
theorem no_rim_labels (m L : ℕ) (p : Box → Label m) (h : RimLabels m L p) : False := by
  have val := hemisphere_parity m L p h m le_rfl
  have van (q : Box → Label m) (c : Box) (hc : Coherent q c) :
      liftCube q m (flag (m+1)) c = 0 := by
    rw [← liftCube_zero q m c]
    apply carrier_congr
    intro s hs hw
    exact flag_vanishes (m+1) s (labels_compatible hc s hw) (by omega)
  have z : hemi L m (liftCube p m (flag (m+1))) = hemi L m (fun _ => 0) := by
    apply hemi_congr
    intro c hl hr
    exact van p c (h.1 c hl.le hr)
  have z' : hemi L m (fun c => liftCube p m (flag (m+1)) (c.map Axis.neg)) =
      hemi L m (fun _ => 0) := by
    apply hemi_congr
    intro c hl hr
    rw [liftCube_neg]
    apply van
    intro b hb e he
    change flip (p (b.map Axis.neg)) ≠ p (e.map Axis.neg)
    rw [h.2.1 c hl.le hr b hb,h.2.1 c hl.le hr e he,flip_flip]
    exact fun eq => h.1 c hl.le hr e he b hb eq.symm
  rw [z,z'] at val
  have e0 : boundary (fun _ => 0) = fun _ => 0 := funext (boundary_const 0)
  have zz : hemi L m (fun _ => 0) = 0 := by simp [hemi,e0]
  rw [zz,zero_add] at val
  exact zero_ne_one val

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
