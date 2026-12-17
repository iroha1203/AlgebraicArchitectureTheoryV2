import Formal.SHIGURE.Part4.Ariadne.RenamePath
import Formal.SHIGURE.Part4.Ariadne.RenameEdge

/-! # Transport and reflection of the actual face laws in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
variable (C : Comparison H H')

/-- Compare all adjusted paths by the same calculation as the original
and reference paths. -/
theorem adjusted_path (h : R.C1) (l : Quiver.Path x y) :
    Operations.path (R.adjusted h) l ≫ (C.j y).hom =
      (C.j x).hom ≫ Operations.path (T.adjusted (corrections C h)) (C.names.graph.mapPath l) :=
  path C _ _ (adjusted C h) l

/-- Carry a face equality to the two renamed paths by cancelling
the given isomorphisms at the source and target. -/
theorem sides (h : R.C1) (l r : Quiver.Path x y) (b : X y ⟶ X y) :
    Operations.path (R.adjusted h) l ≫ b = Operations.path (R.adjusted h) r ↔
      Operations.path (T.adjusted (corrections C h)) (C.names.graph.mapPath l) ≫
        (C.j y).inv ≫ b ≫ (C.j y).hom =
      Operations.path (T.adjusted (corrections C h)) (C.names.graph.mapPath r) := by
  rw [← cancel_epi (C.j x).hom, ← Category.assoc, ← adjusted_path,
    ← adjusted_path, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, cancel_mono]

/-- A face in the first presentation is satisfied precisely when
the corresponding named face in the second presentation is. -/
theorem face_iff (h : R.C1) (f : K.F) :
    Operations.path (R.adjusted h) (K.left f) ≫ arrow (H.compare f) =
      Operations.path (R.adjusted h) (K.right f) ↔
    Operations.path (T.adjusted (corrections C h)) (K'.left (C.face f)) ≫
      arrow (H'.compare (C.face f)) =
    Operations.path (T.adjusted (corrections C h)) (K'.right (C.face f)) := by
  let P := fun a : FaceData Y =>
    Operations.path (T.adjusted (corrections C h)) a.2.2.1 ≫ a.2.2.2.2 =
    Operations.path (T.adjusted (corrections C h)) a.2.2.2.1
  change _ ↔ P (faceData H' (C.face f))
  rw [← C.valid.compare]
  exact sides C h (K.left f) (K.right f) (arrow (H.compare f))

/-- Theorem 11.9. The bijection of all corrections preserves and
reflects the signed repair equation on the entire presentation. -/
theorem equation (h : R.C1) :
    R.d1 K h = -H.delta ↔ T.d1 K' (corrections C h) = -H'.delta := by
  rw [← H.adjusted_iff, ← H'.adjusted_iff, ← C.face.forall_congr_right]
  exact forall_congr' (face_iff C h)

end SHIGURE.Ariadne.Rename
