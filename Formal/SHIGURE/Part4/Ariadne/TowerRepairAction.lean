import Formal.SHIGURE.Part4.Ariadne.TowerRepairData

/-! # The original arrows carried by a comparison in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}

variable {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)
  (h : Preserves T H H')

include h in
/-- Adjusting a base arrow acts by the transported vertex correction. -/
theorem Preserves.adjusted (a : R.C1) (e : Edge V) :
    send T (R.adjusted a e) = R'.adjusted (map1 T R R' a) e := by
  rw [Selection.adjusted, send_comp, h.base, send_act T (R' := R')]
  rfl

include h in
/-- The primitive comparison sends the new lift itself to the new lift. -/
theorem Preserves.newLift (a : R.C1) (e : Edge V) :
    send T (arrow (R.newLift a e)) = arrow (R'.newLift (map1 T R R' a) e) := by
  change send T (arrow (R.lift e) ≫ R.act (a e)) = _
  rw [send_comp, h.lift, send_act T (R' := R')]
  rfl

/-- Every actual operation is sent by the specified upper functor. -/
theorem Preserves.op (a : Repair H L S) (e : Edge V) :
    send T (a.op e) = ((h.repairs L S).obj a).op e := by
  exact (congrArg (send T) (congrFun a.adjusted_coord e)).symm.trans
    (h.adjusted a.coord e)

/-- Recover the image lift separately, even for a non-monic original edge. -/
theorem Preserves.image_lift (a : Repair H L S) (e : Edge V) :
    send T (arrow (a.lift e)) = arrow (((h.repairs L S).obj a).lift e) := by
  rw [← a.newLift_coord]
  exact h.newLift a.coord e

/-- Reidentifications use precisely the image kernel element at each vertex. -/
theorem Preserves.app {a b : Repair H L S} (g : a ⟶ b) (x : V) :
    ((h.repairs L S).map g).app x = vertical T x (g.app x) := rfl

/-- The arrow underlying that image is the functorial image of the old one. -/
theorem Preserves.app_arrow {a b : Repair H L S} (g : a ⟶ b) (x : V) :
    arrow (((h.repairs L S).map g).app x) = send T (arrow (g.app x)) := rfl

end SHIGURE.Ariadne.TowerMap
