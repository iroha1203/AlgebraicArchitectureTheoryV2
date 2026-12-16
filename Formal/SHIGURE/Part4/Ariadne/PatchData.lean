import Formal.SHIGURE.Part4.Ariadne.LocalArrowEquivalence
import Formal.SHIGURE.Part4.Ariadne.RepairGroupoid

/-! # Restricting actual local comparisons in Theorem 11.6

## Implementation notes

Use the original operations and the vertical automorphisms at the
retained vertices. This lets the pullback compare actual repairs on
the overlap even before identifying their solutions.
-/

noncomputable section
namespace SHIGURE.Ariadne.Patch
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- Restrict a physical comparison to a closed subpiece. -/
def restrictHom {A B : LocalRepair H P W} (i : U.Sub W) (f : A ⟶ B) :
    A.restrict i ⟶ B.restrict i where
  app x := f.app ⟨x.val, i.1 x.property⟩
  fixed x hx := f.fixed ⟨x.val, i.1 x.property⟩ hx
  square e := by
    rw [A.restrict_op, B.restrict_op]
    exact f.square ⟨e.val, i.2.1 e.property⟩

/-- Project a global reidentification to the actual repair of a closed piece. -/
def projectHom {A B : Repair H L Set.univ} (U : Closed K) (f : A ⟶ B) :
    LocalRepair.ofGlobal A U ⟶ LocalRepair.ofGlobal B U where
  app x := f.app x.val
  fixed x hx := f.fixed x.val hx
  square e := by
    rw [LocalRepair.ofGlobal_op, LocalRepair.ofGlobal_op]
    exact f.square e.val

/-- The functor between local repair groupoids used on either side of (11.6). -/
def restrict (H : Frame K R) (P : Closed K) (i : U.Sub W) :
    LocalRepair H P W ⥤ LocalRepair H P U where
  obj A := A.restrict i
  map := restrictHom i
  map_id _ := LocalReident.ext fun _ => rfl
  map_comp _ _ := LocalReident.ext fun _ => rfl

/-- Full permission makes the only prescribed values the ones on the fixed part. -/
def project (H : Frame K R) (L : Layout K) (U : Closed K) :
    Repair H L Set.univ ⥤ LocalRepair H L.P U where
  obj A := LocalRepair.ofGlobal A U
  map := projectHom U
  map_id _ := LocalReident.ext fun _ => rfl
  map_comp _ _ := LocalReident.ext fun _ => rfl

end SHIGURE.Ariadne.Patch
