import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeProject

/-! # Operations on the subdivided graph of Theorem 11.12

## Implementation notes

The two factors already factor the reference operation. Thus each
becomes the original arrow on its own segment with identity reselection
and lift. On a surviving edge keep the original arrow, reselection
and lift separately, including when the latter are nonidentity.
-/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e)

/-- Keep the object at each old vertex. -/
def objects : Node e → E
  | .old x => X x
  | .mid => F.middle

/-- The original operations on the enlarged graph. -/
def original : Operations F.objects := by
  rintro ⟨x,y,a⟩
  change Link e x y at a
  cases a with
  | keep b => exact R.original b.val
  | first => exact F.left
  | second => exact F.right

/-- Only old names have a potentially nontrivial reselection lift. -/
def lift (a : Edge (Node e)) : Vertical (p ⋙ q) (F.objects a.2.1) := by
  obtain ⟨x,y,a⟩ := a
  change Link e x y at a
  cases a with
  | keep b => exact R.lift b.val
  | first => exact 1
  | second => exact 1

/-- The new selection uses the commutativity derived at the fresh vertex. -/
def selection : Selection p q F.objects where
  original := F.original
  strong := by
    intro a
    rcases cases_edge e a with ⟨b,rfl⟩ | rfl | rfl
    · exact R.strong b.val
    · exact F.strongLeft
    · exact F.strongRight
  projected := by
    intro a
    rcases cases_edge e a with ⟨b,rfl⟩ | rfl | rfl
    · exact R.projected b.val
    · exact F.lowerLeft
    · exact F.lowerRight
  core a := projection p q _ (F.lift a)
  lift := F.lift
  over _ := rfl
  comm := by
    rintro (x | _)
    · exact R.comm x
    · exact F.comm

/-- A surviving edge retains its original core, not just its projection. -/
theorem core_keep (a : Rest e) :
    F.selection.core (keep e a) = R.core a.val :=
  R.over a.val

/-- A surviving edge has the original reference operation. -/
theorem base_keep (a : Rest e) :
    F.selection.base (keep e a) = R.base a.val := rfl

/-- The first new reference arrow is the first actual factor. -/
theorem base_first : F.selection.base (first e) = F.left := Category.comp_id _

/-- The second new reference arrow is the second actual factor. -/
theorem base_second : F.selection.base (second e) = F.right := Category.comp_id _

end Factor

end SHIGURE.Ariadne.Subdivision
