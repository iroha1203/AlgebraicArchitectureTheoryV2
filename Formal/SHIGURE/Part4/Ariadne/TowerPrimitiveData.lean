import Formal.SHIGURE.Part4.Ariadne.ReferenceDefect
import Formal.SHIGURE.Part4.Ariadne.ConjugateVertical

/-! # Primitive data of Construction 11.20

## Implementation notes

Keep the original equality of functors and transport along the specified
object equalities. Requiring a definitional coincidence of the two object
families would rule out comparisons given only by equality. The condition
on the core follows by projecting the condition on its chosen lift.
The map on kernels and the equations for defects are derived below.
 -/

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

/-- Three functors commuting with both projections, with the chosen
objects on the same presentation. -/
structure Triple (p : E ⥤ B) (q : B ⥤ D) (p' : E' ⥤ B') (q' : B' ⥤ D')
    (X : V → E) (Y : V → E') where
  /-- The functor acting on actual operations. -/
  upper : E ⥤ E'
  /-- The functor on core operations. -/
  middle : B ⥤ B'
  /-- The functor on the bottom category. -/
  lower : D ⥤ D'
  /-- The square at the first projection commutes. -/
  first : upper ⋙ p' = p ⋙ middle
  /-- The square at the second projection commutes. -/
  second : middle ⋙ q' = q ⋙ lower
  /-- Images of the named objects. -/
  obj : ∀ x, upper.obj (X x) = Y x

variable (T : Triple p q p' q' X Y)

/-- Transport the actual arrow along the two specified object equalities. -/
def send (f : X x ⟶ X y) : Y x ⟶ Y y :=
  eqToHom (T.obj x).symm ≫ T.upper.map f ≫ eqToHom (T.obj y)

/-- The equations on primitive data of the two towers. -/
structure Preserves (H : Frame K R) (H' : Frame K R') : Prop where
  /-- The original arrows are respected before adjustment. -/
  original : ∀ e, send T (R.original e) = R'.original e
  /-- The chosen lifts are preserved, hence also their projections. -/
  lift : ∀ e, send T (arrow (R.lift e)) = arrow (R'.lift e)
  /-- Both comparisons use the same face name. -/
  compare : ∀ f, send T (arrow (H.compare f)) = arrow (H'.compare f)

end SHIGURE.Ariadne.TowerMap
