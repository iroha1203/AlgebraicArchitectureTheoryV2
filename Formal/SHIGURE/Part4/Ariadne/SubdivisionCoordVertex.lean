import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordData
import Formal.SHIGURE.Part4.Ariadne.AdjustmentVertex

/-! # Vertex coordinates for the subdivision in Theorem 11.12

## Implementation notes

Using the middle label alone would leave a source term in the first
edge differential. Subtracting the transported source label makes
that differential the identity on the extra summand.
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

/-- Contraction retains the reidentification at every old vertex. -/
def restrictVertex (b : F.selection.C0) : R.C0 := fun x => b (Node.old x)

/-- The free coordinate measures the change in the first edge correction. -/
def gap (b : F.selection.C0) : F.Mid :=
  b Node.mid - F.rhoLeft (b (Node.old e.1))

/-- The first component on the two new edges reads off the extra
degree zero coordinate of Theorem 11.12. -/
theorem gap_eq (b : F.selection.C0) : F.selection.d0 b (first e) = F.gap b := rfl

/-- Lift an old reidentification with prescribed first edge change. -/
def extendVertex (b : R.C0) (a : F.Mid) : F.selection.C0
  | .old x => b x
  | .mid => a + F.rhoLeft (b e.1)

/-- The degree zero change of coordinates of Theorem 11.12, before
restricting to reidentifications vanishing on the fixed vertices. -/
def vertexEquiv : F.selection.C0 ≃+ R.C0 × F.Mid where
  toFun b := (F.restrictVertex b, F.gap b)
  invFun c := F.extendVertex c.1 c.2
  left_inv b := by
    funext x
    cases x with
    | old => rfl
    | mid => exact sub_add_cancel (b Node.mid) (F.rhoLeft (b (Node.old e.1)))
  right_inv c := Prod.ext rfl (add_sub_cancel_right c.2 (F.rhoLeft (c.1 e.1)))
  map_add' b c := Prod.ext rfl (congrFun (map_add F.selection.d0 b c) (first e))

end Factor

end SHIGURE.Ariadne.Subdivision
