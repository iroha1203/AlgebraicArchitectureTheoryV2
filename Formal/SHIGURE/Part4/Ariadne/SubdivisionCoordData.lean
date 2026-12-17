import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorFamily
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeWord
import Formal.SHIGURE.Part4.Ariadne.AdjustmentPath

/-! # Edge corrections at an internal subdivision in Theorem 11.12 -/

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

/-- The free parameter lives in the actual kernel at the inserted vertex. -/
abbrev Mid := F.selection.A Node.mid

/-- The first transport takes values in the inserted kernel. -/
def rhoLeft : R.A e.1 →+ F.Mid := F.selection.edgeRho (first e)

/-- The second transport takes values back in the original kernel. -/
def rhoRight : F.Mid →+ R.A e.2.1 := F.selection.edgeRho (second e)

/-- Use the path correction itself to read every contracted edge. -/
def collapse : F.selection.C1 →+ R.C1 where
  toFun h a := F.selection.T h (word e a)
  map_zero' := funext fun a => map_zero (F.selection.correction (word e a))
  map_add' h k := funext fun a => map_add (F.selection.correction (word e a)) h k

/-- Contraction leaves every unsplit correction untouched. -/
theorem collapse_keep (h : F.selection.C1) (b : Rest e) :
    F.collapse h b.val = h (keep e b) := by
  change F.selection.T h (word e b.val) = _
  rw [word_other]
  exact F.selection.T_edge h (keep e b).2.2

/-- Formula for the contracted label at the chosen edge, in the
order of the text. The second edge transports the first correction. -/
theorem collapse_pair (h : F.selection.C1) :
    F.collapse h e =
      (show R.A e.2.1 from h (second e)) + F.rhoRight (h (first e)) := by
  change F.selection.T h (word e e) = _
  rw [word_self]
  change F.selection.edgeRho (second e) (F.selection.T h (first e).2.2.toPath) +
    h (second e) = _
  rw [Selection.T_edge, add_comm]
  rfl

/-- Place a free label on the first segment, subtracting its
transport from the given label on the second segment. -/
def expand (h : R.C1) (a : F.Mid) : F.selection.C1 := by
  rintro ⟨x,y,b⟩
  change Link e x y at b
  cases b with
  | keep b => exact h b.val
  | first => exact a
  | second => exact h e - F.rhoRight a

/-- The first segment reads back the chosen extra parameter. -/
theorem expand_first (h : R.C1) (a : F.Mid) : F.expand h a (first e) = a := rfl

/-- The second segment compensates the transported first label. -/
theorem expand_second (h : R.C1) (a : F.Mid) :
    F.expand h a (second e) = h e - F.rhoRight a := rfl

/-- The other edge labels are those of the original correction. -/
theorem expand_keep (h : R.C1) (a : F.Mid) (b : Rest e) :
    F.expand h a (keep e b) = h b.val := rfl

end Factor

end SHIGURE.Ariadne.Subdivision
