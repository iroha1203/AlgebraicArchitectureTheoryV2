import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameWeight
import Formal.SHIGURE.Part4.Ariadne.PastingDifferential

/-! # The unchanged last differential of Theorem 11.12 -/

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
variable (F : Factor R e) (K : Cells V) (c : R.C2 K)

/-- Entire signed sums agree on every script and every face cochain. -/
theorem total_eq {a b : Path x y} (l : Script K.toFaces a b) :
    Frame.total F.selection (K := shape e K) (F.faces K c)
      ((insert e).script K (extra e) l) = Frame.total R (K := K) c l := by
  induction l with
  | nil => rfl
  | cons l s ih =>
    change Step K.toFaces _ _ at s
    exact congrArg₂ (· + ·) ih (F.weight_eq K c s)

/-- The equality of the last two maps into the common three-cell
space does not depend on the chosen comparisons or the defect. -/
theorem d2_eq : F.selection.d2 (shape e K) (F.faces K c) = R.d2 K c := by
  funext g
  exact congrArg₂ (· - ·) (F.total_eq K c (K.upper g)) (F.total_eq K c (K.lower g))

end Factor

end SHIGURE.Ariadne.Subdivision
