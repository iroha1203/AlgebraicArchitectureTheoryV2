import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordEdge
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorIdentity
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeExample
import Formal.SHIGURE.Part4.Ariadne.ReferenceExample

/-! # Two distinct splittings of one correction in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

open ReferenceExample CellExample

/-- A nonidentity kernel element gives a second expansion of zero.
Thus contraction alone really forgets a free coordinate. -/
theorem two_expansions (G : Type w) [CommGroup G] (g : G) (hg : g ≠ 1) :
    let F := unitFactor (ReferenceExample.frame (1 : G)) (loop true)
    ∃ h : F.selection.C1, F.collapse h = 0 ∧ h ≠ 0 := by
  intro F
  let a : F.Mid := coordinate vertex g
  refine ⟨F.expand 0 a, F.collapse_expand 0 a, fun w => hg ?_⟩
  have h : coordinate vertex g = (0 : (ReferenceExample.selection G).A vertex) :=
    congrFun w (first (loop true))
  exact congrArg ((ReferenceExample.selection G).act (x := vertex)) h

end SHIGURE.Ariadne.Subdivision
