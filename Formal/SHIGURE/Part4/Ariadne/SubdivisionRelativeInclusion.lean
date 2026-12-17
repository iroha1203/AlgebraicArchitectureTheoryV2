import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeVertex
import Formal.SHIGURE.Part4.Ariadne.ScopeInclusion

/-! # Scope inclusions in the relative coordinates of Theorem 11.12 -/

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
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) {S T : Set L.Candidate} (i : S ⊆ T)

/-- Enlarging the scope keeps the first segment correction and
includes the old correction without changing its entries. -/
theorem edgeScope_inc (a : (layout e L).C1 F.selection (scope e L h S)) :
    F.edgeScope L h T ((layout e L).inc1 F.selection (scope_mono e L h i) a) =
      (L.inc1 R i (F.edgeScope L h S a).1, (F.edgeScope L h S a).2) := rfl

/-- Extension to an arbitrary first coordinate commutes with inclusion. -/
theorem expand_inc (a : L.C1 R S) (z : F.Mid) :
    (F.edgeScope L h T).symm (L.inc1 R i a, z) =
      (layout e L).inc1 F.selection (scope_mono e L h i)
        ((F.edgeScope L h S).symm (a, z)) := rfl

/-- The displacement at the new vertex is independent of the permission set. -/
theorem vertexScope_inc (b : (layout e L).C0 F.selection (scope e L h S)) :
    F.vertexScope L h T ((layout e L).inc0 F.selection (scope_mono e L h i) b) =
      (L.inc0 R i (F.vertexScope L h S b).1, (F.vertexScope L h S b).2) := rfl

/-- The same extra displacement extends an old vertex assignment
before or after enlarging the permissions. -/
theorem extend_inc (b : L.C0 R S) (z : F.Mid) :
    (F.vertexScope L h T).symm (L.inc0 R i b, z) =
      (layout e L).inc0 F.selection (scope_mono e L h i)
        ((F.vertexScope L h S).symm (b, z)) := rfl

end Factor

end SHIGURE.Ariadne.Subdivision
