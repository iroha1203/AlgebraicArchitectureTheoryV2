import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorIdentity
import Formal.SHIGURE.Part4.Ariadne.ReferenceExample

/-! # Testing factorizations on actual loops in Theorem 11.12 -/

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

/-- On the two-loop presentation the new vertex of the identity
split carries the same single object as the source. -/
theorem identity_middle (G : Type w) [CommGroup G] (g : G)
    (a : Edge (Quiver.SingleObj Bool)) :
    (unitFactor (frame g) a).middle = CategoryTheory.SingleObj.star G := rfl

/-- For a loop based on a nonidentity group element, taking it as
the first factor with the identity as second cannot split the reference
arrow, even though both are isomorphisms. -/
theorem wrong_factors (G : Type w) [CommGroup G] (g : G) (hg : g ≠ 1)
    (a : Edge (Quiver.SingleObj Bool)) :
    (show CategoryTheory.SingleObj.star G ⟶ CategoryTheory.SingleObj.star G from g) ≫ 𝟙 _ ≠
      (selection G).base a := by
  rw [Category.comp_id, base_eq_id]
  exact hg

end SHIGURE.Ariadne.Subdivision
