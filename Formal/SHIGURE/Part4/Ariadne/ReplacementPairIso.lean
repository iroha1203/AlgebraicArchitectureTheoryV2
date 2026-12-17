import Formal.SHIGURE.Part4.Ariadne.ReplacementPairObjects
import Formal.SHIGURE.Part4.Ariadne.ReplacementPairArrows
import Formal.SHIGURE.Part4.Ariadne.ReplacementPairInverse

/-! # The strict gluing isomorphism of Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (H : Frame K R) (S : Set L.Candidate) (U W : Closed K)

variable (c : Closed.Covers (Mayer.pieces U W))

/-- Strict gluing with every candidate condition imposed in the original scope. -/
def gluing : Cat.of (Repair H L S) ≅ Cat.of (Pairs L H S U W) where
  hom := (project L H S U W).toCatHom
  inv := (inverse _ (objects L H S U W c) (arrows L H S U W c)).toCatHom
  hom_inv_id := congrArg CategoryTheory.Functor.toCatHom
    (project_inverse _ (objects L H S U W c) (arrows L H S U W c))
  inv_hom_id := congrArg CategoryTheory.Functor.toCatHom
    (inverse_project _ (objects L H S U W c) (arrows L H S U W c))

end SHIGURE.Ariadne.Replacement
