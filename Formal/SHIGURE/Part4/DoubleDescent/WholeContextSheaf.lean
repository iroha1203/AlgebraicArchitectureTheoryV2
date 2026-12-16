import Formal.SHIGURE.Part4.DoubleDescent.WholeContextComparison
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportRestriction

/-! # Declaration descent on the sheaf structures of Theorem 10.6

## Implementation notes

The coefficient restrictions of Definition 10.4 act on Chapter 4 structures.
Reinterpreting the primitive fields on each patch would replace these objects
by isomorphic ones. Keep the original reducts and use the counit at the larger
context and the unit at the smaller one to compare their primitive fields.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafBridge

universe u
variable (S : Scheme.{u}) {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

attribute [local instance] SheafBridge.isEquivalence

/-- For the declaration square of Definition 10.4, read the fields of a reduct
using the inverse of the Chapter 4 interpretation at each end. -/
def inverseRestrictionIso (h : U ≤ V) :
    restrictDeclarationsFunctor S (inclusion h) ⋙ (interpretation S U).inv ≅
      (interpretation S V).inv ⋙ DeclFields.res (SheafDecl.rules S P) h :=
  Iso.compInverseIso (H := (interpretation S U).asEquivalence)
    (Iso.isoInverseComp (G := (interpretation S V).asEquivalence) (restrictionIso h S) ≪≫
      (CategoryTheory.Functor.associator (interpretation S V).inv
        (DeclFields.res (SheafDecl.rules S P) h) (interpretation S U)).symm)

/-- The sheaf categories used for coefficient descent, with their original
declaration restrictions and the field comparison of Theorem 10.3. -/
def presentation (P : PrimitivePresentation.{u}) :
    WholeContext.Presentation (SheafDecl.rules S P) where
  model W := Cat.of (Whole S W)
  cut h := restrictDeclarationsFunctor S (inclusion h)
  read W := (interpretation S W).inv
  equiv W := CategoryTheory.Functor.isEquivalence_inv (interpretation S W)
  square h := inverseRestrictionIso S h

variable (K : DeclarationCover U)

/-- The declaration step in Theorem 10.6 descends whole sheaf structures
and all their preserving maps along any declaration cover. -/
theorem compare_equiv : ((presentation S P).compare K).IsEquivalence :=
  (presentation S P).compare_equiv K (SheafDecl.transport S P)

/-- Each chart in Definition 10.4 keeps the actual Chapter 4 reduct. -/
theorem compare_obj (A : Whole S U) (i : K.Index) :
    (((presentation S P).compare K).obj A).obj.obj i =
      restrictDeclarations (inclusion (K.subset i)) A := rfl

/-- On every retained sort the declaration comparison of Theorem 10.6
keeps the original map of sheaves, including noninvertible maps. -/
theorem compare_map_onSort {A B : Whole S U} (f : A ⟶ B) (i : K.Index)
    (s : SortName (K.piece i)) :
    ((((presentation S P).compare K).map f).hom.app i).onSort s =
      f.onSort (includeSort (K.subset i) s) := rfl

end SHIGURE.SheafSupport
