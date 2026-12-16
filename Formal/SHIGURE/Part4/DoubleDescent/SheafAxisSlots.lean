import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisCounit
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextSheaf

/-! # Original sheaf carriers of the declaration comparison in Theorem 10.6

## Implementation notes

The counit of the field comparison relates its choice of representative
to the original sheaf structure. Read the counit on a selected sort,
where the restriction square for the forward interpretation is the
identity. This keeps the action on noninvertible maps explicit.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafBridge
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
attribute [local instance] SheafBridge.isEquivalence

/-- Project a whole model and all its maps to a selected carrier. -/
def carrier (S : Scheme.{u}) (s : SortName U) : Whole S U ⥤ ZariskiSheaf S where
  obj A := A.carrier s
  map f := f.onSort s

/-- The chosen primitive fields identify with the original sheaf at this sort. -/
def marking (A : Whole S U) (s : SortName U) :
    (((presentation S P).read U).obj A).carrier s.val s.property ≅ A.carrier s :=
  (carrier S s).mapIso ((interpretation S U).asEquivalence.counitIso.app A)

/-- Each structure map commutes with the marking. -/
theorem marking_naturality {A B : Whole S U} (f : A ⟶ B) (s : SortName U) :
    (((presentation S P).read U).map f).app s.val s.property ≫ (marking B s).hom =
      (marking A s).hom ≫ f.onSort s :=
  congrArg (fun m => m.onSort s) ((interpretation S U).asEquivalence.counit_naturality f)

/-- The inverse restriction square is the prescribed change of markings. -/
theorem marking_square (h : U ≤ V) (A : Whole S V) (s : SortName U) :
    ((inverseRestrictionIso S h).hom.app A).app s.val s.property =
      (marking (restrictDeclarations (inclusion h) A) s).hom ≫
        (marking A (includeSort h s)).inv := by
  have e := inverse_square (interpretation S V).asEquivalence
    (interpretation S U).asEquivalence (restrictionIso h S) A
  have k := congrArg (fun m => m.onSort s) e
  change _ = (marking (restrictDeclarations (inclusion h) A) s).hom ≫
    (marking A (includeSort h s)).inv ≫
      (eqToHom (restrict_eq h ((interpretation S V).inv.obj A))).onSort s at k
  rw [restrict_onSort] at k
  exact k.trans (congrArg ((marking (restrictDeclarations (inclusion h) A) s).hom ≫ ·)
    (Category.comp_id (marking A (includeSort h s)).inv))

end SHIGURE.SheafSupport
