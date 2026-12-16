import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportWritten

/-! # Named carriers, domains and partial values under declaration restriction -/

noncomputable section
namespace SHIGURE.TensorSupport
open AlgebraicGeometry CategoryTheory DeclarationContext.Selected TensorDecl TensorBridge
open SheafBridge (inclusion)

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {S : Scheme.{u}}
  (h : V ≤ U) (X : Whole S U)

/-- Reading the reduct in each declaration's own scope recovers every retained field. -/
theorem decompose_reduct :
    decompose (reduct h X) = (DeclFields.res (rules S P) h).obj (decompose X) :=
  decompose_realize _

/-- Each retained sort keeps its full quasi-coherent carrier. -/
theorem reduct_carrier (s : SortName V) :
    TensorDomains.carrier (reduct h X).obj s =
      TensorDomains.carrier X.obj ((inclusion h).onSort s) := rfl

/-- The domain module of a retained relation is unchanged. -/
theorem reduct_relation_domain (r : Rel V) :
    TensorDomains.domain (reduct h X).obj (.inl r) =
      TensorDomains.domain X.obj (.inl ((inclusion h).onRel r)) := rfl

/-- The reduct keeps the entire specified domain of each retained partial operation. -/
theorem reduct_partial_domain (p : Partial V) :
    TensorDomains.domain (reduct h X).obj (.inr p) =
      TensorDomains.domain X.obj (.inr ((inclusion h).onPartial p)) := rfl

/-- On that same domain, the partial operation is the original linear map. -/
theorem reduct_value (p : Partial V) :
    TensorDomains.value (reduct h X).obj p =
      TensorDomains.value X.obj ((inclusion h).onPartial p) :=
  realize_value ((DeclFields.res (rules S P) h).obj (decompose X)) p

/-- Restricting to the same context restores the given ambient presentation. -/
def reductSelf : reduct (le_refl U) X ≅ X := realizeIso X

/-- The one-step and iterated restrictions compare via identical fields. -/
def reductComp {W : DeclarationContext P} (g : W ≤ V) :
    reduct g (reduct h X) ≅ reduct (g.trans h) X :=
  liftIso ((DeclFields.res (rules S P) g).mapIso (eqToIso (decompose_reduct h X)))

end SHIGURE.TensorSupport
