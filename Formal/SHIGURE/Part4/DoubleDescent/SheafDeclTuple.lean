import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclChange
import Formal.SHIGURE.Part2.Recovery.DeclarationRestriction

/-! # The ordered tuple of retained sheaves, including the nullary tuple -/

noncomputable section
namespace SHIGURE.SheafDecl
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected DeclFields

universe u
variable {P : PrimitivePresentation.{u}} (S : Scheme.{u}) {U : DeclarationContext P}

/-- Ordered input tuples of sheaves are functorial in every occurrence of a sort. -/
def tuples (Γ : List (SortName U)) : (SortName U → ZariskiSheaf S) ⥤ ZariskiSheaf S where
  obj A := sheafTuple A Γ
  map f := sheafTupleMap f Γ
  map_id A := sheafTupleMap_id A Γ
  map_comp f g := sheafTupleMap_comp f g Γ

/-- Evaluate the output carrier at the designated retained sort. -/
def output (s : SortName U) : (SortName U → ZariskiSheaf S) ⥤ ZariskiSheaf S where
  obj A := A s
  map f := f s

variable (d : Declaration P)

/-- One total operation or quantity, without a choice of basis or sections. -/
def total (a : Arity (SortName (scope d))) :=
  arrowField d (tuples S a.inputs) (output S a.output)

/-- Conjugation on ordered tuples and on the output. -/
def totalChange (a : Arity (SortName (scope d))) : Change (total S d a) :=
  arrowChange d (tuples S a.inputs) (output S a.output)

end SHIGURE.SheafDecl
