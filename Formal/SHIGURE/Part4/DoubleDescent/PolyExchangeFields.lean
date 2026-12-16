import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeValues

/-! # Base change of the two primitive fields of the polynomial realization in Setting 10.1

The total polynomial fragment has prescribed ranks and degree bounds.
The two formulas compute the fields needed for the comparison of
Definition 10.4 along an arbitrary coefficient map.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl
universe u v w t
variable {S T : Scheme.{u}} (f : T ⟶ S)
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}
open SheafBridge (includeSort inclusion)
variable (A : Whole r b S U)

/-- For Definition 10.4 pull a total operation at its own declared profile, with all repeated positions. -/
theorem pull_total (p : Total U) :
    ((decompose (A.pullback f)).value (.total p.val) p.property).val =
      pullOperation f (fun s => A.str.carrier (includeSort (inside p.property) s))
        ((signature (scope (P := P) (.total p.val))).totalArity
          ⟨p.val, SheafBridge.retained _⟩).inputs
        ((decompose A).value (.total p.val) p.property).val :=
  read_pull f (includeSort (inside p.property)) A.str.carrier
    (congrArg Arity.inputs ((inclusion (inside p.property)).totalArity
      ⟨p.val, SheafBridge.retained _⟩)) (A.str.total p)

/-- The exchange of Definition 10.4 for quantities, in particular for a designated element. -/
theorem pull_quantity (p : Quantity U) :
    ((decompose (A.pullback f)).value (.quantity p.val) p.property).val =
      pullOperation f (fun s => A.str.carrier (includeSort (inside p.property) s))
        ((signature (scope (P := P) (.quantity p.val))).quantityArity
          ⟨p.val, SheafBridge.retained _⟩).inputs
        ((decompose A).value (.quantity p.val) p.property).val :=
  read_pull f (includeSort (inside p.property)) A.str.carrier
    (congrArg Arity.inputs ((inclusion (inside p.property)).quantityArity
      ⟨p.val, SheafBridge.retained _⟩)) (A.str.quantity p)

end SHIGURE.PolyBridge
