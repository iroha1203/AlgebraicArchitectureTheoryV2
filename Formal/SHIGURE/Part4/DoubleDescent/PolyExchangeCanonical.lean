import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeMaps

/-! # Canonicity of the exchange in the polynomial case of Definition 10.4

## Implementation notes

The choice in the construction of the comparison does not introduce
extra transition data. Prove the transport formula for arbitrary
equal models first, to avoid reducing the pulled structures in the
proof of the formula at a particular restriction.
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
open PolySupport

/-- A map between equal models fixing the bundles must be transport. -/
private theorem fixed_eq {X Y : Whole r b T V} (p : X = Y) (e : X ≅ Y)
    (m : ∀ s, HEq (e.hom.onSort s) (𝟙 (X.str.carrier s))) : e = eqToIso p := by
  subst Y
  apply Iso.ext
  apply SheafPolynomialHom.ext
  exact funext fun s => eq_of_heq (m s)

/-- The comparison of whole models is precisely the transport from the
object equality. It is independent of the witness fixing the bundles. -/
theorem exchangeAt_eq (h : V ≤ U) (A : Whole r b S U) :
    exchangeAt f h A = eqToIso (reduct_pull f h A) :=
  fixed_eq (reduct_pull f h A) (exchangeAt f h A)
    (fun s => heq_of_eq (exchangeAt_hom f h A s))

end SHIGURE.PolyBridge
