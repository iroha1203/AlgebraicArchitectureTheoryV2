import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointPolynomialProbe
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily

/-! # Actual declaration restriction retains the selected endpoint probe -/

universe u

noncomputable section
namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory DeclarationContext SemanticChanges
open PolynomialRealizations SheafContextFamilies

variable {X : Scheme.{u}} {P : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]

/-- Use the selected theory's model morphisms to compare carrier probes before and after the context
restriction of Corollary 8.9. -/
local instance retainedProbeModeCategory (W : DeclarationContext P) :
    Category (LocallyFreePolynomialModels X (Selected.theory W)) :=
  LocallyFreePolynomialModels.category (X := X) (T := Selected.theory W)

/-- The actual native context functor has the original module comparison
at the retained sort, including the inverse of the same comparison. -/
theorem retainedEndpointCarrierIso
    {U V : DeclarationContext P} (inside : U ≤ V)
    {A B : LocallyFreePolynomialModels X (Selected.theory V)} (α : A ≅ B)
    (s : Selected.SortName U) :
    (LocallyFreePolynomialModels.carrier (X := X) (T := Selected.theory U) s).mapIso
      ((contextRestrictionFunctor inside).mapIso α) =
      (LocallyFreePolynomialModels.carrier (X := X) (T := Selected.theory V)
        ((Selected.namesOfLE inside).onSort s)).mapIso α :=
  Iso.ext (contextRestrictionFunctor_map_onSort inside α.hom s)

/-- The full original pin and the actual restricted endpoint give exactly
the original evaluation at the retained sort. -/
theorem retainedEndpointProbeValue_context
    {U V : DeclarationContext P} (inside : U ≤ V)
    {A B : LocallyFreePolynomialModels X (Selected.theory V)} (α : A ≅ B)
    (s : Selected.SortName U) {M : X.Modules}
    (pin : M ≅ A.str.carrier ((Selected.namesOfLE inside).onSort s))
    {L R k : Type u} [CommRing k]
    (forward : L → EndpointScalarProbe M (B.str.carrier ((Selected.namesOfLE inside).onSort s)))
    (reverse : R → EndpointScalarProbe (B.str.carrier ((Selected.namesOfLE inside).onSort s)) M)
    (coeff : k →+* Γ(X, ⊤)) (polynomial : MvPolynomial (L ⊕ R) k) :
    endpointPolynomialProbeValue
      (pin ≪≫ (LocallyFreePolynomialModels.carrier (X := X) (T := Selected.theory U) s).mapIso
        ((contextRestrictionFunctor inside).mapIso α)) forward reverse coeff polynomial =
    endpointPolynomialProbeValue
      (pin ≪≫ (LocallyFreePolynomialModels.carrier (X := X) (T := Selected.theory V)
        ((Selected.namesOfLE inside).onSort s)).mapIso α) forward reverse coeff polynomial :=
  congrArg (fun component => endpointPolynomialProbeValue (pin ≪≫ component) forward reverse coeff polynomial)
    (retainedEndpointCarrierIso inside α s)

end SHIGURE.ConstrainedChanges
