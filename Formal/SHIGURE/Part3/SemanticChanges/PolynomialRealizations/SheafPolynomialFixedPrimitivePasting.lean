import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveMixedPasting
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCoefficientPasting
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveTransport

/-! # Coefficient tower on primitive sheaf comparisons at a fixed translation

## Implementation notes

Use the quotient arrow of the original interpretation between polynomial
theories. This retains all schemes and changes of coefficients of Theorem
7.6. Restricting to affine tests alone would not give the general result.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange

open AlgebraicGeometry CategoryTheory SemanticChanges FixedPrimitiveChange

variable {P Q : PolynomialRealizations.PolynomialTheory.{u}} (i : Interpretation P.obj Q.obj)
  {X Y Z : Scheme.{u}ᵒᵖ}

local notation "translation" => (ObjectProperty.homMk (Theory.ofInterpretation i) : P ⟶ Q)

/-- Theorem 7.6. The scheme coefficient family acts by the same pullback
square used to evaluate independent primitive sheaf changes. -/
theorem primitiveCoefficientAction_eq (f : X ⟶ Y) :
    schemeCoefficientFamily.fixedChange translation f =
      nativeTransport (F := interpretationPullbackFunctor (X := X.unop) i)
        (G := interpretationPullbackFunctor (X := Y.unop) i) (pullbackFunctor f.unop)
        (pullbackFunctor f.unop) (eqToIso (interpretation_coefficient_square f.unop i)) := by
  unfold CoefficientTheoryFamily.fixedChange
  rw [schemeCoefficientFamily_interchange]
  rfl

/-- Theorem 7.6. The actual module pullback unit induces the comparison
of the identity scheme action with the unchanged primitive groupoid. -/
def primitiveCoefficientUnit (X : Scheme.{u}ᵒᵖ) :=
  schemeCoefficientFamily.fixedPresentationUnit translation
    (fun A : Scheme.{u}ᵒᵖ => comparisonEquivalence A.unop i) X

/-- Theorem 7.6. Both scheme maps act on the original primitive models
before evaluating the tower comparison of their pullbacks. -/
def primitiveCoefficientComposition (f : X ⟶ Y) (g : Y ⟶ Z) :=
  schemeCoefficientFamily.fixedPresentationComposition translation
    (fun A : Scheme.{u}ᵒᵖ => comparisonEquivalence A.unop i) f g

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange

namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange
open AlgebraicGeometry CategoryTheory SemanticChanges FixedPrimitiveChange DeclarationContext SheafContextFamilies

variable {P Q : PrimitivePresentation.{u}}
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
    [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
    {I : Interpretation P.theory Q.theory}
    {U Ub : DeclarationContext P} {V Vb : DeclarationContext Q}

/-- Theorem 7.6. The context pair may be supported only at this single
translation. Its restriction commutes with pullback on all sheaf comparisons. -/
def primitiveCoefficientContext {X Y : Scheme.{u}} (f : Y ⟶ X)
    (small : SetTheory.RepresentativeSupported I U V)
    (large : SetTheory.RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb) :=
  presentMixed
    (comparisonEquivalence X large.restrictedInterpretation)
    (comparisonEquivalence X small.restrictedInterpretation)
    (comparisonEquivalence Y large.restrictedInterpretation)
    (comparisonEquivalence Y small.restrictedInterpretation)
    (nativeTransportMixedOfEq
      (supported_context_square (X := X) small large hU hV)
      (interpretation_coefficient_square f small.restrictedInterpretation)
      (interpretation_coefficient_square f large.restrictedInterpretation)
      (supported_context_square (X := Y) small large hU hV)
      (contextRestriction_scheme_square hU f) (contextRestriction_scheme_square hV f))

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange
